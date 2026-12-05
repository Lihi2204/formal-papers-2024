module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.End
public import Papers.arxiv_2407_21129.AnalyticFunctors
public import Papers.arxiv_2407_21129.FiniteSurjection
public import Papers.arxiv_2407_21129.PolynomialAndDividedPower
public import Papers.arxiv_2407_21129.TautFunctors

/-!
# Soft Analytic Functors

Formalization of Section 5.2 (part 1, `Section5.tex`, lines
340–1006) of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129v1`).

## Main declarations

- `softAnalyticFunctor`, `softAnalyticUnit`, `softAnalyticIsoQuot`, `softAnalyticObjIsoCoend`:
  soft analytic functors $\widetilde{G} = \mathrm{Lan}_J G$ and their explicit quotient and coend
  presentations.
- `SoftAnalyticTriple`, `SoftAnalyticStep`, `MonoEquivRel`, `exists_injective_rep`,
  `mem_range_softAnalyticQuotFunctor_map_iff_range_subset`: monic normal form and monomorphism
  characterization.
- `softenSpecies`, `softAnalyticSoftenIso`, `softenPairSetoid`, `softenQuotSpecies`,
  `softenSpeciesIsoQuot`, `softenSpeciesObjEquiv`, `softenStabSetoid`, `softenPrintedObj`,
  `not_nonempty_equiv_softenSpecies_printed`, `surjOrbitSetoid`,
  `softenSpeciesObjEquivOrbitQuot`: species softening $\mathrm{Lan}_I F$, its faithful quotient
  description, counterexample to the literal unreduced sum over all surjections, and the repaired
  orbit-transversal presentation.
- `powerSeriesSoftSpecies`, `softAnalyticPowerSeriesIso`: power series soft species and natural
  isomorphism with power series functors.
- `isTaut_softAnalyticFunctor`, `isTautNatTrans_softAnalyticMap`, `softAnalyticTautFunctor`:
  tautness of soft analytic functors and induced natural transformations.

## Formalization notes

- `Section5.tex:391–406` (`arXiv:2407.21129v1`) writes
  $(\mathrm{Lan}_I F)(n) = \sum_{f : m \twoheadrightarrow n} F(m)/_\sim$, summing over all
  surjections $f : m \twoheadrightarrow n$ and quotienting $F(m)$ by the stabilizer
  $\{\sigma \in S_m \mid f \circ \sigma = f\}$. Literally read, summing over all surjections rather
  than one representative per $S_m$-orbit overcounts each orbit by $|S_m| /
  |\mathrm{Stab}_{S_m}(f)|$:
  `not_nonempty_equiv_softenSpecies_printed` gives an explicit counterexample (singleton species in
  degree $2$ at $n = 2$, where $(\mathrm{Lan}_I F)(2)$ is a subsingleton while the literal printed
  sum `softenPrintedObj F n` has two distinct summands for $\mathrm{id}$ and the transposition).
  `softenSpeciesObjEquivOrbitQuot` proves the repaired orbit-transversal equivalence summing over
  `Quotient (surjOrbitSetoid m n)`, matching `softenSpeciesObjEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits

section QuotModelAndKanExtension
universe u

/-- Soft analytic functor $\widetilde{G} = \mathrm{Lan}_J G$ associated to a soft species
`G : SoftSpecies.{u}` (`\label{Def-Soft}`, `Section5.tex:340–366`). -/
noncomputable def softAnalyticFunctor (G : SoftSpecies.{u}) : Type u ⥤ Type u :=
  (FiniteSurjection.toType.{u}).lan.obj G

/-- Universal unit natural transformation $G \longrightarrow J \⋙ \widetilde{G}$ of
`softAnalyticFunctor G`. -/
noncomputable def softAnalyticUnit (G : SoftSpecies.{u}) :
    G ⟶ FiniteSurjection.toType.{u} ⋙ softAnalyticFunctor G :=
  (FiniteSurjection.toType.{u}).lanUnit.app G

/-- Left Kan extension witness for `softAnalyticFunctor G` along `FiniteSurjection.toType`. -/
noncomputable instance instIsLeftKanExtensionSoftAnalyticFunctor (G : SoftSpecies.{u}) :
    (softAnalyticFunctor G).IsLeftKanExtension (softAnalyticUnit G) := by
  unfold softAnalyticFunctor softAnalyticUnit; infer_instance

/-- Underlying triple $(n \in \mathbf{Surj}, a \in G(n), f : \mathrm{Fin}\ n \to X)$ for the
explicit quotient presentation of $\widetilde{G}(X)$ (`Section5.tex:411–417`). -/
structure SoftAnalyticTriple (G : SoftSpecies.{u}) (X : Type u) : Type u where
  /-- Finite cardinal indexing the term. -/
  n : FiniteSurjection
  /-- Structure element in `G.obj n`. -/
  a : G.obj n
  /-- Coordinate map `Fin n.len → X`. -/
  f : Fin n.len → X

/-- Single-step surjection relation `(n, a, f) ~ (m, b, g)` when `∃ σ : n ⟶ m, f = g ∘ σ` and
`b = G.map σ a` (`Section5.tex:413–417`). -/
def SoftAnalyticStep {G : SoftSpecies.{u}} {X : Type u} (x y : SoftAnalyticTriple G X) : Prop :=
  ∃ σ : x.n ⟶ y.n, x.f = y.f ∘ σ ∧ y.a = G.map σ x.a

/-- Canonical monic-image equivalence relation on `SoftAnalyticTriple G X`: two triples are
equivalent iff their image factorizations have equal range and intertwine via
`FiniteSurjection.equivFinOfInjective`. -/
def MonoEquivRel (G : SoftSpecies.{u}) (X : Type u) (x y : SoftAnalyticTriple G X) : Prop :=
  ∃ hrange : Set.range (FiniteSurjection.imageIncl x.f) =
      Set.range (FiniteSurjection.imageIncl y.f),
    G.map (FiniteSurjection.equivEquivIso (FiniteSurjection.equivFinOfInjective
      (FiniteSurjection.injective_imageIncl x.f)
      (FiniteSurjection.injective_imageIncl y.f) hrange)).hom
      (G.map (FiniteSurjection.imageSurj x.f) x.a) =
      G.map (FiniteSurjection.imageSurj y.f) y.a

private lemma monoEquivRel_iff_exists_iso {G : SoftSpecies.{u}} {X : Type u}
    (x y : SoftAnalyticTriple G X) :
    MonoEquivRel G X x y ↔
      ∃ σ : FiniteSurjection.imageObj x.f ≅ FiniteSurjection.imageObj y.f,
        FiniteSurjection.imageIncl y.f ∘ σ.hom = FiniteSurjection.imageIncl x.f ∧
        G.map σ.hom (G.map (FiniteSurjection.imageSurj x.f) x.a) =
          G.map (FiniteSurjection.imageSurj y.f) y.a := by
  constructor
  · rintro ⟨hrange, ha⟩
    refine ⟨FiniteSurjection.equivEquivIso (FiniteSurjection.equivFinOfInjective
      (FiniteSurjection.injective_imageIncl x.f)
      (FiniteSurjection.injective_imageIncl y.f) hrange),
      funext (FiniteSurjection.apply_equivFinOfInjective _ _ hrange), ha⟩
  · rintro ⟨σ, hσ, ha⟩
    have hrange : Set.range (FiniteSurjection.imageIncl x.f) =
        Set.range (FiniteSurjection.imageIncl y.f) :=
      (FiniteSurjection.existsUnique_bijection_of_injective_range_eq
        (FiniteSurjection.injective_imageIncl x.f) (FiniteSurjection.injective_imageIncl y.f)).2
        ⟨FiniteSurjection.equivEquivIso.symm σ, hσ, fun _ hτ ↦
          Equiv.ext fun i ↦ FiniteSurjection.injective_imageIncl y.f
            ((congrFun hτ i).trans (congrFun hσ i).symm)⟩
    let σ₀ := FiniteSurjection.equivEquivIso (FiniteSurjection.equivFinOfInjective
      (FiniteSurjection.injective_imageIncl x.f) (FiniteSurjection.injective_imageIncl y.f) hrange)
    have hσeq : σ.hom = σ₀.hom := FiniteSurjection.hom_ext fun i ↦
      FiniteSurjection.injective_imageIncl y.f ((congrFun hσ i).trans
        (FiniteSurjection.apply_equivFinOfInjective _ _ hrange i).symm)
    refine ⟨hrange, ?_⟩
    change G.map σ₀.hom (G.map (FiniteSurjection.imageSurj x.f) x.a) =
      G.map (FiniteSurjection.imageSurj y.f) y.a
    rw [← hσeq]; exact ha

/-- Equivalence witness for `MonoEquivRel`. -/
theorem equivalence_monoEquivRel (G : SoftSpecies.{u}) (X : Type u) :
    Equivalence (MonoEquivRel G X) where
  refl x := (monoEquivRel_iff_exists_iso x x).2
    ⟨Iso.refl _, rfl, by rw [Iso.refl_hom, G.map_id]; rfl⟩
  symm {x y} h := by
    obtain ⟨σ, hσ, ha⟩ := (monoEquivRel_iff_exists_iso x y).1 h
    refine (monoEquivRel_iff_exists_iso y x).2 ⟨σ.symm, funext fun j ↦ ?_, ?_⟩
    · have h1 : FiniteSurjection.imageIncl y.f (σ.hom (σ.inv j)) =
          FiniteSurjection.imageIncl x.f (σ.inv j) := congrFun hσ (σ.inv j)
      have he : σ.hom (σ.inv j) = j := DFunLike.congr_fun σ.inv_hom_id j
      change FiniteSurjection.imageIncl x.f (σ.inv j) = FiniteSurjection.imageIncl y.f j
      rw [← h1, he]
    · have := congrArg (G.map σ.inv) ha
      rw [← G.map_comp_apply, σ.hom_inv_id, G.map_id] at this; exact this.symm
  trans {x y z} hxy hyz := by
    obtain ⟨σ, hσ, ha⟩ := (monoEquivRel_iff_exists_iso x y).1 hxy
    obtain ⟨τ, hτ, hb⟩ := (monoEquivRel_iff_exists_iso y z).1 hyz
    refine (monoEquivRel_iff_exists_iso x z).2 ⟨σ ≪≫ τ,
      funext fun i ↦ (congrFun hτ (σ.hom i)).trans (congrFun hσ i),
      by rw [Iso.trans_hom, G.map_comp_apply, ha, hb]⟩

/-- Setoid on `SoftAnalyticTriple G X` whose quotient presents $\widetilde{G}(X)$. -/
def softAnalyticSetoid (G : SoftSpecies.{u}) (X : Type u) : Setoid (SoftAnalyticTriple G X) where
  r := MonoEquivRel G X; iseqv := equivalence_monoEquivRel G X

/-- Explicit quotient presentation `SoftAnalyticQuot G X` of $\widetilde{G}(X)$. -/
abbrev SoftAnalyticQuot (G : SoftSpecies.{u}) (X : Type u) : Type u :=
  Quotient (softAnalyticSetoid G X)

/-- Constructor `⟦⟨n, a, f⟩⟧` in `SoftAnalyticQuot G X`. -/
def softMk {G : SoftSpecies.{u}} {X : Type u} (n : FiniteSurjection) (a : G.obj n)
    (f : Fin n.len → X) : SoftAnalyticQuot G X :=
  Quotient.mk (softAnalyticSetoid G X) ⟨n, a, f⟩

private lemma monoEquivRel_of_step {G : SoftSpecies.{u}} {X : Type u}
    {x y : SoftAnalyticTriple G X} (h : SoftAnalyticStep x y) : MonoEquivRel G X x y := by
  obtain ⟨σ, hf, ha⟩ := h
  obtain ⟨_, e, ⟨hcomm, hincl⟩, -⟩ :=
    FiniteSurjection.existsUnique_iso_imageObj_of_comp_eq σ hf.symm
  refine (monoEquivRel_iff_exists_iso x y).2 ⟨e, hincl, ?_⟩
  rw [← G.map_comp_apply, hcomm, G.map_comp_apply, ← ha]

/-- Surjection-invariance rule in `SoftAnalyticQuot G X`: if `σ : n ⟶ m`, then
`softMk n a (g ∘ σ) = softMk m (G.map σ a) g`. -/
theorem softMk_comp_surj {G : SoftSpecies.{u}} {X : Type u} {n m : FiniteSurjection}
    (σ : n ⟶ m) (a : G.obj n) (g : Fin m.len → X) :
    softMk n a (g ∘ σ) = softMk m (G.map σ a) g :=
  Quotient.sound (monoEquivRel_of_step ⟨σ, rfl, rfl⟩)

/-- Canonical image-factorization identity in `SoftAnalyticQuot G X` (`\label{Prop-GTilde}` (1)):
every class `[n, a, f]` equals `[imageObj f, G.map (imageSurj f) a, imageIncl f]`. -/
theorem softMk_eq_image {G : SoftSpecies.{u}} {X : Type u} (n : FiniteSurjection)
    (a : G.obj n) (f : Fin n.len → X) :
    softMk n a f = softMk (FiniteSurjection.imageObj f) (G.map (FiniteSurjection.imageSurj f) a)
      (FiniteSurjection.imageIncl f) := by
  have hf := FiniteSurjection.imageIncl_comp_imageSurj f
  conv_lhs => rw [← hf]
  exact softMk_comp_surj (FiniteSurjection.imageSurj f) a (FiniteSurjection.imageIncl f)

/-- `MonoEquivRel G X` coincides with `EqvGen SoftAnalyticStep` (`Section5.tex:413–446,
561–642`). -/
theorem monoEquivRel_iff_eqvGen_step {G : SoftSpecies.{u}} {X : Type u}
    (x y : SoftAnalyticTriple G X) :
    MonoEquivRel G X x y ↔ Relation.EqvGen SoftAnalyticStep x y := by
  constructor
  · intro h
    obtain ⟨σ, hσ, ha⟩ := (monoEquivRel_iff_exists_iso x y).1 h
    have hx : Relation.EqvGen SoftAnalyticStep x
        ⟨FiniteSurjection.imageObj x.f, G.map (FiniteSurjection.imageSurj x.f) x.a,
          FiniteSurjection.imageIncl x.f⟩ :=
      Relation.EqvGen.rel _ _ ⟨FiniteSurjection.imageSurj x.f,
        (FiniteSurjection.imageIncl_comp_imageSurj x.f).symm, rfl⟩
    have hxy : Relation.EqvGen SoftAnalyticStep
        ⟨FiniteSurjection.imageObj x.f, G.map (FiniteSurjection.imageSurj x.f) x.a,
          FiniteSurjection.imageIncl x.f⟩
        ⟨FiniteSurjection.imageObj y.f, G.map (FiniteSurjection.imageSurj y.f) y.a,
          FiniteSurjection.imageIncl y.f⟩ :=
      Relation.EqvGen.rel _ _ ⟨σ.hom, hσ.symm, ha.symm⟩
    have hy : Relation.EqvGen SoftAnalyticStep
        ⟨FiniteSurjection.imageObj y.f, G.map (FiniteSurjection.imageSurj y.f) y.a,
          FiniteSurjection.imageIncl y.f⟩ y :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨FiniteSurjection.imageSurj y.f,
        (FiniteSurjection.imageIncl_comp_imageSurj y.f).symm, rfl⟩)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hx hxy) hy
  · intro h
    exact @Relation.EqvGen.rec _ SoftAnalyticStep (fun a b _ ↦ MonoEquivRel G X a b)
      (fun _ _ hstep ↦ monoEquivRel_of_step hstep) (fun z ↦ (equivalence_monoEquivRel G X).refl z)
      (fun _ _ _ ih ↦ (equivalence_monoEquivRel G X).symm ih)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ (equivalence_monoEquivRel G X).trans ih₁ ih₂) x y h

/-- Functorial transport of `MonoEquivRel` along step-preserving maps of triples. -/
theorem monoEquivRel_map {G H : SoftSpecies.{u}} {X Y : Type u}
    (fn : SoftAnalyticTriple G X → SoftAnalyticTriple H Y)
    (hstep : ∀ a b, SoftAnalyticStep a b → SoftAnalyticStep (fn a) (fn b))
    {x y : SoftAnalyticTriple G X} (h : MonoEquivRel G X x y) :
    MonoEquivRel H Y (fn x) (fn y) :=
  (monoEquivRel_iff_eqvGen_step _ _).2 <|
    @Relation.EqvGen.rec _ SoftAnalyticStep
      (fun a b _ ↦ Relation.EqvGen SoftAnalyticStep (fn a) (fn b))
      (fun a b hab ↦ Relation.EqvGen.rel _ _ (hstep a b hab)) (fun _ ↦ Relation.EqvGen.refl _)
      (fun _ _ _ ih ↦ Relation.EqvGen.symm _ _ ih)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ Relation.EqvGen.trans _ _ _ ih₁ ih₂)
      x y ((monoEquivRel_iff_eqvGen_step x y).1 h)

/-- Explicit quotient functor $X \mapsto \mathrm{SoftAnalyticQuot}\ G\ X$ for a soft species `G`. -/
def softAnalyticQuotFunctor (G : SoftSpecies.{u}) : Type u ⥤ Type u where
  obj X := SoftAnalyticQuot G X
  map {X Y} φ := ↾Quotient.map (fun t ↦ ⟨t.n, t.a, φ ∘ t.f⟩)
    (fun _ _ h ↦ monoEquivRel_map (G := G) (H := G) (X := X) (Y := Y)
      (fun t ↦ ⟨t.n, t.a, φ ∘ t.f⟩)
      (fun _ _ ⟨σ, hf, ha⟩ ↦ ⟨σ, by ext i; exact congrArg φ (congrFun hf i), ha⟩) h)
  map_id _ := by ext q; induction q using Quotient.inductionOn'; rfl
  map_comp _ _ := by ext q; induction q using Quotient.inductionOn'; rfl

/-- Object evaluation of `softAnalyticQuotFunctor`. -/
lemma softAnalyticQuotFunctor_obj (G : SoftSpecies.{u}) (X : Type u) :
    (softAnalyticQuotFunctor G).obj X = SoftAnalyticQuot G X := rfl

/-- Morphism evaluation on `softMk` in `softAnalyticQuotFunctor`. -/
@[simp, grind =] lemma softAnalyticQuotFunctor_map_mk (G : SoftSpecies.{u}) {X Y : Type u}
    (φ : X ⟶ Y) (n : FiniteSurjection) (a : G.obj n) (f : Fin n.len → X) :
    (softAnalyticQuotFunctor G).map φ (softMk n a f) = softMk n a (φ ∘ f) := rfl

/-- Naturality of `softAnalyticQuotFunctor` in `G : SoftSpecies.{u}`. -/
def softAnalyticQuotMap {G H : SoftSpecies.{u}} (t : G ⟶ H) :
    softAnalyticQuotFunctor G ⟶ softAnalyticQuotFunctor H where
  app X := ↾Quotient.map (fun p ↦ ⟨p.n, t.app p.n p.a, p.f⟩)
    (fun _ _ h ↦ monoEquivRel_map (G := G) (H := H) (X := X) (Y := X)
      (fun p ↦ ⟨p.n, t.app p.n p.a, p.f⟩)
      (fun a b ⟨σ, hf, ha⟩ ↦ ⟨σ, hf, by
        change t.app b.n b.a = H.map σ (t.app a.n a.a)
        rw [ha]; exact NatTrans.naturality_apply t σ a.a⟩) h)
  naturality {_ _} _ := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using Quotient.inductionOn'; rfl

/-- Component evaluation of `softAnalyticQuotMap`. -/
@[simp, grind =] lemma softAnalyticQuotMap_app_mk {G H : SoftSpecies.{u}} (t : G ⟶ H)
    (X : Type u) (n : FiniteSurjection) (a : G.obj n) (f : Fin n.len → X) :
    (softAnalyticQuotMap t).app X (softMk n a f) = softMk n (t.app n a) f := rfl

/-- Universal unit `G ⟶ FiniteSurjection.toType ⋙ softAnalyticQuotFunctor G`. -/
def softAnalyticQuotUnit (G : SoftSpecies.{u}) :
    G ⟶ FiniteSurjection.toType.{u} ⋙ softAnalyticQuotFunctor G where
  app n := ↾fun a ↦ softMk n a ULift.up
  naturality {_ _} σ := ConcreteCategory.hom_ext _ _ fun a ↦ by
    change softMk _ (G.map σ a) ULift.up = softMk _ a ((↾fun x ↦ ULift.up (σ x.down)) ∘ ULift.up)
    exact (softMk_comp_surj σ a ULift.up).symm

private lemma softAnalyticQuot_desc_wellDefined {G : SoftSpecies.{u}} (H : Type u ⥤ Type u)
    (α : G ⟶ FiniteSurjection.toType.{u} ⋙ H) (X : Type u)
    {x y : SoftAnalyticTriple G X} (h : MonoEquivRel G X x y) :
    H.map (↾fun i : FiniteSurjection.toType.{u}.obj x.n ↦ x.f i.down) (α.app x.n x.a) =
      H.map (↾fun i : FiniteSurjection.toType.{u}.obj y.n ↦ y.f i.down) (α.app y.n y.a) :=
  @Relation.EqvGen.rec _ SoftAnalyticStep
    (fun a b _ ↦ H.map (↾fun i : FiniteSurjection.toType.{u}.obj a.n ↦ a.f i.down)
        (α.app a.n a.a) =
      H.map (↾fun i : FiniteSurjection.toType.{u}.obj b.n ↦ b.f i.down) (α.app b.n b.a))
    (fun p q ⟨σ, hf, ha⟩ ↦ by
      have h1 : H.map (↾fun i : FiniteSurjection.toType.{u}.obj q.n ↦ q.f i.down)
            (α.app q.n q.a) =
          H.map (↾fun i : FiniteSurjection.toType.{u}.obj q.n ↦ q.f i.down)
            (H.map (FiniteSurjection.toType.{u}.map σ) (α.app p.n p.a)) := by
        rw [ha, NatTrans.naturality_apply α σ p.a]; rfl
      have h2 : H.map (↾fun i : FiniteSurjection.toType.{u}.obj q.n ↦ q.f i.down)
            (H.map (FiniteSurjection.toType.{u}.map σ) (α.app p.n p.a)) =
          H.map (↾fun i : FiniteSurjection.toType.{u}.obj p.n ↦ p.f i.down) (α.app p.n p.a) :=
        (H.map_comp_apply (FiniteSurjection.toType.{u}.map σ) _ (α.app p.n p.a)).symm.trans
          (congrArg (fun k : FiniteSurjection.toType.{u}.obj p.n ⟶ X ↦ H.map k (α.app p.n p.a))
            (ConcreteCategory.hom_ext _ _ fun ⟨i⟩ ↦ (congrFun hf i).symm))
      exact h2.symm.trans h1.symm)
    (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    x y ((monoEquivRel_iff_eqvGen_step x y).1 h)

/-- Exhibit `softAnalyticQuotFunctor G` as a left Kan extension of `G` along
`FiniteSurjection.toType`. -/
theorem isLeftKanExtensionSoftAnalyticQuot (G : SoftSpecies.{u}) :
    (softAnalyticQuotFunctor G).IsLeftKanExtension (softAnalyticQuotUnit G) where
  nonempty_isUniversal := ⟨Limits.IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk
      { app := fun X ↦ ↾Quotient.lift
          (fun t ↦ s.right.map
            (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ t.f i.down) (s.hom.app t.n t.a))
          (fun _ _ h ↦ softAnalyticQuot_desc_wellDefined s.right s.hom X h)
        naturality := fun {X Y} φ ↦ ConcreteCategory.hom_ext _ _ fun (q : SoftAnalyticQuot G X) ↦ by
          induction q using Quotient.inductionOn' with
          | h t =>
            change s.right.map (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ φ (t.f i.down))
              (s.hom.app t.n t.a) = s.right.map φ (s.right.map
                (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ t.f i.down) (s.hom.app t.n t.a))
            rw [← s.right.map_comp_apply]; rfl }
      (by ext n a
          change s.right.map (𝟙 (FiniteSurjection.toType.{u}.obj n)) (s.hom.app n a) =
            s.hom.app n a
          rw [s.right.map_id]; rfl))
    (fun s m ↦ StructuredArrow.ext _ _ <| by
      ext X (q : SoftAnalyticQuot G X)
      induction q using Quotient.inductionOn' with
      | h t =>
        have hcomp := NatTrans.naturality_apply m.right
          (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ t.f i.down)
          ((softAnalyticQuotUnit G).app t.n t.a)
        have hunit : m.right.app (FiniteSurjection.toType.{u}.obj t.n)
            ((softAnalyticQuotUnit G).app t.n t.a) = s.hom.app t.n t.a :=
          ConcreteCategory.congr_hom (congr_app m.w t.n) t.a
        change m.right.app X ((softAnalyticQuotFunctor G).map
            (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ t.f i.down)
            ((softAnalyticQuotUnit G).app t.n t.a)) =
          s.right.map (↾fun i : FiniteSurjection.toType.{u}.obj t.n ↦ t.f i.down)
            (s.hom.app t.n t.a)
        exact hcomp.trans (congrArg (s.right.map _) hunit))⟩

/-- Natural isomorphism `softAnalyticFunctor G ≅ softAnalyticQuotFunctor G` connecting the Kan
extension definition $\widetilde{G} = \mathrm{Lan}_J G$ with the explicit quotient model. -/
noncomputable def softAnalyticIsoQuot (G : SoftSpecies.{u}) :
    softAnalyticFunctor G ≅ softAnalyticQuotFunctor G :=
  let := isLeftKanExtensionSoftAnalyticQuot G
  { hom := (softAnalyticFunctor G).descOfIsLeftKanExtension (softAnalyticUnit G)
      (softAnalyticQuotFunctor G) (softAnalyticQuotUnit G)
    inv := (softAnalyticQuotFunctor G).descOfIsLeftKanExtension (softAnalyticQuotUnit G)
      (softAnalyticFunctor G) (softAnalyticUnit G)
    hom_inv_id := (softAnalyticFunctor G).hom_ext_of_isLeftKanExtension (softAnalyticUnit G) _ _
      (by simp)
    inv_hom_id := (softAnalyticQuotFunctor G).hom_ext_of_isLeftKanExtension
      (softAnalyticQuotUnit G) _ _ (by simp) }

/-- Compatibility of `softAnalyticIsoQuot` with the universal units. -/
@[reassoc (attr := simp)]
lemma softAnalyticUnit_comp_softAnalyticIsoQuot_hom (G : SoftSpecies.{u}) :
    softAnalyticUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} (softAnalyticIsoQuot G).hom =
      softAnalyticQuotUnit G :=
  (softAnalyticFunctor G).descOfIsLeftKanExtension_fac (softAnalyticUnit G)
    (softAnalyticQuotFunctor G) (softAnalyticQuotUnit G)

/-- Compatibility of `(softAnalyticIsoQuot G).inv` with the universal units. -/
@[reassoc (attr := simp)]
lemma softAnalyticQuotUnit_comp_softAnalyticIsoQuot_inv (G : SoftSpecies.{u}) :
    softAnalyticQuotUnit G ≫ whiskerLeft FiniteSurjection.toType.{u} (softAnalyticIsoQuot G).inv =
      softAnalyticUnit G := by
  let := isLeftKanExtensionSoftAnalyticQuot G
  exact (softAnalyticQuotFunctor G).descOfIsLeftKanExtension_fac (softAnalyticQuotUnit G)
    (softAnalyticFunctor G) (softAnalyticUnit G)

/-- Naturality of `softAnalyticIsoQuot` with respect to morphisms `t : G ⟶ H` of soft species. -/
lemma softAnalyticIsoQuot_naturality {G H : SoftSpecies.{u}} (t : G ⟶ H) :
    (FiniteSurjection.toType.{u}).lan.map t ≫ (softAnalyticIsoQuot H).hom =
      (softAnalyticIsoQuot G).hom ≫ softAnalyticQuotMap t := by
  refine (softAnalyticFunctor G).hom_ext_of_isLeftKanExtension (softAnalyticUnit G) _ _ ?_
  ext n a
  have h1 := ConcreteCategory.congr_hom
    (congr_app ((FiniteSurjection.toType.{u}).lanUnit.naturality t) n) a
  have h2 : (softAnalyticIsoQuot H).hom.app (FiniteSurjection.toType.{u}.obj n)
      ((softAnalyticUnit H).app n (t.app n a)) = (softAnalyticQuotUnit H).app n (t.app n a) :=
    ConcreteCategory.congr_hom (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom H) n)
      (t.app n a)
  have h3 : (softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n)
      ((softAnalyticUnit G).app n a) = (softAnalyticQuotUnit G).app n a :=
    ConcreteCategory.congr_hom (congr_app (softAnalyticUnit_comp_softAnalyticIsoQuot_hom G) n) a
  have hnat : ((FiniteSurjection.toType.{u}).lan.map t).app (FiniteSurjection.toType.{u}.obj n)
      ((softAnalyticUnit G).app n a) = (softAnalyticUnit H).app n (t.app n a) := h1.symm
  change (softAnalyticIsoQuot H).hom.app (FiniteSurjection.toType.{u}.obj n)
      (((FiniteSurjection.toType.{u}).lan.map t).app (FiniteSurjection.toType.{u}.obj n)
        ((softAnalyticUnit G).app n a)) =
    (softAnalyticQuotMap t).app (FiniteSurjection.toType.{u}.obj n)
      ((softAnalyticIsoQuot G).hom.app (FiniteSurjection.toType.{u}.obj n)
        ((softAnalyticUnit G).app n a))
  rw [hnat, h2, h3]; rfl

/-- Coend bifunctor $\mathbf{Surj}^{\mathrm{op}} \times \mathbf{Surj} \to \mathbf{Set}$ sending
`(op m, n)` to `(Fin m.len → X) × G.obj n` (`Section5.tex:349`). -/
def softAnalyticBifunctor (G : SoftSpecies.{u}) (X : Type u) :
    FiniteSurjectionᵒᵖ ⥤ FiniteSurjection ⥤ Type u where
  obj m :=
    { obj := fun n ↦ (Fin m.unop.len → X) × G.obj n
      map := fun {n₁ n₂} σ ↦ TypeCat.ofHom (X := (Fin m.unop.len → X) × G.obj n₁)
        (Y := (Fin m.unop.len → X) × G.obj n₂) (fun p ↦ (p.1, G.map σ p.2))
      map_id := fun n ↦ ConcreteCategory.hom_ext (C := Type u) _ _ (fun p ↦
        Prod.ext rfl (ConcreteCategory.congr_hom (G.map_id n) p.2))
      map_comp := fun f g ↦ ConcreteCategory.hom_ext (C := Type u) _ _ (fun p ↦
        Prod.ext rfl (ConcreteCategory.congr_hom (G.map_comp f g) p.2)) }
  map {m₁ m₂} τ :=
    { app := fun n ↦ TypeCat.ofHom (X := (Fin m₁.unop.len → X) × G.obj n)
        (Y := (Fin m₂.unop.len → X) × G.obj n) (fun p ↦ (p.1 ∘ τ.unop, p.2))
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext (C := Type u) _ _ fun _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object evaluation of `softAnalyticBifunctor`. -/
@[simp] lemma softAnalyticBifunctor_obj_obj (G : SoftSpecies.{u}) (X : Type u)
    (m : FiniteSurjectionᵒᵖ) (n : FiniteSurjection) :
    ((softAnalyticBifunctor G X).obj m).obj n = ((Fin m.unop.len → X) × G.obj n) := rfl

/-- Coend isomorphism $\widetilde{G}(X) \cong \int^{n \in \mathbf{Surj}} X^n \times G(n)$
(`Section5.tex:349`). -/
noncomputable def softAnalyticObjIsoCoend (G : SoftSpecies.{u}) (X : Type u) :
    (softAnalyticFunctor G).obj X ≅ Limits.Types.coend (softAnalyticBifunctor G X) := by
  let toCoend : SoftAnalyticQuot G X → Limits.Types.coend (softAnalyticBifunctor G X) :=
    Quotient.lift (fun t ↦ Quot.mk _ ⟨t.n, (t.f, t.a)⟩) fun x y h ↦
      @Relation.EqvGen.rec _ SoftAnalyticStep
        (fun (a b : SoftAnalyticTriple G X) _ ↦
          Quot.mk (Limits.Types.coendRel (softAnalyticBifunctor G X)) ⟨a.n, (a.f, a.a)⟩ =
            Quot.mk (Limits.Types.coendRel (softAnalyticBifunctor G X)) ⟨b.n, (b.f, b.a)⟩)
        (fun p q ⟨σ, hf, ha⟩ ↦ Quot.sound ((Limits.Types.coendRel_iff (softAnalyticBifunctor G X)
          p.n q.n (p.f, p.a) (q.f, q.a)).2
          ⟨σ, (q.f, p.a), Prod.ext hf.symm rfl, Prod.ext rfl ha.symm⟩))
        (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
        x y ((monoEquivRel_iff_eqvGen_step x y).1 h)
  let ofCoend : Limits.Types.coend (softAnalyticBifunctor G X) → SoftAnalyticQuot G X :=
    Quot.lift (fun p ↦ softMk p.1 p.2.2 p.2.1) fun _ _ hpq ↦ by
      rcases hpq with ⟨σ, y⟩; exact softMk_comp_surj σ y.2 y.1
  let e : SoftAnalyticQuot G X ≃ Limits.Types.coend (softAnalyticBifunctor G X) :=
    ⟨toCoend, ofCoend, Quotient.ind fun _ ↦ rfl, fun q ↦ Quot.inductionOn q fun ⟨_, _⟩ ↦ rfl⟩
  exact (softAnalyticIsoQuot G).app X ≪≫ e.toIso

end QuotModelAndKanExtension

section PropGTildeAndObjectFormula
universe u

/-- Proposition (`\label{Prop-GTilde}` (1)): every element of `SoftAnalyticQuot G X` has a
representative `(n, a, f)` with `Function.Injective f`. -/
theorem exists_injective_rep (G : SoftSpecies.{u}) (X : Type u) (q : SoftAnalyticQuot G X) :
    ∃ (n : FiniteSurjection) (a : G.obj n) (f : Fin n.len → X),
      Function.Injective f ∧ q = softMk n a f := by
  induction q using Quotient.inductionOn' with
  | h t =>
    exact ⟨FiniteSurjection.imageObj t.f, G.map (FiniteSurjection.imageSurj t.f) t.a,
      FiniteSurjection.imageIncl t.f, FiniteSurjection.injective_imageIncl t.f,
      softMk_eq_image t.n t.a t.f⟩

/-- Proposition (`\label{Prop-GTilde}` (2)): two monic representatives `(n, a, f)` and `(m, b, g)`
(`Function.Injective f`, `Function.Injective g`) are equal in `SoftAnalyticQuot G X` iff `n = m`
and there exists a bijection `σ : Fin n.len ≃ Fin m.len` with `f = g ∘ σ` and
`b = G.map (FiniteSurjection.equivEquivIso σ).hom a`. -/
theorem softMk_eq_iff_of_injective {G : SoftSpecies.{u}} {X : Type u} {n m : FiniteSurjection}
    (a : G.obj n) (b : G.obj m) {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    softMk n a f = softMk m b g ↔
      n = m ∧ ∃ σ : Fin n.len ≃ Fin m.len,
        f = g ∘ σ ∧ b = G.map (FiniteSurjection.equivEquivIso σ).hom a := by
  constructor
  · intro h
    obtain ⟨σ, hσ, ha⟩ := (monoEquivRel_iff_exists_iso ⟨n, a, f⟩ ⟨m, b, g⟩).1 (Quotient.exact h)
    have : IsIso (FiniteSurjection.imageSurj f) :=
      (FiniteSurjection.isIso_imageSurj_iff_injective f).2 hf
    have : IsIso (FiniteSurjection.imageSurj g) :=
      (FiniteSurjection.isIso_imageSurj_iff_injective g).2 hg
    let isoN : n ≅ FiniteSurjection.imageObj f := asIso (FiniteSurjection.imageSurj f)
    let isoM : m ≅ FiniteSurjection.imageObj g := asIso (FiniteSurjection.imageSurj g)
    let isoNM : n ≅ m := isoN ≪≫ σ ≪≫ isoM.symm
    let τ : Fin n.len ≃ Fin m.len := FiniteSurjection.equivEquivIso.symm isoNM
    refine ⟨FiniteSurjection.skeletal ⟨isoNM⟩, τ, funext fun i ↦ ?_, ?_⟩
    · have hτi : τ i = isoM.inv (σ.hom (isoN.hom i)) := rfl
      have h1 : FiniteSurjection.imageIncl g (FiniteSurjection.imageSurj g (τ i)) = g (τ i) :=
        FiniteSurjection.imageIncl_imageSurj_apply g (τ i)
      have h2 : FiniteSurjection.imageSurj g (isoM.inv (σ.hom (isoN.hom i))) = σ.hom (isoN.hom i) :=
        DFunLike.congr_fun isoM.inv_hom_id _
      have h3 : FiniteSurjection.imageIncl g (σ.hom (isoN.hom i)) =
          FiniteSurjection.imageIncl f (isoN.hom i) := congrFun hσ (isoN.hom i)
      change f i = g (τ i)
      rw [← h1, hτi, h2, h3]; exact (FiniteSurjection.imageIncl_imageSurj_apply f i).symm
    · have hτhom : (FiniteSurjection.equivEquivIso τ).hom =
          FiniteSurjection.imageSurj f ≫ σ.hom ≫ isoM.inv := rfl
      rw [hτhom, G.map_comp_apply, G.map_comp_apply, ha, ← G.map_comp_apply]
      change b = G.map (isoM.hom ≫ isoM.inv) b; rw [isoM.hom_inv_id, G.map_id]; rfl
  · rintro ⟨_, σ, rfl, rfl⟩
    exact softMk_comp_surj (FiniteSurjection.equivEquivIso σ).hom a g

/-- Proposition (`\label{Prop-GTilde}` (3)): on `softAnalyticQuotFunctor G`, the action of
`φ : X → Y` on `[n, a, f]` is given by image factorization of `φ ∘ f`. -/
theorem softAnalyticQuotFunctor_map_eq_image {G : SoftSpecies.{u}} {X Y : Type u} (φ : X → Y)
    (n : FiniteSurjection) (a : G.obj n) (f : Fin n.len → X) :
    (softAnalyticQuotFunctor G).map (↾φ) (softMk n a f) =
      softMk (FiniteSurjection.imageObj (φ ∘ f))
        (G.map (FiniteSurjection.imageSurj (φ ∘ f)) a) (FiniteSurjection.imageIncl (φ ∘ f)) :=
  softMk_eq_image n a (φ ∘ f)

/-- Proposition (`\label{Prop-GTilde}` (4a)): `softAnalyticQuotFunctor G` preserves monomorphisms
(injective maps). -/
theorem injective_softAnalyticQuotFunctor_map {G : SoftSpecies.{u}} {X Y : Type u} {φ : X → Y}
    (hφ : Function.Injective φ) :
    Function.Injective ((softAnalyticQuotFunctor G).map (↾φ)) := by
  intro (q₁ : SoftAnalyticQuot G X) (q₂ : SoftAnalyticQuot G X) h
  obtain ⟨n, a, f, hf, rfl⟩ := exists_injective_rep G X q₁
  obtain ⟨m, b, g, hg, rfl⟩ := exists_injective_rep G X q₂
  have h' : softMk n a (φ ∘ f) = softMk m b (φ ∘ g) := h
  obtain ⟨hnm, σ, hcomp, ha⟩ := (softMk_eq_iff_of_injective a b (hφ.comp hf) (hφ.comp hg)).1 h'
  exact (softMk_eq_iff_of_injective a b hf hg).2
    ⟨hnm, σ, funext fun i ↦ hφ (congrFun hcomp i), ha⟩

/-- Proposition (`\label{Prop-GTilde}` (4b)): for injective `φ : X → Y` and monic
`g : Fin m.len → Y`, `softMk m b g ∈ Set.range ((softAnalyticQuotFunctor G).map (↾φ))` iff `g`
factors through `φ`. -/
theorem mem_range_softAnalyticQuotFunctor_map_iff {G : SoftSpecies.{u}} {X Y : Type u}
    {φ : X → Y} (hφ : Function.Injective φ) {m : FiniteSurjection} (b : G.obj m)
    {g : Fin m.len → Y} (hg : Function.Injective g) :
    softMk m b g ∈ Set.range ((softAnalyticQuotFunctor G).map (↾φ)) ↔
      ∃ f : Fin m.len → X, φ ∘ f = g := by
  constructor
  · rintro ⟨(q : SoftAnalyticQuot G X), hq⟩
    obtain ⟨n, a, f₀, hf₀, rfl⟩ := exists_injective_rep G X q
    have hq' : softMk n a (φ ∘ f₀) = softMk m b g := hq
    obtain ⟨_, σ, hcomp, -⟩ := (softMk_eq_iff_of_injective a b (hφ.comp hf₀) hg).1 hq'
    refine ⟨f₀ ∘ σ.symm, funext fun j ↦ ?_⟩
    exact (congrFun hcomp (σ.symm j)).trans (congrArg g (σ.apply_symm_apply j))
  · rintro ⟨f, hf⟩
    exact ⟨softMk m b f, by change softMk m b (φ ∘ f) = softMk m b g; rw [hf]⟩

/-- Alternative range characterization in terms of `Set.range g ⊆ Set.range φ`. -/
theorem mem_range_softAnalyticQuotFunctor_map_iff_range_subset {G : SoftSpecies.{u}}
    {X Y : Type u} {φ : X → Y} (hφ : Function.Injective φ) {m : FiniteSurjection}
    (b : G.obj m) {g : Fin m.len → Y} (hg : Function.Injective g) :
    softMk m b g ∈ Set.range ((softAnalyticQuotFunctor G).map (↾φ)) ↔
      Set.range g ⊆ Set.range φ := by
  rw [mem_range_softAnalyticQuotFunctor_map_iff hφ b hg]
  refine ⟨fun ⟨f, hf⟩ y ⟨j, hy⟩ ↦ ⟨f j, by rw [← hy, ← hf]; rfl⟩, fun hsub ↦ ?_⟩
  classical
  exact ⟨fun j ↦ (hsub (Set.mem_range_self j)).choose,
    funext fun j ↦ (hsub (Set.mem_range_self j)).choose_spec⟩

/-- Orbit setoid on `G(mk n) × (Fin n ↪ X)` under `S_n` (`Section5.tex:721–723`). -/
def monoOrbitSetoid (G : SoftSpecies.{u}) (n : ℕ) (X : Type u) :
    Setoid (G.obj (.mk n) × (Fin n ↪ X)) where
  r p q := ∃ σ : Equiv.Perm (Fin n),
    (p.2 : Fin n → X) = q.2 ∘ σ ∧ q.1 = G.map (FiniteSurjection.equivEquivIso σ).hom p.1
  iseqv :=
    { refl p := ⟨1, rfl, by
        have h1 : (FiniteSurjection.equivEquivIso (1 : Equiv.Perm (Fin n))).hom =
            𝟙 (FiniteSurjection.mk n) := rfl
        rw [h1, G.map_id]; rfl⟩
      symm := by
        rintro p q ⟨σ, h1, h2⟩
        refine ⟨σ⁻¹, funext fun j ↦ ?_, ?_⟩
        · exact (congrArg q.2 (σ.apply_symm_apply j)).symm.trans (congrFun h1 (σ⁻¹ j)).symm
        · have he : (FiniteSurjection.equivEquivIso σ).hom ≫
              (FiniteSurjection.equivEquivIso σ⁻¹).hom = 𝟙 (FiniteSurjection.mk n) :=
            FiniteSurjection.hom_ext fun i ↦ show σ⁻¹ (σ i) = i from σ.symm_apply_apply i
          rw [h2, ← G.map_comp_apply, he, G.map_id]; rfl
      trans := by
        rintro p q r ⟨σ, hpq, hapq⟩ ⟨τ, hqr, haqr⟩
        refine ⟨τ * σ, funext fun i ↦ (congrFun hpq i).trans (congrFun hqr (σ i)), ?_⟩
        have hcomp : (FiniteSurjection.equivEquivIso (τ * σ)).hom =
            (FiniteSurjection.equivEquivIso σ).hom ≫ (FiniteSurjection.equivEquivIso τ).hom := by
          ext i; rfl
        rw [hcomp, G.map_comp_apply, ← hapq, haqr] }

private lemma sigmaMonoOrbit_mk_eq {G : SoftSpecies.{u}} {n m : ℕ} {X : Type u}
    (h : n = m) (a : G.obj (.mk n)) (b : G.obj (.mk m)) (f : Fin n ↪ X) (g : Fin m ↪ X)
    (σ : Fin n ≃ Fin m) (hfg : (f : Fin n → X) = g ∘ σ)
    (hab : b = G.map (FiniteSurjection.equivEquivIso σ).hom a) :
    (⟨n, Quotient.mk (monoOrbitSetoid G n X) (a, f)⟩ :
      Σ k : ℕ, Quotient (monoOrbitSetoid G k X)) =
      ⟨m, Quotient.mk (monoOrbitSetoid G m X) (b, g)⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨σ, hfg, hab⟩))

/-- Explicit object formula $\widetilde{G}(X) \simeq \sum_{n=0}^\infty (G(n) \times
\mathrm{Mono}(n, X)) / S_n$ (`Section5.tex:721–723`). -/
noncomputable def softAnalyticObjEquivSigmaMonoOrbit (G : SoftSpecies.{u}) (X : Type u) :
    (softAnalyticFunctor G).obj X ≃ Σ n : ℕ, Quotient (monoOrbitSetoid G n X) := by
  let invLift (p : Σ k : ℕ, Quotient (monoOrbitSetoid G k X)) : SoftAnalyticQuot G X :=
    Quotient.lift (fun r : G.obj (.mk p.1) × (Fin p.1 ↪ X) ↦ softMk (.mk p.1) r.1 r.2)
      (fun r₁ r₂ h ↦ by
        obtain ⟨σ, h1, h2⟩ := h
        exact (softMk_eq_iff_of_injective r₁.1 r₂.1 r₁.2.2 r₂.2.2).2 ⟨rfl, σ, h1, h2⟩) p.2
  have eQ : SoftAnalyticQuot G X ≃ Σ n : ℕ, Quotient (monoOrbitSetoid G n X) :=
    { toFun := Quotient.lift
        (fun t ↦ ⟨(FiniteSurjection.imageObj t.f).len, Quotient.mk _
          (G.map (FiniteSurjection.imageSurj t.f) t.a,
            ⟨FiniteSurjection.imageIncl t.f, FiniteSurjection.injective_imageIncl t.f⟩)⟩)
        fun x y h ↦ by
          obtain ⟨σ, hσ, ha⟩ := (monoEquivRel_iff_exists_iso x y).1 h
          have hlen := congrArg FiniteSurjection.len (FiniteSurjection.skeletal ⟨σ⟩)
          exact sigmaMonoOrbit_mk_eq hlen _ _ _ _ (FiniteSurjection.equivEquivIso.symm σ)
            hσ.symm ha.symm
      invFun := invLift
      left_inv := fun q ↦ by
        obtain ⟨n, a, f, hf, rfl⟩ := exists_injective_rep G X q
        have : IsIso (FiniteSurjection.imageSurj f) :=
          (FiniteSurjection.isIso_imageSurj_iff_injective f).2 hf
        exact (softMk_eq_image n a f).symm
      right_inv := fun ⟨n, q⟩ ↦ by
        induction q using Quotient.inductionOn' with
        | h r =>
          have : IsIso (FiniteSurjection.imageSurj (r.2 : Fin n → X)) :=
            (FiniteSurjection.isIso_imageSurj_iff_injective (r.2 : Fin n → X)).2 r.2.2
          let iso : FiniteSurjection.imageObj (r.2 : Fin n → X) ≅ FiniteSurjection.mk n :=
            (asIso (FiniteSurjection.imageSurj (r.2 : Fin n → X))).symm
          have hlen := congrArg FiniteSurjection.len (FiniteSurjection.skeletal ⟨iso⟩)
          refine sigmaMonoOrbit_mk_eq hlen _ _ _ _ (FiniteSurjection.equivEquivIso.symm iso)
            (funext fun j ↦ ?_) ?_
          · have hij : FiniteSurjection.imageSurj (r.2 : Fin n → X) (iso.hom j) = j :=
              DFunLike.congr_fun (asIso (FiniteSurjection.imageSurj (r.2 : Fin n → X))).inv_hom_id j
            change FiniteSurjection.imageIncl (r.2 : Fin n → X) j = r.2 (iso.hom j)
            exact (congrArg (FiniteSurjection.imageIncl (r.2 : Fin n → X)) hij.symm).trans
              (FiniteSurjection.imageIncl_imageSurj_apply (r.2 : Fin n → X) (iso.hom j))
          · change r.1 = G.map iso.hom (G.map (FiniteSurjection.imageSurj (r.2 : Fin n → X)) r.1)
            rw [← G.map_comp_apply]; change r.1 = G.map (iso.inv ≫ iso.hom) r.1
            rw [iso.inv_hom_id, G.map_id]; rfl }
  exact ((softAnalyticIsoQuot G).app X).toEquiv.trans eQ

end PropGTildeAndObjectFormula

section SpeciesSofteningAndPowerSeries
universe u

/-- Softening $\mathrm{Lan}_I F$ of a Joyal species `F : Species.{u}` along
`FiniteSurjection.ofBijection` (`Section5.tex:371–388`). -/
noncomputable def softenSpecies (F : Species.{u}) : SoftSpecies.{u} :=
  FiniteSurjection.ofBijection.lan.obj F

/-- Left Kan extension composition law: $\widetilde{\mathrm{Lan}_I F} \cong \widetilde{F}$
(`Section5.tex:371–388`). -/
noncomputable def softAnalyticSoftenIso (F : Species.{u}) :
    softAnalyticFunctor (softenSpecies F) ≅ analyticFunctor F := by
  let I := FiniteSurjection.ofBijection
  let J := FiniteSurjection.toType.{u}
  let e₂ := LeftExtension.mk (J.lan.obj (I.lan.obj F)) (J.lanUnit.app (I.lan.obj F))
  let pasted := (LeftExtension.precomp₂ J (I.lanUnit.app F)).obj e₂
  have hUniv : pasted.IsUniversal := LeftExtension.isUniversalPrecomp₂ (I.lanUnit.app F)
    ((I.lan.obj F).isUniversalOfIsLeftKanExtension (I.lanUnit.app F))
    ((J.lan.obj (I.lan.obj F)).isUniversalOfIsLeftKanExtension (J.lanUnit.app (I.lan.obj F)))
  let u₁ : F ⟶ (I ⋙ J) ⋙ softAnalyticFunctor (softenSpecies F) := pasted.hom
  let u₂ : F ⟶ (I ⋙ J) ⋙ analyticFunctor F := analyticFunctorUnit F
  have : (analyticFunctor F).IsLeftKanExtension u₂ := instIsLeftKanExtensionAnalyticFunctor F
  let u₂Ext : (I ⋙ J).LeftExtension F := ⟨⟨⟨⟩⟩, analyticFunctor F, u₂⟩
  exact
    { hom := hUniv.desc u₂Ext
      inv := (analyticFunctor F).descOfIsLeftKanExtension u₂
        (softAnalyticFunctor (softenSpecies F)) u₁
      hom_inv_id := hUniv.hom_ext <| by
        ext n a
        have hf1 := ConcreteCategory.congr_hom (congr_app (hUniv.fac u₂Ext) n) a
        have hf2 := ConcreteCategory.congr_hom (congr_app
          ((analyticFunctor F).descOfIsLeftKanExtension_fac u₂
            (softAnalyticFunctor (softenSpecies F)) u₁) n) a
        change ((analyticFunctor F).descOfIsLeftKanExtension u₂
            (softAnalyticFunctor (softenSpecies F)) u₁).app _
            ((hUniv.desc u₂Ext).app _ (u₁.app n a)) = u₁.app n a
        exact (congrArg (((analyticFunctor F).descOfIsLeftKanExtension u₂
          (softAnalyticFunctor (softenSpecies F)) u₁).app _) hf1).trans hf2
      inv_hom_id := (analyticFunctor F).hom_ext_of_isLeftKanExtension u₂ _ _ <| by
        ext n a
        have hf1 := ConcreteCategory.congr_hom (congr_app (hUniv.fac u₂Ext) n) a
        have hf2 := ConcreteCategory.congr_hom (congr_app
          ((analyticFunctor F).descOfIsLeftKanExtension_fac u₂
            (softAnalyticFunctor (softenSpecies F)) u₁) n) a
        change (hUniv.desc u₂Ext).app _
            (((analyticFunctor F).descOfIsLeftKanExtension u₂
              (softAnalyticFunctor (softenSpecies F)) u₁).app _ (u₂.app n a)) = u₂.app n a
        exact (congrArg ((hUniv.desc u₂Ext).app _) hf2).trans hf1 }

/-- Equivalence relation on `(Σ (m : FiniteSurjection), (m ⟶ n) × F.obj (mk m.len))` identifying
`(m, f, a)` with `(m, f ∘ σ⁻¹, F.map σ a)` along bijections `σ : S_m` (`Section5.tex:391–406`). -/
def softenPairSetoid (F : Species.{u}) (n : FiniteSurjection) :
    Setoid (Σ m : FiniteSurjection, (m ⟶ n) × F.obj (TauCeti.FiniteBijection.mk m.len)) where
  r p q := ∃ (hm : p.1 = q.1) (σ : Equiv.Perm (Fin p.1.len)),
    (∀ i, p.2.1 i = q.2.1 (finCongr (congrArg FiniteSurjection.len hm) (σ i))) ∧
    q.2.2 = (congrArg TauCeti.FiniteBijection.mk (congrArg FiniteSurjection.len hm) ▸
      F.map (TauCeti.FiniteBijection.Hom.mk σ) p.2.2)
  iseqv :=
    { refl p := ⟨rfl, 1, fun _ ↦ rfl, by
        let idB : TauCeti.FiniteBijection.mk p.1.len ⟶ TauCeti.FiniteBijection.mk p.1.len :=
          𝟙 (TauCeti.FiniteBijection.mk p.1.len)
        have h1 : TauCeti.FiniteBijection.Hom.mk (1 : Equiv.Perm (Fin p.1.len)) = idB :=
          TauCeti.FiniteBijection.hom_ext fun _ ↦ rfl
        change p.2.2 = F.map (TauCeti.FiniteBijection.Hom.mk (1 : Equiv.Perm (Fin p.1.len))) p.2.2
        rw [h1, F.map_id]; rfl⟩
      symm := by
        rintro ⟨m₁, f₁, a₁⟩ ⟨m₂, f₂, a₂⟩ ⟨hm, σ, hf, ha⟩
        dsimp only at hm σ hf ha; subst hm
        refine ⟨rfl, σ⁻¹, fun i ↦ ?_, ?_⟩
        · change f₂ i = f₁ (σ⁻¹ i)
          exact (congrArg f₂ (σ.apply_symm_apply i)).symm.trans (hf (σ⁻¹ i)).symm
        · let eσ : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
            TauCeti.FiniteBijection.Hom.mk σ
          let eσi : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
            TauCeti.FiniteBijection.Hom.mk σ⁻¹
          have hc : eσ ≫ eσi = 𝟙 _ :=
            TauCeti.FiniteBijection.hom_ext fun i ↦ show σ⁻¹ (σ i) = i from σ.symm_apply_apply i
          have ha' : a₂ = F.map eσ a₁ := ha
          change a₁ = F.map eσi a₂; rw [ha', ← F.map_comp_apply, hc, F.map_id]; rfl
      trans := by
        rintro ⟨m₁, f₁, a₁⟩ ⟨m₂, f₂, a₂⟩ ⟨m₃, f₃, a₃⟩ ⟨hm1, σ, hf1, ha1⟩ ⟨hm2, τ, hf2, ha2⟩
        dsimp only at hm1 hm2 σ τ hf1 hf2 ha1 ha2; subst hm1 hm2
        refine ⟨rfl, τ * σ, fun i ↦ (hf1 i).trans (hf2 (σ i)), ?_⟩
        let eσ : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
          TauCeti.FiniteBijection.Hom.mk σ
        let eτ : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
          TauCeti.FiniteBijection.Hom.mk τ
        let eτσ : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
          TauCeti.FiniteBijection.Hom.mk (τ * σ)
        have hc : eτσ = eσ ≫ eτ := TauCeti.FiniteBijection.hom_ext fun _ ↦ rfl
        have ha1' : a₂ = F.map eσ a₁ := ha1
        have ha2' : a₃ = F.map eτ a₂ := ha2
        change a₃ = F.map eτσ a₁; rw [ha2', ha1', hc, F.map_comp_apply] }

/-- Explicit quotient soft species $n \mapsto \left(\sum_{f : m \twoheadrightarrow n} F(m)\right) /
S_m$ presenting `softenSpecies F` (`Section5.tex:391–406`). -/
def softenQuotSpecies (F : Species.{u}) : SoftSpecies.{u} where
  obj k := Quotient (softenPairSetoid F k)
  map {_ _} g := ↾Quotient.map (fun p ↦ ⟨p.1, p.2.1 ≫ g, p.2.2⟩) fun _ _ h ↦ by
    obtain ⟨hm, σ, hf, ha⟩ := h
    exact ⟨hm, σ, fun i ↦ congrArg g (hf i), ha⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using Quotient.inductionOn'; rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using Quotient.inductionOn'; rfl

/-- Universal unit `F ⟶ FiniteSurjection.ofBijection ⋙ softenQuotSpecies F`. -/
def softenQuotUnit (F : Species.{u}) :
    F ⟶ FiniteSurjection.ofBijection ⋙ softenQuotSpecies F where
  app m := ↾fun a ↦ Quotient.mk (softenPairSetoid F _) ⟨FiniteSurjection.ofBijection.obj m, 𝟙 _, a⟩
  naturality {m₁ m₂} e := ConcreteCategory.hom_ext _ _ fun a ↦ by
    obtain rfl := TauCeti.FiniteBijection.eq_of_hom e
    have hrel : (softenPairSetoid F (FiniteSurjection.ofBijection.obj m₁)).r
        ⟨FiniteSurjection.ofBijection.obj m₁, 𝟙 _ ≫ FiniteSurjection.ofBijection.map e, a⟩
        ⟨FiniteSurjection.ofBijection.obj m₁, 𝟙 _, F.map e a⟩ :=
      ⟨rfl, e.toEquiv, fun _ ↦ rfl,
        show F.map e a = F.map { toEquiv := e.toEquiv } a from rfl⟩
    exact (Quotient.sound hrel).symm

private lemma softenQuot_desc_wd (F : Species.{u}) {S' : SoftSpecies.{u}}
    (α : F ⟶ FiniteSurjection.ofBijection ⋙ S') (k : FiniteSurjection)
    (p q : Σ m : FiniteSurjection, (m ⟶ k) × F.obj (TauCeti.FiniteBijection.mk m.len))
    (h : (softenPairSetoid F k).r p q) :
    S'.map p.2.1 (α.app (TauCeti.FiniteBijection.mk p.1.len) p.2.2) =
      S'.map q.2.1 (α.app (TauCeti.FiniteBijection.mk q.1.len) q.2.2) := by
  rcases p with ⟨m₁, f₁, a₁⟩; rcases q with ⟨m₂, f₂, a₂⟩
  obtain ⟨hm, σ, hf, ha⟩ := h
  dsimp only at hm σ hf ha; subst hm
  let eσ : TauCeti.FiniteBijection.mk m₁.len ⟶ TauCeti.FiniteBijection.mk m₁.len :=
    TauCeti.FiniteBijection.Hom.mk σ
  have h1 : α.app (TauCeti.FiniteBijection.mk m₁.len) a₂ =
      S'.map (FiniteSurjection.ofBijection.map eσ)
        (α.app (TauCeti.FiniteBijection.mk m₁.len) a₁) := by
    have ha' : a₂ = F.map eσ a₁ := ha
    rw [ha', NatTrans.naturality_apply α eσ a₁]; rfl
  change S'.map f₁ (α.app (TauCeti.FiniteBijection.mk m₁.len) a₁) =
    S'.map f₂ (α.app (TauCeti.FiniteBijection.mk m₁.len) a₂)
  rw [h1]
  exact (congrArg (fun g : FiniteSurjection.mk m₁.len ⟶ k ↦
      S'.map g (α.app (TauCeti.FiniteBijection.mk m₁.len) a₁))
    (FiniteSurjection.hom_ext fun i ↦ hf i)).trans
    (S'.map_comp_apply (FiniteSurjection.ofBijection.map eσ) f₂
      (α.app (TauCeti.FiniteBijection.mk m₁.len) a₁))

/-- Left Kan extension witness for `softenQuotSpecies F`. -/
theorem isLeftKanExtension_softenQuot (F : Species.{u}) :
    (softenQuotSpecies F).IsLeftKanExtension (softenQuotUnit F) :=
  { nonempty_isUniversal := ⟨Limits.IsInitial.ofUniqueHom
      (fun s ↦ StructuredArrow.homMk
        { app := fun k ↦ ↾Quotient.lift
            (fun p ↦ s.right.map p.2.1 (s.hom.app (TauCeti.FiniteBijection.mk p.1.len) p.2.2))
            fun p q h ↦ softenQuot_desc_wd F s.hom k p q h
          naturality := fun {k₁ k₂} g ↦ ConcreteCategory.hom_ext _ _
            fun (q : Quotient (softenPairSetoid F k₁)) ↦ by
              induction q using Quotient.inductionOn' with
              | h p =>
                exact s.right.map_comp_apply p.2.1 g
                  (s.hom.app (TauCeti.FiniteBijection.mk p.1.len) p.2.2) }
        (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ by
          change s.right.map (𝟙 (FiniteSurjection.ofBijection.obj m))
              (s.hom.app (TauCeti.FiniteBijection.mk m.len) a) = s.hom.app m a
          rw [s.right.map_id]; rfl)))
      (fun s m ↦ StructuredArrow.ext _ _ <| by
        ext k (q : Quotient (softenPairSetoid F k))
        induction q using Quotient.inductionOn' with
        | h p =>
          have hcomp := NatTrans.naturality_apply m.right p.2.1
            ((softenQuotUnit F).app (TauCeti.FiniteBijection.mk p.1.len) p.2.2)
          have hunit : m.right.app
              (FiniteSurjection.ofBijection.obj (TauCeti.FiniteBijection.mk p.1.len))
              ((softenQuotUnit F).app (TauCeti.FiniteBijection.mk p.1.len) p.2.2) =
              s.hom.app (TauCeti.FiniteBijection.mk p.1.len) p.2.2 :=
            ConcreteCategory.congr_hom (congr_app m.w (TauCeti.FiniteBijection.mk p.1.len)) p.2.2
          change m.right.app k (Quotient.mk (softenPairSetoid F k) p) =
            s.right.map p.2.1 (s.hom.app (TauCeti.FiniteBijection.mk p.1.len) p.2.2)
          have harg : ((softenQuotSpecies F).map p.2.1)
              ((softenQuotUnit F).app (TauCeti.FiniteBijection.mk p.1.len) p.2.2) =
              Quotient.mk (softenPairSetoid F k) p := by
            change Quotient.mk (softenPairSetoid F k) ⟨p.1, 𝟙 p.1 ≫ p.2.1, p.2.2⟩ = _
            rw [Category.id_comp]
          change m.right.app k (((softenQuotSpecies F).map p.2.1)
              ((softenQuotUnit F).app (TauCeti.FiniteBijection.mk p.1.len) p.2.2)) = _ at hcomp
          rw [← harg]; exact hcomp.trans (congrArg (s.right.map p.2.1) hunit))⟩ }

/-- Natural isomorphism `softenSpecies F ≅ softenQuotSpecies F` (`Section5.tex:391–406`). -/
noncomputable def softenSpeciesIsoQuot (F : Species.{u}) :
    softenSpecies F ≅ softenQuotSpecies F := by
  let u₁ : F ⟶ FiniteSurjection.ofBijection ⋙ softenSpecies F :=
    FiniteSurjection.ofBijection.lanUnit.app F
  let u₂ := softenQuotUnit F
  have : (softenQuotSpecies F).IsLeftKanExtension u₂ := isLeftKanExtension_softenQuot F
  have : (softenSpecies F).IsLeftKanExtension u₁ := by unfold softenSpecies u₁; infer_instance
  exact
    { hom := (softenSpecies F).descOfIsLeftKanExtension u₁ (softenQuotSpecies F) u₂
      inv := (softenQuotSpecies F).descOfIsLeftKanExtension u₂ (softenSpecies F) u₁
      hom_inv_id := (softenSpecies F).hom_ext_of_isLeftKanExtension u₁ _ _ (by simp)
      inv_hom_id := (softenQuotSpecies F).hom_ext_of_isLeftKanExtension u₂ _ _ (by simp) }

/-- Explicit softening formula $(\mathrm{Lan}_I F)(n) \simeq \left(\sum_{f : m \twoheadrightarrow n}
F(m)\right) / S_m$ (`Section5.tex:391–406`). -/
noncomputable def softenSpeciesObjEquiv (F : Species.{u}) (n : FiniteSurjection) :
    (softenSpecies F).obj n ≃ Quotient (softenPairSetoid F n) :=
  ((softenSpeciesIsoQuot F).app n).toEquiv

/-- Stabilizer equivalence relation on `F.obj (TauCeti.FiniteBijection.mk m.len)` induced by
permutations `σ : Equiv.Perm (Fin m.len)` preserving a surjection `f : m ⟶ n`
(`Section5.tex:391–406`). -/
def softenStabSetoid (F : Species.{u}) {m n : FiniteSurjection} (f : m ⟶ n) :
    Setoid (F.obj (TauCeti.FiniteBijection.mk m.len)) where
  r a b := ∃ σ : Equiv.Perm (Fin m.len),
    (∀ i, f (σ i) = f i) ∧ b = F.map (TauCeti.FiniteBijection.Hom.mk σ) a
  iseqv :=
    { refl a := ⟨1, fun _ ↦ rfl, by
        let idB : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          𝟙 (TauCeti.FiniteBijection.mk m.len)
        have h1 : TauCeti.FiniteBijection.Hom.mk (1 : Equiv.Perm (Fin m.len)) = idB :=
          TauCeti.FiniteBijection.hom_ext fun _ ↦ rfl
        change a = F.map (TauCeti.FiniteBijection.Hom.mk (1 : Equiv.Perm (Fin m.len))) a
        rw [h1, F.map_id]; rfl⟩
      symm := by
        rintro a b ⟨σ, hf, ha⟩
        refine ⟨σ⁻¹, fun i ↦ (hf (σ⁻¹ i)).symm.trans (congrArg f (σ.apply_symm_apply i)), ?_⟩
        let eσ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          TauCeti.FiniteBijection.Hom.mk σ
        let eσi : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          TauCeti.FiniteBijection.Hom.mk σ⁻¹
        have hc : eσ ≫ eσi = 𝟙 _ :=
          TauCeti.FiniteBijection.hom_ext fun i ↦ show σ⁻¹ (σ i) = i from σ.symm_apply_apply i
        have ha' : b = F.map eσ a := ha
        change a = F.map eσi b; rw [ha', ← F.map_comp_apply, hc, F.map_id]; rfl
      trans := by
        rintro a b c ⟨σ, hf1, ha1⟩ ⟨τ, hf2, ha2⟩
        refine ⟨τ * σ, fun i ↦ (hf2 (σ i)).trans (hf1 i), ?_⟩
        let eσ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          TauCeti.FiniteBijection.Hom.mk σ
        let eτ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          TauCeti.FiniteBijection.Hom.mk τ
        let eτσ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
          TauCeti.FiniteBijection.Hom.mk (τ * σ)
        have hc : eτσ = eσ ≫ eτ := TauCeti.FiniteBijection.hom_ext fun _ ↦ rfl
        have ha1' : b = F.map eσ a := ha1
        have ha2' : c = F.map eτ b := ha2
        change c = F.map eτσ a; rw [ha2', ha1', hc, F.map_comp_apply] }

/-- Literal printed softening formula $\sum_{f : m \twoheadrightarrow n} F(m) /_\sim$ summing over
all surjections `f : m ⟶ n` and quotienting `F(m)` by the stabilizer of `f` in $S_m$
(`Section5.tex:391–406`). -/
def softenPrintedObj (F : Species.{u}) (n : FiniteSurjection) : Type u :=
  Σ (m : FiniteSurjection), Σ (f : m ⟶ n), Quotient (softenStabSetoid F f)

/-- Counterexample showing that the literal printed formula `softenPrintedObj F n`
(`Section5.tex:391–406`) is not in general equivalent to `(softenSpecies F).obj n`: for the species
supported by a singleton in degree `2` with trivial $S_2$-action at `n = mk 2`, the true Kan
extension `(softenSpecies F).obj n` is a subsingleton whereas `softenPrintedObj F n` has at least
two distinct elements indexed by `𝟙 (mk 2)` and the transposition on `Fin 2`. -/
theorem not_nonempty_equiv_softenSpecies_printed :
    ∃ (F : Species.{u}) (n : FiniteSurjection),
      IsEmpty ((softenSpecies F).obj n ≃ softenPrintedObj F n) := by
  let F : Species.{u} :=
    { obj := fun m ↦ ULift.{u} (PLift (m.len = 2))
      map := fun {m₁ m₂} e ↦ ↾fun x ↦
        ⟨⟨by obtain rfl := TauCeti.FiniteBijection.eq_of_hom e; exact x.down.down⟩⟩
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let n : FiniteSurjection := FiniteSurjection.mk 2
  refine ⟨F, n, ⟨fun e ↦ ?_⟩⟩
  have hsubQ : ∀ x y : Quotient (softenPairSetoid F n), x = y := by
    intro x y
    induction x using Quotient.inductionOn' with
    | h p =>
      induction y using Quotient.inductionOn' with
      | h q =>
        rcases p with ⟨m₁, f₁, a₁⟩
        rcases q with ⟨m₂, f₂, a₂⟩
        have hm₁ : m₁ = n := FiniteSurjection.ext a₁.down.down
        have hm₂ : m₂ = n := FiniteSurjection.ext a₂.down.down
        subst hm₁ hm₂
        have hb₁ : Function.Bijective f₁ :=
          ⟨Finite.injective_iff_surjective.mpr (FiniteSurjection.surjective f₁),
            FiniteSurjection.surjective f₁⟩
        have hb₂ : Function.Bijective f₂ :=
          ⟨Finite.injective_iff_surjective.mpr (FiniteSurjection.surjective f₂),
            FiniteSurjection.surjective f₂⟩
        let e₁ : Equiv.Perm (Fin n.len) := Equiv.ofBijective f₁ hb₁
        let e₂ : Equiv.Perm (Fin n.len) := Equiv.ofBijective f₂ hb₂
        refine Quotient.sound ⟨rfl, e₁.trans e₂.symm, fun i ↦ ?_, rfl⟩
        change f₁ i = f₂ (e₂.symm (e₁ i))
        have h1 : e₁ i = f₁ i := rfl
        have h2 : f₂ (e₂.symm (e₁ i)) = e₁ i := e₂.apply_symm_apply (e₁ i)
        exact h1.symm.trans h2.symm
  have hsub : ∀ x y : (softenSpecies F).obj n, x = y := fun x y ↦
    (softenSpeciesObjEquiv F n).injective (hsubQ _ _)
  let fSwap : n ⟶ n :=
    FiniteSurjection.homMk (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).surjective
  let x₀ : softenPrintedObj F n := ⟨n, 𝟙 n, Quotient.mk (softenStabSetoid F (𝟙 n)) ⟨⟨rfl⟩⟩⟩
  let x₁ : softenPrintedObj F n := ⟨n, fSwap, Quotient.mk (softenStabSetoid F fSwap) ⟨⟨rfl⟩⟩⟩
  have hne : x₀ ≠ x₁ := by
    intro h
    have h2 : (⟨𝟙 n, Quotient.mk (softenStabSetoid F (𝟙 n)) ⟨⟨rfl⟩⟩⟩ :
        Σ f : n ⟶ n, Quotient (softenStabSetoid F f)) =
        ⟨fSwap, Quotient.mk (softenStabSetoid F fSwap) ⟨⟨rfl⟩⟩⟩ :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    have hf : (𝟙 n : n ⟶ n) = fSwap := congrArg Sigma.fst h2
    have h0 : (𝟙 n : n ⟶ n) (0 : Fin 2) = fSwap (0 : Fin 2) := congrArg (fun g ↦ g 0) hf
    exact (by decide : (0 : Fin 2) ≠ 1) h0
  exact hne ((e.apply_symm_apply x₀).symm.trans
    ((congrArg e (hsub (e.symm x₀) (e.symm x₁))).trans (e.apply_symm_apply x₁)))

/-- Orbit equivalence relation on surjections `f, g : m ⟶ n` under precomposition by permutations
in $S_m$: `f ~ g` iff `∃ σ : Equiv.Perm (Fin m.len), ∀ i, f i = g (σ i)`. -/
def surjOrbitSetoid (m n : FiniteSurjection) : Setoid (m ⟶ n) where
  r f g := ∃ σ : Equiv.Perm (Fin m.len), ∀ i, f i = g (σ i)
  iseqv :=
    { refl _ := ⟨1, fun _ ↦ rfl⟩
      symm := by
        rintro f g ⟨σ, hf⟩
        exact ⟨σ⁻¹, fun i ↦ (congrArg g (σ.apply_symm_apply i)).symm.trans (hf (σ⁻¹ i)).symm⟩
      trans := by
        rintro f g h ⟨σ, hf1⟩ ⟨τ, hf2⟩
        exact ⟨τ * σ, fun i ↦ (hf1 i).trans (hf2 (σ i))⟩ }

private lemma softenOrbit_sigma_eq (F : Species.{u}) {m n : FiniteSurjection}
    {f₁ f₂ : m ⟶ n} {q₁ q₂ : Quotient (surjOrbitSetoid m n)}
    (hq₁ : Quotient.mk (surjOrbitSetoid m n) f₁ = q₁)
    (hq₂ : Quotient.mk (surjOrbitSetoid m n) f₂ = q₂)
    {a₁ a₂ : F.obj (TauCeti.FiniteBijection.mk m.len)}
    (τ : Equiv.Perm (Fin m.len))
    (hτ : ∀ i, f₁ i = f₂ (τ i))
    (ha : a₂ = F.map (TauCeti.FiniteBijection.Hom.mk τ) a₁)
    (σ₁ : Equiv.Perm (Fin m.len)) (hσ₁ : ∀ i, f₁ i = q₁.out (σ₁ i))
    (σ₂ : Equiv.Perm (Fin m.len)) (hσ₂ : ∀ i, f₂ i = q₂.out (σ₂ i)) :
    (⟨q₁, Quotient.mk (softenStabSetoid F q₁.out)
        (F.map (TauCeti.FiniteBijection.Hom.mk σ₁) a₁)⟩ :
        Σ q : Quotient (surjOrbitSetoid m n), Quotient (softenStabSetoid F q.out)) =
      ⟨q₂, Quotient.mk (softenStabSetoid F q₂.out)
        (F.map (TauCeti.FiniteBijection.Hom.mk σ₂) a₂)⟩ := by
  have hrelq : (surjOrbitSetoid m n).r f₁ f₂ := ⟨τ, hτ⟩
  have hq : q₁ = q₂ := hq₁.symm.trans ((Quotient.sound hrelq).trans hq₂)
  subst hq
  refine congrArg (Sigma.mk q₁) ?_
  let ρ : Equiv.Perm (Fin m.len) := σ₂ * τ * σ₁⁻¹
  have hrel : (softenStabSetoid F q₁.out).r
      (F.map (TauCeti.FiniteBijection.Hom.mk σ₁) a₁)
      (F.map (TauCeti.FiniteBijection.Hom.mk σ₂) a₂) := by
    refine ⟨ρ, fun i ↦ ?_, ?_⟩
    · change q₁.out (σ₂ (τ (σ₁⁻¹ i))) = q₁.out i
      exact (hσ₂ (τ (σ₁⁻¹ i))).symm.trans
        ((hτ (σ₁⁻¹ i)).symm.trans ((hσ₁ (σ₁⁻¹ i)).trans (congrArg q₁.out (σ₁.apply_symm_apply i))))
    · let eσ₁ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
        TauCeti.FiniteBijection.Hom.mk σ₁
      let eσ₂ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
        TauCeti.FiniteBijection.Hom.mk σ₂
      let eτ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
        TauCeti.FiniteBijection.Hom.mk τ
      let eρ : TauCeti.FiniteBijection.mk m.len ⟶ TauCeti.FiniteBijection.mk m.len :=
        TauCeti.FiniteBijection.Hom.mk ρ
      have hc : eσ₁ ≫ eρ = eτ ≫ eσ₂ := TauCeti.FiniteBijection.hom_ext fun i ↦
        congrArg (fun j ↦ σ₂ (τ j)) (σ₁.symm_apply_apply i)
      change F.map eσ₂ a₂ = F.map eρ (F.map eσ₁ a₁)
      rw [ha, ← F.map_comp_apply, ← F.map_comp_apply, hc]
  exact Quotient.sound hrel

private lemma softenOrbit_out_sigma_eq (F : Species.{u}) {m n : FiniteSurjection}
    (q₁ q : Quotient (surjOrbitSetoid m n))
    (hq₁ : Quotient.mk (surjOrbitSetoid m n) q.out = q₁)
    (a : F.obj (TauCeti.FiniteBijection.mk m.len))
    (σ : Equiv.Perm (Fin m.len)) (hσ : ∀ i, q.out i = q₁.out (σ i)) :
    (⟨q₁, Quotient.mk (softenStabSetoid F q₁.out)
        (F.map (TauCeti.FiniteBijection.Hom.mk σ) a)⟩ :
        Σ q : Quotient (surjOrbitSetoid m n), Quotient (softenStabSetoid F q.out)) =
      ⟨q, Quotient.mk (softenStabSetoid F q.out) a⟩ := by
  have hq : q₁ = q := hq₁.symm.trans (Quotient.out_eq q)
  subst hq
  refine congrArg (Sigma.mk q₁) ?_
  have hrel : (softenStabSetoid F q₁.out).r a
      (F.map (TauCeti.FiniteBijection.Hom.mk σ) a) :=
    ⟨σ, fun i ↦ (hσ i).symm, rfl⟩
  exact (Quotient.sound hrel).symm

/-- Repaired orbit-transversal softening formula (`Section5.tex:391–406`): summing over
$S_m$-orbits of surjections `m ⟶ n` (represented via `Quotient (surjOrbitSetoid m n)`) and
quotienting `F(m)` by the stabilizer of an orbit representative recovers `(softenSpecies F).obj n`
up to equivalence. -/
noncomputable def softenSpeciesObjEquivOrbitQuot (F : Species.{u}) (n : FiniteSurjection) :
    (softenSpecies F).obj n ≃
      Σ (m : FiniteSurjection),
        Σ (q : Quotient (surjOrbitSetoid m n)), Quotient (softenStabSetoid F q.out) :=
  let hchoice {m : FiniteSurjection} (f : m ⟶ n) :
      ∃ σ : Equiv.Perm (Fin m.len),
        ∀ i, f i = (Quotient.mk (surjOrbitSetoid m n) f).out (σ i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (surjOrbitSetoid m n) f)).symm
  let toStab {m : FiniteSurjection} (f : m ⟶ n) (a : F.obj (TauCeti.FiniteBijection.mk m.len)) :
      Quotient (softenStabSetoid F (Quotient.mk (surjOrbitSetoid m n) f).out) :=
    Quotient.mk (softenStabSetoid F (Quotient.mk (surjOrbitSetoid m n) f).out)
      (F.map (TauCeti.FiniteBijection.Hom.mk (Classical.choose (hchoice f))) a)
  (softenSpeciesObjEquiv F n).trans
    { toFun := Quotient.lift
        (fun p ↦ ⟨p.1, Quotient.mk (surjOrbitSetoid p.1 n) p.2.1, toStab p.2.1 p.2.2⟩)
        fun p q h ↦ by
          rcases p with ⟨m₁, f₁, a₁⟩
          rcases q with ⟨m₂, f₂, a₂⟩
          obtain ⟨hm, τ, hf, ha⟩ := h
          dsimp only at hm τ hf ha; subst hm
          exact congrArg (Sigma.mk m₁)
            (softenOrbit_sigma_eq F rfl rfl τ hf ha
              (Classical.choose (hchoice f₁)) (Classical.choose_spec (hchoice f₁))
              (Classical.choose (hchoice f₂)) (Classical.choose_spec (hchoice f₂)))
      invFun := fun ⟨m, q, x⟩ ↦
        Quotient.lift
          (fun a ↦ Quotient.mk (softenPairSetoid F n) ⟨m, q.out, a⟩)
          (fun a b h ↦ by
            obtain ⟨σ, hσ, hb⟩ := h
            have hrel : (softenPairSetoid F n).r ⟨m, q.out, a⟩ ⟨m, q.out, b⟩ :=
              ⟨rfl, σ, fun i ↦ (hσ i).symm, hb⟩
            exact Quotient.sound hrel) x
      left_inv := Quotient.ind fun ⟨m, f, a⟩ ↦ by
        have hrel : (softenPairSetoid F n).r ⟨m, f, a⟩
            ⟨m, (Quotient.mk (surjOrbitSetoid m n) f).out,
              F.map (TauCeti.FiniteBijection.Hom.mk (Classical.choose (hchoice f))) a⟩ :=
          ⟨rfl, Classical.choose (hchoice f), Classical.choose_spec (hchoice f), rfl⟩
        exact (Quotient.sound hrel).symm
      right_inv := fun ⟨m, q, x⟩ ↦ by
        refine Quotient.inductionOn' x fun a ↦
          congrArg (Sigma.mk m) (softenOrbit_out_sigma_eq F _ q rfl a
            (Classical.choose (hchoice q.out)) (Classical.choose_spec (hchoice q.out))) }

/-- Soft species $G(n) = \sum_{m \twoheadrightarrow n} C_m$ representing a power series functor
$\sum_{n=0}^\infty C_n X^n$ (`Section5.tex:756–760`). -/
def powerSeriesSoftSpecies (C : ℕ → Type u) : SoftSpecies.{u} where
  obj n := Σ m : FiniteSurjection, (m ⟶ n) × C m.len
  map {_ _} g := ↾fun p ↦ ⟨p.1, p.2.1 ≫ g, p.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma powerSeriesSoftSpecies_map_rel {C : ℕ → Type u} {n₁ n₂ : FiniteSurjection}
    (σ : n₁ ⟶ n₂) {m₁ m₂ : FiniteSurjection} (f₁ : m₁ ⟶ n₁) (c₁ : C m₁.len)
    (f₂ : m₂ ⟶ n₂) (c₂ : C m₂.len)
    (h : ((powerSeriesSoftSpecies C).map σ ⟨m₁, f₁, c₁⟩ :
      (powerSeriesSoftSpecies C).obj n₂) = ⟨m₂, f₂, c₂⟩) :
    ∃ hm : m₁ = m₂, (by subst hm; exact f₁ ≫ σ = f₂) ∧ (by subst hm; exact c₁ = c₂) := by
  have hm : m₁ = m₂ := congrArg Sigma.fst h
  subst hm
  have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
  exact ⟨rfl, congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- Natural isomorphism $\widetilde{G} \cong \sum_{n=0}^\infty C_n X^n$ for
`G = powerSeriesSoftSpecies C` (`Section5.tex:756–760`). -/
noncomputable def softAnalyticPowerSeriesIso (C : ℕ → Type u) :
    softAnalyticFunctor (powerSeriesSoftSpecies C) ≅ powerSeriesFunctor C := by
  let toPS (X : Type u) : SoftAnalyticQuot (powerSeriesSoftSpecies C) X →
      (powerSeriesFunctor C).obj X :=
    Quotient.lift (fun t ↦ ⟨t.a.1.len, t.a.2.2, t.f ∘ t.a.2.1⟩) fun x y h ↦
      @Relation.EqvGen.rec _ SoftAnalyticStep
        (fun (a b : SoftAnalyticTriple (powerSeriesSoftSpecies C) X) _ ↦
          (⟨a.a.1.len, a.a.2.2, a.f ∘ a.a.2.1⟩ : (powerSeriesFunctor C).obj X) =
            ⟨b.a.1.len, b.a.2.2, b.f ∘ b.a.2.1⟩)
        (fun p q ⟨σ, hf, ha⟩ ↦ by
          rcases p with ⟨np, ⟨mp, σp, cp⟩, fp⟩; rcases q with ⟨nq, ⟨mq, σq, cq⟩, fq⟩
          obtain ⟨rfl, hσ, hc⟩ := powerSeriesSoftSpecies_map_rel σ σp cp σq cq ha.symm
          dsimp at hσ hc hf ⊢; subst hc; rw [hf, ← hσ]; rfl)
        (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
        x y ((monoEquivRel_iff_eqvGen_step x y).1 h)
  let invPS (X : Type u) (p : (powerSeriesFunctor C).obj X) :
      SoftAnalyticQuot (powerSeriesSoftSpecies C) X :=
    softMk (.mk p.1) (⟨.mk p.1, 𝟙 _, p.2.1⟩ : (powerSeriesSoftSpecies C).obj (.mk p.1)) p.2.2
  let e (X : Type u) : SoftAnalyticQuot (powerSeriesSoftSpecies C) X ≃
      (powerSeriesFunctor C).obj X :=
    { toFun := toPS X
      invFun := invPS X
      left_inv := Quotient.ind fun t ↦ by
        rcases t with ⟨n, ⟨m, σ, c⟩, f⟩
        let a₀ : (powerSeriesSoftSpecies C).obj m := ⟨m, 𝟙 m, c⟩
        have h := softMk_comp_surj σ a₀ f
        have hmap : (powerSeriesSoftSpecies C).map σ a₀ = ⟨m, σ, c⟩ := by
          change (⟨m, 𝟙 m ≫ σ, c⟩ : (powerSeriesSoftSpecies C).obj n) = ⟨m, σ, c⟩
          rw [Category.id_comp]
        rw [hmap] at h; exact h
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  refine softAnalyticIsoQuot (powerSeriesSoftSpecies C) ≪≫ NatIso.ofComponents
    (fun X ↦ (e X).toIso)
    fun {X Y} φ ↦ ConcreteCategory.hom_ext _ _ fun (q : SoftAnalyticQuot _ X) ↦ by
      induction q using Quotient.inductionOn'; rfl

end SpeciesSofteningAndPowerSeries

section PropSoftTaut
universe u

/-- Proposition (`\label{Prop-SoftTaut}` (1), `Section5.tex:768–769, 784–870`): for any soft
species `G`, the soft analytic functor $\widetilde{G}$ (`softAnalyticFunctor G`) is taut. -/
theorem isTaut_softAnalyticFunctor (G : SoftSpecies.{u}) : IsTaut (softAnalyticFunctor G) := by
  refine (isTaut_iff_of_iso (softAnalyticIsoQuot G)).2 ?_
  refine (isTaut_types_iff (softAnalyticQuotFunctor G)).2 ⟨?_, fun X Z φ s ↦ ?_⟩
  · intro X Y φ hφ; exact injective_softAnalyticQuotFunctor_map hφ
  · refine Set.ext fun (q : SoftAnalyticQuot G X) ↦ ?_
    change q ∈ Set.range ((softAnalyticQuotFunctor G).map (↾(Subtype.val : φ ⁻¹' s → X))) ↔
      (softAnalyticQuotFunctor G).map (↾φ) q ∈
        Set.range ((softAnalyticQuotFunctor G).map (↾(Subtype.val : s → Z)))
    obtain ⟨n, a, f, hf, rfl⟩ := exists_injective_rep G X q
    constructor
    · rintro ⟨q₀, hq₀⟩
      have hq₀' : (softAnalyticQuotFunctor G).map (↾(Subtype.val : φ ⁻¹' s → X)) q₀ =
          softMk n a f := hq₀
      refine ⟨(softAnalyticQuotFunctor G).map (↾fun x : ↥(φ ⁻¹' s) ↦ ⟨φ x.1, x.2⟩) q₀, ?_⟩
      have hmap : ((↾fun x : ↥(φ ⁻¹' s) ↦ ⟨φ x.1, x.2⟩) ≫ ↾(Subtype.val : s → Z)) =
          (↾(Subtype.val : φ ⁻¹' s → X) ≫ ↾φ) := rfl
      exact ((softAnalyticQuotFunctor G).map_comp_apply _ _ q₀).symm.trans
        ((congrArg (fun k ↦ (softAnalyticQuotFunctor G).map k q₀) hmap).trans
          (((softAnalyticQuotFunctor G).map_comp_apply _ _ q₀).trans
            (congrArg ((softAnalyticQuotFunctor G).map (↾φ)) hq₀')))
    · rintro ⟨q₀, hq₀⟩
      have heq : (softAnalyticQuotFunctor G).map (↾φ) (softMk n a f) =
          softMk (FiniteSurjection.imageObj (φ ∘ f))
            (G.map (FiniteSurjection.imageSurj (φ ∘ f)) a)
            (FiniteSurjection.imageIncl (φ ∘ f)) :=
        softAnalyticQuotFunctor_map_eq_image φ n a f
      have hsub : Set.range (FiniteSurjection.imageIncl (φ ∘ f)) ⊆
          Set.range (Subtype.val : s → Z) :=
        (mem_range_softAnalyticQuotFunctor_map_iff_range_subset Subtype.val_injective
          (G.map (FiniteSurjection.imageSurj (φ ∘ f)) a)
          (FiniteSurjection.injective_imageIncl (φ ∘ f))).1 ⟨q₀, hq₀.trans heq⟩
      rw [FiniteSurjection.range_imageIncl] at hsub
      refine ⟨softMk n a fun i ↦ ⟨f i, Set.mem_preimage.2 ?_⟩, rfl⟩
      obtain ⟨⟨z, hz⟩, hzeq⟩ := hsub (Set.mem_range_self i)
      exact (congrArg (fun x : Z ↦ x ∈ s) hzeq).mp hz

/-- Typeclass instance witnessing that `softAnalyticFunctor G` is taut. -/
instance instIsTautSoftAnalyticFunctor (G : SoftSpecies.{u}) : IsTaut (softAnalyticFunctor G) :=
  isTaut_softAnalyticFunctor G

/-- Proposition (`\label{Prop-SoftTaut}` (2), `Section5.tex:771–773, 872–1000`): for a morphism
$t : G \longrightarrow H$ of soft species, the induced natural transformation $\tilde{t}$ is
taut. -/
theorem isTautNatTrans_softAnalyticMap {G H : SoftSpecies.{u}} (t : G ⟶ H) :
    IsTautNatTrans ((FiniteSurjection.toType.{u}).lan.map t) := by
  have : IsTaut (softAnalyticFunctor G) := isTaut_softAnalyticFunctor G
  have : IsTaut (softAnalyticFunctor H) := isTaut_softAnalyticFunctor H
  have hG : IsTaut (softAnalyticQuotFunctor G) :=
    (isTaut_iff_of_iso (softAnalyticIsoQuot G)).1 ‹IsTaut (softAnalyticFunctor G)›
  have hH : IsTaut (softAnalyticQuotFunctor H) :=
    (isTaut_iff_of_iso (softAnalyticIsoQuot H)).1 ‹IsTaut (softAnalyticFunctor H)›
  let t' : softAnalyticFunctor G ⟶ softAnalyticFunctor H := (FiniteSurjection.toType.{u}).lan.map t
  have hcomp : softAnalyticQuotMap t ≫ (softAnalyticIsoQuot H).symm.hom =
      (softAnalyticIsoQuot G).symm.hom ≫ t' := by
    have hs : (softAnalyticIsoQuot G).hom ≫ softAnalyticQuotMap t =
        t' ≫ (softAnalyticIsoQuot H).hom := (softAnalyticIsoQuot_naturality t).symm
    change softAnalyticQuotMap t ≫ (softAnalyticIsoQuot H).inv =
      (softAnalyticIsoQuot G).inv ≫ t'
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hs]
  refine IsTautNatTrans.of_iso (softAnalyticIsoQuot G).symm (softAnalyticIsoQuot H).symm hcomp ?_
  refine (isTautNatTrans_types_iff_of_preservesMonomorphisms (softAnalyticQuotMap t)).2
    fun Y s ↦ Set.ext fun (q : SoftAnalyticQuot G Y) ↦ ?_
  change q ∈ Set.range ((softAnalyticQuotFunctor G).map (↾(Subtype.val : s → Y))) ↔
    (softAnalyticQuotMap t).app Y q ∈
      Set.range ((softAnalyticQuotFunctor H).map (↾(Subtype.val : s → Y)))
  obtain ⟨n, a, f, hf, rfl⟩ := exists_injective_rep G Y q
  refine ⟨fun ⟨q₀, hq₀⟩ ↦ ⟨(softAnalyticQuotMap t).app (↥s) q₀, ?_⟩, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  · exact (NatTrans.naturality_apply (softAnalyticQuotMap t) (↾(Subtype.val : s → Y)) q₀).symm.trans
      (congrArg ((softAnalyticQuotMap t).app Y) hq₀)
  · have hinj : Function.Injective (Subtype.val : s → Y) := Subtype.val_injective
    exact (mem_range_softAnalyticQuotFunctor_map_iff_range_subset hinj a hf).2
      ((mem_range_softAnalyticQuotFunctor_map_iff_range_subset hinj (t.app n a) hf).1 ⟨q₀, hq₀⟩)

/-- Proposition (`\label{Prop-SoftTaut}` (3), `Section5.tex:775–778, 1001–1005`): taking soft
analytic functors defines a functor `softAnalyticTautFunctor : SoftSpecies.{u} ⥤ TautEndo (Type u)`
lifting `FiniteSurjection.toType.lan`. -/
noncomputable def softAnalyticTautFunctor : SoftSpecies.{u} ⥤ TautEndo (Type u) where
  obj G := ⟨softAnalyticFunctor G, isTaut_softAnalyticFunctor G⟩
  map t := ⟨(FiniteSurjection.toType.{u}).lan.map t, isTautNatTrans_softAnalyticMap t⟩
  map_id G := by apply TautFunctorCat.hom_ext; exact (FiniteSurjection.toType.{u}).lan.map_id G
  map_comp f g := by
    apply TautFunctorCat.hom_ext; exact (FiniteSurjection.toType.{u}).lan.map_comp f g

/-- Forgetful projection of `softAnalyticTautFunctor` recovers `FiniteSurjection.toType.lan`. -/
@[simp] lemma softAnalyticTautFunctor_comp_forget :
    softAnalyticTautFunctor.{u} ⋙ TautFunctorCat.forget (C := Type u) (D := Type u) =
      (FiniteSurjection.toType.{u}).lan := rfl

end PropSoftTaut

end Papers.arxiv_2407_21129
