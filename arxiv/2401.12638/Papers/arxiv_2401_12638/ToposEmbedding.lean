module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Castelnovo, Marino Miculan, "On The
   Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories", arXiv:2401.12638,
   https://arxiv.org/abs/2401.12638, DOI: https://doi.org/10.46298/lmcs-21(1:22)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.SliceTopos
public import Papers.arxiv_2401_12638.AdhesivityToUnions
public import Papers.arxiv_2401_12638.DirectedGraphs
public import Papers.arxiv_2401_12638.UnionsToAdhesivity
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Subcanonical

import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Types.Monomorphisms

/-!
# An Embedding Theorem for $\mathcal{M}, \mathcal{N}$-Adhesive Categories

This module formalizes Section 6 of `arXiv:2401.12638` (`main.tex:1414-1545`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): the $\mathcal{M},\mathcal{N}$-pushout
coverage `mnCoverage` and Grothendieck topology `mnGrothendieckTopology`, pullback stability
(`cd`-structure), sheaf characterizations (`lem:cond`, `lem:cond2`), subcanonical Yoneda
embeddings `mnYoneda` and `mnUliftYoneda`, elementary topos embeddings (`Corollary 6.7`), and
non-vacuity.

## Main declarations

- `Papers.arxiv_2401_12638.mnPairObj`, `Papers.arxiv_2401_12638.mnPairHom`,
  `Papers.arxiv_2401_12638.isMNCoveringPresieve`: two-arrow $\mathcal{M},\mathcal{N}$-pushout
  covering families `{p, q}`.
- `Papers.arxiv_2401_12638.exists_pullback_isPushout_of_mnPushout`,
  `Papers.arxiv_2401_12638.mnCoverage`,
  `Papers.arxiv_2401_12638.mnGrothendieckTopology`: pullback stability (`cd`-structure) and
  generated Grothendieck topology.
- `Papers.arxiv_2401_12638.isSheaf_mnGrothendieckTopology_iff`,
  `Papers.arxiv_2401_12638.isSheaf_mnGrothendieckTopology_iff_map_isPullback`: sheaf
  characterizations (`lem:cond`, `lem:cond2`).
- `Papers.arxiv_2401_12638.subcanonical_mnGrothendieckTopology`,
  `Papers.arxiv_2401_12638.mnYoneda`, `Papers.arxiv_2401_12638.mnUliftYoneda`,
  `Papers.arxiv_2401_12638.isPushout_map_mnYoneda`,
  `Papers.arxiv_2401_12638.isPushout_map_mnUliftYoneda`: subcanonicity and full, faithful,
  pullback- and $\mathcal{M},\mathcal{N}$-pushout-preserving embeddings.
- `Papers.arxiv_2401_12638.isElementaryTopos_mnSheaf`,
  `Papers.arxiv_2401_12638.exists_elementaryTopos_embedding_of_isMNAdhesive`: elementary topos
  embedding (`Corollary 6.7`).
- `Papers.arxiv_2401_12638.nonvacuity_mnEmbedding_type`,
  `Papers.arxiv_2401_12638.nonvacuity_proper_mnAdhesive_sgraph`: joint non-vacuity witnesses.

## Source correspondence

- Definition (`main.tex:1417-1421`): `mnPairObj`, `mnPairHom`, `isMNCoveringPresieve`
- Prop (`main.tex:1423-1435`) & Rem (`main.tex:1438-1439`):
  `exists_pullback_isPushout_of_mnPushout`, `mnCoverage`, `mnGrothendieckTopology`
- Lemma `\label{lem:cond}` (`main.tex:1448-1482`): `isSheaf_mnGrothendieckTopology_iff`
- Lemma `\label{lem:cond2}` (`main.tex:1485-1515`):
  `isSheaf_mnGrothendieckTopology_iff_map_isPullback`
- Main Theorem (`main.tex:1519-1536`): `subcanonical_mnGrothendieckTopology`, `mnYoneda`,
  `mnUliftYoneda`, `mnYonedaCompSheafToPresheaf`, `mnUliftYonedaCompSheafToPresheaf`,
  `mnYonedaFullyFaithful`, `mnUliftYonedaFullyFaithful`, `preservesLimitsOfSize_mnYoneda`,
  `preservesLimitsOfSize_mnUliftYoneda`, `isPushout_map_mnYoneda`, `isPushout_map_mnUliftYoneda`
- Corollary (`main.tex:1538-1540`): `isElementaryTopos_mnSheaf`,
  `exists_elementaryTopos_embedding_of_isMNAdhesive`

## Formalization Notes

- Typographical diagram-label swap in `main.tex:1454, 1469, 1480-1481, 1501`: `main.tex:1452`
  gives `m : N₀ ⟶ Y`, `n : N₀ ⟶ Z`, `p : Z ⟶ X`, `q : Y ⟶ X`, so contravariantly `F(q)` lands
  in `F(Y)` (followed by `F(m)`) and `F(p)` lands in `F(Z)` (followed by `F(n)`), whereas the
  diagrams print `F(p)`/`F(q)` (and `F(m)`/`F(n)` at `1454`) swapped. Formalized with well-typed
  `F.map q.op`, `F.map p.op`, `F.map m.op`, `F.map n.op`. No mathematical errata occur in Sec. 6.
-/

public section

universe w v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Covering Families and the $\mathcal{M}, \mathcal{N}$-Pushout Coverage -/

section Coverage

variable {C : Type u}

/-- Indexing object map `{true ↦ Z, false ↦ Y}` for the two-arrow covering family `{p, q}` of an
`M, N`-pushout square. -/
@[expose] def mnPairObj (Z Y : C) : Bool → C
  | true => Z
  | false => Y

@[simp] theorem mnPairObj_true (Z Y : C) : mnPairObj Z Y true = Z := rfl

@[simp] theorem mnPairObj_false (Z Y : C) : mnPairObj Z Y false = Y := rfl

variable [Category.{v} C]

/-- Indexing morphism map `{true ↦ p, false ↦ q}` for the two-arrow covering family `{p, q}` of
an `M, N`-pushout square. -/
@[expose] def mnPairHom {X Y Z : C} (p : Z ⟶ X) (q : Y ⟶ X) :
    ∀ b : Bool, mnPairObj Z Y b ⟶ X
  | true => p
  | false => q

@[simp] theorem mnPairHom_true {X Y Z : C} (p : Z ⟶ X) (q : Y ⟶ X) :
    mnPairHom p q true = p := rfl

@[simp] theorem mnPairHom_false {X Y Z : C} (p : Z ⟶ X) (q : Y ⟶ X) :
    mnPairHom p q false = q := rfl

/-- A presieve `R` on `X : C` is an `M, N`-covering presieve if it equals `Presieve.ofArrows` of
the pair `{p, q}` of cocone legs of some `M, N`-pushout square `(n, m, p, q)`. -/
def isMNCoveringPresieve (M N : MorphismProperty C) {X : C} (R : Presieve X) : Prop :=
  ∃ (N₀ Y Z : C) (n : N₀ ⟶ Z) (m : N₀ ⟶ Y) (p : Z ⟶ X) (q : Y ⟶ X),
    M m ∧ N n ∧ IsPushout n m p q ∧ R = Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q)

lemma isMNCoveringPresieve_def (M N : MorphismProperty C) {X : C} (R : Presieve X) :
    isMNCoveringPresieve M N R =
      ∃ (N₀ Y Z : C) (n : N₀ ⟶ Z) (m : N₀ ⟶ Y) (p : Z ⟶ X) (q : Y ⟶ X),
        M m ∧ N n ∧ IsPushout n m p q ∧
        R = Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q) := by rfl

@[simp] theorem isMNCoveringPresieve_iff {M N : MorphismProperty C} {X : C} {R : Presieve X} :
    isMNCoveringPresieve M N R ↔
      ∃ (N₀ Y Z : C) (n : N₀ ⟶ Z) (m : N₀ ⟶ Y) (p : Z ⟶ X) (q : Y ⟶ X),
        M m ∧ N n ∧ IsPushout n m p q ∧
        R = Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q) := by rfl

/-- The two-arrow presieve `{p, q}` formed by the cocone legs of an `M, N`-pushout square is an
`M, N`-covering presieve. -/
theorem isMNCoveringPresieve_ofArrows {M N : MorphismProperty C} {N₀ Y Z X : C}
    {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    isMNCoveringPresieve M N (Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q)) :=
  ⟨N₀, Y, Z, n, m, p, q, hm, hn, H, rfl⟩

private lemma isStablePushout_and_isPullback_of_nadhesive {N : MorphismProperty C}
    {X Y Z W : C} {n : X ⟶ Z} {m : X ⟶ Y} {p : Z ⟶ W} {q : Y ⟶ W}
    (H : IsPushout n m p q) (hn : N n) (hm : nadhesiveMorphisms N m) :
    IsStablePushout H ∧ IsPullback n m p q := by
  obtain ⟨W₀, p₀, q₀, H₀, hS₀, hpb₀⟩ :=
    (mem_npreadhesiveMorphisms_iff.mp (nadhesiveMorphisms_le_npreadhesiveMorphisms N m hm)) n hn
  let e : W₀ ≅ W := H₀.isColimit.coconePointUniqueUpToIso H.isColimit
  have hL : p₀ ≫ e.hom = p :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.left
  have hR : q₀ ≫ e.hom = q :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.right
  exact ⟨isStablePushout_of_isPushout hS₀ H, IsPullback.of_iso hpb₀ (Iso.refl X) (Iso.refl Z)
    (Iso.refl Y) e (by simp) (by simp) (by simp [hL]) (by simp [hR])⟩

/-- Pullback stability and cd-structure cube property: in a category with pullbacks equipped with
a preadhesive structure `(M, N)` satisfying `M ≤ nadhesiveMorphisms N`, pulling back an
`M, N`-pushout square `(n, m, p, q)` along any `f : W ⟶ X` yields an `M, N`-pushout square
`(n', m', p', q')` over `W` whose vertical faces are pullbacks and whose bottom presieve factors
through `{p, q}` along `f`. -/
theorem exists_pullback_isPushout_of_mnPushout [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hMad : M ≤ nadhesiveMorphisms N)
    {N₀ Y Z X W : C} {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) (f : W ⟶ X) :
    ∃ (N₀' Y' Z' : C) (n' : N₀' ⟶ Z') (m' : N₀' ⟶ Y') (p' : Z' ⟶ W) (q' : Y' ⟶ W)
      (g : N₀' ⟶ N₀) (w : Y' ⟶ Y) (z : Z' ⟶ Z),
      M m' ∧ N n' ∧ IsPushout n' m' p' q' ∧
      IsPullback g m' m w ∧ IsPullback n' g z n ∧
      IsPullback w q' q f ∧ IsPullback z p' p f ∧
      (Presieve.ofArrows (mnPairObj Z' Y') (mnPairHom p' q')).FactorsThruAlong
        (Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q)) f := by
  let w := pullback.fst q f; let q' := pullback.snd q f
  have hpb_w : IsPullback w q' q f := IsPullback.of_hasPullback q f
  let z := pullback.fst p f; let p' := pullback.snd p f
  have hpb_z : IsPullback z p' p f := IsPullback.of_hasPullback p f
  let g := pullback.fst m w; let m' := pullback.snd m w
  have hpb_g : IsPullback g m' m w := IsPullback.of_hasPullback m w
  obtain ⟨n', ⟨hn'_p', hn'_z⟩, _⟩ := existsUnique_cube_pullback_lift
    H.flip.toCommSq hpb_g.flip.toCommSq hpb_w.flip.toCommSq hpb_z.flip
  have hpb_n' : IsPullback n' g z n := isPullback_left_of_cube
    H.flip.toCommSq ⟨hn'_p'.symm⟩ ⟨hn'_z⟩ hpb_z.flip hpb_w.flip hpb_g.flip
  have hm' : M m' := hPre.pullback_left.of_isPullback hpb_g hm
  have hn' : N n' := hPre.pullback_right.of_isPullback hpb_n'.flip hn
  obtain ⟨hS, _⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
  have H' : IsPushout n' m' p' q' := (isStablePushout_iff H).mp hS n' m' p' q' g z w f
    hpb_n' hpb_g.flip hpb_z.flip hpb_w.flip ⟨hn'_p'⟩
  refine ⟨_, _, _, n', m', p', q', g, w, z, hm', hn', H', hpb_g, hpb_n', hpb_w, hpb_z, ?_⟩
  rintro _ _ ⟨i⟩
  cases i <;> dsimp only [mnPairObj, mnPairHom]
  · exact ⟨_, w, q, Presieve.ofArrows.mk false, hpb_w.w⟩
  · exact ⟨_, z, p, Presieve.ofArrows.mk true, hpb_z.w⟩

/-- The coverage `J_{M,N}` whose covering presieves are the cocone pairs `{p, q}` of
`M, N`-pushout squares. -/
def mnCoverage [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N) : Coverage C where
  coverings _ := {R | isMNCoveringPresieve M N R}
  pullback _ _ f _ hR := by
    obtain ⟨N₀, Y, Z, n, m, p, q, hm, hn, H, rfl⟩ := isMNCoveringPresieve_iff.mp hR
    obtain ⟨_, _, _, n', m', p', q', _, _, _, hm', hn', H', _, _, _, _, hfac⟩ :=
      exists_pullback_isPushout_of_mnPushout hPre hMad hm hn H f
    exact ⟨Presieve.ofArrows (mnPairObj _ _) (mnPairHom p' q'),
      isMNCoveringPresieve_ofArrows hm' hn' H', hfac⟩

theorem mnCoverage_coverings [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N) (X : C) :
    (mnCoverage hPre hMad).coverings X = {R | isMNCoveringPresieve M N R} := by rfl

@[simp] theorem mem_mnCoverage_iff [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    {X : C} {R : Presieve X} :
    R ∈ (mnCoverage hPre hMad) X ↔ isMNCoveringPresieve M N R := by rfl

/-- The Grothendieck topology generated by the `M, N`-pushout coverage `mnCoverage`. -/
def mnGrothendieckTopology [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N) :
    GrothendieckTopology C :=
  (mnCoverage hPre hMad).toGrothendieck

lemma mnGrothendieckTopology_def [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N) :
    mnGrothendieckTopology hPre hMad = (mnCoverage hPre hMad).toGrothendieck := by rfl

end Coverage

/-! ### 2. Sheaf Characterizations (`lem:cond` and `lem:cond2`) -/

section SheafCharacterizations

variable {C : Type u} [Category.{v} C]

private lemma fam_compat_of_pullback {F : Cᵒᵖ ⥤ Type w} {S : Type w} {A B X₀ W : C}
    {fA : S ⟶ F.obj ⟨A⟩} {fB : S ⟶ F.obj ⟨B⟩} {p₁ : X₀ ⟶ A} {p₂ : X₀ ⟶ B}
    {g₁ : W ⟶ A} {g₂ : W ⟶ B} {k : W ⟶ X₀} (h1 : k ≫ p₁ = g₁) (h2 : k ≫ p₂ = g₂)
    (hcomp : fA ≫ F.map p₁.op = fB ≫ F.map p₂.op) (s : S) :
    F.map g₁.op (fA s) = F.map g₂.op (fB s) := by
  have h : fA ≫ F.map g₁.op = fB ≫ F.map g₂.op := by
    rw [← h1, ← h2, op_comp, F.map_comp, op_comp, F.map_comp, ← Category.assoc, hcomp,
      Category.assoc]
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom h s

/-- A presheaf `F : Cᵒᵖ ⥤ Type w` is a sheaf for `mnGrothendieckTopology` if and only if for
every `M, N`-pushout `(n, m, p, q)` and every kernel-pair pullback `(y₁, y₂)` of `q` along `q`,
`F` maps `(p, q)` to the equalizer-type pullback-compatible amalgamation diagram. -/
theorem isSheaf_mnGrothendieckTopology_iff [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hMad : M ≤ nadhesiveMorphisms N) (F : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (mnGrothendieckTopology hPre hMad) F ↔
      ∀ ⦃N₀ Y Z X K : C⦄ {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
        {y₁ y₂ : K ⟶ Y},
        M m → N n → IsPushout n m p q → IsPullback y₁ y₂ q q →
        ∀ (S : Type w) (f₁ : S ⟶ F.obj ⟨Y⟩) (f₂ : S ⟶ F.obj ⟨Z⟩),
          f₁ ≫ F.map m.op = f₂ ≫ F.map n.op →
          f₁ ≫ F.map y₁.op = f₁ ≫ F.map y₂.op →
          ∃! f : S ⟶ F.obj ⟨X⟩, f ≫ F.map q.op = f₁ ∧ f ≫ F.map p.op = f₂ := by
  rw [mnGrothendieckTopology_def, Presieve.isSheaf_coverage]
  constructor
  · intro hsh N₀ Y Z X K n m p q y₁ y₂ hm hn H hpbK S f₁ f₂ hmn hy
    have hfor := (Presieve.isSheafFor_arrows_iff (P := F) (π := mnPairHom p q)).mp
      (hsh (Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q))
        ((mem_mnCoverage_iff hPre hMad).mpr (isMNCoveringPresieve_ofArrows hm hn H)))
    obtain ⟨_, hpbH⟩ := isStablePushout_and_isPullback_of_nadhesive H hn (hMad m hm)
    have : Mono p := (MorphismProperty.monomorphisms.iff p).mp
      (hPre.mono_le p (hPre.pushout_left.of_isPushout H hm))
    let fam (s : S) : ∀ b : Bool, F.obj ⟨mnPairObj Z Y b⟩
      | true => f₂ s
      | false => f₁ s
    have hcomp (s : S) : Presieve.Arrows.Compatible F (mnPairHom p q) (fam s) := by
      intro i j W g₁ g₂ hij
      cases i <;> cases j
      · exact fam_compat_of_pullback (hpbK.lift_fst g₁ g₂ hij) (hpbK.lift_snd g₁ g₂ hij) hy s
      · exact fam_compat_of_pullback (hpbH.flip.lift_fst g₁ g₂ hij)
          (hpbH.flip.lift_snd g₁ g₂ hij) hmn s
      · exact fam_compat_of_pullback (hpbH.lift_fst g₁ g₂ hij)
          (hpbH.lift_snd g₁ g₂ hij) hmn.symm s
      · rw [(cancel_mono p).mp hij]
    refine ⟨↾fun s ↦ (hfor (fam s) (hcomp s)).choose,
      ⟨by ext s; exact (hfor (fam s) (hcomp s)).choose_spec.1 false,
       by ext s; exact (hfor (fam s) (hcomp s)).choose_spec.1 true⟩,
      fun g ⟨hg1, hg2⟩ ↦ by
        ext s; refine (hfor (fam s) (hcomp s)).choose_spec.2 (g s) ?_
        rintro (_ | _) <;> [exact ConcreteCategory.congr_hom hg1 s;
          exact ConcreteCategory.congr_hom hg2 s]⟩
  · intro Hcond X R hR
    obtain ⟨N₀, Y, Z, n, m, p, q, hm, hn, H, rfl⟩ :=
      isMNCoveringPresieve_iff.mp ((mem_mnCoverage_iff hPre hMad).mp hR)
    rw [Presieve.isSheafFor_arrows_iff]
    intro x hx
    let S : Type w := PUnit.{w + 1}
    let f₁ : S ⟶ F.obj ⟨Y⟩ := ↾fun _ ↦ x false
    let f₂ : S ⟶ F.obj ⟨Z⟩ := ↾fun _ ↦ x true
    have hmn : f₁ ≫ F.map m.op = f₂ ≫ F.map n.op := by
      ext _; exact hx false true N₀ m n H.w.symm
    have hy : f₁ ≫ F.map (pullback.fst q q).op = f₁ ≫ F.map (pullback.snd q q).op := by
      ext _; exact hx false false _ _ _ pullback.condition
    obtain ⟨f, ⟨hf1, hf2⟩, hf_uniq⟩ :=
      Hcond hm hn H (IsPullback.of_hasPullback q q) S f₁ f₂ hmn hy
    refine ⟨f PUnit.unit, fun b ↦ ?_, fun t' ht' ↦ ConcreteCategory.congr_hom
      (hf_uniq (↾fun _ ↦ t') ⟨by ext _; exact ht' false, by ext _; exact ht' true⟩) PUnit.unit⟩
    cases b <;> [exact ConcreteCategory.congr_hom hf1 PUnit.unit;
      exact ConcreteCategory.congr_hom hf2 PUnit.unit]

/-- When additionally `splitMonomorphisms C ≤ M ⊓ N` and `M` is closed under `M, N`-unions, a
presheaf `F : Cᵒᵖ ⥤ Type w` is a sheaf for `mnGrothendieckTopology` if and only if `F` sends every
`M, N`-pushout square to a pullback square in `Type w`. -/
theorem isSheaf_mnGrothendieckTopology_iff_map_isPullback [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hMad : M ≤ nadhesiveMorphisms N) (hsplit : splitMonomorphisms C ≤ M ⊓ N)
    (hclosed : IsClosedUnderMNUnions M N) (F : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (mnGrothendieckTopology hPre hMad) F ↔
      ∀ ⦃N₀ Y Z X : C⦄ {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X},
        M m → N n → IsPushout n m p q →
        IsPullback (F.map q.op) (F.map p.op) (F.map m.op) (F.map n.op) := by
  rw [isSheaf_mnGrothendieckTopology_iff hPre hMad F]
  constructor
  · intro Hcond N₀ Y Z X n m p q hm hn H
    obtain ⟨hpo_diag, _⟩ :=
      isPushout_and_isPullback_kernelPairDiag hPre hMad hsplit hclosed hm hn H
    have hdn : N (kernelPairDiag n) :=
      (hsplit _ ((mem_splitMonomorphisms_iff).mpr (isSplitMono_kernelPairDiag n))).2
    have : Mono (kernelPairDiag q) := (isSplitMono_kernelPairDiag q).mono
    have hpb_id := IsKernelPair.id_of_mono (kernelPairDiag q)
    have hy (s : PullbackCone (F.map m.op) (F.map n.op)) :
        s.fst ≫ F.map (pullback.fst q q).op = s.fst ≫ F.map (pullback.snd q q).op := by
      have hmn : s.fst ≫ F.map m.op = s.snd ≫ F.map n.op := s.condition
      let u₁ : s.pt ⟶ F.obj ⟨pullback q q⟩ := s.fst ≫ F.map (pullback.fst q q).op
      let u₂ : s.pt ⟶ F.obj ⟨pullback q q⟩ := s.fst ≫ F.map (pullback.snd q q).op
      let f₂' : s.pt ⟶ F.obj ⟨pullback n n⟩ := u₁ ≫ F.map (kernelPairMap H.toCommSq).op
      have hm_eq : kernelPairDiag n ≫ kernelPairMap H.toCommSq ≫ pullback.fst q q = m := by
        rw [← Category.assoc, kernelPairDiag_comp_kernelPairMap, Category.assoc,
          kernelPairDiag_fst, Category.comp_id]
      have hcomm_diag : s.fst ≫ F.map m.op = f₂' ≫ F.map (kernelPairDiag n).op := by
        dsimp only [f₂', u₁]; rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
          ← op_comp, ← op_comp, Category.assoc, hm_eq]
      have hu1_q : u₁ ≫ F.map (kernelPairDiag q).op = s.fst := by
        dsimp only [u₁]; rw [Category.assoc, ← F.map_comp, ← op_comp, kernelPairDiag_fst, op_id,
          F.map_id, Category.comp_id]
      have hu2_q : u₂ ≫ F.map (kernelPairDiag q).op = s.fst := by
        dsimp only [u₂]; rw [Category.assoc, ← F.map_comp, ← op_comp, kernelPairDiag_snd, op_id,
          F.map_id, Category.comp_id]
      have hu2_k : u₂ ≫ F.map (kernelPairMap H.toCommSq).op = f₂' := by
        dsimp only [f₂', u₁, u₂]
        calc s.fst ≫ F.map (pullback.snd q q).op ≫ F.map (kernelPairMap H.toCommSq).op
          _ = s.fst ≫ F.map m.op ≫ F.map (pullback.snd n n).op := by
              rw [← F.map_comp, ← op_comp, kernelPairMap_snd, op_comp, F.map_comp]
          _ = s.snd ≫ F.map (pullback.snd n n ≫ n).op := by
              rw [← Category.assoc, hmn, Category.assoc, ← F.map_comp, ← op_comp]
          _ = s.fst ≫ F.map m.op ≫ F.map (pullback.fst n n).op := by
              rw [← pullback.condition, op_comp, F.map_comp, ← Category.assoc, ← hmn,
                Category.assoc]
          _ = (s.fst ≫ F.map (pullback.fst q q).op) ≫ F.map (kernelPairMap H.toCommSq).op := by
              rw [← F.map_comp, ← op_comp, ← kernelPairMap_fst H.toCommSq, op_comp, F.map_comp,
                Category.assoc]
      obtain ⟨_, _, huniq_diag⟩ := Hcond hm hdn hpo_diag hpb_id s.pt s.fst f₂' hcomm_diag rfl
      exact (huniq_diag u₁ ⟨hu1_q, rfl⟩).trans (huniq_diag u₂ ⟨hu2_q, hu2_k⟩).symm
    let hex (s : PullbackCone (F.map m.op) (F.map n.op)) :=
      Hcond hm hn H (IsPullback.of_hasPullback q q) s.pt s.fst s.snd s.condition (hy s)
    refine ⟨⟨by rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, H.w]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ (hex s).choose) (fun s ↦ (hex s).choose_spec.1.1)
        (fun s ↦ (hex s).choose_spec.1.2)
        (fun s f hf1 hf2 ↦ (hex s).choose_spec.2 f ⟨hf1, hf2⟩)⟩⟩
  · intro Hpb N₀ Y Z X K n m p q y₁ y₂ hm hn H _ S f₁ f₂ hmn _
    have hpb := Hpb hm hn H
    refine ⟨hpb.lift f₁ f₂ hmn, ⟨hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩,
      fun f ⟨hf1, hf2⟩ ↦ hpb.hom_ext (hf1.trans (hpb.lift_fst _ _ _).symm)
        (hf2.trans (hpb.lift_snd _ _ _).symm)⟩

end SheafCharacterizations

/-! ### 3. Main Embedding Theorem and Corollary 6.7 -/

section EmbeddingTheorem

variable {C : Type u} [Category.{v} C]

/-- Main Embedding Theorem (part 1): under `IsPreadhesiveStructure M N`,
`M ≤ nadhesiveMorphisms N`, `splitMonomorphisms C ≤ M ⊓ N`, and `IsClosedUnderMNUnions M N`, the
`M, N`-pushout Grothendieck topology `mnGrothendieckTopology` is subcanonical. -/
theorem subcanonical_mnGrothendieckTopology [HasPullbacks C]
    {M N : MorphismProperty C} (hPre : IsPreadhesiveStructure M N)
    (hMad : M ≤ nadhesiveMorphisms N) (hsplit : splitMonomorphisms C ≤ M ⊓ N)
    (hclosed : IsClosedUnderMNUnions M N) :
    (mnGrothendieckTopology hPre hMad).Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun W ↦ ?_
  rw [isSheaf_mnGrothendieckTopology_iff_map_isPullback hPre hMad hsplit hclosed]
  exact fun _ _ _ _ _ _ _ _ _ _ H ↦ (CategoryTheory.yoneda.obj W).map_isPullback H.op

section
variable [HasPullbacks C] {M N : MorphismProperty C}
  (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
  (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)

/-- The Yoneda embedding `C ⥤ Sheaf (mnGrothendieckTopology hPre hMad) (Type v)` into sheaves on
`(C, J_{M,N})`. -/
noncomputable def mnYoneda : C ⥤ Sheaf (mnGrothendieckTopology hPre hMad) (Type v) :=
  @GrothendieckTopology.yoneda C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

lemma mnYoneda_def :
    mnYoneda hPre hMad hsplit hclosed =
      @GrothendieckTopology.yoneda C _ (mnGrothendieckTopology hPre hMad)
        (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed) := by rfl

/-- Universe-lifted Yoneda embedding
`C ⥤ Sheaf (mnGrothendieckTopology hPre hMad) (Type (max v w))` into sheaves on `(C, J_{M,N})`. -/
noncomputable def mnUliftYoneda : C ⥤ Sheaf (mnGrothendieckTopology hPre hMad) (Type (max v w)) :=
  @GrothendieckTopology.uliftYoneda.{w} C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

lemma mnUliftYoneda_def :
    mnUliftYoneda.{w} hPre hMad hsplit hclosed =
      @GrothendieckTopology.uliftYoneda.{w} C _ (mnGrothendieckTopology hPre hMad)
        (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed) := by rfl

/-- Factorization of the ordinary Yoneda embedding through `mnYoneda`. -/
noncomputable def mnYonedaCompSheafToPresheaf :
    mnYoneda hPre hMad hsplit hclosed ⋙
        sheafToPresheaf (mnGrothendieckTopology hPre hMad) (Type v) ≅
      CategoryTheory.yoneda :=
  @GrothendieckTopology.yonedaCompSheafToPresheaf C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

/-- Factorization of the universe-lifted Yoneda embedding through `mnUliftYoneda`. -/
noncomputable def mnUliftYonedaCompSheafToPresheaf :
    mnUliftYoneda.{w} hPre hMad hsplit hclosed ⋙
        sheafToPresheaf (mnGrothendieckTopology hPre hMad) (Type (max v w)) ≅
      CategoryTheory.uliftYoneda.{w} :=
  @GrothendieckTopology.uliftYonedaCompSheafToPresheaf.{w} C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

/-- `mnYoneda` is fully faithful. -/
noncomputable def mnYonedaFullyFaithful :
    (mnYoneda hPre hMad hsplit hclosed).FullyFaithful :=
  @GrothendieckTopology.yonedaFullyFaithful C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

/-- Fullness of `mnYoneda`. -/
instance instFullMnYoneda : (mnYoneda hPre hMad hsplit hclosed).Full :=
  (mnYonedaFullyFaithful hPre hMad hsplit hclosed).full

/-- Faithfulness of `mnYoneda`. -/
instance instFaithfulMnYoneda : (mnYoneda hPre hMad hsplit hclosed).Faithful :=
  (mnYonedaFullyFaithful hPre hMad hsplit hclosed).faithful

/-- `mnUliftYoneda` is fully faithful. -/
noncomputable def mnUliftYonedaFullyFaithful :
    (mnUliftYoneda.{w} hPre hMad hsplit hclosed).FullyFaithful :=
  @GrothendieckTopology.fullyFaithfulUliftYoneda.{w} C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

/-- Fullness of `mnUliftYoneda`. -/
instance instFullMnUliftYoneda : (mnUliftYoneda.{w} hPre hMad hsplit hclosed).Full :=
  (mnUliftYonedaFullyFaithful hPre hMad hsplit hclosed).full

/-- Faithfulness of `mnUliftYoneda`. -/
instance instFaithfulMnUliftYoneda : (mnUliftYoneda.{w} hPre hMad hsplit hclosed).Faithful :=
  (mnUliftYonedaFullyFaithful hPre hMad hsplit hclosed).faithful

/-- `mnYoneda` preserves all limits (and in particular pullbacks). -/
instance preservesLimitsOfSize_mnYoneda :
    PreservesLimitsOfSize (mnYoneda hPre hMad hsplit hclosed) :=
  @GrothendieckTopology.preservesLimitsOfSize_yoneda C _ (mnGrothendieckTopology hPre hMad)
    (subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed)

/-- `mnUliftYoneda` preserves all limits (and in particular pullbacks). -/
instance preservesLimitsOfSize_mnUliftYoneda :
    PreservesLimitsOfSize (mnUliftYoneda.{w} hPre hMad hsplit hclosed) := by
  have : (mnGrothendieckTopology hPre hMad).Subcanonical :=
    subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed
  rw [mnUliftYoneda_def]
  exact ⟨fun {_} _ ↦ inferInstance⟩

end

private lemma sheaf_map_isPullback [HasPullbacks C] {M N : MorphismProperty C}
    {hPre : IsPreadhesiveStructure M N} {hMad : M ≤ nadhesiveMorphisms N}
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {N₀ Y Z X : C} {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q)
    (S : Sheaf (mnGrothendieckTopology hPre hMad) (Type w)) :
    IsPullback (S.obj.map q.op) (S.obj.map p.op) (S.obj.map m.op) (S.obj.map n.op) :=
  (isSheaf_mnGrothendieckTopology_iff_map_isPullback hPre hMad hsplit hclosed S.obj).mp
    ((isSheaf_iff_isSheaf_of_type _ _).mp S.property) hm hn H

private lemma isPushout_of_sheaf_equiv [HasPullbacks C] {M N : MorphismProperty C}
    {hPre : IsPreadhesiveStructure M N} {hMad : M ≤ nadhesiveMorphisms N}
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {N₀ Y Z X : C} {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q)
    (F : C ⥤ Sheaf (mnGrothendieckTopology hPre hMad) (Type w))
    (ev : ∀ {A : C} (S : Sheaf (mnGrothendieckTopology hPre hMad) (Type w)),
      (F.obj A ⟶ S) ≃ S.obj.obj ⟨A⟩)
    (hnat : ∀ {A B : C} (f : A ⟶ B) (S : Sheaf (mnGrothendieckTopology hPre hMad) (Type w))
      (g : F.obj B ⟶ S), ev S (F.map f ≫ g) = S.obj.map f.op (ev S g)) :
    IsPushout (F.map n) (F.map m) (F.map p) (F.map q) := by
  let hpb (s : PushoutCocone (F.map n) (F.map m)) :=
    sheaf_map_isPullback hsplit hclosed hm hn H s.pt
  let hex (s : PushoutCocone (F.map n) (F.map m)) := Types.exists_of_isPullback (hpb s)
    (ev s.pt s.inr) (ev s.pt s.inl)
    (by rw [← hnat, ← hnat]; exact congrArg (ev s.pt) s.condition.symm)
  refine ⟨⟨by rw [← F.map_comp, ← F.map_comp, H.w]⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ (ev s.pt).symm (hex s).choose)
    (fun s ↦ (ev s.pt).injective
      (by rw [hnat, Equiv.apply_symm_apply]; exact (hex s).choose_spec.2))
    (fun s ↦ (ev s.pt).injective
      (by rw [hnat, Equiv.apply_symm_apply]; exact (hex s).choose_spec.1))
    (fun s d hd1 hd2 ↦ (ev s.pt).injective (by
      rw [Equiv.apply_symm_apply]
      refine Types.ext_of_isPullback (hpb s)
        (by rw [← hnat]; exact (congrArg (ev s.pt) hd2).trans (hex s).choose_spec.1.symm)
        (by rw [← hnat]; exact (congrArg (ev s.pt) hd1).trans (hex s).choose_spec.2.symm)))⟩⟩

/-- Main Embedding Theorem (part 2, `Type v` target): `mnYoneda` sends every `M, N`-pushout
square to a pushout square in `Sheaf (mnGrothendieckTopology hPre hMad) (Type v)`. -/
theorem isPushout_map_mnYoneda [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {N₀ Y Z X : C} {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    let F := mnYoneda hPre hMad hsplit hclosed
    IsPushout (F.map n) (F.map m) (F.map p) (F.map q) := by
  let J := mnGrothendieckTopology hPre hMad
  have : J.Subcanonical := subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed
  dsimp only; rw [mnYoneda_def]
  exact isPushout_of_sheaf_equiv hsplit hclosed hm hn H J.yoneda
    (fun _ ↦ J.yonedaEquiv) (fun f _ g ↦ (J.yonedaEquiv_naturality g f).symm)

/-- Main Embedding Theorem (part 2, `Type (max v w)` target): `mnUliftYoneda` sends every
`M, N`-pushout square to a pushout square in `Sheaf (mnGrothendieckTopology hPre hMad)`. -/
theorem isPushout_map_mnUliftYoneda [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hclosed : IsClosedUnderMNUnions M N)
    {N₀ Y Z X : C} {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X}
    (hm : M m) (hn : N n) (H : IsPushout n m p q) :
    let F := mnUliftYoneda.{w} hPre hMad hsplit hclosed
    IsPushout (F.map n) (F.map m) (F.map p) (F.map q) := by
  let J := mnGrothendieckTopology hPre hMad
  have : J.Subcanonical := subcanonical_mnGrothendieckTopology hPre hMad hsplit hclosed
  dsimp only; rw [mnUliftYoneda_def]
  exact isPushout_of_sheaf_equiv hsplit hclosed hm hn H (GrothendieckTopology.uliftYoneda.{w} J)
    (fun _ ↦ J.uliftYonedaEquiv) (fun f _ g ↦ (J.uliftYonedaEquiv_naturality g f).symm)

/-- Concrete elementary topos structure on the sheaf category `Sheaf (mnGrothendieckTopology ...)
(Type (max u v))`. -/
theorem isElementaryTopos_mnSheaf [HasPullbacks C] {M N : MorphismProperty C}
    (hPre : IsPreadhesiveStructure M N) (hMad : M ≤ nadhesiveMorphisms N) :
    IsElementaryTopos (Sheaf (mnGrothendieckTopology hPre hMad) (Type (max u v))) :=
  CategoryTheory.isElementaryTopos_sheaf C (mnGrothendieckTopology hPre hMad)

/-- Every `M, N`-adhesive category with pullbacks such that `M ⊓ N` contains all split
monomorphisms and `N` contains all `M, N`-codiagonals embeds fully and faithfully into an
elementary topos via a functor preserving pullbacks and sending `M, N`-pushouts to pushouts. -/
theorem exists_elementaryTopos_embedding_of_isMNAdhesive [HasPullbacks C]
    {M N : MorphismProperty C} (hMN : IsMNAdhesive M N)
    (hsplit : splitMonomorphisms C ≤ M ⊓ N) (hcodiag : isMNCodiagonal M N ≤ N) :
    ∃ (E : Type (max u v + 1)) (_ : Category.{max u v} E),
      IsElementaryTopos E ∧
      ∃ (F : C ⥤ E), F.Full ∧ F.Faithful ∧
        PreservesLimitsOfShape WalkingCospan F ∧
        ∀ ⦃N₀ Y Z X : C⦄ {n : N₀ ⟶ Z} {m : N₀ ⟶ Y} {p : Z ⟶ X} {q : Y ⟶ X},
          M m → N n → IsPushout n m p q →
          IsPushout (F.map n) (F.map m) (F.map p) (F.map q) := by
  have hclosed := isClosedUnderMNUnions_of_isMNAdhesive hMN hsplit hcodiag
  let hPre := hMN.preadhesive
  let hMad := hMN.le_nadhesiveMorphisms
  let E := Sheaf (mnGrothendieckTopology hPre hMad) (Type (max u v))
  let F := mnUliftYoneda.{u} hPre hMad hsplit hclosed
  refine ⟨E, inferInstance, isElementaryTopos_mnSheaf hPre hMad, F,
    inferInstance, inferInstance, inferInstance, fun _ _ _ _ _ _ _ _ hm hn H ↦
      isPushout_map_mnUliftYoneda hPre hMad hsplit hclosed hm hn H⟩

end EmbeddingTheorem

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma type_pushout_empty_punit :
    IsPushout (↾Empty.elim : Empty ⟶ PUnit) (↾Empty.elim : Empty ⟶ PUnit)
      (↾fun _ ↦ true : PUnit ⟶ Bool) (↾fun _ ↦ false : PUnit ⟶ Bool) :=
  IsPushout.mk' (by ext x; exact Empty.elim x)
    (fun _ _ _ h1 h2 ↦ by ext b; cases b <;>
      [exact ConcreteCategory.congr_hom h2 .unit; exact ConcreteCategory.congr_hom h1 .unit])
    (fun _ a b _ ↦ ⟨↾fun c ↦ if c then a .unit else b .unit, by ext ⟨⟩; rfl, by ext ⟨⟩; rfl⟩)

/-- Joint non-vacuity witness 1: on `Type 0` with `M = monomorphisms` and `N = ⊤`, all hypotheses
of the union-adhesivity equivalence, sheaf characterization, and topos-embedding theorems hold
jointly on a non-degenerate category with pairwise non-isomorphic objects (`Empty`, `PUnit`,
`Bool`) and a nontrivial `M, N`-pushout. -/
theorem nonvacuity_mnEmbedding_type :
    let C := Type 0
    let M := MorphismProperty.monomorphisms C
    let N : MorphismProperty C := ⊤
    ∃ (hMN : IsMNAdhesive M N) (hsplit : splitMonomorphisms C ≤ M ⊓ N)
      (hclosed : IsClosedUnderMNUnions M N),
      isMNCodiagonal M N ≤ N ∧
      (¬ Nonempty (Empty ≅ PUnit)) ∧ (¬ Nonempty (PUnit ≅ Bool)) ∧ (¬ Nonempty (Empty ≅ Bool)) ∧
      (∃ (N₀ Y Z X : C) (n : N₀ ⟶ Z) (m : N₀ ⟶ Y) (p : Z ⟶ X) (q : Y ⟶ X),
        M m ∧ N n ∧ IsPushout n m p q ∧ ¬ IsIso m) ∧
      IsElementaryTopos (Sheaf (mnGrothendieckTopology hMN.preadhesive hMN.le_nadhesiveMorphisms)
        (Type 1)) ∧
      (mnUliftYoneda.{1} hMN.preadhesive hMN.le_nadhesiveMorphisms hsplit hclosed).Full ∧
      (mnUliftYoneda.{1} hMN.preadhesive hMN.le_nadhesiveMorphisms hsplit hclosed).Faithful := by
  let C := Type 0
  let M := MorphismProperty.monomorphisms C
  let N : MorphismProperty C := ⊤
  have hMN : IsMNAdhesive M N := adhesive_iff_isMNAdhesive.mp (inferInstance : Adhesive C)
  have hsplit : splitMonomorphisms C ≤ M ⊓ N := fun _ _ f hf ↦
    ⟨(MorphismProperty.monomorphisms.iff f).mpr (mem_splitMonomorphisms_iff.mp hf).mono, trivial⟩
  have hcodiag : isMNCodiagonal M N ≤ N := fun _ _ _ _ ↦ trivial
  have hclosed := isClosedUnderMNUnions_of_isMNAdhesive hMN hsplit hcodiag
  refine ⟨hMN, hsplit, hclosed, hcodiag, fun ⟨e⟩ ↦ Empty.elim (e.inv .unit), ?_,
    fun ⟨e⟩ ↦ Empty.elim (e.inv false), ?_,
    isElementaryTopos_mnSheaf hMN.preadhesive hMN.le_nadhesiveMorphisms,
    inferInstance, inferInstance⟩
  · rintro ⟨e⟩
    have h01 := e.inv_hom_id
    have hf : e.hom (e.inv false) = false := congrArg (fun φ : Bool ⟶ Bool ↦ φ false) h01
    have ht : e.hom (e.inv true) = true := congrArg (fun φ : Bool ⟶ Bool ↦ φ true) h01
    rw [Subsingleton.elim (e.inv true) (e.inv false)] at ht
    exact Bool.false_ne_true (hf.symm.trans ht)
  · have hm_mono : Mono (↾Empty.elim : Empty ⟶ PUnit) :=
      (mono_iff_injective _).mpr fun a _ _ ↦ Empty.elim a
    exact ⟨Empty, PUnit, PUnit, Bool, ↾Empty.elim, ↾Empty.elim, ↾fun _ ↦ true, ↾fun _ ↦ false,
      (MorphismProperty.monomorphisms.iff _).mpr hm_mono, trivial, type_pushout_empty_punit,
      fun _ ↦ Empty.elim (ConcreteCategory.hom (inv (↾Empty.elim : Empty ⟶ PUnit)) .unit)⟩

private def mkSimple {V E : Type 0} (s t : E → V)
    (h : ∀ e₁ e₂, s e₁ = s e₂ → t e₁ = t e₂ → e₁ = e₂) : SimpleDirectedGraph.{0} :=
  ⟨{ obj := fun | .zero => E | .one => V
     map := fun {X Y} f ↦ match X, Y, f with
       | .zero, .one, .left => ↾s | .zero, .one, .right => ↾t | _, _, .id _ => 𝟙 _
     map_id := fun X ↦ by cases X <;> rfl
     map_comp := fun {X Y Z} f g ↦ by
       cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;>
         simp only [Category.id_comp, Category.comp_id] <;> rfl },
   mem_simpleDirectedGraphProperty_iff.mpr (graphHasSimpleEdges_iff.mpr h)⟩

private def mkEmptySimple (V : Type 0) : SimpleDirectedGraph.{0} :=
  mkSimple (V := V) (E := Empty) Empty.elim Empty.elim fun e _ _ _ ↦ Empty.elim e

private def mkEmptyGraphHom {V : Type 0} {H : SimpleDirectedGraph.{0}}
    (fV : V → H.obj.obj .one) : mkEmptySimple V ⟶ H :=
  ObjectProperty.homMk
    { app := fun | .zero => ↾Empty.elim | .one => ↾fV
      naturality := fun {X Y} f ↦ by cases f <;> [ext e; ext e; simp] <;> exact Empty.elim e }

/-- Joint non-vacuity witness 2: `SimpleDirectedGraph.{0}` with `M = regularMono` and
`N = monomorphisms` is a non-degenerate `M, N`-adhesive category with pullbacks and
`splitMonomorphisms ≤ M ⊓ N`, such that `M ≠ monomorphisms` and `N ≠ ⊤`, its sheaf category is
an elementary topos, and it has pairwise non-isomorphic objects and a nontrivial `M, N`-pushout
covering presieve. -/
theorem nonvacuity_proper_mnAdhesive_sgraph :
    let C := SimpleDirectedGraph.{0}
    let M := MorphismProperty.regularMono C
    let N := MorphismProperty.monomorphisms C
    ∃ (hMN : IsMNAdhesive M N),
      splitMonomorphisms C ≤ M ⊓ N ∧
      M ≠ MorphismProperty.monomorphisms C ∧ N ≠ ⊤ ∧
      IsElementaryTopos (Sheaf (mnGrothendieckTopology hMN.preadhesive
        hMN.le_nadhesiveMorphisms) (Type 1)) ∧
      (∃ G₀ G₁ G₂ : C,
        ¬ Nonempty (G₀ ≅ G₁) ∧ ¬ Nonempty (G₁ ≅ G₂) ∧ ¬ Nonempty (G₀ ≅ G₂)) ∧
      (∃ (N₀ Y Z X : C) (n : N₀ ⟶ Z) (m : N₀ ⟶ Y) (p : Z ⟶ X) (q : Y ⟶ X),
        M m ∧ N n ∧ IsPushout n m p q ∧ ¬ IsIso m ∧
        isMNCoveringPresieve M N (Presieve.ofArrows (mnPairObj Z Y) (mnPairHom p q))) := by
  let C := SimpleDirectedGraph.{0}
  let M := MorphismProperty.regularMono C
  let N := MorphismProperty.monomorphisms C
  have hMN : IsMNAdhesive M N := isMNAdhesive_sgraph_reg_mono.{0}
  have hsplit : splitMonomorphisms C ≤ M ⊓ N := fun _ _ f hf ↦ by
    have : IsSplitMono f := mem_splitMonomorphisms_iff.mp hf
    exact ⟨(MorphismProperty.regularMono_iff f).mpr ⟨⟨RegularMono.ofIsSplitMono f⟩⟩,
      (MorphismProperty.monomorphisms.iff f).mpr inferInstance⟩
  let g0 := mkEmptySimple Empty; let g1 := mkEmptySimple PUnit; let g2 := mkEmptySimple Bool
  let gE := mkSimple (V := Bool) (E := PUnit) (fun _ ↦ false) (fun _ ↦ true) fun _ _ _ _ ↦ rfl
  let ι : g2 ⟶ gE := mkEmptyGraphHom id
  have hι_mono : N ι := (MorphismProperty.monomorphisms.iff ι).mpr
    (simpleDirectedGraphProperty.ι.mono_of_mono_map ((NatTrans.mono_iff_mono_app ι.hom).mpr
      fun | .zero => (mono_iff_injective _).mpr fun a _ _ ↦ Empty.elim a
          | .one => (mono_iff_injective _).mpr fun _ _ h ↦ h))
  have hι_not_M : ¬ M ι := fun hreg ↦ by
    dsimp only [M] at hreg
    rw [regularMono_sgraph_iff_inducedSubgraph, mem_inducedSubgraphSGraph_iff] at hreg
    exact Empty.elim (hreg.2 .unit ⟨false, rfl⟩ ⟨true, rfl⟩).choose
  let π : g2 ⟶ g1 := mkEmptyGraphHom (fun _ ↦ .unit)
  let topR : g1 ⟶ g2 := mkEmptyGraphHom (fun _ ↦ true)
  let botR : g1 ⟶ g2 := mkEmptyGraphHom (fun _ ↦ false)
  have hπ_not_N : ¬ N π := fun hmono ↦ by
    dsimp only [N] at hmono
    have : Mono π := (MorphismProperty.monomorphisms.iff π).mp hmono
    have heq : botR = topR :=
      (cancel_mono π).mp (by ext j x; cases j <;> [exact Empty.elim x; rfl])
    exact Bool.false_ne_true (congrArg (fun φ : g1 ⟶ g2 ↦ φ.hom.app .one .unit) heq)
  let botM : g0 ⟶ g1 := mkEmptyGraphHom Empty.elim
  have hbotM_reg : M botM := by
    dsimp only [M]; rw [regularMono_sgraph_iff_inducedSubgraph, mem_inducedSubgraphSGraph_iff]
    refine ⟨(NatTrans.mono_iff_mono_app botM.hom).mpr
      fun | .zero => (mono_iff_injective _).mpr fun a _ _ ↦ Empty.elim a
          | .one => (mono_iff_injective _).mpr fun a _ _ ↦ Empty.elim a, fun e _ _ ↦ Empty.elim e⟩
  have hbotM_mono : N botM :=
    (MorphismProperty.monomorphisms.iff botM).mpr hbotM_reg.regularMono.some.mono
  have Hpo : IsPushout botM botM topR botR := IsPushout.mk'
    (by ext j x; cases j <;> exact Empty.elim x)
    (fun T _ _ h1 h2 ↦ by
      ext j x; cases j with
      | zero => exact Empty.elim x
      | one => cases x <;>
        [exact congrArg (fun k : g1 ⟶ T ↦ k.hom.app .one .unit) h2;
         exact congrArg (fun k : g1 ⟶ T ↦ k.hom.app .one .unit) h1])
    (fun _ a b _ ↦
      ⟨mkEmptyGraphHom (fun c ↦ cond c (a.hom.app .one .unit) (b.hom.app .one .unit)),
       by ext j x; cases j <;> [exact Empty.elim x; rfl],
       by ext j x; cases j <;> [exact Empty.elim x; rfl]⟩)
  refine ⟨hMN, hsplit, fun hEq ↦ hι_not_M (by dsimp only [M]; rw [hEq]; exact hι_mono),
    fun hEq ↦ hπ_not_N (by dsimp only [N]; rw [hEq]; trivial),
    isElementaryTopos_mnSheaf hMN.preadhesive hMN.le_nadhesiveMorphisms,
    ⟨g0, g1, g2, fun ⟨e⟩ ↦ Empty.elim (e.inv.hom.app .one .unit), ?_,
      fun ⟨e⟩ ↦ Empty.elim (e.inv.hom.app .one false)⟩,
    ⟨g0, g1, g1, g2, botM, botM, topR, botR, hbotM_reg, hbotM_mono, Hpo,
      fun _ ↦ Empty.elim ((inv botM).hom.app .one .unit),
      isMNCoveringPresieve_ofArrows hbotM_reg hbotM_mono Hpo⟩⟩
  rintro ⟨e⟩
  have h01 := e.inv_hom_id
  have hf : e.hom.hom.app .one (e.inv.hom.app .one false) = false :=
    congrArg (fun φ : g2 ⟶ g2 ↦ φ.hom.app .one false) h01
  have ht : e.hom.hom.app .one (e.inv.hom.app .one true) = true :=
    congrArg (fun φ : g2 ⟶ g2 ↦ φ.hom.app .one true) h01
  rw [Subsingleton.elim (α := PUnit) (e.inv.hom.app .one true) (e.inv.hom.app .one false)] at ht
  exact Bool.false_ne_true (hf.symm.trans ht)

end NonVacuity

end Papers.arxiv_2401_12638
