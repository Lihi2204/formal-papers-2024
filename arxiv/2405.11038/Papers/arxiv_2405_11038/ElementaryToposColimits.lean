module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import PaperLib.CategoryTheory.Logic.ElementaryTopos

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial

/-!
# Finite Colimits in Elementary Topoi (`arXiv:2405.11038`, Section 3 Support)

This module proves Mikkelsen's theorem constructing all finite colimits (`HasInitial`,
`HasStrictInitialObjects`, `HasBinaryCoproducts`, `HasCoequalizers`, and `HasFiniteColimits`) in
any Lawvere–Tierney elementary topos `E` (`[IsElementaryTopos E]`), together with internal
universal quantification `forallΩ` and internal disjunction `disjΩ` on `E ⟶ 𝒞.Ω`.

All limit/colimit constructors are exposed as non-instance theorems/definitions to avoid typeclass
diamonds on concrete elementary topoi such as `Type u`, presheaves, and sheaves.

## Main declarations

- `Papers.arxiv_2405_11038.ElementaryTopos.forallΩ`,
  `Papers.arxiv_2405_11038.ElementaryTopos.comp_forallΩ`,
  `Papers.arxiv_2405_11038.ElementaryTopos.comp_forallΩ_eq_trueConst_iff`: internal universal
  quantification over `B : E` via the exponential adjunction `(Limits.prod.functor.obj B) ⊣ -`.
- `Papers.arxiv_2405_11038.ElementaryTopos.disjΩ`,
  `Papers.arxiv_2405_11038.ElementaryTopos.comp_disjΩ`,
  `Papers.arxiv_2405_11038.ElementaryTopos.le_disjΩ_left`,
  `Papers.arxiv_2405_11038.ElementaryTopos.le_disjΩ_right`,
  `Papers.arxiv_2405_11038.ElementaryTopos.disjΩ_le`: impredicative internal disjunction on
  `X ⟶ 𝒞.Ω`.
- `Papers.arxiv_2405_11038.ElementaryTopos.hasInitial`,
  `Papers.arxiv_2405_11038.ElementaryTopos.hasStrictInitialObjects`,
  `Papers.arxiv_2405_11038.ElementaryTopos.initialMonoClass`,
  `Papers.arxiv_2405_11038.ElementaryTopos.hasBinaryCoproducts`,
  `Papers.arxiv_2405_11038.ElementaryTopos.hasCoequalizers`,
  `Papers.arxiv_2405_11038.ElementaryTopos.hasFiniteColimits`: finite colimits and strict initial
  objects in any elementary topos `E`.

## Source correspondence

Supports `non-pointed_hom_lemmas_revised.tex`, Section 3 (line 219):
constructing finite colimits in an arbitrary elementary topos $\mathcal{E}$ so that
$\mathcal{E}^{\mathrm{op}}$ has finite limits unconditionally under `[IsElementaryTopos E]`.

## Formalization Notes

None.
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

namespace Papers.arxiv_2405_11038.ElementaryTopos

section ClassifierHelpers

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- Helper: `Limits.prod.lift m f` is a monomorphism whenever `m` is a monomorphism. -/
lemma mono_prod_lift_fst {A X Y : E} (m : A ⟶ X) (f : A ⟶ Y) [Mono m] :
    Mono (Limits.prod.lift m f) :=
  ⟨fun {W} u v huv ↦ (cancel_mono m).mp (by
    simpa [Category.assoc] using congrArg (· ≫ (Limits.prod.fst : Limits.prod X Y ⟶ X)) huv)⟩

/-- Helper: `Subobject.predEquiv_comp` with `eq_of_forall_le_iff` unpacks `S ≤ 𝒞.predEquiv _ _`. -/
lemma le_predEquiv_iff_trueConst (𝒞 : Classifier E) {X : E} (S : Subobject X) (φ : X ⟶ 𝒞.Ω) :
    S ≤ 𝒞.predEquiv X φ ↔ S.arrow ≫ φ = 𝒞.trueConst S :=
  𝒞.le_predEquiv_iff S φ

/-- Pullback of `Limits.diag X` along `Limits.prod.lift f g` equals
`Subobject.mk (equalizer.ι f g)`. -/
lemma pullback_diag_eq_equalizer {W X : E} (f g : W ⟶ X) :
    (Subobject.pullback (Limits.prod.lift f g)).obj (Subobject.mk (Limits.diag X)) =
      Subobject.mk (equalizer.ι f g) := by
  refine Subobject.pullback_obj_mk (f := Limits.prod.lift f g)
    (i := Limits.diag X) (j := equalizer.ι f g) (f' := equalizer.ι f g ≫ f) ?_
  refine IsPullback.of_isLimit' ⟨by
    apply Limits.prod.hom_ext
    · simp
    · simp only [Category.assoc, Limits.prod.lift_snd, Category.comp_id]
      exact equalizer.condition f g⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ equalizer.lift s.snd (by
      have h1 : s.snd ≫ f = s.fst := by
        simpa using congrArg (· ≫ (Limits.prod.fst : Limits.prod X X ⟶ X)) s.condition.symm
      have h2 : s.snd ≫ g = s.fst := by
        simpa using congrArg (· ≫ (Limits.prod.snd : Limits.prod X X ⟶ X)) s.condition.symm
      exact h1.trans h2.symm))
    (fun s ↦ by
      have h1 : s.snd ≫ f = s.fst := by
        simpa using congrArg (· ≫ (Limits.prod.fst : Limits.prod X X ⟶ X)) s.condition.symm
      calc
        equalizer.lift s.snd _ ≫ equalizer.ι f g ≫ f
            = (equalizer.lift s.snd _ ≫ equalizer.ι f g) ≫ f := (Category.assoc _ _ _).symm
        _ = s.snd ≫ f := by rw [equalizer.lift_ι]
        _ = s.fst := h1)
    (fun s ↦ equalizer.lift_ι _ _)
    (fun s m _ hm2 ↦ equalizer.hom_ext (hm2.trans (equalizer.lift_ι _ _).symm))

omit [HasFiniteLimits E] in
/-- A monomorphism `m : U ⟶ X` classified by `𝒞` is an isomorphism if and only if
`𝒞.χ m = 𝒞.trueConst X`. -/
lemma isIso_iff_chi_eq_trueConst (𝒞 : Classifier E) {U X : E} (m : U ⟶ X) [Mono m] :
    IsIso m ↔ 𝒞.χ m = 𝒞.trueConst X := by
  constructor
  · intro _
    have hm : m ≫ 𝒞.χ m = 𝒞.trueConst U := by
      rw [(𝒞.isPullback m).w]
      rfl
    have h := congrArg (inv m ≫ ·) hm
    simpa [Category.assoc, 𝒞.comp_trueConst] using h
  · intro h
    have hsq := 𝒞.isPullback m
    have hw : 𝟙 X ≫ 𝒞.χ m = 𝒞.χ₀ X ≫ 𝒞.truth := by
      rw [Category.id_comp, h]
      rfl
    let s : X ⟶ U := hsq.lift (𝟙 X) (𝒞.χ₀ X) hw
    have hs : s ≫ m = 𝟙 X := hsq.lift_fst _ _ _
    have hmono : m ≫ s ≫ m = m ≫ 𝟙 X := by rw [hs]
    have hs' : m ≫ s = 𝟙 U := (cancel_mono m).mp (by simpa [Category.assoc] using hmono)
    exact ⟨⟨s, hs', hs⟩⟩

omit [HasFiniteLimits E] in
/-- For a monomorphism `m : U ⟶ X` classified by `𝒞`, `f : A ⟶ X` factors through `m` if and
only if `f ≫ 𝒞.χ m = 𝒞.trueConst A`. -/
lemma exists_comp_mk_iff (𝒞 : Classifier E) {A U X : E} (f : A ⟶ X) (m : U ⟶ X) [Mono m] :
    (∃ u : A ⟶ U, u ≫ m = f) ↔ f ≫ 𝒞.χ m = 𝒞.trueConst A := by
  have hsq := 𝒞.isPullback m
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, Category.assoc, hsq.w, ← Category.assoc,
      Subsingleton.elim (u ≫ 𝒞.χ₀ U) (𝒞.χ₀ A), 𝒞.trueConst_def]
  · intro hf
    rw [𝒞.trueConst_def] at hf
    exact ⟨hsq.lift f (𝒞.χ₀ A) hf, hsq.lift_fst _ _ _⟩

/-- For a classifier `𝒞`, `f : A ⟶ X` factors through `(𝒞.predEquiv X φ).arrow` if and only if
`f ≫ φ = 𝒞.trueConst A`. -/
lemma exists_comp_predEquiv_iff (𝒞 : Classifier E) {A X : E} (f : A ⟶ X) (φ : X ⟶ 𝒞.Ω) :
    (∃ u : A ⟶ (𝒞.predEquiv X φ : E), u ≫ (𝒞.predEquiv X φ).arrow = f) ↔
      f ≫ φ = 𝒞.trueConst A := by
  have h := exists_comp_mk_iff 𝒞 f (𝒞.predEquiv X φ).arrow
  rwa [𝒞.χ_predEquiv_arrow] at h

/-- Predicate-level conjunction helper `φ ∧ ψ`. -/
noncomputable abbrev conjPred (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) : X ⟶ 𝒞.Ω :=
  Limits.prod.lift φ ψ ≫ 𝒞.conjHom

/-- Predicate-level implication helper `φ ⇒ ψ`. -/
noncomputable abbrev impPred (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) : X ⟶ 𝒞.Ω :=
  Limits.prod.lift φ ψ ≫ 𝒞.impHom

@[local simp]
lemma comp_conjPred (𝒞 : Classifier E) {W X : E} (f : W ⟶ X) (φ ψ : X ⟶ 𝒞.Ω) :
    f ≫ conjPred 𝒞 φ ψ = conjPred 𝒞 (f ≫ φ) (f ≫ ψ) := by
  dsimp [conjPred]
  rw [← Category.assoc]
  congr 1
  apply Limits.prod.hom_ext <;> simp

@[local simp]
lemma comp_impPred (𝒞 : Classifier E) {W X : E} (f : W ⟶ X) (φ ψ : X ⟶ 𝒞.Ω) :
    f ≫ impPred 𝒞 φ ψ = impPred 𝒞 (f ≫ φ) (f ≫ ψ) := by
  dsimp [impPred]
  rw [← Category.assoc]
  congr 1
  apply Limits.prod.hom_ext <;> simp

lemma conjPred_eq_trueConst_iff (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) :
    conjPred 𝒞 φ ψ = 𝒞.trueConst X ↔ φ = 𝒞.trueConst X ∧ ψ = 𝒞.trueConst X := by
  simp only [← (𝒞.predEquiv X).apply_eq_iff_eq, 𝒞.predEquiv_conjHom, 𝒞.predEquiv_trueConst,
    inf_eq_top_iff]

lemma impPred_eq_trueConst_iff (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) :
    impPred 𝒞 φ ψ = 𝒞.trueConst X ↔ 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X ψ :=
  (𝒞.predEquiv_le_iff_impHom φ ψ).symm

/-- Generalized-element form of `impPred = trueConst`: `impPred 𝒞 φ ψ = 𝒞.trueConst X` iff
for every morphism `x : T ⟶ X`, `x ≫ φ = 𝒞.trueConst T` implies `x ≫ ψ = 𝒞.trueConst T`. -/
lemma impPred_eq_trueConst_iff_elem (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) :
    impPred 𝒞 φ ψ = 𝒞.trueConst X ↔
      ∀ {T : E} (x : T ⟶ X), x ≫ φ = 𝒞.trueConst T → x ≫ ψ = 𝒞.trueConst T := by
  rw [impPred_eq_trueConst_iff]
  constructor
  · intro hle T x hx
    have hx' : (Subobject.pullback x).obj (𝒞.predEquiv X φ) = ⊤ := by
      rw [← 𝒞.predEquiv_comp, hx, 𝒞.predEquiv_trueConst]
    have hpb : ⊤ ≤ (Subobject.pullback x).obj (𝒞.predEquiv X ψ) :=
      hx'.symm.le.trans ((Subobject.pullback x).monotone hle)
    rw [← 𝒞.predEquiv_comp] at hpb
    have htop := top_unique hpb
    simpa [𝒞.predEquiv_trueConst] using congrArg (𝒞.predEquiv T).symm htop
  · intro h
    have hR := h (𝒞.predEquiv X φ).arrow ((𝒞.le_predEquiv_iff _ _).mp le_rfl)
    exact (𝒞.le_predEquiv_iff _ _).mpr hR

/-- Generalized-element extensionality for predicates `φ, ψ : X ⟶ 𝒞.Ω`. -/
lemma pred_eq_of_elem (𝒞 : Classifier E) {X : E} {φ ψ : X ⟶ 𝒞.Ω}
    (h : ∀ {T : E} (x : T ⟶ X), x ≫ φ = 𝒞.trueConst T ↔ x ≫ ψ = 𝒞.trueConst T) :
    φ = ψ := by
  apply (𝒞.predEquiv X).injective
  apply le_antisymm
  · exact (impPred_eq_trueConst_iff 𝒞 φ ψ).mp
      ((impPred_eq_trueConst_iff_elem 𝒞 φ ψ).mpr fun {_} x hx ↦ (h x).mp hx)
  · exact (impPred_eq_trueConst_iff 𝒞 ψ φ).mp
      ((impPred_eq_trueConst_iff_elem 𝒞 ψ φ).mpr fun {_} x hx ↦ (h x).mpr hx)

lemma impPred_trueConst (𝒞 : Classifier E) {X : E} (φ : X ⟶ 𝒞.Ω) :
    impPred 𝒞 (𝒞.trueConst X) φ = φ := by
  apply (𝒞.predEquiv X).injective
  rw [𝒞.predEquiv_impHom, 𝒞.predEquiv_trueConst]
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [𝒞.le_subobjectHimp_iff, inf_top_eq]

lemma eqPred_lift_self (𝒞 : Classifier E) {W X : E} (f : W ⟶ X) :
    Limits.prod.lift f f ≫ 𝒞.eqPred X = 𝒞.trueConst W :=
  (𝒞.prod_lift_eqPred_eq_trueConst_iff f f).mpr rfl

/-- Pointwise modus ponens: if `impPred 𝒞 φ ψ = 𝒞.trueConst X` and `φ = 𝒞.trueConst X`, then
`ψ = 𝒞.trueConst X`. -/
lemma eq_trueConst_of_impPred (𝒞 : Classifier E) {X : E} {φ ψ : X ⟶ 𝒞.Ω}
    (himp : impPred 𝒞 φ ψ = 𝒞.trueConst X) (hφ : φ = 𝒞.trueConst X) :
    ψ = 𝒞.trueConst X := by
  rw [hφ, impPred_trueConst] at himp
  exact himp

/-- Relational membership predicate `X ⨯ P.obj ⟶ 𝒞.Ω` classifying `P.mem`. -/
noncomputable def memPred (𝒞 : Classifier E) {X : E} (P : PowerObject X) :
    Limits.prod X P.obj ⟶ 𝒞.Ω :=
  𝒞.χ P.mem

/-- Given `r : R ⟶ X ⨯ W`, `Limits.prod.lift a (b ≫ P.transpose r)` satisfies `memPred 𝒞 P` if
and only if `Limits.prod.lift a b` factors through `r`. -/
lemma lift_transpose_memPred_eq_trueConst_iff (𝒞 : Classifier E) {X W A R : E}
    (P : PowerObject X) (r : R ⟶ Limits.prod X W) [Mono r] (a : A ⟶ X) (b : A ⟶ W) :
    Limits.prod.lift a (b ≫ P.transpose r) ≫ memPred 𝒞 P = 𝒞.trueConst A ↔
      ∃ k : A ⟶ R, k ≫ r = Limits.prod.lift a b := by
  have h1 : Limits.prod.lift a (b ≫ P.transpose r) =
      Limits.prod.lift a b ≫ Limits.prod.map (𝟙 X) (P.transpose r) := by
    apply Limits.prod.hom_ext <;> simp
  have hsq := P.isPullback r
  rw [memPred, ← exists_comp_mk_iff 𝒞 _ P.mem, h1]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨hsq.lift (Limits.prod.lift a b) u hu.symm, hsq.lift_fst _ _ _⟩
  · rintro ⟨k, hk⟩
    exact ⟨k ≫ P.transposeLift r, by rw [Category.assoc, ← hsq.w, ← Category.assoc, hk]⟩

/-- Relational transpose of a predicate `φ : X ⨯ W ⟶ 𝒞.Ω` along a power object `P` of `X`. -/
noncomputable def relTranspose (𝒞 : Classifier E) {X W : E} (P : PowerObject X)
    (φ : Limits.prod X W ⟶ 𝒞.Ω) : W ⟶ P.obj :=
  P.transpose (𝒞.predEquiv (Limits.prod X W) φ).arrow

lemma lift_relTranspose_memPred_eq_trueConst_iff (𝒞 : Classifier E) {X W A : E}
    (P : PowerObject X) (φ : Limits.prod X W ⟶ 𝒞.Ω) (a : A ⟶ X) (b : A ⟶ W) :
    Limits.prod.lift a (b ≫ relTranspose 𝒞 P φ) ≫ memPred 𝒞 P = 𝒞.trueConst A ↔
      Limits.prod.lift a b ≫ φ = 𝒞.trueConst A := by
  rw [relTranspose, lift_transpose_memPred_eq_trueConst_iff]
  exact exists_comp_predEquiv_iff 𝒞 (Limits.prod.lift a b) φ

lemma lift_singleton_memPred_eq_trueConst_iff (𝒞 : Classifier E) {X A : E}
    (P : PowerObject X) (a b : A ⟶ X) :
    Limits.prod.lift a (b ≫ P.singleton) ≫ memPred 𝒞 P = 𝒞.trueConst A ↔ a = b := by
  rw [PowerObject.singleton_def, lift_transpose_memPred_eq_trueConst_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : k = a := by
      simpa [Category.assoc] using congrArg (· ≫ (Limits.prod.fst : Limits.prod X X ⟶ X)) hk
    have h2 : k = b := by
      simpa [Category.assoc] using congrArg (· ≫ (Limits.prod.snd : Limits.prod X X ⟶ X)) hk
    exact h1.symm.trans h2
  · rintro rfl
    exact ⟨a, by apply Limits.prod.hom_ext <;> simp⟩

/-- Two morphisms `t₁, t₂ : W ⟶ P.obj` into a power object `P` of `X` are equal if and only if
their membership predicates `(X ⨯ W ⟶ 𝒞.Ω)` are equal. -/
lemma powerObject_hom_ext_pred (𝒞 : Classifier E) {X W : E} (P : PowerObject X)
    {t₁ t₂ : W ⟶ P.obj}
    (h : Limits.prod.map (𝟙 X) t₁ ≫ memPred 𝒞 P =
      Limits.prod.map (𝟙 X) t₂ ≫ memPred 𝒞 P) : t₁ = t₂ := by
  apply (P.relEquiv W).injective
  rw [P.relEquiv_apply, P.relEquiv_apply, P.memSubobject_def, ← 𝒞.predEquiv_χ P.mem,
    ← 𝒞.predEquiv_comp, ← 𝒞.predEquiv_comp]
  exact congrArg (𝒞.predEquiv _) h

end ClassifierHelpers

section InternalQuantification

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- Internal universal quantification `∀_B φ : W ⟶ 𝒞.Ω` of a predicate `φ : B ⨯ W ⟶ 𝒞.Ω`,
constructed via the exponential adjunction `Limits.prod.functor.obj B ⊣ -`. -/
noncomputable def forallΩ (𝒞 : Classifier E) (B : E) {W : E}
    (φ : Limits.prod B W ⟶ 𝒞.Ω) : W ⟶ 𝒞.Ω :=
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  let trueB : 𝒞.Ω₀ ⟶ (Limits.prod.functor.obj B).rightAdjoint.obj 𝒞.Ω :=
    adj.homEquiv 𝒞.Ω₀ 𝒞.Ω (𝒞.trueConst (Limits.prod B 𝒞.Ω₀))
  have _ : Mono trueB := Subobject.Classifier.isTerminalΩ₀.mono_from _
  adj.homEquiv W 𝒞.Ω φ ≫ 𝒞.χ trueB

/-- Naturality of `forallΩ` under precomposition with `f : A ⟶ W`. -/
lemma comp_forallΩ (𝒞 : Classifier E) (B : E) {A W : E}
    (f : A ⟶ W) (φ : Limits.prod B W ⟶ 𝒞.Ω) :
    f ≫ forallΩ 𝒞 B φ = forallΩ 𝒞 B (Limits.prod.map (𝟙 B) f ≫ φ) := by
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  dsimp only [forallΩ]
  rw [← Category.assoc]
  congr 1
  exact (adj.homEquiv_naturality_left f φ).symm

/-- Universal property of `forallΩ`: `f ≫ forallΩ 𝒞 B φ = 𝒞.trueConst A` if and only if
`Limits.prod.map (𝟙 B) f ≫ φ = 𝒞.trueConst (B ⨯ A)`. -/
lemma comp_forallΩ_eq_trueConst_iff (𝒞 : Classifier E) (B : E) {A W : E}
    (f : A ⟶ W) (φ : Limits.prod B W ⟶ 𝒞.Ω) :
    f ≫ forallΩ 𝒞 B φ = 𝒞.trueConst A ↔
      Limits.prod.map (𝟙 B) f ≫ φ = 𝒞.trueConst (Limits.prod B A) := by
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj B)
  let trueB : 𝒞.Ω₀ ⟶ (Limits.prod.functor.obj B).rightAdjoint.obj 𝒞.Ω :=
    adj.homEquiv 𝒞.Ω₀ 𝒞.Ω (𝒞.trueConst (Limits.prod B 𝒞.Ω₀))
  have _ : Mono trueB := Subobject.Classifier.isTerminalΩ₀.mono_from _
  rw [comp_forallΩ]
  let g := adj.homEquiv A 𝒞.Ω (Limits.prod.map (𝟙 B) f ≫ φ)
  change g ≫ 𝒞.χ trueB = 𝒞.trueConst A ↔ _
  have hsq := 𝒞.isPullback trueB
  have hnat : 𝒞.χ₀ A ≫ trueB =
      adj.homEquiv A 𝒞.Ω (𝒞.trueConst (Limits.prod B A)) := by
    have h0 := (adj.homEquiv_naturality_left (𝒞.χ₀ A) (𝒞.trueConst (Limits.prod B 𝒞.Ω₀))).symm
    change 𝒞.χ₀ A ≫ trueB =
      adj.homEquiv A 𝒞.Ω (Limits.prod.map (𝟙 B) (𝒞.χ₀ A) ≫ 𝒞.trueConst _) at h0
    rwa [𝒞.comp_trueConst] at h0
  constructor
  · intro hg
    rw [𝒞.trueConst_def] at hg
    let u : A ⟶ 𝒞.Ω₀ := hsq.lift g (𝒞.χ₀ A) hg
    have hu : u ≫ trueB = g := hsq.lift_fst _ _ _
    have hu_eq : u = 𝒞.χ₀ A := Subsingleton.elim u (𝒞.χ₀ A)
    rw [hu_eq, hnat] at hu
    exact (adj.homEquiv A 𝒞.Ω).injective hu.symm
  · intro h
    have hg : g = 𝒞.χ₀ A ≫ trueB := by rw [hnat, ← h]
    rw [hg, Category.assoc, hsq.w, ← Category.assoc,
      Subsingleton.elim (𝒞.χ₀ A ≫ 𝒞.χ₀ 𝒞.Ω₀) (𝒞.χ₀ A), 𝒞.trueConst_def]

/-- Unprecomposed form of `comp_forallΩ_eq_trueConst_iff`. -/
lemma forallΩ_eq_trueConst_iff (𝒞 : Classifier E) (B : E) {W : E}
    (φ : Limits.prod B W ⟶ 𝒞.Ω) :
    forallΩ 𝒞 B φ = 𝒞.trueConst W ↔ φ = 𝒞.trueConst (Limits.prod B W) := by
  have h := comp_forallΩ_eq_trueConst_iff 𝒞 B (𝟙 W) φ
  have hid : Limits.prod.map (𝟙 B) (𝟙 W) = 𝟙 (Limits.prod B W) := by
    apply Limits.prod.hom_ext <;> simp
  simpa [hid] using h

/-- Generalized-element universal property of `forallΩ`: `f ≫ forallΩ 𝒞 B φ = 𝒞.trueConst A`
if and only if for every `T : E`, `b : T ⟶ B`, and `a : T ⟶ A`,
`Limits.prod.lift b (a ≫ f) ≫ φ = 𝒞.trueConst T`. -/
lemma forallΩ_eq_trueConst_iff_elem (𝒞 : Classifier E) (B : E) {A W : E}
    (f : A ⟶ W) (φ : Limits.prod B W ⟶ 𝒞.Ω) :
    f ≫ forallΩ 𝒞 B φ = 𝒞.trueConst A ↔
      ∀ {T : E} (b : T ⟶ B) (a : T ⟶ A),
        Limits.prod.lift b (a ≫ f) ≫ φ = 𝒞.trueConst T := by
  rw [comp_forallΩ_eq_trueConst_iff]
  constructor
  · intro h T b a
    have hcomp : Limits.prod.lift b (a ≫ f) =
        Limits.prod.lift b a ≫ Limits.prod.map (𝟙 B) f := by
      apply Limits.prod.hom_ext <;> simp
    rw [hcomp, Category.assoc, h, 𝒞.comp_trueConst]
  · intro h
    have hprod : Limits.prod.map (𝟙 B) f =
        Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ f) := by
      apply Limits.prod.hom_ext <;> simp
    rw [hprod]
    exact h Limits.prod.fst Limits.prod.snd

/-- Impredicative internal disjunction `φ ∨ ψ : X ⟶ 𝒞.Ω` defined as
`∀ r : Ω, ((φ ⇒ r) ∧ (ψ ⇒ r)) ⇒ r`. -/
noncomputable def disjΩ (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) : X ⟶ 𝒞.Ω :=
  forallΩ 𝒞 𝒞.Ω
    (impPred 𝒞
      (conjPred 𝒞 (impPred 𝒞 (Limits.prod.snd ≫ φ) Limits.prod.fst)
                  (impPred 𝒞 (Limits.prod.snd ≫ ψ) Limits.prod.fst))
      Limits.prod.fst)

/-- Naturality of `disjΩ` under precomposition with `f : W ⟶ X`. -/
lemma comp_disjΩ (𝒞 : Classifier E) {W X : E} (f : W ⟶ X) (φ ψ : X ⟶ 𝒞.Ω) :
    f ≫ disjΩ 𝒞 φ ψ = disjΩ 𝒞 (f ≫ φ) (f ≫ ψ) := by
  dsimp only [disjΩ]
  rw [comp_forallΩ]
  congr 1
  simp only [comp_impPred, comp_conjPred, Limits.prod.map_fst, Category.comp_id,
    Limits.prod.map_snd_assoc]

/-- Left introduction rule for `disjΩ`: `𝒞.predEquiv X φ ≤ 𝒞.predEquiv X (disjΩ 𝒞 φ ψ)`. -/
lemma le_disjΩ_left (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X φ ≤ 𝒞.predEquiv X (disjΩ 𝒞 φ ψ) := by
  rw [𝒞.le_predEquiv_iff]
  let R := 𝒞.predEquiv X φ
  have hφ : R.arrow ≫ φ = 𝒞.trueConst R := (𝒞.le_predEquiv_iff R φ).mp le_rfl
  rw [comp_disjΩ, hφ]
  dsimp only [disjΩ]
  rw [forallΩ_eq_trueConst_iff, impPred_eq_trueConst_iff]
  have h1 : Limits.prod.snd ≫ 𝒞.trueConst R = 𝒞.trueConst (Limits.prod 𝒞.Ω R) :=
    𝒞.comp_trueConst _
  rw [h1, impPred_trueConst, 𝒞.predEquiv_conjHom]
  exact _root_.inf_le_left

/-- Right introduction rule for `disjΩ`: `𝒞.predEquiv X ψ ≤ 𝒞.predEquiv X (disjΩ 𝒞 φ ψ)`. -/
lemma le_disjΩ_right (𝒞 : Classifier E) {X : E} (φ ψ : X ⟶ 𝒞.Ω) :
    𝒞.predEquiv X ψ ≤ 𝒞.predEquiv X (disjΩ 𝒞 φ ψ) := by
  rw [𝒞.le_predEquiv_iff]
  let R := 𝒞.predEquiv X ψ
  have hψ : R.arrow ≫ ψ = 𝒞.trueConst R := (𝒞.le_predEquiv_iff R ψ).mp le_rfl
  rw [comp_disjΩ, hψ]
  dsimp only [disjΩ]
  rw [forallΩ_eq_trueConst_iff, impPred_eq_trueConst_iff]
  have h1 : Limits.prod.snd ≫ 𝒞.trueConst R = 𝒞.trueConst (Limits.prod 𝒞.Ω R) :=
    𝒞.comp_trueConst _
  rw [h1, impPred_trueConst, 𝒞.predEquiv_conjHom]
  exact _root_.inf_le_right

/-- Elimination rule for `disjΩ`: if `φ ≤ θ` and `ψ ≤ θ`, then `disjΩ 𝒞 φ ψ ≤ θ`. -/
lemma disjΩ_le (𝒞 : Classifier E) {X : E} {φ ψ θ : X ⟶ 𝒞.Ω}
    (hφ : 𝒞.predEquiv X φ ≤ 𝒞.predEquiv X θ)
    (hψ : 𝒞.predEquiv X ψ ≤ 𝒞.predEquiv X θ) :
    𝒞.predEquiv X (disjΩ 𝒞 φ ψ) ≤ 𝒞.predEquiv X θ := by
  rw [𝒞.le_predEquiv_iff]
  let R := 𝒞.predEquiv X (disjΩ 𝒞 φ ψ)
  have hR : R.arrow ≫ disjΩ 𝒞 φ ψ = 𝒞.trueConst R :=
    (𝒞.le_predEquiv_iff R (disjΩ 𝒞 φ ψ)).mp le_rfl
  dsimp only [disjΩ] at hR
  rw [comp_forallΩ_eq_trueConst_iff] at hR
  simp only [comp_impPred, comp_conjPred, Limits.prod.map_fst, Category.comp_id,
    Limits.prod.map_snd_assoc] at hR
  let s : (R : E) ⟶ Limits.prod 𝒞.Ω (R : E) := Limits.prod.lift (R.arrow ≫ θ) (𝟙 (R : E))
  have hs := congrArg (s ≫ ·) hR
  simp only [s, comp_impPred, comp_conjPred, Limits.prod.lift_fst,
    Limits.prod.lift_snd_assoc, Category.id_comp, 𝒞.comp_trueConst] at hs
  have hφ' : impPred 𝒞 (R.arrow ≫ φ) (R.arrow ≫ θ) = 𝒞.trueConst R := by
    rw [impPred_eq_trueConst_iff, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp]
    exact (Subobject.pullback R.arrow).monotone hφ
  have hψ' : impPred 𝒞 (R.arrow ≫ ψ) (R.arrow ≫ θ) = 𝒞.trueConst R := by
    rw [impPred_eq_trueConst_iff, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp]
    exact (Subobject.pullback R.arrow).monotone hψ
  rw [hφ', hψ'] at hs
  dsimp only [conjPred] at hs
  rw [𝒞.conjHom_idem, impPred_trueConst] at hs
  exact hs

end InternalQuantification

section InitialObject

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- The initial subobject of `⊤_ E`, defined as `∀ p : Ω, p = true`. -/
noncomputable def initialSubobj (𝒞 : Classifier E) : Subobject (⊤_ E) :=
  𝒞.predEquiv (⊤_ E) (forallΩ 𝒞 𝒞.Ω (Limits.prod.fst : Limits.prod 𝒞.Ω (⊤_ E) ⟶ 𝒞.Ω))

/-- Every morphism out of `(initialSubobj 𝒞 : E)` into `𝒞.Ω` equals `𝒞.trueConst`. -/
lemma eq_trueConst_of_hom_initialSubobj (𝒞 : Classifier E)
    (p : (initialSubobj 𝒞 : E) ⟶ 𝒞.Ω) :
    p = 𝒞.trueConst (initialSubobj 𝒞 : E) := by
  let I : E := (initialSubobj 𝒞 : E)
  have hI : (initialSubobj 𝒞).arrow ≫
      forallΩ 𝒞 𝒞.Ω (Limits.prod.fst : Limits.prod 𝒞.Ω (⊤_ E) ⟶ 𝒞.Ω) = 𝒞.trueConst I :=
    (𝒞.le_predEquiv_iff (initialSubobj 𝒞) _).mp le_rfl
  rw [comp_forallΩ_eq_trueConst_iff] at hI
  let s : I ⟶ Limits.prod 𝒞.Ω I := Limits.prod.lift p (𝟙 I)
  have hs := congrArg (s ≫ ·) hI
  calc
    p = s ≫ Limits.prod.map (𝟙 𝒞.Ω) (initialSubobj 𝒞).arrow ≫ Limits.prod.fst := by simp [s]
    _ = s ≫ 𝒞.trueConst (Limits.prod 𝒞.Ω I) := hs
    _ = 𝒞.trueConst I := 𝒞.comp_trueConst s

/-- Every monomorphism into `(initialSubobj 𝒞 : E)` is an isomorphism. -/
lemma isIso_of_mono_to_initialSubobj (𝒞 : Classifier E) {U : E}
    (m : U ⟶ (initialSubobj 𝒞 : E)) [Mono m] : IsIso m :=
  (isIso_iff_chi_eq_trueConst 𝒞 m).mpr (eq_trueConst_of_hom_initialSubobj 𝒞 (𝒞.χ m))

/-- `(initialSubobj 𝒞 : E)` is an initial object in any elementary topos `E`. -/
noncomputable def isInitialInitialSubobj (𝒞 : Classifier E) :
    IsInitial (initialSubobj 𝒞 : E) := by
  let I : E := (initialSubobj 𝒞 : E)
  refine IsInitial.ofUnique (h := fun X ↦ ?_)
  let P : PowerObject X := PowerObject.of X
  let c : I ⟶ P.obj := P.transpose (𝟙 (Limits.prod X I))
  let m : pullback P.singleton c ⟶ I := pullback.snd P.singleton c
  have _ : Mono m := pullback.snd_of_mono
  have _ : IsIso m := isIso_of_mono_to_initialSubobj 𝒞 m
  let arr : I ⟶ X := inv m ≫ pullback.fst P.singleton c
  refine ⟨⟨arr⟩, fun g ↦ ?_⟩
  let eq := equalizer.ι arr g
  have _ : IsIso eq := isIso_of_mono_to_initialSubobj 𝒞 eq
  exact ((cancel_epi eq).mp (equalizer.condition arr g)).symm

/-- **Mikkelsen's Initial Object Theorem**: every elementary topos has an initial object. -/
theorem hasInitial : HasInitial E :=
  let 𝒞 := HasSubobjectClassifier.exists_classifier.some
  (isInitialInitialSubobj 𝒞).hasInitial

/-- Every elementary topos has strict initial objects. -/
theorem hasStrictInitialObjects : HasStrictInitialObjects E := by
  refine HasStrictInitialObjects.mk fun {I A} f hI ↦ ?_
  have : (Limits.prod.functor.obj A).IsLeftAdjoint := IsElementaryTopos.isLeftAdjoint_prod A
  have hInitProd : IsInitial (Limits.prod A I) :=
    IsInitial.isInitialObj (Limits.prod.functor.obj A) _ hI
  have hEq : (Limits.prod.fst : Limits.prod A I ⟶ A) =
      Limits.prod.snd ≫ hI.to A := hInitProd.hom_ext _ _
  let s : A ⟶ Limits.prod A I := Limits.prod.lift (𝟙 A) f
  have hleft : f ≫ hI.to A = 𝟙 A := by
    calc
      f ≫ hI.to A = s ≫ Limits.prod.snd ≫ hI.to A := by simp [s]
      _ = s ≫ Limits.prod.fst := by rw [← hEq]
      _ = 𝟙 A := by simp [s]
  exact ⟨⟨hI.to A, hleft, hI.hom_ext _ _⟩⟩

/-- Every elementary topos satisfies `InitialMonoClass E`. -/
theorem initialMonoClass : InitialMonoClass E :=
  have _ := hasStrictInitialObjects (E := E)
  inferInstance

end InitialObject

section MinimalGeneratorHelpers

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- Given `U : E`, a power object `P : PowerObject Z`, and `t : U ⟶ P.obj` such that the pullback
of `P.singleton : Z ↣ P.obj` along `t` is an isomorphism, `t` factors through `P.singleton` via
`d : U ⟶ Z`. -/
noncomputable def factorThroughSingleton {U Z : E} (P : PowerObject Z)
    (t : U ⟶ P.obj) (hm : IsIso (pullback.snd P.singleton t)) :
    { d : U ⟶ Z // d ≫ P.singleton = t } :=
  ⟨inv (pullback.snd P.singleton t) ≫ pullback.fst P.singleton t, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

end MinimalGeneratorHelpers

section BinaryCoproducts

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- **Mikkelsen's Binary Coproduct Theorem**: every elementary topos has binary coproducts. -/
theorem hasBinaryCoproducts : HasBinaryCoproducts E := by
  have _ : HasInitial E := hasInitial
  have _ : HasStrictInitialObjects E := hasStrictInitialObjects
  let 𝒞 : Classifier E := HasSubobjectClassifier.exists_classifier.some
  have hpair : ∀ A B : E, HasColimit (pair A B) := fun A B ↦ by
    let PA : PowerObject A := PowerObject.of A
    let PB : PowerObject B := PowerObject.of B
    let W : E := Limits.prod PA.obj PB.obj
    let PW : PowerObject W := PowerObject.of W
    let emptyB : A ⟶ PB.obj := PB.transpose (initial.to (Limits.prod B A))
    let emptyA : B ⟶ PA.obj := PA.transpose (initial.to (Limits.prod A B))
    let inl0 : A ⟶ W := Limits.prod.lift PA.singleton emptyB
    let inr0 : B ⟶ W := Limits.prod.lift emptyA PB.singleton
    let containsInl : PW.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 A (Limits.prod.lift (Limits.prod.fst ≫ inl0) Limits.prod.snd ≫ memPred 𝒞 PW)
    let containsInr : PW.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 B (Limits.prod.lift (Limits.prod.fst ≫ inr0) Limits.prod.snd ≫ memPred 𝒞 PW)
    let cond : Limits.prod PW.obj W ⟶ 𝒞.Ω :=
      impPred 𝒞 (Limits.prod.fst ≫ conjPred 𝒞 containsInl containsInr)
        (Limits.prod.lift Limits.prod.snd Limits.prod.fst ≫ memPred 𝒞 PW)
    let uPred : W ⟶ 𝒞.Ω := forallΩ 𝒞 PW.obj cond
    let U_sub : Subobject W := 𝒞.predEquiv W uPred
    let U : E := (U_sub : E)
    let uArrow : U ⟶ W := U_sub.arrow
    have hInl_elem : ∀ {T : E} (S : T ⟶ PW.obj),
        S ≫ containsInl = 𝒞.trueConst T ↔
          ∀ {T' : E} (a : T' ⟶ A) (t : T' ⟶ T),
            Limits.prod.lift (a ≫ inl0) (t ≫ S) ≫ memPred 𝒞 PW = 𝒞.trueConst T' := by
      intro T S
      dsimp only [containsInl]
      rw [forallΩ_eq_trueConst_iff_elem]
      refine ⟨fun h T' a t ↦ by simpa [← Category.assoc] using h a t,
        fun h T' a t ↦ by simpa [← Category.assoc] using h a t⟩
    have hInr_elem : ∀ {T : E} (S : T ⟶ PW.obj),
        S ≫ containsInr = 𝒞.trueConst T ↔
          ∀ {T' : E} (b : T' ⟶ B) (t : T' ⟶ T),
            Limits.prod.lift (b ≫ inr0) (t ≫ S) ≫ memPred 𝒞 PW = 𝒞.trueConst T' := by
      intro T S
      dsimp only [containsInr]
      rw [forallΩ_eq_trueConst_iff_elem]
      refine ⟨fun h T' b t ↦ by simpa [← Category.assoc] using h b t,
        fun h T' b t ↦ by simpa [← Category.assoc] using h b t⟩
    have hu_elem : ∀ {T : E} (w : T ⟶ W),
        w ≫ uPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (S : T' ⟶ PW.obj) (t : T' ⟶ T),
            S ≫ containsInl = 𝒞.trueConst T' →
            S ≫ containsInr = 𝒞.trueConst T' →
            Limits.prod.lift (t ≫ w) S ≫ memPred 𝒞 PW = 𝒞.trueConst T' := by
      intro T w
      dsimp only [uPred, cond]
      rw [forallΩ_eq_trueConst_iff_elem]
      constructor
      · intro h T' S t h1 h2
        have h' := h S t
        rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
        have hlhs : 𝟙 T' ≫ Limits.prod.lift S (t ≫ w) ≫
            Limits.prod.fst ≫ conjPred 𝒞 containsInl containsInr = 𝒞.trueConst T' := by
          simp [comp_conjPred, h1, h2]
        simpa [← Category.assoc] using h' (𝟙 T') hlhs
      · intro h T' S t
        rw [comp_impPred, impPred_eq_trueConst_iff_elem]
        intro T'' x hx
        have hx' : (x ≫ S) ≫ conjPred 𝒞 containsInl containsInr = 𝒞.trueConst T'' := by
          simpa [Category.assoc] using hx
        rw [comp_conjPred, conjPred_eq_trueConst_iff] at hx'
        simpa [← Category.assoc] using h (x ≫ S) (x ≫ t) hx'.1 hx'.2
    have hinl_fac : ∃ l : A ⟶ U, l ≫ uArrow = inl0 := by
      rw [exists_comp_predEquiv_iff, hu_elem]
      intro T S a h1 _
      simpa using (hInl_elem S).mp h1 a (𝟙 T)
    have hinr_fac : ∃ l : B ⟶ U, l ≫ uArrow = inr0 := by
      rw [exists_comp_predEquiv_iff, hu_elem]
      intro T S b _ h2
      simpa using (hInr_elem S).mp h2 b (𝟙 T)
    let inl : A ⟶ U := hinl_fac.choose
    let inr : B ⟶ U := hinr_fac.choose
    have hinl_eq : inl ≫ uArrow = inl0 := hinl_fac.choose_spec
    have hinr_eq : inr ≫ uArrow = inr0 := hinr_fac.choose_spec
    have hmin : ∀ ⦃V : E⦄ (m : V ⟶ U) [Mono m],
        (∃ lA : A ⟶ V, lA ≫ m = inl) → (∃ lB : B ⟶ V, lB ≫ m = inr) → IsIso m := by
      intro V m _ ⟨lA, hlA⟩ ⟨lB, hlB⟩
      let m' : V ⟶ W := m ≫ uArrow
      have _ : Mono m' := mono_comp m uArrow
      let r : V ⟶ Limits.prod W (⊤_ E) := Limits.prod.lift m' (terminal.from V)
      have _ : Mono r := mono_prod_lift_fst m' (terminal.from V)
      let sM : ⊤_ E ⟶ PW.obj := PW.transpose r
      have hS_inl : sM ≫ containsInl = 𝒞.trueConst (⊤_ E) := by
        rw [hInl_elem]
        intro T a t
        rw [lift_transpose_memPred_eq_trueConst_iff]
        refine ⟨a ≫ lA, ?_⟩
        apply Limits.prod.hom_ext
        · simp [r, m', reassoc_of% hlA, hinl_eq]
        · exact Subsingleton.elim _ _
      have hS_inr : sM ≫ containsInr = 𝒞.trueConst (⊤_ E) := by
        rw [hInr_elem]
        intro T b t
        rw [lift_transpose_memPred_eq_trueConst_iff]
        refine ⟨b ≫ lB, ?_⟩
        apply Limits.prod.hom_ext
        · simp [r, m', reassoc_of% hlB, hinr_eq]
        · exact Subsingleton.elim _ _
      have hU : uArrow ≫ uPred = 𝒞.trueConst U := (𝒞.le_predEquiv_iff U_sub uPred).mp le_rfl
      rw [hu_elem] at hU
      have hmem : Limits.prod.lift uArrow (terminal.from U ≫ sM) ≫ memPred 𝒞 PW =
          𝒞.trueConst U := by
        have h1 := hU (terminal.from U ≫ sM) (𝟙 U)
          (by rw [Category.assoc, hS_inl, 𝒞.comp_trueConst])
          (by rw [Category.assoc, hS_inr, 𝒞.comp_trueConst])
        simpa using h1
      rw [lift_transpose_memPred_eq_trueConst_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hkm : k ≫ m = 𝟙 U := by
        rw [← cancel_mono uArrow, Category.assoc, Category.id_comp]
        simpa [r, m'] using congrArg (· ≫ (Limits.prod.fst : Limits.prod W (⊤_ E) ⟶ W)) hk
      have hmk : m ≫ k = 𝟙 V :=
        (cancel_mono m).mp (by rw [Category.assoc, hkm, Category.comp_id, Category.id_comp])
      exact ⟨⟨k, hmk, hkm⟩⟩
    let descFn : ∀ {Z : E} (f : A ⟶ Z) (g : B ⟶ Z),
        { d : U ⟶ Z // inl ≫ d = f ∧ inr ≫ d = g } := fun {Z} f g ↦ by
      let PZ : PowerObject Z := PowerObject.of Z
      let condA : Limits.prod Z W ⟶ 𝒞.Ω :=
        forallΩ 𝒞 A (impPred 𝒞
          (Limits.prod.lift Limits.prod.fst
            (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.fst) ≫ memPred 𝒞 PA)
          (Limits.prod.lift (Limits.prod.fst ≫ f) (Limits.prod.snd ≫ Limits.prod.fst) ≫
            𝒞.eqPred Z))
      let condB : Limits.prod Z W ⟶ 𝒞.Ω :=
        forallΩ 𝒞 B (impPred 𝒞
          (Limits.prod.lift Limits.prod.fst
            (Limits.prod.snd ≫ Limits.prod.snd ≫ Limits.prod.snd) ≫ memPred 𝒞 PB)
          (Limits.prod.lift (Limits.prod.fst ≫ g) (Limits.prod.snd ≫ Limits.prod.fst) ≫
            𝒞.eqPred Z))
      let Γ : Limits.prod Z U ⟶ 𝒞.Ω :=
        Limits.prod.map (𝟙 Z) uArrow ≫ conjPred 𝒞 condA condB
      let t : U ⟶ PZ.obj := relTranspose 𝒞 PZ Γ
      have hcondA_elem : ∀ {T : E} (z : T ⟶ Z) (w : T ⟶ W),
          Limits.prod.lift z w ≫ condA = 𝒞.trueConst T ↔
            ∀ {T' : E} (a : T' ⟶ A) (k : T' ⟶ T),
              Limits.prod.lift a (k ≫ w ≫ Limits.prod.fst) ≫ memPred 𝒞 PA = 𝒞.trueConst T' →
              a ≫ f = k ≫ z := by
        intro T z w
        dsimp only [condA]
        rw [forallΩ_eq_trueConst_iff_elem]
        constructor
        · intro h T' a k ha
          have h' := h a k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
          have hfin := h' (𝟙 T') (by simpa [← Category.assoc] using ha)
          have hfin' : Limits.prod.lift (a ≫ f) (k ≫ z) ≫ 𝒞.eqPred Z = 𝒞.trueConst T' := by
            simpa [← Category.assoc] using hfin
          exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp hfin'
        · intro h T' a k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem]
          intro T'' x hx
          have hx' : Limits.prod.lift (x ≫ a) ((x ≫ k) ≫ w ≫ Limits.prod.fst) ≫
              memPred 𝒞 PA = 𝒞.trueConst T'' := by
            simpa [← Category.assoc] using hx
          have heq := h (x ≫ a) (x ≫ k) hx'
          have heq' : Limits.prod.lift ((x ≫ a) ≫ f) ((x ≫ k) ≫ z) ≫ 𝒞.eqPred Z =
              𝒞.trueConst T'' :=
            (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr heq
          simpa [← Category.assoc] using heq'
      have hcondB_elem : ∀ {T : E} (z : T ⟶ Z) (w : T ⟶ W),
          Limits.prod.lift z w ≫ condB = 𝒞.trueConst T ↔
            ∀ {T' : E} (b : T' ⟶ B) (k : T' ⟶ T),
              Limits.prod.lift b (k ≫ w ≫ Limits.prod.snd) ≫ memPred 𝒞 PB = 𝒞.trueConst T' →
              b ≫ g = k ≫ z := by
        intro T z w
        dsimp only [condB]
        rw [forallΩ_eq_trueConst_iff_elem]
        constructor
        · intro h T' b k hb
          have h' := h b k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
          have hfin := h' (𝟙 T') (by simpa [← Category.assoc] using hb)
          have hfin' : Limits.prod.lift (b ≫ g) (k ≫ z) ≫ 𝒞.eqPred Z = 𝒞.trueConst T' := by
            simpa [← Category.assoc] using hfin
          exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp hfin'
        · intro h T' b k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem]
          intro T'' x hx
          have hx' : Limits.prod.lift (x ≫ b) ((x ≫ k) ≫ w ≫ Limits.prod.snd) ≫
              memPred 𝒞 PB = 𝒞.trueConst T'' := by
            simpa [← Category.assoc] using hx
          have heq := h (x ≫ b) (x ≫ k) hx'
          have heq' : Limits.prod.lift ((x ≫ b) ≫ g) ((x ≫ k) ≫ z) ≫ 𝒞.eqPred Z =
              𝒞.trueConst T'' :=
            (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr heq
          simpa [← Category.assoc] using heq'
      have ht_inl : inl ≫ t = f ≫ PZ.singleton := by
        apply powerObject_hom_ext_pred 𝒞 PZ
        apply pred_eq_of_elem 𝒞
        intro T x
        let z := x ≫ Limits.prod.fst
        let a := x ≫ Limits.prod.snd
        have h1 : x ≫ Limits.prod.map (𝟙 Z) (inl ≫ t) =
            Limits.prod.lift z ((a ≫ inl) ≫ t) := by
          apply Limits.prod.hom_ext <;> simp [z, a]
        have h2 : Limits.prod.lift z (a ≫ inl) ≫ Γ =
            conjPred 𝒞 (Limits.prod.lift z (a ≫ inl0) ≫ condA)
              (Limits.prod.lift z (a ≫ inl0) ≫ condB) := by
          have hinl' : Limits.prod.lift z (a ≫ inl) ≫ Limits.prod.map (𝟙 Z) uArrow =
              Limits.prod.lift z (a ≫ inl0) := by
            apply Limits.prod.hom_ext <;> simp [hinl_eq]
          dsimp only [Γ]
          rw [← Category.assoc, hinl', comp_conjPred]
        have hL : x ≫ Limits.prod.map (𝟙 Z) (inl ≫ t) ≫ memPred 𝒞 PZ = 𝒞.trueConst T ↔
            Limits.prod.lift z (a ≫ inl0) ≫ condA = 𝒞.trueConst T ∧
            Limits.prod.lift z (a ≫ inl0) ≫ condB = 𝒞.trueConst T := by
          rw [← Category.assoc, h1, lift_relTranspose_memPred_eq_trueConst_iff, h2,
            conjPred_eq_trueConst_iff]
        have hA_iff : Limits.prod.lift z (a ≫ inl0) ≫ condA = 𝒞.trueConst T ↔ z = a ≫ f := by
          rw [hcondA_elem]
          constructor
          · intro h
            have hs := h a (𝟙 T) (by
              have hpa : Limits.prod.lift a (𝟙 T ≫ (a ≫ inl0) ≫ Limits.prod.fst) =
                  Limits.prod.lift a (a ≫ PA.singleton) := by
                apply Limits.prod.hom_ext <;> simp [inl0]
              rw [hpa, lift_singleton_memPred_eq_trueConst_iff])
            simpa using hs.symm
          · intro hz T' a' k ha'
            have ha'' : Limits.prod.lift a' ((k ≫ a) ≫ PA.singleton) ≫ memPred 𝒞 PA =
                𝒞.trueConst T' := by
              simpa [inl0, Category.assoc] using ha'
            rw [lift_singleton_memPred_eq_trueConst_iff] at ha''
            rw [ha'', Category.assoc, ← hz]
        have hB_triv : Limits.prod.lift z (a ≫ inl0) ≫ condB = 𝒞.trueConst T := by
          rw [hcondB_elem]
          intro T' b k hb
          have hb' : Limits.prod.lift b ((k ≫ a) ≫ emptyB) ≫ memPred 𝒞 PB = 𝒞.trueConst T' := by
            simpa [inl0, Category.assoc] using hb
          rw [lift_transpose_memPred_eq_trueConst_iff] at hb'
          obtain ⟨u, _⟩ := hb'
          have _ : IsIso u := initialIsInitial.isIso_to u
          exact (IsInitial.ofIso initialIsInitial (asIso u).symm).hom_ext _ _
        have hR : x ≫ Limits.prod.map (𝟙 Z) (f ≫ PZ.singleton) ≫ memPred 𝒞 PZ = 𝒞.trueConst T ↔
            z = a ≫ f := by
          have h1' : x ≫ Limits.prod.map (𝟙 Z) (f ≫ PZ.singleton) =
              Limits.prod.lift z ((a ≫ f) ≫ PZ.singleton) := by
            apply Limits.prod.hom_ext <;> simp [z, a]
          rw [← Category.assoc, h1', lift_singleton_memPred_eq_trueConst_iff]
        rw [hL, hA_iff, hB_triv, hR]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
      have ht_inr : inr ≫ t = g ≫ PZ.singleton := by
        apply powerObject_hom_ext_pred 𝒞 PZ
        apply pred_eq_of_elem 𝒞
        intro T x
        let z := x ≫ Limits.prod.fst
        let b := x ≫ Limits.prod.snd
        have h1 : x ≫ Limits.prod.map (𝟙 Z) (inr ≫ t) =
            Limits.prod.lift z ((b ≫ inr) ≫ t) := by
          apply Limits.prod.hom_ext <;> simp [z, b]
        have h2 : Limits.prod.lift z (b ≫ inr) ≫ Γ =
            conjPred 𝒞 (Limits.prod.lift z (b ≫ inr0) ≫ condA)
              (Limits.prod.lift z (b ≫ inr0) ≫ condB) := by
          have hinr' : Limits.prod.lift z (b ≫ inr) ≫ Limits.prod.map (𝟙 Z) uArrow =
              Limits.prod.lift z (b ≫ inr0) := by
            apply Limits.prod.hom_ext <;> simp [hinr_eq]
          dsimp only [Γ]
          rw [← Category.assoc, hinr', comp_conjPred]
        have hL : x ≫ Limits.prod.map (𝟙 Z) (inr ≫ t) ≫ memPred 𝒞 PZ = 𝒞.trueConst T ↔
            Limits.prod.lift z (b ≫ inr0) ≫ condA = 𝒞.trueConst T ∧
            Limits.prod.lift z (b ≫ inr0) ≫ condB = 𝒞.trueConst T := by
          rw [← Category.assoc, h1, lift_relTranspose_memPred_eq_trueConst_iff, h2,
            conjPred_eq_trueConst_iff]
        have hA_triv : Limits.prod.lift z (b ≫ inr0) ≫ condA = 𝒞.trueConst T := by
          rw [hcondA_elem]
          intro T' a k ha
          have ha' : Limits.prod.lift a ((k ≫ b) ≫ emptyA) ≫ memPred 𝒞 PA = 𝒞.trueConst T' := by
            simpa [inr0, Category.assoc] using ha
          rw [lift_transpose_memPred_eq_trueConst_iff] at ha'
          obtain ⟨u, _⟩ := ha'
          have _ : IsIso u := initialIsInitial.isIso_to u
          exact (IsInitial.ofIso initialIsInitial (asIso u).symm).hom_ext _ _
        have hB_iff : Limits.prod.lift z (b ≫ inr0) ≫ condB = 𝒞.trueConst T ↔ z = b ≫ g := by
          rw [hcondB_elem]
          constructor
          · intro h
            have hs := h b (𝟙 T) (by
              have hpb : Limits.prod.lift b (𝟙 T ≫ (b ≫ inr0) ≫ Limits.prod.snd) =
                  Limits.prod.lift b (b ≫ PB.singleton) := by
                apply Limits.prod.hom_ext <;> simp [inr0]
              rw [hpb, lift_singleton_memPred_eq_trueConst_iff])
            simpa using hs.symm
          · intro hz T' b' k hb'
            have hb'' : Limits.prod.lift b' ((k ≫ b) ≫ PB.singleton) ≫ memPred 𝒞 PB =
                𝒞.trueConst T' := by
              simpa [inr0, Category.assoc] using hb'
            rw [lift_singleton_memPred_eq_trueConst_iff] at hb''
            rw [hb'', Category.assoc, ← hz]
        have hR : x ≫ Limits.prod.map (𝟙 Z) (g ≫ PZ.singleton) ≫ memPred 𝒞 PZ = 𝒞.trueConst T ↔
            z = b ≫ g := by
          have h1' : x ≫ Limits.prod.map (𝟙 Z) (g ≫ PZ.singleton) =
              Limits.prod.lift z ((b ≫ g) ≫ PZ.singleton) := by
            apply Limits.prod.hom_ext <;> simp [z, b]
          rw [← Category.assoc, h1', lift_singleton_memPred_eq_trueConst_iff]
        rw [hL, hA_triv, hB_iff, hR]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
      have hm_iso : IsIso (pullback.snd PZ.singleton t) := by
        have _ : Mono (pullback.snd PZ.singleton t) := pullback.snd_of_mono
        refine hmin (pullback.snd PZ.singleton t)
          ⟨pullback.lift f inl ht_inl.symm, pullback.lift_snd _ _ _⟩
          ⟨pullback.lift g inr ht_inr.symm, pullback.lift_snd _ _ _⟩
      let d_sub := factorThroughSingleton PZ t hm_iso
      refine ⟨d_sub.1, ?_, ?_⟩
      · apply (cancel_mono PZ.singleton).mp
        rw [Category.assoc, d_sub.2, ht_inl]
      · apply (cancel_mono PZ.singleton).mp
        rw [Category.assoc, d_sub.2, ht_inr]
    refine HasColimit.mk { cocone := BinaryCofan.mk inl inr, isColimit := ?_ }
    refine BinaryCofan.isColimitMk
      (fun (s : BinaryCofan A B) ↦ (descFn (BinaryCofan.inl s) (BinaryCofan.inr s)).1)
      (fun (s : BinaryCofan A B) ↦ (descFn (BinaryCofan.inl s) (BinaryCofan.inr s)).2.1)
      (fun (s : BinaryCofan A B) ↦ (descFn (BinaryCofan.inl s) (BinaryCofan.inr s)).2.2)
      (fun (s : BinaryCofan A B) m hm1 hm2 ↦ ?_)
    let d := (descFn (BinaryCofan.inl s) (BinaryCofan.inr s)).1
    let eq := equalizer.ι m d
    have hm1' : inl ≫ m = BinaryCofan.inl s := hm1
    have hm2' : inr ≫ m = BinaryCofan.inr s := hm2
    have _ : IsIso eq := hmin eq
      ⟨equalizer.lift inl (by rw [hm1', (descFn _ _).2.1]), equalizer.lift_ι _ _⟩
      ⟨equalizer.lift inr (by rw [hm2', (descFn _ _).2.2]), equalizer.lift_ι _ _⟩
    exact (cancel_epi eq).mp (equalizer.condition m d)
  exact @hasBinaryCoproducts_of_hasColimit_pair E _ (fun {X Y} ↦ hpair X Y)

end BinaryCoproducts

section Coequalizers

variable {E : Type u} [Category.{v} E] [IsElementaryTopos E]

/-- **Mikkelsen's Coequalizer Theorem**: every elementary topos has coequalizers. -/
theorem hasCoequalizers : HasCoequalizers E := by
  let 𝒞 : Classifier E := HasSubobjectClassifier.exists_classifier.some
  have hpair : ∀ {R X : E} (f g : R ⟶ X), HasColimit (parallelPair f g) := fun {R X} f g ↦ by
    let PX2 : PowerObject (Limits.prod X X) := PowerObject.of (Limits.prod X X)
    let reflPred : PX2.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 X (Limits.prod.lift (Limits.prod.lift Limits.prod.fst Limits.prod.fst)
        Limits.prod.snd ≫ memPred 𝒞 PX2)
    let symmPred : PX2.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 (Limits.prod X X) (impPred 𝒞 (memPred 𝒞 PX2)
        (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd)
          (Limits.prod.fst ≫ Limits.prod.fst)) Limits.prod.snd ≫ memPred 𝒞 PX2))
    let transPred : PX2.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 (Limits.prod X (Limits.prod X X)) (impPred 𝒞
        (conjPred 𝒞
          (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
            (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)) Limits.prod.snd ≫
            memPred 𝒞 PX2)
          (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)
            (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)) Limits.prod.snd ≫
            memPred 𝒞 PX2))
        (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
          (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)) Limits.prod.snd ≫
          memPred 𝒞 PX2))
    let hasFGPred : PX2.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 R (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ f)
        (Limits.prod.fst ≫ g)) Limits.prod.snd ≫ memPred 𝒞 PX2)
    let isEqRel : PX2.obj ⟶ 𝒞.Ω :=
      conjPred 𝒞 (conjPred 𝒞 reflPred symmPred) (conjPred 𝒞 transPred hasFGPred)
    let eqRelPred : Limits.prod X X ⟶ 𝒞.Ω :=
      forallΩ 𝒞 PX2.obj (impPred 𝒞 (Limits.prod.fst ≫ isEqRel)
        (Limits.prod.lift Limits.prod.snd Limits.prod.fst ≫ memPred 𝒞 PX2))
    have hisEqRel_elem : ∀ {T : E} (S : T ⟶ PX2.obj),
        S ≫ isEqRel = 𝒞.trueConst T ↔
          (∀ {T' : E} (a : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a a) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T') ∧
          (∀ {T' : E} (a b : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a b) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift b a) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T') ∧
          (∀ {T' : E} (a b c : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a b) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift b c) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift a c) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T') ∧
          (∀ {T' : E} (r : T' ⟶ R) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift (r ≫ f) (r ≫ g)) (t ≫ S) ≫ memPred 𝒞 PX2 =
              𝒞.trueConst T') := by
      intro T S
      dsimp only [isEqRel]
      simp only [comp_conjPred, conjPred_eq_trueConst_iff]
      have hR : S ≫ reflPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (a : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a a) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' := by
        dsimp only [reflPred]
        rw [forallΩ_eq_trueConst_iff_elem]
        refine ⟨fun h T' a t ↦ by simpa [← Category.assoc] using h a t,
          fun h T' a t ↦ by simpa [← Category.assoc] using h a t⟩
      have hS : S ≫ symmPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (a b : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a b) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift b a) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' := by
        dsimp only [symmPred]
        rw [forallΩ_eq_trueConst_iff_elem]
        constructor
        · intro h T' a b t hab
          have h' := h (Limits.prod.lift a b) t
          rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
          simpa [← Category.assoc] using h' (𝟙 T') (by simpa [← Category.assoc] using hab)
        · intro h T' ab t
          rw [comp_impPred, impPred_eq_trueConst_iff_elem]
          intro T'' x hx
          have hx' : Limits.prod.lift (Limits.prod.lift (x ≫ ab ≫ Limits.prod.fst)
              (x ≫ ab ≫ Limits.prod.snd)) ((x ≫ t) ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T'' := by
            have h1 : x ≫ Limits.prod.lift ab (t ≫ S) =
                Limits.prod.lift (Limits.prod.lift (x ≫ ab ≫ Limits.prod.fst)
                  (x ≫ ab ≫ Limits.prod.snd)) ((x ≫ t) ≫ S) := by
              apply Limits.prod.hom_ext
              · apply Limits.prod.hom_ext <;> simp
              · simp
            rwa [← Category.assoc, h1] at hx
          have hba := h (x ≫ ab ≫ Limits.prod.fst) (x ≫ ab ≫ Limits.prod.snd) (x ≫ t) hx'
          simpa [← Category.assoc] using hba
      have hT : S ≫ transPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (a b c : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift a b) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift b c) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift a c) (t ≫ S) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T' := by
        dsimp only [transPred]
        rw [forallΩ_eq_trueConst_iff_elem]
        constructor
        · intro h T' a b c t hab hbc
          have h' := h (Limits.prod.lift a (Limits.prod.lift b c)) t
          rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
          have h12 : Limits.prod.lift (Limits.prod.lift a b) (t ≫ S) ≫ memPred 𝒞 PX2 =
              𝒞.trueConst T' := hab
          have h23 : Limits.prod.lift (Limits.prod.lift b c) (t ≫ S) ≫ memPred 𝒞 PX2 =
              𝒞.trueConst T' := hbc
          have hlhs : 𝟙 T' ≫ Limits.prod.lift (Limits.prod.lift a (Limits.prod.lift b c)) (t ≫ S) ≫
              conjPred 𝒞
                (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.fst)
                  (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.fst)) Limits.prod.snd ≫
                  memPred 𝒞 PX2)
                (Limits.prod.lift (Limits.prod.lift (Limits.prod.fst ≫ Limits.prod.snd ≫
                    Limits.prod.fst)
                  (Limits.prod.fst ≫ Limits.prod.snd ≫ Limits.prod.snd)) Limits.prod.snd ≫
                  memPred 𝒞 PX2) = 𝒞.trueConst T' := by
            simp only [Category.id_comp, comp_conjPred, conjPred_eq_trueConst_iff]
            exact ⟨by simpa [← Category.assoc] using h12, by simpa [← Category.assoc] using h23⟩
          simpa [← Category.assoc] using h' (𝟙 T') hlhs
        · intro h T' abc t
          rw [comp_impPred, impPred_eq_trueConst_iff_elem]
          intro T'' x hx
          simp only [comp_conjPred, conjPred_eq_trueConst_iff] at hx
          have hab : Limits.prod.lift (Limits.prod.lift (x ≫ abc ≫ Limits.prod.fst)
              (x ≫ abc ≫ Limits.prod.snd ≫ Limits.prod.fst)) ((x ≫ t) ≫ S) ≫
              memPred 𝒞 PX2 = 𝒞.trueConst T'' := by
            simpa [← Category.assoc] using hx.1
          have hbc : Limits.prod.lift
              (Limits.prod.lift (x ≫ abc ≫ Limits.prod.snd ≫ Limits.prod.fst)
                (x ≫ abc ≫ Limits.prod.snd ≫ Limits.prod.snd)) ((x ≫ t) ≫ S) ≫
              memPred 𝒞 PX2 = 𝒞.trueConst T'' := by
            simpa [← Category.assoc] using hx.2
          have hac := h _ _ _ (x ≫ t) hab hbc
          simpa [← Category.assoc] using hac
      have hFG : S ≫ hasFGPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (r : T' ⟶ R) (t : T' ⟶ T),
            Limits.prod.lift (Limits.prod.lift (r ≫ f) (r ≫ g)) (t ≫ S) ≫ memPred 𝒞 PX2 =
              𝒞.trueConst T' := by
        dsimp only [hasFGPred]
        rw [forallΩ_eq_trueConst_iff_elem]
        refine ⟨fun h T' r t ↦ by simpa [← Category.assoc] using h r t,
          fun h T' r t ↦ by simpa [← Category.assoc] using h r t⟩
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨hR.mp h1, hS.mp h2, hT.mp h3, hFG.mp h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨hR.mpr h1, hS.mpr h2⟩, ⟨hT.mpr h3, hFG.mpr h4⟩⟩⟩
    have heqRel_elem : ∀ {T : E} (a b : T ⟶ X),
        Limits.prod.lift a b ≫ eqRelPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (S : T' ⟶ PX2.obj) (k : T' ⟶ T),
            S ≫ isEqRel = 𝒞.trueConst T' →
            Limits.prod.lift (Limits.prod.lift (k ≫ a) (k ≫ b)) S ≫ memPred 𝒞 PX2 =
              𝒞.trueConst T' := by
      intro T a b
      dsimp only [eqRelPred]
      rw [forallΩ_eq_trueConst_iff_elem]
      constructor
      · intro h T' S k hS
        have h' := h S k
        rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
        have hlhs : 𝟙 T' ≫ Limits.prod.lift S (k ≫ Limits.prod.lift a b) ≫
            Limits.prod.fst ≫ isEqRel = 𝒞.trueConst T' := by
          simpa using hS
        simpa [← Category.assoc] using h' (𝟙 T') hlhs
      · intro h T' S k
        rw [comp_impPred, impPred_eq_trueConst_iff_elem]
        intro T'' x hx
        have hx' : (x ≫ S) ≫ isEqRel = 𝒞.trueConst T'' := by
          simpa [Category.assoc] using hx
        simpa [← Category.assoc] using h (x ≫ S) (x ≫ k) hx'
    have heq_refl : ∀ {A : E} (a : A ⟶ X), Limits.prod.lift a a ≫ eqRelPred = 𝒞.trueConst A := by
      intro A a
      rw [heqRel_elem]
      intro T' S k hS
      obtain ⟨hR, _, _, _⟩ := (hisEqRel_elem S).mp hS
      simpa using hR (k ≫ a) (𝟙 T')
    have heq_symm : ∀ {A : E} (a b : A ⟶ X),
        Limits.prod.lift a b ≫ eqRelPred = 𝒞.trueConst A →
        Limits.prod.lift b a ≫ eqRelPred = 𝒞.trueConst A := by
      intro A a b hab
      rw [heqRel_elem] at hab ⊢
      intro T' S k hS
      obtain ⟨_, hS_symm, _, _⟩ := (hisEqRel_elem S).mp hS
      simpa using hS_symm (k ≫ a) (k ≫ b) (𝟙 T') (by simpa using hab S k hS)
    have heq_trans : ∀ {A : E} (a b c : A ⟶ X),
        Limits.prod.lift a b ≫ eqRelPred = 𝒞.trueConst A →
        Limits.prod.lift b c ≫ eqRelPred = 𝒞.trueConst A →
        Limits.prod.lift a c ≫ eqRelPred = 𝒞.trueConst A := by
      intro A a b c hab hbc
      rw [heqRel_elem] at hab hbc ⊢
      intro T' S k hS
      obtain ⟨_, _, hS_trans, _⟩ := (hisEqRel_elem S).mp hS
      simpa using hS_trans (k ≫ a) (k ≫ b) (k ≫ c) (𝟙 T')
        (by simpa using hab S k hS) (by simpa using hbc S k hS)
    have heq_fg : Limits.prod.lift f g ≫ eqRelPred = 𝒞.trueConst R := by
      rw [heqRel_elem]
      intro T' S k hS
      obtain ⟨_, _, _, hFG⟩ := (hisEqRel_elem S).mp hS
      simpa [Category.assoc] using hFG k (𝟙 T')
    have heq_ker : ∀ {Z : E} (h : X ⟶ Z), f ≫ h = g ≫ h →
        ∀ {A : E} (a b : A ⟶ X), Limits.prod.lift a b ≫ eqRelPred = 𝒞.trueConst A →
        a ≫ h = b ≫ h := by
      intro Z h hfg A a b hab
      let rZ : Limits.prod (Limits.prod X X) (⊤_ E) ⟶ 𝒞.Ω :=
        Limits.prod.fst ≫ Limits.prod.map h h ≫ 𝒞.eqPred Z
      let sH : ⊤_ E ⟶ PX2.obj := relTranspose 𝒞 PX2 rZ
      have hrZ_elem : ∀ {T : E} (x₁ x₂ : T ⟶ X) (u : T ⟶ ⊤_ E),
          Limits.prod.lift (Limits.prod.lift x₁ x₂) (u ≫ sH) ≫ memPred 𝒞 PX2 = 𝒞.trueConst T ↔
            x₁ ≫ h = x₂ ≫ h := by
        intro T x₁ x₂ u
        rw [lift_relTranspose_memPred_eq_trueConst_iff]
        have hcomp' : Limits.prod.lift (Limits.prod.lift x₁ x₂) u ≫ Limits.prod.fst ≫
            Limits.prod.map h h = Limits.prod.lift (x₁ ≫ h) (x₂ ≫ h) := by
          apply Limits.prod.hom_ext <;> simp
        have hcomp : Limits.prod.lift (Limits.prod.lift x₁ x₂) u ≫ rZ =
            Limits.prod.lift (x₁ ≫ h) (x₂ ≫ h) ≫ 𝒞.eqPred Z := by
          dsimp only [rZ]
          rw [← Category.assoc, ← hcomp']
          simp
        rw [hcomp, 𝒞.prod_lift_eqPred_eq_trueConst_iff]
      have hs_eq : sH ≫ isEqRel = 𝒞.trueConst (⊤_ E) := by
        rw [hisEqRel_elem]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro T' a' t; rw [hrZ_elem]
        · intro T' a' b' t h1; rw [hrZ_elem] at h1 ⊢; exact h1.symm
        · intro T' a' b' c' t h1 h2; rw [hrZ_elem] at h1 h2 ⊢; exact h1.trans h2
        · intro T' r t; rw [hrZ_elem, Category.assoc, Category.assoc, hfg]
      rw [heqRel_elem] at hab
      have hmem := hab (terminal.from A ≫ sH) (𝟙 A)
        (by rw [Category.assoc, hs_eq, 𝒞.comp_trueConst])
      have hmem' : Limits.prod.lift (Limits.prod.lift a b) (terminal.from A ≫ sH) ≫
          memPred 𝒞 PX2 = 𝒞.trueConst A := by
        simpa using hmem
      exact (hrZ_elem a b (terminal.from A)).mp hmem'
    let PX : PowerObject X := PowerObject.of X
    let q : X ⟶ PX.obj := relTranspose 𝒞 PX eqRelPred
    have hq_eq_iff : ∀ {A : E} (a b : A ⟶ X),
        a ≫ q = b ≫ q ↔ Limits.prod.lift a b ≫ eqRelPred = 𝒞.trueConst A := by
      intro A a b
      constructor
      · intro h
        have h1 : Limits.prod.lift a (a ≫ q) ≫ memPred 𝒞 PX = 𝒞.trueConst A :=
          (lift_relTranspose_memPred_eq_trueConst_iff 𝒞 PX eqRelPred a a).mpr (heq_refl a)
        rw [h] at h1
        exact (lift_relTranspose_memPred_eq_trueConst_iff 𝒞 PX eqRelPred a b).mp h1
      · intro hab
        apply powerObject_hom_ext_pred 𝒞 PX
        apply pred_eq_of_elem 𝒞
        intro T x
        let xT := x ≫ Limits.prod.fst
        let tT := x ≫ Limits.prod.snd
        have h1 : x ≫ Limits.prod.map (𝟙 X) (a ≫ q) = Limits.prod.lift xT ((tT ≫ a) ≫ q) := by
          apply Limits.prod.hom_ext <;> simp [xT, tT]
        have h2 : x ≫ Limits.prod.map (𝟙 X) (b ≫ q) = Limits.prod.lift xT ((tT ≫ b) ≫ q) := by
          apply Limits.prod.hom_ext <;> simp [xT, tT]
        rw [← Category.assoc, ← Category.assoc, h1, h2,
          lift_relTranspose_memPred_eq_trueConst_iff, lift_relTranspose_memPred_eq_trueConst_iff]
        have habT : Limits.prod.lift (tT ≫ a) (tT ≫ b) ≫ eqRelPred = 𝒞.trueConst T := by
          have hcomp : Limits.prod.lift (tT ≫ a) (tT ≫ b) = tT ≫ Limits.prod.lift a b := by
            apply Limits.prod.hom_ext <;> simp
          rw [hcomp, Category.assoc, hab, 𝒞.comp_trueConst]
        exact ⟨fun hxa ↦ heq_trans xT (tT ≫ a) (tT ≫ b) hxa habT,
          fun hxb ↦ heq_trans xT (tT ≫ b) (tT ≫ a) hxb (heq_symm (tT ≫ a) (tT ≫ b) habT)⟩
    have hq_fg : f ≫ q = g ≫ q := (hq_eq_iff f g).mpr heq_fg
    let PPX : PowerObject PX.obj := PowerObject.of PX.obj
    let containsQ : PPX.obj ⟶ 𝒞.Ω :=
      forallΩ 𝒞 X (Limits.prod.lift (Limits.prod.fst ≫ q) Limits.prod.snd ≫ memPred 𝒞 PPX)
    let condQ : Limits.prod PPX.obj PX.obj ⟶ 𝒞.Ω :=
      impPred 𝒞 (Limits.prod.fst ≫ containsQ)
        (Limits.prod.lift Limits.prod.snd Limits.prod.fst ≫ memPred 𝒞 PPX)
    let qPred : PX.obj ⟶ 𝒞.Ω := forallΩ 𝒞 PPX.obj condQ
    let Q_sub : Subobject PX.obj := 𝒞.predEquiv PX.obj qPred
    let Q : E := (Q_sub : E)
    let qArrow : Q ⟶ PX.obj := Q_sub.arrow
    have hcontainsQ_elem : ∀ {T : E} (S : T ⟶ PPX.obj),
        S ≫ containsQ = 𝒞.trueConst T ↔
          ∀ {T' : E} (x : T' ⟶ X) (t : T' ⟶ T),
            Limits.prod.lift (x ≫ q) (t ≫ S) ≫ memPred 𝒞 PPX = 𝒞.trueConst T' := by
      intro T S
      dsimp only [containsQ]
      rw [forallΩ_eq_trueConst_iff_elem]
      refine ⟨fun h T' x t ↦ by simpa [← Category.assoc] using h x t,
        fun h T' x t ↦ by simpa [← Category.assoc] using h x t⟩
    have hqPred_elem : ∀ {T : E} (p : T ⟶ PX.obj),
        p ≫ qPred = 𝒞.trueConst T ↔
          ∀ {T' : E} (S : T' ⟶ PPX.obj) (t : T' ⟶ T),
            S ≫ containsQ = 𝒞.trueConst T' →
            Limits.prod.lift (t ≫ p) S ≫ memPred 𝒞 PPX = 𝒞.trueConst T' := by
      intro T p
      dsimp only [qPred, condQ]
      rw [forallΩ_eq_trueConst_iff_elem]
      constructor
      · intro h T' S t hS
        have h' := h S t
        rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
        have hlhs : 𝟙 T' ≫ Limits.prod.lift S (t ≫ p) ≫ Limits.prod.fst ≫ containsQ =
            𝒞.trueConst T' := by
          simpa using hS
        simpa [← Category.assoc] using h' (𝟙 T') hlhs
      · intro h T' S t
        rw [comp_impPred, impPred_eq_trueConst_iff_elem]
        intro T'' y hy
        have hy' : (y ≫ S) ≫ containsQ = 𝒞.trueConst T'' := by
          simpa [Category.assoc] using hy
        simpa [← Category.assoc] using h (y ≫ S) (y ≫ t) hy'
    have hq_fac : ∃ l : X ⟶ Q, l ≫ qArrow = q := by
      rw [exists_comp_predEquiv_iff, hqPred_elem]
      intro T' S x hS
      simpa using (hcontainsQ_elem S).mp hS x (𝟙 T')
    let π : X ⟶ Q := hq_fac.choose
    have hπ_eq : π ≫ qArrow = q := hq_fac.choose_spec
    have hπ_fg : f ≫ π = g ≫ π :=
      (cancel_mono qArrow).mp (by simp [Category.assoc, hπ_eq, hq_fg])
    have hminQ : ∀ ⦃V : E⦄ (m : V ⟶ Q) [Mono m],
        (∃ l : X ⟶ V, l ≫ m = π) → IsIso m := by
      intro V m _ ⟨l, hl⟩
      let m' : V ⟶ PX.obj := m ≫ qArrow
      have _ : Mono m' := mono_comp m qArrow
      let r : V ⟶ Limits.prod PX.obj (⊤_ E) := Limits.prod.lift m' (terminal.from V)
      have _ : Mono r := mono_prod_lift_fst m' (terminal.from V)
      let sM : ⊤_ E ⟶ PPX.obj := PPX.transpose r
      have hS_Q : sM ≫ containsQ = 𝒞.trueConst (⊤_ E) := by
        rw [hcontainsQ_elem]
        intro T' x t
        rw [lift_transpose_memPred_eq_trueConst_iff]
        refine ⟨x ≫ l, ?_⟩
        apply Limits.prod.hom_ext
        · simp [r, m', reassoc_of% hl, hπ_eq]
        · exact Subsingleton.elim _ _
      have hQ : qArrow ≫ qPred = 𝒞.trueConst Q := (𝒞.le_predEquiv_iff Q_sub qPred).mp le_rfl
      rw [hqPred_elem] at hQ
      have hmem : Limits.prod.lift qArrow (terminal.from Q ≫ sM) ≫ memPred 𝒞 PPX =
          𝒞.trueConst Q := by
        have h1 := hQ (terminal.from Q ≫ sM) (𝟙 Q)
          (by rw [Category.assoc, hS_Q, 𝒞.comp_trueConst])
        simpa using h1
      rw [lift_transpose_memPred_eq_trueConst_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hkm : k ≫ m = 𝟙 Q := by
        rw [← cancel_mono qArrow, Category.assoc, Category.id_comp]
        simpa [r, m'] using
          congrArg (· ≫ (Limits.prod.fst : Limits.prod PX.obj (⊤_ E) ⟶ PX.obj)) hk
      have hmk : m ≫ k = 𝟙 V :=
        (cancel_mono m).mp (by rw [Category.assoc, hkm, Category.comp_id, Category.id_comp])
      exact ⟨⟨k, hmk, hkm⟩⟩
    let descFn : ∀ {Z : E} (h : X ⟶ Z), f ≫ h = g ≫ h →
        { d : Q ⟶ Z // π ≫ d = h } := fun {Z} h hfg ↦ by
      let PZ : PowerObject Z := PowerObject.of Z
      let Γ : Limits.prod Z Q ⟶ 𝒞.Ω :=
        forallΩ 𝒞 X (impPred 𝒞
          (Limits.prod.lift Limits.prod.fst (Limits.prod.snd ≫ Limits.prod.snd ≫ qArrow) ≫
            memPred 𝒞 PX)
          (Limits.prod.lift (Limits.prod.fst ≫ h) (Limits.prod.snd ≫ Limits.prod.fst) ≫
            𝒞.eqPred Z))
      let t : Q ⟶ PZ.obj := relTranspose 𝒞 PZ Γ
      have hΓ_elem : ∀ {T : E} (z : T ⟶ Z) (y : T ⟶ Q),
          Limits.prod.lift z y ≫ Γ = 𝒞.trueConst T ↔
            ∀ {T' : E} (x : T' ⟶ X) (k : T' ⟶ T),
              Limits.prod.lift x ((k ≫ y) ≫ qArrow) ≫ memPred 𝒞 PX = 𝒞.trueConst T' →
              x ≫ h = k ≫ z := by
        intro T z y
        dsimp only [Γ]
        rw [forallΩ_eq_trueConst_iff_elem]
        constructor
        · intro h1 T' x k hx
          have h' := h1 x k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem] at h'
          have hfin := h' (𝟙 T') (by simpa [← Category.assoc] using hx)
          have hfin' : Limits.prod.lift (x ≫ h) (k ≫ z) ≫ 𝒞.eqPred Z = 𝒞.trueConst T' := by
            simpa [← Category.assoc] using hfin
          exact (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mp hfin'
        · intro h1 T' x k
          rw [comp_impPred, impPred_eq_trueConst_iff_elem]
          intro T'' u hu
          have hu' : Limits.prod.lift (u ≫ x) (((u ≫ k) ≫ y) ≫ qArrow) ≫ memPred 𝒞 PX =
              𝒞.trueConst T'' := by
            simpa [← Category.assoc] using hu
          have heq := h1 (u ≫ x) (u ≫ k) hu'
          have heq' : Limits.prod.lift ((u ≫ x) ≫ h) ((u ≫ k) ≫ z) ≫ 𝒞.eqPred Z =
              𝒞.trueConst T'' :=
            (𝒞.prod_lift_eqPred_eq_trueConst_iff _ _).mpr heq
          simpa [← Category.assoc] using heq'
      have ht_π : π ≫ t = h ≫ PZ.singleton := by
        apply powerObject_hom_ext_pred 𝒞 PZ
        apply pred_eq_of_elem 𝒞
        intro T x
        let z := x ≫ Limits.prod.fst
        let a := x ≫ Limits.prod.snd
        have h1 : x ≫ Limits.prod.map (𝟙 Z) (π ≫ t) = Limits.prod.lift z ((a ≫ π) ≫ t) := by
          apply Limits.prod.hom_ext <;> simp [z, a]
        have h2 : x ≫ Limits.prod.map (𝟙 Z) (h ≫ PZ.singleton) =
            Limits.prod.lift z ((a ≫ h) ≫ PZ.singleton) := by
          apply Limits.prod.hom_ext <;> simp [z, a]
        rw [← Category.assoc, ← Category.assoc, h1, h2,
          lift_relTranspose_memPred_eq_trueConst_iff, lift_singleton_memPred_eq_trueConst_iff,
          hΓ_elem]
        constructor
        · intro h1'
          have ha := h1' a (𝟙 T) (by
            have hmem : Limits.prod.lift a ((𝟙 T ≫ a ≫ π) ≫ qArrow) ≫ memPred 𝒞 PX =
                𝒞.trueConst T := by
              rw [Category.id_comp, Category.assoc, hπ_eq,
                lift_relTranspose_memPred_eq_trueConst_iff]
              exact heq_refl a
            exact hmem)
          simpa using ha.symm
        · intro hz T' x' k hx'
          have hx'' : Limits.prod.lift x' ((k ≫ a) ≫ q) ≫ memPred 𝒞 PX = 𝒞.trueConst T' := by
            simpa [Category.assoc, hπ_eq] using hx'
          rw [lift_relTranspose_memPred_eq_trueConst_iff] at hx''
          rw [heq_ker h hfg _ _ hx'', Category.assoc, ← hz]
      have hm_iso : IsIso (pullback.snd PZ.singleton t) := by
        have _ : Mono (pullback.snd PZ.singleton t) := pullback.snd_of_mono
        refine hminQ (pullback.snd PZ.singleton t)
          ⟨pullback.lift h π ht_π.symm, pullback.lift_snd _ _ _⟩
      let d_sub := factorThroughSingleton PZ t hm_iso
      refine ⟨d_sub.1, ?_⟩
      apply (cancel_mono PZ.singleton).mp
      rw [Category.assoc, d_sub.2, ht_π]
    refine HasColimit.mk { cocone := Cofork.ofπ π hπ_fg, isColimit := ?_ }
    refine Cofork.IsColimit.mk _ (fun s ↦ (descFn s.π s.condition).1)
      (fun s ↦ (descFn s.π s.condition).2) (fun s m hm ↦ ?_)
    let d := (descFn s.π s.condition).1
    let eq := equalizer.ι m d
    have hm' : π ≫ m = s.π := hm
    have _ : IsIso eq := hminQ eq
      ⟨equalizer.lift π (by rw [hm', (descFn s.π s.condition).2]), equalizer.lift_ι _ _⟩
    exact (cancel_epi eq).mp (equalizer.condition m d)
  have _ : ∀ {X Y : E} {f g : X ⟶ Y}, HasColimit (parallelPair f g) := fun {_ _} f g ↦ hpair f g
  exact hasCoequalizers_of_hasColimit_parallelPair E

/-- **Mikkelsen's Finite Colimits Theorem**: every Lawvere–Tierney elementary topos admits all
finite colimits. -/
theorem hasFiniteColimits : HasFiniteColimits E :=
  have _ : HasInitial E := hasInitial
  have _ : HasBinaryCoproducts E := hasBinaryCoproducts
  have _ : HasFiniteCoproducts E := hasFiniteCoproducts_of_has_binary_and_initial
  have _ : HasCoequalizers E := hasCoequalizers
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

end Coequalizers

end Papers.arxiv_2405_11038.ElementaryTopos
