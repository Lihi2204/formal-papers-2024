module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.RegularCategory.PullbackReflection
public import Papers.arxiv_2405_11038.ZKernels

import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Non-Pointed Homological Lemmas (`arXiv:2405.11038`, Section 5)

This module formalizes Section 5 ("Homological lemmas") of Andrea Cappelletti and Andrea Montoli,
*Homological lemmas in a non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`).

In a regular, Bourn-protomodular category $\mathcal{C}$ equipped with a zero subcategory
$\mathcal{Z}$, a sequence $K \xrightarrow{k} A \xrightarrow{f} B$ is short $\mathcal{Z}$-exact if
$f$ is a regular epimorphism and $k$ is a $\mathcal{Z}$-kernel of $f$. We establish the
$\mathcal{Z}$-exact Short Five Lemma, the pullback-detection equivalence for morphisms whose
codomains have isomorphic zero parts, the regular-epimorphism and monomorphism halves of the Short
Five Lemma, the auxiliary $2 \times 3$ regular-epimorphism transfer lemma, all three parts (lower,
upper, and middle) of the Nine Lemma, and a non-abelian non-vacuity witness in `GrpCat.{0}`.

## Main declarations

- `Papers.arxiv_2405_11038.IsShortZExact`,
  `Papers.arxiv_2405_11038.isShortZExact_iff`,
  `Papers.arxiv_2405_11038.IsShortZExact.of_iso`:
  short $\mathcal{Z}$-exact sequences and their basic API.
- `Papers.arxiv_2405_11038.isIso_mid_of_isShortZExact`:
  the Short Five Lemma for short $\mathcal{Z}$-exact sequences.
- `Papers.arxiv_2405_11038.isPullback_of_mono_right_of_isZKernel`,
  `Papers.arxiv_2405_11038.isPullback_iff_mono_right_of_isShortZExact`:
  characterization of when the left square of a morphism of sequences is a pullback in terms of
  monomorphy of the right vertical morphism under isomorphic codomain zero parts.
- `Papers.arxiv_2405_11038.isRegularEpi_mid_of_isShortZExact`,
  `Papers.arxiv_2405_11038.mono_mid_of_isShortZExact`:
  Short Five Lemma for regular epimorphisms and monomorphisms.
- `Papers.arxiv_2405_11038.isRegularEpi_top_of_isShortZExact`:
  auxiliary $2 \times 3$ regular-epimorphism lemma for the Nine Lemma.
- `Papers.arxiv_2405_11038.nine_lemma_lower`,
  `Papers.arxiv_2405_11038.nine_lemma_upper`,
  `Papers.arxiv_2405_11038.nine_lemma_middle`:
  the lower, upper, and middle Nine Lemmas for short $\mathcal{Z}$-exact sequences.
- `Papers.arxiv_2405_11038.exists_nontrivial_isShortZExact_grp`:
  non-abelian positive non-vacuity witness on `GrpCat.{0}`.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 5, Definition (lines 314–318): `IsShortZExact`, `isShortZExact_iff`,
  `IsShortZExact.isZKernel`, `IsShortZExact.isRegularEpi`, `IsShortZExact.mono`,
  `IsShortZExact.of_iso_dom`, `IsShortZExact.of_iso_cod`, `IsShortZExact.of_iso`.
- Section 5, Proposition (`\label{prop short five lemma}`, lines 324–341):
  `isIso_mid_of_isShortZExact`.
- Section 5, Lemma (`\label{lemma pb reg epi}`, lines 345–349): formalized in
  `PaperLib.CategoryTheory.RegularCategory.PullbackReflection` as
  `CategoryTheory.IsPullback.of_left_isRegularEpi` (and
  `CategoryTheory.IsPullback.of_top_isRegularEpi`).
- Section 5, Lemma (`\label{lemma pb iff mono}`, lines 351–369):
  `isPullback_of_mono_right_of_isZKernel`, `isPullback_iff_mono_right_of_isShortZExact`.
- Section 5, Proposition (`\label{short five lemma for reg epis}`, lines 376–402):
  `isRegularEpi_mid_of_isShortZExact`, `mono_mid_of_isShortZExact`.
- Section 5, Lemma (`\label{lemma reg epi iff reg epi}`, lines 406–439):
  `isRegularEpi_top_of_isShortZExact`.
- Section 5, Theorem (`\label{teo nine lemma}`, lines 441–517):
  `nine_lemma_lower`, `nine_lemma_upper`, `nine_lemma_middle`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2405_11038

universe u v

section ShortZExact

variable {C : Type u} [Category.{v} C]

/-- A sequence `K ⟶ A ⟶ B` in `C` is a short `Z`-exact sequence if `f : A ⟶ B` is a regular
epimorphism and `k : K ⟶ A` is a `Z`-kernel of `f`. -/
def IsShortZExact (Z : ObjectProperty C) {K A B : C} (k : K ⟶ A) (f : A ⟶ B) : Prop :=
  IsZKernel Z k f ∧ IsRegularEpi f

/-- Definitional characterization of `IsShortZExact`. -/
@[grind =]
lemma isShortZExact_iff (Z : ObjectProperty C) {K A B : C} (k : K ⟶ A) (f : A ⟶ B) :
    IsShortZExact Z k f ↔ IsZKernel Z k f ∧ IsRegularEpi f :=
  Iff.rfl

/-- The `Z`-kernel witness of a short `Z`-exact sequence. -/
lemma IsShortZExact.isZKernel {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (h : IsShortZExact Z k f) : IsZKernel Z k f :=
  h.1

/-- The regular-epimorphism witness of a short `Z`-exact sequence. -/
lemma IsShortZExact.isRegularEpi {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (h : IsShortZExact Z k f) : IsRegularEpi f :=
  h.2

/-- The left morphism of a short `Z`-exact sequence is a monomorphism. -/
lemma IsShortZExact.mono {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (h : IsShortZExact Z k f) : Mono k :=
  h.isZKernel.mono

/-- Precomposing the left morphism of a short `Z`-exact sequence with an isomorphism yields a
short `Z`-exact sequence. -/
lemma IsShortZExact.of_iso_dom {Z : ObjectProperty C} {K K' A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (h : IsShortZExact Z k f) (e : K' ≅ K) : IsShortZExact Z (e.hom ≫ k) f :=
  ⟨h.isZKernel.of_iso_dom e, h.isRegularEpi⟩

/-- Postcomposing the right morphism of a short `Z`-exact sequence with an isomorphism yields a
short `Z`-exact sequence. -/
lemma IsShortZExact.of_iso_cod {Z : ObjectProperty C} {K A B B' : C} {k : K ⟶ A} {f : A ⟶ B}
    (h : IsShortZExact Z k f) (e : B ≅ B') : IsShortZExact Z k (f ≫ e.hom) :=
  ⟨h.isZKernel.of_iso_cod e, MorphismProperty.RespectsIso.postcomp
    (MorphismProperty.regularEpi C) e.hom f h.isRegularEpi⟩

/-- Short `Z`-exactness is invariant under isomorphisms of sequences. -/
lemma IsShortZExact.of_iso {Z : ObjectProperty C} {K A B K' A' B' : C}
    {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    (h : IsShortZExact Z k f) (eK : K ≅ K') (eA : A ≅ A') (eB : B ≅ B')
    (hk : k ≫ eA.hom = eK.hom ≫ k') (hf : f ≫ eB.hom = eA.hom ≫ f') :
    IsShortZExact Z k' f' := by
  have hker : IsZKernel Z k' f' := by
    refine (isZKernel_iff Z k' f').mpr ⟨?_, fun E e he ↦ ?_⟩
    · have hk_eq : k' ≫ f' = eK.inv ≫ (k ≫ f) ≫ eB.hom := by
        calc
          k' ≫ f' = (eK.inv ≫ eK.hom) ≫ k' ≫ f' := by simp
          _ = eK.inv ≫ (k ≫ eA.hom) ≫ f' := by rw [Category.assoc, hk, Category.assoc]
          _ = eK.inv ≫ k ≫ (f ≫ eB.hom) := by rw [Category.assoc, ← hf]
          _ = eK.inv ≫ (k ≫ f) ≫ eB.hom := by simp only [Category.assoc]
      rw [hk_eq]
      exact (h.isZKernel.factorsThrough.comp_right eB.hom).comp_left eK.inv
    · have he' : FactorsThrough Z ((e ≫ eA.inv) ≫ f) := by
        have hcomp : (e ≫ eA.inv) ≫ f = (e ≫ f') ≫ eB.inv := by
          calc
            (e ≫ eA.inv) ≫ f = e ≫ (eA.inv ≫ f ≫ eB.hom) ≫ eB.inv := by simp
            _ = e ≫ (eA.inv ≫ eA.hom ≫ f') ≫ eB.inv := by rw [hf]
            _ = (e ≫ f') ≫ eB.inv := by simp [Category.assoc]
        rw [hcomp]
        exact he.comp_right eB.inv
      let φ := h.isZKernel.lift (e ≫ eA.inv) he'
      refine ⟨φ ≫ eK.hom, ?_, fun ψ hψ ↦ ?_⟩
      · dsimp only
        rw [Category.assoc, ← hk, h.isZKernel.lift_comp_assoc]
        simp
      · refine (Iso.comp_inv_eq eK).mp (h.isZKernel.eq_lift_of_comp he' ?_)
        calc
          (ψ ≫ eK.inv) ≫ k = ψ ≫ eK.inv ≫ k ≫ (eA.hom ≫ eA.inv) := by simp
          _ = ψ ≫ eK.inv ≫ (eK.hom ≫ k') ≫ eA.inv := by
            rw [← Category.assoc k, hk, Category.assoc]
          _ = (ψ ≫ k') ≫ eA.inv := by simp
          _ = e ≫ eA.inv := by rw [hψ]
  have hreg : IsRegularEpi f' :=
    ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eA eB hf.symm) h.isRegularEpi.getStruct⟩⟩
  exact ⟨hker, hreg⟩

end ShortZExact

section ShortFiveAndPullbackDetection

variable {C : Type u} [Category.{v} C]

/-- Short Five Lemma for short `Z`-exact sequences in a regular Bourn-protomodular category:
in a commutative morphism of short `Z`-exact sequences, if the outer vertical arrows `u` and `b`
are isomorphisms, then the middle vertical arrow `a` is an isomorphism. -/
theorem isIso_mid_of_isShortZExact [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K A B K' A' B' : C} {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hTop : IsShortZExact Z k f) (hBot : IsShortZExact Z k' f')
    (hk : u ≫ k' = k ≫ a) (hf : a ≫ f' = f ≫ b)
    [IsIso u] [IsIso b] : IsIso a := by
  have := hTop.isRegularEpi
  have hComm : u ≫ hBot.isZKernel.zeroLift = hTop.isZKernel.zeroLift ≫ (zeroFunctor Z).map b :=
    hTop.isZKernel.comp_zeroLift_eq hBot.isZKernel hk hf
  have hBack : IsPullback u hTop.isZKernel.zeroLift hBot.isZKernel.zeroLift
      ((zeroFunctor Z).map b) :=
    IsPullback.of_horiz_isIso ⟨hComm⟩
  have hPaste : IsPullback (k ≫ a) hTop.isZKernel.zeroLift f' ((zeroCounit Z).app B ≫ b) := by
    have hp := hBack.paste_horiz hBot.isZKernel.isPullback
    rwa [hk, zeroCounit_naturality Z b] at hp
  have hRight : IsPullback a f f' b :=
    hB.isPullback_of_left_isRegularEpi hTop.isZKernel.isPullback ⟨hf⟩ hPaste
  exact hRight.isIso_fst_of_isIso

/-- Backward half of the pullback-monomorphy lemma without regularity or protomodularity: if `k`
and `k'` are `Z`-kernels of `f` and `f'` fitting into a morphism of sequences whose right vertical
morphism `b` is a monomorphism, then the left square `(k, u, a, k')` is a pullback square. -/
theorem isPullback_of_mono_right_of_isZKernel {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K A B K' A' B' : C} {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hkZ : IsZKernel Z k f) (hk' : IsZKernel Z k' f')
    (hk : u ≫ k' = k ≫ a) (hf : a ≫ f' = f ≫ b) [Mono b] :
    IsPullback k u a k' := by
  have : IsIso ((zeroFunctor Z).map b) := isIso_zeroFunctor_map_of_mono Z b
  have hFront : IsPullback ((zeroCounit Z).app B) ((zeroFunctor Z).map b) b
      ((zeroCounit Z).app B') :=
    IsPullback.of_vert_isIso_mono ⟨(zeroCounit_naturality Z b).symm⟩
  have hPaste : IsPullback k (u ≫ hk'.zeroLift) (a ≫ f') ((zeroCounit Z).app B') := by
    have hp := hkZ.isPullback.paste_vert hFront
    rwa [← hkZ.comp_zeroLift_eq hk' hk hf, ← hf] at hp
  exact IsPullback.of_bot hPaste hk.symm hk'.isPullback

/-- Given a commutative morphism of sequences in which the top row `(k, f)` is short `Z`-exact,
`k'` is a `Z`-kernel of `f'`, and `Z(B) ≅ Z(B')`, the left square `(k, u, a, k')` is a pullback
square if and only if the right vertical morphism `b` is a monomorphism. -/
theorem isPullback_iff_mono_right_of_isShortZExact [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K A B K' A' B' : C} {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hTop : IsShortZExact Z k f) (hk' : IsZKernel Z k' f')
    (hk : u ≫ k' = k ≫ a) (hf : a ≫ f' = f ≫ b)
    (hZB : Nonempty ((zeroFunctor Z).obj B ≅ (zeroFunctor Z).obj B')) :
    IsPullback k u a k' ↔ Mono b := by
  constructor
  · intro hpb
    have := hTop.isRegularEpi
    have : IsIso ((zeroFunctor Z).map b) := isIso_zeroFunctor_map_of_iso Z b hZB
    have hPaste : IsPullback (hTop.isZKernel.zeroLift ≫ (zeroFunctor Z).map b) k
        ((zeroCounit Z).app B') (f ≫ b) := by
      have hp := (hpb.paste_vert hk'.isPullback).flip
      rwa [hTop.isZKernel.comp_zeroLift_eq hk' hk hf, hf] at hp
    have hFront : IsPullback ((zeroFunctor Z).map b) ((zeroCounit Z).app B)
        ((zeroCounit Z).app B') b :=
      IsPullback.of_left_isRegularEpi hTop.isZKernel.isPullback.flip
        ⟨zeroCounit_naturality Z b⟩ hPaste
    exact hB.mono_of_isPullback_fst hFront
  · intro _
    exact isPullback_of_mono_right_of_isZKernel hTop.isZKernel hk' hk hf

/-- Regular-epimorphism half of the Short Five Lemma for short `Z`-exact sequences: if `u` and
`b` are regular epimorphisms, then `a` is a regular epimorphism. -/
theorem isRegularEpi_mid_of_isShortZExact [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K A B K' A' B' : C} {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hTop : IsShortZExact Z k f) (hBot : IsShortZExact Z k' f')
    (hk : u ≫ k' = k ≫ a) (hf : a ≫ f' = f ≫ b)
    [IsRegularEpi u] [IsRegularEpi b] : IsRegularEpi a := by
  have := hTop.isRegularEpi
  let F := Regular.strongEpiMonoFactorisation a
  have hsq : CommSq (k ≫ F.e) u F.m k' := ⟨by rw [Category.assoc, F.fac, hk]⟩
  have hker : IsZKernel Z hsq.lift (F.m ≫ f') := hBot.isZKernel.of_mono_fac hsq.fac_right
  have hfb : IsRegularEpi (f ≫ b) := isRegularEpi_comp f b
  have hreg_comp : IsRegularEpi (F.e ≫ (F.m ≫ f')) := by
    rwa [← Category.assoc, F.fac, hf]
  have hreg : IsRegularEpi (F.m ≫ f') := isRegularEpi_of_comp F.e (F.m ≫ f')
  have hMid : IsShortZExact Z hsq.lift (F.m ≫ f') := ⟨hker, hreg⟩
  have hIsoM : IsIso F.m := isIso_mid_of_isShortZExact hB hMid hBot
    (by rw [Category.id_comp, hsq.fac_right]) (by rw [Category.comp_id])
  rw [← F.fac]
  exact isRegularEpi_comp F.e F.m

/-- Monomorphism half of the Short Five Lemma for short `Z`-exact sequences: if `u` and `b` are
monomorphisms, then `a` is a monomorphism. -/
theorem mono_mid_of_isShortZExact [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K A B K' A' B' : C} {k : K ⟶ A} {f : A ⟶ B} {k' : K' ⟶ A'} {f' : A' ⟶ B'}
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hTop : IsShortZExact Z k f) (hBot : IsShortZExact Z k' f')
    (hk : u ≫ k' = k ≫ a) (hf : a ≫ f' = f ≫ b)
    [Mono u] [Mono b] : Mono a := by
  have : IsIso ((zeroFunctor Z).map b) := isIso_zeroFunctor_map_of_mono Z b
  have hZB : Nonempty ((zeroFunctor Z).obj B ≅ (zeroFunctor Z).obj B') :=
    ⟨asIso ((zeroFunctor Z).map b)⟩
  have hpb : IsPullback k u a k' :=
    (isPullback_iff_mono_right_of_isShortZExact hB hTop hBot.isZKernel hk hf hZB).mpr ‹Mono b›
  exact hB.mono_of_isPullback hpb

end ShortFiveAndPullbackDetection

section AuxiliaryAndNineLemma

variable {C : Type u} [Category.{v} C]

private lemma isZKernel_pullbackLift {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {P X₁ X₂ Y K : C} {p₁ : P ⟶ X₁} {p₂ : P ⟶ X₂} {g₁ : X₁ ⟶ Y} {g₂ : X₂ ⟶ Y}
    (hp : IsPullback p₁ p₂ g₁ g₂) {k : K ⟶ X₁} (hk : IsZKernel Z k g₁)
    (hZg₂ : IsIso ((zeroFunctor Z).map g₂))
    {m : K ⟶ P} (hm₁ : m ≫ p₁ = k)
    (hm₂ : m ≫ p₂ = (hk.zeroLift ≫ inv ((zeroFunctor Z).map g₂)) ≫ (zeroCounit Z).app X₂) :
    IsZKernel Z m p₂ := by
  let χ : K ⟶ (zeroFunctor Z).obj X₂ := hk.zeroLift ≫ inv ((zeroFunctor Z).map g₂)
  have hRect : IsPullback χ k ((zeroCounit Z).app X₂ ≫ g₂) g₁ := by
    refine hk.isPullback.flip.of_iso (Iso.refl K) (asIso ((zeroFunctor Z).map g₂)).symm
      (Iso.refl X₁) (Iso.refl Y) (by simp [χ]) (by simp) ?_ (by simp)
    simp [zeroCounit_naturality Z g₂]
  rw [← hm₁] at hRect
  exact isZKernel_of_isPullback (IsPullback.of_bot hRect hm₂.symm hp.flip).flip

/-- Auxiliary `2 × 3` regular-epimorphism lemma: given a commutative diagram with short `Z`-exact
middle and bottom rows and short `Z`-exact middle and right columns, if `Z(B') ≅ Z(B'') ≅ Z(A'')`
and the bottom-left vertical morphism `u` is a regular epimorphism, then the top horizontal morphism
`f` is a regular epimorphism. -/
theorem isRegularEpi_top_of_isShortZExact [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {A B K' A' B' K'' A'' B'' : C}
    {f : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'}
    {k' : K' ⟶ A'} {f' : A' ⟶ B'} {u : K' ⟶ K''} {a' : A' ⟶ A''} {b' : B' ⟶ B''}
    {k'' : K'' ⟶ A''} {f'' : A'' ⟶ B''}
    (hf : f ≫ b = a ≫ f') (hu : u ≫ k'' = k' ≫ a') (hf' : f' ≫ b' = a' ≫ f'')
    (hCol₁ : IsShortZExact Z a a') (hCol₂ : IsShortZExact Z b b')
    (hRow₂ : IsShortZExact Z k' f') (hRow₃ : IsShortZExact Z k'' f'')
    (hZ₁ : Nonempty ((zeroFunctor Z).obj B' ≅ (zeroFunctor Z).obj B''))
    (hZ₂ : Nonempty ((zeroFunctor Z).obj B'' ≅ (zeroFunctor Z).obj A''))
    [IsRegularEpi u] : IsRegularEpi f := by
  have := hRow₃.isRegularEpi
  have := hCol₂.isRegularEpi
  let πA'' := pullback.fst f'' b'
  let πB' := pullback.snd f'' b'
  let d : A' ⟶ pullback f'' b' := pullback.lift a' f' hf'.symm
  have hZb' : IsIso ((zeroFunctor Z).map b') := isIso_zeroFunctor_map_of_iso Z b' hZ₁
  have hZf'' : IsIso ((zeroFunctor Z).map f'') :=
    isIso_zeroFunctor_map_of_iso Z f'' ⟨hZ₂.some.symm⟩
  let α' : K'' ⟶ (zeroFunctor Z).obj B' :=
    hRow₃.isZKernel.zeroLift ≫ inv ((zeroFunctor Z).map b')
  have hm₁_cond : k'' ≫ f'' = (α' ≫ (zeroCounit Z).app B') ≫ b' := by
    calc
      k'' ≫ f'' = hRow₃.isZKernel.zeroLift ≫ (zeroCounit Z).app B'' :=
        hRow₃.isZKernel.zeroLift_comp_zeroCounit.symm
      _ = (α' ≫ (zeroFunctor Z).map b') ≫ (zeroCounit Z).app B'' := by
        simp [α', Category.assoc]
      _ = α' ≫ (zeroCounit Z).app B' ≫ b' := by
        rw [Category.assoc, zeroCounit_naturality Z b']
      _ = (α' ≫ (zeroCounit Z).app B') ≫ b' := (Category.assoc _ _ _).symm
  let m₁ : K'' ⟶ pullback f'' b' :=
    pullback.lift k'' (α' ≫ (zeroCounit Z).app B') hm₁_cond
  have hm₁_ker : IsZKernel Z m₁ πB' :=
    isZKernel_pullbackLift (IsPullback.of_hasPullback f'' b') hRow₃.isZKernel hZb'
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hDiag1_bot : IsShortZExact Z m₁ πB' := ⟨hm₁_ker, inferInstance⟩
  have hu_α' : u ≫ α' = hRow₂.isZKernel.zeroLift := by
    rw [← cancel_mono ((zeroFunctor Z).map b' ≫ (zeroCounit Z).app B'')]
    calc
      (u ≫ α') ≫ (zeroFunctor Z).map b' ≫ (zeroCounit Z).app B''
          = u ≫ (α' ≫ (zeroFunctor Z).map b') ≫ (zeroCounit Z).app B'' := by
            simp only [Category.assoc]
      _ = u ≫ hRow₃.isZKernel.zeroLift ≫ (zeroCounit Z).app B'' := by
            simp [α', Category.assoc]
      _ = u ≫ k'' ≫ f'' := by rw [hRow₃.isZKernel.zeroLift_comp_zeroCounit]
      _ = k' ≫ a' ≫ f'' := by rw [← Category.assoc, hu, Category.assoc]
      _ = (k' ≫ f') ≫ b' := by rw [← hf', Category.assoc]
      _ = (hRow₂.isZKernel.zeroLift ≫ (zeroCounit Z).app B') ≫ b' := by
        rw [hRow₂.isZKernel.zeroLift_comp_zeroCounit]
      _ = hRow₂.isZKernel.zeroLift ≫ (zeroFunctor Z).map b' ≫ (zeroCounit Z).app B'' := by
        rw [Category.assoc, zeroCounit_naturality Z b']
  have hm₁_comm : u ≫ m₁ = k' ≫ d := by
    refine pullback.hom_ext ?_ ?_
    · simp [m₁, d, hu]
    · calc
        (u ≫ m₁) ≫ pullback.snd f'' b'
            = u ≫ α' ≫ (zeroCounit Z).app B' := by simp [m₁]
        _ = (u ≫ α') ≫ (zeroCounit Z).app B' := (Category.assoc _ _ _).symm
        _ = hRow₂.isZKernel.zeroLift ≫ (zeroCounit Z).app B' := by rw [hu_α']
        _ = k' ≫ f' := hRow₂.isZKernel.zeroLift_comp_zeroCounit
        _ = (k' ≫ d) ≫ pullback.snd f'' b' := by simp [d]
  have hd_reg : IsRegularEpi d :=
    isRegularEpi_mid_of_isShortZExact hB hRow₂ hDiag1_bot (b := 𝟙 B') hm₁_comm (by simp [d, πB'])
  let β' : B ⟶ (zeroFunctor Z).obj A'' :=
    hCol₂.isZKernel.zeroLift ≫ inv ((zeroFunctor Z).map f'')
  have hm₂_cond : (β' ≫ (zeroCounit Z).app A'') ≫ f'' = b ≫ b' := by
    calc
      (β' ≫ (zeroCounit Z).app A'') ≫ f''
          = β' ≫ (zeroFunctor Z).map f'' ≫ (zeroCounit Z).app B'' := by
            rw [Category.assoc, zeroCounit_naturality Z f'']
      _ = (β' ≫ (zeroFunctor Z).map f'') ≫ (zeroCounit Z).app B'' := (Category.assoc _ _ _).symm
      _ = hCol₂.isZKernel.zeroLift ≫ (zeroCounit Z).app B'' := by simp [β', Category.assoc]
      _ = b ≫ b' := hCol₂.isZKernel.zeroLift_comp_zeroCounit
  let m₂ : B ⟶ pullback f'' b' :=
    pullback.lift (β' ≫ (zeroCounit Z).app A'') b hm₂_cond
  have hm₂_ker : IsZKernel Z m₂ πA'' :=
    isZKernel_pullbackLift (IsPullback.of_hasPullback f'' b').flip hCol₂.isZKernel hZf''
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have hf_β' : f ≫ β' = hCol₁.isZKernel.zeroLift := by
    rw [← cancel_mono ((zeroFunctor Z).map f'' ≫ (zeroCounit Z).app B'')]
    calc
      (f ≫ β') ≫ (zeroFunctor Z).map f'' ≫ (zeroCounit Z).app B''
          = f ≫ (β' ≫ (zeroFunctor Z).map f'') ≫ (zeroCounit Z).app B'' := by
            simp only [Category.assoc]
      _ = f ≫ hCol₂.isZKernel.zeroLift ≫ (zeroCounit Z).app B'' := by
            simp [β', Category.assoc]
      _ = f ≫ b ≫ b' := by rw [hCol₂.isZKernel.zeroLift_comp_zeroCounit]
      _ = a ≫ f' ≫ b' := by rw [← Category.assoc, hf, Category.assoc]
      _ = (a ≫ a') ≫ f'' := by rw [hf', Category.assoc]
      _ = (hCol₁.isZKernel.zeroLift ≫ (zeroCounit Z).app A'') ≫ f'' := by
        rw [hCol₁.isZKernel.zeroLift_comp_zeroCounit]
      _ = hCol₁.isZKernel.zeroLift ≫ (zeroFunctor Z).map f'' ≫ (zeroCounit Z).app B'' := by
        rw [Category.assoc, zeroCounit_naturality Z f'']
  have hm₂_comm : f ≫ m₂ = a ≫ d := by
    refine pullback.hom_ext ?_ ?_
    · calc
        (f ≫ m₂) ≫ pullback.fst f'' b'
            = f ≫ β' ≫ (zeroCounit Z).app A'' := by simp [m₂]
        _ = (f ≫ β') ≫ (zeroCounit Z).app A'' := (Category.assoc _ _ _).symm
        _ = hCol₁.isZKernel.zeroLift ≫ (zeroCounit Z).app A'' := by rw [hf_β']
        _ = a ≫ a' := hCol₁.isZKernel.zeroLift_comp_zeroCounit
        _ = (a ≫ d) ≫ pullback.fst f'' b' := by simp [d]
    · simp [m₂, d, hf]
  have hpb : IsPullback a f d m₂ :=
    isPullback_of_mono_right_of_isZKernel hCol₁.isZKernel hm₂_ker (b := 𝟙 A'') hm₂_comm
      (by simp [d, πA''])
  have hreg_m₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb
    ((MorphismProperty.regularEpi_iff d).mpr hd_reg)
  exact (MorphismProperty.regularEpi_iff f).mp hreg_m₂

/-- Lower Nine Lemma: in a commutative `3 × 3` diagram with short `Z`-exact columns satisfying
`Z(B) ≅ Z(B') ≅ Z(B'') ≅ Z(A'')`, if the top and middle rows are short `Z`-exact, then the bottom
row is short `Z`-exact. -/
theorem nine_lemma_lower [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K K' K'' A A' A'' B B' B'' : C}
    {u : K ⟶ K'} {u' : K' ⟶ K''} {k : K ⟶ A} {k' : K' ⟶ A'} {k'' : K'' ⟶ A''}
    {a : A ⟶ A'} {a' : A' ⟶ A''} {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    {b : B ⟶ B'} {b' : B' ⟶ B''}
    (huk : u ≫ k' = k ≫ a) (huk' : u' ≫ k'' = k' ≫ a')
    (hfa : a ≫ f' = f ≫ b) (hfa' : a' ≫ f'' = f' ≫ b')
    (hCol₁ : IsShortZExact Z k f) (hCol₂ : IsShortZExact Z k' f') (hCol₃ : IsShortZExact Z k'' f'')
    (hZ₀ : Nonempty ((zeroFunctor Z).obj B ≅ (zeroFunctor Z).obj B'))
    (hZ₁ : Nonempty ((zeroFunctor Z).obj B' ≅ (zeroFunctor Z).obj B''))
    (hZ₂ : Nonempty ((zeroFunctor Z).obj B'' ≅ (zeroFunctor Z).obj A''))
    (hRow₁ : IsShortZExact Z u u') (hRow₂ : IsShortZExact Z a a') :
    IsShortZExact Z b b' := by
  have := hCol₁.isRegularEpi
  have := hRow₁.isRegularEpi
  have := hRow₂.isRegularEpi
  have := hCol₃.isRegularEpi
  have := hCol₃.mono
  have hcomp_reg : IsRegularEpi (f' ≫ b') := by
    rw [← hfa']
    exact isRegularEpi_comp a' f''
  have hb'_reg : IsRegularEpi b' := isRegularEpi_of_comp f' b'
  have : IsIso ((zeroFunctor Z).map k'') := isIso_zeroFunctor_map_of_mono Z k''
  have hZK'' : Nonempty ((zeroFunctor Z).obj K'' ≅ (zeroFunctor Z).obj A'') :=
    ⟨asIso ((zeroFunctor Z).map k'')⟩
  have hpb_topLeft : IsPullback u k k' a :=
    (isPullback_iff_mono_right_of_isShortZExact hB hRow₁ hRow₂.isZKernel huk.symm huk'.symm
      hZK'').mpr hCol₃.mono
  have hb_mono : Mono b :=
    (isPullback_iff_mono_right_of_isShortZExact hB hCol₁ hCol₂.isZKernel huk hfa hZ₀).mp
      hpb_topLeft.flip
  let hb' : IsZKernel Z (zKernel Z b') b' := isZKernel_zKernel Z b'
  let h : zKernelObj Z b' ⟶ B' := zKernel Z b'
  have ha_fac : FactorsThrough Z ((a ≫ f') ≫ b') := by
    rw [Category.assoc, ← hfa', ← Category.assoc]
    exact hRow₂.isZKernel.factorsThrough.comp_right f''
  let g : A ⟶ zKernelObj Z b' := hb'.lift (a ≫ f') ha_fac
  have hg_comm : g ≫ h = a ≫ f' := hb'.lift_comp (a ≫ f') ha_fac
  have hfbb'_fac : FactorsThrough Z (f ≫ (b ≫ b')) := by
    rw [← Category.assoc, ← hfa]
    exact ha_fac
  have hbb'_fac : FactorsThrough Z (b ≫ b') :=
    factorsThrough_of_strongEpi_comp Z f (b ≫ b') hfbb'_fac
  let l : B ⟶ zKernelObj Z b' := hb'.lift b hbb'_fac
  have hl_comm : l ≫ h = b := hb'.lift_comp b hbb'_fac
  have hfl : f ≫ l = g := by
    have := hb'.mono
    rw [← cancel_mono h, Category.assoc, hl_comm, hg_comm, hfa]
  have hRightCol : IsShortZExact Z h b' := ⟨hb', hb'_reg⟩
  have hg_reg : IsRegularEpi g :=
    isRegularEpi_top_of_isShortZExact hB hg_comm huk' hfa'.symm hRow₂ hRightCol hCol₂ hCol₃ hZ₁ hZ₂
  have hl_reg : IsRegularEpi l := by
    have : IsRegularEpi (f ≫ l) := by rwa [hfl]
    exact isRegularEpi_of_comp f l
  have hl_mono : Mono l := mono_of_mono_fac hl_comm
  have hl_iso : IsIso l := isIso_of_mono_of_strongEpi l
  have hb_ker : IsZKernel Z b b' := by
    rw [← hl_comm]
    exact hb'.of_iso_dom (asIso l)
  exact ⟨hb_ker, hb'_reg⟩

/-- Upper Nine Lemma: in a commutative `3 × 3` diagram with short `Z`-exact columns satisfying
`Z(B') ≅ Z(B'') ≅ Z(A'')`, if the middle and bottom rows are short `Z`-exact, then the top row is
short `Z`-exact. -/
theorem nine_lemma_upper [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K K' K'' A A' A'' B B' B'' : C}
    {u : K ⟶ K'} {u' : K' ⟶ K''} {k : K ⟶ A} {k' : K' ⟶ A'} {k'' : K'' ⟶ A''}
    {a : A ⟶ A'} {a' : A' ⟶ A''} {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    {b : B ⟶ B'} {b' : B' ⟶ B''}
    (huk : u ≫ k' = k ≫ a) (huk' : u' ≫ k'' = k' ≫ a')
    (hfa : a ≫ f' = f ≫ b) (hfa' : a' ≫ f'' = f' ≫ b')
    (hCol₁ : IsShortZExact Z k f) (hCol₂ : IsShortZExact Z k' f') (hCol₃ : IsShortZExact Z k'' f'')
    (hZ₁ : Nonempty ((zeroFunctor Z).obj B' ≅ (zeroFunctor Z).obj B''))
    (hZ₂ : Nonempty ((zeroFunctor Z).obj B'' ≅ (zeroFunctor Z).obj A''))
    (hRow₂ : IsShortZExact Z a a') (hRow₃ : IsShortZExact Z b b') :
    IsShortZExact Z u u' := by
  have := hCol₁.isRegularEpi
  have := hRow₃.mono
  have := hCol₃.mono
  have hpb_topLeft : IsPullback k u a k' :=
    isPullback_of_mono_right_of_isZKernel hCol₁.isZKernel hCol₂.isZKernel huk hfa
  have : IsIso ((zeroFunctor Z).map k'') := isIso_zeroFunctor_map_of_mono Z k''
  let α : A ⟶ (zeroFunctor Z).obj A'' := hRow₂.isZKernel.zeroLift
  let κ : K ⟶ (zeroFunctor Z).obj K'' := (k ≫ α) ≫ inv ((zeroFunctor Z).map k'')
  have hPaste1 : IsPullback u (k ≫ α) (k' ≫ a') ((zeroCounit Z).app A'') :=
    hpb_topLeft.flip.paste_vert hRow₂.isZKernel.isPullback
  have hPaste2 : IsPullback u (κ ≫ (zeroFunctor Z).map k'') (u' ≫ k'')
      ((zeroCounit Z).app A'') := by
    simpa [κ, huk'] using hPaste1
  have hRightFace : IsPullback ((zeroCounit Z).app K'') ((zeroFunctor Z).map k'') k''
      ((zeroCounit Z).app A'') :=
    IsPullback.of_vert_isIso_mono ⟨(zeroCounit_naturality Z k'').symm⟩
  have hκ_comm : u ≫ u' = κ ≫ (zeroCounit Z).app K'' := by
    rw [← cancel_mono k'']
    calc
      (u ≫ u') ≫ k'' = u ≫ k' ≫ a' := by rw [Category.assoc, huk']
      _ = k ≫ a ≫ a' := by rw [← Category.assoc, huk, Category.assoc]
      _ = k ≫ α ≫ (zeroCounit Z).app A'' := by
        rw [hRow₂.isZKernel.zeroLift_comp_zeroCounit]
      _ = (κ ≫ (zeroFunctor Z).map k'') ≫ (zeroCounit Z).app A'' := by
        simp [κ, Category.assoc]
      _ = κ ≫ (zeroFunctor Z).map k'' ≫ (zeroCounit Z).app A'' := Category.assoc _ _ _
      _ = κ ≫ (zeroCounit Z).app K'' ≫ k'' := by rw [zeroCounit_naturality Z k'']
      _ = (κ ≫ (zeroCounit Z).app K'') ≫ k'' := (Category.assoc _ _ _).symm
  have hu_ker : IsZKernel Z u u' :=
    isZKernel_of_isPullback (IsPullback.of_bot hPaste2 hκ_comm hRightFace)
  have hu'_reg : IsRegularEpi u' :=
    isRegularEpi_top_of_isShortZExact hB huk' hfa.symm hfa' hCol₂ hCol₃ hRow₂ hRow₃
      ⟨hZ₂.some.symm⟩ ⟨hZ₁.some.symm⟩
  exact ⟨hu_ker, hu'_reg⟩

/-- Middle Nine Lemma: in a commutative `3 × 3` diagram with short `Z`-exact columns satisfying
`Z(B') ≅ Z(B'') ≅ Z(A'')`, if `a ≫ a'` factors through `Z` and the top and bottom rows are
short `Z`-exact, then the middle row is short `Z`-exact. -/
theorem nine_lemma_middle [Regular C] (hB : IsBournProtomodular C)
    {Z : ObjectProperty C} [IsZeroSubcategory Z]
    {K K' K'' A A' A'' B B' B'' : C}
    {u : K ⟶ K'} {u' : K' ⟶ K''} {k : K ⟶ A} {k' : K' ⟶ A'} {k'' : K'' ⟶ A''}
    {a : A ⟶ A'} {a' : A' ⟶ A''} {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}
    {b : B ⟶ B'} {b' : B' ⟶ B''}
    (huk : u ≫ k' = k ≫ a) (huk' : u' ≫ k'' = k' ≫ a')
    (hfa : a ≫ f' = f ≫ b) (hfa' : a' ≫ f'' = f' ≫ b')
    (hCol₁ : IsShortZExact Z k f) (hCol₂ : IsShortZExact Z k' f') (hCol₃ : IsShortZExact Z k'' f'')
    (hZ₁ : Nonempty ((zeroFunctor Z).obj B' ≅ (zeroFunctor Z).obj B''))
    (hZ₂ : Nonempty ((zeroFunctor Z).obj B'' ≅ (zeroFunctor Z).obj A''))
    (ha : FactorsThrough Z (a ≫ a'))
    (hRow₁ : IsShortZExact Z u u') (hRow₃ : IsShortZExact Z b b') :
    IsShortZExact Z a a' := by
  have := hRow₁.isRegularEpi
  have := hRow₃.isRegularEpi
  have := hRow₃.mono
  have ha'_reg : IsRegularEpi a' :=
    isRegularEpi_mid_of_isShortZExact hB hCol₂ hCol₃ huk' hfa'
  let hn' : IsZKernel Z (zKernel Z a') a' := isZKernel_zKernel Z a'
  let n' : zKernelObj Z a' ⟶ A' := zKernel Z a'
  have hColMid : IsShortZExact Z n' a' := ⟨hn', ha'_reg⟩
  let φ : A ⟶ zKernelObj Z a' := hn'.lift a ha
  have hφ_fac : φ ≫ n' = a := hn'.lift_comp a ha
  have hn'_fac : FactorsThrough Z ((n' ≫ f') ≫ b') := by
    rw [Category.assoc, ← hfa', ← Category.assoc]
    exact hn'.factorsThrough.comp_right f''
  let j : zKernelObj Z a' ⟶ B := hRow₃.isZKernel.lift (n' ≫ f') hn'_fac
  have hj_fac : j ≫ b = n' ≫ f' := hRow₃.isZKernel.lift_comp (n' ≫ f') hn'_fac
  have hφj : φ ≫ j = f := by
    rw [← cancel_mono b, Category.assoc, hj_fac, ← Category.assoc, hφ_fac, hfa]
  have hTopNew : IsShortZExact Z (k ≫ φ) j :=
    nine_lemma_upper hB (by rw [Category.assoc, hφ_fac, huk]) hj_fac huk'.symm hfa'.symm
      hRow₁ hColMid hRow₃ ⟨hZ₂.some.symm⟩ ⟨hZ₁.some.symm⟩ hCol₂ hCol₃
  have hφ_iso : IsIso φ :=
    isIso_mid_of_isShortZExact hB hCol₁ hTopNew (u := 𝟙 K) (b := 𝟙 B)
      (Category.id_comp _) (by rw [hφj, Category.comp_id])
  have ha_ker : IsZKernel Z a a' := by
    rw [← hφ_fac]
    exact hn'.of_iso_dom (asIso φ)
  exact ⟨ha_ker, ha'_reg⟩

end AuxiliaryAndNineLemma

section Witnesses

/-- Non-abelian positive non-vacuity witness: the regular Bourn-protomodular category `GrpCat.{0}`
with its canonical zero subcategory `regularQuotientsOfInitial GrpCat.{0}` admits a nontrivial short
`Z`-exact sequence `S₃ ⟶ S₃ × S₃ ⟶ S₃` whose morphisms are not isomorphisms. -/
lemma exists_nontrivial_isShortZExact_grp :
    ∃ (Z : ObjectProperty GrpCat.{0}) (_ : IsZeroSubcategory Z)
      (K A B : GrpCat.{0}) (_ : Nontrivial K) (_ : Nontrivial A) (_ : Nontrivial B)
      (k : K ⟶ A) (f : A ⟶ B),
      Regular GrpCat.{0} ∧ IsBournProtomodular GrpCat.{0} ∧
        ¬ IsIso k ∧ ¬ IsIso f ∧ IsShortZExact Z k f := by
  have : Regular GrpCat.{0} := GrpCat.regular
  have hZ : IsZeroSubcategory (regularQuotientsOfInitial GrpCat.{0}) :=
    isZeroSubcategory_regularQuotientsOfInitial
  let G := Equiv.Perm (Fin 3)
  have hswap : (Equiv.swap (0 : Fin 3) 1 : G) ≠ 1 := by decide
  have hntG : Nontrivial G := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let K : GrpCat.{0} := GrpCat.of G
  let A : GrpCat.{0} := GrpCat.of (G × G)
  let B : GrpCat.{0} := GrpCat.of G
  let k : K ⟶ A := GrpCat.ofHom (MonoidHom.inl G G)
  let f : A ⟶ B := GrpCat.ofHom (MonoidHom.snd G G)
  have hf_reg : IsRegularEpi f :=
    (GrpCat.isRegularEpi_iff_surjective f).mpr fun y ↦ ⟨(1, y), rfl⟩
  have hk_not_iso : ¬ IsIso k := fun _ ↦ by
    have hsurj : Function.Surjective k := (ConcreteCategory.bijective_of_isIso k).2
    obtain ⟨x, hx⟩ := hsurj (1, Equiv.swap 0 1)
    exact hswap (congr_arg (_root_.Prod.snd : G × G → G) hx).symm
  have hf_not_iso : ¬ IsIso f := fun _ ↦ by
    have hinj : Function.Injective f := (ConcreteCategory.bijective_of_isIso f).1
    have hx : ((Equiv.swap (0 : Fin 3) 1, (1 : G)) : G × G) = (1, 1) := hinj rfl
    exact hswap (congr_arg (_root_.Prod.fst : G × G → G) hx)
  have hk_mono : Mono k :=
    (GrpCat.mono_iff_injective k).mpr fun _ _ h ↦ congr_arg (_root_.Prod.fst : G × G → G) h
  have hI_mem : regularQuotientsOfInitial GrpCat.{0} (⊥_ GrpCat.{0}) := by
    rw [regularQuotientsOfInitial_iff, initial.hom_ext (initial.to (⊥_ GrpCat.{0})) (𝟙 _)]
    infer_instance
  have hkf_fac : FactorsThrough (regularQuotientsOfInitial GrpCat.{0}) (k ≫ f) :=
    ⟨⊥_ GrpCat.{0}, hI_mem, 0, 0, GrpCat.hom_ext (MonoidHom.ext fun _ ↦ rfl)⟩
  have hk_ker : IsZKernel (regularQuotientsOfInitial GrpCat.{0}) k f := by
    refine (isZKernel_iff _ k f).mpr ⟨hkf_fac, fun E e he ↦ ?_⟩
    obtain ⟨z, hz, a, b, hab⟩ := (factorsThrough_iff _ (e ≫ f)).mp he
    rw [regularQuotientsOfInitial_iff] at hz
    have hsurj_z : Function.Surjective (initial.to z) :=
      (GrpCat.isRegularEpi_iff_surjective (initial.to z)).mp hz
    have he_snd : ∀ x : E, (e x).2 = 1 := fun x ↦ by
      obtain ⟨t, ht⟩ := hsurj_z (a x)
      have ht1 : t = 1 := by
        simpa using ConcreteCategory.congr_hom (initial.hom_ext (𝟙 (⊥_ GrpCat.{0})) 0) t
      have ha1 : a x = 1 := by
        rw [← ht, ht1]
        exact map_one (initial.to z).hom
      have hcomp := ConcreteCategory.congr_hom hab x
      change b (a x) = (e x).2 at hcomp
      rw [← hcomp, ha1]
      exact map_one b.hom
    refine ⟨GrpCat.ofHom ((MonoidHom.fst G G).comp e.hom), ?_, fun ψ hψ ↦ ?_⟩
    · exact GrpCat.hom_ext (MonoidHom.ext fun x ↦ _root_.Prod.ext rfl (he_snd x).symm)
    · rw [← cancel_mono k, hψ]
      exact GrpCat.hom_ext (MonoidHom.ext fun x ↦ _root_.Prod.ext rfl (he_snd x))
  exact ⟨regularQuotientsOfInitial GrpCat.{0}, hZ, K, A, B, hntG, inferInstance, hntG,
    k, f, GrpCat.regular, GrpCat.isBournProtomodular, hk_not_iso, hf_not_iso, ⟨hk_ker, hf_reg⟩⟩

end Witnesses

end Papers.arxiv_2405_11038
