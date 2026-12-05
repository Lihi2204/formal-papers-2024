module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2405_11038.HomologicalLemmas
public import Papers.arxiv_2405_11038.VarietiesAndRings

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Pointed/Quasi-Pointed Comparisons and Counterexamples (`arXiv:2405.11038`, Sections 3–5)

This module formalizes the pointed and quasi-pointed comparisons and all concrete examples and
counterexamples in Sections 3, 4, and 5 of Andrea Cappelletti and Andrea Montoli, *Homological
lemmas in a non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`):

1. **Pointed and quasi-pointed regular categories**: when the unique morphism `0 ⟶ 1` is a
   monomorphism (and in particular when `C` is pointed), every regular quotient of `0` is initial,
   the ideal `FactorsThrough (regularQuotientsOfInitial C)` reduces to morphisms factoring through
   `0` (or zero morphisms in the pointed case), `IsShortZExact` coincides with `IsShortExact`, and
   in the presence of Bourn protomodularity every regular epimorphism is the `Z`-cokernel of its
   `Z`-kernel.
2. **Counterexamples in `RingCat.{0}`**: non-existence of `Z`-cokernels for `𝟙 (ℤ × ℤ)`, a regular
   epimorphism `π₁ : ℤ × ℤ ⟶ ℤ` that is short `Z`-exact with `Z`-kernel `𝟙 (ℤ × ℤ)` yet is not a
   `Z`-cokernel of any morphism, a pullback square `ℤ ⟶ ZMod 2` along equalities with
   non-isomorphic `Z`-kernels, morphisms `p_n : ℤ ⟶ ZMod n` (`n ≠ 0`) with `Z`-kernel `𝟙 ℤ` that
   are not monomorphisms, sharpness of `Z(B) ≅ Z(B')` via `ℤ ⟶ PUnit`, and non-closure of
   `regularQuotientsOfInitial RingCat.{0}` under squares.
3. **Non-pointed Nine Lemma witness in `RingCat.{0}`**: a genuine non-pointed `3 × 3` diagram of
   nontrivial rings outside `regularQuotientsOfInitial RingCat.{0}` whose 12 morphisms are
   non-isomorphisms and which simultaneously witnesses `nine_lemma_lower`, `nine_lemma_upper`, and
   `nine_lemma_middle`.

## Main declarations

- Under `Papers.arxiv_2405_11038`:
  `isIso_initial_to_of_mem_regularQuotientsOfInitial`,
  `mem_regularQuotientsOfInitial_iff_isIso_initial_to`,
  `mem_regularQuotientsOfInitial_iff_nonempty_isInitial`,
  `factorsThrough_regularQuotientsOfInitial_iff_factorsThrough_initial`:
  collapse of `regularQuotientsOfInitial C` to initial objects in quasi-pointed categories.
- `Papers.arxiv_2405_11038.IsShortZExact.isZCokernel_of_mono_initial_to_terminal`,
  `Papers.arxiv_2405_11038.isZCokernel_zKernel_of_isRegularEpi_of_mono_initial_to_terminal`:
  every short `Z`-exact sequence (and regular epimorphism) in a quasi-pointed regular
  Bourn-protomodular category yields a `Z`-cokernel.
- `Papers.arxiv_2405_11038.mem_regularQuotientsOfInitial_iff_isZero`,
  `Papers.arxiv_2405_11038.factorsThrough_regularQuotientsOfInitial_iff_eq_zero`,
  `Papers.arxiv_2405_11038.isZKernel_regularQuotientsOfInitial_iff`,
  `Papers.arxiv_2405_11038.isZCokernel_regularQuotientsOfInitial_iff`,
  `Papers.arxiv_2405_11038.isShortZExact_regularQuotientsOfInitial_iff_isShortExact`,
  `Papers.arxiv_2405_11038.IsShortZExact.isZCokernel_of_hasZeroObject`,
  `Papers.arxiv_2405_11038.isZCokernel_zKernel_of_isRegularEpi_of_hasZeroObject`:
  pointed specialization recovering classical kernels, cokernels, and `IsShortExact`.
- `Papers.arxiv_2405_11038.not_exists_isZCokernel_id_int_prod`,
  `Papers.arxiv_2405_11038.isRegularEpi_fst_int_prod`,
  `Papers.arxiv_2405_11038.isShortZExact_id_fst_int_prod`,
  `Papers.arxiv_2405_11038.not_exists_isZCokernel_fst_int_prod`,
  `Papers.arxiv_2405_11038.exists_pullback_nonIso_zKernels_ring`,
  `Papers.arxiv_2405_11038.exists_commSq_iso_zKernels_not_isPullback_ring`,
  `Papers.arxiv_2405_11038.isZKernel_id_int_to_zmod`,
  `Papers.arxiv_2405_11038.isZKernel_zeroCounit_int_to_zmod`,
  `Papers.arxiv_2405_11038.not_mono_int_to_zmod`,
  `Papers.arxiv_2405_11038.exists_isPullback_not_mono_without_zeroPart_iso_ring`,
  `Papers.arxiv_2405_11038.not_mem_regularQuotientsOfInitial_int_prod`,
  `Papers.arxiv_2405_11038.not_mem_regularQuotientsOfInitial_pi_int`:
  all counterexamples in `_root_.RingCat.{0}` (including the erratum counterexample to Section 4,
  third Proposition).
- `Papers.arxiv_2405_11038.exists_nontrivial_nine_lemma_ring`:
  concrete non-pointed intended-domain witness for the Nine Lemma in `_root_.RingCat.{0}`.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 3 (lines 209–210): pointed and quasi-pointed regular categories.
- Section 4 (lines 251–258): non-existence of `Z`-cokernel for `1_{ℤ × ℤ}`.
- Section 4 (lines 260–261) & Section 5 (line 320): regular epimorphism `π₁ : ℤ × ℤ ⟶ ℤ` is
  short `Z`-exact but not a `Z`-cokernel.
- Section 4 (lines 262–265): pullback square `ℤ ⟶ ℤ/2` with non-isomorphic `Z`-kernels.
- Section 4 (lines 287–292): counterexample (`exists_commSq_iso_zKernels_not_isPullback_ring`)
  showing abstract isomorphism of `Z`-kernel objects does not force a pullback square.
- Section 4 (lines 302–303): `p_n : ℤ ⟶ ℤ/n` with `Z`-kernel `1_ℤ` is not a monomorphism.
- Section 5 (lines 371–375): sharpness of `Z(B) ≅ Z(B')` via `ℤ ⟶ 1`.
- Section 5 (lines 519–521): in pointed and quasi-pointed regular protomodular categories, every
  regular epimorphism is the `Z`-cokernel of its `Z`-kernel.
- Section 5 (lines 524–527): `ℤ × ℤ ∉ Z` in `mathbf{Ring}`.

## Formalization Notes

Includes `exists_commSq_iso_zKernels_not_isPullback_ring` witnessing the erratum in Section 4,
third Proposition (lines 287–292); see `README.md#formalization-notes`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2405_11038

open scoped _root_.Papers.arxiv_2405_11038.RingCat

universe u v

/-! ### 1. Pointed and Quasi-Pointed Regular Categories -/

section QuasiPointed

variable {C : Type u} [Category.{v} C]

private lemma subsingleton_hom_initial [HasInitial C] [HasTerminal C]
    [Mono (initial.to (⊤_ C))] (X : C) : Subsingleton (X ⟶ ⊥_ C) :=
  ⟨fun _ _ ↦ (cancel_mono (initial.to (⊤_ C))).1 (terminal.hom_ext _ _)⟩

/-- In a quasi-pointed category (one where `initial.to (⊤_ C)` is a monomorphism), every object
in `regularQuotientsOfInitial C` has an isomorphism `initial.to Z : ⊥_ C ≅ Z`. -/
theorem isIso_initial_to_of_mem_regularQuotientsOfInitial [HasInitial C] [HasTerminal C]
    [Mono (initial.to (⊤_ C))] {Z : C} (hZ : regularQuotientsOfInitial C Z) :
    IsIso (initial.to Z) := by
  rw [regularQuotientsOfInitial_iff] at hZ
  have hFac : initial.to Z ≫ terminal.from Z = initial.to (⊤_ C) := initial.hom_ext _ _
  have hMono : Mono (initial.to Z) := mono_of_mono_fac hFac
  exact isIso_of_mono_of_strongEpi (initial.to Z)

/-- In a quasi-pointed category, `Z` is a regular quotient of the initial object if and only if
`initial.to Z` is an isomorphism. -/
theorem mem_regularQuotientsOfInitial_iff_isIso_initial_to [HasInitial C] [HasTerminal C]
    [Mono (initial.to (⊤_ C))] (Z : C) :
    regularQuotientsOfInitial C Z ↔ IsIso (initial.to Z) := by
  refine ⟨isIso_initial_to_of_mem_regularQuotientsOfInitial, fun _ ↦ ?_⟩
  rw [regularQuotientsOfInitial_iff]
  infer_instance

/-- In a quasi-pointed category, `Z` is a regular quotient of the initial object if and only if
`Z` is initial. -/
theorem mem_regularQuotientsOfInitial_iff_nonempty_isInitial [HasInitial C] [HasTerminal C]
    [Mono (initial.to (⊤_ C))] (Z : C) :
    regularQuotientsOfInitial C Z ↔ Nonempty (IsInitial Z) := by
  rw [mem_regularQuotientsOfInitial_iff_isIso_initial_to]
  refine ⟨fun _ ↦ ⟨initialIsInitial.ofIso (asIso (initial.to Z))⟩, fun ⟨hZ⟩ ↦ ?_⟩
  let e : ⊥_ C ≅ Z := initialIsInitial.uniqueUpToIso hZ
  have he : initial.to Z = e.hom := initial.hom_ext _ _
  rw [he]
  infer_instance

/-- In a quasi-pointed category, a morphism factors through `regularQuotientsOfInitial C` if and
only if it factors through the initial object `⊥_ C`. -/
theorem factorsThrough_regularQuotientsOfInitial_iff_factorsThrough_initial [HasInitial C]
    [HasTerminal C] [Mono (initial.to (⊤_ C))] {A B : C} (f : A ⟶ B) :
    FactorsThrough (regularQuotientsOfInitial C) f ↔
      ∃ (a : A ⟶ ⊥_ C) (b : ⊥_ C ⟶ B), a ≫ b = f := by
  constructor
  · rintro ⟨Z, hZ, a, b, hab⟩
    have _ : IsIso (initial.to Z) := isIso_initial_to_of_mem_regularQuotientsOfInitial hZ
    refine ⟨a ≫ inv (initial.to Z), initial.to Z ≫ b, ?_⟩
    rw [Category.assoc, IsIso.inv_hom_id_assoc, hab]
  · rintro ⟨a, b, hab⟩
    have hI : regularQuotientsOfInitial C (⊥_ C) := by
      rw [mem_regularQuotientsOfInitial_iff_isIso_initial_to]
      rw [initial.hom_ext (initial.to (⊥_ C)) (𝟙 (⊥_ C))]
      infer_instance
    exact ⟨⊥_ C, hI, a, b, hab⟩

/-- In a quasi-pointed regular Bourn-protomodular category, the right-hand morphism `f` of any
short `Z`-exact sequence `(k, f)` is a `Z`-cokernel of `k`. -/
theorem IsShortZExact.isZCokernel_of_mono_initial_to_terminal [Regular C] [HasInitial C]
    [Mono (initial.to (⊤_ C))] (hB : IsBournProtomodular C) {K A B : C} {k : K ⟶ A}
    {f : A ⟶ B} (h : IsShortZExact (regularQuotientsOfInitial C) k f) :
    IsZCokernel (regularQuotientsOfInitial C) k f := by
  have hf_reg : IsRegularEpi f := h.isRegularEpi
  refine (isZCokernel_iff _ k f).mpr ⟨h.isZKernel.factorsThrough, fun D e he ↦ ?_⟩
  obtain ⟨g, d, hgd⟩ :=
    (factorsThrough_regularQuotientsOfInitial_iff_factorsThrough_initial _).mp he
  let P := pullback f f
  let p₁ : P ⟶ A := pullback.fst f f
  let p₂ : P ⟶ A := pullback.snd f f
  let Δ : A ⟶ P := pullback.lift (𝟙 A) (𝟙 A) rfl
  let Q := pullback p₁ k
  let q₁ : Q ⟶ P := pullback.fst p₁ k
  let q₂ : Q ⟶ K := pullback.snd p₁ k
  have hfac_p₂ : FactorsThrough (regularQuotientsOfInitial C) ((q₁ ≫ p₂) ≫ f) := by
    have hcomp : (q₁ ≫ p₂) ≫ f = q₂ ≫ (k ≫ f) := by
      rw [Category.assoc, ← pullback.condition (f := f) (g := f), ← Category.assoc,
        pullback.condition (f := p₁) (g := k), Category.assoc]
    rw [hcomp]
    exact h.isZKernel.factorsThrough.comp_left q₂
  let l : Q ⟶ K := h.isZKernel.lift (q₁ ≫ p₂) hfac_p₂
  have hl : l ≫ k = q₁ ≫ p₂ := h.isZKernel.lift_comp (q₁ ≫ p₂) hfac_p₂
  have hsub := subsingleton_hom_initial Q
  have hp₁₂ : q₁ ≫ (p₁ ≫ e) = q₁ ≫ (p₂ ≫ e) := calc
    q₁ ≫ (p₁ ≫ e) = (q₁ ≫ p₁) ≫ e := (Category.assoc _ _ _).symm
    _ = (q₂ ≫ k) ≫ e := by rw [pullback.condition]
    _ = q₂ ≫ (g ≫ d) := by rw [Category.assoc, hgd]
    _ = (q₂ ≫ g) ≫ d := (Category.assoc _ _ _).symm
    _ = (l ≫ g) ≫ d := by rw [Subsingleton.elim (q₂ ≫ g) (l ≫ g)]
    _ = l ≫ (k ≫ e) := by rw [Category.assoc, hgd]
    _ = (l ≫ k) ≫ e := (Category.assoc _ _ _).symm
    _ = q₁ ≫ (p₂ ≫ e) := by rw [hl, Category.assoc]
  let E := equalizer (p₁ ≫ e) (p₂ ≫ e)
  let ι : E ⟶ P := equalizer.ι (p₁ ≫ e) (p₂ ≫ e)
  let P_pt : PtCat A := ⟨P, p₁, Δ, pullback.lift_fst _ _ _⟩
  let s' : A ⟶ E := equalizer.lift Δ (by simp [Δ, p₁, p₂])
  let E_pt : PtCat A := ⟨E, ι ≫ p₁, s', by
    dsimp only [s', ι]
    rw [← Category.assoc, equalizer.lift_ι]
    exact pullback.lift_fst _ _ _⟩
  let u : E_pt ⟶ P_pt := ⟨ι, rfl, equalizer.lift_ι _ _⟩
  let q : Q ⟶ E := equalizer.lift q₁ hp₁₂
  let sec : Q ⟶ pullback (ι ≫ p₁) k :=
    pullback.lift q q₂ (by
      rw [← Category.assoc]
      dsimp only [q, ι]
      rw [equalizer.lift_ι]
      exact pullback.condition)
  let mapU : pullback (ι ≫ p₁) k ⟶ Q := ((PtCat.pullback k).map u).hom
  have hmap_fst : mapU ≫ q₁ = pullback.fst (ι ≫ p₁) k ≫ ι := by
    dsimp only [mapU]
    rw [PtCat.pullback_map_hom]
    exact pullback.lift_fst _ _ _
  have hmap_snd : mapU ≫ q₂ = pullback.snd (ι ≫ p₁) k := by
    dsimp only [mapU]
    rw [PtCat.pullback_map_hom]
    exact pullback.lift_snd _ _ _
  have hMapMono : Mono mapU := ⟨fun {W} x y hxy ↦ by
    have hfst : (x ≫ mapU) ≫ q₁ = (y ≫ mapU) ≫ q₁ := by rw [hxy]
    have hsnd : (x ≫ mapU) ≫ q₂ = (y ≫ mapU) ≫ q₂ := by rw [hxy]
    rw [Category.assoc, hmap_fst, Category.assoc, hmap_fst, ← Category.assoc, ← Category.assoc]
      at hfst
    have hfst' := (cancel_mono ι).1 hfst
    rw [Category.assoc, hmap_snd, Category.assoc, hmap_snd] at hsnd
    exact pullback.hom_ext hfst' hsnd⟩
  have hSecId : sec ≫ mapU = 𝟙 Q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hmap_fst, ← Category.assoc]
      dsimp only [sec, q, ι]
      rw [pullback.lift_fst, equalizer.lift_ι, Category.id_comp]
    · rw [Category.assoc, hmap_snd]
      dsimp only [sec]
      rw [pullback.lift_snd, Category.id_comp]
  have hSplit : IsSplitEpi mapU := IsSplitEpi.mk' ⟨sec, hSecId⟩
  have hIsoMapU : IsIso mapU := isIso_of_mono_of_isSplitEpi mapU
  have hIsoPtMapU : IsIso ((PtCat.pullback k).map u) :=
    @PtCat.isIso_of_isIso_hom _ _ _ _ _ ((PtCat.pullback k).map u) hIsoMapU
  have _ : (PtCat.pullback k).ReflectsIsomorphisms := hB k
  have hIsoU : IsIso u := isIso_of_reflects_iso u (PtCat.pullback k)
  have hIsoι : IsIso ι := inferInstanceAs (IsIso ((PtCat.forget A).map u))
  have hp_eq : p₁ ≫ e = p₂ ≫ e := (cancel_epi ι).1 (equalizer.condition (p₁ ≫ e) (p₂ ≫ e))
  let hc : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f))) :=
    (effectiveEpiStructOfRegularEpi hf_reg.getStruct).isColimitCoforkOfIsPullback
      (IsPullback.of_hasPullback f f)
  have hEpiF : Epi f := hf_reg.getStruct.epi
  refine ⟨hc.desc (Cofork.ofπ e hp_eq), hc.fac (Cofork.ofπ e hp_eq) WalkingParallelPair.one,
    fun ψ hψ ↦ (cancel_epi f).1 (hψ.trans
      (hc.fac (Cofork.ofπ e hp_eq) WalkingParallelPair.one : f ≫ _ = e).symm)⟩

/-- In a quasi-pointed regular Bourn-protomodular category, every regular epimorphism is a
`Z`-cokernel of its canonical `Z`-kernel. -/
theorem isZCokernel_zKernel_of_isRegularEpi_of_mono_initial_to_terminal [Regular C] [HasInitial C]
    [Mono (initial.to (⊤_ C))] (hB : IsBournProtomodular C) {A B : C} (f : A ⟶ B)
    [hf : IsRegularEpi f] :
    @IsZCokernel C _ (regularQuotientsOfInitial C)
      (@zKernelObj C _ (regularQuotientsOfInitial C)
        (isZeroSubcategory_regularQuotientsOfInitial (C := C)) _ A B f)
      A B
      (@zKernel C _ (regularQuotientsOfInitial C)
        (isZeroSubcategory_regularQuotientsOfInitial (C := C)) _ A B f)
      f := by
  have _ : IsZeroSubcategory (regularQuotientsOfInitial C) :=
    isZeroSubcategory_regularQuotientsOfInitial
  exact IsShortZExact.isZCokernel_of_mono_initial_to_terminal hB ⟨isZKernel_zKernel _ f, hf⟩

end QuasiPointed

section Pointed

open ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

/-- In a pointed category, an object belongs to `regularQuotientsOfInitial C` if and only if it
is a zero object. -/
theorem mem_regularQuotientsOfInitial_iff_isZero (Z : C) :
    regularQuotientsOfInitial C Z ↔ IsZero Z := by
  rw [mem_regularQuotientsOfInitial_iff_nonempty_isInitial]
  refine ⟨fun ⟨hZ⟩ ↦ (isZero_zero C).of_iso (hZ.uniqueUpToIso (HasZeroObject.zeroIsInitial)),
    fun hZ ↦ ⟨hZ.isInitial⟩⟩

variable [HasZeroMorphisms C]

/-- In a pointed category, a morphism factors through `regularQuotientsOfInitial C` if and only
if it is the zero morphism. -/
theorem factorsThrough_regularQuotientsOfInitial_iff_eq_zero {A B : C} (f : A ⟶ B) :
    FactorsThrough (regularQuotientsOfInitial C) f ↔ f = 0 := by
  constructor
  · rintro ⟨Z, hZ, a, b, hab⟩
    rw [mem_regularQuotientsOfInitial_iff_isZero] at hZ
    rw [← hab, hZ.eq_zero_of_src b, comp_zero]
  · intro hf
    refine ⟨0, (mem_regularQuotientsOfInitial_iff_isZero (0 : C)).mpr (isZero_zero C), 0, 0, ?_⟩
    simp [hf]

/-- In a pointed category, `k` is a `Z`-kernel of `f` with respect to `regularQuotientsOfInitial C`
if and only if `k` is an ordinary categorical kernel of `f`. -/
theorem isZKernel_regularQuotientsOfInitial_iff {K A B : C} (k : K ⟶ A) (f : A ⟶ B) :
    IsZKernel (regularQuotientsOfInitial C) k f ↔
      ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) := by
  rw [isZKernel_iff, factorsThrough_regularQuotientsOfInitial_iff_eq_zero]
  simp_rw [factorsThrough_regularQuotientsOfInitial_iff_eq_zero]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, ⟨KernelFork.IsLimit.ofι k w (fun {E} e he ↦ (h e he).choose)
      (fun {E} e he ↦ (h e he).choose_spec.1) (fun {E} e he m hm ↦ ?_)⟩⟩
    exact (h e he).unique hm (h e he).choose_spec.1
  · rintro ⟨w, ⟨hl⟩⟩
    refine ⟨w, fun E e he ↦ ?_⟩
    obtain ⟨l, hlfac⟩ := KernelFork.IsLimit.lift' hl e he
    exact ⟨l, hlfac, fun ψ hψ ↦ Fork.IsLimit.hom_ext hl (hψ.trans hlfac.symm)⟩

/-- In a pointed category, `q` is a `Z`-cokernel of `f` with respect to
`regularQuotientsOfInitial C` if and only if `q` is an ordinary categorical cokernel of `f`. -/
theorem isZCokernel_regularQuotientsOfInitial_iff {A B Q : C} (f : A ⟶ B) (q : B ⟶ Q) :
    IsZCokernel (regularQuotientsOfInitial C) f q ↔
      ∃ w : f ≫ q = 0, Nonempty (IsColimit (CokernelCofork.ofπ q w)) := by
  rw [isZCokernel_iff, factorsThrough_regularQuotientsOfInitial_iff_eq_zero]
  simp_rw [factorsThrough_regularQuotientsOfInitial_iff_eq_zero]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, ⟨CokernelCofork.IsColimit.ofπ q w (fun {D} e he ↦ (h e he).choose)
      (fun {D} e he ↦ (h e he).choose_spec.1) (fun {D} e he m hm ↦ ?_)⟩⟩
    exact (h e he).unique hm (h e he).choose_spec.1
  · rintro ⟨w, ⟨hc⟩⟩
    refine ⟨w, fun D e he ↦ ?_⟩
    obtain ⟨l, hlfac⟩ := CokernelCofork.IsColimit.desc' hc e he
    exact ⟨l, hlfac, fun ψ hψ ↦ Cofork.IsColimit.hom_ext hc (hψ.trans hlfac.symm)⟩

/-- In a pointed category, short `Z`-exact sequences with respect to `regularQuotientsOfInitial C`
coincide with regular short exact sequences `IsShortExact`. -/
theorem isShortZExact_regularQuotientsOfInitial_iff_isShortExact {K A B : C} (k : K ⟶ A)
    (f : A ⟶ B) :
    IsShortZExact (regularQuotientsOfInitial C) k f ↔ IsShortExact k f := by
  rw [isShortZExact_iff, isShortExact_iff, isZKernel_regularQuotientsOfInitial_iff]
  exact ⟨fun ⟨⟨w, hk⟩, hf⟩ ↦ ⟨w, hk, hf⟩, fun ⟨w, hk, hf⟩ ↦ ⟨⟨w, hk⟩, hf⟩⟩

/-- In a pointed regular Bourn-protomodular category, the right-hand morphism `f` of any short
`Z`-exact sequence `(k, f)` is a `Z`-cokernel of `k`. -/
theorem IsShortZExact.isZCokernel_of_hasZeroObject [Regular C] (hB : IsBournProtomodular C)
    {K A B : C} {k : K ⟶ A} {f : A ⟶ B} (h : IsShortZExact (regularQuotientsOfInitial C) k f) :
    IsZCokernel (regularQuotientsOfInitial C) k f := by
  have hse : IsShortExact k f :=
    (isShortZExact_regularQuotientsOfInitial_iff_isShortExact k f).mp h
  exact (isZCokernel_regularQuotientsOfInitial_iff k f).mpr
    ⟨hse.w, ⟨hse.isColimitCokernelCofork hB.isProtomodular⟩⟩

/-- In a pointed regular Bourn-protomodular category, every regular epimorphism is a `Z`-cokernel
of its canonical `Z`-kernel. -/
theorem isZCokernel_zKernel_of_isRegularEpi_of_hasZeroObject [Regular C]
    (hB : IsBournProtomodular C) {A B : C} (f : A ⟶ B) [hf : IsRegularEpi f] :
    @IsZCokernel C _ (regularQuotientsOfInitial C)
      (@zKernelObj C _ (regularQuotientsOfInitial C)
        (isZeroSubcategory_regularQuotientsOfInitial (C := C)) _ A B f)
      A B
      (@zKernel C _ (regularQuotientsOfInitial C)
        (isZeroSubcategory_regularQuotientsOfInitial (C := C)) _ A B f)
      f := by
  have _ : IsZeroSubcategory (regularQuotientsOfInitial C) :=
    isZeroSubcategory_regularQuotientsOfInitial
  exact IsShortZExact.isZCokernel_of_hasZeroObject hB ⟨isZKernel_zKernel _ f, hf⟩

end Pointed

/-! ### 2. Concrete Counterexamples in `RingCat.{0}` -/

section RingCounterexamples

private lemma ringCat_mono_iff_injective {R S : RingCat.{0}} (f : R ⟶ S) :
    Mono f ↔ Function.Injective f :=
  ConcreteCategory.mono_iff_injective_of_preservesPullback f

private lemma mem_regularQuotientsOfInitial_int_ring :
    regularQuotientsOfInitial RingCat.{0} (RingCat.of ℤ) := by
  rw [RingCat.mem_regularQuotientsOfInitial_iff]
  intro n
  exact ⟨n, by simp⟩

private lemma mem_regularQuotientsOfInitial_zmod_ring (n : ℕ) :
    regularQuotientsOfInitial RingCat.{0} (RingCat.of (ZMod n)) := by
  rw [RingCat.mem_regularQuotientsOfInitial_iff]
  change Function.Surjective (Int.castRingHom (ZMod n))
  intro x
  cases n with
  | zero => exact ⟨(x : ℤ), rfl⟩
  | succ m => exact ⟨(x.val : ℤ), by simp⟩

private lemma mem_regularQuotientsOfInitial_punit_ring :
    regularQuotientsOfInitial RingCat.{0} (RingCat.of PUnit) := by
  rw [RingCat.mem_regularQuotientsOfInitial_iff]
  intro x
  exact ⟨0, Subsingleton.elim _ x⟩

/-- Non-existence of `Z`-cokernels in `RingCat.{0}` (Section 4, lines 251–258): the identity
morphism on `ℤ × ℤ` does not admit a `Z`-cokernel with respect to
`regularQuotientsOfInitial RingCat.{0}`. -/
theorem not_exists_isZCokernel_id_int_prod :
    ¬ ∃ (Q : RingCat.{0}) (q : RingCat.of (ℤ × ℤ) ⟶ Q),
      IsZCokernel (regularQuotientsOfInitial RingCat.{0}) (𝟙 (RingCat.of (ℤ × ℤ))) q := by
  rintro ⟨Q, q, hq⟩
  let R := RingCat.of (ℤ × ℤ)
  let π₁ : R ⟶ RingCat.of ℤ := RingCat.ofHom (RingHom.fst ℤ ℤ)
  let π₂ : R ⟶ RingCat.of ℤ := RingCat.ofHom (RingHom.snd ℤ ℤ)
  have hπ₁_fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (𝟙 R ≫ π₁) :=
    factorsThrough_of_mem_cod _ (𝟙 R ≫ π₁) mem_regularQuotientsOfInitial_int_ring
  have hπ₂_fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (𝟙 R ≫ π₂) :=
    factorsThrough_of_mem_cod _ (𝟙 R ≫ π₂) mem_regularQuotientsOfInitial_int_ring
  obtain ⟨φ₁, hφ₁, _⟩ := hq.2 π₁ hπ₁_fac
  obtain ⟨φ₂, hφ₂, _⟩ := hq.2 π₂ hπ₂_fac
  let φ : Q ⟶ R := RingCat.ofHom (φ₁.hom.prod φ₂.hom)
  have hqφ : q ≫ φ = 𝟙 R := by
    refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
    have hx₁ := ConcreteCategory.congr_hom hφ₁ x
    have hx₂ := ConcreteCategory.congr_hom hφ₂ x
    exact _root_.Prod.ext hx₁ hx₂
  have _ : Epi q := hq.epi
  have hφq : φ ≫ q = 𝟙 Q := (cancel_epi q).1 (by rw [← Category.assoc, hqφ, Category.id_comp,
    Category.comp_id])
  have _ : IsIso q := ⟨⟨φ, hqφ, hφq⟩⟩
  have hId_fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (𝟙 R) := by
    have h1 : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) ((𝟙 R ≫ q) ≫ inv q) :=
      hq.factorsThrough.comp_right (inv q)
    simpa using h1
  obtain ⟨Z, hZ, p, g, hpg⟩ := hId_fac
  have hg : g ≫ π₁ = g ≫ π₂ := hom_ext_of_mem _ hZ (g ≫ π₁) (g ≫ π₂)
  have hπ_eq : π₁ = π₂ := calc
    π₁ = 𝟙 R ≫ π₁ := (Category.id_comp π₁).symm
    _ = (p ≫ g) ≫ π₁ := by rw [hpg]
    _ = p ≫ (g ≫ π₁) := Category.assoc p g π₁
    _ = p ≫ (g ≫ π₂) := by rw [hg]
    _ = (p ≫ g) ≫ π₂ := (Category.assoc p g π₂).symm
    _ = 𝟙 R ≫ π₂ := by rw [hpg]
    _ = π₂ := Category.id_comp π₂
  have h01 : (0 : ℤ) = 1 := ConcreteCategory.congr_hom hπ_eq (0, 1)
  exact zero_ne_one h01

/-- The first projection `π₁ : ℤ × ℤ ⟶ ℤ` is a regular epimorphism in `RingCat.{0}`. -/
theorem isRegularEpi_fst_int_prod :
    IsRegularEpi (RingCat.ofHom (RingHom.fst ℤ ℤ) : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ) :=
  (RingCat.isRegularEpi_iff_surjective _).mpr fun x ↦ ⟨(x, 0), rfl⟩

/-- In `RingCat.{0}`, the sequence `ℤ × ℤ --𝟙--> ℤ × ℤ --π₁--> ℤ` is short `Z`-exact with respect
to `regularQuotientsOfInitial RingCat.{0}` (Section 5, line 320). -/
theorem isShortZExact_id_fst_int_prod :
    IsShortZExact (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of (ℤ × ℤ)))
      (RingCat.ofHom (RingHom.fst ℤ ℤ) : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ) := by
  refine ⟨(isZKernel_iff _ _ _).mpr ⟨?_, fun E e _ ↦ ?_⟩, isRegularEpi_fst_int_prod⟩
  · exact factorsThrough_of_mem_cod _ _ mem_regularQuotientsOfInitial_int_ring
  · exact ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩

/-- Regular epimorphism that is not a `Z`-cokernel (Section 4, lines 260–261): in the regular
Bourn-protomodular category `RingCat.{0}`, the projection `π₁ : ℤ × ℤ ⟶ ℤ` is a regular
epimorphism (and fits in a short `Z`-exact sequence) yet is not a `Z`-cokernel of any morphism. -/
theorem not_exists_isZCokernel_fst_int_prod :
    ¬ ∃ (C : RingCat.{0}) (f : C ⟶ RingCat.of (ℤ × ℤ)),
      IsZCokernel (regularQuotientsOfInitial RingCat.{0}) f
        (RingCat.ofHom (RingHom.fst ℤ ℤ) : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ) := by
  rintro ⟨C, f, hf⟩
  let π₂ : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ := RingCat.ofHom (RingHom.snd ℤ ℤ)
  have hfac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (f ≫ π₂) :=
    factorsThrough_of_mem_cod _ (f ≫ π₂) mem_regularQuotientsOfInitial_int_ring
  obtain ⟨γ, hγ, _⟩ := hf.2 π₂ hfac
  have h01 : (0 : ℤ) = 1 := by
    have h := ConcreteCategory.congr_hom hγ (0, 1)
    change γ.hom 0 = 1 at h
    simp [map_zero] at h
  exact zero_ne_one h01

/-- Pullback square without isomorphic `Z`-kernels (Section 4, lines 262–265): in `RingCat.{0}`,
the canonical projection `p : ℤ ⟶ ZMod 2` fits into a pullback square `(𝟙 ℤ, p, p, 𝟙 (ZMod 2))`
whose horizontal parallel arrows have `Z`-kernels `𝟙 ℤ` and `𝟙 (ZMod 2)` with non-isomorphic
domains (and `Z(p)` is not an isomorphism). -/
theorem exists_pullback_nonIso_zKernels_ring :
    ∃ (p : RingCat.of ℤ ⟶ RingCat.of (ZMod 2)),
      IsPullback (𝟙 (RingCat.of ℤ)) p p (𝟙 (RingCat.of (ZMod 2))) ∧
      IsZKernel (regularQuotientsOfInitial RingCat.{0})
        (𝟙 (RingCat.of ℤ)) (𝟙 (RingCat.of ℤ)) ∧
      IsZKernel (regularQuotientsOfInitial RingCat.{0})
        (𝟙 (RingCat.of (ZMod 2))) (𝟙 (RingCat.of (ZMod 2))) ∧
      ¬ IsIso ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).map p) ∧
      ¬ Nonempty
        (zKernelObj (regularQuotientsOfInitial RingCat.{0}) (𝟙 (RingCat.of ℤ)) ≅
          zKernelObj (regularQuotientsOfInitial RingCat.{0}) (𝟙 (RingCat.of (ZMod 2)))) ∧
      ¬ Nonempty (RingCat.of ℤ ≅ RingCat.of (ZMod 2)) := by
  let p : RingCat.of ℤ ⟶ RingCat.of (ZMod 2) := RingCat.ofHom (Int.castRingHom (ZMod 2))
  have hpb : IsPullback (𝟙 (RingCat.of ℤ)) p p (𝟙 (RingCat.of (ZMod 2))) := IsPullback.id_horiz p
  have hk₁ : IsZKernel (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of ℤ)) (𝟙 (RingCat.of ℤ)) :=
    (isZKernel_iff _ _ _).mpr ⟨factorsThrough_of_mem_cod _ _ mem_regularQuotientsOfInitial_int_ring,
      fun E e _ ↦ ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩⟩
  have hk₂ : IsZKernel (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of (ZMod 2))) (𝟙 (RingCat.of (ZMod 2))) :=
    (isZKernel_iff _ _ _).mpr
      ⟨factorsThrough_of_mem_cod _ _ (mem_regularQuotientsOfInitial_zmod_ring 2),
        fun E e _ ↦ ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩⟩
  have hNotIsoBase : ¬ Nonempty (RingCat.of ℤ ≅ RingCat.of (ZMod 2)) := by
    rintro ⟨e⟩
    have h2z : (e.hom (1 + 1) : ZMod 2) = 0 := by
      rw [map_add, map_one]
      decide
    have h2 : (2 : ℤ) = 0 := by
      have h1 := congrArg e.inv h2z
      rw [RingCat.inv_hom_apply, map_zero] at h1
      norm_num at h1
    norm_num at h2
  have hNotIsoZK : ¬ Nonempty
      (zKernelObj (regularQuotientsOfInitial RingCat.{0}) (𝟙 (RingCat.of ℤ)) ≅
        zKernelObj (regularQuotientsOfInitial RingCat.{0}) (𝟙 (RingCat.of (ZMod 2)))) := by
    rintro ⟨e⟩
    let i₁ := (isZKernel_zKernel (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of ℤ))).uniqueIso hk₁
    let i₂ := (isZKernel_zKernel (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of (ZMod 2)))).uniqueIso hk₂
    exact hNotIsoBase ⟨i₁ ≪≫ e ≪≫ i₂.symm⟩
  have hNotIsoZp : ¬ IsIso ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).map p) := by
    intro h
    have hZ : Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of ℤ) ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of (ZMod 2))) :=
      ⟨asIso ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).map p)⟩
    have _ := isIso_zeroCounit_app_of_mem (regularQuotientsOfInitial RingCat.{0})
      mem_regularQuotientsOfInitial_int_ring
    have _ := isIso_zeroCounit_app_of_mem (regularQuotientsOfInitial RingCat.{0})
      (mem_regularQuotientsOfInitial_zmod_ring 2)
    let hIsoZ : RingCat.of ℤ ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of ℤ) :=
      (asIso ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of ℤ))).symm
    let hIsoZ2 : (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of (ZMod 2)) ≅
        RingCat.of (ZMod 2) :=
      asIso ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of (ZMod 2)))
    exact hNotIsoBase ⟨hIsoZ ≪≫ hZ.some ≪≫ hIsoZ2⟩
  exact ⟨p, hpb, hk₁, hk₂, hNotIsoZp, hNotIsoZK, hNotIsoBase⟩

/-- Erratum counterexample to Section 4, third Proposition (lines 287–292) when the isomorphism
between $\mathcal{Z}$-kernels is taken abstractly rather than as the canonical induced morphism:
in `RingCat.{0}` (a regular Bourn-protomodular category with zero subcategory
`regularQuotientsOfInitial RingCat.{0}`), let $A = E = \mathbb{Z} \times \mathbb{Z} \times
\mathbb{Z}$, $B = D = \mathbb{Z} \times \mathbb{Z}$, $f = g = (x, y, z) \mapsto (x, y)$,
$l = \mathrm{id}$, and $h(x, y, z) = (x, y, x)$. Then $f$ is a regular epimorphism,
`Z(l)` is an isomorphism, `Z`-kernels of $f$ and $g$ are literally identical (hence abstractly
isomorphic via `Iso.refl`), yet the commutative square `(f, h, l, g)` is not a pullback square
(because $h$ is not an isomorphism while $l = \mathrm{id}$, and the induced map on `Z`-kernels is
not an isomorphism). -/
theorem exists_commSq_iso_zKernels_not_isPullback_ring :
    ∃ (A B E D : _root_.RingCat.{0}) (f : A ⟶ B) (h : A ⟶ E) (l : B ⟶ D) (g : E ⟶ D)
      (Kf Kg : _root_.RingCat.{0}) (k : Kf ⟶ A) (n : Kg ⟶ E),
      CommSq f h l g ∧
      IsRegularEpi f ∧
      IsIso ((zeroFunctor (regularQuotientsOfInitial _root_.RingCat.{0})).map l) ∧
      IsZKernel (regularQuotientsOfInitial _root_.RingCat.{0}) k f ∧
      IsZKernel (regularQuotientsOfInitial _root_.RingCat.{0}) n g ∧
      Nonempty (Kf ≅ Kg) ∧
      ¬ IsPullback f h l g := by
  let Z2 := ℤ × ℤ
  let Z3 := ℤ × ℤ × ℤ
  let A : _root_.RingCat.{0} := _root_.RingCat.of Z3
  let B : _root_.RingCat.{0} := _root_.RingCat.of Z2
  let p2₁ : Z2 →+* ℤ := RingHom.fst ℤ ℤ
  let p2₂ : Z2 →+* ℤ := RingHom.snd ℤ ℤ
  let p3₁ : Z3 →+* ℤ := RingHom.fst ℤ (ℤ × ℤ)
  let p3₂ : Z3 →+* ℤ := (RingHom.fst ℤ ℤ).comp (RingHom.snd ℤ (ℤ × ℤ))
  let p3₃ : Z3 →+* ℤ := (RingHom.snd ℤ ℤ).comp (RingHom.snd ℤ (ℤ × ℤ))
  let f : A ⟶ B := _root_.RingCat.ofHom (p3₁.prod p3₂)
  let h : A ⟶ A := _root_.RingCat.ofHom (p3₁.prod (p3₂.prod p3₁))
  let l : B ⟶ B := 𝟙 B
  let k : B ⟶ A := _root_.RingCat.ofHom (p2₁.prod (p2₁.prod p2₂))
  have hsq : CommSq f h l f := ⟨_root_.RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)⟩
  have hf_reg : IsRegularEpi f :=
    (RingCat.isRegularEpi_iff_surjective f).mpr fun x ↦ ⟨(x.1, x.2, 0), rfl⟩
  have hZl : IsIso ((zeroFunctor (regularQuotientsOfInitial _root_.RingCat.{0})).map l) := by
    dsimp only [l]
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have hk : IsZKernel (regularQuotientsOfInitial _root_.RingCat.{0}) k f := by
    refine (isZKernel_iff _ k f).mpr ⟨?_, fun E e he ↦ ?_⟩
    · exact ⟨_root_.RingCat.of ℤ, mem_regularQuotientsOfInitial_int_ring,
        _root_.RingCat.ofHom p2₁,
        _root_.RingCat.ofHom ((RingHom.id ℤ).prod (RingHom.id ℤ)),
        _root_.RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)⟩
    · obtain ⟨Z, hZ, u, v, huv⟩ := (factorsThrough_iff _ (e ≫ f)).mp he
      have hv : v ≫ _root_.RingCat.ofHom p2₁ = v ≫ _root_.RingCat.ofHom p2₂ :=
        hom_ext_of_mem _ hZ _ _
      have hp : e ≫ f ≫ _root_.RingCat.ofHom p2₁ = e ≫ f ≫ _root_.RingCat.ofHom p2₂ := by
        rw [← Category.assoc, ← huv, Category.assoc, hv, ← Category.assoc, huv, Category.assoc]
      refine ⟨_root_.RingCat.ofHom ((p3₁.comp e.hom).prod (p3₃.comp e.hom)),
        _root_.RingCat.hom_ext (RingHom.ext fun x ↦ ?_), fun ψ hψ ↦ ?_⟩
      · have h12 : (e x).1 = (e x).2.1 := ConcreteCategory.congr_hom hp x
        exact _root_.Prod.ext rfl (_root_.Prod.ext h12 rfl)
      · exact _root_.RingCat.hom_ext (RingHom.ext fun x ↦ by
          have hx := ConcreteCategory.congr_hom hψ x
          exact _root_.Prod.ext (congrArg (_root_.Prod.fst : Z3 → ℤ) hx)
            (congrArg (fun t : Z3 ↦ t.2.2) hx))
  have hNotPb : ¬ IsPullback f h l f := by
    intro hpb
    have hIso_h : IsIso h := hpb.isIso_snd_of_isIso
    have hEq : ((0, 0, 1) : Z3) = (0, 0, 0) :=
      (ConcreteCategory.bijective_of_isIso h).1 rfl
    have h10 : (1 : ℤ) = 0 := congrArg (fun t : Z3 ↦ t.2.2) hEq
    exact one_ne_zero h10
  exact ⟨A, B, A, B, f, h, l, f, B, B, k, k, hsq, hf_reg, hZl, hk, hk, ⟨Iso.refl B⟩, hNotPb⟩

/-- In `RingCat.{0}`, the identity `𝟙 (RingCat.of ℤ)` is a `Z`-kernel of the canonical quotient
`p_n : ℤ ⟶ ZMod n` for every `n : ℕ` (Section 4, lines 302–303). -/
theorem isZKernel_id_int_to_zmod (n : ℕ) :
    IsZKernel (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of ℤ)) (RingCat.ofHom (Int.castRingHom (ZMod n))) :=
  (isZKernel_iff _ _ _).mpr
    ⟨factorsThrough_of_mem_cod _ _ (mem_regularQuotientsOfInitial_zmod_ring n),
      fun E e _ ↦ ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩⟩

/-- In `RingCat.{0}`, the canonical zero-part counit `(zeroCounit Z_Ring).app (RingCat.of ℤ)` is a
`Z`-kernel of `p_n : ℤ ⟶ ZMod n` for every `n : ℕ`. -/
theorem isZKernel_zeroCounit_int_to_zmod (n : ℕ) :
    IsZKernel (regularQuotientsOfInitial RingCat.{0})
      ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of ℤ))
      (RingCat.ofHom (Int.castRingHom (ZMod n))) := by
  have _ := isIso_zeroCounit_app_of_mem (regularQuotientsOfInitial RingCat.{0})
    mem_regularQuotientsOfInitial_int_ring
  let iso := asIso ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of ℤ))
  have hEq : iso.hom ≫ 𝟙 (RingCat.of ℤ) =
      (zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of ℤ) := Category.comp_id _
  rw [← hEq]
  exact (isZKernel_id_int_to_zmod n).of_iso_dom iso

/-- For every `n ≠ 0`, the canonical projection `p_n : ℤ ⟶ ZMod n` is not a monomorphism in
`RingCat.{0}` (Section 4, lines 302–303), showing the necessity of `IsIso ((zeroFunctor Z).map f)`
in monomorphism detection. -/
theorem not_mono_int_to_zmod {n : ℕ} (hn : n ≠ 0) :
    ¬ Mono (RingCat.ofHom (Int.castRingHom (ZMod n))) := by
  rw [ringCat_mono_iff_injective]
  intro hinj
  have hcast : ((n : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by simp
  have h0 : (n : ℤ) = 0 := hinj hcast
  exact hn (by omega)

/-- Sharpness of `Z(B) ≅ Z(B')` in the pullback-monomorphy lemma (Section 5, lines 371–375):
in `RingCat.{0}`, the commutative morphism of short `Z`-exact sequences from `ℤ = ℤ = ℤ` to
`1 = 1 = 1` has a pullback left square, yet the right vertical arrow `b : ℤ ⟶ PUnit` is not a
monomorphism and `Z(ℤ)` is not isomorphic to `Z(PUnit)`. -/
theorem exists_isPullback_not_mono_without_zeroPart_iso_ring :
    ∃ (u : RingCat.of ℤ ⟶ RingCat.of PUnit),
      IsShortZExact (regularQuotientsOfInitial RingCat.{0})
        (𝟙 (RingCat.of ℤ)) (𝟙 (RingCat.of ℤ)) ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0})
        (𝟙 (RingCat.of PUnit)) (𝟙 (RingCat.of PUnit)) ∧
      IsPullback (𝟙 (RingCat.of ℤ)) u u (𝟙 (RingCat.of PUnit)) ∧
      ¬ Mono u ∧
      ¬ Nonempty
        ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of ℤ) ≅
          (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of PUnit)) := by
  let u : RingCat.of ℤ ⟶ RingCat.of PUnit := RingCat.ofHom (Int.castRingHom PUnit)
  have hTop : IsShortZExact (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of ℤ)) (𝟙 (RingCat.of ℤ)) :=
    ⟨(isZKernel_iff _ _ _).mpr
      ⟨factorsThrough_of_mem_cod _ _ mem_regularQuotientsOfInitial_int_ring,
        fun E e _ ↦ ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩⟩, inferInstance⟩
  have hBot : IsShortZExact (regularQuotientsOfInitial RingCat.{0})
      (𝟙 (RingCat.of PUnit)) (𝟙 (RingCat.of PUnit)) :=
    ⟨(isZKernel_iff _ _ _).mpr
      ⟨factorsThrough_of_mem_cod _ _ mem_regularQuotientsOfInitial_punit_ring,
        fun E e _ ↦ ⟨e, Category.comp_id e, fun ψ hψ ↦ by simpa using hψ⟩⟩, inferInstance⟩
  have hpb : IsPullback (𝟙 (RingCat.of ℤ)) u u (𝟙 (RingCat.of PUnit)) := IsPullback.id_horiz u
  have hNotMono : ¬ Mono u := by
    rw [ringCat_mono_iff_injective]
    intro hinj
    have h01 : (0 : ℤ) = 1 := hinj (Subsingleton.elim (u 0) (u 1))
    exact zero_ne_one h01
  have hNotIso : ¬ Nonempty
      ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of ℤ) ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj (RingCat.of PUnit)) := by
    rintro ⟨e⟩
    have _ := isIso_zeroCounit_app_of_mem (regularQuotientsOfInitial RingCat.{0})
      mem_regularQuotientsOfInitial_int_ring
    have _ := isIso_zeroCounit_app_of_mem (regularQuotientsOfInitial RingCat.{0})
      mem_regularQuotientsOfInitial_punit_ring
    let e0 : RingCat.of ℤ ≅ RingCat.of PUnit :=
      (asIso ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of ℤ))).symm ≪≫
        e ≪≫ asIso ((zeroCounit (regularQuotientsOfInitial RingCat.{0})).app (RingCat.of PUnit))
    have h01 : (0 : ℤ) = 1 := calc
      (0 : ℤ) = e0.inv (e0.hom 0) := (RingCat.inv_hom_apply e0 0).symm
      _ = e0.inv (e0.hom 1) := congrArg e0.inv (Subsingleton.elim _ _)
      _ = 1 := RingCat.inv_hom_apply e0 1
    exact zero_ne_one h01
  exact ⟨u, hTop, hBot, hpb, hNotMono, hNotIso⟩

/-- Non-closure of `Z` under squares (Section 5, lines 524–527): in `RingCat.{0}`, `ℤ` belongs to
`regularQuotientsOfInitial RingCat.{0}`, whereas `ℤ × ℤ` does not. -/
theorem not_mem_regularQuotientsOfInitial_int_prod :
    regularQuotientsOfInitial RingCat.{0} (RingCat.of ℤ) ∧
      ¬ regularQuotientsOfInitial RingCat.{0} (RingCat.of (ℤ × ℤ)) := by
  refine ⟨mem_regularQuotientsOfInitial_int_ring, fun h ↦ ?_⟩
  rw [RingCat.mem_regularQuotientsOfInitial_iff] at h
  obtain ⟨k, hk⟩ := h (0, 1)
  have hk1 : k = 0 := congrArg _root_.Prod.fst hk
  have hk2 : k = 1 := congrArg _root_.Prod.snd hk
  exact zero_ne_one (hk1.symm.trans hk2)

/-- Non-closure under categorical squares: `∏ᶜ (fun _ : Bool ↦ RingCat.of ℤ)` does not belong to
`regularQuotientsOfInitial RingCat.{0}`. -/
theorem not_mem_regularQuotientsOfInitial_pi_int :
    ¬ regularQuotientsOfInitial RingCat.{0} (∏ᶜ (fun _ : Bool ↦ RingCat.of ℤ)) := by
  intro h
  let P := ∏ᶜ (fun _ : Bool ↦ RingCat.of ℤ)
  have hπ : Pi.π (fun _ : Bool ↦ RingCat.of ℤ) true =
      Pi.π (fun _ : Bool ↦ RingCat.of ℤ) false :=
    hom_ext_of_mem _ h _ _
  let π₁ : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ := RingCat.ofHom (RingHom.fst ℤ ℤ)
  let π₂ : RingCat.of (ℤ × ℤ) ⟶ RingCat.of ℤ := RingCat.ofHom (RingHom.snd ℤ ℤ)
  let l : RingCat.of (ℤ × ℤ) ⟶ P :=
    Pi.lift (fun b ↦ match b with | true => π₁ | false => π₂)
  have h1 : l ≫ Pi.π (fun _ : Bool ↦ RingCat.of ℤ) true = π₁ := by simp [l]
  have h2 : l ≫ Pi.π (fun _ : Bool ↦ RingCat.of ℤ) false = π₂ := by simp [l]
  have hπ_eq : π₁ = π₂ := h1.symm.trans ((l ≫= hπ).trans h2)
  have h01 : (0 : ℤ) = 1 := ConcreteCategory.congr_hom hπ_eq (0, 1)
  exact zero_ne_one h01

/-! ### 3. Concrete Non-Pointed Nine Lemma Witness in `RingCat.{0}` -/

private lemma not_mem_Z_of_ring_prod2 {A B : Type} [Ring A] [Ring B]
    (f : RingCat.of (A × B) ⟶ RingCat.of ℤ) (g : RingCat.of (A × B) ⟶ RingCat.of ℤ)
    (x : A × B) (hneq : f x ≠ g x) :
    ¬ regularQuotientsOfInitial RingCat.{0} (RingCat.of (A × B)) := fun hZ ↦
  hneq (ConcreteCategory.congr_hom (hom_ext_of_mem _ hZ f g) x)

private lemma zKernel_of_two_eq {K A B : RingCat.{0}} (k : K ⟶ A) (f : A ⟶ B)
    (fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (k ≫ f))
    (hMono : Function.Injective k)
    (p₁ p₂ : B ⟶ RingCat.of ℤ)
    (hLift : ∀ (E : RingCat.{0}) (e : E ⟶ A), e ≫ f ≫ p₁ = e ≫ f ≫ p₂ →
      ∃ φ : E ⟶ K, φ ≫ k = e) :
    IsZKernel (regularQuotientsOfInitial RingCat.{0}) k f := by
  refine (isZKernel_iff _ k f).mpr ⟨fac, fun E e he ↦ ?_⟩
  obtain ⟨Z, hZ, u, v, huv⟩ := (factorsThrough_iff _ (e ≫ f)).mp he
  have hv : v ≫ p₁ = v ≫ p₂ := hom_ext_of_mem _ hZ (v ≫ p₁) (v ≫ p₂)
  have hp : e ≫ f ≫ p₁ = e ≫ f ≫ p₂ := by
    calc
      e ≫ f ≫ p₁ = (e ≫ f) ≫ p₁ := (Category.assoc _ _ _).symm
      _ = (u ≫ v) ≫ p₁ := by rw [huv]
      _ = u ≫ (v ≫ p₁) := Category.assoc _ _ _
      _ = u ≫ (v ≫ p₂) := by rw [hv]
      _ = (u ≫ v) ≫ p₂ := (Category.assoc _ _ _).symm
      _ = e ≫ f ≫ p₂ := by rw [huv, Category.assoc]
  obtain ⟨φ, hφ⟩ := hLift E e hp
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  exact RingCat.hom_ext
    (RingHom.ext fun x ↦ hMono (ConcreteCategory.congr_hom (hψ.trans hφ.symm) x))

private lemma zKernel_of_three_eq {K A B : RingCat.{0}} (k : K ⟶ A) (f : A ⟶ B)
    (fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (k ≫ f))
    (hMono : Function.Injective k)
    (p₁ p₂ p₃ : B ⟶ RingCat.of ℤ)
    (hLift : ∀ (E : RingCat.{0}) (e : E ⟶ A),
      e ≫ f ≫ p₁ = e ≫ f ≫ p₂ → e ≫ f ≫ p₁ = e ≫ f ≫ p₃ → ∃ φ : E ⟶ K, φ ≫ k = e) :
    IsZKernel (regularQuotientsOfInitial RingCat.{0}) k f := by
  refine (isZKernel_iff _ k f).mpr ⟨fac, fun E e he ↦ ?_⟩
  obtain ⟨Z, hZ, u, v, huv⟩ := (factorsThrough_iff _ (e ≫ f)).mp he
  have hv₁₂ : v ≫ p₁ = v ≫ p₂ := hom_ext_of_mem _ hZ (v ≫ p₁) (v ≫ p₂)
  have hv₁₃ : v ≫ p₁ = v ≫ p₃ := hom_ext_of_mem _ hZ (v ≫ p₁) (v ≫ p₃)
  have hp₁₂ : e ≫ f ≫ p₁ = e ≫ f ≫ p₂ := by
    rw [← Category.assoc, ← huv, Category.assoc, hv₁₂, ← Category.assoc, huv, Category.assoc]
  have hp₁₃ : e ≫ f ≫ p₁ = e ≫ f ≫ p₃ := by
    rw [← Category.assoc, ← huv, Category.assoc, hv₁₃, ← Category.assoc, huv, Category.assoc]
  obtain ⟨φ, hφ⟩ := hLift E e hp₁₂ hp₁₃
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  exact RingCat.hom_ext
    (RingHom.ext fun x ↦ hMono (ConcreteCategory.congr_hom (hψ.trans hφ.symm) x))

private lemma ringChar_int_prod_eq_zero {R : Type} [Ring R] :
    ringChar (RingCat.of (ℤ × R)) = 0 := by
  have _ : CharZero (RingCat.of (ℤ × R)) := ⟨fun {m n} hmn ↦ by
    have h1 : (m : ℤ) = (n : ℤ) := congrArg (_root_.Prod.fst : ℤ × R → ℤ) hmn
    exact Nat.cast_injective h1⟩
  exact ringChar.eq_zero

/-- Non-pointed intended-domain witness for the Nine Lemma (`nine_lemma_lower`,
`nine_lemma_upper`, `nine_lemma_middle`) in the non-pointed regular Bourn-protomodular category
`RingCat.{0}`: all nine rings are nontrivial and outside `regularQuotientsOfInitial RingCat.{0}`,
all twelve morphisms are non-isomorphisms, all four squares commute, all zero-part isomorphism and
factorization hypotheses hold, and all six rows and columns are short `Z`-exact sequences. -/
theorem exists_nontrivial_nine_lemma_ring :
    ∃ (K K' K'' A A' A'' B B' B'' : RingCat.{0})
      (_ : Nontrivial K) (_ : Nontrivial K') (_ : Nontrivial K'')
      (_ : Nontrivial A) (_ : Nontrivial A') (_ : Nontrivial A'')
      (_ : Nontrivial B) (_ : Nontrivial B') (_ : Nontrivial B'')
      (u : K ⟶ K') (u' : K' ⟶ K'') (k : K ⟶ A) (k' : K' ⟶ A') (k'' : K'' ⟶ A'')
      (a : A ⟶ A') (a' : A' ⟶ A'') (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'')
      (b : B ⟶ B') (b' : B' ⟶ B''),
      ¬ regularQuotientsOfInitial RingCat.{0} K ∧
      ¬ regularQuotientsOfInitial RingCat.{0} K' ∧
      ¬ regularQuotientsOfInitial RingCat.{0} K'' ∧
      ¬ regularQuotientsOfInitial RingCat.{0} A ∧
      ¬ regularQuotientsOfInitial RingCat.{0} A' ∧
      ¬ regularQuotientsOfInitial RingCat.{0} A'' ∧
      ¬ regularQuotientsOfInitial RingCat.{0} B ∧
      ¬ regularQuotientsOfInitial RingCat.{0} B' ∧
      ¬ regularQuotientsOfInitial RingCat.{0} B'' ∧
      ¬ IsIso u ∧ ¬ IsIso u' ∧ ¬ IsIso k ∧ ¬ IsIso k' ∧ ¬ IsIso k'' ∧
      ¬ IsIso a ∧ ¬ IsIso a' ∧ ¬ IsIso f ∧ ¬ IsIso f' ∧ ¬ IsIso f'' ∧
      ¬ IsIso b ∧ ¬ IsIso b' ∧
      u ≫ k' = k ≫ a ∧ u' ≫ k'' = k' ≫ a' ∧ a ≫ f' = f ≫ b ∧ a' ≫ f'' = f' ≫ b' ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k f ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k' f' ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k'' f'' ∧
      Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B') ∧
      Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B' ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B'') ∧
      Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B'' ≅
        (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj A'') ∧
      FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (a ≫ a') ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) u u' ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) a a' ∧
      IsShortZExact (regularQuotientsOfInitial RingCat.{0}) b b' := by
  let Z2 := ℤ × ℤ
  let Z3 := ℤ × ℤ × ℤ
  let Z5 := ℤ × ℤ × ℤ × ℤ × ℤ
  let K : RingCat.{0} := RingCat.of Z2
  let K' : RingCat.{0} := RingCat.of Z3
  let K'' : RingCat.{0} := RingCat.of Z2
  let A : RingCat.{0} := RingCat.of Z3
  let A' : RingCat.{0} := RingCat.of Z5
  let A'' : RingCat.{0} := RingCat.of Z3
  let B : RingCat.{0} := RingCat.of Z2
  let B' : RingCat.{0} := RingCat.of Z3
  let B'' : RingCat.{0} := RingCat.of Z2
  let p2₁ : Z2 →+* ℤ := RingHom.fst ℤ ℤ
  let p2₂ : Z2 →+* ℤ := RingHom.snd ℤ ℤ
  let p3₁ : Z3 →+* ℤ := RingHom.fst ℤ (ℤ × ℤ)
  let p3₂ : Z3 →+* ℤ := (RingHom.fst ℤ ℤ).comp (RingHom.snd ℤ (ℤ × ℤ))
  let p3₃ : Z3 →+* ℤ := (RingHom.snd ℤ ℤ).comp (RingHom.snd ℤ (ℤ × ℤ))
  let p5₁ : Z5 →+* ℤ := RingHom.fst ℤ (ℤ × ℤ × ℤ × ℤ)
  let p5₂ : Z5 →+* ℤ := (RingHom.fst ℤ (ℤ × ℤ × ℤ)).comp (RingHom.snd ℤ (ℤ × ℤ × ℤ × ℤ))
  let p5₃ : Z5 →+* ℤ := (RingHom.fst ℤ (ℤ × ℤ)).comp
    ((RingHom.snd ℤ (ℤ × ℤ × ℤ)).comp (RingHom.snd ℤ (ℤ × ℤ × ℤ × ℤ)))
  let p5₄ : Z5 →+* ℤ := (RingHom.fst ℤ ℤ).comp ((RingHom.snd ℤ (ℤ × ℤ)).comp
    ((RingHom.snd ℤ (ℤ × ℤ × ℤ)).comp (RingHom.snd ℤ (ℤ × ℤ × ℤ × ℤ))))
  let p5₅ : Z5 →+* ℤ := (RingHom.snd ℤ ℤ).comp ((RingHom.snd ℤ (ℤ × ℤ)).comp
    ((RingHom.snd ℤ (ℤ × ℤ × ℤ)).comp (RingHom.snd ℤ (ℤ × ℤ × ℤ × ℤ))))
  let u : K ⟶ K' := RingCat.ofHom (p2₁.prod (p2₁.prod p2₂))
  let u' : K' ⟶ K'' := RingCat.ofHom (p3₁.prod p3₂)
  let k : K ⟶ A := RingCat.ofHom (p2₁.prod (p2₁.prod p2₂))
  let k' : K' ⟶ A' := RingCat.ofHom (p3₁.prod (p3₁.prod (p3₁.prod (p3₂.prod p3₃))))
  let k'' : K'' ⟶ A'' := RingCat.ofHom (p2₁.prod (p2₁.prod p2₂))
  let a : A ⟶ A' := RingCat.ofHom (p3₁.prod (p3₁.prod (p3₂.prod (p3₁.prod p3₃))))
  let a' : A' ⟶ A'' := RingCat.ofHom (p5₁.prod (p5₂.prod p5₄))
  let f : A ⟶ B := RingCat.ofHom (p3₁.prod p3₂)
  let f' : A' ⟶ B' := RingCat.ofHom (p5₁.prod (p5₂.prod p5₃))
  let f'' : A'' ⟶ B'' := RingCat.ofHom (p3₁.prod p3₂)
  let b : B ⟶ B' := RingCat.ofHom (p2₁.prod (p2₁.prod p2₂))
  let b' : B' ⟶ B'' := RingCat.ofHom (p3₁.prod p3₂)
  have hZ0 := mem_regularQuotientsOfInitial_int_ring
  have hnotZ2 : ¬ regularQuotientsOfInitial RingCat.{0} (RingCat.of Z2) :=
    not_mem_Z_of_ring_prod2 (RingCat.ofHom p2₁) (RingCat.ofHom p2₂) (0, 1) (by decide)
  have hnotZ3 : ¬ regularQuotientsOfInitial RingCat.{0} (RingCat.of Z3) :=
    not_mem_Z_of_ring_prod2 (RingCat.ofHom p3₁) (RingCat.ofHom p3₂) (0, 1, 0) (by decide)
  have hnotZ5 : ¬ regularQuotientsOfInitial RingCat.{0} (RingCat.of Z5) :=
    not_mem_Z_of_ring_prod2 (RingCat.ofHom p5₁) (RingCat.ofHom p5₂) (0, 1, 0, 0, 0) (by decide)
  have hni_diag23 : ¬ IsIso (RingCat.ofHom (p2₁.prod (p2₁.prod p2₂)) :
      RingCat.of Z2 ⟶ RingCat.of Z3) := fun _ ↦ by
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso
      (RingCat.ofHom (p2₁.prod (p2₁.prod p2₂)) : RingCat.of Z2 ⟶ RingCat.of Z3)).2 (0, 1, 0)
    have h1 : x.1 = 0 := congrArg (_root_.Prod.fst : Z3 → ℤ) hx
    have h2 : x.1 = 1 := congrArg (fun t : Z3 ↦ t.2.1) hx
    exact zero_ne_one (h1.symm.trans h2)
  have hni_proj32 : ¬ IsIso (RingCat.ofHom (p3₁.prod p3₂) : RingCat.of Z3 ⟶ RingCat.of Z2) :=
    fun _ ↦ by
      have h : ((0, 0, 1) : Z3) = (0, 0, 0) :=
        (ConcreteCategory.bijective_of_isIso
          (RingCat.ofHom (p3₁.prod p3₂) : RingCat.of Z3 ⟶ RingCat.of Z2)).1 rfl
      have h01 : (1 : ℤ) = 0 := congrArg (fun t : Z3 ↦ t.2.2) h
      exact one_ne_zero h01
  have hni_k' : ¬ IsIso k' := fun _ ↦ by
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso k').2 (0, 1, 0, 0, 0)
    have h1 : x.1 = 0 := congrArg (_root_.Prod.fst : Z5 → ℤ) hx
    have h2 : x.1 = 1 := congrArg (fun t : Z5 ↦ t.2.1) hx
    exact zero_ne_one (h1.symm.trans h2)
  have hni_a : ¬ IsIso a := fun _ ↦ by
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso a).2 (0, 1, 0, 0, 0)
    have h1 : x.1 = 0 := congrArg (_root_.Prod.fst : Z5 → ℤ) hx
    have h2 : x.1 = 1 := congrArg (fun t : Z5 ↦ t.2.1) hx
    exact zero_ne_one (h1.symm.trans h2)
  have hni_a' : ¬ IsIso a' := fun _ ↦ by
    have h : ((0, 0, 1, 0, 0) : Z5) = (0, 0, 0, 0, 0) :=
      (ConcreteCategory.bijective_of_isIso a').1 rfl
    have h01 : (1 : ℤ) = 0 := congrArg (fun t : Z5 ↦ t.2.2.1) h
    exact one_ne_zero h01
  have hni_f' : ¬ IsIso f' := fun _ ↦ by
    have h : ((0, 0, 0, 1, 0) : Z5) = (0, 0, 0, 0, 0) :=
      (ConcreteCategory.bijective_of_isIso f').1 rfl
    have h01 : (1 : ℤ) = 0 := congrArg (fun t : Z5 ↦ t.2.2.2.1) h
    exact one_ne_zero h01
  have hReg32 : IsRegularEpi (RingCat.ofHom (p3₁.prod p3₂) : RingCat.of Z3 ⟶ RingCat.of Z2) :=
    (RingCat.isRegularEpi_iff_surjective _).mpr fun x ↦ ⟨(x.1, x.2, 0), rfl⟩
  have hReg_a' : IsRegularEpi a' :=
    (RingCat.isRegularEpi_iff_surjective _).mpr fun x ↦ ⟨(x.1, x.2.1, 0, x.2.2, 0), rfl⟩
  have hReg_f' : IsRegularEpi f' :=
    (RingCat.isRegularEpi_iff_surjective _).mpr fun x ↦ ⟨(x.1, x.2.1, x.2.2, 0, 0), rfl⟩
  have hExact232 : IsShortZExact (regularQuotientsOfInitial RingCat.{0})
      (RingCat.ofHom (p2₁.prod (p2₁.prod p2₂)) : RingCat.of Z2 ⟶ RingCat.of Z3)
      (RingCat.ofHom (p3₁.prod p3₂) : RingCat.of Z3 ⟶ RingCat.of Z2) := by
    refine ⟨?_, hReg32⟩
    refine zKernel_of_two_eq _ _ ?_ (fun x y hxy ↦ by
        have h1 : x.1 = y.1 := congrArg (_root_.Prod.fst : Z3 → ℤ) hxy
        have h2 : x.2 = y.2 := congrArg (fun t : Z3 ↦ t.2.2) hxy
        exact _root_.Prod.ext h1 h2)
      (RingCat.ofHom p2₁) (RingCat.ofHom p2₂) fun E e hp ↦ ?_
    · refine ⟨RingCat.of ℤ, hZ0, RingCat.ofHom p2₁,
        RingCat.ofHom ((RingHom.id ℤ).prod (RingHom.id ℤ)),
        RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)⟩
    · refine ⟨RingCat.ofHom ((p3₁.comp e.hom).prod (p3₃.comp e.hom)),
        RingCat.hom_ext (RingHom.ext fun x ↦ ?_)⟩
      have h12 : (e x).1 = (e x).2.1 := ConcreteCategory.congr_hom hp x
      exact _root_.Prod.ext rfl (_root_.Prod.ext h12 rfl)
  have hRow₁ : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) u u' := hExact232
  have hCol₁ : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k f := hExact232
  have hCol₃ : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k'' f'' := hExact232
  have hCol₂ : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) k' f' := by
    refine ⟨?_, hReg_f'⟩
    refine zKernel_of_three_eq k' f' ?_ (fun x y hxy ↦ by
        have h1 : x.1 = y.1 := congrArg (_root_.Prod.fst : Z5 → ℤ) hxy
        have h2 : x.2.1 = y.2.1 := congrArg (fun t : Z5 ↦ t.2.2.2.1) hxy
        have h3 : x.2.2 = y.2.2 := congrArg (fun t : Z5 ↦ t.2.2.2.2) hxy
        exact _root_.Prod.ext h1 (_root_.Prod.ext h2 h3))
      (RingCat.ofHom p3₁) (RingCat.ofHom p3₂) (RingCat.ofHom p3₃) fun E e hp₁₂ hp₁₃ ↦ ?_
    · exact ⟨RingCat.of ℤ, hZ0, RingCat.ofHom p3₁,
        RingCat.ofHom ((RingHom.id ℤ).prod ((RingHom.id ℤ).prod (RingHom.id ℤ))),
        RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)⟩
    · refine ⟨RingCat.ofHom ((p5₁.comp e.hom).prod ((p5₄.comp e.hom).prod (p5₅.comp e.hom))),
        RingCat.hom_ext (RingHom.ext fun x ↦ ?_)⟩
      have h12 : (e x).1 = (e x).2.1 := ConcreteCategory.congr_hom hp₁₂ x
      have h13 : (e x).1 = (e x).2.2.1 := ConcreteCategory.congr_hom hp₁₃ x
      exact _root_.Prod.ext rfl (_root_.Prod.ext h12 (_root_.Prod.ext h13 rfl))
  have ha_fac : FactorsThrough (regularQuotientsOfInitial RingCat.{0}) (a ≫ a') :=
    ⟨RingCat.of ℤ, hZ0, RingCat.ofHom p3₁,
      RingCat.ofHom ((RingHom.id ℤ).prod ((RingHom.id ℤ).prod (RingHom.id ℤ))),
      RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)⟩
  have hRow₂ : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) a a' := by
    refine ⟨?_, hReg_a'⟩
    refine zKernel_of_three_eq a a' ha_fac (fun x y hxy ↦ by
        have h1 : x.1 = y.1 := congrArg (_root_.Prod.fst : Z5 → ℤ) hxy
        have h2 : x.2.1 = y.2.1 := congrArg (fun t : Z5 ↦ t.2.2.1) hxy
        have h3 : x.2.2 = y.2.2 := congrArg (fun t : Z5 ↦ t.2.2.2.2) hxy
        exact _root_.Prod.ext h1 (_root_.Prod.ext h2 h3))
      (RingCat.ofHom p3₁) (RingCat.ofHom p3₂) (RingCat.ofHom p3₃) fun E e hp₁₂ hp₁₃ ↦ ?_
    refine ⟨RingCat.ofHom ((p5₁.comp e.hom).prod ((p5₃.comp e.hom).prod (p5₅.comp e.hom))),
      RingCat.hom_ext (RingHom.ext fun x ↦ ?_)⟩
    have h12 : (e x).1 = (e x).2.1 := ConcreteCategory.congr_hom hp₁₂ x
    have h14 : (e x).1 = (e x).2.2.2.1 := ConcreteCategory.congr_hom hp₁₃ x
    exact _root_.Prod.ext rfl (_root_.Prod.ext h12 (_root_.Prod.ext rfl (_root_.Prod.ext h14 rfl)))
  have hZ₀ : Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B ≅
      (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B') :=
    (RingCat.nonempty_zeroPart_iso_iff_ringChar_eq B B').mpr
      (ringChar_int_prod_eq_zero.trans ringChar_int_prod_eq_zero.symm)
  have hZ₁ : Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B' ≅
      (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B'') :=
    (RingCat.nonempty_zeroPart_iso_iff_ringChar_eq B' B'').mpr
      (ringChar_int_prod_eq_zero.trans ringChar_int_prod_eq_zero.symm)
  have hZ₂ : Nonempty ((zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj B'' ≅
      (zeroFunctor (regularQuotientsOfInitial RingCat.{0})).obj A'') :=
    (RingCat.nonempty_zeroPart_iso_iff_ringChar_eq B'' A'').mpr
      (ringChar_int_prod_eq_zero.trans ringChar_int_prod_eq_zero.symm)
  have huk : u ≫ k' = k ≫ a := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have huk' : u' ≫ k'' = k' ≫ a' := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have hfa : a ≫ f' = f ≫ b := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have hfa' : a' ≫ f'' = f' ≫ b' := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have hRow₃_lower : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) b b' :=
    nine_lemma_lower RingCat.isBournProtomodular huk huk' hfa hfa' hCol₁ hCol₂ hCol₃ hZ₀ hZ₁ hZ₂
      hRow₁ hRow₂
  have hRow₁_upper : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) u u' :=
    nine_lemma_upper RingCat.isBournProtomodular huk huk' hfa hfa' hCol₁ hCol₂ hCol₃ hZ₁ hZ₂
      hRow₂ hRow₃_lower
  have hRow₂_mid : IsShortZExact (regularQuotientsOfInitial RingCat.{0}) a a' :=
    nine_lemma_middle RingCat.isBournProtomodular huk huk' hfa hfa' hCol₁ hCol₂ hCol₃ hZ₁ hZ₂ ha_fac
      hRow₁_upper hRow₃_lower
  exact ⟨K, K', K'', A, A', A'', B, B', B'',
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    u, u', k, k', k'', a, a', f, f', f'', b, b',
    hnotZ2, hnotZ3, hnotZ2, hnotZ3, hnotZ5, hnotZ3, hnotZ2, hnotZ3, hnotZ2,
    hni_diag23, hni_proj32, hni_diag23, hni_k', hni_diag23, hni_a, hni_a',
    hni_proj32, hni_f', hni_proj32, hni_diag23, hni_proj32,
    huk, huk', hfa, hfa',
    hCol₁, hCol₂, hCol₃, hZ₀, hZ₁, hZ₂, ha_fac,
    hRow₁_upper, hRow₂_mid, hRow₃_lower⟩

end RingCounterexamples

end Papers.arxiv_2405_11038
