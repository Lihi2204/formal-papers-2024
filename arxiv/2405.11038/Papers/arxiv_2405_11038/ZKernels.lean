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
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Papers.arxiv_2405_11038.Context

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# $\mathcal{Z}$-Kernels and $\mathcal{Z}$-Cokernels (`arXiv:2405.11038`, Section 4)

This module formalizes the general categorical theory of $\mathcal{Z}$-kernels and
$\mathcal{Z}$-cokernels from Section 4 of Andrea Cappelletti and Andrea Montoli, *Homological
lemmas in a non-pointed context* (`arXiv:2405.11038`,
`non-pointed_hom_lemmas_revised.tex`).

For an object property $\mathcal{Z}$ in a category $\mathcal{C}$, a $\mathcal{Z}$-kernel (resp.
$\mathcal{Z}$-cokernel) is a kernel (resp. cokernel) relative to the ideal
$\mathcal{N}_{\mathcal{Z}}$ of morphisms factoring through $\mathcal{Z}$. When $\mathcal{Z}$ is a
zero subcategory, $\mathcal{Z}$-kernels are characterized by pullback squares against the counit
$\varepsilon_B \colon \mathsf{Z}(B) \rightarrowtail B$ and therefore always exist when pullbacks
exist. Along a pullback square whose right vertical arrow is inverted by $\mathsf{Z}$, parallel
arrows have isomorphic $\mathcal{Z}$-kernels; under Bourn protomodularity and regularity, a partial
converse holds for squares with a regular epimorphism on top, and a morphism inverted by
$\mathsf{Z}$ is a monomorphism if and only if its $\mathcal{Z}$-kernel is $\varepsilon_A$.

## Main declarations

- `Papers.arxiv_2405_11038.IsZKernel`, `Papers.arxiv_2405_11038.IsZCokernel`,
  `Papers.arxiv_2405_11038.IsZKernel.mono`, `Papers.arxiv_2405_11038.IsZCokernel.epi`,
  `Papers.arxiv_2405_11038.IsZKernel.uniqueIso`,
  `Papers.arxiv_2405_11038.IsZCokernel.uniqueIso`:
  $\mathcal{Z}$-kernels, $\mathcal{Z}$-cokernels, duality, monomorphy/epimorphy, and uniqueness up
  to unique isomorphism.
- `Papers.arxiv_2405_11038.isZKernel_of_isPullback`,
  `Papers.arxiv_2405_11038.IsZKernel.isPullback`,
  `Papers.arxiv_2405_11038.isZKernel_iff_isPullback`,
  `Papers.arxiv_2405_11038.zKernelObj`, `Papers.arxiv_2405_11038.zKernel`,
  `Papers.arxiv_2405_11038.isZKernel_zKernel`:
  pullback characterization and existence of $\mathcal{Z}$-kernels.
- `Papers.arxiv_2405_11038.IsZKernel.map`,
  `Papers.arxiv_2405_11038.IsZKernel.isIso_map_of_isPullback`,
  `Papers.arxiv_2405_11038.IsZKernel.isoOfIsPullback`:
  induced morphisms between $\mathcal{Z}$-kernels and the cube isomorphism theorem for pullbacks.
- `Papers.arxiv_2405_11038.IsZKernel.isPullback_of_commSq`,
  `Papers.arxiv_2405_11038.IsZKernel.isPullback_of_iso_comm`:
  partial converse to the pullback cube theorem in regular Bourn-protomodular categories.
- `Papers.arxiv_2405_11038.isZKernel_zeroCounit_of_mono`,
  `Papers.arxiv_2405_11038.mono_of_isZKernel_zeroCounit`,
  `Papers.arxiv_2405_11038.mono_iff_isZKernel_zeroCounit`,
  `Papers.arxiv_2405_11038.mono_iff_exists_iso_zeroCounit`:
  detection of monomorphisms via $\mathcal{Z}$-kernels for morphisms inverted by $\mathsf{Z}$.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 4, Definition (lines 224–235): `IsZKernel`, `IsZCokernel`, `IsZKernel.mono`,
  `IsZCokernel.epi`, `IsZKernel.uniqueIso`, `IsZCokernel.uniqueIso`, `isZKernel_op_iff`,
  `isZCokernel_op_iff`.
- Section 4, first Proposition (lines 238–249): `isZKernel_of_isPullback`, `IsZKernel.zeroLift`,
  `IsZKernel.isPullback`, `isZKernel_iff_isPullback`, `zKernelObj`, `zKernel`,
  `isZKernel_zKernel`, `isPullback_zKernel`.
- Section 4, second Proposition (`\label{cube kernels}`, lines 267–283): `IsZKernel.map`,
  `IsZKernel.isIso_map_of_isPullback`, `IsZKernel.isoOfIsPullback`, `zKernelIsoOfIsPullback`.
- Section 4, third Proposition (lines 287–300): `IsZKernel.isPullback_of_commSq`,
  `IsZKernel.isPullback_of_iso_comm`.
- Section 4, monomorphism detection (lines 302–309): `IsZKernel.isIso_zeroLift_of_mono`,
  `IsZKernel.isoZeroFunctorOfMono`, `isZKernel_zeroCounit_of_mono`, `mono_of_isZKernel_zeroCounit`,
  `mono_iff_isZKernel_zeroCounit`, `mono_iff_exists_iso_zeroCounit`.

## Formalization Notes

Formalization note on Section 4, third Proposition (lines 287–292): the source statement writes
"$\mathcal{Z}\text{-ker}(g)$ is isomorphic to $\mathcal{Z}\text{-ker}(f)$" without explicitly
naming the induced morphism, whereas the proof (line 295) invokes the canonical induced morphism
$\varphi$ being an isomorphism. An abstract isomorphism between the $\mathcal{Z}$-kernel objects
does not suffice (see `Papers.arxiv_2405_11038.exists_commSq_iso_zKernels_not_isPullback_ring`
in `Counterexamples.lean`), so `IsZKernel.isPullback_of_commSq` and
`IsZKernel.isPullback_of_iso_comm` require `IsIso` on the induced morphism $\varphi$ commuting with
the square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Papers.arxiv_2405_11038

universe u v

section ZKernelDef

variable {C : Type u} [Category.{v} C]

/-- A morphism `k : K ⟶ A` is a `Z`-kernel of `f : A ⟶ B` if `k ≫ f` factors through `Z` and
every morphism `e : E ⟶ A` such that `e ≫ f` factors through `Z` factors uniquely through `k`. -/
def IsZKernel (Z : ObjectProperty C) {K A B : C} (k : K ⟶ A) (f : A ⟶ B) : Prop :=
  FactorsThrough Z (k ≫ f) ∧
    ∀ ⦃E : C⦄ (e : E ⟶ A), FactorsThrough Z (e ≫ f) → ∃! φ : E ⟶ K, φ ≫ k = e

/-- Definitional characterization of `IsZKernel`. -/
@[grind =]
lemma isZKernel_iff (Z : ObjectProperty C) {K A B : C} (k : K ⟶ A) (f : A ⟶ B) :
    IsZKernel Z k f ↔
      FactorsThrough Z (k ≫ f) ∧
        ∀ ⦃E : C⦄ (e : E ⟶ A), FactorsThrough Z (e ≫ f) → ∃! φ : E ⟶ K, φ ≫ k = e :=
  Iff.rfl

/-- For a `Z`-kernel `k : K ⟶ A` of `f : A ⟶ B`, the composite `k ≫ f` factors through `Z`. -/
lemma IsZKernel.factorsThrough {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) : FactorsThrough Z (k ≫ f) :=
  hk.1

/-- Universal lift into a `Z`-kernel `k : K ⟶ A` of `f : A ⟶ B` from `e : E ⟶ A` with
`FactorsThrough Z (e ≫ f)`. -/
noncomputable def IsZKernel.lift {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {E : C} (e : E ⟶ A) (he : FactorsThrough Z (e ≫ f)) : E ⟶ K :=
  (hk.2 e he).choose

@[reassoc (attr := simp)]
lemma IsZKernel.lift_comp {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {E : C} (e : E ⟶ A) (he : FactorsThrough Z (e ≫ f)) :
    hk.lift e he ≫ k = e :=
  (hk.2 e he).choose_spec.1

/-- Every `Z`-kernel is a monomorphism. -/
lemma IsZKernel.mono {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) : Mono k where
  right_cancellation {E} g₁ g₂ h := by
    have he : FactorsThrough Z ((g₁ ≫ k) ≫ f) := by
      rw [Category.assoc]
      exact hk.factorsThrough.comp_left g₁
    exact (hk.2 (g₁ ≫ k) he).unique rfl h.symm

/-- Morphisms into a `Z`-kernel are determined by postcomposition with the kernel arrow. -/
lemma IsZKernel.hom_ext {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {E : C} {g₁ g₂ : E ⟶ K} (h : g₁ ≫ k = g₂ ≫ k) : g₁ = g₂ := by
  have := hk.mono
  exact (cancel_mono k).1 h

/-- Uniqueness characterization of `IsZKernel.lift`. -/
lemma IsZKernel.eq_lift_of_comp {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {E : C} {e : E ⟶ A} (he : FactorsThrough Z (e ≫ f))
    {φ : E ⟶ K} (hφ : φ ≫ k = e) : φ = hk.lift e he :=
  hk.hom_ext (hφ.trans (hk.lift_comp e he).symm)

/-- Canonical isomorphism between two `Z`-kernels of the same morphism `f : A ⟶ B`. -/
noncomputable def IsZKernel.uniqueIso {Z : ObjectProperty C} {K K' A B : C}
    {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f) (hk' : IsZKernel Z k' f) :
    K' ≅ K where
  hom := hk.lift k' hk'.factorsThrough
  inv := hk'.lift k hk.factorsThrough
  hom_inv_id := hk'.hom_ext (by simp)
  inv_hom_id := hk.hom_ext (by simp)

@[reassoc (attr := simp)]
lemma IsZKernel.uniqueIso_hom_comp {Z : ObjectProperty C} {K K' A B : C}
    {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f) (hk' : IsZKernel Z k' f) :
    (hk.uniqueIso hk').hom ≫ k = k' :=
  hk.lift_comp k' hk'.factorsThrough

@[reassoc (attr := simp)]
lemma IsZKernel.uniqueIso_inv_comp {Z : ObjectProperty C} {K K' A B : C}
    {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f) (hk' : IsZKernel Z k' f) :
    (hk.uniqueIso hk').inv ≫ k' = k :=
  hk'.lift_comp k hk.factorsThrough

/-- Uniqueness of the comparison isomorphism between two `Z`-kernels of `f`. -/
lemma IsZKernel.uniqueIso_uniq {Z : ObjectProperty C} {K K' A B : C}
    {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f) (hk' : IsZKernel Z k' f)
    (φ : K' ⟶ K) (hφ : φ ≫ k = k') : φ = (hk.uniqueIso hk').hom :=
  hk.hom_ext (by simp [hφ])

/-- Precomposing a `Z`-kernel with an isomorphism yields a `Z`-kernel. -/
lemma IsZKernel.of_iso_dom {Z : ObjectProperty C} {K K' A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) (e : K' ≅ K) : IsZKernel Z (e.hom ≫ k) f := by
  refine ⟨by rw [Category.assoc]; exact hk.factorsThrough.comp_left e.hom, fun E l hl ↦ ?_⟩
  refine ⟨hk.lift l hl ≫ e.inv, by simp, fun ψ hψ ↦ ?_⟩
  rw [Iso.eq_comp_inv]
  exact hk.eq_lift_of_comp hl (by simpa [Category.assoc] using hψ)

/-- Postcomposing the target morphism of a `Z`-kernel with an isomorphism preserves `Z`-kernels. -/
lemma IsZKernel.of_iso_cod {Z : ObjectProperty C} {K A B B' : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) (e : B ≅ B') : IsZKernel Z k (f ≫ e.hom) := by
  refine ⟨by rw [← Category.assoc]; exact hk.factorsThrough.comp_right e.hom, fun E l hl ↦ ?_⟩
  have hl' : FactorsThrough Z (l ≫ f) := by
    have h := hl.comp_right e.inv
    simpa [Category.assoc] using h
  exact hk.2 l hl'

/-- If `k ≫ m` is a `Z`-kernel of `f` and `m` is a monomorphism, then `k` is a `Z`-kernel of
`m ≫ f`. -/
lemma IsZKernel.of_mono_comp {Z : ObjectProperty C} {K M A B : C} {k : K ⟶ M} {m : M ⟶ A}
    {f : A ⟶ B} [Mono m] (hk : IsZKernel Z (k ≫ m) f) : IsZKernel Z k (m ≫ f) := by
  refine ⟨by rw [← Category.assoc]; exact hk.factorsThrough, fun E e he ↦ ?_⟩
  have he' : FactorsThrough Z ((e ≫ m) ≫ f) := by
    rwa [Category.assoc]
  refine ⟨hk.lift (e ≫ m) he', ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [← cancel_mono m, Category.assoc, hk.lift_comp]
  · exact hk.eq_lift_of_comp he' (by rw [← Category.assoc, hψ])

/-- If `j ≫ m = k` with `m` a monomorphism and `k` a `Z`-kernel of `f`, then `j` is a
`Z`-kernel of `m ≫ f`. -/
lemma IsZKernel.of_mono_fac {Z : ObjectProperty C} {K M A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {j : K ⟶ M} {m : M ⟶ A} [Mono m] (h : j ≫ m = k) :
    IsZKernel Z j (m ≫ f) := by
  rw [← h] at hk
  exact hk.of_mono_comp

/-- A morphism `q : B ⟶ Q` is a `Z`-cokernel of `f : A ⟶ B` if `f ≫ q` factors through `Z` and
every morphism `e : B ⟶ D` such that `f ≫ e` factors through `Z` factors uniquely through `q`. -/
def IsZCokernel (Z : ObjectProperty C) {A B Q : C} (f : A ⟶ B) (q : B ⟶ Q) : Prop :=
  FactorsThrough Z (f ≫ q) ∧
    ∀ ⦃D : C⦄ (e : B ⟶ D), FactorsThrough Z (f ≫ e) → ∃! φ : Q ⟶ D, q ≫ φ = e

/-- Definitional characterization of `IsZCokernel`. -/
@[grind =]
lemma isZCokernel_iff (Z : ObjectProperty C) {A B Q : C} (f : A ⟶ B) (q : B ⟶ Q) :
    IsZCokernel Z f q ↔
      FactorsThrough Z (f ≫ q) ∧
        ∀ ⦃D : C⦄ (e : B ⟶ D), FactorsThrough Z (f ≫ e) → ∃! φ : Q ⟶ D, q ≫ φ = e :=
  Iff.rfl

/-- `FactorsThrough` in the opposite category coincides with `FactorsThrough` in `C`. -/
lemma factorsThrough_op_iff (Z : ObjectProperty C) {A B : C} (f : A ⟶ B) :
    FactorsThrough Z.op f.op ↔ FactorsThrough Z f := by
  constructor
  · rintro ⟨z, hz, a, b, hab⟩
    exact ⟨z.unop, hz, b.unop, a.unop,
      Quiver.Hom.op_inj (by simpa [op_comp] using hab)⟩
  · rintro ⟨z, hz, a, b, hab⟩
    exact ⟨Opposite.op z, hz, b.op, a.op, by rw [← op_comp, hab]⟩

/-- A morphism `q : B ⟶ Q` is a `Z`-cokernel of `f : A ⟶ B` if and only if `q.op` is a
`Z.op`-kernel of `f.op`. -/
lemma isZKernel_op_iff (Z : ObjectProperty C) {A B Q : C} (f : A ⟶ B) (q : B ⟶ Q) :
    IsZKernel Z.op q.op f.op ↔ IsZCokernel Z f q := by
  rw [isZKernel_iff, isZCokernel_iff, ← op_comp, factorsThrough_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h D e he ↦ ?_, fun h E e he ↦ ?_⟩
  · obtain ⟨φ, hφ, huniq⟩ := h e.op
      ((factorsThrough_op_iff Z (f ≫ e)).mpr (by simpa [op_comp] using he))
    refine ⟨φ.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hφ), fun ψ hψ ↦ ?_⟩
    exact Quiver.Hom.op_inj (huniq ψ.op (by dsimp only; rw [← op_comp, hψ]))
  · obtain ⟨φ, hφ, huniq⟩ := h e.unop
      ((factorsThrough_op_iff Z (f ≫ e.unop)).mp (by simpa [op_comp] using he))
    refine ⟨φ.op, by dsimp only; rw [← op_comp, hφ, Quiver.Hom.op_unop], fun ψ hψ ↦ ?_⟩
    exact Quiver.Hom.unop_inj (huniq ψ.unop (Quiver.Hom.op_inj (by simpa [op_comp] using hψ)))

/-- A morphism `k : K ⟶ A` is a `Z`-kernel of `f : A ⟶ B` if and only if `k.op` is a
`Z.op`-cokernel of `f.op`. -/
lemma isZCokernel_op_iff (Z : ObjectProperty C) {K A B : C} (k : K ⟶ A) (f : A ⟶ B) :
    IsZCokernel Z.op f.op k.op ↔ IsZKernel Z k f := by
  rw [isZCokernel_iff, isZKernel_iff, ← op_comp, factorsThrough_op_iff]
  refine and_congr_right fun _ ↦ ⟨fun h E e he ↦ ?_, fun h D e he ↦ ?_⟩
  · obtain ⟨φ, hφ, huniq⟩ := h e.op
      ((factorsThrough_op_iff Z (e ≫ f)).mpr (by simpa [op_comp] using he))
    refine ⟨φ.unop, Quiver.Hom.op_inj (by simpa [op_comp] using hφ), fun ψ hψ ↦ ?_⟩
    exact Quiver.Hom.op_inj (huniq ψ.op (by dsimp only; rw [← op_comp, hψ]))
  · obtain ⟨φ, hφ, huniq⟩ := h e.unop
      ((factorsThrough_op_iff Z (e.unop ≫ f)).mp (by simpa [op_comp] using he))
    refine ⟨φ.op, by dsimp only; rw [← op_comp, hφ, Quiver.Hom.op_unop], fun ψ hψ ↦ ?_⟩
    exact Quiver.Hom.unop_inj (huniq ψ.unop (Quiver.Hom.op_inj (by simpa [op_comp] using hψ)))

/-- For a `Z`-cokernel `q : B ⟶ Q` of `f : A ⟶ B`, the composite `f ≫ q` factors through `Z`. -/
lemma IsZCokernel.factorsThrough {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) : FactorsThrough Z (f ≫ q) :=
  hq.1

/-- Universal descent out of a `Z`-cokernel `q : B ⟶ Q` of `f : A ⟶ B` for `e : B ⟶ D` with
`FactorsThrough Z (f ≫ e)`. -/
noncomputable def IsZCokernel.desc {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) {D : C} (e : B ⟶ D) (he : FactorsThrough Z (f ≫ e)) : Q ⟶ D :=
  (hq.2 e he).choose

@[reassoc (attr := simp)]
lemma IsZCokernel.comp_desc {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) {D : C} (e : B ⟶ D) (he : FactorsThrough Z (f ≫ e)) :
    q ≫ hq.desc e he = e :=
  (hq.2 e he).choose_spec.1

/-- Every `Z`-cokernel is an epimorphism. -/
lemma IsZCokernel.epi {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) : Epi q where
  left_cancellation {D} g₁ g₂ h := by
    have he : FactorsThrough Z (f ≫ q ≫ g₁) := by
      rw [← Category.assoc]
      exact hq.factorsThrough.comp_right g₁
    exact (hq.2 (q ≫ g₁) he).unique rfl h.symm

/-- Morphisms out of a `Z`-cokernel are determined by precomposition with the cokernel arrow. -/
lemma IsZCokernel.hom_ext {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) {D : C} {g₁ g₂ : Q ⟶ D} (h : q ≫ g₁ = q ≫ g₂) : g₁ = g₂ := by
  have := hq.epi
  exact (cancel_epi q).1 h

/-- Uniqueness characterization of `IsZCokernel.desc`. -/
lemma IsZCokernel.eq_desc_of_comp {Z : ObjectProperty C} {A B Q : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) {D : C} {e : B ⟶ D} (he : FactorsThrough Z (f ≫ e))
    {φ : Q ⟶ D} (hφ : q ≫ φ = e) : φ = hq.desc e he :=
  hq.hom_ext (hφ.trans (hq.comp_desc e he).symm)

/-- Canonical isomorphism between two `Z`-cokernels of the same morphism `f : A ⟶ B`. -/
noncomputable def IsZCokernel.uniqueIso {Z : ObjectProperty C} {A B Q Q' : C}
    {f : A ⟶ B} {q : B ⟶ Q} {q' : B ⟶ Q'} (hq : IsZCokernel Z f q) (hq' : IsZCokernel Z f q') :
    Q ≅ Q' where
  hom := hq.desc q' hq'.factorsThrough
  inv := hq'.desc q hq.factorsThrough
  hom_inv_id := hq.hom_ext (by simp)
  inv_hom_id := hq'.hom_ext (by simp)

@[reassoc (attr := simp)]
lemma IsZCokernel.comp_uniqueIso_hom {Z : ObjectProperty C} {A B Q Q' : C}
    {f : A ⟶ B} {q : B ⟶ Q} {q' : B ⟶ Q'} (hq : IsZCokernel Z f q) (hq' : IsZCokernel Z f q') :
    q ≫ (hq.uniqueIso hq').hom = q' :=
  hq.comp_desc q' hq'.factorsThrough

@[reassoc (attr := simp)]
lemma IsZCokernel.comp_uniqueIso_inv {Z : ObjectProperty C} {A B Q Q' : C}
    {f : A ⟶ B} {q : B ⟶ Q} {q' : B ⟶ Q'} (hq : IsZCokernel Z f q) (hq' : IsZCokernel Z f q') :
    q' ≫ (hq.uniqueIso hq').inv = q :=
  hq'.comp_desc q hq.factorsThrough

/-- Uniqueness of the comparison isomorphism between two `Z`-cokernels of `f`. -/
lemma IsZCokernel.uniqueIso_uniq {Z : ObjectProperty C} {A B Q Q' : C}
    {f : A ⟶ B} {q : B ⟶ Q} {q' : B ⟶ Q'} (hq : IsZCokernel Z f q) (hq' : IsZCokernel Z f q')
    (φ : Q ⟶ Q') (hφ : q ≫ φ = q') : φ = (hq.uniqueIso hq').hom :=
  hq.hom_ext (by simp [hφ])

/-- Postcomposing a `Z`-cokernel with an isomorphism yields a `Z`-cokernel. -/
lemma IsZCokernel.of_iso_cod {Z : ObjectProperty C} {A B Q Q' : C} {f : A ⟶ B} {q : B ⟶ Q}
    (hq : IsZCokernel Z f q) (e : Q ≅ Q') : IsZCokernel Z f (q ≫ e.hom) := by
  refine ⟨by rw [← Category.assoc]; exact hq.factorsThrough.comp_right e.hom, fun D l hl ↦ ?_⟩
  refine ⟨e.inv ≫ hq.desc l hl, by simp, fun ψ hψ ↦ ?_⟩
  rw [Iso.eq_inv_comp]
  exact hq.eq_desc_of_comp hl (by simpa [Category.assoc] using hψ)

end ZKernelDef

section PullbackCharacterization

variable {C : Type u} [Category.{v} C] {Z : ObjectProperty C} [IsZeroSubcategory Z]

/-- A pullback square `(k, χ, f, (zeroCounit Z).app B)` exhibits `k` as a `Z`-kernel of `f`. -/
theorem isZKernel_of_isPullback {K A B : C} {k : K ⟶ A} {χ : K ⟶ (zeroFunctor Z).obj B}
    {f : A ⟶ B} (hp : IsPullback k χ f ((zeroCounit Z).app B)) : IsZKernel Z k f := by
  refine ⟨(factorsThrough_iff_exists_zeroCounit Z (k ≫ f)).mpr ⟨χ, hp.w.symm⟩, fun E e he ↦ ?_⟩
  obtain ⟨χ', hχ'⟩ := (factorsThrough_iff_exists_zeroCounit Z (e ≫ f)).mp he
  have hmono : Mono k := hp.mono_fst_of_mono
  refine ⟨hp.lift e χ' hχ'.symm, hp.lift_fst e χ' hχ'.symm, fun θ hθ ↦ ?_⟩
  exact (cancel_mono k).1 (hθ.trans (hp.lift_fst e χ' hχ'.symm).symm)

/-- The canonical morphism `K ⟶ (zeroFunctor Z).obj B` witnessing that `k ≫ f` factors through
`Z` for a `Z`-kernel `k : K ⟶ A` of `f : A ⟶ B`. -/
noncomputable def IsZKernel.zeroLift {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) : K ⟶ (zeroFunctor Z).obj B :=
  ((factorsThrough_iff_exists_zeroCounit Z (k ≫ f)).mp hk.factorsThrough).choose

@[reassoc (attr := simp)]
lemma IsZKernel.zeroLift_comp_zeroCounit {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) : hk.zeroLift ≫ (zeroCounit Z).app B = k ≫ f :=
  ((factorsThrough_iff_exists_zeroCounit Z (k ≫ f)).mp hk.factorsThrough).choose_spec

/-- Uniqueness of the factorization through `(zeroCounit Z).app B` for a `Z`-kernel. -/
lemma IsZKernel.eq_zeroLift_of_comp {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) {χ : K ⟶ (zeroFunctor Z).obj B}
    (hχ : χ ≫ (zeroCounit Z).app B = k ≫ f) : χ = hk.zeroLift :=
  (cancel_mono ((zeroCounit Z).app B)).1 (hχ.trans hk.zeroLift_comp_zeroCounit.symm)

/-- Naturality of `IsZKernel.zeroLift` with respect to any commuting square. -/
@[reassoc]
lemma IsZKernel.comp_zeroLift_eq {K K' A A' B B' : C} {k : K ⟶ A} {f : A ⟶ B}
    {k' : K' ⟶ A'} {f' : A' ⟶ B'} (hk : IsZKernel Z k f) (hk' : IsZKernel Z k' f')
    {u : K ⟶ K'} {a : A ⟶ A'} {b : B ⟶ B'}
    (huk : u ≫ k' = k ≫ a) (haf : a ≫ f' = f ≫ b) :
    u ≫ hk'.zeroLift = hk.zeroLift ≫ (zeroFunctor Z).map b := by
  rw [← cancel_mono ((zeroCounit Z).app B'), Category.assoc, hk'.zeroLift_comp_zeroCounit,
    ← Category.assoc, huk, Category.assoc, haf, ← Category.assoc, ← hk.zeroLift_comp_zeroCounit,
    Category.assoc, Category.assoc, zeroCounit_naturality]

/-- Every `Z`-kernel `k : K ⟶ A` of `f : A ⟶ B` fits into a pullback square with `f` and
`(zeroCounit Z).app B`. -/
theorem IsZKernel.isPullback {K A B : C} {k : K ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f) :
    IsPullback k hk.zeroLift f ((zeroCounit Z).app B) := by
  refine IsPullback.mk' hk.zeroLift_comp_zeroCounit.symm (fun _ _ _ hφ _ ↦ hk.hom_ext hφ) ?_
  intro T a b hab
  have ha : FactorsThrough Z (a ≫ f) :=
    (factorsThrough_iff_exists_zeroCounit Z (a ≫ f)).mpr ⟨b, hab.symm⟩
  refine ⟨hk.lift a ha, hk.lift_comp a ha, ?_⟩
  rw [← cancel_mono ((zeroCounit Z).app B), Category.assoc, hk.zeroLift_comp_zeroCounit,
    ← Category.assoc, hk.lift_comp, hab]

/-- Variant of `IsZKernel.isPullback` for any explicit morphism `χ : K ⟶ (zeroFunctor Z).obj B`
satisfying `χ ≫ (zeroCounit Z).app B = k ≫ f`. -/
theorem IsZKernel.isPullback_of_comp {K A B : C} {k : K ⟶ A} {f : A ⟶ B} (hk : IsZKernel Z k f)
    {χ : K ⟶ (zeroFunctor Z).obj B} (hχ : χ ≫ (zeroCounit Z).app B = k ≫ f) :
    IsPullback k χ f ((zeroCounit Z).app B) := by
  rw [hk.eq_zeroLift_of_comp hχ]
  exact hk.isPullback

/-- A morphism `k : K ⟶ A` is a `Z`-kernel of `f : A ⟶ B` if and only if it is the pullback of
`(zeroCounit Z).app B` along `f`. -/
theorem isZKernel_iff_isPullback {K A B : C} {k : K ⟶ A} {f : A ⟶ B} :
    IsZKernel Z k f ↔ ∃ χ : K ⟶ (zeroFunctor Z).obj B, IsPullback k χ f ((zeroCounit Z).app B) :=
  ⟨fun hk ↦ ⟨hk.zeroLift, hk.isPullback⟩, fun ⟨_, hp⟩ ↦ isZKernel_of_isPullback hp⟩

variable (Z)

/-- Canonical `Z`-kernel object of `f : A ⟶ B` in a category with pullbacks, defined as the
pullback of `f` and `(zeroCounit Z).app B`. -/
noncomputable def zKernelObj [HasPullbacks C] {A B : C} (f : A ⟶ B) : C :=
  pullback f ((zeroCounit Z).app B)

/-- Definitional unfolding of `zKernelObj`. -/
lemma zKernelObj_def [HasPullbacks C] {A B : C} (f : A ⟶ B) :
    zKernelObj Z f = pullback f ((zeroCounit Z).app B) :=
  rfl

/-- Canonical `Z`-kernel morphism `zKernelObj Z f ⟶ A` of `f : A ⟶ B`. -/
noncomputable def zKernel [HasPullbacks C] {A B : C} (f : A ⟶ B) : zKernelObj Z f ⟶ A :=
  pullback.fst f ((zeroCounit Z).app B)

/-- Definitional unfolding of `zKernel`. -/
lemma zKernel_def [HasPullbacks C] {A B : C} (f : A ⟶ B) :
    zKernel Z f = pullback.fst f ((zeroCounit Z).app B) :=
  rfl

/-- The canonical morphism `zKernel Z f` is a `Z`-kernel of `f`. -/
theorem isZKernel_zKernel [HasPullbacks C] {A B : C} (f : A ⟶ B) :
    IsZKernel Z (zKernel Z f) f :=
  isZKernel_of_isPullback (IsPullback.of_hasPullback f ((zeroCounit Z).app B))

/-- The canonical pullback square exhibiting `zKernel Z f` as a `Z`-kernel of `f`. -/
theorem isPullback_zKernel [HasPullbacks C] {A B : C} (f : A ⟶ B) :
    IsPullback (zKernel Z f) (pullback.snd f ((zeroCounit Z).app B)) f ((zeroCounit Z).app B) :=
  IsPullback.of_hasPullback f ((zeroCounit Z).app B)

/-- The canonical `zeroLift` of `isZKernel_zKernel Z f` coincides with `pullback.snd`. -/
@[simp]
lemma zKernel_zeroLift [HasPullbacks C] {A B : C} (f : A ⟶ B) :
    (isZKernel_zKernel Z f).zeroLift = pullback.snd f ((zeroCounit Z).app B) :=
  ((isZKernel_zKernel Z f).eq_zeroLift_of_comp pullback.condition.symm).symm

end PullbackCharacterization

section InducedMapAndCube

variable {C : Type u} [Category.{v} C]

/-- Given a commutative square `f ≫ l = h ≫ g`, the unique induced morphism between `Z`-kernels
of `f` and `g`. -/
noncomputable def IsZKernel.map {Z : ObjectProperty C} {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) {h : A ⟶ E} {l : B ⟶ D}
    (w : f ≫ l = h ≫ g) : Kf ⟶ Kg :=
  hn.lift (k ≫ h) (by
    rw [Category.assoc, ← w, ← Category.assoc]
    exact hk.factorsThrough.comp_right l)

@[reassoc (attr := simp)]
lemma IsZKernel.map_comp {Z : ObjectProperty C} {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) {h : A ⟶ E} {l : B ⟶ D}
    (w : f ≫ l = h ≫ g) : hk.map hn w ≫ n = k ≫ h :=
  hn.lift_comp _ _

/-- Uniqueness of the induced morphism `IsZKernel.map`. -/
lemma IsZKernel.map_uniq {Z : ObjectProperty C} {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) {h : A ⟶ E} {l : B ⟶ D}
    (w : f ≫ l = h ≫ g) {φ : Kf ⟶ Kg} (hφ : φ ≫ n = k ≫ h) :
    φ = hk.map hn w :=
  hn.hom_ext (hφ.trans (hk.map_comp hn w).symm)

/-- The induced morphism on `Z`-kernels for an identity square is the identity. -/
@[simp]
lemma IsZKernel.map_id {Z : ObjectProperty C} {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) (w : f ≫ 𝟙 B = 𝟙 A ≫ f := by simp) :
    hk.map hk w = 𝟙 K :=
  (hk.map_uniq hk w (by simp)).symm

/-- Functoriality of `IsZKernel.map` under horizontal pasting of commutative squares. -/
lemma IsZKernel.map_comp_map {Z : ObjectProperty C}
    {K₁ K₂ K₃ A₁ B₁ A₂ B₂ A₃ B₃ : C}
    {k₁ : K₁ ⟶ A₁} {f₁ : A₁ ⟶ B₁} {k₂ : K₂ ⟶ A₂} {f₂ : A₂ ⟶ B₂}
    {k₃ : K₃ ⟶ A₃} {f₃ : A₃ ⟶ B₃}
    (hk₁ : IsZKernel Z k₁ f₁) (hk₂ : IsZKernel Z k₂ f₂) (hk₃ : IsZKernel Z k₃ f₃)
    {h₁ : A₁ ⟶ A₂} {l₁ : B₁ ⟶ B₂} {h₂ : A₂ ⟶ A₃} {l₂ : B₂ ⟶ B₃}
    (w₁ : f₁ ≫ l₁ = h₁ ≫ f₂) (w₂ : f₂ ≫ l₂ = h₂ ≫ f₃)
    (w₁₂ : f₁ ≫ (l₁ ≫ l₂) = (h₁ ≫ h₂) ≫ f₃ := by
      rw [← Category.assoc, w₁, Category.assoc, w₂, Category.assoc]) :
    hk₁.map hk₂ w₁ ≫ hk₂.map hk₃ w₂ = hk₁.map hk₃ w₁₂ :=
  hk₁.map_uniq hk₃ w₁₂ (by simp)

section ZeroSubcategoryCube

variable {Z : ObjectProperty C} [IsZeroSubcategory Z]

/-- In a pullback square `(f, h, l, g)`, the back face of the kernel cube is a pullback square. -/
theorem IsZKernel.isPullback_map_of_isPullback {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D} {h : A ⟶ E} {l : B ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) (hp : IsPullback f h l g) :
    IsPullback (hk.map hn hp.w) hk.zeroLift hn.zeroLift ((zeroFunctor Z).map l) := by
  have hPaste : IsPullback (k ≫ h) hk.zeroLift g ((zeroCounit Z).app B ≫ l) :=
    hk.isPullback.paste_horiz hp.flip
  rw [← hk.map_comp hn hp.w, ← zeroCounit_naturality Z l] at hPaste
  have hComm : hk.map hn hp.w ≫ hn.zeroLift = hk.zeroLift ≫ (zeroFunctor Z).map l :=
    hk.comp_zeroLift_eq hn (hk.map_comp hn hp.w) hp.w.symm
  exact hPaste.of_right hComm hn.isPullback

/-- In a pullback square `(f, h, l, g)` where `(zeroFunctor Z).map l` is an isomorphism, the
induced morphism between `Z`-kernels of `f` and `g` is an isomorphism. -/
theorem IsZKernel.isIso_map_of_isPullback {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D} {h : A ⟶ E} {l : B ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) (hp : IsPullback f h l g)
    (hZl : IsIso ((zeroFunctor Z).map l)) :
    IsIso (hk.map hn hp.w) :=
  (hk.isPullback_map_of_isPullback hn hp).isIso_fst_of_isIso

/-- Canonical isomorphism between `Z`-kernels of parallel arrows in a pullback square whose right
vertical morphism is inverted by `zeroFunctor Z`. -/
noncomputable def IsZKernel.isoOfIsPullback {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D} {h : A ⟶ E} {l : B ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) (hp : IsPullback f h l g)
    (hZl : IsIso ((zeroFunctor Z).map l)) : Kf ≅ Kg :=
  have := hk.isIso_map_of_isPullback hn hp hZl
  asIso (hk.map hn hp.w)

@[reassoc (attr := simp)]
lemma IsZKernel.isoOfIsPullback_hom_comp {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D} {h : A ⟶ E} {l : B ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) (hp : IsPullback f h l g)
    (hZl : IsIso ((zeroFunctor Z).map l)) :
    (hk.isoOfIsPullback hn hp hZl).hom ≫ n = k ≫ h :=
  hk.map_comp hn hp.w

@[reassoc (attr := simp)]
lemma IsZKernel.isoOfIsPullback_inv_comp_comp {Kf Kg A B E D : C}
    {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D} {h : A ⟶ E} {l : B ⟶ D}
    (hk : IsZKernel Z k f) (hn : IsZKernel Z n g) (hp : IsPullback f h l g)
    (hZl : IsIso ((zeroFunctor Z).map l)) :
    (hk.isoOfIsPullback hn hp hZl).inv ≫ k ≫ h = n := by
  rw [Iso.inv_comp_eq, hk.isoOfIsPullback_hom_comp]

/-- Partial converse to the pullback cube theorem in a regular Bourn-protomodular category: if
`f` is a regular epimorphism, `(zeroFunctor Z).map l` is an isomorphism, and the canonical induced
morphism between `Z`-kernels of `f` and `g` is an isomorphism, then the commutative square
`(f, h, l, g)` is a pullback square. -/
theorem IsZKernel.isPullback_of_commSq [Regular C] (hB : IsBournProtomodular C)
    {Kf Kg A B E D : C} {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D}
    {h : A ⟶ E} {l : B ⟶ D} (sq : CommSq f h l g) [IsRegularEpi f]
    (hZl : IsIso ((zeroFunctor Z).map l)) (hk : IsZKernel Z k f) (hn : IsZKernel Z n g)
    (hφ : IsIso (hk.map hn sq.w)) :
    IsPullback f h l g := by
  have hComm : hk.map hn sq.w ≫ hn.zeroLift = hk.zeroLift ≫ (zeroFunctor Z).map l :=
    hk.comp_zeroLift_eq hn (hk.map_comp hn sq.w) sq.w.symm
  have hBack : IsPullback (hk.map hn sq.w) hk.zeroLift hn.zeroLift ((zeroFunctor Z).map l) :=
    IsPullback.of_horiz_isIso ⟨hComm⟩
  have hPaste : IsPullback (k ≫ h) hk.zeroLift g ((zeroCounit Z).app B ≫ l) := by
    have hP := hBack.paste_horiz hn.isPullback
    rwa [hk.map_comp hn sq.w, zeroCounit_naturality Z l] at hP
  exact (hB.isPullback_of_left_isRegularEpi hk.isPullback ⟨sq.w.symm⟩ hPaste).flip

/-- Variant of `IsZKernel.isPullback_of_commSq` taking an explicit isomorphism `e : Kf ≅ Kg`
commuting with the `Z`-kernels (`e.hom ≫ n = k ≫ h`). -/
theorem IsZKernel.isPullback_of_iso_comm [Regular C] (hB : IsBournProtomodular C)
    {Kf Kg A B E D : C} {k : Kf ⟶ A} {f : A ⟶ B} {n : Kg ⟶ E} {g : E ⟶ D}
    {h : A ⟶ E} {l : B ⟶ D} (sq : CommSq f h l g) [IsRegularEpi f]
    (hZl : IsIso ((zeroFunctor Z).map l)) (hk : IsZKernel Z k f) (hn : IsZKernel Z n g)
    (e : Kf ≅ Kg) (he : e.hom ≫ n = k ≫ h) :
    IsPullback f h l g := by
  have heq : e.hom = hk.map hn sq.w := hk.map_uniq hn sq.w he
  have hφ : IsIso (hk.map hn sq.w) := by
    rw [← heq]
    infer_instance
  exact hk.isPullback_of_commSq hB sq hZl hn hφ

end ZeroSubcategoryCube

/-- Specialization of `IsZKernel.isoOfIsPullback` to the canonical `Z`-kernel objects
`zKernelObj Z f` and `zKernelObj Z g`. -/
noncomputable def zKernelIsoOfIsPullback (Z : ObjectProperty C) [IsZeroSubcategory Z]
    [HasPullbacks C] {A B E D : C} {f : A ⟶ B} {h : A ⟶ E} {l : B ⟶ D} {g : E ⟶ D}
    (hp : IsPullback f h l g) (hZl : IsIso ((zeroFunctor Z).map l)) :
    zKernelObj Z f ≅ zKernelObj Z g :=
  (isZKernel_zKernel Z f).isoOfIsPullback (isZKernel_zKernel Z g) hp hZl

end InducedMapAndCube

section MonoDetection

variable {C : Type u} [Category.{v} C] {Z : ObjectProperty C} [IsZeroSubcategory Z]

/-- For a `Z`-kernel `k : K ⟶ A` of a monomorphism `f : A ⟶ B`, the canonical lift
`hk.zeroLift : K ⟶ (zeroFunctor Z).obj B` is an isomorphism. -/
lemma IsZKernel.isIso_zeroLift_of_mono {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) [Mono f] : IsIso hk.zeroLift := by
  have hMono : Mono hk.zeroLift := hk.isPullback.mono_snd_of_mono
  have hStrong : StrongEpi hk.zeroLift :=
    strongEpi_of_mem_codomain Z hk.zeroLift (zeroFunctor_obj_mem Z B)
  exact isIso_of_mono_of_strongEpi hk.zeroLift

/-- For a `Z`-kernel `k : K ⟶ A` of a monomorphism `f : A ⟶ B`, the canonical isomorphism
`K ≅ (zeroFunctor Z).obj A` over `A`. -/
noncomputable def IsZKernel.isoZeroFunctorOfMono {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) [Mono f] : K ≅ (zeroFunctor Z).obj A :=
  have := hk.isIso_zeroLift_of_mono
  have := isIso_zeroFunctor_map_of_mono Z f
  asIso hk.zeroLift ≪≫ (asIso ((zeroFunctor Z).map f)).symm

@[reassoc (attr := simp)]
lemma IsZKernel.isoZeroFunctorOfMono_hom_comp {K A B : C} {k : K ⟶ A} {f : A ⟶ B}
    (hk : IsZKernel Z k f) [Mono f] :
    (hk.isoZeroFunctorOfMono).hom ≫ (zeroCounit Z).app A = k := by
  have := hk.isIso_zeroLift_of_mono
  have := isIso_zeroFunctor_map_of_mono Z f
  rw [← cancel_mono f, Category.assoc]
  dsimp [IsZKernel.isoZeroFunctorOfMono]
  rw [Category.assoc]
  calc
    hk.zeroLift ≫ inv ((zeroFunctor Z).map f) ≫ (zeroCounit Z).app A ≫ f
        = hk.zeroLift ≫ inv ((zeroFunctor Z).map f) ≫
            ((zeroFunctor Z).map f ≫ (zeroCounit Z).app B) := by
          rw [zeroCounit_naturality]
    _ = hk.zeroLift ≫ (zeroCounit Z).app B := by
          rw [IsIso.inv_hom_id_assoc]
    _ = k ≫ f := hk.zeroLift_comp_zeroCounit

/-- For any monomorphism `f : A ⟶ B`, the counit `(zeroCounit Z).app A` is a `Z`-kernel of `f`.
-/
theorem isZKernel_zeroCounit_of_mono {A B : C} (f : A ⟶ B) [Mono f] :
    IsZKernel Z ((zeroCounit Z).app A) f := by
  have := isIso_zeroFunctor_map_of_mono Z f
  exact isZKernel_of_isPullback
    (IsPullback.of_vert_isIso_mono ⟨(zeroCounit_naturality Z f).symm⟩)

/-- In a category with pullbacks satisfying `IsBournProtomodular C`, if `(zeroFunctor Z).map f` is
an isomorphism and `(zeroCounit Z).app A` is a `Z`-kernel of `f`, then `f` is a monomorphism. -/
theorem mono_of_isZKernel_zeroCounit [HasPullbacks C] (hB : IsBournProtomodular C)
    {A B : C} (f : A ⟶ B) (hZf : IsIso ((zeroFunctor Z).map f))
    (hk : IsZKernel Z ((zeroCounit Z).app A) f) : Mono f := by
  have hLift : hk.zeroLift = (zeroFunctor Z).map f :=
    (hk.eq_zeroLift_of_comp (zeroCounit_naturality Z f)).symm
  have hp : IsPullback ((zeroCounit Z).app A) ((zeroFunctor Z).map f) f ((zeroCounit Z).app B) := by
    rw [← hLift]
    exact hk.isPullback
  exact hB.mono_of_isPullback hp

/-- In a category with pullbacks satisfying `IsBournProtomodular C`, a morphism `f : A ⟶ B`
inverted by `zeroFunctor Z` is a monomorphism if and only if `(zeroCounit Z).app A` is a
`Z`-kernel of `f`. -/
theorem mono_iff_isZKernel_zeroCounit [HasPullbacks C] (hB : IsBournProtomodular C)
    {A B : C} (f : A ⟶ B) (hZf : IsIso ((zeroFunctor Z).map f)) :
    Mono f ↔ IsZKernel Z ((zeroCounit Z).app A) f :=
  ⟨fun _ ↦ isZKernel_zeroCounit_of_mono f, fun hk ↦ mono_of_isZKernel_zeroCounit hB f hZf hk⟩

/-- In a category with pullbacks satisfying `IsBournProtomodular C`, for a morphism `f : A ⟶ B`
inverted by `zeroFunctor Z` with a `Z`-kernel `k : K ⟶ A`, `f` is a monomorphism if and only if
`k` is isomorphic over `A` to `(zeroCounit Z).app A`. -/
theorem mono_iff_exists_iso_zeroCounit [HasPullbacks C] (hB : IsBournProtomodular C)
    {K A B : C} {k : K ⟶ A} {f : A ⟶ B} (hZf : IsIso ((zeroFunctor Z).map f))
    (hk : IsZKernel Z k f) :
    Mono f ↔ ∃ e : K ≅ (zeroFunctor Z).obj A, e.hom ≫ (zeroCounit Z).app A = k := by
  constructor
  · intro _
    exact ⟨hk.isoZeroFunctorOfMono, hk.isoZeroFunctorOfMono_hom_comp⟩
  · rintro ⟨e, he⟩
    have hEq : (zeroCounit Z).app A = e.inv ≫ k := (Iso.eq_inv_comp e).mpr he
    have hkε : IsZKernel Z ((zeroCounit Z).app A) f := by
      rw [hEq]
      exact hk.of_iso_dom e.symm
    exact mono_of_isZKernel_zeroCounit hB f hZf hkε

end MonoDetection

end Papers.arxiv_2405_11038
