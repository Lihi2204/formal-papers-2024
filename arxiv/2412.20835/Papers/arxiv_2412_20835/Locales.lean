module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Isaev, "A Constructive Approach to
   Complete Spaces", arXiv:2412.20835 (v1), https://arxiv.org/abs/2412.20835. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Frame.Regular
public import Mathlib.Topology.Category.Locale
public import Papers.arxiv_2412_20835.StrongCompletion

/-!
# Locales, Points of a Locale, Regular and Proper Locales, and Full Faithfulness

This module formalizes the localic precover and cover space constructions in the first half of the
section on locales, establishing the precover structure on the space of points $P(M)$ of a locale
$M$, the Galois connection $\varepsilon^* \dashv \varepsilon_*$, characterizations of Cauchy covers
and cover neighborhoods in $P(M)$, the point functor $P : \mathbf{Loc} \to \mathbf{Precov}$,
strong completeness of $P(M)$ for regular locales, proper locales and properness of $P(M)$, and
full faithfulness of $P$ from proper locales to regular locales under standard Lean axioms.

All structural proofs (the precover axioms on $P(M)$, cover neighborhood extraction, functoriality,
strong regularity, separatedness, strong completeness for regular locales, properness transfer, and
the bijection $\mathbf{Loc}(M, N) \cong \mathbf{Cov}(P(M), P(N))$ for proper $M$ and regular $N$)
follow the paper's constructive arguments directly using completely prime filters and weakly Cauchy
filters.

## Main declarations

- `Papers.«arxiv-2412.20835».localeFrameHom`, `Papers.«arxiv-2412.20835».localeHomOfFrameHom`,
  `Papers.«arxiv-2412.20835».localeFrameHomEquiv`: correspondence between locale morphisms
  `M ⟶ N` and contravariant frame homomorphisms `FrameHom N M`.
- `Papers.«arxiv-2412.20835».LocalePoint`, `Papers.«arxiv-2412.20835».LocalePoint.equivPT`,
  `Papers.«arxiv-2412.20835».localeEpsUpper`, `Papers.«arxiv-2412.20835».localeEpsLower`,
  `Papers.«arxiv-2412.20835».gc_localeEpsUpper_localeEpsLower`: the space $P(M)$ of points
  (completely prime filters) of a locale `M`, its equivalence with `Locale.PT M`, and the adjoint
  maps $\varepsilon^* \dashv \varepsilon_*$.
- `Papers.«arxiv-2412.20835».instPrecoverSpaceLocalePoint`,
  `Papers.«arxiv-2412.20835».isCauchyCover_image_localeEpsUpper`,
  `Papers.«arxiv-2412.20835».isCauchyCover_localePoint_iff_exists_refines`,
  `Papers.«arxiv-2412.20835».isCauchyCover_localePoint_iff_exists_eq_of_subset_range`,
  `Papers.«arxiv-2412.20835».not_exists_sSup_eq_top_and_eq_image_localeEpsUpper_opens_real`:
  precover space structure on $P(M)$, basic open Cauchy covers, sharp refinement characterization,
  exact-equality characterization for basic open families, and the real-line counterexample to
  literal forward equality for arbitrary Cauchy covers.
- `Papers.«arxiv-2412.20835».exists_localeEpsUpper_subset_of_isCoverNhds`,
  `Papers.«arxiv-2412.20835».localePointMap`, `Papers.«arxiv-2412.20835».isCoverMap_localePointMap`,
  `Papers.«arxiv-2412.20835».localeToPrecov`: cover neighborhoods in $P(M)$ and the point functor
  $P : \mathbf{Loc} \to \mathbf{Precov}$.
- `Papers.«arxiv-2412.20835».instCoverSpaceLocalePoint`,
  `Papers.«arxiv-2412.20835».instIsStronglyRegularCoverLocalePoint`,
  `Papers.«arxiv-2412.20835».instIsSeparatedCoverLocalePoint`,
  `Papers.«arxiv-2412.20835».localePointOfWeaklyCauchyFilter`,
  `Papers.«arxiv-2412.20835».instIsStronglyCompleteCoverLocalePoint`,
  `Papers.«arxiv-2412.20835».toTopologicalSpace_localePoint_eq_induced_equivPT`: strong
  completeness of $P(M)$ for regular locales and topological identification with `Locale.PT M`.
- `Papers.«arxiv-2412.20835».IsProperLocale`,
  `Papers.«arxiv-2412.20835».instIsProperPrecoverLocalePoint`,
  `Papers.«arxiv-2412.20835».isProperLocale_iff_forall_localeEpsUpper_eq_empty`,
  `Papers.«arxiv-2412.20835».localePointMap_injective`,
  `Papers.«arxiv-2412.20835».frameHomOfLocalePointCoverMap`,
  `Papers.«arxiv-2412.20835».localeHomEquivCoverMap`,
  `Papers.«arxiv-2412.20835».properRegLocaleToProperStrongComplCovFullyFaithful`: proper locales,
  properness of $P(M)$, and the bijection $\mathbf{Loc}(M, N) \simeq \mathbf{Cov}(P(M), P(N))$
  together with full faithfulness on proper regular locales.

## Source correspondence

Corresponds to the first half of Section 7 (`\label{sec:locales}`, lines 1431–1677) of
`cover-spaces.tex` in `arXiv:2412.20835v1`:
- Frames, locales, completely prime filters $P(M)$, $\varepsilon^* \dashv \varepsilon_*$, and the
  precover space $(P(M), \mathcal{C}_{P(M)})$: lines 1438–1466.
- Characterization of Cauchy covers in $P(M)$ (`\label{lem:locale-cauchy}`): lines 1470–1480.
- Cover neighborhoods in $P(M)$ (`\label{lem:locale-cover-neighborhood}`) and the functor
  $P : \mathbf{Loc} \to \mathbf{Precov}$: lines 1484–1503.
- Pseudocomplement, rather-below relation, regular locales, and strong completeness of $P(M)$
  (`\label{prop:locale-regular}`): lines 1504–1563.
- Proper locales, properness of $P(M)$ (`\label{prop:locale-cover-proper}`), characterization of
  proper locales (`\label{lem:locale-proper}`), and full faithfulness
  (`\label{prop:locale-ff}`): lines 1565–1676.

## Formalization notes

In `arXiv:2412.20835v1`, Lemma 7.2 (`\label{lem:locale-cauchy}`, `cover-spaces.tex` lines
1470–1480) states that a collection $D$ of subsets of $P(M)$ is a Cauchy cover if and only if
$D = \{ \varepsilon^*(a) \mid a \in C \}$ for some $C \subseteq O_M$ with $\bigvee C = \top$; its
proof sets $D' = \{ \varepsilon_*(U) \mid U \in D \}$ and concludes $D = \{ \varepsilon^*(a) \mid
a \in D' \}$. While the backward implication holds unconditionally
(`isCauchyCover_image_localeEpsUpper`) and is the only direction invoked downstream in the paper
(lines 1522, 1551, 1634, and 1667), literal set equality in the forward direction does not hold for
arbitrary Cauchy covers because the counit satisfies $\varepsilon^*(\varepsilon_*(U)) \subseteq U$
rather than equality when $U \notin \mathrm{range}(\varepsilon^*)$. For example, on
$M = \mathrm{Locale.of}(\mathcal{O}(\mathbb{R}))$, $D = \{ \{\mathrm{pt}_0\}, P(M) \}$ is a Cauchy
cover containing the non-open singleton $\{\mathrm{pt}_0\} \notin \mathrm{range}(\varepsilon^*)$
(`not_exists_sSup_eq_top_and_eq_image_localeEpsUpper_opens_real`). We formalize the unconditional
backward direction, the sharp refinement equivalence
`isCauchyCover_localePoint_iff_exists_refines` (`Refines (localeEpsUpper '' C) D`), the exact
equality equivalence `isCauchyCover_localePoint_iff_exists_eq_of_subset_range` when
`D ⊆ Set.range localeEpsUpper`, and the counterexample on $\mathcal{O}(\mathbb{R})$.
-/

public section

namespace Papers.arxiv_2412_20835

open CategoryTheory Opposite Order Set Topology

universe u

/-! ### Locale morphisms and contravariant frame homomorphisms -/

/-- Extract the underlying contravariant frame homomorphism $f^* : O_N \to O_M$ from a morphism of
locales `f : M ⟶ N`. -/
def localeFrameHom {M N : Locale.{u}} (f : M ⟶ N) : FrameHom N M := f.unop.hom
/-- Definitional formula for `localeFrameHom`. -/
theorem localeFrameHom_def {M N : Locale.{u}} (f : M ⟶ N) :
    localeFrameHom f = f.unop.hom := by rfl
/-- The frame homomorphism underlying the identity locale morphism is the identity `FrameHom`. -/
@[simp] theorem localeFrameHom_id (M : Locale.{u}) :
    localeFrameHom (𝟙 M) = FrameHom.id M := by rfl
/-- Evaluation of `localeFrameHom (𝟙 M)` on an open `a : M`. -/
theorem localeFrameHom_id_apply (M : Locale.{u}) (a : M) :
    localeFrameHom (𝟙 M) a = a := by rfl
/-- Contravariant composition law $(f \gg g)^* = f^* \circ g^*$ for `localeFrameHom`. -/
@[simp] theorem localeFrameHom_comp {M N K : Locale.{u}} (f : M ⟶ N) (g : N ⟶ K) :
    localeFrameHom (f ≫ g) = (localeFrameHom f).comp (localeFrameHom g) := by rfl
/-- Pointwise evaluation of `localeFrameHom (f ≫ g)`. -/
theorem localeFrameHom_comp_apply {M N K : Locale.{u}} (f : M ⟶ N) (g : N ⟶ K) (a : K) :
    localeFrameHom (f ≫ g) a = localeFrameHom f (localeFrameHom g a) := by rfl

/-- Construct a morphism of locales `M ⟶ N` from a contravariant frame homomorphism
`φ : FrameHom N M`. -/
def localeHomOfFrameHom {M N : Locale.{u}} (φ : FrameHom N M) : M ⟶ N :=
  (ConcreteCategory.ofHom (C := Frm.{u}) (X := N.unop) (Y := M.unop) φ).op
/-- Definitional formula for `localeHomOfFrameHom`. -/
theorem localeHomOfFrameHom_def {M N : Locale.{u}} (φ : FrameHom N M) :
    localeHomOfFrameHom φ =
      (ConcreteCategory.ofHom (C := Frm.{u}) (X := N.unop) (Y := M.unop) φ).op := by rfl
/-- Extracting the frame homomorphism from `localeHomOfFrameHom φ` recovers `φ`. -/
@[simp] theorem localeFrameHom_localeHomOfFrameHom {M N : Locale.{u}} (φ : FrameHom N M) :
    localeFrameHom (localeHomOfFrameHom φ) = φ := by rfl
/-- Rebuilding a locale morphism from `localeFrameHom f` recovers `f`. -/
@[simp] theorem localeHomOfFrameHom_localeFrameHom {M N : Locale.{u}} (f : M ⟶ N) :
    localeHomOfFrameHom (localeFrameHom f) = f := by rfl
/-- The identity frame homomorphism induces the identity locale morphism. -/
@[simp] theorem localeHomOfFrameHom_id (M : Locale.{u}) :
    localeHomOfFrameHom (FrameHom.id M) = 𝟙 M := by rfl
/-- Contravariant functoriality of `localeHomOfFrameHom` under frame homomorphism composition. -/
@[simp] theorem localeHomOfFrameHom_comp {M N K : Locale.{u}} (φ : FrameHom N M)
    (ψ : FrameHom K N) :
    localeHomOfFrameHom (φ.comp ψ) = localeHomOfFrameHom φ ≫ localeHomOfFrameHom ψ := by rfl

/-- Two locale morphisms are equal when their underlying frame homomorphisms agree pointwise. -/
theorem localeHom_ext {M N : Locale.{u}} {f g : M ⟶ N}
    (h : ∀ a : N, localeFrameHom f a = localeFrameHom g a) : f = g :=
  Quiver.Hom.unop_inj (Frm.hom_ext (DFunLike.ext _ _ h))
/-- Characterization of equality of locale morphisms via equality of `localeFrameHom`. -/
theorem localeHom_ext_iff {M N : Locale.{u}} {f g : M ⟶ N} :
    f = g ↔ localeFrameHom f = localeFrameHom g :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ localeHom_ext fun a ↦ congrArg (fun φ ↦ φ a) h⟩

/-- Canonical equivalence `(M ⟶ N) ≃ FrameHom N M` between locale morphisms and contravariant
frame homomorphisms. -/
def localeFrameHomEquiv (M N : Locale.{u}) : (M ⟶ N) ≃ FrameHom N M where
  toFun := localeFrameHom
  invFun := localeHomOfFrameHom
  left_inv := localeHomOfFrameHom_localeFrameHom
  right_inv := localeFrameHom_localeHomOfFrameHom
/-- Applying `localeFrameHomEquiv` evaluates `localeFrameHom`. -/
@[simp] theorem localeFrameHomEquiv_apply {M N : Locale.{u}} (f : M ⟶ N) :
    localeFrameHomEquiv M N f = localeFrameHom f := by rfl
/-- Applying `(localeFrameHomEquiv M N).symm` evaluates `localeHomOfFrameHom`. -/
@[simp] theorem localeFrameHomEquiv_symm_apply {M N : Locale.{u}} (φ : FrameHom N M) :
    (localeFrameHomEquiv M N).symm φ = localeHomOfFrameHom φ := by rfl

/-- Transfer `Order.IsSpatial` from a frame `L` to the bundled locale `Locale.of L`. -/
scoped instance instIsSpatialLocaleOf (L : Type u) [Order.Frame L] [h : Order.IsSpatial L] :
    Order.IsSpatial (Locale.of L) := h
/-- Transfer `Order.IsRegularFrame` from a frame `L` to the bundled locale `Locale.of L`. -/
scoped instance instIsRegularFrameLocaleOf (L : Type u) [Order.Frame L]
    [h : Order.IsRegularFrame L] : Order.IsRegularFrame (Locale.of L) := h

/-! ### Points $P(M)$ of a locale and the Galois connection $\varepsilon^* \dashv \varepsilon_*$ -/

/-- A point of a locale `M`, represented as a completely prime filter in its frame of opens `M`.
Wrapping `Order.CompletelyPrimeFilter M` equips $P(M)$ with dedicated `SetLike`, `PrecoverSpace`,
and `CoverSpace` instances without orphan instances. -/
structure LocalePoint (M : Locale.{u}) : Type u where
  /-- Construct a locale point from a bundled completely prime filter. -/
  ofCompletelyPrimeFilter ::
  /-- The underlying completely prime filter of opens of `M`. -/
  toCompletelyPrimeFilter : Order.CompletelyPrimeFilter M

/-- `LocalePoint M` is a `SetLike` family of subsets of the frame of opens `M`. -/
instance instSetLikeLocalePoint (M : Locale.{u}) : SetLike (LocalePoint M) M where
  coe F := (F.toCompletelyPrimeFilter : Set M)
  coe_injective F G h := by cases F; cases G; congr; exact SetLike.coe_injective h

/-- Partial order on `LocalePoint M` by inclusion of sets of opens. -/
instance instPartialOrderLocalePoint (M : Locale.{u}) : PartialOrder (LocalePoint M) :=
  PartialOrder.lift (fun F : LocalePoint M ↦ (F : Set M)) SetLike.coe_injective

namespace LocalePoint
variable {M : Locale.{u}}

/-- Two points of a locale `M` are equal iff they contain the same opens of `M`. -/
@[ext] theorem ext {F G : LocalePoint M} (h : ∀ a : M, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h
/-- Coercing `F.toCompletelyPrimeFilter` to `Set M` agrees with coercing `F`. -/
@[simp] theorem coe_toCompletelyPrimeFilter (F : LocalePoint M) :
    (F.toCompletelyPrimeFilter : Set M) = (F : Set M) := by rfl
/-- Membership in `F.toCompletelyPrimeFilter` is equivalent to membership in `F`. -/
@[simp] theorem mem_toCompletelyPrimeFilter_iff {F : LocalePoint M} {a : M} :
    a ∈ F.toCompletelyPrimeFilter ↔ a ∈ F := Iff.rfl
/-- Membership in `ofCompletelyPrimeFilter F` reduces to membership in `F`. -/
@[simp] theorem mem_ofCompletelyPrimeFilter {F : Order.CompletelyPrimeFilter M} {a : M} :
    a ∈ ofCompletelyPrimeFilter F ↔ a ∈ F := Iff.rfl

/-- Construct a point of `M` from a subset `F : Set M` and a proof that `F` is a completely prime
filter. -/
def ofSet (F : Set M) (hF : Order.IsCompletelyPrimeFilter F) : LocalePoint M :=
  ⟨Order.CompletelyPrimeFilter.ofSet F hF⟩
/-- Definitional formula for `LocalePoint.ofSet`. -/
theorem ofSet_def (F : Set M) (hF : Order.IsCompletelyPrimeFilter F) :
    ofSet F hF = ⟨Order.CompletelyPrimeFilter.ofSet F hF⟩ := by rfl
/-- Coercing `LocalePoint.ofSet F hF` to `Set M` recovers `F`. -/
@[simp] theorem coe_ofSet (F : Set M) (hF : Order.IsCompletelyPrimeFilter F) :
    (ofSet F hF : Set M) = F := Order.CompletelyPrimeFilter.coe_ofSet F hF
/-- Membership in `LocalePoint.ofSet F hF` is membership in `F`. -/
@[simp] theorem mem_ofSet {F : Set M} (hF : Order.IsCompletelyPrimeFilter F) {a : M} :
    a ∈ ofSet F hF ↔ a ∈ F := Order.CompletelyPrimeFilter.mem_ofSet hF

/-- Every locale point `F` is a completely prime filter of opens. -/
theorem isCompletelyPrimeFilter (F : LocalePoint M) :
    Order.IsCompletelyPrimeFilter (F : Set M) :=
  F.toCompletelyPrimeFilter.isCompletelyPrimeFilter
/-- Every locale point contains the top open `⊤`. -/
@[simp] theorem top_mem (F : LocalePoint M) : (⊤ : M) ∈ F := F.toCompletelyPrimeFilter.top_mem
/-- No locale point contains the bottom open `⊥`. -/
@[simp] theorem bot_notMem (F : LocalePoint M) : (⊥ : M) ∉ F :=
  F.toCompletelyPrimeFilter.bot_notMem
/-- Locale points are closed under binary meets. -/
theorem inf_mem (F : LocalePoint M) {a b : M} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F :=
  F.toCompletelyPrimeFilter.inf_mem ha hb
/-- Locale points are upward-closed in the frame of opens. -/
theorem mem_of_le (F : LocalePoint M) {a b : M} (ha : a ∈ F) (hab : a ≤ b) : b ∈ F :=
  F.toCompletelyPrimeFilter.mem_of_le ha hab
/-- Complete primality of a locale point: if `sSup S ∈ F`, some open in `S` belongs to `F`. -/
theorem exists_mem_of_sSup_mem (F : LocalePoint M) {S : Set M} (hS : sSup S ∈ F) :
    ∃ a ∈ S, a ∈ F := F.toCompletelyPrimeFilter.exists_mem_of_sSup_mem hS
/-- A binary meet of opens belongs to `F` iff both opens belong to `F`. -/
@[simp] theorem inf_mem_iff (F : LocalePoint M) {a b : M} : a ⊓ b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  F.toCompletelyPrimeFilter.inf_mem_iff
/-- A set supremum `sSup S` belongs to `F` iff some element of `S` belongs to `F`. -/
@[simp] theorem sSup_mem_iff (F : LocalePoint M) {S : Set M} : sSup S ∈ F ↔ ∃ a ∈ S, a ∈ F :=
  F.toCompletelyPrimeFilter.sSup_mem_iff
/-- An indexed supremum `⨆ i, f i` belongs to `F` iff `f i ∈ F` for some index `i`. -/
@[simp] theorem iSup_mem_iff {ι : Sort*} (F : LocalePoint M) {f : ι → M} :
    (⨆ i, f i) ∈ F ↔ ∃ i, f i ∈ F := by rw [← sSup_range, F.sSup_mem_iff]; simp
/-- A bounded indexed supremum belongs to `F` iff some indexed term belongs to `F`. -/
theorem biSup_mem_iff {ι : Sort*} {p : ι → Prop} (F : LocalePoint M) {f : ∀ i, p i → M} :
    (⨆ (i) (hi : p i), f i hi) ∈ F ↔ ∃ i, ∃ hi : p i, f i hi ∈ F := by simp
/-- A binary join `a ⊔ b` belongs to `F` iff `a ∈ F` or `b ∈ F`. -/
@[simp] theorem sup_mem_iff (F : LocalePoint M) {a b : M} : a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F := by
  rw [← sSup_pair, F.sSup_mem_iff]; simp

/-- Order isomorphism between `LocalePoint M` and `Order.CompletelyPrimeFilter M`. -/
def orderIsoCompletelyPrimeFilter (M : Locale.{u}) :
    LocalePoint M ≃o Order.CompletelyPrimeFilter M where
  toFun := toCompletelyPrimeFilter
  invFun := ofCompletelyPrimeFilter
  left_inv F := by cases F; rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Order isomorphism between `LocalePoint M` and Mathlib's localic spectrum `Locale.PT M`. -/
def orderIsoPT (M : Locale.{u}) : LocalePoint M ≃o Locale.PT M :=
  (orderIsoCompletelyPrimeFilter M).trans (Locale.PT.orderIsoCompletelyPrimeFilter (L := M)).symm
/-- Equivalence between `LocalePoint M` and `Locale.PT M`. -/
def equivPT (M : Locale.{u}) : LocalePoint M ≃ Locale.PT M := (orderIsoPT M).toEquiv
/-- Evaluating `equivPT M F` on an open `a : M` tests membership `a ∈ F`. -/
@[simp] theorem equivPT_apply_iff (F : LocalePoint M) (a : M) : equivPT M F a ↔ a ∈ F := by
  change (Locale.PT.orderIsoCompletelyPrimeFilter (L := M)).symm F.toCompletelyPrimeFilter a ↔
    a ∈ F
  have h := Locale.PT.ofCompletelyPrimeFilter_apply F.toCompletelyPrimeFilter a
  rwa [show (Locale.PT.orderIsoCompletelyPrimeFilter (L := M)).symm F.toCompletelyPrimeFilter =
    Locale.PT.ofCompletelyPrimeFilter F.toCompletelyPrimeFilter from
      (Locale.PT.orderIsoCompletelyPrimeFilter (L := M)).symm_apply_eq.mpr
        (Locale.PT.toCompletelyPrimeFilter_ofCompletelyPrimeFilter _).symm]
/-- Membership in `(equivPT M).symm ξ` is equivalent to `ξ a`. -/
@[simp] theorem mem_equivPT_symm_iff (ξ : Locale.PT M) (a : M) :
    a ∈ (equivPT M).symm ξ ↔ ξ a := by
  rw [← equivPT_apply_iff, Equiv.apply_symm_apply]

end LocalePoint

/-- Upper adjoint map $\varepsilon^* : O_M \to \mathcal{P}(P(M))$ sending an open `a : M` to the
set `{F : LocalePoint M | a ∈ F}` of points containing `a`. -/
def localeEpsUpper {M : Locale.{u}} (a : M) : Set (LocalePoint M) := {F : LocalePoint M | a ∈ F}
/-- Definitional formula for `localeEpsUpper`. -/
theorem localeEpsUpper_def {M : Locale.{u}} (a : M) :
    localeEpsUpper a = {F : LocalePoint M | a ∈ F} := by rfl
/-- A point `F` belongs to `localeEpsUpper a` iff `a ∈ F`. -/
@[simp, grind =] theorem mem_localeEpsUpper_iff {M : Locale.{u}} {a : M} {F : LocalePoint M} :
    F ∈ localeEpsUpper a ↔ a ∈ F := Iff.rfl

/-- Lower (right) adjoint map $\varepsilon_* : \mathcal{P}(P(M)) \to O_M$ sending a subset
`U : Set (LocalePoint M)` to `sSup {a : M | localeEpsUpper a ⊆ U}`. -/
def localeEpsLower {M : Locale.{u}} (U : Set (LocalePoint M)) : M :=
  sSup {a : M | localeEpsUpper a ⊆ U}
/-- Definitional formula for `localeEpsLower`. -/
theorem localeEpsLower_def {M : Locale.{u}} (U : Set (LocalePoint M)) :
    localeEpsLower U = sSup {a : M | localeEpsUpper a ⊆ U} := by rfl

section LocaleEpsAdjunction
variable {M : Locale.{u}}

/-- `localeEpsUpper` is monotone with respect to the frame order and subset inclusion. -/
theorem localeEpsUpper_mono : Monotone (localeEpsUpper (M := M)) :=
  fun _ _ hab F hF ↦ F.mem_of_le hF hab
/-- The bottom open `⊥` has no points: $\varepsilon^*(\bot) = \varnothing$. -/
@[simp] theorem localeEpsUpper_bot (M : Locale.{u}) : localeEpsUpper (⊥ : M) = ∅ := by ext F; simp
/-- Every point belongs to the top open `⊤`: $\varepsilon^*(\top) = P(M)$. -/
@[simp] theorem localeEpsUpper_top (M : Locale.{u}) : localeEpsUpper (⊤ : M) = Set.univ := by
  ext F; simp
/-- `localeEpsUpper` preserves binary meets:
$\varepsilon^*(a \wedge b) = \varepsilon^*(a) \cap \varepsilon^*(b)$. -/
@[simp] theorem localeEpsUpper_inf (a b : M) :
    localeEpsUpper (a ⊓ b) = localeEpsUpper a ∩ localeEpsUpper b := by ext F; simp
/-- `localeEpsUpper` preserves binary joins:
$\varepsilon^*(a \vee b) = \varepsilon^*(a) \cup \varepsilon^*(b)$. -/
@[simp] theorem localeEpsUpper_sup (a b : M) :
    localeEpsUpper (a ⊔ b) = localeEpsUpper a ∪ localeEpsUpper b := by ext F; simp
/-- `localeEpsUpper` sends set suprema to set unions:
$\varepsilon^*(\bigvee S) = \bigcup_{a \in S} \varepsilon^*(a)$. -/
@[simp] theorem localeEpsUpper_sSup (S : Set M) :
    localeEpsUpper (sSup S) = ⋃ a ∈ S, localeEpsUpper a := by ext F; simp
/-- `sUnion` form of `localeEpsUpper_sSup`. -/
theorem localeEpsUpper_sSup_eq_sUnion (S : Set M) :
    localeEpsUpper (sSup S) = ⋃₀ (localeEpsUpper '' S) := by rw [sUnion_image, localeEpsUpper_sSup]
/-- `localeEpsUpper` sends indexed suprema to indexed unions. -/
@[simp] theorem localeEpsUpper_iSup {ι : Sort*} (f : ι → M) :
    localeEpsUpper (⨆ i, f i) = ⋃ i, localeEpsUpper (f i) := by ext F; simp
/-- For any open `b : M`, $\varepsilon^*(\neg b)$ is contained in the complement of
$\varepsilon^*(b)$ since no point can contain both `b` and `bᶜ`. -/
theorem localeEpsUpper_compl_subset_compl (b : M) : localeEpsUpper bᶜ ⊆ (localeEpsUpper b)ᶜ := by
  intro F hbc hb
  have hbot : b ⊓ bᶜ ∈ F := F.inf_mem hb hbc
  rw [inf_compl_eq_bot] at hbot
  exact F.bot_notMem hbot
/-- `localeEpsUpper bᶜ` and `localeEpsUpper b` are disjoint subsets of `LocalePoint M`. -/
theorem disjoint_localeEpsUpper_compl (b : M) : Disjoint (localeEpsUpper bᶜ) (localeEpsUpper b) :=
  disjoint_left.mpr (localeEpsUpper_compl_subset_compl b)

/-- Galois connection $\varepsilon^* \dashv \varepsilon_*$ between opens of `M` and subsets of
`LocalePoint M`. -/
theorem gc_localeEpsUpper_localeEpsLower (M : Locale.{u}) :
    GaloisConnection (localeEpsUpper (M := M)) localeEpsLower := by
  intro a U
  rw [localeEpsLower_def]
  refine ⟨fun h ↦ le_sSup h, fun h F haF ↦ ?_⟩
  obtain ⟨b, hbU, hbF⟩ := F.exists_mem_of_sSup_mem (F.mem_of_le haF h)
  exact hbU hbF
/-- `localeEpsLower` is monotone with respect to subset inclusion. -/
theorem localeEpsLower_mono : Monotone (localeEpsLower (M := M)) :=
  (gc_localeEpsUpper_localeEpsLower M).monotone_u
/-- Counit inclusion $\varepsilon^*(\varepsilon_*(U)) \subseteq U$ for `U : Set (LocalePoint M)`. -/
theorem localeEpsUpper_localeEpsLower_subset (U : Set (LocalePoint M)) :
    localeEpsUpper (localeEpsLower U) ⊆ U := (gc_localeEpsUpper_localeEpsLower M).l_u_le U
/-- Unit inequality $a \leq \varepsilon_*(\varepsilon^*(a))$ for any open `a : M`. -/
theorem le_localeEpsLower_localeEpsUpper (a : M) : a ≤ localeEpsLower (localeEpsUpper a) :=
  (gc_localeEpsUpper_localeEpsLower M).le_u_l a
/-- Triangle identity $\varepsilon^*(\varepsilon_*(\varepsilon^*(a))) = \varepsilon^*(a)$. -/
@[simp] theorem localeEpsUpper_localeEpsLower_localeEpsUpper (a : M) :
    localeEpsUpper (localeEpsLower (localeEpsUpper a)) = localeEpsUpper a :=
  (gc_localeEpsUpper_localeEpsLower M).l_u_l_eq_l a
/-- Triangle identity $\varepsilon_*(\varepsilon^*(\varepsilon_*(U))) = \varepsilon_*(U)$. -/
@[simp] theorem localeEpsLower_localeEpsUpper_localeEpsLower (U : Set (LocalePoint M)) :
    localeEpsLower (localeEpsUpper (localeEpsLower U)) = localeEpsLower U :=
  (gc_localeEpsUpper_localeEpsLower M).u_l_u_eq_u U
/-- `localeEpsLower` preserves the top element: $\varepsilon_*(P(M)) = \top$. -/
@[simp] theorem localeEpsLower_top (M : Locale.{u}) :
    localeEpsLower (Set.univ : Set (LocalePoint M)) = ⊤ :=
  (gc_localeEpsUpper_localeEpsLower M).u_top
/-- `localeEpsLower` preserves binary intersections:
$\varepsilon_*(U \cap V) = \varepsilon_*(U) \wedge \varepsilon_*(V)$. -/
@[simp] theorem localeEpsLower_inf (U V : Set (LocalePoint M)) :
    localeEpsLower (U ∩ V) = localeEpsLower U ⊓ localeEpsLower V :=
  (gc_localeEpsUpper_localeEpsLower M).u_inf
/-- `localeEpsLower` sends arbitrary intersections to infima. -/
theorem localeEpsLower_sInf (𝒮 : Set (Set (LocalePoint M))) :
    localeEpsLower (⋂₀ 𝒮) = sInf (localeEpsLower '' 𝒮) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨U, hU, rfl⟩; exact localeEpsLower_mono (sInter_subset_of_mem hU)
  · refine (gc_localeEpsUpper_localeEpsLower M).le_iff_le.mp (subset_sInter fun U hU ↦ ?_)
    exact (gc_localeEpsUpper_localeEpsLower M).le_iff_le.mpr (sInf_le (mem_image_of_mem _ hU))

end LocaleEpsAdjunction

/-! ### The precover space $P(M)$ and characterizations of Cauchy covers -/

/-- Precover space structure on `LocalePoint M`, where `C` is a Cauchy cover iff
$\bigvee \{ \varepsilon_*(U) \mid U \in C \} = \top$. -/
instance instPrecoverSpaceLocalePoint (M : Locale.{u}) : PrecoverSpace (LocalePoint M) where
  cauchyCovers := {C : Set (Set (LocalePoint M)) | sSup (localeEpsLower '' C) = ⊤}
  isSetCover_of_mem {C} hC := by
    rw [isSetCover_iff]; intro F
    obtain ⟨_, ⟨U, hUC, rfl⟩, hUF⟩ := F.exists_mem_of_sSup_mem (hC ▸ F.top_mem)
    exact ⟨U, hUC, localeEpsUpper_localeEpsLower_subset U hUF⟩
  univ_singleton_mem := by simp
  mem_of_refines {C D} hC hCD := by
    change sSup (localeEpsLower '' D) = ⊤
    rw [eq_top_iff, ← hC]
    refine sSup_le ?_; rintro _ ⟨U, hUC, rfl⟩
    obtain ⟨V, hVD, hUV⟩ := refines_iff.mp hCD U hUC
    exact (localeEpsLower_mono hUV).trans (le_sSup (mem_image_of_mem _ hVD))
  inter_mem {C} D hC hD := by
    let E : Set (Set (LocalePoint M)) :=
      {W : Set (LocalePoint M) | ∃ U ∈ C, ∃ V ∈ D U, W = U ∩ V}
    change sSup (localeEpsLower '' E) = ⊤
    rw [eq_top_iff, ← hC]
    refine sSup_le ?_; rintro _ ⟨U, hUC, rfl⟩
    have hDU : sSup (localeEpsLower '' D U) = ⊤ := hD U hUC
    calc
      localeEpsLower U = localeEpsLower U ⊓ ⊤ := (inf_top_eq _).symm
      _ = localeEpsLower U ⊓ sSup (localeEpsLower '' D U) := by rw [hDU]
      _ = ⨆ b ∈ localeEpsLower '' D U, localeEpsLower U ⊓ b := inf_sSup_eq
      _ ≤ sSup (localeEpsLower '' E) := by
        refine iSup₂_le ?_; rintro _ ⟨V, hVD, rfl⟩
        rw [← localeEpsLower_inf]
        exact le_sSup (mem_image_of_mem localeEpsLower ⟨U, hUC, V, hVD, rfl⟩)

section LocalePointPrecover
variable {M : Locale.{u}}

/-- Set-supremum characterization of Cauchy covers in `LocalePoint M`: `C` is a Cauchy cover iff
`sSup (localeEpsLower '' C) = ⊤`. -/
@[grind =] theorem isCauchyCover_localePoint_iff_sSup {C : Set (Set (LocalePoint M))} :
    IsCauchyCover C ↔ sSup (localeEpsLower '' C) = ⊤ := Iff.rfl
/-- Bounded-supremum characterization of Cauchy covers in `LocalePoint M`: `C` is a Cauchy cover
iff `⨆ U ∈ C, localeEpsLower U = ⊤`. -/
theorem isCauchyCover_localePoint_iff {C : Set (Set (LocalePoint M))} :
    IsCauchyCover C ↔ (⨆ U ∈ C, localeEpsLower U) = ⊤ := by
  rw [isCauchyCover_localePoint_iff_sSup, sSup_image]

/-- Constructive localic open cover lemma: for any set of opens `C : Set M` with `sSup C = ⊤`, the
family `localeEpsUpper '' C` is a Cauchy cover of `LocalePoint M`. -/
theorem isCauchyCover_image_localeEpsUpper {C : Set M} (hC : sSup C = ⊤) :
    IsCauchyCover (localeEpsUpper '' C) := by
  rw [isCauchyCover_localePoint_iff_sSup, eq_top_iff, ← hC]
  refine sSup_le fun a haC ↦ (le_localeEpsLower_localeEpsUpper a).trans ?_
  exact le_sSup (mem_image_of_mem localeEpsLower (mem_image_of_mem localeEpsUpper haC))
/-- Binary localic open cover lemma: if `a ⊔ b = ⊤` in `M`, then
`{localeEpsUpper a, localeEpsUpper b}` is a Cauchy cover of `LocalePoint M`. -/
theorem isCauchyCover_pair_localeEpsUpper {a b : M} (hab : a ⊔ b = ⊤) :
    IsCauchyCover {localeEpsUpper a, localeEpsUpper b} := by
  rw [show ({localeEpsUpper a, localeEpsUpper b} : Set (Set (LocalePoint M))) =
    localeEpsUpper '' ({a, b} : Set M) by rw [image_pair]]
  exact isCauchyCover_image_localeEpsUpper (by rwa [sSup_pair])
/-- Insert-image localic open cover lemma: if `a ⊔ sSup S = ⊤` in `M`, then
`insert (localeEpsUpper a) (localeEpsUpper '' S)` is a Cauchy cover of `LocalePoint M`. -/
theorem isCauchyCover_insert_image_localeEpsUpper {a : M} {S : Set M} (h : a ⊔ sSup S = ⊤) :
    IsCauchyCover (insert (localeEpsUpper a) (localeEpsUpper '' S)) := by
  rw [← image_insert_eq]
  exact isCauchyCover_image_localeEpsUpper (by rwa [sSup_insert])
/-- Singleton-union form of `isCauchyCover_insert_image_localeEpsUpper`: if `a ⊔ sSup S = ⊤`, then
`{localeEpsUpper a} ∪ (localeEpsUpper '' S)` is a Cauchy cover of `LocalePoint M`. -/
theorem isCauchyCover_singleton_union_image_localeEpsUpper {a : M} {S : Set M}
    (h : a ⊔ sSup S = ⊤) :
    IsCauchyCover ({localeEpsUpper a} ∪ localeEpsUpper '' S) := by
  rw [singleton_union]; exact isCauchyCover_insert_image_localeEpsUpper h
/-- Indexed range form of `isCauchyCover_image_localeEpsUpper`: if `(⨆ i, f i) = ⊤`, then
`Set.range (fun i ↦ localeEpsUpper (f i))` is a Cauchy cover of `LocalePoint M`. -/
theorem isCauchyCover_range_localeEpsUpper {ι : Sort*} {f : ι → M} (hf : (⨆ i, f i) = ⊤) :
    IsCauchyCover (Set.range fun i ↦ localeEpsUpper (f i)) := by
  have hrng : (Set.range fun i ↦ localeEpsUpper (f i)) = localeEpsUpper '' Set.range f := by
    ext V; simp
  rw [hrng]; exact isCauchyCover_image_localeEpsUpper (by rwa [sSup_range])

/-- Sharp characterization of Cauchy covers of `LocalePoint M`: a collection `D` is a Cauchy cover
iff it is refined by `localeEpsUpper '' C` for some family of opens `C : Set M` with
`sSup C = ⊤`. -/
theorem isCauchyCover_localePoint_iff_exists_refines {D : Set (Set (LocalePoint M))} :
    IsCauchyCover D ↔ ∃ C : Set M, sSup C = ⊤ ∧ Refines (localeEpsUpper '' C) D := by
  refine ⟨fun hD ↦ ⟨localeEpsLower '' D, isCauchyCover_localePoint_iff_sSup.mp hD, ?_⟩, ?_⟩
  · rw [refines_iff]; rintro _ ⟨_, ⟨U, hUD, rfl⟩, rfl⟩
    exact ⟨U, hUD, localeEpsUpper_localeEpsLower_subset U⟩
  · rintro ⟨C, hC, href⟩; exact (isCauchyCover_image_localeEpsUpper hC).of_refines href

/-- Exact-equality characterization of Cauchy covers consisting of basic localic opens: when every
member of `D` lies in `Set.range localeEpsUpper`, `D` is a Cauchy cover iff
`D = localeEpsUpper '' C` for some `C : Set M` with `sSup C = ⊤`. -/
theorem isCauchyCover_localePoint_iff_exists_eq_of_subset_range {D : Set (Set (LocalePoint M))}
    (hD : D ⊆ Set.range (localeEpsUpper (M := M))) :
    IsCauchyCover D ↔ ∃ C : Set M, sSup C = ⊤ ∧ D = localeEpsUpper '' C := by
  refine ⟨fun hDcov ↦ ⟨localeEpsLower '' D, isCauchyCover_localePoint_iff_sSup.mp hDcov, ?_⟩, ?_⟩
  · ext V; refine ⟨fun hVD ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := hD hVD
      exact ⟨localeEpsLower (localeEpsUpper a), mem_image_of_mem _ hVD,
        localeEpsUpper_localeEpsLower_localeEpsUpper a⟩
    · rintro ⟨_, ⟨U, hUD, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hD hUD
      rwa [localeEpsUpper_localeEpsLower_localeEpsUpper]
  · rintro ⟨C, hC, rfl⟩; exact isCauchyCover_image_localeEpsUpper hC

end LocalePointPrecover

/-! ### Spatial locale points and counterexample on $\mathcal{O}(\mathbb{R})$ -/

/-- Convert an open set `U : TopologicalSpace.Opens X` to an open of the bundled locale
`Locale.of (TopologicalSpace.Opens X)`. -/
@[expose] def opensToLocaleOpen {X : Type u} [TopologicalSpace X] (U : TopologicalSpace.Opens X) :
    Locale.of (TopologicalSpace.Opens X) := U
/-- Convert an open of `Locale.of (TopologicalSpace.Opens X)` to `TopologicalSpace.Opens X`. -/
@[expose] def localeOpenToOpens {X : Type u} [TopologicalSpace X]
    (U : Locale.of (TopologicalSpace.Opens X)) : TopologicalSpace.Opens X := U

/-- Canonical point of `Locale.of (TopologicalSpace.Opens X)` associated to a point `x : X` of a
topological space, consisting of all open neighborhoods of `x`. -/
def localePointOfSpace {X : Type u} [TopologicalSpace X] (x : X) :
    LocalePoint (Locale.of (TopologicalSpace.Opens X)) :=
  LocalePoint.ofSet {U : Locale.of (TopologicalSpace.Opens X) | x ∈ localeOpenToOpens U} <| by
    rw [Order.isCompletelyPrimeFilter_iff]
    exact ⟨trivial, fun h ↦ h, fun {_ _} hx hy ↦ ⟨hx, hy⟩, fun {_ _} hx hle ↦ hle hx,
      fun {_} hS ↦ TopologicalSpace.Opens.mem_sSup.mp hS⟩
/-- Membership characterization for `localePointOfSpace`: an open `U` belongs to
`localePointOfSpace x` iff `x ∈ localeOpenToOpens U`. -/
@[simp] theorem mem_localePointOfSpace_iff {X : Type u} [TopologicalSpace X] {x : X}
    {U : Locale.of (TopologicalSpace.Opens X)} :
    U ∈ localePointOfSpace x ↔ x ∈ localeOpenToOpens U := LocalePoint.mem_ofSet _
/-- In a `T0Space`, distinct points induce distinct locale points in
`Locale.of (TopologicalSpace.Opens X)`. -/
theorem localePointOfSpace_injective {X : Type u} [TopologicalSpace X] [T0Space X] :
    Function.Injective (localePointOfSpace (X := X)) := by
  intro x y hxy
  refine Inseparable.eq (inseparable_iff_forall_isOpen.mpr fun U hUo ↦ ?_)
  have hmem : opensToLocaleOpen ⟨U, hUo⟩ ∈ localePointOfSpace x ↔
      opensToLocaleOpen ⟨U, hUo⟩ ∈ localePointOfSpace y := by rw [hxy]
  rwa [mem_localePointOfSpace_iff, mem_localePointOfSpace_iff] at hmem

/-- On `Locale.of (TopologicalSpace.Opens ℝ)`, the singleton `{localePointOfSpace 0}` does not
belong to the range of `localeEpsUpper` because every open neighborhood of `0` in `ℝ` also contains
a nonzero real number. -/
theorem singleton_localePoint_notMem_range_localeEpsUpper_opens_real :
    ({localePointOfSpace (0 : ℝ)} :
      Set (LocalePoint (Locale.of (TopologicalSpace.Opens ℝ)))) ∉
      Set.range (localeEpsUpper (M := Locale.of (TopologicalSpace.Opens ℝ))) := by
  rintro ⟨U, hU⟩
  have h0mem : localePointOfSpace (0 : ℝ) ∈ localeEpsUpper U := by rw [hU]; exact mem_singleton _
  have h0U : (0 : ℝ) ∈ localeOpenToOpens U := mem_localePointOfSpace_iff.mp h0mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (localeOpenToOpens U).isOpen 0 h0U
  have hxball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hxpt : localePointOfSpace (ε / 2) ∈
      ({localePointOfSpace (0 : ℝ)} :
        Set (LocalePoint (Locale.of (TopologicalSpace.Opens ℝ)))) := by
    rw [← hU, mem_localeEpsUpper_iff, mem_localePointOfSpace_iff]; exact hball hxball
  exact (ne_of_gt (half_pos hε)) (localePointOfSpace_injective (mem_singleton_iff.mp hxpt))

/-- Genuine-carrier counterexample on `M = Locale.of (TopologicalSpace.Opens ℝ)`: the two-element
collection `{{localePointOfSpace 0}, Set.univ}` is a Cauchy cover of `LocalePoint M`, yet it is not
of the form `localeEpsUpper '' C` for any set of opens `C` with `sSup C = ⊤`. -/
theorem not_exists_sSup_eq_top_and_eq_image_localeEpsUpper_opens_real :
    let pt₀ : LocalePoint (Locale.of (TopologicalSpace.Opens ℝ)) := localePointOfSpace (0 : ℝ)
    let D : Set (Set (LocalePoint (Locale.of (TopologicalSpace.Opens ℝ)))) := {{pt₀}, Set.univ}
    IsCauchyCover D ∧
      ¬ ∃ C : Set (Locale.of (TopologicalSpace.Opens ℝ)),
        sSup C = ⊤ ∧ D = localeEpsUpper '' C := by
  dsimp only
  refine ⟨isCauchyCover_of_univ_mem (Or.inr rfl), ?_⟩
  rintro ⟨C, _, hD⟩
  have hmem : ({localePointOfSpace (0 : ℝ)} :
      Set (LocalePoint (Locale.of (TopologicalSpace.Opens ℝ)))) ∈ localeEpsUpper '' C := by
    rw [← hD]; exact Or.inl rfl
  obtain ⟨U, _, hU⟩ := hmem
  exact singleton_localePoint_notMem_range_localeEpsUpper_opens_real ⟨U, hU⟩

/-! ### Cover neighborhoods in $P(M)$ and the functor $P : \mathbf{Loc} \to \mathbf{Precov}$ -/

/-- Constructive characterization of cover neighborhoods in `LocalePoint M`: if `U` is a cover
neighborhood of a point `F` in `LocalePoint M`, then there exists an open `a ∈ F` such that
`localeEpsUpper a ⊆ U`. -/
theorem exists_localeEpsUpper_subset_of_isCoverNhds {M : Locale.{u}} {F : LocalePoint M}
    {U : Set (LocalePoint M)} (hU : IsCoverNhds F U) :
    ∃ a ∈ F, localeEpsUpper a ⊆ U := by
  have hcov : sSup (localeEpsLower '' {W : Set (LocalePoint M) | F ∈ W → W ⊆ U}) = ⊤ :=
    isCauchyCover_localePoint_iff_sSup.mp (isCoverNhds_iff.mp hU)
  have hle : (⊤ : M) ≤ sSup {a : M | a ∈ F → localeEpsUpper a ⊆ U} := by
    rw [← hcov]; refine sSup_le ?_; rintro _ ⟨W, hW, rfl⟩
    refine le_sSup fun haF ↦ ?_
    exact (localeEpsUpper_localeEpsLower_subset W).trans
      (hW (localeEpsUpper_localeEpsLower_subset W haF))
  obtain ⟨a, haImp, haF⟩ := F.exists_mem_of_sSup_mem (F.mem_of_le F.top_mem hle)
  exact ⟨a, haF, haImp haF⟩

/-- Action $P(f) : P(M) \to P(N)$ of a locale morphism `f : M ⟶ N` on points, sending a completely
prime filter `F` of `M` to `{a : N | f^*(a) ∈ F}`. -/
def localePointMap {M N : Locale.{u}} (f : M ⟶ N) (F : LocalePoint M) : LocalePoint N :=
  LocalePoint.ofSet {a : N | localeFrameHom f a ∈ F} <| by
    rw [Order.isCompletelyPrimeFilter_iff]
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · intro x y hx hy
      change localeFrameHom f (x ⊓ y) ∈ F; rw [map_inf]; exact F.inf_mem hx hy
    · intro x y hx hxy
      exact F.mem_of_le hx (OrderHomClass.mono (localeFrameHom f) hxy)
    · intro S hS
      change localeFrameHom f (sSup S) ∈ F at hS
      rw [map_sSup, F.sSup_mem_iff] at hS
      obtain ⟨_, ⟨a, haS, rfl⟩, haF⟩ := hS; exact ⟨a, haS, haF⟩
/-- Definitional formula for `localePointMap`. -/
theorem localePointMap_def {M N : Locale.{u}} (f : M ⟶ N) (F : LocalePoint M) :
    (localePointMap f F : Set N) = {a : N | localeFrameHom f a ∈ F} := LocalePoint.coe_ofSet _ _
/-- An open `a : N` belongs to `localePointMap f F` iff `localeFrameHom f a ∈ F`. -/
@[simp, grind =] theorem mem_localePointMap_iff {M N : Locale.{u}} {f : M ⟶ N} {F : LocalePoint M}
    {a : N} : a ∈ localePointMap f F ↔ localeFrameHom f a ∈ F := LocalePoint.mem_ofSet _
/-- `localePointMap` sends the identity locale morphism to `id`. -/
@[simp] theorem localePointMap_id (M : Locale.{u}) : localePointMap (𝟙 M) = id := by
  funext F; ext a; simp
/-- Pointwise evaluation of `localePointMap (𝟙 M)`. -/
@[simp] theorem localePointMap_id_apply (M : Locale.{u}) (F : LocalePoint M) :
    localePointMap (𝟙 M) F = F := congrFun (localePointMap_id M) F
/-- Covariant composition law $P(f \gg g) = P(g) \circ P(f)$ for `localePointMap`. -/
@[simp] theorem localePointMap_comp {M N K : Locale.{u}} (f : M ⟶ N) (g : N ⟶ K) :
    localePointMap (f ≫ g) = localePointMap g ∘ localePointMap f := by funext F; ext a; simp
/-- Pointwise evaluation of `localePointMap (f ≫ g)`. -/
@[simp] theorem localePointMap_comp_apply {M N K : Locale.{u}} (f : M ⟶ N) (g : N ⟶ K)
    (F : LocalePoint M) : localePointMap (f ≫ g) F = localePointMap g (localePointMap f F) :=
  congrFun (localePointMap_comp f g) F
/-- Preimage of `localeEpsUpper a` along `localePointMap f` is
`localeEpsUpper (localeFrameHom f a)`. -/
@[simp] theorem preimage_localePointMap_localeEpsUpper {M N : Locale.{u}} (f : M ⟶ N) (a : N) :
    localePointMap f ⁻¹' localeEpsUpper a = localeEpsUpper (localeFrameHom f a) := by ext F; simp

/-- Lax compatibility inequality $f^*(\varepsilon_*(U)) \leq \varepsilon_*(P(f)^{-1}(U))$ for any
locale morphism `f : M ⟶ N` and `U : Set (LocalePoint N)`. -/
theorem localeFrameHom_localeEpsLower_le {M N : Locale.{u}} (f : M ⟶ N)
    (U : Set (LocalePoint N)) :
    localeFrameHom f (localeEpsLower U) ≤ localeEpsLower (localePointMap f ⁻¹' U) := by
  rw [localeEpsLower_def, map_sSup]; refine sSup_le ?_; rintro _ ⟨a, haU, rfl⟩
  refine (gc_localeEpsUpper_localeEpsLower M).le_iff_le.mp ?_
  rw [← preimage_localePointMap_localeEpsUpper]; exact preimage_mono haU

/-- For every locale morphism `f : M ⟶ N`, the induced map on points `localePointMap f` is a cover
map from `LocalePoint M` to `LocalePoint N`. -/
theorem isCoverMap_localePointMap {M N : Locale.{u}} (f : M ⟶ N) :
    IsCoverMap (localePointMap f) := by
  rw [isCoverMap_iff]; intro D hD
  rw [isCauchyCover_localePoint_iff_sSup] at hD ⊢
  rw [eq_top_iff, ← map_top (localeFrameHom f), ← hD, map_sSup]
  refine sSup_le ?_; rintro _ ⟨_, ⟨V, hVD, rfl⟩, rfl⟩
  exact (localeFrameHom_localeEpsLower_le f V).trans
    (le_sSup (mem_image_of_mem localeEpsLower (mem_image_of_mem _ hVD)))

/-- Bundled `CoverMap` on locale points induced by a morphism of locales `f : M ⟶ N`. -/
def localePointCoverMap {M N : Locale.{u}} (f : M ⟶ N) :
    CoverMap (LocalePoint M) (LocalePoint N) :=
  ⟨localePointMap f, isCoverMap_localePointMap f⟩
/-- Definitional formula for `localePointCoverMap`. -/
theorem localePointCoverMap_def {M N : Locale.{u}} (f : M ⟶ N) :
    localePointCoverMap f = ⟨localePointMap f, isCoverMap_localePointMap f⟩ := by rfl
/-- Coercing `localePointCoverMap f` to a function gives `localePointMap f`. -/
@[simp] theorem coe_localePointCoverMap {M N : Locale.{u}} (f : M ⟶ N) :
    ⇑(localePointCoverMap f) = localePointMap f := by rfl
/-- Pointwise evaluation of `localePointCoverMap`. -/
@[simp] theorem localePointCoverMap_apply {M N : Locale.{u}} (f : M ⟶ N) (F : LocalePoint M) :
    localePointCoverMap f F = localePointMap f F := by rfl
/-- `localePointCoverMap` preserves identities. -/
@[simp] theorem localePointCoverMap_id (M : Locale.{u}) :
    localePointCoverMap (𝟙 M) = CoverMap.id (LocalePoint M) := by ext F; simp
/-- `localePointCoverMap` sends composition `f ≫ g` in `Locale` to `CoverMap.comp`. -/
@[simp] theorem localePointCoverMap_comp {M N K : Locale.{u}} (f : M ⟶ N) (g : N ⟶ K) :
    localePointCoverMap (f ≫ g) = (localePointCoverMap g).comp (localePointCoverMap f) := by
  ext F; simp

/-- The point functor $P : \mathbf{Loc} \to \mathbf{Precov}$ sending a locale `M` to the precover
space `LocalePoint M` and a locale morphism `f` to `localePointCoverMap f`. -/
@[expose] def localeToPrecov : Locale.{u} ⥤ PrecovCat.{u} where
  obj M := PrecovCat.of (LocalePoint M)
  map f := PrecovCat.ofHom (localePointCoverMap f)
  map_id M := by ext F; simp
  map_comp f g := by ext F; simp
/-- Object action of `localeToPrecov`. -/
@[simp] theorem localeToPrecov_obj (M : Locale.{u}) :
    localeToPrecov.obj M = PrecovCat.of (LocalePoint M) := by rfl
/-- Underlying `CoverMap` of `localeToPrecov.map f`. -/
@[simp] theorem localeToPrecov_map_hom {M N : Locale.{u}} (f : M ⟶ N) :
    (localeToPrecov.map f).hom = localePointCoverMap f := by rfl
/-- Pointwise action of `localeToPrecov.map f`. -/
theorem localeToPrecov_map_apply {M N : Locale.{u}} (f : M ⟶ N) (F : LocalePoint M) :
    localeToPrecov.map f F = localePointMap f F := by rfl

/-! ### Regular locales and strong completeness of $P(M)$ -/

/-- Explicit supremum formula $\neg b = \bigvee \{ a \in O_M \mid b \wedge a = \bot \}$ for the
pseudocomplement of an open `b` in a locale `M`. -/
theorem localeOpen_compl_eq_sSup {M : Locale.{u}} (b : M) : bᶜ = sSup {a : M | b ⊓ a = ⊥} :=
  le_antisymm (le_sSup inf_compl_eq_bot)
    (sSup_le fun _ ha ↦ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr ha))

/-- Constructive bridge from localic `Order.RatherBelow` to `CoverStronglyRatherBelow`: if `b` is
rather below `a` in a locale `M`, then `localeEpsUpper b` is strongly rather below
`localeEpsUpper a` in `LocalePoint M`. -/
theorem coverStronglyRatherBelow_localeEpsUpper_of_ratherBelow {M : Locale.{u}} {b a : M}
    (hba : Order.RatherBelow b a) :
    CoverStronglyRatherBelow (localeEpsUpper b) (localeEpsUpper a) := by
  rw [coverStronglyRatherBelow_iff]
  refine (isCauchyCover_pair_localeEpsUpper (Order.ratherBelow_iff.mp hba)).of_refines ?_
  rw [refines_iff]; rintro W (rfl | hWa)
  · exact ⟨(localeEpsUpper b)ᶜ, Or.inl rfl, localeEpsUpper_compl_subset_compl b⟩
  · rw [mem_singleton_iff.mp hWa]; exact ⟨localeEpsUpper a, Or.inr rfl, Subset.rfl⟩

/-- If `b ∈ F` and `Order.RatherBelow b a` in `M`, then `localeEpsUpper a` is a cover neighborhood
of `F` in `LocalePoint M`. -/
theorem isCoverNhds_localeEpsUpper_of_ratherBelow {M : Locale.{u}} {F : LocalePoint M} {b a : M}
    (hbF : b ∈ F) (hba : Order.RatherBelow b a) : IsCoverNhds F (localeEpsUpper a) := by
  rw [isCoverNhds_def]
  exact (coverStronglyRatherBelow_localeEpsUpper_of_ratherBelow hba).coverRatherBelow.mono_left
    (singleton_subset_iff.mpr hbF)

/-- Constructively, when `M` is a regular locale (`[Order.IsRegularFrame M]`), the precover space
`LocalePoint M` is strongly regular. -/
theorem isStronglyRegularPrecover_localePoint (M : Locale.{u}) [Order.IsRegularFrame M] :
    IsStronglyRegularPrecover (LocalePoint M) := by
  rw [isStronglyRegularPrecover_iff]; intro C hC
  let S : Set M := {b : M | ∃ U ∈ C, Order.RatherBelow b (localeEpsLower U)}
  have hStop : sSup S = ⊤ := by
    rw [eq_top_iff, ← isCauchyCover_localePoint_iff_sSup.mp hC]
    refine sSup_le ?_; rintro _ ⟨U, hUC, rfl⟩
    rw [Order.IsRegularFrame.eq_sSup_ratherBelow (localeEpsLower U)]
    exact sSup_le fun b hb ↦ le_sSup ⟨U, hUC, hb⟩
  refine (isCauchyCover_image_localeEpsUpper hStop).of_refines ?_
  rw [refines_iff]; rintro _ ⟨b, ⟨U, hUC, hbU⟩, rfl⟩
  refine ⟨localeEpsUpper b, ⟨U, hUC, ?_⟩, Subset.rfl⟩
  exact (coverStronglyRatherBelow_localeEpsUpper_of_ratherBelow hbU).mono_right
    (localeEpsUpper_localeEpsLower_subset U)

/-- `CoverSpace` instance on `LocalePoint M` for a regular locale `M`, sharing the canonical
`PrecoverSpace (LocalePoint M)` definitionally. -/
instance instCoverSpaceLocalePoint (M : Locale.{u}) [Order.IsRegularFrame M] :
    CoverSpace (LocalePoint M) where
  toPrecoverSpace := inferInstance
  ratherBelow_mem := (isStronglyRegularPrecover_localePoint M).isRegular

/-- `LocalePoint M` is a strongly regular cover space whenever `M` is a regular locale. -/
instance instIsStronglyRegularCoverLocalePoint (M : Locale.{u}) [Order.IsRegularFrame M] :
    IsStronglyRegularCover (LocalePoint M) where
  stronglyRatherBelow_mem := isStronglyRegularPrecover_localePoint M

section RegularLocalePoint
variable {M : Locale.{u}} [Order.IsRegularFrame M]

/-- In a regular locale `M`, every open `a ∈ F` admits some `b ∈ F` that is rather below `a`. -/
theorem LocalePoint.exists_ratherBelow_mem (F : LocalePoint M) {a : M} (ha : a ∈ F) :
    ∃ b ∈ F, Order.RatherBelow b a := by
  have ha' : sSup {b : M | Order.RatherBelow b a} ∈ F := by
    rwa [← Order.IsRegularFrame.eq_sSup_ratherBelow a]
  obtain ⟨b, hba, hbF⟩ := F.exists_mem_of_sSup_mem ha'
  exact ⟨b, hbF, hba⟩
/-- In a regular locale `M`, `localeEpsUpper a` is a cover neighborhood of `F` iff `a ∈ F`. -/
@[simp] theorem isCoverNhds_localeEpsUpper_iff {F : LocalePoint M} {a : M} :
    IsCoverNhds F (localeEpsUpper a) ↔ a ∈ F := by
  refine ⟨fun h ↦ h.mem, fun ha ↦ ?_⟩
  obtain ⟨b, hbF, hba⟩ := F.exists_ratherBelow_mem ha
  exact isCoverNhds_localeEpsUpper_of_ratherBelow hbF hba
/-- Characterization of cover neighborhoods in `LocalePoint M` for a regular locale `M`:
`IsCoverNhds F U` iff `∃ a ∈ F, localeEpsUpper a ⊆ U`. -/
theorem isCoverNhds_localePoint_iff {F : LocalePoint M} {U : Set (LocalePoint M)} :
    IsCoverNhds F U ↔ ∃ a ∈ F, localeEpsUpper a ⊆ U :=
  ⟨exists_localeEpsUpper_subset_of_isCoverNhds,
    fun ⟨_, haF, haU⟩ ↦ (isCoverNhds_localeEpsUpper_iff.mpr haF).mono haU⟩
/-- Refined neighborhood characterization in `LocalePoint M` for a regular locale `M`:
`IsCoverNhds F U` iff there exist opens `a b : M` with `b ∈ F`, `Order.RatherBelow b a`, and
`localeEpsUpper a ⊆ U`. -/
theorem isCoverNhds_localePoint_iff_exists_ratherBelow {F : LocalePoint M}
    {U : Set (LocalePoint M)} :
    IsCoverNhds F U ↔
      ∃ a b : M, b ∈ F ∧ Order.RatherBelow b a ∧ localeEpsUpper a ⊆ U := by
  rw [isCoverNhds_localePoint_iff]
  refine ⟨fun ⟨a, haF, haU⟩ ↦ ?_, fun ⟨a, b, hbF, hba, haU⟩ ↦ ⟨a, F.mem_of_le hbF hba.le, haU⟩⟩
  obtain ⟨b, hbF, hba⟩ := F.exists_ratherBelow_mem haF
  exact ⟨a, b, hbF, hba, haU⟩
/-- Every basic localic open `localeEpsUpper a` is cover-open in `LocalePoint M` when `M` is
regular. -/
theorem isCoverOpen_localeEpsUpper (a : M) : IsCoverOpen (localeEpsUpper a) := by
  rw [isCoverOpen_def]; exact fun _ hF ↦ isCoverNhds_localeEpsUpper_iff.mpr hF
/-- Characterization of cover-open sets in `LocalePoint M` for a regular locale `M`: a subset `U`
is cover-open iff `U = localeEpsUpper a` for some open `a : M`. -/
theorem isCoverOpen_localePoint_iff {U : Set (LocalePoint M)} :
    IsCoverOpen U ↔ ∃ a : M, U = localeEpsUpper a := by
  refine ⟨fun hU ↦ ⟨localeEpsLower U, ?_⟩, fun ⟨a, h⟩ ↦ h ▸ isCoverOpen_localeEpsUpper a⟩
  refine Subset.antisymm ?_ (localeEpsUpper_localeEpsLower_subset U)
  intro F hFU
  obtain ⟨a, haF, haU⟩ := exists_localeEpsUpper_subset_of_isCoverNhds
    (by rw [isCoverOpen_def] at hU; exact hU F hFU)
  exact F.mem_of_le haF (le_sSup haU)

end RegularLocalePoint

/-- When `M` is a regular locale, the topology `CoverSpace.toTopologicalSpace (LocalePoint M)`
induced by the cover structure coincides with the topology induced from `Locale.PT M` along
`LocalePoint.equivPT M`. -/
theorem toTopologicalSpace_localePoint_eq_induced_equivPT (M : Locale.{u})
    [Order.IsRegularFrame M] :
    CoverSpace.toTopologicalSpace (LocalePoint M) =
      TopologicalSpace.induced (LocalePoint.equivPT M) inferInstance := by
  rw [TopologicalSpace.ext_iff]; intro U
  rw [isOpen_toTopologicalSpace_iff, isCoverOpen_localePoint_iff, isOpen_induced_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨{ξ : Locale.PT M | ξ a}, (Locale.PT.isOpen_iff (L := M) _).mpr ⟨a, rfl⟩, ?_⟩
    ext F; simp
  · rintro ⟨V, hVo, rfl⟩
    obtain ⟨a, rfl⟩ := (Locale.PT.isOpen_iff (L := M) V).mp hVo
    refine ⟨a, ?_⟩; ext F; simp

/-- Homeomorphism between `CoverTop (LocalePoint M)` and `Locale.PT M` for any regular locale `M`.
-/
def coverTopLocalePointHomeomorphPT (M : Locale.{u}) [Order.IsRegularFrame M] :
    CoverTop (LocalePoint M) ≃ₜ Locale.PT M :=
  Equiv.toHomeomorphOfIsInducing
    ((CoverTop.of (LocalePoint M)).symm.trans (LocalePoint.equivPT M))
    ⟨toTopologicalSpace_localePoint_eq_induced_equivPT M⟩

/-- Constructively, when `M` is a regular locale, `LocalePoint M` is a separated cover space. -/
instance instIsSeparatedCoverLocalePoint (M : Locale.{u}) [Order.IsRegularFrame M] :
    IsSeparatedCover (LocalePoint M) where
  eq_of_pointsEquiv {F G} hFG := by
    have hsub : ∀ {P Q : LocalePoint M}, PointsEquiv P Q → (P : Set M) ⊆ (Q : Set M) := by
      intro P Q hPQ a haP
      obtain ⟨b, hbP, hba⟩ := P.exists_ratherBelow_mem haP
      exact pointsEquiv_iff_forall_isCoverNhds_mem.mp hPQ (localeEpsUpper a)
        (isCoverNhds_localeEpsUpper_of_ratherBelow hbP hba)
    exact LocalePoint.ext fun a ↦ ⟨fun ha ↦ hsub hFG ha, fun ha ↦ hsub hFG.symm ha⟩

private def localePointSetOfWeaklyCauchyFilter {M : Locale.{u}} (F : Filter (LocalePoint M)) :
    Set M :=
  {a : M | ∃ b : M, Order.RatherBelow b a ∧ localeEpsUpper b ∈ F}

private theorem isCompletelyPrimeFilter_localePointSetOfWeaklyCauchyFilter {M : Locale.{u}}
    [Order.IsRegularFrame M] {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) :
    Order.IsCompletelyPrimeFilter (localePointSetOfWeaklyCauchyFilter F) := by
  rw [Order.isCompletelyPrimeFilter_iff]
  refine ⟨⟨⊤, Order.ratherBelow_top ⊤, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, hb, hbF⟩
    rw [le_bot_iff.mp hb.le, localeEpsUpper_bot] at hbF
    exact isWeaklyProperFilter_iff.mp hF.isWeaklyProperFilter hbF
  · rintro a₁ a₂ ⟨b₁, hb₁, hb₁F⟩ ⟨b₂, hb₂, hb₂F⟩
    refine ⟨b₁ ⊓ b₂, (hb₁.mono inf_le_left le_rfl).inf_right (hb₂.mono inf_le_right le_rfl), ?_⟩
    rw [localeEpsUpper_inf]; exact Filter.inter_mem hb₁F hb₂F
  · rintro a₁ a₂ ⟨b, hba₁, hbF⟩ ha₁a₂
    exact ⟨b, hba₁.mono le_rfl ha₁a₂, hbF⟩
  · intro S ⟨b, hbS, hbF⟩
    let T : Set M := {b' : M | ∃ a ∈ S, Order.RatherBelow b' a}
    have hST : sSup S ≤ sSup T := by
      refine sSup_le fun a haS ↦ ?_
      rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
      exact sSup_le fun b' hb'a ↦ le_sSup ⟨a, haS, hb'a⟩
    have htop : bᶜ ⊔ sSup T = ⊤ := by
      rw [eq_top_iff, ← Order.ratherBelow_iff.mp hbS]; exact sup_le_sup_left hST bᶜ
    obtain ⟨W, hWmem, hWF⟩ :=
      hF.exists_mem_of_isCauchyCover (isCauchyCover_insert_image_localeEpsUpper htop)
    rcases hWmem with rfl | ⟨b', ⟨a, haS, hb'a⟩, rfl⟩
    · have hempty : (∅ : Set (LocalePoint M)) ∈ F := by
        have hinter : localeEpsUpper bᶜ ∩ localeEpsUpper b ∈ F := Filter.inter_mem hWF hbF
        rwa [← localeEpsUpper_inf, compl_inf_eq_bot, localeEpsUpper_bot] at hinter
      exact False.elim (isWeaklyProperFilter_iff.mp hF.isWeaklyProperFilter hempty)
    · exact ⟨a, haS, b', hb'a, hWF⟩

/-- Constructive limit point $\widetilde{F} \in P(M)$ of a weakly Cauchy filter `F` on
`LocalePoint M` in a regular locale `M`, defined by
`{a : M | ∃ b : M, Order.RatherBelow b a ∧ localeEpsUpper b ∈ F}`. -/
def localePointOfWeaklyCauchyFilter {M : Locale.{u}} [Order.IsRegularFrame M]
    {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) : LocalePoint M :=
  LocalePoint.ofSet (localePointSetOfWeaklyCauchyFilter F)
    (isCompletelyPrimeFilter_localePointSetOfWeaklyCauchyFilter hF)
/-- Definitional set equality for `localePointOfWeaklyCauchyFilter`. -/
theorem coe_localePointOfWeaklyCauchyFilter {M : Locale.{u}} [Order.IsRegularFrame M]
    {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) :
    (localePointOfWeaklyCauchyFilter hF : Set M) =
      {a : M | ∃ b : M, Order.RatherBelow b a ∧ localeEpsUpper b ∈ F} :=
  LocalePoint.coe_ofSet _ _
/-- Membership characterization for `localePointOfWeaklyCauchyFilter`: `a` belongs to
`localePointOfWeaklyCauchyFilter hF` iff `∃ b : M, Order.RatherBelow b a ∧ localeEpsUpper b ∈ F`.
-/
@[simp, grind =] theorem mem_localePointOfWeaklyCauchyFilter_iff {M : Locale.{u}}
    [Order.IsRegularFrame M] {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) {a : M} :
    a ∈ localePointOfWeaklyCauchyFilter hF ↔
      ∃ b : M, Order.RatherBelow b a ∧ localeEpsUpper b ∈ F :=
  LocalePoint.mem_ofSet _
/-- Every cover neighborhood of `localePointOfWeaklyCauchyFilter hF` belongs to `F`. -/
theorem coverNhdsFilter_localePointOfWeaklyCauchyFilter_sets_subset {M : Locale.{u}}
    [Order.IsRegularFrame M] {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) :
    (coverNhdsFilter (localePointOfWeaklyCauchyFilter hF)).sets ⊆ F.sets := by
  intro U hU
  obtain ⟨a, haF, haU⟩ :=
    exists_localeEpsUpper_subset_of_isCoverNhds (mem_coverNhdsFilter_iff.mp hU)
  obtain ⟨b, hba, hbF⟩ := (mem_localePointOfWeaklyCauchyFilter_iff hF).mp haF
  exact Filter.mem_of_superset hbF ((localeEpsUpper_mono hba.le).trans haU)
/-- Every weakly Cauchy filter `F` on `LocalePoint M` is Cauchy-equivalent to the neighborhood
filter of `localePointOfWeaklyCauchyFilter hF`. -/
theorem cauchyFilterEquiv_localePointOfWeaklyCauchyFilter {M : Locale.{u}} [Order.IsRegularFrame M]
    {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) :
    CauchyFilterEquiv F (coverNhdsFilter (localePointOfWeaklyCauchyFilter hF)) :=
  cauchyFilterEquiv_of_sets_subset_right
    (isCauchyFilter_coverNhdsFilter (localePointOfWeaklyCauchyFilter hF))
    (coverNhdsFilter_localePointOfWeaklyCauchyFilter_sets_subset hF)

/-- Constructively, for every regular locale `M`, `LocalePoint M` is a strongly complete cover
space. -/
instance instIsStronglyCompleteCoverLocalePoint (M : Locale.{u}) [Order.IsRegularFrame M] :
    IsStronglyCompleteCover (LocalePoint M) where
  exists_cauchyFilterEquiv_coverNhdsFilter_of_isWeaklyCauchyFilter {_} hF :=
    ⟨localePointOfWeaklyCauchyFilter hF, cauchyFilterEquiv_localePointOfWeaklyCauchyFilter hF⟩
/-- The explicit point `localePointOfWeaklyCauchyFilter hF` coincides with the general limit
`weaklyCauchyFilterLim hF`. -/
theorem localePointOfWeaklyCauchyFilter_eq_weaklyCauchyFilterLim {M : Locale.{u}}
    [Order.IsRegularFrame M] {F : Filter (LocalePoint M)} (hF : IsWeaklyCauchyFilter F) :
    localePointOfWeaklyCauchyFilter hF = weaklyCauchyFilterLim hF :=
  eq_weaklyCauchyFilterLim_of_cauchyFilterEquiv hF
    (cauchyFilterEquiv_localePointOfWeaklyCauchyFilter hF)

/-! ### Proper locales, properness of $P(M)$, and full faithfulness -/

/-- A locale `M` is proper if $\varepsilon_*(\varnothing) = \bot$. -/
class IsProperLocale (M : Locale.{u}) : Prop where
  /-- The empty subset of `LocalePoint M` has bottom lower adjoint
  $\varepsilon_*(\varnothing) = \bot$. -/
  localeEpsLower_empty : localeEpsLower (M := M) ∅ = ⊥
/-- Unfolding characterization of `IsProperLocale`. -/
theorem isProperLocale_iff {M : Locale.{u}} :
    IsProperLocale M ↔ localeEpsLower (M := M) ∅ = ⊥ :=
  ⟨fun h ↦ h.localeEpsLower_empty, fun h ↦ ⟨h⟩⟩
/-- In a proper locale `M`, `localeEpsLower ∅ = ⊥`. -/
@[simp] theorem localeEpsLower_empty_eq_bot (M : Locale.{u}) [IsProperLocale M] :
    localeEpsLower (M := M) ∅ = ⊥ := IsProperLocale.localeEpsLower_empty

/-- If a locale `M` is proper, then the precover space `LocalePoint M` is proper. -/
instance instIsProperPrecoverLocalePoint (M : Locale.{u}) [IsProperLocale M] :
    IsProperPrecover (LocalePoint M) where
  isCauchyCover_of_union_singleton_empty {C} hC := by
    rw [isCauchyCover_localePoint_iff_sSup] at hC ⊢
    rwa [image_union, image_singleton, sSup_union, sSup_singleton,
      localeEpsLower_empty_eq_bot M, sup_bot_eq] at hC

/-- Characterization of proper locales via opens without points: a locale `M` is proper iff the
only open `a : M` satisfying `localeEpsUpper a = ∅` is `⊥`. -/
theorem isProperLocale_iff_forall_localeEpsUpper_eq_empty {M : Locale.{u}} :
    IsProperLocale M ↔ ∀ a : M, localeEpsUpper a = ∅ → a = ⊥ := by
  rw [isProperLocale_iff, localeEpsLower_def, sSup_eq_bot]; simp [subset_empty_iff]
/-- In a proper locale `M`, any open `a` with `localeEpsUpper a = ∅` equals `⊥`. -/
theorem eq_bot_of_localeEpsUpper_eq_empty {M : Locale.{u}} [IsProperLocale M] {a : M}
    (ha : localeEpsUpper a = ∅) : a = ⊥ :=
  isProperLocale_iff_forall_localeEpsUpper_eq_empty.mp ‹_› a ha
/-- Pointwise form of `eq_bot_of_localeEpsUpper_eq_empty`: if no point of a proper locale `M`
contains `a`, then `a = ⊥`. -/
theorem eq_bot_of_forall_localePoint_notMem {M : Locale.{u}} [IsProperLocale M] {a : M}
    (ha : ∀ F : LocalePoint M, a ∉ F) : a = ⊥ :=
  eq_bot_of_localeEpsUpper_eq_empty (by ext F; simp [ha F])

/-- Every spatial locale (`[Order.IsSpatial M]`) is proper. -/
instance instIsProperLocaleOfIsSpatial (M : Locale.{u}) [Order.IsSpatial M] :
    IsProperLocale M := by
  rw [isProperLocale_iff_forall_localeEpsUpper_eq_empty]; intro a ha
  refine le_bot_iff.mp (Order.IsSpatial.le_of_forall_pt fun ξ hξa ↦ False.elim ?_)
  have hmem : (LocalePoint.equivPT M).symm ξ ∈ localeEpsUpper a := by simp [hξa]
  rw [ha] at hmem; exact hmem
/-- For any topological space `X`, the spatial locale `Locale.of (TopologicalSpace.Opens X)` is
proper. -/
instance instIsProperLocaleOfOpens (X : Type u) [TopologicalSpace X] :
    IsProperLocale (Locale.of (TopologicalSpace.Opens X)) :=
  instIsProperLocaleOfIsSpatial (Locale.of (TopologicalSpace.Opens X))

private theorem localeFrameHom_le_of_localePointMap_eq {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] {f g : M ⟶ N} (hfg : localePointMap f = localePointMap g) (a : N) :
    localeFrameHom f a ≤ localeFrameHom g a := by
  conv_lhs => rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
  rw [map_sSup]; refine sSup_le ?_; rintro _ ⟨b, hba, rfl⟩
  have htop : localeFrameHom g bᶜ ⊔ localeFrameHom g a = ⊤ := by
    rw [← map_sup, Order.ratherBelow_iff.mp hba, map_top]
  have hdisj : localeFrameHom f b ⊓ localeFrameHom g bᶜ = ⊥ := by
    refine eq_bot_of_forall_localePoint_notMem fun F hF ↦ ?_
    obtain ⟨hfb, hgbc⟩ := F.inf_mem_iff.mp hF
    have hb : b ∈ localePointMap g F := by rw [← hfg]; exact mem_localePointMap_iff.mpr hfb
    have hbot : b ⊓ bᶜ ∈ localePointMap g F :=
      (localePointMap g F).inf_mem hb (mem_localePointMap_iff.mpr hgbc)
    rw [inf_compl_eq_bot] at hbot; exact (localePointMap g F).bot_notMem hbot
  calc
    localeFrameHom f b = localeFrameHom f b ⊓ ⊤ := (inf_top_eq _).symm
    _ = localeFrameHom f b ⊓ (localeFrameHom g bᶜ ⊔ localeFrameHom g a) := by rw [htop]
    _ = (localeFrameHom f b ⊓ localeFrameHom g bᶜ) ⊔
          (localeFrameHom f b ⊓ localeFrameHom g a) := inf_sup_left _ _ _
    _ = localeFrameHom f b ⊓ localeFrameHom g a := by rw [hdisj, bot_sup_eq]
    _ ≤ localeFrameHom g a := inf_le_right

/-- Faithfulness of $P$ from proper locales to regular locales: if `M` is proper and `N` is
regular, `localePointMap : (M ⟶ N) → (LocalePoint M → LocalePoint N)` is injective. -/
theorem localePointMap_injective {M N : Locale.{u}} [IsProperLocale M] [Order.IsRegularFrame N] :
    Function.Injective (localePointMap (M := M) (N := N)) := fun _ _ hfg ↦
  localeHom_ext fun a ↦ le_antisymm
    (localeFrameHom_le_of_localePointMap_eq hfg a)
    (localeFrameHom_le_of_localePointMap_eq hfg.symm a)
/-- Bundled `CoverMap` injectivity of `localePointCoverMap` when `M` is proper and `N` is regular.
-/
theorem localePointCoverMap_injective {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] : Function.Injective (localePointCoverMap (M := M) (N := N)) :=
  fun _ _ hfg ↦ localePointMap_injective (congrArg DFunLike.coe hfg)

private def pullLocaleEps {M N : Locale.{u}} (f : LocalePoint M → LocalePoint N) (b : N) : M :=
  localeEpsLower (f ⁻¹' localeEpsUpper b)
private theorem pullLocaleEps_inf {M N : Locale.{u}} (f : LocalePoint M → LocalePoint N)
    (b₁ b₂ : N) : pullLocaleEps f (b₁ ⊓ b₂) = pullLocaleEps f b₁ ⊓ pullLocaleEps f b₂ := by
  simp [pullLocaleEps, preimage_inter]
private theorem pullLocaleEps_bot {M N : Locale.{u}} [IsProperLocale M]
    (f : LocalePoint M → LocalePoint N) : pullLocaleEps f ⊥ = ⊥ := by simp [pullLocaleEps]
private theorem pullLocaleEps_compl_inf_self {M N : Locale.{u}} [IsProperLocale M]
    (f : LocalePoint M → LocalePoint N) (b : N) :
    pullLocaleEps f bᶜ ⊓ pullLocaleEps f b = ⊥ := by
  rw [← pullLocaleEps_inf, compl_inf_eq_bot, pullLocaleEps_bot]

/-- Explicit contravariant frame homomorphism $g^* : O_N \to O_M$ reconstructed from a cover map
`f : LocalePoint M → LocalePoint N` when `M` is proper and `N` is regular, sending
`a ↦ ⨆ (b : N) (_ : Order.RatherBelow b a), localeEpsLower (f ⁻¹' localeEpsUpper b)`. -/
def frameHomOfLocalePointCoverMap {M N : Locale.{u}} [IsProperLocale M] [Order.IsRegularFrame N]
    {f : LocalePoint M → LocalePoint N} (hf : IsCoverMap f) : FrameHom N M where
  toFun a := ⨆ (b : N) (_ : Order.RatherBelow b a), localeEpsLower (f ⁻¹' localeEpsUpper b)
  map_top' := by
    rw [eq_top_iff]; refine le_iSup₂_of_le (⊤ : N) (Order.ratherBelow_top ⊤) (by simp)
  map_inf' a₁ a₂ := by
    have hmono : ∀ {x y : N}, x ≤ y →
        (⨆ (b : N) (_ : Order.RatherBelow b x), pullLocaleEps f b) ≤
          ⨆ (b : N) (_ : Order.RatherBelow b y), pullLocaleEps f b :=
      fun hxy ↦ iSup₂_le fun b hbx ↦ le_iSup₂_of_le b (hbx.mono le_rfl hxy) le_rfl
    change (⨆ (b : N) (_ : Order.RatherBelow b (a₁ ⊓ a₂)), pullLocaleEps f b) =
      (⨆ (b₁ : N) (_ : Order.RatherBelow b₁ a₁), pullLocaleEps f b₁) ⊓
        (⨆ (b₂ : N) (_ : Order.RatherBelow b₂ a₂), pullLocaleEps f b₂)
    refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
    rw [iSup₂_inf_eq]; refine iSup₂_le fun b₁ hb₁ ↦ ?_
    rw [inf_iSup₂_eq]; refine iSup₂_le fun b₂ hb₂ ↦ ?_
    rw [← pullLocaleEps_inf]
    exact le_iSup₂_of_le (b₁ ⊓ b₂)
      ((hb₁.mono inf_le_left le_rfl).inf_right (hb₂.mono inf_le_right le_rfl)) le_rfl
  map_sSup' S := by
    let gStar : N → M := fun a ↦ ⨆ (b : N) (_ : Order.RatherBelow b a), pullLocaleEps f b
    have hmono : ∀ {x y : N}, x ≤ y → gStar x ≤ gStar y :=
      fun hxy ↦ iSup₂_le fun b hbx ↦ le_iSup₂_of_le b (hbx.mono le_rfl hxy) le_rfl
    change gStar (sSup S) = sSup (gStar '' S)
    refine le_antisymm ?_ ?_
    · let R : M := sSup (gStar '' S)
      refine iSup₂_le fun b hbS ↦ ?_
      let T : Set N := {b' : N | ∃ a ∈ S, Order.RatherBelow b' a}
      have hST : sSup S ≤ sSup T := by
        refine sSup_le fun a haS ↦ ?_
        rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
        exact sSup_le fun b' hb'a ↦ le_sSup ⟨a, haS, hb'a⟩
      have htopN : bᶜ ⊔ sSup T = ⊤ := by
        rw [eq_top_iff, ← Order.ratherBelow_iff.mp hbS]; exact sup_le_sup_left hST bᶜ
      have hcovM : IsCauchyCover
          ((fun V ↦ f ⁻¹' V) '' insert (localeEpsUpper bᶜ) (localeEpsUpper '' T)) :=
        isCoverMap_iff.mp hf _ (isCauchyCover_insert_image_localeEpsUpper htopN)
      have htopM : pullLocaleEps f bᶜ ⊔ R = ⊤ := by
        rw [eq_top_iff, ← isCauchyCover_localePoint_iff_sSup.mp hcovM]
        refine sSup_le ?_; rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
        rcases hV with rfl | ⟨b', ⟨a, haS, hb'a⟩, rfl⟩
        · exact le_sup_left
        · exact le_sup_of_le_right
            ((le_iSup₂_of_le b' hb'a le_rfl).trans (le_sSup (mem_image_of_mem gStar haS)))
      calc
        pullLocaleEps f b = pullLocaleEps f b ⊓ ⊤ := (inf_top_eq _).symm
        _ = pullLocaleEps f b ⊓ (pullLocaleEps f bᶜ ⊔ R) := by rw [htopM]
        _ = (pullLocaleEps f b ⊓ pullLocaleEps f bᶜ) ⊔ (pullLocaleEps f b ⊓ R) :=
          inf_sup_left _ _ _
        _ = pullLocaleEps f b ⊓ R := by
          rw [inf_comm (pullLocaleEps f b) (pullLocaleEps f bᶜ),
            pullLocaleEps_compl_inf_self, bot_sup_eq]
        _ ≤ R := inf_le_right
    · refine sSup_le ?_; rintro _ ⟨a, haS, rfl⟩; exact hmono (le_sSup haS)
/-- Definitional formula for `frameHomOfLocalePointCoverMap`. -/
theorem frameHomOfLocalePointCoverMap_def {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] {f : LocalePoint M → LocalePoint N} (hf : IsCoverMap f) :
    ⇑(frameHomOfLocalePointCoverMap hf) =
      fun a : N ↦ ⨆ (b : N) (_ : Order.RatherBelow b a),
        localeEpsLower (f ⁻¹' localeEpsUpper b) := by rfl
/-- Pointwise evaluation of `frameHomOfLocalePointCoverMap`. -/
@[simp] theorem frameHomOfLocalePointCoverMap_apply {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] {f : LocalePoint M → LocalePoint N} (hf : IsCoverMap f) (a : N) :
    frameHomOfLocalePointCoverMap hf a =
      ⨆ (b : N) (_ : Order.RatherBelow b a), localeEpsLower (f ⁻¹' localeEpsUpper b) := by rfl

/-- Applying `localePointMap` to the locale morphism induced by `frameHomOfLocalePointCoverMap hf`
recovers the original cover map `f`. -/
@[simp] theorem localePointMap_localeHomOfFrameHom_frameHomOfLocalePointCoverMap {M N : Locale.{u}}
    [IsProperLocale M] [Order.IsRegularFrame N] {f : LocalePoint M → LocalePoint N}
    (hf : IsCoverMap f) :
    localePointMap (localeHomOfFrameHom (frameHomOfLocalePointCoverMap hf)) = f := by
  funext F; ext a
  rw [mem_localePointMap_iff, localeFrameHom_localeHomOfFrameHom,
    frameHomOfLocalePointCoverMap_apply, F.biSup_mem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hba, hbF⟩
    exact (f F).mem_of_le (localeEpsUpper_localeEpsLower_subset (f ⁻¹' localeEpsUpper b) hbF)
      hba.le
  · intro ha
    obtain ⟨b, hbfF, hba⟩ := (f F).exists_ratherBelow_mem ha
    obtain ⟨c, hcfF, hcb⟩ := (f F).exists_ratherBelow_mem hbfF
    have hcovM : IsCauchyCover
        ((fun V ↦ f ⁻¹' V) '' {localeEpsUpper cᶜ, localeEpsUpper b}) :=
      isCoverMap_iff.mp hf _ (isCauchyCover_pair_localeEpsUpper (Order.ratherBelow_iff.mp hcb))
    rw [image_pair] at hcovM
    have htopM : localeEpsLower (f ⁻¹' localeEpsUpper cᶜ) ⊔
        localeEpsLower (f ⁻¹' localeEpsUpper b) = ⊤ := by
      have hs := isCauchyCover_localePoint_iff_sSup.mp hcovM
      rwa [image_pair, sSup_pair] at hs
    rcases F.sup_mem_iff.mp (htopM ▸ F.top_mem) with hcF | hbF
    · have hcc : cᶜ ∈ f F := localeEpsUpper_localeEpsLower_subset (f ⁻¹' localeEpsUpper cᶜ) hcF
      have hbot : c ⊓ cᶜ ∈ f F := (f F).inf_mem hcfF hcc
      rw [inf_compl_eq_bot] at hbot; exact False.elim ((f F).bot_notMem hbot)
    · exact ⟨b, hba, hbF⟩

/-- Reconstructing `frameHomOfLocalePointCoverMap` from `localePointMap g` recovers
`localeFrameHom g`. -/
@[simp] theorem frameHomOfLocalePointCoverMap_localePointMap {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] (g : M ⟶ N) :
    frameHomOfLocalePointCoverMap (isCoverMap_localePointMap g) = localeFrameHom g := by
  have heq : localeHomOfFrameHom (frameHomOfLocalePointCoverMap (isCoverMap_localePointMap g)) =
      g := localePointMap_injective
    (localePointMap_localeHomOfFrameHom_frameHomOfLocalePointCoverMap (isCoverMap_localePointMap g))
  simpa using congrArg localeFrameHom heq

/-- Fullness and faithfulness equivalence: when `M` is a proper locale and `N` is a regular locale,
`localePointCoverMap` defines a bijection `(M ⟶ N) ≃ CoverMap (LocalePoint M) (LocalePoint N)`. -/
def localeHomEquivCoverMap (M N : Locale.{u}) [IsProperLocale M] [Order.IsRegularFrame N] :
    (M ⟶ N) ≃ CoverMap (LocalePoint M) (LocalePoint N) where
  toFun := localePointCoverMap
  invFun f := localeHomOfFrameHom (frameHomOfLocalePointCoverMap f.isCoverMap)
  left_inv g := by simp
  right_inv f := CoverMap.ext fun F ↦
    congrFun (localePointMap_localeHomOfFrameHom_frameHomOfLocalePointCoverMap f.isCoverMap) F
/-- Applying `localeHomEquivCoverMap M N` evaluates `localePointCoverMap`. -/
@[simp] theorem localeHomEquivCoverMap_apply {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] (g : M ⟶ N) :
    localeHomEquivCoverMap M N g = localePointCoverMap g := by rfl
/-- Applying `(localeHomEquivCoverMap M N).symm` reconstructs the locale morphism via
`frameHomOfLocalePointCoverMap`. -/
@[simp] theorem localeHomEquivCoverMap_symm_apply {M N : Locale.{u}} [IsProperLocale M]
    [Order.IsRegularFrame N] (f : CoverMap (LocalePoint M) (LocalePoint N)) :
    (localeHomEquivCoverMap M N).symm f =
      localeHomOfFrameHom (frameHomOfLocalePointCoverMap f.isCoverMap) := by rfl
/-- When `M` is proper and `N` is regular, `localePointCoverMap` is bijective. -/
theorem localePointCoverMap_bijective (M N : Locale.{u}) [IsProperLocale M]
    [Order.IsRegularFrame N] :
    Function.Bijective (localePointCoverMap (M := M) (N := N)) :=
  (localeHomEquivCoverMap M N).bijective

/-! ### Full subcategories of proper regular locales and proper strongly complete cover spaces -/

/-- The full subcategory of `Locale` consisting of proper regular locales. -/
abbrev ProperRegLocale : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun M : Locale.{u} ↦ IsProperLocale M ∧ Order.IsRegularFrame M)
/-- Underlying `IsProperLocale` instance for an object of `ProperRegLocale`. -/
instance instIsProperLocaleProperRegLocaleObj (M : ProperRegLocale.{u}) : IsProperLocale M.obj :=
  M.property.1
/-- Underlying `Order.IsRegularFrame` instance for an object of `ProperRegLocale`. -/
scoped instance instIsRegularFrameProperRegLocaleObj (M : ProperRegLocale.{u}) :
    Order.IsRegularFrame M.obj := M.property.2
/-- Construct an object of `ProperRegLocale` from a proper regular locale `M`. -/
@[expose] def ProperRegLocale.of (M : Locale.{u}) [IsProperLocale M] [Order.IsRegularFrame M] :
    ProperRegLocale.{u} := ⟨M, ⟨inferInstance, inferInstance⟩⟩
/-- Full subcategory inclusion functor from `ProperRegLocale` into `Locale`. -/
@[expose] def properRegLocaleToLocale : ProperRegLocale.{u} ⥤ Locale.{u} := ObjectProperty.ι _
/-- Restricted point functor from `ProperRegLocale` to `CovCat`. -/
@[expose] def properRegLocaleToCov : ProperRegLocale.{u} ⥤ CovCat.{u} where
  obj M := CovCat.of (LocalePoint M.obj)
  map f := CovCat.ofHom (localePointCoverMap f.hom)
  map_id M := by refine CovCat.ext fun F ↦ by simp
  map_comp f g := by refine CovCat.ext fun F ↦ by simp
/-- Fully faithful witness for `properRegLocaleToCov : ProperRegLocale ⥤ CovCat`. -/
def properRegLocaleToCovFullyFaithful : properRegLocaleToCov.{u}.FullyFaithful where
  preimage {M N} f := ObjectProperty.homMk ((localeHomEquivCoverMap M.obj N.obj).symm f.hom)
  map_preimage {M N} f := CovCat.ext fun F ↦
    DFunLike.congr_fun ((localeHomEquivCoverMap M.obj N.obj).apply_symm_apply f.hom) F
  preimage_map {M N} g := by
    apply ObjectProperty.hom_ext
    exact (localeHomEquivCoverMap M.obj N.obj).symm_apply_apply g.hom
/-- Fullness instance for `properRegLocaleToCov`. -/
instance instFullProperRegLocaleToCov : properRegLocaleToCov.{u}.Full :=
  properRegLocaleToCovFullyFaithful.full
/-- Faithfulness instance for `properRegLocaleToCov`. -/
instance instFaithfulProperRegLocaleToCov : properRegLocaleToCov.{u}.Faithful :=
  properRegLocaleToCovFullyFaithful.faithful

/-- The full subcategory of `CovCat` consisting of proper strongly complete cover spaces. -/
abbrev ProperStrongComplCovCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : CovCat.{u} ↦ IsProperPrecover X ∧ IsStronglyCompleteCover X)
/-- Underlying `IsProperPrecover` instance for an object of `ProperStrongComplCovCat`. -/
instance instIsProperPrecoverProperStrongComplCovCatObj (X : ProperStrongComplCovCat.{u}) :
    IsProperPrecover X.obj := X.property.1
/-- Underlying `IsStronglyCompleteCover` instance for an object of `ProperStrongComplCovCat`. -/
instance instIsStronglyCompleteCoverProperStrongComplCovCatObj
    (X : ProperStrongComplCovCat.{u}) : IsStronglyCompleteCover X.obj := X.property.2
/-- Underlying `IsStronglyRegularCover` instance for an object of `ProperStrongComplCovCat`. -/
instance instIsStronglyRegularCoverProperStrongComplCovCatObj
    (X : ProperStrongComplCovCat.{u}) : IsStronglyRegularCover X.obj :=
  X.property.2.toIsStronglyRegularCover
/-- Construct an object of `ProperStrongComplCovCat` from a proper strongly complete cover
space. -/
@[expose] def ProperStrongComplCovCat.of (X : Type u) [CoverSpace X] [IsProperPrecover X]
    [IsStronglyCompleteCover X] : ProperStrongComplCovCat.{u} :=
  ⟨CovCat.of X, ⟨inferInstance, inferInstance⟩⟩
/-- Full subcategory inclusion functor from `ProperStrongComplCovCat` into `CovCat`. -/
@[expose] def properStrongComplCovToCov : ProperStrongComplCovCat.{u} ⥤ CovCat.{u} :=
  ObjectProperty.ι _
/-- Restricted point functor from proper regular locales to proper strongly complete cover spaces.
-/
@[expose] def properRegLocaleToProperStrongComplCov :
    ProperRegLocale.{u} ⥤ ProperStrongComplCovCat.{u} where
  obj M := ProperStrongComplCovCat.of (LocalePoint M.obj)
  map f := ObjectProperty.homMk (CovCat.ofHom (localePointCoverMap f.hom))
  map_id _ := by apply ObjectProperty.hom_ext; exact CovCat.ext fun _ ↦ rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; exact CovCat.ext fun _ ↦ rfl
/-- Fully faithful witness for `properRegLocaleToProperStrongComplCov`. -/
def properRegLocaleToProperStrongComplCovFullyFaithful :
    properRegLocaleToProperStrongComplCov.{u}.FullyFaithful where
  preimage {M N} f := ObjectProperty.homMk ((localeHomEquivCoverMap M.obj N.obj).symm f.hom.hom)
  map_preimage {M N} f := by
    apply ObjectProperty.hom_ext
    refine CovCat.ext fun F ↦ ?_
    exact DFunLike.congr_fun ((localeHomEquivCoverMap M.obj N.obj).apply_symm_apply f.hom.hom) F
  preimage_map {M N} g := by
    apply ObjectProperty.hom_ext
    exact (localeHomEquivCoverMap M.obj N.obj).symm_apply_apply g.hom
/-- Fullness instance for `properRegLocaleToProperStrongComplCov`. -/
instance instFullProperRegLocaleToProperStrongComplCov :
    properRegLocaleToProperStrongComplCov.{u}.Full :=
  properRegLocaleToProperStrongComplCovFullyFaithful.full
/-- Faithfulness instance for `properRegLocaleToProperStrongComplCov`. -/
instance instFaithfulProperRegLocaleToProperStrongComplCov :
    properRegLocaleToProperStrongComplCov.{u}.Faithful :=
  properRegLocaleToProperStrongComplCovFullyFaithful.faithful

end Papers.arxiv_2412_20835
