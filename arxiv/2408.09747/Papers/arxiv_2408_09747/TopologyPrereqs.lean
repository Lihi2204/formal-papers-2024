module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Samanta, S. Jana, S. Kar, "Quotient of
   Topological Ternary Semigroup", arXiv:2408.09747, https://arxiv.org/abs/2408.09747v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Hemicompact
public import PaperLib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Coherent

/-!
# Topological Prerequisites for Quotients of Topological Ternary Semigroups

This module formalizes the general-topology definitions, separation lemmas, and quotient theorems
used in `main.tex` to construct quotients of topological ternary
semigroups and groups.

## Main declarations

* `IsKSpace`, `isKSpace_def`, `isKSpace_iff`: Hausdorff spaces with the topology coherent with
  their compact subsets.
* `IsKwSpace`, `isKwSpace_def`, `isKwSpace_iff`, `IsKwSpace.exists_monotone_compact_cover`,
  `IsKwSpace.of_compactSpace`, `IsKwSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace`,
  `IsKwSpace.compactlyCoherentSpace`, `IsKwSpace.hemicompactSpace`: $k_w$-spaces, monotonicity via
  `Set.accumulate`, permanence from compact and weakly locally compact $\sigma$-compact spaces, and
  comparison with compactly coherent and hemicompact spaces.
* `IsClosedRel`, `isClosedRel_def`, `isClosedRel_iff`: closed equivalence relations on topological
  spaces.
* `isClosed_saturation_of_isCompact`: closedness of $\pi_\rho^{-1}(\pi_\rho(K))$ for compact $K$
  under a closed equivalence relation $\rho$.
* `isClosedMap_quotientMk_of_compact`, `isClosedQuotientMap_quotientMk_of_compact`,
  `isOpen_kernImage_quotientMk`, `isSaturated_kernImage_quotientMk`,
  `exists_isOpen_isClosed_saturated_between_of_compact`, `t2Space_quotient_of_compact`: properties
  of closed equivalence relations on compact Hausdorff spaces.
* `exists_compact_exhaustion`, `exists_open_prod3_subset`: compact exhaustions of locally compact
  $\sigma$-compact spaces and the three-factor generalized tube lemma.
* `isKwSpace_quotient_of_isKwSpace`, `t2Space_quotient_of_isKwSpace`,
  `isQuotientMap_prod3_of_isKwSpace`, `isQuotientMap_prod2_of_isKwSpace`: Hausdorffness, $k_w$,
  and triple/binary product quotient theorems for quotients of Hausdorff $k_w$-spaces by closed
  equivalence relations.

## Source correspondence

Cites `main.tex`:

* Section 2, Definition 2.9 (`IsKSpace`, `isKSpace_def`, `isKSpace_iff`), Definition 2.11 and
  Remark (`IsKwSpace`, `IsKwSpace.of_compactSpace`,
  `IsKwSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace`), Definition 2.12 (`IsClosedRel`).
* Section 3, Lemma `\ref{L: lem2}` (`preimage_diagonal_quotientMk`), Lemma `\ref{L:lem3}`
  (`isClosed_saturation_of_isCompact`), Lemma `\ref{L:lem4}`(a)-(d)
  (`isClosedMap_quotientMk_of_compact`, `isOpen_kernImage_quotientMk`,
  `isSaturated_kernImage_quotientMk`, `exists_isOpen_isClosed_saturated_between_of_compact`,
  `t2Space_quotient_of_compact`), Lemma `\ref{L:lem5}` (`exists_compact_exhaustion`), Lemma
  `\ref{L:lem6}` (`exists_open_prod3_subset`), and the Hausdorff $k_w$-space quotient ingredients of
  Theorem `\ref{T: th3}` and Theorem `\ref{ch6:t:locally comp}` (`isKwSpace_quotient_of_isKwSpace`,
  `t2Space_quotient_of_isKwSpace`, `isQuotientMap_prod3_of_isKwSpace`).

## Formalization Notes

None.
-/

@[expose] public section

section SaturatedSets

/-- A subset `s` of `X` is `ρ`-saturated if it is closed under equivalence `ρ`. -/
def _root_.Setoid.IsSaturated {X : Type*} (ρ : Setoid X) (s : Set X) : Prop :=
  ∀ ⦃x y : X⦄, ρ x y → x ∈ s → y ∈ s

/-- Preimages under `Quotient.mk ρ` are `ρ`-saturated. -/
theorem _root_.Setoid.isSaturated_preimage_quotientMk {X : Type*} (ρ : Setoid X)
    (s : Set (Quotient ρ)) :
    ρ.IsSaturated (Quotient.mk ρ ⁻¹' s) := by
  intro x y hxy hx
  change Quotient.mk ρ y ∈ s
  rw [← Quotient.eq.mpr hxy]
  exact hx

/-- Arbitrary unions of `ρ`-saturated sets are `ρ`-saturated. -/
theorem _root_.Setoid.isSaturated_iUnion {X : Type*} {ι : Sort*} (ρ : Setoid X) {f : ι → Set X}
    (hf : ∀ i, ρ.IsSaturated (f i)) :
    ρ.IsSaturated (⋃ i, f i) := by
  intro x y hxy hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  exact Set.mem_iUnion.mpr ⟨i, hf i hxy hxi⟩

/-- A `ρ`-saturated set equals the preimage of its image under `Quotient.mk ρ`. -/
theorem _root_.Setoid.IsSaturated.preimage_image_quotientMk {X : Type*} {ρ : Setoid X} {s : Set X}
    (hs : ρ.IsSaturated s) :
    Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact hs (Quotient.eq.mp hyx) hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The image of a `ρ`-saturated set under `Quotient.mk ρ` is open iff the set is open. -/
theorem _root_.Setoid.IsSaturated.isOpen_image_quotientMk_iff {X : Type*} [TopologicalSpace X]
    {ρ : Setoid X} {s : Set X} (hs : ρ.IsSaturated s) :
    IsOpen (Quotient.mk ρ '' s) ↔ IsOpen s := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  change IsOpen (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' s)) ↔ IsOpen s
  rw [hs.preimage_image_quotientMk]

/-- The image of a `ρ`-saturated set under `Quotient.mk ρ` is closed iff the set is closed. -/
theorem _root_.Setoid.IsSaturated.isClosed_image_quotientMk_iff {X : Type*} [TopologicalSpace X]
    {ρ : Setoid X} {s : Set X} (hs : ρ.IsSaturated s) :
    IsClosed (Quotient.mk ρ '' s) ↔ IsClosed s := by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  change IsClosed (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' s)) ↔ IsClosed s
  rw [hs.preimage_image_quotientMk]

/-- An equivalence relation `ρ` on a topological space has saturated open separation if every pair
of inequivalent points can be separated by disjoint `ρ`-saturated open sets. -/
def _root_.Setoid.HasSaturatedOpenSeparation {X : Type*} [TopologicalSpace X]
    (ρ : Setoid X) : Prop :=
  ∀ ⦃x y : X⦄, ¬ ρ x y →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ ρ.IsSaturated U ∧ ρ.IsSaturated V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V

/-- If `ρ` has saturated open separation, then `Quotient ρ` is Hausdorff. -/
theorem _root_.Setoid.HasSaturatedOpenSeparation.t2Space_quotient {X : Type*} [TopologicalSpace X]
    {ρ : Setoid X} (h : ρ.HasSaturatedOpenSeparation) :
    T2Space (Quotient ρ) := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q₁
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective q₂
  have hnot : ¬ ρ x y := fun hxy ↦ hne (Quotient.eq.mpr hxy)
  obtain ⟨U, V, hUo, hVo, hUs, hVs, hxU, hyV, hUV⟩ := h hnot
  refine ⟨Quotient.mk ρ '' U, Quotient.mk ρ '' V,
    hUs.isOpen_image_quotientMk_iff.mpr hUo,
    hVs.isOpen_image_quotientMk_iff.mpr hVo,
    Set.mem_image_of_mem _ hxU, Set.mem_image_of_mem _ hyV, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, haU, rfl⟩ ⟨b, hbV, hba⟩
  exact Set.disjoint_left.mp hUV haU (hVs (Quotient.eq.mp hba) hbV)

end SaturatedSets

namespace Papers.arxiv_2408_09747

open Filter Set Topology

/-! ### Topological spaces: $k$-spaces, $k_w$-spaces, and closed equivalence relations -/

section Definitions

/-- A topological space $X$ is a $k$-space if it is Hausdorff (`T2Space X`) and carries the
weak topology determined by its compact subspaces (`CompactlyCoherentSpace X`). -/
def IsKSpace (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ CompactlyCoherentSpace X

/-- Definitional unfolding of `IsKSpace`. -/
lemma isKSpace_def (X : Type*) [TopologicalSpace X] :
    IsKSpace X = (T2Space X ∧ CompactlyCoherentSpace X) :=
  rfl

/-- Unfolding equivalence for `IsKSpace`. -/
@[simp, grind =]
lemma isKSpace_iff {X : Type*} [TopologicalSpace X] :
    IsKSpace X ↔ T2Space X ∧ CompactlyCoherentSpace X :=
  Iff.rfl

/-- A $k$-space is Hausdorff. -/
theorem IsKSpace.t2Space {X : Type*} [TopologicalSpace X] (h : IsKSpace X) : T2Space X :=
  h.1

/-- A $k$-space is compactly coherent. -/
theorem IsKSpace.compactlyCoherentSpace {X : Type*} [TopologicalSpace X] (h : IsKSpace X) :
    CompactlyCoherentSpace X :=
  h.2

/-- A topological space $X$ is a $k_w$-space if there exists a countable sequence $(K_n)$ of
compact subsets covering $X$ such that the topology on $X$ is coherent with $\{K_n \mid n \in
\mathbb{N}\}$. -/
def IsKwSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ K : ℕ → Set X,
    (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧ Topology.IsCoherentWith (Set.range K)

/-- Definitional unfolding of `IsKwSpace`. -/
lemma isKwSpace_def (X : Type*) [TopologicalSpace X] :
    IsKwSpace X =
      (∃ K : ℕ → Set X,
        (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧
          Topology.IsCoherentWith (Set.range K)) :=
  rfl

/-- Unfolding equivalence for `IsKwSpace`. -/
@[simp, grind =]
lemma isKwSpace_iff {X : Type*} [TopologicalSpace X] :
    IsKwSpace X ↔
      ∃ K : ℕ → Set X,
        (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧
          Topology.IsCoherentWith (Set.range K) :=
  Iff.rfl

/-- Every $k_w$-space admits a monotone sequence of compact subsets covering $X$ with which its
topology is coherent, obtained by accumulating any witnessing compact cover. -/
theorem IsKwSpace.exists_monotone_compact_cover {X : Type*} [TopologicalSpace X]
    (h : IsKwSpace X) :
    ∃ K : ℕ → Set X,
      Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧
        Topology.IsCoherentWith (Set.range K) := by
  obtain ⟨K, hKc, hKu, hKcoh⟩ := h
  refine ⟨Set.accumulate K, Set.monotone_accumulate, fun n ↦ isCompact_accumulate hKc n, ?_, ?_⟩
  · rw [Set.iUnion_accumulate, hKu]
  · exact hKcoh.enlarge fun s ⟨n, hn⟩ ↦
      ⟨Set.accumulate K n, Set.mem_range_self n, hn ▸ Set.subset_accumulate⟩

/-- Every compact topological space is a $k_w$-space. -/
theorem IsKwSpace.of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    IsKwSpace X :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isCompact_univ, Set.iUnion_const _,
    Topology.IsCoherentWith.of_nhds fun _ ↦ ⟨Set.univ, Set.mem_range_self 0, Filter.univ_mem⟩⟩

/-- Every weakly locally compact $\sigma$-compact topological space is a $k_w$-space. -/
theorem IsKwSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] :
    IsKwSpace X := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  refine ⟨K, K.isCompact, K.iUnion_eq, Topology.IsCoherentWith.of_nhds fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.exists_mem_nhds x
  exact ⟨K n, Set.mem_range_self n, hn⟩

/-- Every $k_w$-space is compactly coherent. -/
theorem IsKwSpace.compactlyCoherentSpace {X : Type*} [TopologicalSpace X] (h : IsKwSpace X) :
    CompactlyCoherentSpace X := by
  obtain ⟨K, hKc, -, hKcoh⟩ := h
  exact ⟨hKcoh.mono (Set.range_subset_iff.mpr hKc)⟩

/-- Every Hausdorff $k_w$-space is a $k$-space. -/
theorem IsKwSpace.isKSpace {X : Type*} [TopologicalSpace X] [T2Space X] (h : IsKwSpace X) :
    IsKSpace X :=
  ⟨inferInstance, h.compactlyCoherentSpace⟩

/-- Every $k_w$-space is $\sigma$-compact. -/
theorem IsKwSpace.sigmaCompactSpace {X : Type*} [TopologicalSpace X] (h : IsKwSpace X) :
    SigmaCompactSpace X := by
  obtain ⟨K, hKc, hKu, -⟩ := h
  exact ⟨⟨K, hKc, hKu⟩⟩

/-- In a $T_1$ $k_w$-space, every compact subset is contained in a stage of any monotone compact
cover witnessing the $k_w$-topology. -/
theorem IsKwSpace.exists_subset_of_isCompact {X : Type*} [TopologicalSpace X] [T1Space X]
    {K : ℕ → Set X} (hmono : Monotone K) (hKu : ⋃ n, K n = Set.univ)
    (hKcoh : Topology.IsCoherentWith (Set.range K)) {L : Set X} (hL : IsCompact L) :
    ∃ n, L ⊆ K n :=
  Topology.IsCoherentWith.exists_subset_of_isCompact hmono hKcoh hKu hL

/-- Every $T_1$ (in particular, Hausdorff) $k_w$-space is hemicompact. -/
theorem IsKwSpace.hemicompactSpace {X : Type*} [TopologicalSpace X] [T1Space X]
    (h : IsKwSpace X) :
    HemicompactSpace X := by
  obtain ⟨K, hmono, hKc, hKu, hKcoh⟩ := h.exists_monotone_compact_cover
  exact ⟨⟨K, hKc, fun _ hL ↦ Topology.IsCoherentWith.exists_subset_of_isCompact hmono hKcoh hKu hL⟩⟩

/-- An equivalence relation $\rho$ on a topological space $X$ is closed if its graph
$\{(x, y) \in X \times X \mid \rho\,x\,y\}$ is a closed subset of $X \times X$. -/
def IsClosedRel {X : Type*} [TopologicalSpace X] (ρ : Setoid X) : Prop :=
  IsClosed {p : X × X | ρ p.1 p.2}

/-- Definitional unfolding of `IsClosedRel`. -/
lemma isClosedRel_def {X : Type*} [TopologicalSpace X] (ρ : Setoid X) :
    IsClosedRel ρ = IsClosed {p : X × X | ρ p.1 p.2} :=
  rfl

/-- Unfolding equivalence for `IsClosedRel`. -/
@[simp, grind =]
lemma isClosedRel_iff {X : Type*} [TopologicalSpace X] {ρ : Setoid X} :
    IsClosedRel ρ ↔ IsClosed {p : X × X | ρ p.1 p.2} :=
  Iff.rfl

/-- Pullback of a closed equivalence relation along a continuous map is closed. -/
theorem IsClosedRel.comap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ρ : Setoid X} (hρ : IsClosedRel ρ) {f : Y → X} (hf : Continuous f) :
    IsClosedRel (ρ.comap f) :=
  hρ.preimage (hf.prodMap hf)

/-- The graph of an equivalence relation $\rho$ on $X$ equals the preimage of the diagonal of
`Quotient ρ` under `Prod.map (Quotient.mk ρ) (Quotient.mk ρ)`. -/
theorem preimage_diagonal_quotientMk {X : Type*} (ρ : Setoid X) :
    Prod.map (Quotient.mk ρ) (Quotient.mk ρ) ⁻¹' Set.diagonal (Quotient ρ) =
      {p : X × X | ρ p.1 p.2} := by
  ext ⟨x, y⟩
  simp [Set.diagonal, Quotient.eq]

/-- A closed equivalence relation has closed equivalence classes. -/
theorem IsClosedRel.isClosed_equivClass {X : Type*} [TopologicalSpace X] {ρ : Setoid X}
    (hρ : IsClosedRel ρ) (x : X) :
    IsClosed {y : X | ρ x y} :=
  hρ.preimage (continuous_const.prodMk continuous_id)

/-- The quotient of any topological space by a closed equivalence relation is $T_1$. -/
theorem IsClosedRel.t1Space_quotient {X : Type*} [TopologicalSpace X] {ρ : Setoid X}
    (hρ : IsClosedRel ρ) :
    T1Space (Quotient ρ) :=
  ⟨fun q ↦ Quotient.inductionOn q fun x ↦ by
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    convert hρ.isClosed_equivClass x using 1
    ext y
    exact ⟨fun h ↦ ρ.symm (Quotient.eq.mp h), fun h ↦ Quotient.eq.mpr (ρ.symm h)⟩⟩

end Definitions

/-! ### Closed saturation, compact Hausdorff quotients, exhaustions, and triple tube lemma -/

section CompactAndClosedQuotients

/-- The $\rho$-saturation $\pi_\rho^{-1}(\pi_\rho(K))$ of a compact subset $K \subseteq X$ under
a closed equivalence relation $\rho$ is closed in $X$. -/
theorem isClosed_saturation_of_isCompact {X : Type*} [TopologicalSpace X] {ρ : Setoid X}
    (hρ : IsClosedRel ρ) {K : Set X} (hK : IsCompact K) :
    IsClosed (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let φ : X × K → X × X := fun p ↦ (p.1, p.2.1)
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let S : Set (X × K) := φ ⁻¹' {p : X × X | ρ p.1 p.2}
  have hS : IsClosed S := hρ.preimage hφ
  have himg : Prod.fst '' S = Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' K) := by
    ext x
    constructor
    · rintro ⟨⟨x', k⟩, hkS, rfl⟩
      exact ⟨k.1, k.2, Quotient.eq.mpr (ρ.symm hkS)⟩
    · rintro ⟨y, hyK, hyx⟩
      exact ⟨(x, ⟨y, hyK⟩), ρ.symm (Quotient.eq.mp hyx), rfl⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

/-- The quotient projection from a compact space modulo a closed equivalence relation is a closed
map. -/
theorem isClosedMap_quotientMk_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    IsClosedMap (Quotient.mk ρ) := by
  intro F hF
  have hsat : IsClosed (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F)) :=
    isClosed_saturation_of_isCompact hρ hF.isCompact
  exact isQuotientMap_quotient_mk'.isClosed_preimage.mp hsat

/-- The quotient projection from a compact space modulo a closed equivalence relation is a closed
quotient map. -/
theorem isClosedQuotientMap_quotientMk_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    IsClosedQuotientMap (Quotient.mk ρ) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isClosedMap_quotientMk_of_compact hρ⟩

private lemma preimage_kernImage_quotientMk_eq {X : Type*} (ρ : Setoid X) (V : Set X) :
    Quotient.mk ρ ⁻¹' Set.kernImage (Quotient.mk ρ) V =
      {x : X | Quotient.mk ρ ⁻¹' {Quotient.mk ρ x} ⊆ V} := by
  ext x
  simp [Set.kernImage, Set.subset_def]

/-- For an open set $V$ in a compact space $X$ with a closed equivalence relation $\rho$,
`Set.kernImage (Quotient.mk ρ) V` is open in `Quotient ρ`. -/
theorem isOpen_set_kernImage_quotientMk {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : Setoid X} (hρ : IsClosedRel ρ) {V : Set X} (hV : IsOpen V) :
    IsOpen (Set.kernImage (Quotient.mk ρ) V) :=
  isClosedMap_iff_kernImage.mp (isClosedMap_quotientMk_of_compact hρ) hV

/-- For an open set $V$ in a compact space $X$ with a closed equivalence relation $\rho$, the
saturated core $\{x \in X \mid \pi_\rho^{-1}(\pi_\rho(x)) \subseteq V\}$ is open in $X$. -/
theorem isOpen_kernImage_quotientMk {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : Setoid X} (hρ : IsClosedRel ρ) {V : Set X} (hV : IsOpen V) :
    IsOpen {x : X | Quotient.mk ρ ⁻¹' {Quotient.mk ρ x} ⊆ V} := by
  rw [← preimage_kernImage_quotientMk_eq]
  exact (isOpen_set_kernImage_quotientMk hρ hV).preimage continuous_quotient_mk'

/-- The saturated core $\{x \in X \mid \pi_\rho^{-1}(\pi_\rho(x)) \subseteq V\}$ is
$\rho$-saturated for every subset $V \subseteq X$. -/
theorem isSaturated_kernImage_quotientMk {X : Type*} {ρ : Setoid X} (V : Set X) :
    ρ.IsSaturated {x : X | Quotient.mk ρ ⁻¹' {Quotient.mk ρ x} ⊆ V} := by
  rw [← preimage_kernImage_quotientMk_eq]
  exact ρ.isSaturated_preimage_quotientMk _

/-- In a compact Hausdorff space $X$ with a closed equivalence relation $\rho$, if a closed
$\rho$-saturated set $A$ is contained in an open set $W$, then there exist an open
$\rho$-saturated set $U$ and a closed $\rho$-saturated set $K$ such that $A \subseteq U \subseteq
K \subseteq W$. -/
theorem exists_isOpen_isClosed_saturated_between_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ρ : Setoid X} (hρ : IsClosedRel ρ) {A W : Set X}
    (hAc : IsClosed A) (hAs : ρ.IsSaturated A) (hWo : IsOpen W) (hAW : A ⊆ W) :
    ∃ U K : Set X,
      IsOpen U ∧ IsClosed K ∧ ρ.IsSaturated U ∧ ρ.IsSaturated K ∧
        A ⊆ U ∧ U ⊆ K ∧ K ⊆ W := by
  have : NormalSpace (Quotient ρ) :=
    (isClosedQuotientMap_quotientMk_of_compact hρ).normalSpace
  have hBc : IsClosed (Quotient.mk ρ '' A) := hAs.isClosed_image_quotientMk_iff.mpr hAc
  have hW0o : IsOpen (Set.kernImage (Quotient.mk ρ) W) :=
    isOpen_set_kernImage_quotientMk hρ hWo
  have hBW0 : Quotient.mk ρ '' A ⊆ Set.kernImage (Quotient.mk ρ) W := by
    rintro _ ⟨a, ha, rfl⟩ x hxa
    exact hAW (hAs (Quotient.eq.mp hxa.symm) ha)
  obtain ⟨U₀, hU₀o, hBU₀, hclU₀⟩ := normal_exists_closure_subset hBc hW0o hBW0
  refine ⟨Quotient.mk ρ ⁻¹' U₀, Quotient.mk ρ ⁻¹' closure U₀,
    hU₀o.preimage continuous_quotient_mk',
    isClosed_closure.preimage continuous_quotient_mk',
    ρ.isSaturated_preimage_quotientMk U₀,
    ρ.isSaturated_preimage_quotientMk (closure U₀),
    fun a ha ↦ hBU₀ (Set.mem_image_of_mem _ ha),
    Set.preimage_mono subset_closure,
    fun x hx ↦ hclU₀ hx rfl⟩

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    T2Space (Quotient ρ) :=
  have := (isClosedQuotientMap_quotientMk_of_compact hρ).t4Space
  inferInstance

/-- Every locally compact $\sigma$-compact space admits an exhaustion $(K_n)$ by compact sets
with $K_n \subseteq \mathrm{int}(K_{n+1})$ for all $n$. -/
theorem exists_compact_exhaustion {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] :
    ∃ K : ℕ → Set X,
      (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧ ∀ n, K n ⊆ interior (K (n + 1)) :=
  let K : CompactExhaustion X := CompactExhaustion.choice X
  ⟨K, K.isCompact, K.iUnion_eq, K.subset_interior_succ⟩

/-- Three-factor generalized tube lemma: if $f : X \times Y \times Z \to W$ is continuous and maps
a product $A \times B \times C$ of compact sets into an open set $D \subseteq W$, then there
exist open neighborhoods $P \supseteq A$, $Q \supseteq B$, $R \supseteq C$ with
$f(P \times Q \times R) \subseteq D$. -/
theorem exists_open_prod3_subset {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {A : Set X} {B : Set Y} {C : Set Z}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) {f : X × Y × Z → W}
    (hf : Continuous f) {D : Set W} (hD : IsOpen D) (hfD : f '' (A ×ˢ B ×ˢ C) ⊆ D) :
    ∃ P Q R, IsOpen P ∧ IsOpen Q ∧ IsOpen R ∧ A ⊆ P ∧ B ⊆ Q ∧ C ⊆ R ∧ f '' (P ×ˢ Q ×ˢ R) ⊆ D := by
  obtain ⟨P, M, hPo, hMo, hAP, hBCM, hPM⟩ :=
    generalized_tube_lemma hA (hB.prod hC) (hD.preimage hf) (Set.image_subset_iff.mp hfD)
  obtain ⟨Q, R, hQo, hRo, hBQ, hCR, hQRM⟩ := generalized_tube_lemma hB hC hMo hBCM
  refine ⟨P, Q, R, hPo, hQo, hRo, hAP, hBQ, hCR, Set.image_subset_iff.mpr ?_⟩
  exact (Set.prod_mono_right hQRM).trans hPM

end CompactAndClosedQuotients

/-! ### Hausdorff $k_w$-space closed-equivalence quotient theorems -/

section KwSpaceQuotients

private lemma shift_kw_cover {X : Type*} [TopologicalSpace X] {K : ℕ → Set X}
    (hKmono : Monotone K) (hKc : ∀ n, IsCompact (K n)) (hKu : ⋃ n, K n = Set.univ)
    (hKcoh : Topology.IsCoherentWith (Set.range K)) (n₀ : ℕ) :
    let L : ℕ → Set X := fun n ↦ K (n + n₀)
    Monotone L ∧ (∀ n, IsCompact (L n)) ∧ (⋃ n, L n = Set.univ) ∧
      Topology.IsCoherentWith (Set.range L) := by
  refine ⟨fun _ _ hmn ↦ hKmono (Nat.add_le_add_right hmn n₀), fun n ↦ hKc (n + n₀), ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨m, hKmono (Nat.le_add_right m n₀) hm⟩
  · exact hKcoh.enlarge fun s ⟨m, hm⟩ ↦
      ⟨K (m + n₀), Set.mem_range_self m, hm ▸ hKmono (Nat.le_add_right m n₀)⟩

private lemma isOpen_and_isSaturated_iUnion_tower {X : Type*} [TopologicalSpace X]
    {ρ : Setoid X} {L F U : ℕ → Set X}
    (hLmono : Monotone L) (hLu : ⋃ n, L n = Set.univ)
    (hLcoh : Topology.IsCoherentWith (Set.range L))
    (hFL : ∀ n, F n ⊆ L n)
    (hstep : ∀ n, (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F n)) ∩ L (n + 1) ⊆ U (n + 1))
    (hUF : ∀ n, U (n + 1) ⊆ F (n + 1))
    (hUo : ∀ n, IsOpen ((↑) ⁻¹' U (n + 1) : Set (L (n + 1)))) :
    IsOpen (⋃ n, F n) ∧ ρ.IsSaturated (⋃ n, F n) := by
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦
    hUF n (hstep n ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) (hFL n hx)⟩)
  have hsatEq : ⋃ n, F n = ⋃ n, Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F n) := by
    refine Set.Subset.antisymm (Set.iUnion_mono fun n x hx ↦ ⟨x, hx, rfl⟩)
      (Set.iUnion_subset fun n x hx ↦ ?_)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hLu ▸ Set.mem_univ x)
    let r : ℕ := max n m
    have hxsat : x ∈ Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F r) := by
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨y, hFmono (le_max_left n m) hy, hyx⟩
    have hxL : x ∈ L (r + 1) :=
      hLmono (Nat.le_succ_of_le (le_max_right n m)) hm
    exact Set.mem_iUnion.mpr ⟨r + 1, hUF r (hstep r ⟨hxsat, hxL⟩)⟩
  refine ⟨?_, ?_⟩
  · refine hLcoh.isOpen_iff.mpr ?_
    rintro _ ⟨m, rfl⟩
    refine isOpen_iff_forall_mem_open.mpr fun ⟨x, hxm⟩ hx ↦ ?_
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    let k : ℕ := max m n
    have hxk : x ∈ F k := hFmono (le_max_right m n) hxn
    have hmk : L m ⊆ L (k + 1) := hLmono (Nat.le_succ_of_le (le_max_left m n))
    refine ⟨Set.inclusion hmk ⁻¹' ((↑) ⁻¹' U (k + 1)), ?_,
      (hUo k).preimage (continuous_inclusion hmk), ?_⟩
    · rintro ⟨y, hym⟩ hyU
      exact Set.mem_iUnion.mpr ⟨k + 1, hUF k hyU⟩
    · exact hstep k ⟨⟨x, hxk, rfl⟩, hLmono (Nat.le_succ k) (hFL k hxk)⟩
  · rw [hsatEq]
    exact ρ.isSaturated_iUnion fun n ↦ ρ.isSaturated_preimage_quotientMk _

/-- Every quotient of a $k_w$-space is a $k_w$-space. -/
theorem isKwSpace_quotient_of_isKwSpace {X : Type*} [TopologicalSpace X] (hKw : IsKwSpace X)
    (ρ : Setoid X) :
    IsKwSpace (Quotient ρ) := by
  obtain ⟨K, hKc, hKu, hKcoh⟩ := hKw
  refine ⟨fun n ↦ Quotient.mk ρ '' K n, fun n ↦ (hKc n).image continuous_quotient_mk', ?_, ?_⟩
  · rw [← Set.image_iUnion, hKu, Set.image_univ, Quotient.mk_surjective.range_eq]
  · refine Topology.IsCoherentWith.mk fun S hS ↦ ?_
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    refine hKcoh.isOpen_iff.mpr ?_
    rintro _ ⟨n, rfl⟩
    let f : K n → (Quotient.mk ρ '' K n) :=
      fun x ↦ ⟨Quotient.mk ρ x.1, Set.mem_image_of_mem _ x.2⟩
    have hf : Continuous f :=
      (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
    have hSn : IsOpen ((↑) ⁻¹' S : Set (Quotient.mk ρ '' K n)) :=
      hS _ (Set.mem_range_self n)
    exact hSn.preimage hf

/-- The quotient of a Hausdorff $k_w$-space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_isKwSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    (hKw : IsKwSpace X) {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    T2Space (Quotient ρ) := by
  refine Setoid.HasSaturatedOpenSeparation.t2Space_quotient fun a b h_nab ↦ ?_
  obtain ⟨K, hKmono, hKc, hKu, hKcoh⟩ := hKw.exists_monotone_compact_cover
  obtain ⟨n₁, ha₁⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ a)
  obtain ⟨n₂, hb₂⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ b)
  let n₀ : ℕ := max n₁ n₂
  let L : ℕ → Set X := fun n ↦ K (n + n₀)
  obtain ⟨hLmono, hLc, hLu, hLcoh⟩ := shift_kw_cover hKmono hKc hKu hKcoh n₀
  have haL0 : a ∈ L 0 := by
    simpa [L, n₀] using hKmono (le_max_left n₁ n₂) ha₁
  have hbL0 : b ∈ L 0 := by
    simpa [L, n₀] using hKmono (le_max_right n₁ n₂) hb₂
  let Stage (n : ℕ) :=
    { p : Set X × Set X //
      p.1 ⊆ L n ∧ p.2 ⊆ L n ∧ IsClosed p.1 ∧ IsClosed p.2 ∧
        (∀ x ∈ p.1, ∀ y ∈ L n, ρ x y → y ∈ p.1) ∧
        (∀ x ∈ p.2, ∀ y ∈ L n, ρ x y → y ∈ p.2) ∧ Disjoint p.1 p.2 }
  let s₀ : Stage 0 :=
    ⟨(Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' {a}) ∩ L 0,
      Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' {b}) ∩ L 0),
      Set.inter_subset_right, Set.inter_subset_right,
      (isClosed_saturation_of_isCompact hρ isCompact_singleton).inter (hLc 0).isClosed,
      (isClosed_saturation_of_isCompact hρ isCompact_singleton).inter (hLc 0).isClosed,
      fun x ⟨⟨x', hx', hxx'⟩, _⟩ y hyL hxy ↦
        ⟨⟨x', hx', hxx'.trans (Quotient.eq.mpr hxy)⟩, hyL⟩,
      fun x ⟨⟨x', hx', hxx'⟩, _⟩ y hyL hxy ↦
        ⟨⟨x', hx', hxx'.trans (Quotient.eq.mpr hxy)⟩, hyL⟩,
      Set.disjoint_left.mpr fun x ⟨⟨a', ha', hax⟩, _⟩ ⟨⟨b', hb', hbx⟩, _⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha' hb'
        subst ha' hb'
        exact h_nab (Quotient.eq.mp (hax.trans hbx.symm))⟩
  have hex : ∀ (n : ℕ) (s : Stage n),
      ∃ q : Stage (n + 1) × Set X × Set X,
        IsOpen ((↑) ⁻¹' q.2.1 : Set (L (n + 1))) ∧
        IsOpen ((↑) ⁻¹' q.2.2 : Set (L (n + 1))) ∧
        (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' s.1.1)) ∩ L (n + 1) ⊆ q.2.1 ∧ q.2.1 ⊆ q.1.1.1 ∧
        (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' s.1.2)) ∩ L (n + 1) ⊆ q.2.2 ∧
        q.2.2 ⊆ q.1.1.2 := by
    rintro n ⟨⟨F, G⟩, hFL, hGL, hFc, hGc, hFsat, hGsat, hFG⟩
    have hFcomp : IsCompact F := (hLc n).of_isClosed_subset hFc hFL
    have hGcomp : IsCompact G := (hLc n).of_isClosed_subset hGc hGL
    let satF : Set X := Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F)
    let satG : Set X := Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' G)
    have hsatFc : IsClosed satF := isClosed_saturation_of_isCompact hρ hFcomp
    have hsatGc : IsClosed satG := isClosed_saturation_of_isCompact hρ hGcomp
    have hsatDisj : Disjoint satF satG := by
      refine Set.disjoint_left.mpr fun z ⟨x, hxF, hxz⟩ ⟨y, hyG, hyz⟩ ↦ ?_
      have hxy : ρ x y := Quotient.eq.mp (hxz.trans hyz.symm)
      exact Set.disjoint_left.mp hFG (hFsat x hxF y (hGL hyG) hxy) hyG
    have : CompactSpace (L (n + 1)) := isCompact_iff_compactSpace.mp (hLc (n + 1))
    let ρn : Setoid (L (n + 1)) := ρ.comap Subtype.val
    have hρn : IsClosedRel ρn := hρ.comap continuous_subtype_val
    let A₁ : Set (L (n + 1)) := (↑) ⁻¹' satF
    let B₁ : Set (L (n + 1)) := (↑) ⁻¹' satG
    have hA₁c : IsClosed A₁ := hsatFc.preimage continuous_subtype_val
    have hB₁c : IsClosed B₁ := hsatGc.preimage continuous_subtype_val
    have hA₁s : ρn.IsSaturated A₁ := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (Quotient.mk ρ '' F) hxy hx
    have hB₁s : ρn.IsSaturated B₁ := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (Quotient.mk ρ '' G) hxy hx
    have hAB₁ : A₁ ⊆ B₁ᶜ := fun z hzA hzB ↦ Set.disjoint_left.mp hsatDisj hzA hzB
    obtain ⟨O₁, C₁, hO₁o, hC₁c, _, hC₁s, hA₁O₁, hO₁C₁, hC₁B₁⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hA₁c hA₁s hB₁c.isOpen_compl hAB₁
    have hBC₁ : B₁ ⊆ C₁ᶜ := fun z hzB hzC ↦ hC₁B₁ hzC hzB
    obtain ⟨O₂, C₂, hO₂o, hC₂c, _, hC₂s, hB₁O₂, hO₂C₂, hC₂C₁⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hB₁c hB₁s hC₁c.isOpen_compl hBC₁
    have hEmb : IsClosedEmbedding ((↑) : L (n + 1) → X) :=
      (hLc (n + 1)).isClosed.isClosedEmbedding_subtypeVal
    let F' : Set X := (↑) '' C₁
    let G' : Set X := (↑) '' C₂
    let U' : Set X := (↑) '' O₁
    let V' : Set X := (↑) '' O₂
    refine ⟨⟨⟨(F', G'), Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _,
      hEmb.isClosed_iff_image_isClosed.mp hC₁c, hEmb.isClosed_iff_image_isClosed.mp hC₂c,
      ?_, ?_, ?_⟩, U', V'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ y hyL hxy
      exact ⟨⟨y, hyL⟩, hC₁s hxy hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ y hyL hxy
      exact ⟨⟨y, hyL⟩, hC₂s hxy hx, rfl⟩
    · refine Set.disjoint_left.mpr ?_
      rintro z ⟨x, hxC₁, rfl⟩ ⟨y, hyC₂, hyx⟩
      have hxy : x = y := Subtype.ext hyx.symm
      exact hC₂C₁ (hxy ▸ hyC₂) hxC₁
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rintro z ⟨hzF, hzL⟩
      exact ⟨⟨z, hzL⟩, hA₁O₁ hzF, rfl⟩
    · exact Set.image_mono hO₁C₁
    · rintro z ⟨hzG, hzL⟩
      exact ⟨⟨z, hzL⟩, hB₁O₂ hzG, rfl⟩
    · exact Set.image_mono hO₂C₂
  let step (n : ℕ) (s : Stage n) : Stage (n + 1) × Set X × Set X :=
    Classical.choose (hex n s)
  have hstep (n : ℕ) (s : Stage n) := Classical.choose_spec (hex n s)
  let seq : ∀ n : ℕ, Stage n := Nat.rec s₀ (fun n s ↦ (step n s).1)
  let F : ℕ → Set X := fun n ↦ (seq n).1.1
  let G : ℕ → Set X := fun n ↦ (seq n).1.2
  let U_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step k (seq k)).2.1)
  let V_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step k (seq k)).2.2)
  have hU_tower : IsOpen (⋃ n, F n) ∧ ρ.IsSaturated (⋃ n, F n) :=
    isOpen_and_isSaturated_iUnion_tower (U := U_step) hLmono hLu hLcoh
      (fun n ↦ (seq n).2.1)
      (fun n ↦ (hstep n (seq n)).2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.1)
      (fun n ↦ (hstep n (seq n)).1)
  have hV_tower : IsOpen (⋃ n, G n) ∧ ρ.IsSaturated (⋃ n, G n) :=
    isOpen_and_isSaturated_iUnion_tower (U := V_step) hLmono hLu hLcoh
      (fun n ↦ (seq n).2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.2)
      (fun n ↦ (hstep n (seq n)).2.1)
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦
    (hstep n (seq n)).2.2.2.1
      ((hstep n (seq n)).2.2.1 ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) ((seq n).2.1 hx)⟩)
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n x hx ↦
    (hstep n (seq n)).2.2.2.2.2
      ((hstep n (seq n)).2.2.2.2.1 ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) ((seq n).2.2.1 hx)⟩)
  refine ⟨⋃ n, F n, ⋃ n, G n, hU_tower.1, hV_tower.1, hU_tower.2, hV_tower.2, ?_, ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨0, ⟨⟨a, rfl, rfl⟩, haL0⟩⟩
  · exact Set.mem_iUnion.mpr ⟨0, ⟨⟨b, rfl, rfl⟩, hbL0⟩⟩
  · refine Set.disjoint_left.mpr fun z hzU hzV ↦ ?_
    obtain ⟨n₁, hzn₁⟩ := Set.mem_iUnion.mp hzU
    obtain ⟨n₂, hzn₂⟩ := Set.mem_iUnion.mp hzV
    let k : ℕ := max n₁ n₂
    exact Set.disjoint_left.mp (seq k).2.2.2.2.2.2.2
      (hFmono (le_max_left n₁ n₂) hzn₁) (hGmono (le_max_right n₁ n₂) hzn₂)

/-- For a Hausdorff $k_w$-space $X$ and a closed equivalence relation $\rho$ on $X$, the
three-fold product map $\pi_\rho \times \pi_\rho \times \pi_\rho : X \times X \times X \to
(X/\rho) \times (X/\rho) \times (X/\rho)$ is a topological quotient map. -/
theorem isQuotientMap_prod3_of_isKwSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    (hKw : IsKwSpace X) {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ))) := by
  let π := Quotient.mk ρ
  let π₃ : X × X × X → Quotient ρ × Quotient ρ × Quotient ρ :=
    Prod.map π (Prod.map π π)
  have hπ₃_cont : Continuous π₃ :=
    continuous_quotient_mk'.prodMap (continuous_quotient_mk'.prodMap continuous_quotient_mk')
  have hπ₃_surj : Function.Surjective π₃ :=
    Quotient.mk_surjective.prodMap (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun Q ↦
    ⟨fun hO ↦ isOpen_iff_forall_mem_open.mpr fun q hqQ ↦ ?_, fun hQ ↦ hQ.preimage hπ₃_cont⟩,
    hπ₃_surj⟩
  rcases q with ⟨q₁, q₂, q₃⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective q₁
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective q₂
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q₃
  let O : Set (X × X × X) := π₃ ⁻¹' Q
  have hO_sat : ∀ {F G H : Set X}, F ×ˢ G ×ˢ H ⊆ O →
      (π ⁻¹' (π '' F)) ×ˢ (π ⁻¹' (π '' G)) ×ˢ (π ⁻¹' (π '' H)) ⊆ O := by
    rintro F G H hFGH ⟨x', y', z'⟩ ⟨⟨x, hx, hxx'⟩, ⟨y, hy, hyy'⟩, ⟨z, hz, hzz'⟩⟩
    have hmem : π₃ (x', y', z') ∈ Q := by
      have heq : π₃ (x', y', z') = π₃ (x, y, z) :=
        Prod.ext hxx'.symm (Prod.ext hyy'.symm hzz'.symm)
      rw [heq]
      exact hFGH ⟨hx, hy, hz⟩
    exact hmem
  obtain ⟨K, hKmono, hKc, hKu, hKcoh⟩ := hKw.exists_monotone_compact_cover
  obtain ⟨n₁, ha₁⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ a)
  obtain ⟨n₂, hb₂⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ b)
  obtain ⟨n₃, hc₃⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ c)
  let n₀ : ℕ := max n₁ (max n₂ n₃)
  let L : ℕ → Set X := fun n ↦ K (n + n₀)
  obtain ⟨hLmono, hLc, hLu, hLcoh⟩ := shift_kw_cover hKmono hKc hKu hKcoh n₀
  have haL0 : a ∈ L 0 := by
    simpa [L, n₀] using hKmono (le_max_left n₁ (max n₂ n₃)) ha₁
  have hbL0 : b ∈ L 0 := by
    simpa [L, n₀] using hKmono ((le_max_left n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hb₂
  have hcL0 : c ∈ L 0 := by
    simpa [L, n₀] using hKmono ((le_max_right n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hc₃
  let Stage3 (n : ℕ) :=
    { p : Set X × Set X × Set X //
      p.1 ⊆ L n ∧ p.2.1 ⊆ L n ∧ p.2.2 ⊆ L n ∧
        IsClosed p.1 ∧ IsClosed p.2.1 ∧ IsClosed p.2.2 ∧
        p.1 ×ˢ p.2.1 ×ˢ p.2.2 ⊆ O }
  let s₀ : Stage3 0 :=
    ⟨(π ⁻¹' (π '' {a}) ∩ L 0, π ⁻¹' (π '' {b}) ∩ L 0, π ⁻¹' (π '' {c}) ∩ L 0),
      Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right,
      (isClosed_saturation_of_isCompact hρ isCompact_singleton).inter (hLc 0).isClosed,
      (isClosed_saturation_of_isCompact hρ isCompact_singleton).inter (hLc 0).isClosed,
      (isClosed_saturation_of_isCompact hρ isCompact_singleton).inter (hLc 0).isClosed,
      (Set.prod_mono Set.inter_subset_left
        (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)).trans (hO_sat (by
          rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
          rw [Set.mem_singleton_iff] at hx hy hz
          subst hx hy hz
          exact hqQ))⟩
  have hex3 : ∀ (n : ℕ) (s : Stage3 n),
      ∃ q : Stage3 (n + 1) × Set X × Set X × Set X,
        IsOpen ((↑) ⁻¹' q.2.1 : Set (L (n + 1))) ∧
        IsOpen ((↑) ⁻¹' q.2.2.1 : Set (L (n + 1))) ∧
        IsOpen ((↑) ⁻¹' q.2.2.2 : Set (L (n + 1))) ∧
        (π ⁻¹' (π '' s.1.1)) ∩ L (n + 1) ⊆ q.2.1 ∧ q.2.1 ⊆ q.1.1.1 ∧
        (π ⁻¹' (π '' s.1.2.1)) ∩ L (n + 1) ⊆ q.2.2.1 ∧ q.2.2.1 ⊆ q.1.1.2.1 ∧
        (π ⁻¹' (π '' s.1.2.2)) ∩ L (n + 1) ⊆ q.2.2.2 ∧ q.2.2.2 ⊆ q.1.1.2.2 := by
    rintro n ⟨⟨F, G, H⟩, hFL, hGL, hHL, hFc, hGc, hHc, hFGH⟩
    have hFcomp : IsCompact F := (hLc n).of_isClosed_subset hFc hFL
    have hGcomp : IsCompact G := (hLc n).of_isClosed_subset hGc hGL
    have hHcomp : IsCompact H := (hLc n).of_isClosed_subset hHc hHL
    let satF : Set X := π ⁻¹' (π '' F)
    let satG : Set X := π ⁻¹' (π '' G)
    let satH : Set X := π ⁻¹' (π '' H)
    have hsatFc : IsClosed satF := isClosed_saturation_of_isCompact hρ hFcomp
    have hsatGc : IsClosed satG := isClosed_saturation_of_isCompact hρ hGcomp
    have hsatHc : IsClosed satH := isClosed_saturation_of_isCompact hρ hHcomp
    have hsatO : satF ×ˢ satG ×ˢ satH ⊆ O := hO_sat hFGH
    have : CompactSpace (L (n + 1)) := isCompact_iff_compactSpace.mp (hLc (n + 1))
    let ρn : Setoid (L (n + 1)) := ρ.comap Subtype.val
    have hρn : IsClosedRel ρn := hρ.comap continuous_subtype_val
    let A' : Set (L (n + 1)) := (↑) ⁻¹' satF
    let B' : Set (L (n + 1)) := (↑) ⁻¹' satG
    let C' : Set (L (n + 1)) := (↑) ⁻¹' satH
    have hA'c : IsClosed A' := hsatFc.preimage continuous_subtype_val
    have hB'c : IsClosed B' := hsatGc.preimage continuous_subtype_val
    have hC'c : IsClosed C' := hsatHc.preimage continuous_subtype_val
    have hA's : ρn.IsSaturated A' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' F) hxy hx
    have hB's : ρn.IsSaturated B' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' G) hxy hx
    have hC's : ρn.IsSaturated C' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' H) hxy hx
    let ι₃ : L (n + 1) × L (n + 1) × L (n + 1) → X × X × X :=
      Prod.map Subtype.val (Prod.map Subtype.val Subtype.val)
    have hι₃ : Continuous ι₃ :=
      continuous_subtype_val.prodMap (continuous_subtype_val.prodMap continuous_subtype_val)
    have himgO : ι₃ '' (A' ×ˢ B' ×ˢ C') ⊆ O := by
      rintro _ ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩
      exact hsatO ⟨hx, hy, hz⟩
    obtain ⟨P, Q', R, hPo, hQ'o, hRo, hA'P, hB'Q', hC'R, hPQ'RO⟩ :=
      exists_open_prod3_subset hA'c.isCompact hB'c.isCompact hC'c.isCompact hι₃ hO himgO
    obtain ⟨O₁, C₁, hO₁o, hC₁c, _, _, hA'O₁, hO₁C₁, hC₁P⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hA'c hA's hPo hA'P
    obtain ⟨O₂, C₂, hO₂o, hC₂c, _, _, hB'O₂, hO₂C₂, hC₂Q'⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hB'c hB's hQ'o hB'Q'
    obtain ⟨O₃, C₃, hO₃o, hC₃c, _, _, hC'O₃, hO₃C₃, hC₃R⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hC'c hC's hRo hC'R
    have hEmb : IsClosedEmbedding ((↑) : L (n + 1) → X) :=
      (hLc (n + 1)).isClosed.isClosedEmbedding_subtypeVal
    let F' : Set X := (↑) '' C₁
    let G' : Set X := (↑) '' C₂
    let H' : Set X := (↑) '' C₃
    let U' : Set X := (↑) '' O₁
    let V' : Set X := (↑) '' O₂
    let W' : Set X := (↑) '' O₃
    refine ⟨⟨⟨(F', G', H'), Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _,
      Subtype.coe_image_subset _ _, hEmb.isClosed_iff_image_isClosed.mp hC₁c,
      hEmb.isClosed_iff_image_isClosed.mp hC₂c, hEmb.isClosed_iff_image_isClosed.mp hC₃c, ?_⟩,
      U', V', W'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x', y', z'⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩
      exact hPQ'RO ⟨(x, y, z), ⟨hC₁P hx, hC₂Q' hy, hC₃R hz⟩, rfl⟩
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rintro z ⟨hzF, hzL⟩
      exact ⟨⟨z, hzL⟩, hA'O₁ hzF, rfl⟩
    · exact Set.image_mono hO₁C₁
    · rintro z ⟨hzG, hzL⟩
      exact ⟨⟨z, hzL⟩, hB'O₂ hzG, rfl⟩
    · exact Set.image_mono hO₂C₂
    · rintro z ⟨hzH, hzL⟩
      exact ⟨⟨z, hzL⟩, hC'O₃ hzH, rfl⟩
    · exact Set.image_mono hO₃C₃
  let step3 (n : ℕ) (s : Stage3 n) : Stage3 (n + 1) × Set X × Set X × Set X :=
    Classical.choose (hex3 n s)
  have hstep3 (n : ℕ) (s : Stage3 n) := Classical.choose_spec (hex3 n s)
  let seq : ∀ n : ℕ, Stage3 n := Nat.rec s₀ (fun n s ↦ (step3 n s).1)
  let F : ℕ → Set X := fun n ↦ (seq n).1.1
  let G : ℕ → Set X := fun n ↦ (seq n).1.2.1
  let H : ℕ → Set X := fun n ↦ (seq n).1.2.2
  let U_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step3 k (seq k)).2.1)
  let V_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step3 k (seq k)).2.2.1)
  let W_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step3 k (seq k)).2.2.2)
  have hU_tower : IsOpen (⋃ n, F n) ∧ ρ.IsSaturated (⋃ n, F n) :=
    isOpen_and_isSaturated_iUnion_tower (U := U_step) hLmono hLu hLcoh
      (fun n ↦ (seq n).2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).1)
  have hV_tower : IsOpen (⋃ n, G n) ∧ ρ.IsSaturated (⋃ n, G n) :=
    isOpen_and_isSaturated_iUnion_tower (U := V_step) hLmono hLu hLcoh
      (fun n ↦ (seq n).2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.1)
  have hW_tower : IsOpen (⋃ n, H n) ∧ ρ.IsSaturated (⋃ n, H n) :=
    isOpen_and_isSaturated_iUnion_tower (U := W_step) hLmono hLu hLcoh
      (fun n ↦ (seq n).2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.2.2.2.2.1)
      (fun n ↦ (hstep3 n (seq n)).2.2.2.2.2.2.2.2)
      (fun n ↦ (hstep3 n (seq n)).2.2.1)
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦
    (hstep3 n (seq n)).2.2.2.2.1
      ((hstep3 n (seq n)).2.2.2.1 ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) ((seq n).2.1 hx)⟩)
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n x hx ↦
    (hstep3 n (seq n)).2.2.2.2.2.2.1
      ((hstep3 n (seq n)).2.2.2.2.2.1 ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) ((seq n).2.2.1 hx)⟩)
  have hHmono : Monotone H := monotone_nat_of_le_succ fun n x hx ↦
    (hstep3 n (seq n)).2.2.2.2.2.2.2.2
      ((hstep3 n (seq n)).2.2.2.2.2.2.2.1
        ⟨⟨x, hx, rfl⟩, hLmono (Nat.le_succ n) ((seq n).2.2.2.1 hx)⟩)
  let U : Set X := ⋃ n, F n
  let V : Set X := ⋃ n, G n
  let W : Set X := ⋃ n, H n
  refine ⟨(π '' U) ×ˢ (π '' V) ×ˢ (π '' W), ?_, ?_, ?_⟩
  · rintro ⟨y₁, y₂, y₃⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩
    obtain ⟨n₁, hun₁⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n₂, hvn₂⟩ := Set.mem_iUnion.mp hv
    obtain ⟨n₃, hwn₃⟩ := Set.mem_iUnion.mp hw
    let k : ℕ := max n₁ (max n₂ n₃)
    have hmemk : (u, v, w) ∈ F k ×ˢ G k ×ˢ H k :=
      ⟨hFmono (le_max_left n₁ (max n₂ n₃)) hun₁,
       hGmono ((le_max_left n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hvn₂,
       hHmono ((le_max_right n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hwn₃⟩
    exact (seq k).2.2.2.2.2.2.2 hmemk
  · exact (hU_tower.2.isOpen_image_quotientMk_iff.mpr hU_tower.1).prod
      ((hV_tower.2.isOpen_image_quotientMk_iff.mpr hV_tower.1).prod
        (hW_tower.2.isOpen_image_quotientMk_iff.mpr hW_tower.1))
  · exact ⟨⟨a, Set.mem_iUnion.mpr ⟨0, ⟨⟨a, rfl, rfl⟩, haL0⟩⟩, rfl⟩,
      ⟨b, Set.mem_iUnion.mpr ⟨0, ⟨⟨b, rfl, rfl⟩, hbL0⟩⟩, rfl⟩,
      ⟨c, Set.mem_iUnion.mpr ⟨0, ⟨⟨c, rfl, rfl⟩, hcL0⟩⟩, rfl⟩⟩

/-- For a Hausdorff $k_w$-space $X$ and a closed equivalence relation $\rho$ on $X$, the
binary product map $\pi_\rho \times \pi_\rho : X \times X \to (X/\rho) \times (X/\rho)$ is a
topological quotient map. -/
theorem isQuotientMap_prod2_of_isKwSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    (hKw : IsKwSpace X) {ρ : Setoid X} (hρ : IsClosedRel ρ) :
    Topology.IsQuotientMap (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)) := by
  let π := Quotient.mk ρ
  let π₂ : X × X → Quotient ρ × Quotient ρ := Prod.map π π
  let π₃ : X × X × X → Quotient ρ × Quotient ρ × Quotient ρ := Prod.map π π₂
  have hπ₂_cont : Continuous π₂ := continuous_quotient_mk'.prodMap continuous_quotient_mk'
  have hπ₂_surj : Function.Surjective π₂ := Quotient.mk_surjective.prodMap Quotient.mk_surjective
  refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun Q ↦
    ⟨fun hQ ↦ ?_, fun hQ ↦ hQ.preimage hπ₂_cont⟩, hπ₂_surj⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have hQ_empty : Q = ∅ :=
      Set.eq_empty_of_forall_notMem fun p _ ↦ hX.false (Quotient.out p.1)
    rw [hQ_empty]
    exact isOpen_empty
  · obtain ⟨x₀⟩ := hX
    have hq3 : Topology.IsQuotientMap π₃ := isQuotientMap_prod3_of_isKwSpace hKw hρ
    have hpre : IsOpen (π₃ ⁻¹' (Set.univ ×ˢ Q)) := by
      have heq : π₃ ⁻¹' (Set.univ ×ˢ Q) = Set.univ ×ˢ (π₂ ⁻¹' Q) := by
        ext ⟨x, p⟩
        simp [π₃, π₂]
      rw [heq]
      exact isOpen_univ.prod hQ
    have hopen3 : IsOpen (Set.univ ×ˢ Q : Set (Quotient ρ × Quotient ρ × Quotient ρ)) :=
      hq3.isOpen_preimage.mp hpre
    have heqQ : Q = (fun p : Quotient ρ × Quotient ρ ↦ (π x₀, p)) ⁻¹' (Set.univ ×ˢ Q) := by
      ext p
      simp
    rw [heqQ]
    exact hopen3.preimage (continuous_const.prodMk continuous_id)

end KwSpaceQuotients

end Papers.arxiv_2408_09747
