module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import PaperLib.Combinatorics.SetFamily.Sperner
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.Lattice.SubdirectProduct
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Height

/-!
# Core Poset, Layer-Index, Entropy, Chain-Cover, and Marked-Chain Definitions

This module establishes the foundational definitions and preliminary propositions for the
formalization of `arXiv:2405.09635v2` (*On the number of $P$-free set systems for tree posets $P$*
by József Balogh, Ramon I. Garcia, and Michael C. Wigal), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09635.IsTreePoset`: a partial order whose Hasse diagram
  `SimpleGraph.hasse P` is a tree (`SimpleGraph.IsTree`).
* `Papers.arxiv_2405_09635.posetHeight`: the cardinality $k$ of a largest chain in $P$,
  defined via `Set.chainHeight`.
* `Papers.arxiv_2405_09635.IsGradedPoset`: a partial order in which every maximal chain has
  the same cardinality.
* `Papers.arxiv_2405_09635.consecutiveLayers`, `Papers.arxiv_2405_09635.posetLayerIndex`:
  unions of $\ell$ consecutive layers in $2^{[n]}$ and the extremal layer parameter $e(P)$.
* `Papers.arxiv_2405_09635.posetFreeFamilies`, `Papers.arxiv_2405_09635.posetFreeCount`:
  the collection and number of $P$-free set systems in $2^{[n]}$.
* `Papers.arxiv_2405_09635.KatonaTarjanConjectureFor`,
  `Papers.arxiv_2405_09635.PosetSupersatCountingConjectureFor`: per-poset asymptotic predicates
  from Section 1.
* `Papers.arxiv_2405_09635.binEntropyLog2`,
  `Papers.arxiv_2405_09635.sum_choose_le_two_rpow_binEntropy`: binary entropy in base $2$ and
  the binomial tail bound $\sum_{i \le \alpha n} \binom{n}{i} \le 2^{H(\alpha) n}$.
* `Papers.arxiv_2405_09635.IsGradedChainCover`: graded chain cover of a graded poset.
* `Papers.arxiv_2405_09635.IsMarkedChain`, `Papers.arxiv_2405_09635.markedChainsIn`:
  $(k, a)$-marked chains in $2^{[n]}$ with markers in $\mathcal{F}$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * Section 1 prose (lines 75–90): `IsTreePoset`, `posetHeight`, `consecutiveLayers`,
    `posetLayerIndex`, `posetFreeFamilies`, `posetFreeCount`.
  * `\label{conj:LA}` (lines 84–88): `KatonaTarjanConjectureFor`.
  * `\label{conj:supersat}` (lines 99–102): `PosetSupersatCountingConjectureFor`.
  * `\label{prop:Entropy}` (lines 163–169): `binEntropyLog2`,
    `sum_choose_le_two_rpow_binEntropy`.
  * Subsection 2.1 prose (lines 216, 270–274): `IsGradedPoset`, `IsGradedChainCover`,
    `IsMarkedChain`, `markedChainsIn`.

## Formalization notes

* In `\label{lem:decomposition}` and the definition of a graded chain cover (lines 243–271)
  used by `\label{lem:AuxSupersat1}` (lines 307–313), `IsGradedChainCover` explicitly records
  `(C j \ chainIncrement C j).Nonempty` (equivalently $|I_j| \le k - 1$, used in line 259 of the
  proof of Lemma 2.8 and line 323 of the proof of Lemma 2.10); see `MarkedChains.lean`
  (`fig2DisjointCover_counterexample`) for the counterexample to the unamended condition.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset Filter SimpleGraph
open scoped Asymptotics Topology

/-! ### Tree posets, poset height, and graded posets -/

/-- A poset $P$ is a *tree poset* if its Hasse diagram `SimpleGraph.hasse P` is a tree. -/
def IsTreePoset (P : Type*) [PartialOrder P] : Prop :=
  (SimpleGraph.hasse P).IsTree

/-- Definitional unfolding of `IsTreePoset`. -/
theorem isTreePoset_def (P : Type*) [PartialOrder P] :
    IsTreePoset P = (SimpleGraph.hasse P).IsTree := by
  rfl

/-- Equivalence of `IsTreePoset P` with `(SimpleGraph.hasse P).IsTree`. -/
lemma isTreePoset_iff (P : Type*) [PartialOrder P] :
    IsTreePoset P ↔ (SimpleGraph.hasse P).IsTree := by
  rfl

/-- Every tree poset is nonempty because a tree is connected. -/
theorem IsTreePoset.nonempty {P : Type*} [PartialOrder P] (hP : IsTreePoset P) : Nonempty P :=
  hP.connected.nonempty

/-- Order-duality invariance of `IsTreePoset`. -/
@[simp]
theorem isTreePoset_dual_iff (P : Type*) [PartialOrder P] :
    IsTreePoset Pᵒᵈ ↔ IsTreePoset P :=
  (SimpleGraph.hasseDualIso (α := P)).isTree_iff

private lemma orderIso_covBy_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b : P} : e a ⋖ e b ↔ a ⋖ b := by
  simp only [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, hmid⟩
    refine ⟨e.lt_iff_lt.mp hlt, fun c hac hcb ↦ ?_⟩
    rcases hmid (e c) (e.le_iff_le.mpr hac) (e.le_iff_le.mpr hcb) with h1 | h2
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h2)
  · rintro ⟨hlt, hmid⟩
    refine ⟨e.lt_iff_lt.mpr hlt, fun c hac hcb ↦ ?_⟩
    have hac' : a ≤ e.symm c := by simpa using e.symm.le_iff_le.mpr hac
    have hcb' : e.symm c ≤ b := by simpa using e.symm.le_iff_le.mpr hcb
    rcases hmid (e.symm c) hac' hcb' with h1 | h2
    · exact Or.inl (by simpa using congrArg e h1)
    · exact Or.inr (by simpa using congrArg e h2)

/-- Graph isomorphism on Hasse diagrams induced by an order isomorphism. -/
def orderIsoHasseIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    SimpleGraph.hasse P ≃g SimpleGraph.hasse Q where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.hasse_adj]
    exact (orderIso_covBy_iff e).or (orderIso_covBy_iff e)

@[simp]
lemma orderIsoHasseIso_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) : orderIsoHasseIso e x = e x := by
  rfl

/-- Order-isomorphism invariance of `IsTreePoset`. -/
theorem OrderIso.isTreePoset_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    IsTreePoset P ↔ IsTreePoset Q :=
  (orderIsoHasseIso e).isTree_iff

/-- Any one-element partial order is a tree poset. -/
theorem isTreePoset_of_unique (P : Type*) [PartialOrder P] [Unique P] : IsTreePoset P :=
  SimpleGraph.IsTree.of_subsingleton

/-- The *height* of a poset $P$ (following Bukh and West) is the number of elements in a largest
chain of $P$. -/
noncomputable def posetHeight (P : Type*) [Preorder P] : ℕ :=
  ((Set.univ : Set P).chainHeight (· < ·)).toNat

/-- Definitional unfolding of `posetHeight`. -/
theorem posetHeight_def (P : Type*) [Preorder P] :
    posetHeight P = ((Set.univ : Set P).chainHeight (· < ·)).toNat := by
  rfl

private lemma isChain_lt_iff_le {P : Type*} [PartialOrder P] {C : Set P} :
    IsChain (· < ·) C ↔ IsChain (· ≤ ·) C := by
  refine ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · rcases h hx hy hne with hlt | hlt
    · exact Or.inl hlt.le
    · exact Or.inr hlt.le
  · rcases h hx hy hne with hle | hle
    · exact Or.inl (lt_of_le_of_ne hle hne)
    · exact Or.inr (lt_of_le_of_ne hle hne.symm)

/-- In a finite partial order, every chain has cardinality at most `posetHeight P`. -/
theorem ncard_le_posetHeight_of_isChain {P : Type*} [PartialOrder P] [Finite P] {C : Set P}
    (hC : IsChain (· ≤ ·) C) : C.ncard ≤ posetHeight P := by
  have hfin : (Set.univ : Set P).Finite := Set.finite_univ
  have htop : (Set.univ : Set P).chainHeight (· < ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite Set.univ (· < ·) hfin
  have hle : C.encard ≤ (Set.univ : Set P).chainHeight (· < ·) :=
    Set.encard_le_chainHeight_of_isChain Set.univ C (Set.subset_univ C)
      (isChain_lt_iff_le.mpr hC)
  have hCfin : C.Finite := Set.toFinite C
  rw [← hCfin.cast_ncard_eq, ← ENat.natCast_toNat htop] at hle
  rw [posetHeight_def]
  exact ENat.natCast_le_natCast.mp hle

/-- Every finite partial order contains a chain of cardinality equal to `posetHeight P`. -/
theorem exists_isChain_ncard_eq_posetHeight (P : Type*) [PartialOrder P] [Finite P] :
    ∃ C : Set P, IsChain (· ≤ ·) C ∧ C.ncard = posetHeight P := by
  have hfin : (Set.univ : Set P).Finite := Set.finite_univ
  obtain ⟨C, _, henc, hC⟩ := Set.exists_eq_chainHeight_of_finite Set.univ (· < ·) hfin
  refine ⟨C, isChain_lt_iff_le.mp hC, ?_⟩
  have hCfin : C.Finite := Set.toFinite C
  rw [posetHeight_def, ← henc, ← hCfin.cast_ncard_eq, ENat.toNat_natCast]

/-- Every finite partial order contains a maximal chain of cardinality `posetHeight P`. -/
theorem exists_isMaxChain_ncard_eq_posetHeight (P : Type*) [PartialOrder P] [Finite P] :
    ∃ C : Set P, IsMaxChain (· ≤ ·) C ∧ C.ncard = posetHeight P := by
  obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight P
  obtain ⟨M, hM, hCM⟩ := hC.exists_maxChain
  have hle1 : M.ncard ≤ posetHeight P := ncard_le_posetHeight_of_isChain hM.isChain
  have hle2 : C.ncard ≤ M.ncard := Set.ncard_le_ncard hCM (Set.toFinite M)
  exact ⟨M, hM, by omega⟩

/-- The height of a finite nonempty partial order is at least $1$. -/
theorem posetHeight_pos (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    1 ≤ posetHeight P := by
  inhabit P
  have h : ({(default : P)} : Set P).ncard ≤ posetHeight P :=
    ncard_le_posetHeight_of_isChain Set.subsingleton_singleton.isChain
  simpa using h

/-- The height of an empty poset is $0$. -/
@[simp]
theorem posetHeight_of_isEmpty (P : Type*) [Preorder P] [IsEmpty P] :
    posetHeight P = 0 := by
  simp [posetHeight_def]

/-- The height of a finite partial order is at most its cardinality. -/
theorem posetHeight_le_natCard (P : Type*) [PartialOrder P] [Finite P] :
    posetHeight P ≤ Nat.card P := by
  obtain ⟨C, _, hcard⟩ := exists_isChain_ncard_eq_posetHeight P
  rw [← hcard, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ C) Set.finite_univ

/-- Order-duality invariance of `posetHeight`. -/
@[simp]
theorem posetHeight_dual (P : Type*) [PartialOrder P] :
    posetHeight Pᵒᵈ = posetHeight P := by
  rw [posetHeight_def, posetHeight_def]
  let relIso : ((· < ·) : Pᵒᵈ → Pᵒᵈ → Prop) ≃r flip ((· < ·) : P → P → Prop) :=
    { toEquiv := OrderDual.ofDual
      map_rel_iff' := Iff.rfl }
  have huniv : (relIso '' (Set.univ : Set Pᵒᵈ)) = (Set.univ : Set P) :=
    Set.image_univ_of_surjective relIso.surjective
  have h1 := Set.chainHeight_eq_of_relIso (s := (Set.univ : Set Pᵒᵈ)) relIso
  rw [huniv, Set.chainHeight_flip] at h1
  rw [← h1]

/-- Order-isomorphism invariance of `posetHeight`. -/
theorem OrderIso.posetHeight_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    posetHeight P = posetHeight Q := by
  rw [posetHeight_def, posetHeight_def]
  let relIso : ((· < ·) : P → P → Prop) ≃r ((· < ·) : Q → Q → Prop) :=
    { toEquiv := e.toEquiv
      map_rel_iff' := e.lt_iff_lt }
  have himg : (relIso '' (Set.univ : Set P)) = (Set.univ : Set Q) :=
    Set.image_univ_of_surjective e.surjective
  have h1 := Set.chainHeight_eq_of_relIso (s := (Set.univ : Set P)) relIso
  rw [himg] at h1
  rw [h1]

/-- Monotonicity of `posetHeight` under weak subposet inclusion on finite partial orders. -/
theorem posetHeight_le_of_isWeakSubposet {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (hPQ : Order.IsWeakSubposet P Q) :
    posetHeight P ≤ posetHeight Q := by
  obtain ⟨f, hfinj, hfmono⟩ := hPQ
  obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight P
  have hfC : IsChain (· ≤ ·) (f '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
    rcases hC hx hy hxy with h | h
    · exact Or.inl (hfmono h)
    · exact Or.inr (hfmono h)
  have hncard : (f '' C).ncard = C.ncard := Set.ncard_image_of_injective C hfinj
  rw [← hcard, ← hncard]
  exact ncard_le_posetHeight_of_isChain hfC

/-- The standard chain `Fin k` has height `k`. -/
@[simp]
theorem posetHeight_fin (k : ℕ) : posetHeight (Fin k) = k := by
  refine le_antisymm ?_ ?_
  · simpa using posetHeight_le_natCard (Fin k)
  · have hch : IsChain (· ≤ ·) (Set.univ : Set (Fin k)) :=
      fun _ _ _ _ _ ↦ le_total _ _
    have hle := ncard_le_posetHeight_of_isChain hch
    simpa [Set.ncard_univ] using hle

/-- On finite partial orders, `posetHeight P` coincides with PaperLib's canonical
`Order.chainHeight P`. -/
theorem posetHeight_eq_chainHeight (P : Type*) [PartialOrder P] [Finite P] :
    posetHeight P = Order.chainHeight P := by
  have _ : Fintype P := Fintype.ofFinite P
  rw [Order.chainHeight_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight P
    have hfin : C.Finite := Set.toFinite C
    refine le_csSup ?_ ⟨hfin.toFinset, ?_, ?_⟩
    · refine ⟨Nat.card P, ?_⟩
      rintro m ⟨s, _, rfl⟩
      simpa using s.card_le_univ
    · simpa using hC
    · rw [← Set.ncard_eq_toFinset_card C hfin, hcard]
  · refine csSup_le ?_ ?_
    · exact ⟨0, ∅, by simp, rfl⟩
    · rintro m ⟨s, hs, rfl⟩
      simpa [Set.ncard_coe_finset] using ncard_le_posetHeight_of_isChain hs

/-- A partial order is *graded* (in the sense of West / $k$-saturated posets of Bukh) if every
maximal chain has the same size. -/
def IsGradedPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ ⦃C₁ C₂ : Set P⦄, IsMaxChain (· ≤ ·) C₁ → IsMaxChain (· ≤ ·) C₂ → C₁.ncard = C₂.ncard

/-- Definitional unfolding of `IsGradedPoset`. -/
theorem isGradedPoset_def (P : Type*) [PartialOrder P] :
    IsGradedPoset P =
      ∀ ⦃C₁ C₂ : Set P⦄, IsMaxChain (· ≤ ·) C₁ → IsMaxChain (· ≤ ·) C₂ → C₁.ncard = C₂.ncard := by
  rfl

/-- In a finite partial order, `IsGradedPoset P` holds if and only if every maximal chain has
cardinality `posetHeight P`. -/
theorem isGradedPoset_iff_forall_isMaxChain_ncard {P : Type*} [PartialOrder P] [Finite P] :
    IsGradedPoset P ↔ ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = posetHeight P := by
  constructor
  · intro hP C hC
    obtain ⟨M, hM, hMcard⟩ := exists_isMaxChain_ncard_eq_posetHeight P
    exact (hP hC hM).trans hMcard
  · intro h C₁ C₂ h₁ h₂
    rw [h C₁ h₁, h C₂ h₂]

/-- Every finite linear order is a graded poset. -/
theorem isGradedPoset_of_linearOrder (P : Type*) [LinearOrder P] [Finite P] :
    IsGradedPoset P := by
  rw [isGradedPoset_iff_forall_isMaxChain_ncard]
  have huniv : IsChain (· ≤ ·) (Set.univ : Set P) := fun _ _ _ _ _ ↦ le_total _ _
  intro C hC
  have hCu : C = Set.univ := hC.2 huniv (Set.subset_univ C)
  subst hCu
  refine le_antisymm (ncard_le_posetHeight_of_isChain huniv) ?_
  simpa [Set.ncard_univ] using posetHeight_le_natCard P

private lemma isMaxChain_dual_iff {P : Type*} [PartialOrder P] {C : Set P} :
    IsMaxChain (· ≤ ·) (OrderDual.toDual '' C) ↔ IsMaxChain (· ≤ ·) C := by
  have hch : ∀ S : Set P, IsChain (· ≤ ·) (OrderDual.toDual '' S) ↔ IsChain (· ≤ ·) S := by
    intro S
    constructor
    · intro h x hx y hy hne
      have hne' : OrderDual.toDual x ≠ OrderDual.toDual y := hne
      rcases h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne' with hle | hle
      · exact Or.inr hle
      · exact Or.inl hle
    · rintro h _ ⟨x', hx', rfl⟩ _ ⟨y', hy', rfl⟩ hne
      have hne' : x' ≠ y' := fun heq ↦ hne (congrArg OrderDual.toDual heq)
      rcases h hx' hy' hne' with hle | hle
      · exact Or.inr hle
      · exact Or.inl hle
  constructor
  · rintro ⟨hc, hmax⟩
    refine ⟨(hch C).mp hc, fun S hS hCS ↦ ?_⟩
    have himg := hmax ((hch S).mpr hS) (Set.image_mono hCS)
    exact Set.image_injective.mpr OrderDual.toDual.injective himg
  · rintro ⟨hc, hmax⟩
    refine ⟨(hch C).mpr hc, fun T hT hCT ↦ ?_⟩
    let S : Set P := OrderDual.ofDual '' T
    have hT_eq : OrderDual.toDual '' S = T := by
      ext z
      simp [S]
    have hCS : C ⊆ S := by
      intro x hx
      exact ⟨OrderDual.toDual x, hCT ⟨x, hx, rfl⟩, rfl⟩
    have hS : IsChain (· ≤ ·) S := (hch S).mp (hT_eq.symm ▸ hT)
    have hSC : C = S := hmax hS hCS
    rw [← hT_eq, ← hSC]

/-- Order-duality invariance of `IsGradedPoset`. -/
@[simp]
theorem isGradedPoset_dual_iff (P : Type*) [PartialOrder P] :
    IsGradedPoset Pᵒᵈ ↔ IsGradedPoset P := by
  constructor
  · intro h C₁ C₂ h₁ h₂
    have h₁' : IsMaxChain (· ≤ ·) (OrderDual.toDual '' C₁) := isMaxChain_dual_iff.mpr h₁
    have h₂' : IsMaxChain (· ≤ ·) (OrderDual.toDual '' C₂) := isMaxChain_dual_iff.mpr h₂
    have heq := h h₁' h₂'
    simpa [Set.ncard_image_of_injective _ OrderDual.toDual.injective] using heq
  · intro h D₁ D₂ h₁ h₂
    let C₁ : Set P := OrderDual.ofDual '' D₁
    let C₂ : Set P := OrderDual.ofDual '' D₂
    have hD₁ : OrderDual.toDual '' C₁ = D₁ := by ext z; simp [C₁]
    have hD₂ : OrderDual.toDual '' C₂ = D₂ := by ext z; simp [C₂]
    have h₁' : IsMaxChain (· ≤ ·) C₁ := isMaxChain_dual_iff.mp (hD₁.symm ▸ h₁)
    have h₂' : IsMaxChain (· ≤ ·) C₂ := isMaxChain_dual_iff.mp (hD₂.symm ▸ h₂)
    have heq := h h₁' h₂'
    rw [← hD₁, ← hD₂]
    simpa [Set.ncard_image_of_injective _ OrderDual.toDual.injective] using heq

private lemma isMaxChain_image_orderIso {R S : Type*} [PartialOrder R] [PartialOrder S]
    (f : R ≃o S) (C : Set R) :
    IsMaxChain (· ≤ ·) (f '' C) ↔ IsMaxChain (· ≤ ·) C := by
  have hch : ∀ A : Set R, IsChain (· ≤ ·) (f '' A) ↔ IsChain (· ≤ ·) A := by
    intro A
    constructor
    · intro h x hx y hy hne
      have hne' : f x ≠ f y := f.injective.ne hne
      simpa [f.le_iff_le] using h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne'
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hne' : x ≠ y := fun hxy ↦ hne (congrArg f hxy)
      simpa [f.le_iff_le] using h hx hy hne'
  refine ⟨fun ⟨hc, hm⟩ ↦ ⟨(hch C).mp hc, fun A hA hCA ↦ ?_⟩,
    fun ⟨hc, hm⟩ ↦ ⟨(hch C).mpr hc, fun B hB hCB ↦ ?_⟩⟩
  · exact Set.image_injective.mpr f.injective (hm ((hch A).mpr hA) (Set.image_mono hCA))
  · have hB_eq : f '' (f.symm '' B) = B := by ext z; simp
    have hCA : C ⊆ f.symm '' B := fun x hx ↦ ⟨f x, hCB ⟨x, hx, rfl⟩, by simp⟩
    have hA : IsChain (· ≤ ·) (f.symm '' B) := (hch _).mp (hB_eq.symm ▸ hB)
    have hCB' : C = f.symm '' B := hm hA hCA
    rw [← hB_eq, ← hCB']

/-- Order-isomorphism invariance of `IsGradedPoset`. -/
theorem OrderIso.isGradedPoset_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    IsGradedPoset P ↔ IsGradedPoset Q := by
  constructor
  · intro h C₁ C₂ h₁ h₂
    have h₁' := (isMaxChain_image_orderIso e.symm C₁).mpr h₁
    have h₂' := (isMaxChain_image_orderIso e.symm C₂).mpr h₂
    simpa [Set.ncard_image_of_injective _ e.symm.injective] using h h₁' h₂'
  · intro h C₁ C₂ h₁ h₂
    have h₁' := (isMaxChain_image_orderIso e C₁).mpr h₁
    have h₂' := (isMaxChain_image_orderIso e C₂).mpr h₂
    simpa [Set.ncard_image_of_injective _ e.injective] using h h₁' h₂'

/-! ### Consecutive Boolean layers, $e(P)$, $P$-free set system counts,
  and asymptotic conjectures -/

/-- The union $\bigcup_{i = 0}^{\ell - 1} \binom{[n]}{r + i}$ of $\ell$ consecutive layers in
$2^{[n]}$ starting at layer $r$. -/
def consecutiveLayers (n r ℓ : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range ℓ).biUnion fun i ↦ Finset.powersetCard (r + i) (Finset.univ : Finset (Fin n))

/-- Definitional unfolding of `consecutiveLayers`. -/
theorem consecutiveLayers_def (n r ℓ : ℕ) :
    consecutiveLayers n r ℓ =
      (Finset.range ℓ).biUnion fun i ↦ Finset.powersetCard (r +
        i) (Finset.univ : Finset (Fin n)) := by
  rfl

@[simp, grind =]
lemma mem_consecutiveLayers {n r ℓ : ℕ} {A : Finset (Fin n)} :
    A ∈ consecutiveLayers n r ℓ ↔ r ≤ #A ∧ #A < r + ℓ := by
  simp only [consecutiveLayers, mem_biUnion, mem_range, mem_powersetCard_univ]
  constructor
  · rintro ⟨i, hi, hcard⟩
    omega
  · intro ⟨h1, h2⟩
    exact ⟨#A - r, by omega, by omega⟩

@[simp]
lemma consecutiveLayers_zero (n r : ℕ) : consecutiveLayers n r 0 = ∅ := by
  simp [consecutiveLayers]

/-- Connection between `consecutiveLayers` and PaperLib's canonical `Finset.middleLayers`
when $r = \lfloor (n + 1 - \ell) / 2 \rfloor$ and $\ell \le n + 1$. -/
theorem consecutiveLayers_eq_middleLayers (n ℓ : ℕ) (hℓ : ℓ ≤ n + 1) :
    consecutiveLayers n ((n + 1 - ℓ) / 2) ℓ =
      Finset.middleLayers ℓ (Finset.univ : Finset (Fin n)) := by
  ext A
  rw [mem_consecutiveLayers, Finset.mem_middleLayers, Finset.middleLayerIndices_def]
  simp only [subset_univ, card_univ, Fintype.card_fin, min_eq_left hℓ, mem_Ico, true_and]

/-- Exact cardinality of `consecutiveLayers n r ℓ`. -/
theorem card_consecutiveLayers (n r ℓ : ℕ) :
    #(consecutiveLayers n r ℓ) = ∑ i ∈ Finset.range ℓ, n.choose (r + i) := by
  rw [consecutiveLayers, card_biUnion]
  · simp
  · intro i _ j _ hij
    change Disjoint (powersetCard (r + i) univ) (powersetCard (r + j) univ)
    rw [Finset.disjoint_left]
    intro A hAi hAj
    rw [mem_powersetCard_univ] at hAi hAj
    omega

/-- Every finite partial order embeds as a weak subposet into `Fin (Nat.card P)` via a linear
extension. -/
theorem isWeakSubposet_fin_natCard (P : Type*) [PartialOrder P] [Finite P] :
    Order.IsWeakSubposet P (Fin (Nat.card P)) := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard P
  exact ⟨e.symm, e.symm.injective, Equiv.isLinearExtension_iff_monotone_symm.mp he⟩

/-- The union of $\ell$ consecutive layers in $2^{[n]}$ is $(k - 1)$-chain-free whenever
$\ell \le k - 1$ (`Set.IsChainFree ℓ`). -/
theorem isChainFree_consecutiveLayers (n r ℓ : ℕ) :
    (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsChainFree ℓ := by
  rw [Set.isChainFree_iff]
  intro f hf
  by_contra! hmem
  have hmono : ∀ i : Fin (ℓ + 1), r + i.1 ≤ #(f i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 := (mem_consecutiveLayers.mp (hmem 0)).1
      simp only [Fin.val_zero, add_zero]
      exact h0
    | succ j ih =>
      have hlt : f j.castSucc ⊂ f j.succ := hf j.castSucc_lt_succ
      have hcard : #(f j.castSucc) < #(f j.succ) := Finset.card_lt_card hlt
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at ih
      omega
  have hlast := (mem_consecutiveLayers.mp (hmem (Fin.last ℓ))).2
  have hge := hmono (Fin.last ℓ)
  simp only [Fin.val_last] at hge
  omega

/-- The extremal layer parameter $e(P)$: the largest integer $\ell$ such that for all $n$ and
all starting levels $r$, the union of $\ell$ consecutive layers
$\bigcup_{i = 0}^{\ell - 1} \binom{[n]}{r + i}$ is $P$-free. -/
noncomputable def posetLayerIndex (P : Type*) [Preorder P] : ℕ :=
  sSup {ℓ : ℕ | ∀ n r : ℕ, (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P}

/-- Definitional unfolding of `posetLayerIndex`. -/
theorem posetLayerIndex_def (P : Type*) [Preorder P] :
    posetLayerIndex P =
      sSup {ℓ : ℕ | ∀ n r : ℕ, (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P} := by
  rfl

/-- Equivalence between starting at arbitrary $r \ge 0$ (`0 ≤ i < ℓ` of `r + i`) and the paper's
shifted indexing $\bigcup_{i = 1}^{\ell} \binom{[n]}{i + j}$ over $n \ge 1$ and
$j \in \mathbb{N}$. -/
theorem forall_consecutiveLayers_isPosetFree_iff (P : Type*) [Preorder P] (ℓ : ℕ) :
    (∀ n r : ℕ, (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P) ↔
      ∀ n : ℕ, 0 < n → ∀ j : ℕ,
        (((Finset.Icc 1 ℓ).biUnion fun i ↦ Finset.powersetCard (i + j) Finset.univ :
            Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsPosetFree P := by
  have hshift : ∀ n j : ℕ,
      ((Finset.Icc 1 ℓ).biUnion fun i ↦
        Finset.powersetCard (i + j) (Finset.univ : Finset (Fin n))) =
        consecutiveLayers n (j + 1) ℓ := by
    intro n j
    ext A
    simp only [mem_biUnion, mem_Icc, mem_powersetCard_univ, mem_consecutiveLayers]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, hcard⟩
      omega
    · intro ⟨h1, h2⟩
      exact ⟨#A - j, ⟨by omega, by omega⟩, by omega⟩
  constructor
  · intro h n _ j
    rw [hshift]
    exact h n (j + 1)
  · intro h n r
    rcases r with _ | j
    · by_contra hnot
      rw [Set.isPosetFree_def, not_not, Order.isWeakSubposet_iff] at hnot
      obtain ⟨f, hfinj, hfmono⟩ := hnot
      let liftSet : Finset (Fin n) → Finset (Fin (n + 1)) :=
        fun S ↦ insert 0 (S.map ⟨Fin.succ, Fin.succ_injective n⟩)
      have hlift_inj : Function.Injective liftSet := by
        intro S T hST
        ext x
        have hx : Fin.succ x ∈ liftSet S ↔ Fin.succ x ∈ liftSet T := by rw [hST]
        simpa [liftSet] using hx
      have hlift_mono : Monotone liftSet := by
        intro S T hST y hy
        simp only [liftSet, mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hy ⊢
        rcases hy with rfl | ⟨x, hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hST hx, rfl⟩
      have hlift_mem : ∀ x : P, liftSet (f x) ∈ consecutiveLayers (n + 1) 1 ℓ := by
        intro x
        have hfx := mem_consecutiveLayers.mp (f x).2
        rw [mem_consecutiveLayers]
        have hcard : #(liftSet (f x)) = #(f x : Finset (Fin n)) + 1 := by
          simp [liftSet]
        omega
      have hfree := h (n + 1) (Nat.succ_pos n) 0
      rw [hshift, Set.isPosetFree_def, Order.isWeakSubposet_iff] at hfree
      apply hfree
      refine ⟨fun x ↦ ⟨liftSet (f x), hlift_mem x⟩, ?_, ?_⟩
      · intro x y hxy
        exact hfinj (Subtype.ext (hlift_inj (congrArg Subtype.val hxy)))
      · intro x y hxy
        exact hlift_mono (hfmono hxy)
    · have hfree := h (n + 1) (Nat.succ_pos n) j
      rw [hshift, Set.isPosetFree_def, Order.isWeakSubposet_iff] at hfree
      by_contra hnot
      rw [Set.isPosetFree_def, not_not, Order.isWeakSubposet_iff] at hnot
      obtain ⟨f, hfinj, hfmono⟩ := hnot
      let emb : Finset (Fin n) → Finset (Fin (n + 1)) :=
        fun S ↦ S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
      have hemb_mem : ∀ x : P, emb (f x) ∈ consecutiveLayers (n + 1) (j + 1) ℓ := by
        intro x
        have hfx := mem_consecutiveLayers.mp (f x).2
        rw [mem_consecutiveLayers]
        simpa [emb] using hfx
      apply hfree
      refine ⟨fun x ↦ ⟨emb (f x), hemb_mem x⟩, ?_, ?_⟩
      · intro x y hxy
        have hmap : emb (f x) = emb (f y) := congrArg Subtype.val hxy
        exact hfinj (Subtype.ext (by simpa [emb] using hmap))
      · intro x y hxy
        exact Finset.map_subset_map.mpr (hfmono hxy)

private lemma bddAbove_posetLayerIndex_set (P : Type*) [PartialOrder P] [Finite P] :
    BddAbove
      {ℓ : ℕ | ∀ n r : ℕ, (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P} := by
  refine ⟨Nat.card P, ?_⟩
  intro ℓ hℓ
  by_contra! hgt
  let m := Nat.card P
  have hsub : Order.IsWeakSubposet P (Fin m) := isWeakSubposet_fin_natCard P
  let chainMap : Fin m → Finset (Fin m) := fun i ↦ Finset.Iio i
  have hchain_inj : Function.Injective chainMap := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : i ∈ chainMap j := by simp [chainMap, hlt]
      rw [← hij] at this
      simp [chainMap] at this
    · have : j ∈ chainMap i := by simp [chainMap, hlt]
      rw [hij] at this
      simp [chainMap] at this
  have hchain_mono : Monotone chainMap := by
    intro i j hij x hx
    simp only [chainMap, mem_Iio] at hx ⊢
    exact lt_of_lt_of_le hx hij
  have hchain_mem : ∀ i : Fin m, chainMap i ∈ consecutiveLayers m 0 ℓ := by
    intro i
    rw [mem_consecutiveLayers]
    have hcard : #(chainMap i) = i.1 := by simp [chainMap]
    omega
  have hweak : Order.IsWeakSubposet (Fin m) (consecutiveLayers m 0 ℓ) :=
    ⟨fun i ↦ ⟨chainMap i, hchain_mem i⟩,
      fun i j h ↦ hchain_inj (congrArg Subtype.val h),
      fun _ _ hij ↦ hchain_mono hij⟩
  exact hℓ m 0 (hsub.trans hweak)

/-- When $P$ is a finite nonempty poset, $e(P)$ itself satisfies the $P$-free consecutive-layer
property for all $n, r$, and any $\ell \le e(P)$ also satisfies it. -/
theorem isPosetFree_consecutiveLayers_of_le_posetLayerIndex {P : Type*} [PartialOrder P]
    [Finite P] [Nonempty P] {ℓ : ℕ} (hℓ : ℓ ≤ posetLayerIndex P) (n r : ℕ) :
    (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P := by
  have hne : {m : ℕ | ∀ n r : ℕ,
      (consecutiveLayers n r m : Set (Finset (Fin n))).IsPosetFree P}.Nonempty :=
    ⟨0, fun n r ↦ by simp⟩
  have hmem := Nat.sSup_mem hne (bddAbove_posetLayerIndex_set P)
  have hsub : consecutiveLayers n r ℓ ⊆ consecutiveLayers n r (posetLayerIndex P) := by
    intro A hA
    rw [mem_consecutiveLayers] at hA ⊢
    omega
  exact (hmem n r).anti hsub

/-- Upper-bound characterization for $e(P)$ on finite nonempty partial orders. -/
theorem le_posetLayerIndex_iff {P : Type*} [PartialOrder P] [Finite P] [Nonempty P] {ℓ : ℕ} :
    ℓ ≤ posetLayerIndex P ↔
      ∀ n r : ℕ, (consecutiveLayers n r ℓ : Set (Finset (Fin n))).IsPosetFree P := by
  refine ⟨fun h n r ↦ isPosetFree_consecutiveLayers_of_le_posetLayerIndex h n r, fun h ↦ ?_⟩
  exact le_csSup (bddAbove_posetLayerIndex_set P) h

/-- For every finite nonempty partial order $P$ of height $k$, $k - 1 \le e(P)$. -/
theorem posetHeight_sub_one_le_posetLayerIndex (P : Type*) [PartialOrder P]
    [Finite P] [Nonempty P] :
    posetHeight P - 1 ≤ posetLayerIndex P := by
  rw [le_posetLayerIndex_iff]
  intro n r
  obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight P
  have hk : 1 ≤ posetHeight P := posetHeight_pos P
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard C
  have hcard' : Nat.card C = posetHeight P := by
    rw [Nat.card_coe_set_eq, hcard]
  have he_mono : Monotone (fun i : Fin (posetHeight P) ↦ (e (Fin.cast hcard'.symm i)).1) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · let a := e (Fin.cast hcard'.symm i)
      let b := e (Fin.cast hcard'.symm j)
      have hab_ne : a.1 ≠ b.1 := by
        intro hval
        have hidx : Fin.cast hcard'.symm i = Fin.cast hcard'.symm j :=
          e.injective (Subtype.ext hval)
        exact hlt.ne (Fin.cast_injective hcard'.symm hidx)
      rcases hC a.2 b.2 hab_ne with hle | hle
      · exact hle
      · have hji : Fin.cast hcard'.symm j ≤ Fin.cast hcard'.symm i := he.le_of_le hle
        exact absurd (show j ≤ i from hji) hlt.not_ge
  have hsub : Order.IsWeakSubposet (Fin (posetHeight P)) P := by
    refine ⟨fun i ↦ (e (Fin.cast hcard'.symm i)).1, ?_, he_mono⟩
    intro i j hij
    exact Fin.cast_injective hcard'.symm (e.injective (Subtype.ext hij))
  have hcf : (consecutiveLayers n r (posetHeight P - 1) : Set (Finset (Fin n))).IsChainFree
      (posetHeight P - 1) :=
    isChainFree_consecutiveLayers n r (posetHeight P - 1)
  have hfree_fin :
      (consecutiveLayers n r (posetHeight P - 1) : Set (Finset (Fin n))).IsPosetFree
        (Fin (posetHeight P)) := by
    have heq : posetHeight P - 1 + 1 = posetHeight P := by omega
    rw [← heq, Set.isPosetFree_fin_succ_iff_isChainFree]
    exact hcf
  exact hfree_fin.mono_poset hsub

/-- The finset of all $P$-free set systems $\mathcal{F} \subseteq 2^{[n]}$. -/
noncomputable def posetFreeFamilies (n : ℕ) (P : Type*) [Preorder P] :
    Finset (Finset (Finset (Fin n))) :=
  by
    classical
    exact Finset.univ.filter fun ℱ : Finset (Finset (Fin n)) ↦
      (ℱ : Set (Finset (Fin n))).IsPosetFree P

@[simp, grind =]
lemma mem_posetFreeFamilies {n : ℕ} {P : Type*} [Preorder P]
    {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ posetFreeFamilies n P ↔ (ℱ : Set (Finset (Fin n))).IsPosetFree P := by
  classical
  simp [posetFreeFamilies]

/-- The number of $P$-free set systems in $2^{[n]}$. -/
noncomputable def posetFreeCount (n : ℕ) (P : Type*) [Preorder P] : ℕ :=
  #(posetFreeFamilies n P)

/-- Definitional unfolding of `posetFreeCount`. -/
theorem posetFreeCount_def (n : ℕ) (P : Type*) [Preorder P] :
    posetFreeCount n P = #(posetFreeFamilies n P) := by
  rfl

/-- For any nonempty poset $P$, the empty family is $P$-free, so `1 ≤ posetFreeCount n P`. -/
theorem posetFreeCount_pos (n : ℕ) (P : Type*) [Preorder P] [Nonempty P] :
    1 ≤ posetFreeCount n P := by
  rw [posetFreeCount_def, Finset.one_le_card]
  exact ⟨∅, by simp⟩

/-- For an empty poset $P$, every family is trivially $P$-containing,
so `posetFreeCount n P = 0`. -/
@[simp]
theorem posetFreeCount_isEmpty (n : ℕ) (P : Type*) [Preorder P] [IsEmpty P] :
    posetFreeCount n P = 0 := by
  rw [posetFreeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ℱ hℱ
  rw [mem_posetFreeFamilies] at hℱ
  exact hℱ ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Contravariance of `posetFreeCount` in the forbidden poset: if $P$ is a weak subposet of $Q$,
then every $P$-free family is $Q$-free, so `posetFreeCount n P ≤ posetFreeCount n Q`. -/
theorem posetFreeCount_mono_poset (n : ℕ) {P Q : Type*} [Preorder P] [Preorder Q]
    (hPQ : Order.IsWeakSubposet P Q) :
    posetFreeCount n P ≤ posetFreeCount n Q := by
  rw [posetFreeCount_def, posetFreeCount_def]
  refine Finset.card_le_card fun ℱ hℱ ↦ ?_
  rw [mem_posetFreeFamilies] at hℱ ⊢
  exact hℱ.mono_poset hPQ

/-- Order-isomorphism invariance of `posetFreeCount`. -/
theorem posetFreeCount_congr (n : ℕ) {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    posetFreeCount n P = posetFreeCount n Q :=
  le_antisymm (posetFreeCount_mono_poset n ⟨e, e.injective, e.monotone⟩)
    (posetFreeCount_mono_poset n ⟨e.symm, e.symm.injective, e.symm.monotone⟩)

/-- The Katona–Tarján extremal density conjecture specialized to a preorder $P$:
$\mathrm{La}(n, P) = e(P)\binom{n}{\lfloor n / 2 \rfloor}(1 + o(1))$, expressed via the canonical
`Finset.HasPosetAsymptoticDensity` predicate on `Finset.posetEx`. -/
def KatonaTarjanConjectureFor (P : Type*) [Preorder P] : Prop :=
  Finset.HasPosetAsymptoticDensity P (posetLayerIndex P : ℝ)

/-- Definitional unfolding of `KatonaTarjanConjectureFor`. -/
theorem katonaTarjanConjectureFor_def (P : Type*) [Preorder P] :
    KatonaTarjanConjectureFor P =
      Finset.HasPosetAsymptoticDensity P (posetLayerIndex P : ℝ) := by
  rfl

@[simp, grind =]
lemma katonaTarjanConjectureFor_iff (P : Type*) [Preorder P] :
    KatonaTarjanConjectureFor P ↔
      Finset.HasPosetAsymptoticDensity P (posetLayerIndex P : ℝ) := by
  rfl

/-- Explicit multiplicative $(1 + o(1))$ form of `KatonaTarjanConjectureFor P` when
$e(P) \ge 1$. -/
theorem katonaTarjanConjectureFor_iff_exists_mul_one_add (P : Type*) [Preorder P]
    (he : 1 ≤ posetLayerIndex P) :
    KatonaTarjanConjectureFor P ↔
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ n : ℕ, (Finset.posetEx n P : ℝ) =
          (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ) * (1 + o n) := by
  rw [katonaTarjanConjectureFor_iff, Finset.hasPosetAsymptoticDensity_iff]
  have heR : (0 : ℝ) < (posetLayerIndex P : ℝ) := Nat.cast_pos.mpr he
  constructor
  · intro h
    let o : ℕ → ℝ := fun n ↦
      (Finset.posetEx n P : ℝ) / ((posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ)) - 1
    refine ⟨o, ?_, fun n ↦ ?_⟩
    · have hdiv : Tendsto (fun n : ℕ ↦
          ((Finset.posetEx n P : ℝ) / (n.choose (n / 2) : ℝ)) / (posetLayerIndex P : ℝ) - 1)
          atTop (𝓝 ((posetLayerIndex P : ℝ) / (posetLayerIndex P : ℝ) - 1)) :=
        (h.div_const _).sub_const 1
      have hlim : (posetLayerIndex P : ℝ) / (posetLayerIndex P : ℝ) - 1 = 0 := by
        field_simp [heR.ne']
        ring
      rw [hlim] at hdiv
      refine hdiv.congr fun n ↦ ?_
      dsimp [o]
      ring
    · have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
      dsimp [o]
      field_simp [heR.ne', hch_pos.ne']
      ring
  · rintro ⟨o, ho, heq⟩
    have hlim : Tendsto (fun n : ℕ ↦ (posetLayerIndex P : ℝ) * (1 + o n))
        atTop (𝓝 ((posetLayerIndex P : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add ho)
    simp only [add_zero, mul_one] at hlim
    refine hlim.congr fun n ↦ ?_
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    rw [heq n]
    field_simp [hch_pos.ne']

/-- The Gerbner–Nagy–Patkós–Vizer $P$-free counting conjecture specialized to a preorder $P$:
the number of $P$-free set systems in $2^{[n]}$ is
$2^{(1 + o(1)) e(P) \binom{n}{\lfloor n / 2 \rfloor}}$. -/
def PosetSupersatCountingConjectureFor (P : Type*) [Preorder P] : Prop :=
  ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
    ∀ n : ℕ, (posetFreeCount n P : ℝ) =
      (2 : ℝ) ^ ((1 + o n) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ))

/-- Definitional unfolding of `PosetSupersatCountingConjectureFor`. -/
theorem posetSupersatCountingConjectureFor_def (P : Type*) [Preorder P] :
    PosetSupersatCountingConjectureFor P =
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ n : ℕ, (posetFreeCount n P : ℝ) =
          (2 : ℝ) ^ ((1 + o n) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ)) := by
  rfl

@[simp, grind =]
lemma posetSupersatCountingConjectureFor_iff (P : Type*) [Preorder P] :
    PosetSupersatCountingConjectureFor P ↔
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
        ∀ n : ℕ, (posetFreeCount n P : ℝ) =
          (2 : ℝ) ^ ((1 + o n) * (posetLayerIndex P : ℝ) * (n.choose (n / 2) : ℝ)) := by
  rfl

/-! ### Binary entropy and Proposition 2.1 -/

/-- The base-$2$ binary entropy function $H(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$
(with $0 \log_2 0 = 0$), matching `Real.qaryEntropyBase 2 p`. -/
noncomputable def binEntropyLog2 (p : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `binEntropyLog2`. -/
theorem binEntropyLog2_def (p : ℝ) : binEntropyLog2 p = Real.qaryEntropyBase 2 p := by
  rfl

/-- Explicit base-$2$ logarithm formula $H(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
theorem binEntropyLog2_eq_neg_mul_logb (p : ℝ) :
    binEntropyLog2 p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyLog2_def, Real.qaryEntropyBase_eq_logb]
  norm_num

@[simp]
theorem binEntropyLog2_zero : binEntropyLog2 0 = 0 :=
  Real.qaryEntropyBase_zero 2

@[simp]
theorem binEntropyLog2_two_inv : binEntropyLog2 2⁻¹ = 1 := by
  rw [binEntropyLog2_def, ← one_div]
  exact Real.qaryEntropyBase_two_half

/-- Continuity of `binEntropyLog2`. -/
theorem binEntropyLog2_continuous : Continuous binEntropyLog2 :=
  Real.qaryEntropyBase_continuous 2

/-- Nonnegativity of `binEntropyLog2` on $[0, 1]$. -/
theorem binEntropyLog2_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyLog2 p :=
  Real.qaryEntropyBase_nonneg 2 hp0 hp1

/-- Strict monotonicity of `binEntropyLog2` on $[0, 1/2]$. -/
theorem binEntropyLog2_strictMonoOn : StrictMonoOn binEntropyLog2 (Set.Icc 0 (1 / 2)) := by
  have h := Real.qaryEntropyBase_strictMonoOn (q := 2) (by omega)
  norm_num at h
  exact h

/-- Binomial-tail binary-entropy upper bound: for every $\alpha \in [0, 1/2]$ and positive integer
$n$, $\sum_{i \le \alpha n} \binom{n}{i} \le 2^{H(\alpha) n}$. -/
theorem sum_choose_le_two_rpow_binEntropy {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (⌊α * (n : ℝ)⌋₊ + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ (binEntropyLog2 α * (n : ℝ)) := by
  have hα' : α ∈ Set.Icc (0 : ℝ) (1 - 1 / (2 : ℝ)) := by
    norm_num
    exact hα
  have hbound := TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (n := n)
    (by omega) hn hα'
  have hvol : (TauCeti.hammingBallVolume 2 n ⌊α * (n : ℝ)⌋₊ : ℝ) =
      ∑ i ∈ Finset.range (⌊α * (n : ℝ)⌋₊ + 1), (n.choose i : ℝ) := by
    simp [TauCeti.hammingBallVolume_def]
  rw [← hvol, binEntropyLog2_def, mul_comm (Real.qaryEntropyBase 2 α)]
  exact mod_cast hbound

/-! ### Graded chain covers (Lemma 2.8) and $(k, a)$-marked chains -/

/-- The prefix union $\bigcup_{i \le j} C_i$ of an indexed sequence of subsets
$C : \mathrm{Fin}\,\ell \to \mathcal{P}(P)$. -/
def chainPrefixUnion {P : Type*} {ℓ : ℕ} (C : Fin ℓ → Set P) (j : Fin ℓ) : Set P :=
  ⋃ i : {i : Fin ℓ // i ≤ j}, C i.1

@[simp, grind =]
lemma mem_chainPrefixUnion {P : Type*} {ℓ : ℕ} {C : Fin ℓ → Set P} {j : Fin ℓ} {x : P} :
    x ∈ chainPrefixUnion C j ↔ ∃ i : Fin ℓ, i ≤ j ∧ x ∈ C i := by
  simp [chainPrefixUnion]

/-- The increment $I_j = C_j \setminus \bigcup_{i < j} C_i$ of the $j$-th chain over earlier
chains. -/
def chainIncrement {P : Type*} {ℓ : ℕ} (C : Fin ℓ → Set P) (j : Fin ℓ) : Set P :=
  C j \ ⋃ i : {i : Fin ℓ // i < j}, C i.1

@[simp, grind =]
lemma mem_chainIncrement {P : Type*} {ℓ : ℕ} {C : Fin ℓ → Set P} {j : Fin ℓ} {x : P} :
    x ∈ chainIncrement C j ↔ x ∈ C j ∧ ∀ i : Fin ℓ, i < j → x ∉ C i := by
  simp [chainIncrement]

/-- A sequence of maximal chains $C_1, \dots, C_\ell$ of $P$ is a *graded chain cover* of $P$
if $\ell \ge 1$, every prefix union $\bigcup_{i \le j} C_i$ is graded of height `posetHeight P`
with total union $P$, and for every $j > 0$ the increment $I_j = C_j \setminus \bigcup_{i < j} C_i$
is a nonempty interval containing a minimal or maximal element of $P$ while $C_j \setminus I_j$
is nonempty and contained in an earlier chain $C_i$ ($i < j$). -/
structure IsGradedChainCover (P : Type*) [PartialOrder P] {ℓ : ℕ} (C : Fin ℓ → Set P) : Prop where
  /-- The cover contains at least one chain ($\ell \ge 1$). -/
  one_le_len : 1 ≤ ℓ
  /-- Every $C_i$ is a maximal chain of $P$. -/
  isMaxChain : ∀ i : Fin ℓ, IsMaxChain (· ≤ ·) (C i)
  /-- Condition (i), first part: every prefix union $\bigcup_{i \le j} C_i$ is a graded poset of
  height equal to `posetHeight P`. -/
  prefix_graded_height :
    ∀ j : Fin ℓ, IsGradedPoset (chainPrefixUnion C j) ∧
      posetHeight (chainPrefixUnion C j) = posetHeight P
  /-- Condition (i), second part: $\bigcup_{i = 1}^{\ell} C_i = P$. -/
  iUnion_eq_univ : (⋃ i : Fin ℓ, C i) = Set.univ
  /-- Condition (ii): for all $j > 0$, $I_j = C_j \setminus \bigcup_{i < j} C_i$ is a nonempty
  order interval of $P$ containing a minimal or maximal element of $P$. -/
  increment_interval_extremal :
    ∀ j : Fin ℓ, 0 < j.1 →
      (chainIncrement C j).Nonempty ∧
      (∃ a b : P, chainIncrement C j = Set.Icc a b) ∧
      (∃ v ∈ chainIncrement C j, IsMin v ∨ IsMax v)
  /-- Condition (iii): for all $j > 0$, $C_j \setminus I_j$ is nonempty and contained in some
  earlier chain $C_i$ with $i < j$. -/
  diff_subset_prev :
    ∀ j : Fin ℓ, 0 < j.1 →
      (C j \ chainIncrement C j).Nonempty ∧
      ∃ i : Fin ℓ, i < j ∧ C j \ chainIncrement C j ⊆ C i

/-- An ordered pair $(M, S)$ of set families in $2^{[n]}$ is a *$(k, a)$-marked chain* if $M$ is
a maximal chain in $2^{[n]}$, $S \subseteq M$, and $S$ consists of $k$ strictly decreasing sets
$F_1 \supsetneq F_2 \supsetneq \dots \supsetneq F_k$ with $|F_i \setminus F_{i + 1}| \ge a$ for
all $1 \le i < k$. -/
def IsMarkedChain (n k a : ℕ)
    (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) : Prop :=
  IsMaxChain (· ⊆ ·) (p.1 : Set (Finset (Fin n))) ∧
    p.2 ⊆ p.1 ∧
    ∃ F : Fin k → Finset (Fin n),
      StrictAnti F ∧
      Set.range F = (p.2 : Set (Finset (Fin n))) ∧
      ∀ i : Fin (k - 1), a ≤ #(F ⟨i.1, by omega⟩ \ F ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `IsMarkedChain`. -/
theorem isMarkedChain_def (n k a : ℕ)
    (p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :
    IsMarkedChain n k a p =
      (IsMaxChain (· ⊆ ·) (p.1 : Set (Finset (Fin n))) ∧
        p.2 ⊆ p.1 ∧
        ∃ F : Fin k → Finset (Fin n),
          StrictAnti F ∧
          Set.range F = (p.2 : Set (Finset (Fin n))) ∧
          ∀ i : Fin (k - 1), a ≤ #(F ⟨i.1, by omega⟩ \ F ⟨i.1 + 1, by omega⟩)) := by
  rfl

/-- Every $(k, a)$-marked chain has `#p.2 = k` markers. -/
theorem IsMarkedChain.card_markers {n k a : ℕ}
    {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))} (hp : IsMarkedChain n k a p) :
    #p.2 = k := by
  obtain ⟨_, _, F, hFanti, hFrange, _⟩ := hp
  have hinj : Function.Injective F := hFanti.injective
  have himg : Finset.univ.image F = p.2 := by
    ext A
    have hmem : A ∈ (Finset.univ.image F : Set (Finset (Fin n))) ↔ A ∈ (p.2 : Set _) := by
      simpa using Set.ext_iff.mp hFrange A
    simpa using hmem
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The finset of all $(k, a)$-marked chains in $2^{[n]}$ whose markers belong to $\mathcal{F}$. -/
noncomputable def markedChainsIn (n k a : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) :=
  by
    classical
    exact Finset.univ.filter fun p ↦ IsMarkedChain n k a p ∧ p.2 ⊆ ℱ

@[simp, grind =]
lemma mem_markedChainsIn {n k a : ℕ} {ℱ : Finset (Finset (Fin n))}
    {p : Finset (Finset (Fin n)) × Finset (Finset (Fin n))} :
    p ∈ markedChainsIn n k a ℱ ↔ IsMarkedChain n k a p ∧ p.2 ⊆ ℱ := by
  classical
  simp [markedChainsIn]

end Papers.arxiv_2405_09635
