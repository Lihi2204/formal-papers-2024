module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Szewczak, Tomasz Weiss, Lyubomyr
   Zdomskyy, "Small Hurewicz and Menger sets which have large continuous images",
   arXiv:2406.12609, https://arxiv.org/abs/2406.12609, DOI:
   https://doi.org/10.1016/j.apal.2026.103746. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.InductiveDimension
public import Papers.arxiv_2406_12609.Defs

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Disjointed
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.SetTheory.Descriptive.PerfectSet
import TauCeti.Topology.Baire.Perfect

/-!
# Covering Foundations, Classical Characterizations, and Selection Chains

Covering-theoretic permanence properties, classical characterizations, critical-cardinality bounds,
and selection-principle diagram chains for Piotr Szewczak, Tomasz Weiss, and Lyubomyr Zdomskyy,
*"Small Hurewicz and Menger sets which have large continuous images"* (`arXiv:2406.12609`), proved
in Lean with standard axioms.

## Main declarations

- Permanence and Baire-space non-covering witnesses:
  `IsHurewiczSet.isMengerSet`, `isHurewiczSet_of_isSigmaCompact`, `IsMengerSet.union`,
  `IsMengerSet.iUnion`, `IsHurewiczSet.union`, `IsHurewiczSet.iUnion`,
  `IsMengerSet.image_of_continuousOn`, `IsHurewiczSet.image_of_continuousOn`,
  `IsS1GammaO.image_of_continuousOn`, `isMengerSet_image_homeomorph_iff`,
  `isHurewiczSet_image_homeomorph_iff`, `isS1GammaO_image_homeomorph_iff`,
  `IsMengerSet.inter_isClosed`, `IsHurewiczSet.inter_isClosed`, `IsS1GammaO.inter_isClosed`,
  `IsHurewiczSet.of_isFsigma_subset`, `not_isMengerSet_univ_baire`, `not_isHurewiczSet_univ_baire`.
- Classical characterizations and critical cardinalities:
  `isHurewiczSet_iff_forall_isGδ_exists_isFsigma`,
  `isMengerSet_iff_forall_continuous_baire_not_dominating`,
  `isHurewiczSet_iff_forall_continuous_baire_eventuallyBounded`,
  `isHurewiczSet_of_card_lt_boundingNumber`,
  `exists_baire_not_isHurewiczSet_card_eq_boundingNumber`,
  `isMengerSet_of_card_lt_dominatingNumber`,
  `exists_baire_not_isMengerSet_card_eq_dominatingNumber`,
  `isPMT_iff_forall_seq_perfect`, `isMengerSet_iff_isSfinOmegaO`,
  `isHurewiczSet_iff_isSfinOmegaOgp`.
- Diagram chains for $\mathsf{S}_1(\Gamma, \mathcal{O})$ and
  $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$:
  `isS1GammaO_of_card_lt_dominatingNumber`, `IsS1GammaO.isMengerSet`,
  `not_isS1GammaO_univ_cantor`, `not_isS1GammaO_of_continuousOn_surjective_cantor`,
  `IsS1GammaO.isTotallyImperfect`, `IsHurewiczSet.isPerfectlyMeager_of_isTotallyImperfect`,
  `IsS1GammaGamma.isUkGammaGamma`, `IsUkGammaGamma.isUidGammaGamma`,
  `IsUidGammaGamma.isHurewiczSet`, `IsUidGammaGamma.isS1GammaO`.

## Source correspondence

- Section 1 (`SmallHM_final.tex`, lines 55–90): $\sigma$-compact $\to$ Hurewicz $\to$ Menger,
  Recław's characterizations, critical cardinalities $\mathfrak{b}, \mathfrak{d}$, and Figure 1.
- Section 2 (`SmallHM_final.tex`, lines 148–150, 284–286, 324, 371–372): Nowik--Weiss's PMT
  characterization, Just--Miller--Scheepers--Szeptycki's $G_\delta$/$F_\sigma$ characterization,
  and $F_\sigma$-heredity.
- Section 3 (`SmallHM_final.tex`, lines 418, 453): union permanence and $\mathfrak{d}$-bound.
- Section 5 (`SmallHM_final.tex`, lines 566–592): Scheepers's and Kočinac--Scheepers's
  equivalences and Figure 2 ($\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$).

## Formalization Notes

None.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Cardinal Topology

namespace Papers.arxiv_2406_12609

/-! ### 1. Basic closure, continuous-image, and hereditary permanence properties -/

section Permanence

variable {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']

/-- Every Hurewicz subset of a topological space is Menger. -/
theorem IsHurewiczSet.isMengerSet {X : Set E} (hX : IsHurewiczSet X) : IsMengerSet X := by
  rw [isHurewiczSet_iff] at hX; rw [isMengerSet_iff]
  intro 𝒰 h𝒰
  obtain ⟨ℱ, hℱ, hevt⟩ := hX 𝒰 h𝒰
  exact ⟨ℱ, hℱ, eq_univ_iff_forall.mpr fun x ↦
    let ⟨n, hn⟩ := (hevt x).exists; mem_iUnion.mpr ⟨n, hn⟩⟩

/-- The empty subset of any topological space is Menger. -/
theorem isMengerSet_empty : IsMengerSet (∅ : Set E) := isHurewiczSet_empty.isMengerSet

/-- Every compact subset of a topological space is Menger. -/
theorem isMengerSet_of_isCompact {K : Set E} (hK : IsCompact K) : IsMengerSet K :=
  (isHurewiczSet_of_isCompact hK).isMengerSet

/-- A countable union of Menger subsets is Menger. -/
theorem IsMengerSet.iUnion {ι : Type*} [Countable ι] {X : ι → Set E}
    (hX : ∀ i, IsMengerSet (X i)) : IsMengerSet (⋃ i, X i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [iUnion_of_empty]; exact isMengerSet_empty
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    rw [isMengerSet_iff_ambient]; intro 𝒰 h𝒰
    choose 𝒢 h𝒢_sub h𝒢_cov using fun k : ℕ ↦
      (isMengerSet_iff_ambient.mp (hX (g k))) (fun m ↦ 𝒰 (Nat.pair k m)) fun m ↦
        ⟨(h𝒰 (Nat.pair k m)).1, (subset_iUnion X (g k)).trans (h𝒰 (Nat.pair k m)).2⟩
    refine ⟨fun n ↦ 𝒢 (Nat.unpair n).1 (Nat.unpair n).2, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hsub, hfin⟩ := h𝒢_sub (Nat.unpair n).1 (Nat.unpair n).2
      rw [Nat.pair_unpair] at hsub; exact ⟨hsub, hfin⟩
    · rcases mem_iUnion.mp hx with ⟨i, hxi⟩; obtain ⟨k, rfl⟩ := hg i
      rcases mem_iUnion.mp (h𝒢_cov k hxi) with ⟨m, hxm⟩
      exact mem_iUnion.mpr ⟨Nat.pair k m, by simpa [Nat.unpair_pair] using hxm⟩

/-- A binary union of Menger subsets is Menger. -/
theorem IsMengerSet.union {X Y : Set E} (hX : IsMengerSet X) (hY : IsMengerSet Y) :
    IsMengerSet (X ∪ Y) := by
  rw [union_eq_iUnion]; exact IsMengerSet.iUnion fun b ↦ by cases b <;> assumption

/-- A countable union of Hurewicz subsets is Hurewicz. -/
theorem IsHurewiczSet.iUnion {ι : Type*} [Countable ι] {X : ι → Set E}
    (hX : ∀ i, IsHurewiczSet (X i)) : IsHurewiczSet (⋃ i, X i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [iUnion_of_empty]; exact isHurewiczSet_empty
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    rw [isHurewiczSet_iff_ambient]; intro 𝒰 h𝒰
    choose 𝒢 h𝒢_sub h𝒢_evt using fun k : ℕ ↦
      (isHurewiczSet_iff_ambient.mp (hX (g k))) 𝒰 fun n ↦
        ⟨(h𝒰 n).1, (subset_iUnion X (g k)).trans (h𝒰 n).2⟩
    refine ⟨fun n ↦ ⋃ k ∈ Finset.range (n + 1), 𝒢 k n,
      fun n ↦ ⟨iUnion₂_subset fun k _ ↦ (h𝒢_sub k n).1,
        (Finset.finite_toSet _).biUnion fun k _ ↦ (h𝒢_sub k n).2⟩, fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩; obtain ⟨k, rfl⟩ := hg i
    refine ((h𝒢_evt k x hxi).and (eventually_ge_atTop k)).mono fun n ⟨hxn, hkn⟩ ↦ ?_
    rcases mem_sUnion.mp hxn with ⟨U, hU, hxU⟩
    exact mem_sUnion.mpr ⟨U, mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hU, hxU⟩

/-- A binary union of Hurewicz subsets is Hurewicz. -/
theorem IsHurewiczSet.union {X Y : Set E} (hX : IsHurewiczSet X) (hY : IsHurewiczSet Y) :
    IsHurewiczSet (X ∪ Y) := by
  rw [union_eq_iUnion]; exact IsHurewiczSet.iUnion fun b ↦ by cases b <;> assumption

/-- Every $\sigma$-compact subset of a topological space is Hurewicz. -/
theorem isHurewiczSet_of_isSigmaCompact {X : Set E} (hX : IsSigmaCompact X) : IsHurewiczSet X :=
  let ⟨_, hK, hEq⟩ := hX; hEq ▸ IsHurewiczSet.iUnion fun n ↦ isHurewiczSet_of_isCompact (hK n)

/-- Every $\sigma$-compact subset of a topological space is Menger. -/
theorem isMengerSet_of_isSigmaCompact {X : Set E} (hX : IsSigmaCompact X) : IsMengerSet X :=
  (isHurewiczSet_of_isSigmaCompact hX).isMengerSet

private lemma pullback_openCover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → β} (hg : Continuous g) {𝒱 : Set (Set β)}
    (h𝒱 : (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = Set.univ) :
    (∀ W ∈ (fun V ↦ g ⁻¹' V) '' 𝒱, IsOpen W) ∧ ⋃₀ ((fun V ↦ g ⁻¹' V) '' 𝒱) = Set.univ :=
  ⟨by rintro _ ⟨V, hV, rfl⟩; exact (h𝒱.1 V hV).preimage hg,
   eq_univ_iff_forall.mpr fun x ↦
     let ⟨V, hV, hgV⟩ := mem_sUnion.mp (h𝒱.2.symm ▸ mem_univ (g x))
     mem_sUnion.mpr ⟨g ⁻¹' V, ⟨V, hV, rfl⟩, hgV⟩⟩

private lemma lift_pullback_subcover {α β : Type*} {g : α → β} {𝒱 : Set (Set β)}
    {ℋ : Set (Set α)} (hℋ : ℋ ⊆ (fun V ↦ g ⁻¹' V) '' 𝒱 ∧ ℋ.Finite) :
    ∃ ℱ ⊆ 𝒱, ℱ.Finite ∧ ∀ x : α, x ∈ ⋃₀ ℋ → g x ∈ ⋃₀ ℱ := by
  classical
  choose liftV hlift_mem hlift_eq using fun W : ℋ ↦ hℋ.1 W.2; dsimp only at hlift_eq
  have : Finite ℋ := hℋ.2.to_subtype
  refine ⟨range liftV, by rintro _ ⟨W, rfl⟩; exact hlift_mem W, finite_range liftV, fun x hx ↦ ?_⟩
  rcases mem_sUnion.mp hx with ⟨W, hW, hxW⟩
  refine mem_sUnion.mpr ⟨liftV ⟨W, hW⟩, mem_range_self _, ?_⟩
  change x ∈ g ⁻¹' liftV ⟨W, hW⟩; rwa [hlift_eq ⟨W, hW⟩]

/-- Continuous surjections between subspaces preserve `IsMengerSet`. -/
theorem IsMengerSet.of_continuous_surjective {X : Set E} {Y : Set E'} {g : X → Y}
    (hg : Continuous g) (hsurj : Surjective g) (hX : IsMengerSet X) : IsMengerSet Y := by
  rw [isMengerSet_iff] at hX ⊢; intro 𝒱 h𝒱
  obtain ⟨ℋ, hℋ, hcov⟩ := hX _ fun n ↦ pullback_openCover hg (h𝒱 n)
  choose ℱ hℱ_sub hℱ_fin hℱ_mem using fun n ↦ lift_pullback_subcover (hℋ n)
  refine ⟨ℱ, fun n ↦ ⟨hℱ_sub n, hℱ_fin n⟩, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  rcases mem_iUnion.mp (hcov.symm ▸ mem_univ x) with ⟨n, hxn⟩
  exact mem_iUnion.mpr ⟨n, hℱ_mem n x hxn⟩

/-- Continuous surjections between subspaces preserve `IsHurewiczSet`. -/
theorem IsHurewiczSet.of_continuous_surjective {X : Set E} {Y : Set E'} {g : X → Y}
    (hg : Continuous g) (hsurj : Surjective g) (hX : IsHurewiczSet X) : IsHurewiczSet Y := by
  rw [isHurewiczSet_iff] at hX ⊢; intro 𝒱 h𝒱
  obtain ⟨ℋ, hℋ, hevt⟩ := hX _ fun n ↦ pullback_openCover hg (h𝒱 n)
  choose ℱ hℱ_sub hℱ_fin hℱ_mem using fun n ↦ lift_pullback_subcover (hℋ n)
  refine ⟨ℱ, fun n ↦ ⟨hℱ_sub n, hℱ_fin n⟩, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y; exact (hevt x).mono fun n hxn ↦ hℱ_mem n x hxn

/-- Continuous surjections between subspaces preserve `IsS1GammaO`. -/
theorem IsS1GammaO.of_continuous_surjective {X : Set E} {Y : Set E'} {g : X → Y}
    (hg : Continuous g) (hsurj : Surjective g) (hX : IsS1GammaO X) : IsS1GammaO Y := by
  classical
  rw [isS1GammaO_iff] at hX ⊢; intro 𝒱 h𝒱
  let φ : Set Y → Set X := fun V ↦ g ⁻¹' V
  have hgam : ∀ n, φ '' 𝒱 n ∈ Topology.gammaOpenCovers X := fun n ↦ by
    obtain ⟨hopen, hgam_n⟩ := Topology.mem_gammaOpenCovers_iff.mp (h𝒱 n)
    obtain ⟨hprop, hinf, hfin⟩ := Topology.isGammaCover_iff.mp hgam_n
    obtain ⟨hcov_n, huniv_n⟩ := Topology.isProperCover_iff.mp hprop
    refine Topology.mem_gammaOpenCovers_iff.mpr ⟨(pullback_openCover hg ⟨hopen, hcov_n⟩).1,
      Topology.isGammaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr
        ⟨(pullback_openCover hg ⟨hopen, hcov_n⟩).2, ?_⟩,
        hinf.image (preimage_injective.mpr hsurj).injOn, fun x ↦ ?_⟩⟩
    · rintro ⟨V, hV, hEq⟩
      refine huniv_n (eq_univ_iff_forall.mpr (fun y ↦ ?_) ▸ hV)
      obtain ⟨x, rfl⟩ := hsurj y; exact show x ∈ φ V from hEq ▸ mem_univ x
    · refine ((hfin (g x)).image φ).subset ?_
      rintro _ ⟨⟨V, hV, rfl⟩, hxV⟩; exact ⟨V, ⟨hV, hxV⟩, rfl⟩
  obtain ⟨W, hW_mem, hW_cov⟩ := hX (fun n ↦ φ '' 𝒱 n) hgam
  choose V hV_mem hV_eq using hW_mem
  refine ⟨V, hV_mem, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  rcases mem_iUnion.mp (hW_cov.symm ▸ mem_univ x) with ⟨n, hxn⟩
  exact mem_iUnion.mpr ⟨n, show x ∈ φ (V n) by rwa [hV_eq n]⟩

private lemma of_continuousOn_surjective {X : Set E} {f : E → E'} :
    ContinuousOn f X →
      ∃ g : X → (f '' X), Continuous g ∧ Surjective g := fun hf ↦
  ⟨fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩,
   Continuous.subtype_mk (hf.comp_continuous continuous_subtype_val fun x ↦ x.2) _,
   fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Continuous range of a Menger subspace is Menger. -/
theorem IsMengerSet.range_of_continuous {X : Set E} {f : X → E'} (hf : Continuous f)
    (hX : IsMengerSet X) : IsMengerSet (range f) :=
  hX.of_continuous_surjective hf.rangeFactorization fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- Continuous range of a Hurewicz subspace is Hurewicz. -/
theorem IsHurewiczSet.range_of_continuous {X : Set E} {f : X → E'} (hf : Continuous f)
    (hX : IsHurewiczSet X) : IsHurewiczSet (range f) :=
  hX.of_continuous_surjective hf.rangeFactorization fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- Continuous range of an $\mathsf{S}_1(\Gamma, \mathcal{O})$ subspace satisfies
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem IsS1GammaO.range_of_continuous {X : Set E} {f : X → E'} (hf : Continuous f)
    (hX : IsS1GammaO X) : IsS1GammaO (range f) :=
  hX.of_continuous_surjective hf.rangeFactorization fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩

/-- Continuous image of a Menger set under a map continuous on it is Menger. -/
theorem IsMengerSet.image_of_continuousOn {X : Set E} {f : E → E'} (hf : ContinuousOn f X)
    (hX : IsMengerSet X) : IsMengerSet (f '' X) :=
  let ⟨_, hg, hs⟩ := of_continuousOn_surjective hf; hX.of_continuous_surjective hg hs

/-- Continuous image of a Hurewicz set under a map continuous on it is Hurewicz. -/
theorem IsHurewiczSet.image_of_continuousOn {X : Set E} {f : E → E'} (hf : ContinuousOn f X)
    (hX : IsHurewiczSet X) : IsHurewiczSet (f '' X) :=
  let ⟨_, hg, hs⟩ := of_continuousOn_surjective hf; hX.of_continuous_surjective hg hs

/-- Continuous image of an $\mathsf{S}_1(\Gamma, \mathcal{O})$ set under a map continuous on it
satisfies $\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem IsS1GammaO.image_of_continuousOn {X : Set E} {f : E → E'} (hf : ContinuousOn f X)
    (hX : IsS1GammaO X) : IsS1GammaO (f '' X) :=
  let ⟨_, hg, hs⟩ := of_continuousOn_surjective hf; hX.of_continuous_surjective hg hs

/-- Subspace homeomorphisms preserve and reflect `IsMengerSet`. -/
theorem isMengerSet_of_homeomorph {X : Set E} {Y : Set E'} (e : X ≃ₜ Y) :
    IsMengerSet X ↔ IsMengerSet Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
   fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Subspace homeomorphisms preserve and reflect `IsHurewiczSet`. -/
theorem isHurewiczSet_of_homeomorph {X : Set E} {Y : Set E'} (e : X ≃ₜ Y) :
    IsHurewiczSet X ↔ IsHurewiczSet Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
   fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Subspace homeomorphisms preserve and reflect `IsS1GammaO`. -/
theorem isS1GammaO_of_homeomorph {X : Set E} {Y : Set E'} (e : X ≃ₜ Y) :
    IsS1GammaO X ↔ IsS1GammaO Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
   fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Ambient homeomorphisms preserve and reflect `IsMengerSet` under direct image. -/
theorem isMengerSet_image_homeomorph_iff (e : E ≃ₜ E') {X : Set E} :
    IsMengerSet (e '' X) ↔ IsMengerSet X :=
  ⟨fun h ↦ (by ext z; simp : e.symm '' (e '' X) = X) ▸
      h.image_of_continuousOn e.symm.continuous.continuousOn,
   fun h ↦ h.image_of_continuousOn e.continuous.continuousOn⟩

/-- Ambient homeomorphisms preserve and reflect `IsHurewiczSet` under direct image. -/
theorem isHurewiczSet_image_homeomorph_iff (e : E ≃ₜ E') {X : Set E} :
    IsHurewiczSet (e '' X) ↔ IsHurewiczSet X :=
  ⟨fun h ↦ (by ext z; simp : e.symm '' (e '' X) = X) ▸
      h.image_of_continuousOn e.symm.continuous.continuousOn,
   fun h ↦ h.image_of_continuousOn e.continuous.continuousOn⟩

/-- Ambient homeomorphisms preserve and reflect `IsS1GammaO` under direct image. -/
theorem isS1GammaO_image_homeomorph_iff (e : E ≃ₜ E') {X : Set E} :
    IsS1GammaO (e '' X) ↔ IsS1GammaO X :=
  ⟨fun h ↦ (by ext z; simp : e.symm '' (e '' X) = X) ▸
      h.image_of_continuousOn e.symm.continuous.continuousOn,
   fun h ↦ h.image_of_continuousOn e.continuous.continuousOn⟩

private lemma insert_compl_ambient_cover {X C : Set E} (hC : IsClosed C) {𝒰 : Set (Set E)}
    (h𝒰 : (∀ U ∈ 𝒰, IsOpen U) ∧ X ∩ C ⊆ ⋃₀ 𝒰) :
    (∀ U ∈ insert Cᶜ 𝒰, IsOpen U) ∧ X ⊆ ⋃₀ insert Cᶜ 𝒰 :=
  ⟨fun U hU ↦ (mem_insert_iff.mp hU).elim (fun hEq ↦ hEq ▸ hC.isOpen_compl) (h𝒰.1 U),
   fun x hx ↦ by
     by_cases hxC : x ∈ C
     · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (h𝒰.2 ⟨hx, hxC⟩)
       exact mem_sUnion.mpr ⟨U, mem_insert_of_mem _ hU, hxU⟩
     · exact mem_sUnion.mpr ⟨Cᶜ, mem_insert _ _, hxC⟩⟩

/-- Intersecting a Menger set with a closed subset yields a Menger set. -/
theorem IsMengerSet.inter_isClosed {X C : Set E} (hX : IsMengerSet X) (hC : IsClosed C) :
    IsMengerSet (X ∩ C) := by
  rw [isMengerSet_iff_ambient] at hX ⊢; intro 𝒰 h𝒰
  obtain ⟨𝒢, h𝒢, hcov⟩ := hX (fun n ↦ insert Cᶜ (𝒰 n)) fun n ↦
    insert_compl_ambient_cover hC (h𝒰 n)
  refine ⟨fun n ↦ 𝒢 n \ {Cᶜ}, fun n ↦ ⟨fun U hU ↦
    (mem_insert_iff.mp ((h𝒢 n).1 hU.1)).resolve_left hU.2, (h𝒢 n).2.subset sdiff_subset⟩,
    fun x ⟨hxX, hxC⟩ ↦ ?_⟩
  rcases mem_iUnion.mp (hcov hxX) with ⟨n, hxn⟩
  rcases mem_sUnion.mp hxn with ⟨U, hU, hxU⟩
  exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨U, ⟨hU, fun hEq ↦ by subst hEq; exact hxU hxC⟩, hxU⟩⟩

/-- Intersecting a Hurewicz set with a closed subset yields a Hurewicz set. -/
theorem IsHurewiczSet.inter_isClosed {X C : Set E} (hX : IsHurewiczSet X) (hC : IsClosed C) :
    IsHurewiczSet (X ∩ C) := by
  rw [isHurewiczSet_iff_ambient] at hX ⊢; intro 𝒰 h𝒰
  obtain ⟨𝒢, h𝒢, hevt⟩ := hX (fun n ↦ insert Cᶜ (𝒰 n)) fun n ↦
    insert_compl_ambient_cover hC (h𝒰 n)
  refine ⟨fun n ↦ 𝒢 n \ {Cᶜ}, fun n ↦ ⟨fun U hU ↦
    (mem_insert_iff.mp ((h𝒢 n).1 hU.1)).resolve_left hU.2, (h𝒢 n).2.subset sdiff_subset⟩,
    fun x ⟨hxX, hxC⟩ ↦ (hevt x hxX).mono fun n hxn ↦ ?_⟩
  rcases mem_sUnion.mp hxn with ⟨U, hU, hxU⟩
  exact mem_sUnion.mpr ⟨U, ⟨hU, fun hEq ↦ by subst hEq; exact hxU hxC⟩, hxU⟩

/-- Intersecting an $\mathsf{S}_1(\Gamma, \mathcal{O})$ set with a closed subset preserves
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem IsS1GammaO.inter_isClosed {X C : Set E} (hX : IsS1GammaO X) (hC : IsClosed C) :
    IsS1GammaO (X ∩ C) := by
  classical
  rw [isS1GammaO_iff] at hX ⊢; intro 𝒱 h𝒱
  let S : Set X := ((↑) : X → E) ⁻¹' C
  have hS_closed : IsClosed S := hC.preimage continuous_subtype_val
  choose ambO hamb_open hamb_eq using fun n (V : 𝒱 n) ↦
    isOpen_induced_iff.mp ((Topology.mem_gammaOpenCovers_iff.mp (h𝒱 n)).1 V.1 V.2)
  let lift : ∀ n, 𝒱 n → Set X := fun n V ↦ (((↑) : X → E) ⁻¹' ambO n V) ∪ Sᶜ
  have hlift_mem : ∀ (n : ℕ) (V : 𝒱 n) (y : ↑(X ∩ C)),
      (⟨y.1, y.2.1⟩ : X) ∈ lift n V ↔ y ∈ V.1 := fun n V y ↦ by
    have hnotSc : (⟨y.1, y.2.1⟩ : X) ∉ Sᶜ := fun h ↦ h y.2.2
    simp only [lift, mem_union, hnotSc, or_false]
    change y ∈ ((↑) : ↑(X ∩ C) → E) ⁻¹' ambO n V ↔ y ∈ V.1; rw [hamb_eq n V]
  have hlift_inj : ∀ n, Injective (lift n) := fun n V₁ V₂ hEq ↦ Subtype.ext <| Set.ext fun y ↦ by
    rw [← hlift_mem n V₁ y, ← hlift_mem n V₂ y, hEq]
  have hgam : ∀ n, range (lift n) ∈ Topology.gammaOpenCovers X := fun n ↦ by
    obtain ⟨_, hgam_n⟩ := Topology.mem_gammaOpenCovers_iff.mp (h𝒱 n)
    obtain ⟨hprop, hinf, hfin⟩ := Topology.isGammaCover_iff.mp hgam_n
    obtain ⟨_, huniv_n⟩ := Topology.isProperCover_iff.mp hprop
    have : Infinite (𝒱 n) := hinf.to_subtype
    refine Topology.mem_gammaOpenCovers_iff.mpr
      ⟨by rintro _ ⟨V, rfl⟩
          exact ((hamb_open n V).preimage continuous_subtype_val).union hS_closed.isOpen_compl,
       Topology.isGammaCover_iff_isUnrestrictedGammaCover.mpr
         ⟨Topology.isUnrestrictedGammaCover_iff.mpr
           ⟨infinite_range_of_injective (hlift_inj n), fun x ↦ ?_⟩, ?_⟩⟩
    · by_cases hxC : x.1 ∈ C
      · let y : ↑(X ∩ C) := ⟨x.1, x.2, hxC⟩
        have hfin_sub : {V : 𝒱 n | y ∉ V.1}.Finite :=
          ((hfin y).preimage Subtype.val_injective.injOn).subset fun V hV ↦ ⟨V.2, hV⟩
        refine (hfin_sub.image (lift n)).subset ?_
        rintro _ ⟨⟨V, rfl⟩, hxW⟩; exact ⟨V, fun hyV ↦ hxW ((hlift_mem n V y).mpr hyV), rfl⟩
      · refine finite_empty.subset ?_; rintro _ ⟨⟨V, rfl⟩, hxW⟩; exact hxW (Or.inr hxC)
    · rintro ⟨V, hEq⟩
      exact huniv_n (eq_univ_iff_forall.mpr
        (fun y ↦ (hlift_mem n V y).mp (hEq ▸ mem_univ _)) ▸ V.2)
  obtain ⟨W, hW_mem, hW_cov⟩ := hX (fun n ↦ range (lift n)) hgam
  choose V hV_eq using hW_mem
  refine ⟨fun n ↦ (V n).1, fun n ↦ (V n).2, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  rcases mem_iUnion.mp (hW_cov.symm ▸ mem_univ (⟨y.1, y.2.1⟩ : X)) with ⟨n, hyn⟩
  rw [← hV_eq n, hlift_mem n (V n) y] at hyn; exact mem_iUnion.mpr ⟨n, hyn⟩

private lemma eq_inter_isClosed_of_preimage {X Y : Set E} (hYX : Y ⊆ X)
    (hclosed : IsClosed (((↑) : X → E) ⁻¹' Y)) : ∃ C : Set E, IsClosed C ∧ Y = X ∩ C := by
  obtain ⟨C, hC, hEq⟩ := isClosed_induced_iff.mp hclosed
  refine ⟨C, hC, Subset.antisymm (fun y hy ↦ ⟨hYX hy, ?_⟩) (fun y ⟨hyX, hyC⟩ ↦ ?_)⟩
  · change (⟨y, hYX hy⟩ : X) ∈ ((↑) : X → E) ⁻¹' C; rw [hEq]; exact hy
  · change (⟨y, hyX⟩ : X) ∈ ((↑) : X → E) ⁻¹' Y; rw [← hEq]; exact hyC

private lemma eq_iUnion_inter_isClosed_of_isFsigma {X Y : Set E} (hYX : Y ⊆ X)
    (hF : IsFsigma (((↑) : X → E) ⁻¹' Y)) :
    ∃ K : ℕ → Set E, (∀ n, IsClosed (K n)) ∧ Y = ⋃ n, X ∩ K n := by
  obtain ⟨C, hC, hEq⟩ := isFsigma_iff.mp hF
  choose K hK_closed hK_eq using fun n ↦ isClosed_induced_iff.mp (hC n)
  refine ⟨K, hK_closed, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · rcases mem_iUnion.mp (show (⟨y, hYX hy⟩ : X) ∈ ⋃ n, C n from hEq ▸ hy) with ⟨n, hyn⟩
    rw [← hK_eq n] at hyn; exact mem_iUnion.mpr ⟨n, hYX hy, hyn⟩
  · rcases mem_iUnion.mp hy with ⟨n, hyX, hyK⟩
    have hmem : (⟨y, hyX⟩ : X) ∈ C n := by rw [← hK_eq n]; exact hyK
    exact show (⟨y, hyX⟩ : X) ∈ ((↑) : X → E) ⁻¹' Y from hEq.symm ▸ mem_iUnion.mpr ⟨n, hmem⟩

/-- Every relatively closed subset of a Menger set is Menger. -/
theorem IsMengerSet.of_isClosed_subset {X Y : Set E} (hYX : Y ⊆ X)
    (hclosed : IsClosed (((↑) : X → E) ⁻¹' Y)) (hX : IsMengerSet X) : IsMengerSet Y := by
  obtain ⟨C, hC, rfl⟩ := eq_inter_isClosed_of_preimage hYX hclosed; exact hX.inter_isClosed hC

/-- Every relatively closed subset of a Hurewicz set is Hurewicz. -/
theorem IsHurewiczSet.of_isClosed_subset {X Y : Set E} (hYX : Y ⊆ X)
    (hclosed : IsClosed (((↑) : X → E) ⁻¹' Y)) (hX : IsHurewiczSet X) : IsHurewiczSet Y := by
  obtain ⟨C, hC, rfl⟩ := eq_inter_isClosed_of_preimage hYX hclosed; exact hX.inter_isClosed hC

/-- Every relative $F_\sigma$-subset of a Menger set is Menger. -/
theorem IsMengerSet.of_isFsigma_subset {X Y : Set E} (hYX : Y ⊆ X)
    (hF : IsFsigma (((↑) : X → E) ⁻¹' Y)) (hX : IsMengerSet X) : IsMengerSet Y := by
  obtain ⟨K, hK, rfl⟩ := eq_iUnion_inter_isClosed_of_isFsigma hYX hF
  exact IsMengerSet.iUnion fun n ↦ hX.inter_isClosed (hK n)

/-- Every relative $F_\sigma$-subset of a Hurewicz set is Hurewicz. -/
theorem IsHurewiczSet.of_isFsigma_subset {X Y : Set E} (hYX : Y ⊆ X)
    (hF : IsFsigma (((↑) : X → E) ⁻¹' Y)) (hX : IsHurewiczSet X) : IsHurewiczSet Y := by
  obtain ⟨K, hK, rfl⟩ := eq_iUnion_inter_isClosed_of_isFsigma hYX hF
  exact IsHurewiczSet.iUnion fun n ↦ hX.inter_isClosed (hK n)

end Permanence

/-! ### 2. Just--Miller--Scheepers--Szeptycki $G_\delta$/$F_\sigma$ characterization -/

/-- A subset $X$ of a compact Hausdorff space $K$ is Hurewicz if and only if every $G_\delta$-set
$G \subseteq K$ containing $X$ admits an $F_\sigma$-set $F \subseteq K$ with
$X \subseteq F \subseteq G$. -/
theorem isHurewiczSet_iff_forall_isGδ_exists_isFsigma {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {X : Set K} :
    IsHurewiczSet X ↔ ∀ G : Set K, IsGδ G → X ⊆ G → ∃ F : Set K, IsFsigma F ∧ X ⊆ F ∧ F ⊆ G := by
  rw [isHurewiczSet_iff_ambient]
  refine ⟨fun hX G hG hXG ↦ ?_, fun hsep 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨O, hO_open, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
    let O' : ℕ → Set K := fun n ↦ ⋂ k ∈ Finset.range (n + 1), O k
    have hO'_open : ∀ n, IsOpen (O' n) := fun n ↦
      (Finset.finite_toSet _).isOpen_biInter fun k _ ↦ hO_open k
    have hXO' : ∀ n, X ⊆ O' n := fun n x hx ↦ mem_biInter fun k _ ↦ mem_iInter.mp (hXG hx) k
    have hO'_sub : ∀ {k n : ℕ}, k ≤ n → O' n ⊆ O k := fun hkn ↦
      biInter_subset_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    obtain ⟨ℱ, hℱ, hevt⟩ := hX (fun n ↦ {U : Set K | IsOpen U ∧ closure U ⊆ O' n}) fun n ↦
      ⟨fun _ hU ↦ hU.1, fun x hx ↦ by
        obtain ⟨U, hUo, hxU, hcl⟩ := isCompact_singleton.exists_isOpen_closure_subset
          ((hO'_open n).mem_nhdsSet.mpr (singleton_subset_iff.mpr (hXO' n hx)))
        exact mem_sUnion.mpr ⟨U, ⟨hUo, hcl⟩, hxU rfl⟩⟩
    let C : ℕ → Set K := fun m ↦ ⋂ n : {n : ℕ // m ≤ n}, ⋃ U ∈ ℱ n.1, closure U
    refine ⟨⋃ m, C m, isFsigma_iff.mpr ⟨C, fun m ↦ isClosed_iInter fun n ↦
      (hℱ n.1).2.isClosed_biUnion fun _ _ ↦ isClosed_closure, rfl⟩, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨m, hm⟩ := eventually_atTop.mp (hevt x hx)
      refine mem_iUnion.mpr ⟨m, mem_iInter.mpr fun ⟨n, hmn⟩ ↦ ?_⟩
      rcases mem_sUnion.mp (hm n hmn) with ⟨U, hU, hxU⟩; exact mem_biUnion hU (subset_closure hxU)
    · refine iUnion_subset fun m x hx ↦ mem_iInter.mpr fun k ↦ ?_
      rcases mem_iUnion₂.mp (mem_iInter.mp hx ⟨max m k, le_max_left m k⟩) with ⟨U, hU, hxcl⟩
      exact hO'_sub (le_max_right m k) (((hℱ (max m k)).1 hU).2 hxcl)
  · obtain ⟨F, hF_fsig, hXF, hFG⟩ := hsep (⋂ n, ⋃₀ (𝒰 n))
      (IsGδ.iInter_of_isOpen fun n ↦ isOpen_sUnion (h𝒰 n).1) (subset_iInter fun n ↦ (h𝒰 n).2)
    obtain ⟨C, hC_closed, rfl⟩ := isFsigma_iff.mp hF_fsig
    let D : ℕ → Set K := fun n ↦ ⋃ m ∈ Finset.range (n + 1), C m
    have hex : ∀ n : ℕ, ∃ t ⊆ 𝒰 n, t.Finite ∧ D n ⊆ ⋃₀ t := fun n ↦ by
      have hD_comp : IsCompact (D n) :=
        ((Finset.finite_toSet _).isClosed_biUnion fun m _ ↦ hC_closed m).isCompact
      have hsub : D n ⊆ ⋃ U ∈ 𝒰 n, U := by
        rw [← sUnion_eq_biUnion]
        exact (iUnion₂_subset fun m _ ↦ subset_iUnion C m).trans (hFG.trans (iInter_subset _ n))
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
        hD_comp.elim_finite_subcover_image (fun U hU ↦ (h𝒰 n).1 U hU) hsub
      exact ⟨t, ht_sub, ht_fin, by rwa [sUnion_eq_biUnion]⟩
    choose ℱ hℱ_sub hℱ_fin hℱ_cov using hex
    refine ⟨ℱ, fun n ↦ ⟨hℱ_sub n, hℱ_fin n⟩, fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp (hXF hx) with ⟨m, hxm⟩
    exact eventually_atTop.mpr ⟨m, fun n hmn ↦
      hℱ_cov n (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hxm)⟩

/-! ### 3. Recław's Baire-space characterizations and critical cardinalities -/

section Reclaw

private lemma exists_nat_bound_of_finite_sub_range {α : Type*} {F : ℕ → Set α} {ℱ : Set (Set α)}
    (hsub : ℱ ⊆ range F) (hfin : ℱ.Finite) (hmono : Monotone F) :
    ∃ K : ℕ, ⋃₀ ℱ ⊆ F K := by
  classical
  choose idx hidx using fun U : ℱ ↦ hsub U.2
  have : Finite ℱ := hfin.to_subtype
  obtain ⟨K, hK⟩ := (finite_range idx).bddAbove
  refine ⟨K, fun x hx ↦ ?_⟩
  rcases mem_sUnion.mp hx with ⟨U, hU, hxU⟩
  have hxF : x ∈ F (idx ⟨U, hU⟩) := by rwa [hidx ⟨U, hU⟩]
  exact hmono (hK (mem_range_self ⟨U, hU⟩)) hxF

/-- Every continuous image of a Hurewicz set into Baire space `ℕ → ℕ` is eventually bounded. -/
theorem IsHurewiczSet.isEventuallyBoundedSeq_range {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsHurewiczSet X) {f : X → (ℕ → ℕ)} (hf : Continuous f) :
    Topology.IsEventuallyBoundedSeq (range f) := by
  rw [isHurewiczSet_iff] at hX
  let F : ℕ → ℕ → Set X := fun n m ↦ {x : X | f x n ≤ m}
  obtain ⟨ℱ, hℱ, hevt⟩ := hX (fun n ↦ range (F n)) fun n ↦
    ⟨by rintro _ ⟨m, rfl⟩; exact (isOpen_discrete (Iic m)).preimage ((continuous_apply n).comp hf),
     eq_univ_iff_forall.mpr fun x ↦
       mem_sUnion.mpr ⟨F n (f x n), ⟨f x n, rfl⟩, (le_rfl : f x n ≤ f x n)⟩⟩
  choose g hg using fun n ↦ exists_nat_bound_of_finite_sub_range (hℱ n).1 (hℱ n).2
    fun _ _ hle _ hx ↦ hx.trans hle
  refine Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, ?_⟩
  rintro _ ⟨x, rfl⟩; exact (hevt x).mono fun n hxn ↦ hg n hxn

/-- Every continuous image of a Menger set into Baire space `ℕ → ℕ` is non-dominating. -/
theorem IsMengerSet.not_isDominatingSeq_range {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsMengerSet X) {f : X → (ℕ → ℕ)} (hf : Continuous f) :
    ¬ Topology.IsDominatingSeq (range f) := by
  rw [isMengerSet_iff] at hX
  have hshift : ∀ k : ℕ, ∃ b : ℕ → ℕ, ∀ x : X, ∃ j : ℕ, f x (k + j) ≤ b j := fun k ↦ by
    let F : ℕ → ℕ → Set X := fun j m ↦ {x : X | f x (k + j) ≤ m}
    obtain ⟨ℱ, hℱ, hcov⟩ := hX (fun j ↦ range (F j)) fun j ↦
      ⟨by rintro _ ⟨m, rfl⟩
          exact (isOpen_discrete (Iic m)).preimage ((continuous_apply (k + j)).comp hf),
       eq_univ_iff_forall.mpr fun x ↦
         mem_sUnion.mpr ⟨F j (f x (k + j)), ⟨f x (k + j), rfl⟩, (le_rfl : f x _ ≤ f x _)⟩⟩
    choose b hb using fun j ↦ exists_nat_bound_of_finite_sub_range (hℱ j).1 (hℱ j).2
      fun _ _ hle _ hx ↦ hx.trans hle
    refine ⟨b, fun x ↦ ?_⟩
    rcases mem_iUnion.mp (hcov.symm ▸ mem_univ x) with ⟨j, hxj⟩; exact ⟨j, hb j hxj⟩
  choose b hb using hshift
  let g : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup fun k ↦ b k (n - k)
  rw [Topology.not_isDominatingSeq_iff]; refine ⟨g, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [frequently_atTop]; intro k
  obtain ⟨j, hj⟩ := hb k x
  have hsup : b k ((k + j) - k) ≤ g (k + j) :=
    Finset.le_sup (f := fun r ↦ b r ((k + j) - r)) (Finset.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left] at hsup
  exact ⟨k + j, Nat.le_add_right k j, hj.trans hsup⟩

/-- Full Baire space `Set.univ : Set (ℕ → ℕ)` is not Menger. -/
theorem not_isMengerSet_univ_baire : ¬ IsMengerSet (Set.univ : Set (ℕ → ℕ)) := fun h ↦ by
  let U : Set (ℕ → ℕ) := Set.univ
  have hnd := h.not_isDominatingSeq_range (f := (Subtype.val : U → ℕ → ℕ)) continuous_subtype_val
  rw [Subtype.range_coe] at hnd; exact hnd Topology.isDominatingSeq_univ_nat

/-- Full Baire space `Set.univ : Set (ℕ → ℕ)` is not Hurewicz. -/
theorem not_isHurewiczSet_univ_baire : ¬ IsHurewiczSet (Set.univ : Set (ℕ → ℕ)) :=
  fun h ↦ not_isMengerSet_univ_baire h.isMengerSet

private lemma exists_continuous_baire_refinement {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [ZeroDimensionalSpace Y] [Nonempty Y]
    {𝒰 : ℕ → Set (Set Y)} (h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ (𝒰 n) = Set.univ) :
    ∃ (V : ℕ → ℕ → Set Y) (f : Y → (ℕ → ℕ)),
      (∀ n m, V n m ∈ 𝒰 n) ∧ Continuous f ∧ ∀ (y : Y) (n : ℕ), y ∈ V n (f y n) := by
  classical
  have hclop : ∀ (n : ℕ) (y : Y),
      ∃ U ∈ 𝒰 n, ∃ C : Set Y, IsClopen C ∧ y ∈ C ∧ C ⊆ U := fun n y ↦ by
    obtain ⟨U, hU, hyU⟩ := mem_sUnion.mp ((h𝒰 n).2.symm ▸ mem_univ y)
    obtain ⟨C, hC, hyC, hCU⟩ := exists_isClopen_mem_of_isOpen ((h𝒰 n).1 U hU) hyU
    exact ⟨U, hU, C, hC, hyC, hCU⟩
  choose U hU_mem C hC_clop hy_C hC_sub using hclop
  have hcnt : ∀ n : ℕ, ∃ k : ℕ → Y, (⋃ m, C n (k m)) = Set.univ := fun n ↦ by
    obtain ⟨k, hk⟩ := eq_open_union_nat (C n) fun y ↦ (hC_clop n y).2
    exact ⟨k, hk.trans (eq_univ_iff_forall.mpr fun y ↦ mem_iUnion.mpr ⟨y, hy_C n y⟩)⟩
  choose k hk_cov using hcnt
  let B : ℕ → ℕ → Set Y := fun n m ↦ C n (k n m)
  have hex_B : ∀ (n : ℕ) (y : Y), ∃ m : ℕ, y ∈ B n m := fun n y ↦
    mem_iUnion.mp (hk_cov n ▸ mem_univ y)
  let f : Y → (ℕ → ℕ) := fun y n ↦ Nat.find (hex_B n y)
  have hf_cont : Continuous f := by
    refine continuous_pi fun n ↦ continuous_def.mpr fun S _ ↦ ?_
    rw [show (fun y : Y ↦ f y n) ⁻¹' S = ⋃ m ∈ S, (fun y : Y ↦ f y n) ⁻¹' {m} by ext y; simp]
    refine isOpen_biUnion fun m _ ↦ ?_
    rw [preimage_find_eq_disjointed (B n) (hex_B n) m, disjointed_eq_inter_compl,
      show (⋂ j < m, (B n j)ᶜ) = ⋂ j ∈ Finset.range m, (B n j)ᶜ by ext y; simp]
    exact (hC_clop n (k n m)).2.inter
      ((Finset.finite_toSet _).isOpen_biInter fun j _ ↦ (hC_clop n (k n j)).1.isOpen_compl)
  exact ⟨fun n m ↦ U n (k n m), f, fun n m ↦ hU_mem n (k n m), hf_cont,
    fun y n ↦ hC_sub n (k n (f y n)) (Nat.find_spec (hex_B n y))⟩

/-- Recław's characterization of the Menger property on zero-dimensional second-countable spaces:
$X$ is Menger if and only if every continuous image of $X$ into Baire space `ℕ → ℕ` is
non-dominating. -/
theorem isMengerSet_iff_forall_continuous_baire_not_dominating {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [ZeroDimensionalSpace E] {X : Set E} :
    IsMengerSet X ↔ ∀ f : X → (ℕ → ℕ), Continuous f → ¬ Topology.IsDominatingSeq (range f) := by
  refine ⟨fun hX f hf ↦ hX.not_isDominatingSeq_range hf, fun hall ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact isMengerSet_empty
  · have : Nonempty X := hXne.to_subtype
    rw [isMengerSet_iff]; intro 𝒰 h𝒰
    obtain ⟨V, f, hV_mem, hf_cont, hy_V⟩ := exists_continuous_baire_refinement h𝒰
    obtain ⟨g, hg⟩ := Topology.not_isDominatingSeq_iff.mp (hall f hf_cont)
    refine ⟨fun n ↦ (Finset.Iic (g n) : Set ℕ).image (V n),
      fun n ↦ ⟨by rintro _ ⟨m, _, rfl⟩; exact hV_mem n m, (Finset.finite_toSet _).image (V n)⟩,
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hg (f x) (mem_range_self x)).exists
    exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr
      ⟨V n (f x n), ⟨f x n, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hn), rfl⟩, hy_V x n⟩⟩

/-- Recław's characterization of the Hurewicz property on zero-dimensional second-countable spaces:
$X$ is Hurewicz if and only if every continuous image of $X$ into Baire space `ℕ → ℕ` is
eventually bounded. -/
theorem isHurewiczSet_iff_forall_continuous_baire_eventuallyBounded {E : Type*}
    [TopologicalSpace E] [SecondCountableTopology E] [ZeroDimensionalSpace E] {X : Set E} :
    IsHurewiczSet X ↔
      ∀ f : X → (ℕ → ℕ), Continuous f → Topology.IsEventuallyBoundedSeq (range f) := by
  refine ⟨fun hX f hf ↦ hX.isEventuallyBoundedSeq_range hf, fun hall ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact isHurewiczSet_empty
  · have : Nonempty X := hXne.to_subtype
    rw [isHurewiczSet_iff]; intro 𝒰 h𝒰
    obtain ⟨V, f, hV_mem, hf_cont, hy_V⟩ := exists_continuous_baire_refinement h𝒰
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp (hall f hf_cont)
    refine ⟨fun n ↦ (Finset.Iic (g n) : Set ℕ).image (V n),
      fun n ↦ ⟨by rintro _ ⟨m, _, rfl⟩; exact hV_mem n m, (Finset.finite_toSet _).image (V n)⟩,
      fun x ↦ (hg (f x) (mem_range_self x)).mono fun n hn ↦ mem_sUnion.mpr
        ⟨V n (f x n), ⟨f x n, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hn), rfl⟩, hy_V x n⟩⟩

/-- Every subset of a zero-dimensional second-countable space of cardinality strictly less than
$\mathfrak{b}$ is Hurewicz. -/
theorem isHurewiczSet_of_card_lt_boundingNumber {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] [ZeroDimensionalSpace E] {X : Set E}
    (hcard : #X < Cardinal.boundingNumber) : IsHurewiczSet X := by
  rw [isHurewiczSet_iff_forall_continuous_baire_eventuallyBounded]; intro f _
  exact Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber
    (Cardinal.mk_range_le.trans_lt hcard)

/-- Critical-cardinality attainment for Hurewicz sets: there exists a non-Hurewicz subset of
`ℕ → ℕ` of cardinality $\mathfrak{b}$. -/
theorem exists_baire_not_isHurewiczSet_card_eq_boundingNumber :
    ∃ Y : Set (ℕ → ℕ), #Y = Cardinal.boundingNumber ∧ ¬ IsHurewiczSet Y := by
  obtain ⟨Y, hY_unb, hY_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
  refine ⟨Y, hY_card, fun hY ↦ hY_unb ?_⟩
  have hb := hY.isEventuallyBoundedSeq_range (f := (Subtype.val : Y → ℕ → ℕ)) continuous_subtype_val
  rwa [Subtype.range_coe] at hb

/-- Every subset of a zero-dimensional second-countable space of cardinality strictly less than
$\mathfrak{d}$ is Menger. -/
theorem isMengerSet_of_card_lt_dominatingNumber {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] [ZeroDimensionalSpace E] {X : Set E}
    (hcard : #X < dominatingNumber) : IsMengerSet X := by
  rw [isMengerSet_iff_forall_continuous_baire_not_dominating]; intro f _
  exact not_isDominatingSeq_of_card_lt_dominatingNumber (Cardinal.mk_range_le.trans_lt hcard)

/-- Critical-cardinality attainment for Menger sets: there exists a non-Menger subset of `ℕ → ℕ`
of cardinality $\mathfrak{d}$. -/
theorem exists_baire_not_isMengerSet_card_eq_dominatingNumber :
    ∃ Y : Set (ℕ → ℕ), #Y = dominatingNumber ∧ ¬ IsMengerSet Y := by
  obtain ⟨Y, hY_dom, hY_card⟩ := exists_isDominatingSeq_card_eq
  refine ⟨Y, hY_card, fun hY ↦ ?_⟩
  have hnd := hY.not_isDominatingSeq_range (f := (Subtype.val : Y → ℕ → ℕ)) continuous_subtype_val
  rw [Subtype.range_coe] at hnd; exact hnd hY_dom

end Reclaw

/-! ### 4. Properties of $\mathsf{S}_1(\Gamma, \mathcal{O})$ and introductory diagram chains -/

section S1GammaOAndDiagram

private lemma exists_monotone_fin_subcovers {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [Nonempty Y] {𝒰 : Set (Set Y)}
    (h𝒰 : (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ) :
    ∃ 𝒢 : ℕ → Set (Set Y), (∀ m, 𝒢 m ⊆ 𝒰 ∧ (𝒢 m).Finite) ∧
      ((∀ m, ⋃₀ (𝒢 m) ≠ Set.univ) → range (fun m ↦ ⋃₀ (𝒢 m)) ∈ Topology.gammaOpenCovers Y) := by
  obtain ⟨U₀, hU₀, _⟩ := mem_sUnion.mp (h𝒰.2.symm ▸ mem_univ (Classical.arbitrary Y))
  have : Nonempty 𝒰 := ⟨⟨U₀, hU₀⟩⟩
  obtain ⟨W, hW⟩ := eq_open_union_nat (fun U : 𝒰 ↦ U.1) fun U ↦ h𝒰.1 U.1 U.2
  have hW_cov : (⋃ j, (W j).1) = Set.univ := hW.trans (by rw [← sUnion_eq_iUnion, h𝒰.2])
  let 𝒢 : ℕ → Set (Set Y) := fun m ↦ (Finset.range (m + 1) : Set ℕ).image fun j ↦ (W j).1
  have h𝒢_sub : ∀ m, 𝒢 m ⊆ 𝒰 ∧ (𝒢 m).Finite := fun m ↦
    ⟨by rintro _ ⟨j, _, rfl⟩; exact (W j).2, (Finset.finite_toSet _).image _⟩
  refine ⟨𝒢, h𝒢_sub, fun hne ↦ Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
    Topology.isGammaCover_range_of_eventually_mem hne fun x ↦ ?_⟩⟩
  · rintro _ ⟨m, rfl⟩; exact isOpen_sUnion fun U hU ↦ h𝒰.1 U ((h𝒢_sub m).1 hU)
  · rcases mem_iUnion.mp (hW_cov ▸ mem_univ x) with ⟨j₀, hxj₀⟩
    exact eventually_atTop.mpr ⟨j₀, fun m hm ↦ mem_sUnion.mpr
      ⟨(W j₀).1, ⟨j₀, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩, hxj₀⟩⟩

/-- Every subset of a topological space of cardinality strictly less than $\mathfrak{d}$ satisfies
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem isS1GammaO_of_card_lt_dominatingNumber {E : Type} [TopologicalSpace E] {X : Set E}
    (hcard : #X < dominatingNumber) : IsS1GammaO X := by
  classical
  rw [isS1GammaO_iff]; intro 𝒰 h𝒰
  have hseq : ∀ n : ℕ, ∃ V : ℕ → Set X, range V ⊆ 𝒰 n ∧ ∀ x : X, ∀ᶠ m in atTop, x ∈ V m :=
    fun n ↦ let ⟨V, _, hsub, hevt⟩ :=
      (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2.exists_injective_seq_eventually_mem
      ⟨V, hsub, hevt⟩
  choose V hV_sub hV_evt using hseq
  choose b hb using fun (x : X) (n : ℕ) ↦ eventually_atTop.mp (hV_evt n x)
  obtain ⟨g, hg⟩ := Topology.not_isDominatingSeq_iff.mp
    (not_isDominatingSeq_of_card_lt_dominatingNumber (Cardinal.mk_range_le.trans_lt hcard))
  refine ⟨fun n ↦ V n (g n), fun n ↦ hV_sub n (mem_range_self (g n)),
    eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hg (b x) (mem_range_self x)).exists
  exact mem_iUnion.mpr ⟨n, hb x n (g n) hn⟩

/-- Every $\mathsf{S}_1(\Gamma, \mathcal{O})$ subset of a second-countable space is Menger. -/
theorem IsS1GammaO.isMengerSet {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    {X : Set E} (hX : IsS1GammaO X) : IsMengerSet X := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact isMengerSet_empty
  · have : Nonempty X := hXne.to_subtype
    rw [isS1GammaO_iff] at hX; rw [isMengerSet_iff]; intro 𝒰 h𝒰
    choose 𝒢 h𝒢_sub h𝒢_gam using fun n ↦ exists_monotone_fin_subcovers (h𝒰 n)
    by_cases hex : ∃ n m : ℕ, ⋃₀ (𝒢 n m) = Set.univ
    · rcases hex with ⟨n₀, m₀, huniv⟩
      refine ⟨fun n ↦ if n = n₀ then 𝒢 n₀ m₀ else ∅, fun n ↦ ?_,
        eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨n₀, by simp [huniv]⟩⟩
      dsimp only; split_ifs with hn
      · subst hn; exact h𝒢_sub n m₀
      · exact ⟨empty_subset _, finite_empty⟩
    · push Not at hex
      obtain ⟨U, hU_mem, hU_cov⟩ := hX _ fun n ↦ h𝒢_gam n (hex n)
      choose m hm_eq using hU_mem
      exact ⟨fun n ↦ 𝒢 n (m n), fun n ↦ h𝒢_sub n (m n), by simpa [hm_eq] using hU_cov⟩

/-- Critical-cardinality attainment for $\mathsf{S}_1(\Gamma, \mathcal{O})$: there exists a subset
of `ℕ → ℕ` of cardinality $\mathfrak{d}$ that does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem exists_baire_not_isS1GammaO_card_eq_dominatingNumber :
    ∃ Y : Set (ℕ → ℕ), #Y = dominatingNumber ∧ ¬ IsS1GammaO Y := by
  obtain ⟨Y, hcard, hnotM⟩ := exists_baire_not_isMengerSet_card_eq_dominatingNumber
  exact ⟨Y, hcard, fun hS ↦ hnotM hS.isMengerSet⟩

/-- Full Cantor space `Set.univ : Set (ℕ → Bool)` does not satisfy
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem not_isS1GammaO_univ_cantor : ¬ IsS1GammaO (Set.univ : Set (ℕ → Bool)) := by
  classical
  intro h; rw [isS1GammaO_iff] at h
  let Z : Set (ℕ → Bool) := Set.univ
  let evalAt : ℕ → Z → Bool := fun k x ↦ x.1 k
  have heval_cont : ∀ k, Continuous (evalAt k) := fun k ↦
    (continuous_apply k).comp continuous_subtype_val
  let A : ℕ → ℕ → Set Z := fun n m ↦
    {x : Z | (∀ j < m, evalAt (Nat.pair n j) x = false) ∧ evalAt (Nat.pair n m) x = true}
  let U : ℕ → ℕ → Set Z := fun n m ↦ (A n m)ᶜ
  have hA_closed : ∀ n m, IsClosed (A n m) := fun n m ↦ by
    rw [show A n m = (⋂ j ∈ Finset.range m, evalAt (Nat.pair n j) ⁻¹' {false}) ∩
        evalAt (Nat.pair n m) ⁻¹' {true} by ext x; simp [A]]
    exact (isClosed_biInter fun j _ ↦ isClosed_singleton.preimage (heval_cont _)).inter
      (isClosed_singleton.preimage (heval_cont _))
  have hU_univ : ∀ n m, U n m ≠ Set.univ := fun n m hEq ↦ by
    let x₀ : Z := ⟨fun k ↦ decide (k = Nat.pair n m), trivial⟩
    have hx₀ : x₀ ∈ A n m := ⟨fun j hj ↦ decide_eq_false fun hk ↦ by
      have := Nat.pair_eq_pair.mp hk; omega, decide_eq_true rfl⟩
    exact (show x₀ ∈ U n m from hEq ▸ mem_univ x₀) hx₀
  have hA_disj : ∀ n {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ x : Z, ¬ (x ∈ A n m₁ ∧ x ∈ A n m₂) := by
    intro n m₁ m₂ hne x ⟨h₁, h₂⟩
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact Bool.false_ne_true ((h₂.1 m₁ hlt).symm.trans h₁.2)
    · exact hne rfl
    · exact Bool.false_ne_true ((h₁.1 m₂ hgt).symm.trans h₂.2)
  have hgam : ∀ n, range (U n) ∈ Topology.gammaOpenCovers Z := fun n ↦ by
    refine Topology.mem_gammaOpenCovers_iff.mpr
      ⟨by rintro _ ⟨m, rfl⟩; exact (hA_closed n m).isOpen_compl,
       Topology.isGammaCover_range_of_eventually_mem (hU_univ n) fun x ↦ ?_⟩
    by_cases hex : ∃ m, x ∈ A n m
    · rcases hex with ⟨m₀, hm₀⟩
      exact eventually_atTop.mpr ⟨m₀ + 1, fun m hm hxA ↦ hA_disj n (by omega) x ⟨hm₀, hxA⟩⟩
    · push Not at hex; exact Eventually.of_forall hex
  obtain ⟨W, hW_mem, hW_cov⟩ := h (fun n ↦ range (U n)) hgam
  choose μ hμ_eq using hW_mem
  let z : Z := ⟨fun k ↦ decide ((Nat.unpair k).2 = μ (Nat.unpair k).1), trivial⟩
  rcases mem_iUnion.mp (hW_cov.symm ▸ mem_univ z) with ⟨n, hzn⟩
  rw [← hμ_eq n] at hzn
  exact hzn ⟨fun j hj ↦ by simp [z, evalAt, Nat.unpair_pair, Nat.ne_of_lt hj],
    by simp [z, evalAt, Nat.unpair_pair]⟩

/-- No set admitting a continuous surjection onto Cantor space `ℕ → Bool` satisfies
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem not_isS1GammaO_of_continuous_surjective_cantor {E : Type*} [TopologicalSpace E]
    {X : Set E} {f : X → (ℕ → Bool)} (hf : Continuous f) (hsurj : Surjective f) :
    ¬ IsS1GammaO X :=
  fun hX ↦ not_isS1GammaO_univ_cantor (hsurj.range_eq ▸ hX.range_of_continuous hf)

/-- No set admitting a `ContinuousOn` map onto Cantor space `ℕ → Bool` satisfies
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem not_isS1GammaO_of_continuousOn_surjective_cantor {E : Type*} [TopologicalSpace E]
    {X : Set E} {f : E → (ℕ → Bool)} (hf : ContinuousOn f X) (hsurj : f '' X = Set.univ) :
    ¬ IsS1GammaO X := fun hX ↦ not_isS1GammaO_univ_cantor (hsurj ▸ hX.image_of_continuousOn hf)

/-- Every $\mathsf{S}_1(\Gamma, \mathcal{O})$ subset of a complete metric space is totally
imperfect. -/
theorem IsS1GammaO.isTotallyImperfect {E : Type*} [MetricSpace E] [CompleteSpace E] {X : Set E}
    (hX : IsS1GammaO X) : Descriptive.IsTotallyImperfect X := by
  rw [Descriptive.isTotallyImperfect_iff]; intro P hP hne hPX
  obtain ⟨f, hrange, hcont, hinj⟩ := hP.exists_nat_bool_injection hne
  have hce : Topology.IsClosedEmbedding f := hcont.isClosedEmbedding hinj
  have hXK : X ∩ range f = range f := inter_eq_self_of_subset_right (hrange.trans hPX)
  have hSK : IsS1GammaO (range f) := hXK ▸ hX.inter_isClosed hce.isClosed_range
  let e : (ℕ → Bool) ≃ₜ range f := hce.isEmbedding.toHomeomorph
  exact not_isS1GammaO_of_continuous_surjective_cantor e.symm.continuous e.symm.surjective hSK

private lemma perfectSpace_of_perfect {E : Type*} [TopologicalSpace E] {P : Set E}
    (hP : Perfect P) : PerfectSpace P := by
  refine perfectSpace_iff_forall_not_isolated.mpr fun ⟨x, hx⟩ ↦ neBot_iff.mpr fun hbot ↦ ?_
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
    ((isOpen_singleton_iff_punctured_nhds (⟨x, hx⟩ : P)).mpr hbot)
  have hxU : x ∈ U := by change (⟨x, hx⟩ : P) ∈ ((↑) : P → E) ⁻¹' U; rw [hUeq]; rfl
  obtain ⟨y, ⟨hyU, hyP⟩, hyx⟩ := preperfect_iff_nhds.mp hP.acc x hx U (hU.mem_nhds hxU)
  have hmem : (⟨y, hyP⟩ : P) ∈ ({⟨x, hx⟩} : Set P) := by rw [← hUeq]; exact hyU
  exact hyx (Subtype.ext_iff.mp (mem_singleton_iff.mp hmem))

/-- Just--Miller--Scheepers--Szeptycki theorem: every totally imperfect Hurewicz subset of a
second-countable metric space is perfectly meager. -/
theorem IsHurewiczSet.isPerfectlyMeager_of_isTotallyImperfect {E : Type*}
    [MetricSpace E] [SecondCountableTopology E] {X : Set E}
    (hH : IsHurewiczSet X) (hTI : Descriptive.IsTotallyImperfect X) : IsPerfectlyMeager X := by
  classical
  rw [isPerfectlyMeager_iff]; intro P hPne hP
  have : PerfectSpace P := perfectSpace_of_perfect hP; have : Nonempty P := hPne.to_subtype
  let Y : Set P := ((↑) : P → E) ⁻¹' X
  have hTI_Y : Descriptive.IsTotallyImperfect Y := by
    rw [Descriptive.isTotallyImperfect_iff]; intro Q hQ hQne hQY
    refine hTI (((↑) : P → E) '' Q)
      ⟨hP.closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hQ.closed,
       preperfect_iff_nhds.mpr ?_⟩ (hQne.image _) ?_
    · rintro _ ⟨p, hpQ, rfl⟩ U hU
      obtain ⟨q, ⟨hqU, hqQ⟩, hqp⟩ := preperfect_iff_nhds.mp hQ.acc p hpQ (((↑) : P → E) ⁻¹' U)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
      exact ⟨q.1, ⟨hqU, mem_image_of_mem _ hqQ⟩, Subtype.val_injective.ne hqp⟩
    · rintro _ ⟨p, hpQ, rfl⟩; exact hQY hpQ
  have hdense_Yc : Dense Yᶜ := hTI_Y.dense_compl
  have : Nonempty (↑(Yᶜ)) := hdense_Yc.nonempty.to_subtype
  obtain ⟨s, hs_cnt, hs_dense⟩ := exists_countable_dense (↑(Yᶜ))
  obtain ⟨d, hd_eq⟩ := hs_cnt.exists_eq_range hs_dense.nonempty
  let a : ℕ → P := fun n ↦ (d n).1
  have ha_dense : Dense (range a) := dense_iff_inter_open.mpr fun O hOo hOne ↦ by
    obtain ⟨p, hpO, hpYc⟩ := hdense_Yc.inter_open_nonempty O hOo hOne
    obtain ⟨z, hzO, hzs⟩ := hs_dense.inter_open_nonempty
      (((↑) : ↑(Yᶜ) → P) ⁻¹' O) (hOo.preimage continuous_subtype_val) ⟨⟨p, hpYc⟩, hpO⟩
    rcases hd_eq ▸ hzs with ⟨n, rfl⟩; exact ⟨a n, hzO, mem_range_self n⟩
  let e_YP : ↑(X ∩ P) ≃ₜ Y :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2.1⟩, invFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _ }
  have hHY : IsHurewiczSet Y := (isHurewiczSet_of_homeomorph e_YP).mp (hH.inter_isClosed hP.closed)
  let F : ℕ → ℕ → Set P := fun n k ↦ {p : P | ((k : ℝ) + 1)⁻¹ < dist p (a n)}
  obtain ⟨ℱ, hℱ, hevt⟩ := (isHurewiczSet_iff_ambient.mp hHY) (fun n ↦ range (F n)) fun n ↦
    ⟨by rintro _ ⟨k, rfl⟩; exact isOpen_lt continuous_const (continuous_id.dist continuous_const),
     fun p hpY ↦ by
       have hne : p ≠ a n := fun hEq ↦ (d n).2 (by change a n ∈ Y; rw [← hEq]; exact hpY)
       obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
       rw [one_div] at hk; exact mem_sUnion.mpr ⟨_, ⟨k, rfl⟩, hk⟩⟩
  choose K hK using fun n ↦ exists_nat_bound_of_finite_sub_range (hℱ n).1 (hℱ n).2
    fun (k₁ k₂ : ℕ) (hle : k₁ ≤ k₂) p (hp : ((k₁ : ℝ) + 1)⁻¹ < dist p (a n)) ↦
      (inv_anti₀ (by positivity : (0 : ℝ) < (k₁ : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hle 1)).trans_lt hp
  let C : ℕ → Set P := fun m ↦ {p : P | ∀ n ≥ m, ((K n : ℝ) + 1)⁻¹ ≤ dist p (a n)}
  have hC_nd : ∀ m, IsNowhereDense (C m) := fun m ↦ by
    have hC_closed : IsClosed (C m) := by
      rw [show C m = ⋂ n : {n : ℕ // m ≤ n}, {p : P | ((K n.1 : ℝ) + 1)⁻¹ ≤ dist p (a n.1)} by
        ext p; simp [C]]
      exact isClosed_iInter fun n ↦
        isClosed_le continuous_const (continuous_id.dist continuous_const)
    refine hC_closed.isNowhereDense_iff.mpr (eq_empty_iff_forall_notMem.mpr fun p₀ hp₀ ↦ ?_)
    let B : Set P := (Finset.range m : Set ℕ).image a
    have hB_fin : B.Finite := (Finset.finite_toSet _).image a
    have hV_ne : (interior (C m) \ B).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      have hint_fin : (interior (C m)).Finite := hB_fin.subset hempty
      have hsing_open : IsOpen ({p₀} : Set P) := by
        rw [show ({p₀} : Set P) = interior (C m) \ (interior (C m) \ {p₀}) by
          ext q; simp only [mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
          exact ⟨fun h ↦ ⟨h ▸ hp₀, fun _ ↦ h⟩, fun ⟨hq, h⟩ ↦ h hq⟩]
        exact isOpen_interior.sdiff (hint_fin.subset sdiff_subset).isClosed
      exact neBot_iff.mp (perfectSpace_iff_forall_not_isolated.mp ‹PerfectSpace P› p₀)
        ((isOpen_singleton_iff_punctured_nhds p₀).mp hsing_open)
    obtain ⟨_, ⟨hp_int, hp_notB⟩, ⟨n, rfl⟩⟩ :=
      ha_dense.inter_open_nonempty _ (isOpen_interior.sdiff hB_fin.isClosed) hV_ne
    have hmn : m ≤ n := by_contra fun hlt ↦
      hp_notB ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)), rfl⟩
    have hle : ((K n : ℝ) + 1)⁻¹ ≤ dist (a n) (a n) := interior_subset hp_int n hmn
    rw [dist_self] at hle
    exact (lt_irrefl (0 : ℝ)) ((by positivity : (0 : ℝ) < ((K n : ℝ) + 1)⁻¹).trans_le hle)
  exact (isMeagre_iUnion fun m ↦ (hC_nd m).isMeagre).mono fun p hpY ↦ by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hevt p hpY)
    exact mem_iUnion.mpr ⟨m, fun n hmn ↦ (hK n (hm n hmn)).le⟩

end S1GammaOAndDiagram

/-! ### 5. Nowik--Weiss characterization of PMT sets -/

section NowikWeiss

private lemma perfect_inter_isClopen {E : Type*} [TopologicalSpace E] {P C : Set E}
    (hP : Perfect P) (hC : IsClopen C) : Perfect (P ∩ C) :=
  ⟨hP.closed.inter hC.isClosed, preperfect_iff_nhds.mpr fun x ⟨hxP, hxC⟩ U hU ↦ by
    obtain ⟨y, ⟨⟨hyU, hyC⟩, hyP⟩, hyx⟩ :=
      preperfect_iff_nhds.mp hP.acc x hxP (U ∩ C) (inter_mem hU (hC.isOpen.mem_nhds hxC))
    exact ⟨y, ⟨hyU, hyP, hyC⟩, hyx⟩⟩

/-- Nowik--Weiss characterization of perfectly meager sets in the transitive sense:
$X \subseteq 2^\omega$ is PMT if and only if for every sequence $(P_n)$ of nonempty perfect subsets
of $2^\omega$, there exists a sequence $(F_n)$ of compact subsets covering $X$ such that no coset
translate $t \oplus P_n$ is contained in $F_m$ for any $n, m \in \mathbb{N}$ and $t \in 2^\omega$.
-/
theorem isPMT_iff_forall_seq_perfect {X : Set (ℕ → Bool)} :
    IsPMT X ↔ ∀ P : ℕ → Set (ℕ → Bool), (∀ n, (P n).Nonempty ∧ Perfect (P n)) →
      ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsCompact (F n)) ∧ X ⊆ ⋃ n, F n ∧
        ∀ (n m : ℕ) (t : ℕ → Bool), ¬ cantorTranslate t (P n) ⊆ F m := by
  classical
  rw [isPMT_iff]
  refine ⟨fun hPMT P hP ↦ ?_, fun hseq P hPne hP ↦ ?_⟩
  · let z₀ : ℕ → Bool := fun _ ↦ false
    let s : ℕ → List Bool := fun n ↦ List.replicate n false ++ [true]
    let D : ℕ → Set (ℕ → Bool) := fun n ↦ PiNat.wordCylinder (s n)
    have hs_len : ∀ n, (s n).length = n + 1 := fun n ↦ by simp [s]
    have hs_lt : ∀ {n j : ℕ} (hj : j < n), (s n)[j]'(by rw [hs_len]; omega) = false :=
      fun hj ↦ by rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
    have hs_eq : ∀ n : ℕ, (s n)[n]'(by rw [hs_len]; omega) = true := fun n ↦ by
      have hlen : (List.replicate n false).length ≤ n := by simp
      simp [s, List.getElem_append_right hlen]
    have hD_lt : ∀ {n j : ℕ} {x : ℕ → Bool}, x ∈ D n → j < n → x j = false := fun hx hj ↦
      (PiNat.mem_wordCylinder_iff.mp hx _ (by rw [hs_len]; omega)).trans (hs_lt hj)
    have hD_eq : ∀ {n : ℕ} {x : ℕ → Bool}, x ∈ D n → x n = true := fun {n x} hx ↦
      (PiNat.mem_wordCylinder_iff.mp hx n (by rw [hs_len]; omega)).trans (hs_eq n)
    have hz₀_not_D : ∀ n, z₀ ∉ D n := fun _ h ↦ Bool.false_ne_true (hD_eq h)
    have hD_disj : ∀ {n₁ n₂ : ℕ} {x : ℕ → Bool}, x ∈ D n₁ → x ∈ D n₂ → n₁ = n₂ := by
      intro n₁ n₂ x h₁ h₂; rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact False.elim (Bool.false_ne_true ((hD_lt h₂ hlt).symm.trans (hD_eq h₁)))
      · rfl
      · exact False.elim (Bool.false_ne_true ((hD_lt h₁ hgt).symm.trans (hD_eq h₂)))
    have hD_part : ∀ {x : ℕ → Bool}, x ≠ z₀ → ∃ n, x ∈ D n := fun {x} hx ↦ by
      have hex : ∃ k, x k = true := by_contra fun hall ↦ by
        push Not at hall; exact hx (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
      refine ⟨Nat.find hex, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
      rw [hs_len] at hi; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [hs_lt hlt]; exact Bool.eq_false_iff.mpr (Nat.find_min hex hlt)
      · rw [hs_eq]; exact Nat.find_spec hex
    let a : ℕ → ℕ → Bool := fun n ↦ (hP n).1.some
    let z : ℕ → ℕ → Bool := fun n ↦ PiNat.prependWord (s n) z₀
    let u : ℕ → ℕ → Bool := fun n ↦ cantorXor (z n) (a n)
    let Qn : ℕ → Set (ℕ → Bool) := fun n ↦ cantorTranslate (u n) (P n) ∩ D n
    have hz_Qn : ∀ n, z n ∈ Qn n := fun n ↦
      ⟨mem_cantorTranslate_iff.mpr (by
        have hza : cantorXor (u n) (z n) = a n := by
          ext i; dsimp only [u]; simp only [cantorXor_apply]; cases z n i <;> cases a n i <;> rfl
        rw [hza]; exact (hP n).1.some_mem), PiNat.prependWord_mem_wordCylinder (s n) z₀⟩
    have hQn_perf : ∀ n, Perfect (Qn n) := fun n ↦
      perfect_inter_isClopen (perfect_cantorTranslate_iff.mpr (hP n).2)
        (PiNat.isClopen_wordCylinder (s n))
    let Q : Set (ℕ → Bool) := insert z₀ (⋃ n, Qn n)
    have hQ_closed : IsClosed Q := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
      obtain ⟨n₀, hxn₀⟩ := hD_part (fun hEq ↦ hx (Or.inl hEq))
      refine ⟨D n₀ \ Qn n₀, ?_, (PiNat.isClopen_wordCylinder (s n₀)).isOpen.sdiff
        (hQn_perf n₀).closed, ⟨hxn₀, fun hmem ↦ hx (Or.inr (mem_iUnion.mpr ⟨n₀, hmem⟩))⟩⟩
      rintro y ⟨hyD, hy_notQn⟩ hyQ
      rcases mem_insert_iff.mp hyQ with rfl | hyU
      · exact hz₀_not_D n₀ hyD
      · rcases mem_iUnion.mp hyU with ⟨m, hym⟩; exact hy_notQn (hD_disj hym.2 hyD ▸ hym)
    have hQ_perf : Perfect Q := ⟨hQ_closed, preperfect_iff_nhds.mpr fun x hx U hU ↦ by
      rcases mem_insert_iff.mp hx with rfl | hxU
      · obtain ⟨V, ⟨_, m, rfl⟩, hz₀V, hVU⟩ :=
          (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
            (mem_interior_iff_mem_nhds.mpr hU) isOpen_interior
        have hcyl : PiNat.wordCylinder (PiNat.res z₀ m).reverse ⊆ U := by
          rw [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hz₀V]
          exact hVU.trans interior_subset
        have hres : (PiNat.res z₀ m).reverse = List.replicate m false := by
          rw [PiNat.reverse_res]; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [z₀]
        have hsubD : D m ⊆ U :=
          ((List.prefix_append (List.replicate m false) [true]).wordCylinder_subset).trans
            (hres ▸ hcyl)
        exact ⟨z m, ⟨hsubD (hz_Qn m).2, Or.inr (mem_iUnion.mpr ⟨m, hz_Qn m⟩)⟩,
          fun hEq ↦ hz₀_not_D m (hEq ▸ (hz_Qn m).2)⟩
      · rcases mem_iUnion.mp hxU with ⟨n, hxn⟩
        obtain ⟨y, ⟨hyU, hyQn⟩, hyx⟩ := preperfect_iff_nhds.mp (hQn_perf n).acc x hxn U hU
        exact ⟨y, ⟨hyU, Or.inr (mem_iUnion.mpr ⟨n, hyQn⟩)⟩, hyx⟩⟩
    obtain ⟨EF, ⟨F, hF_comp, rfl⟩, hX_EF, hEF_meag⟩ := hPMT Q ⟨z₀, mem_insert _ _⟩ hQ_perf
    refine ⟨F, hF_comp, hX_EF, fun n m t hsub ↦ ?_⟩
    let v : ℕ → Bool := cantorXor t (u n)
    have hv_sub : cantorTranslate v (Qn n) ⊆ F m := fun y hy ↦ by
      have heq : cantorXor (u n) (cantorXor v y) = cantorXor t y := by
        ext i; dsimp only [u, v]; simp only [cantorXor_apply]
        cases t i <;> cases z n i <;> cases a n i <;> cases y i <;> rfl
      exact hsub (mem_cantorTranslate_iff.mpr
        (heq ▸ mem_cantorTranslate_iff.mp (mem_cantorTranslate_iff.mp hy).1))
    let Zv := cantorTranslate v Q
    have : CompactSpace Zv :=
      isCompact_iff_compactSpace.mp (isCompact_cantorTranslate_iff.mpr hQ_closed.isCompact)
    let Ov : Set Zv := ((↑) : Zv → ℕ → Bool) ⁻¹' cantorTranslate v (D n)
    have hOv_open : IsOpen Ov := ((cantorXorHomeomorph v).isOpen_image.mpr
      (PiNat.isClopen_wordCylinder (s n)).isOpen).preimage continuous_subtype_val
    have hOv_ne : Ov.Nonempty := ⟨⟨cantorXor v (z n), mem_cantorTranslate_iff.mpr
      (by rw [cantorXor_cancel_left]; exact Or.inr (mem_iUnion.mpr ⟨n, hz_Qn n⟩))⟩,
      mem_cantorTranslate_iff.mpr (by rw [cantorXor_cancel_left]; exact (hz_Qn n).2)⟩
    have hOv_sub : Ov ⊆ ((↑) : Zv → ℕ → Bool) ⁻¹' (⋃ k, F k) := fun y hyOv ↦ by
      have hyD : cantorXor v y.1 ∈ D n := mem_cantorTranslate_iff.mp hyOv
      rcases mem_insert_iff.mp (mem_cantorTranslate_iff.mp y.2) with hEq | hyU
      · exact False.elim (hz₀_not_D n (hEq ▸ hyD))
      · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
        exact mem_iUnion.mpr ⟨m, hv_sub (mem_cantorTranslate_iff.mpr (hD_disj hyk.2 hyD ▸ hyk))⟩
    exact not_isMeagre_of_isOpen hOv_open hOv_ne ((hEF_meag v).mono hOv_sub)
  · let W : Set (List Bool) := {w : List Bool | (P ∩ PiNat.wordCylinder w).Nonempty}
    have : Nonempty W := ⟨⟨[], by
      change (P ∩ PiNat.wordCylinder []).Nonempty; rwa [PiNat.wordCylinder_nil, inter_univ]⟩⟩
    obtain ⟨w, hw_surj⟩ := exists_surjective_nat W
    let Pseq : ℕ → Set (ℕ → Bool) := fun n ↦ P ∩ PiNat.wordCylinder (w n).1
    obtain ⟨F, hF_comp, hX_sub, havoid⟩ := hseq Pseq fun n ↦
      ⟨(w n).2, perfect_inter_isClopen hP (PiNat.isClopen_wordCylinder (w n).1)⟩
    refine ⟨⋃ m, F m, ⟨F, hF_comp, rfl⟩, hX_sub, fun t ↦ preimage_iUnion (f := Subtype.val) ▸
      isMeagre_iUnion fun m ↦ ?_⟩
    let Sm : Set (cantorTranslate t P) := ((↑) : cantorTranslate t P → ℕ → Bool) ⁻¹' F m
    refine (((hF_comp m).isClosed.preimage continuous_subtype_val).isNowhereDense_iff.mpr
      (eq_empty_iff_forall_notMem.mpr fun q _ ↦ ?_)).isMeagre
    obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior Sm))
    have hqO : q.1 ∈ O := by change q ∈ ((↑) : cantorTranslate t P → ℕ → Bool) ⁻¹' O; rwa [hO_eq]
    let p : ℕ → Bool := cantorXor t q.1
    obtain ⟨V, ⟨_, k, rfl⟩, hpV, hVO⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open
        (show p ∈ cantorXor t ⁻¹' O by
          change cantorXor t (cantorXor t q.1) ∈ O; rwa [cantorXor_cancel_left])
        (hOo.preimage (cantorXorHomeomorph t).continuous)
    let u : List Bool := (PiNat.res p k).reverse
    obtain ⟨n, hn_eq⟩ := hw_surj ⟨u, ⟨p, mem_cantorTranslate_iff.mp q.2,
      by rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder p k⟩⟩
    refine havoid n m t fun y hy ↦ ?_
    have hz_mem : cantorXor t y ∈ Pseq n := mem_cantorTranslate_iff.mp hy
    have hmem : cantorXor t (cantorXor t y) ∈ O := hVO <| by
      have hz_u : cantorXor t y ∈ PiNat.wordCylinder u := by
        have h2 := hz_mem.2; rwa [congr_arg Subtype.val hn_eq] at h2
      rwa [PiNat.wordCylinder_reverse_res, PiNat.mem_cylinder_iff_eq.mp hpV] at hz_u
    exact show y ∈ F m from interior_subset (s := Sm)
      (show (⟨y, mem_cantorTranslate_iff.mpr hz_mem.1⟩ : cantorTranslate t P) ∈ interior Sm from
        hO_eq ▸ (by rwa [cantorXor_cancel_left] at hmem : y ∈ O))

end NowikWeiss

/-! ### 6. Scheepers and Kočinac--Scheepers $\omega$-cover and groupability equivalences -/

section OmegaCoversAndGroupability

private lemma finite_unions_mem_omegaOpenCovers {Y : Type*} [TopologicalSpace Y] {𝒰 : Set (Set Y)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ)
    (hno_fin : ∀ 𝒢 ⊆ 𝒰, 𝒢.Finite → ⋃₀ 𝒢 ≠ Set.univ) :
    {V : Set Y | ∃ 𝒢 ⊆ 𝒰, 𝒢.Finite ∧ V = ⋃₀ 𝒢} ∈ Topology.omegaOpenCovers Y := by
  classical
  refine Topology.mem_omegaOpenCovers_iff.mpr ⟨?_,
    Topology.isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
      ⟨Topology.isUnrestrictedOmegaCover_iff.mpr fun A ↦ ?_, ?_⟩⟩
  · rintro _ ⟨𝒢, hsub, _, rfl⟩; exact isOpen_sUnion fun U hU ↦ hopen U (hsub hU)
  · choose f hf_mem hfa using fun a : A ↦ mem_sUnion.mp (hcov.symm ▸ mem_univ a.1)
    exact ⟨⋃₀ range f, ⟨range f, by rintro _ ⟨a, rfl⟩; exact hf_mem a, finite_range f, rfl⟩,
      fun y hy ↦ mem_sUnion.mpr ⟨f ⟨y, hy⟩, mem_range_self _, hfa ⟨y, hy⟩⟩⟩
  · rintro ⟨𝒢, hsub, hfin, hEq⟩; exact hno_fin 𝒢 hsub hfin hEq.symm

private lemma splice_hurewicz_of_infinite_compl {Y : Type*} {𝒰 : ℕ → Set (Set Y)}
    {S : Set ℕ} (hS : ∀ n ∈ S, ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ ⋃₀ 𝒢 = Set.univ)
    (hinf_case : ∀ hSc : Sᶜ.Infinite,
      let _ : Infinite ↑(Sᶜ) := hSc.to_subtype
      let e : ℕ ≃o ↑(Sᶜ) := Nat.Subtype.orderIsoOfNat Sᶜ
      ∃ ℋ : ℕ → Set (Set Y), (∀ k, ℋ k ⊆ 𝒰 (e k).1 ∧ (ℋ k).Finite) ∧
        ∀ x : Y, ∀ᶠ k in atTop, x ∈ ⋃₀ (ℋ k)) :
    ∃ ℱ : ℕ → Set (Set Y), (∀ n, ℱ n ⊆ 𝒰 n ∧ (ℱ n).Finite) ∧
      ∀ x : Y, ∀ᶠ n in atTop, x ∈ ⋃₀ (ℱ n) := by
  classical
  choose 𝒢_good h𝒢_sub h𝒢_fin h𝒢_cov using fun n : S ↦ hS n.1 n.2
  by_cases hSc_fin : Sᶜ.Finite
  · refine ⟨fun n ↦ if hn : n ∈ S then 𝒢_good ⟨n, hn⟩ else ∅, fun n ↦ ?_, fun x ↦ ?_⟩
    · dsimp only; split_ifs with hn
      · exact ⟨h𝒢_sub ⟨n, hn⟩, h𝒢_fin ⟨n, hn⟩⟩
      · exact ⟨empty_subset _, finite_empty⟩
    · exact ((Nat.cofinite_eq_atTop ▸ eventually_cofinite.mpr hSc_fin : ∀ᶠ n in atTop, n ∈ S)).mono
        fun n hn ↦ by dsimp only; simp [hn, h𝒢_cov ⟨n, hn⟩]
  · have hSc_inf : Sᶜ.Infinite := hSc_fin; have : Infinite ↑(Sᶜ) := hSc_inf.to_subtype
    let e : ℕ ≃o ↑(Sᶜ) := Nat.Subtype.orderIsoOfNat Sᶜ
    obtain ⟨ℋ, hℋ, hevt⟩ := hinf_case hSc_inf
    refine ⟨fun n ↦ if hn : n ∈ S then 𝒢_good ⟨n, hn⟩ else ℋ (e.symm ⟨n, hn⟩),
      fun n ↦ ?_, fun x ↦ ?_⟩
    · dsimp only; split_ifs with hn
      · exact ⟨h𝒢_sub ⟨n, hn⟩, h𝒢_fin ⟨n, hn⟩⟩
      · have heq : (e (e.symm ⟨n, hn⟩)).1 = n := congr_arg Subtype.val (e.apply_symm_apply _)
        have hsub_k := (hℋ (e.symm ⟨n, hn⟩)).1; rw [heq] at hsub_k
        exact ⟨hsub_k, (hℋ (e.symm ⟨n, hn⟩)).2⟩
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (hevt x)
      refine eventually_atTop.mpr ⟨(e K).1, fun n hn ↦ ?_⟩
      dsimp only; split_ifs with hnS
      · rw [h𝒢_cov ⟨n, hnS⟩]; trivial
      · have hle_symm : K ≤ e.symm ⟨n, hnS⟩ := by
          have hmon : e.symm (e K) ≤ e.symm ⟨n, hnS⟩ :=
            e.symm.monotone (Subtype.mk_le_mk.mpr hn : e K ≤ ⟨n, hnS⟩)
          rwa [e.symm_apply_apply] at hmon
        exact hK _ hle_symm

/-- Every Menger set satisfies $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$. -/
theorem IsMengerSet.isSfinOmegaO {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsMengerSet X) : IsSfinOmegaO X := by
  rw [isMengerSet_iff] at hX; rw [isSfinOmegaO_iff]; intro 𝒰 h𝒰
  exact hX 𝒰 fun n ↦ let ⟨ho, hom⟩ := Topology.mem_omegaOpenCovers_iff.mp (h𝒰 n)
    ⟨ho, (Topology.isProperCover_iff.mp (Topology.isOmegaCover_iff.mp hom).1).1⟩

/-- Every $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$ set is Menger. -/
theorem IsSfinOmegaO.isMengerSet {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsSfinOmegaO X) : IsMengerSet X := by
  classical
  rw [isSfinOmegaO_iff] at hX; rw [isMengerSet_iff]; intro 𝒰 h𝒰
  by_cases hex : ∃ n : ℕ, ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ ⋃₀ 𝒢 = Set.univ
  · rcases hex with ⟨n₀, 𝒢₀, hsub, hfin, hcov⟩
    refine ⟨fun n ↦ if n = n₀ then 𝒢₀ else ∅, fun n ↦ ?_,
      eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨n₀, by simp [hcov]⟩⟩
    dsimp only; split_ifs with hn
    · subst hn; exact ⟨hsub, hfin⟩
    · exact ⟨empty_subset _, finite_empty⟩
  · push Not at hex
    obtain ⟨ℋ, hℋ, hcov⟩ := hX (fun n ↦ {V | ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ V = ⋃₀ 𝒢}) fun n ↦
      finite_unions_mem_omegaOpenCovers (h𝒰 n).1 (h𝒰 n).2 (hex n)
    choose 𝒢 h𝒢_sub h𝒢_fin h𝒢_eq using fun n (V : ℋ n) ↦ (hℋ n).1 V.2
    refine ⟨fun n ↦ ⋃ V : ℋ n, 𝒢 n V, fun n ↦ ⟨iUnion_subset fun V ↦ h𝒢_sub n V, ?_⟩, ?_⟩
    · have : Finite (ℋ n) := (hℋ n).2.to_subtype; exact finite_iUnion fun V ↦ h𝒢_fin n V
    · have heq : ∀ n, ⋃₀ (⋃ V : ℋ n, 𝒢 n V) = ⋃₀ (ℋ n) := fun n ↦ by
        ext x; simp only [sUnion_iUnion, mem_iUnion, Subtype.exists]
        refine ⟨fun ⟨V, hV, hx⟩ ↦ mem_sUnion.mpr ⟨V, hV, ?_⟩,
          fun hx ↦ let ⟨V, hV, hxV⟩ := mem_sUnion.mp hx; ⟨V, hV, ?_⟩⟩
        · have hv : V = ⋃₀ 𝒢 n ⟨V, hV⟩ := h𝒢_eq n ⟨V, hV⟩; rwa [hv]
        · have hv : V = ⋃₀ 𝒢 n ⟨V, hV⟩ := h𝒢_eq n ⟨V, hV⟩; rwa [← hv]
      simp_rw [heq]; exact hcov

/-- Scheepers's equivalence: a set $X$ is Menger if and only if $X$ satisfies
$\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$. -/
theorem isMengerSet_iff_isSfinOmegaO {E : Type*} [TopologicalSpace E] {X : Set E} :
    IsMengerSet X ↔ IsSfinOmegaO X := ⟨IsMengerSet.isSfinOmegaO, IsSfinOmegaO.isMengerSet⟩

/-- Every $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$ set satisfies
$\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O})$. -/
theorem IsSfinOmegaOgp.isSfinOmegaO {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsSfinOmegaOgp X) : IsSfinOmegaO X := by
  rw [isSfinOmegaOgp_iff] at hX; rw [isSfinOmegaO_iff]; intro 𝒰 h𝒰
  obtain ⟨ℱ, hℱ, hgp⟩ := hX 𝒰 h𝒰
  obtain ⟨_, _, Pgp, _, _, hPgp_eq, hPgp_evt⟩ := isGroupableCover_iff.mp hgp
  refine ⟨ℱ, hℱ, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨m, hxm⟩ := (hPgp_evt x).exists
  rcases mem_sUnion.mp hxm with ⟨W, hW_mem, hxW⟩
  rcases mem_iUnion.mp (hPgp_eq ▸ mem_iUnion.mpr ⟨m, hW_mem⟩) with ⟨n, hWn⟩
  exact mem_iUnion.mpr ⟨n, mem_sUnion.mpr ⟨W, hWn, hxW⟩⟩

/-- Every $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$ set is Hurewicz. -/
theorem IsSfinOmegaOgp.isHurewiczSet {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsSfinOmegaOgp X) : IsHurewiczSet X := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact isHurewiczSet_empty
  · have : Nonempty X := hXne.to_subtype; let x₀ : X := Classical.arbitrary X
    rw [isSfinOmegaOgp_iff] at hX; rw [isHurewiczSet_iff]; intro 𝒰 h𝒰
    refine splice_hurewicz_of_infinite_compl
      (S := {n : ℕ | ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ ⋃₀ 𝒢 = Set.univ}) (fun _ hn ↦ hn) fun hSc_inf ↦ ?_
    have : Infinite ↑({n : ℕ | ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ ⋃₀ 𝒢 = Set.univ}ᶜ) := hSc_inf.to_subtype
    let e := Nat.Subtype.orderIsoOfNat ({n : ℕ | ∃ 𝒢 ⊆ 𝒰 n, 𝒢.Finite ∧ ⋃₀ 𝒢 = Set.univ}ᶜ)
    let 𝒱 : ℕ → Set (Set X) := fun k ↦ {V | ∃ 𝒢 ⊆ 𝒰 (e k).1, 𝒢.Finite ∧ V = ⋃₀ 𝒢}
    have h𝒱_mem : ∀ k, 𝒱 k ∈ Topology.omegaCoversIn {U : Set X | IsOpen U} := fun k ↦ by
      rw [← Topology.omegaOpenCovers_def]
      exact finite_unions_mem_omegaOpenCovers (h𝒰 (e k).1).1 (h𝒰 (e k).1).2
        fun 𝒢 hsub hfin hcov ↦ (e k).2 ⟨𝒢, hsub, hfin, hcov⟩
    obtain ⟨𝒲, h𝒲_mem, _, href⟩ := Topology.exists_refining_seq_omegaCoversIn
      (𝒜 := {U : Set X | IsOpen U}) (fun _ h₁ _ h₂ ↦ @IsOpen.inter X _ _ _ h₁ h₂) h𝒱_mem
    obtain ⟨ℋ, hℋ, hgp⟩ := hX 𝒲 fun r ↦ by rw [Topology.omegaOpenCovers_def]; exact h𝒲_mem r
    obtain ⟨_, _, Pgp, hPgp_fin, hPgp_disj, hPgp_eq, hPgp_evt⟩ := isGroupableCover_iff.mp hgp
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hPgp_evt x₀)
    have hPgp_ne : ∀ t : ℕ, (Pgp (M₀ + t)).Nonempty := fun t ↦
      let ⟨W, hW, _⟩ := mem_sUnion.mp (hM₀ (M₀ + t) (Nat.le_add_right M₀ t)); ⟨W, hW⟩
    choose idx hidx using fun W : ⋃ r, ℋ r ↦ mem_iUnion.mp W.2
    have hW_mem_H : ∀ (t : ℕ), ∀ W ∈ Pgp (M₀ + t), W ∈ ⋃ r, ℋ r := fun t W hW ↦
      hPgp_eq ▸ mem_iUnion.mpr ⟨M₀ + t, hW⟩
    let Pfin : ℕ → Finset (Set X) := fun t ↦ (hPgp_fin (M₀ + t)).toFinset
    have hPfin_ne : ∀ t, (Pfin t).attach.Nonempty := fun t ↦
      Finset.attach_nonempty_iff.mpr ((hPgp_fin (M₀ + t)).toFinset_nonempty.mpr (hPgp_ne t))
    let μ : ℕ → ℕ := fun t ↦ (Pfin t).attach.inf' (hPfin_ne t) fun W ↦
      idx ⟨W.1, hW_mem_H t W.1 ((hPgp_fin (M₀ + t)).mem_toFinset.mp W.2)⟩
    have hμ_le : ∀ (t : ℕ) (W : Set X) (hW : W ∈ Pgp (M₀ + t)),
        μ t ≤ idx ⟨W, hW_mem_H t W hW⟩ := fun t W hW ↦
      Finset.inf'_le _ (Finset.mem_attach _ ⟨W, (hPgp_fin (M₀ + t)).mem_toFinset.mpr hW⟩)
    have hμ_tend : ∀ K : ℕ, ∀ᶠ t in atTop, K < μ t := fun K ↦ by
      rw [← Nat.cofinite_eq_atTop, eventually_cofinite, ← finite_coe_iff]
      let BK : Set (Set X) := ⋃ r ∈ Finset.Iic K, ℋ r
      have : Finite BK := ((Finset.finite_toSet _).biUnion fun r _ ↦ (hℋ r).2).to_subtype
      let S_bad : Set ℕ := {t : ℕ | ¬ K < μ t}
      have hex_W : ∀ t : S_bad, ∃ W ∈ Pgp (M₀ + t.1), W ∈ BK := fun t ↦ by
        obtain ⟨⟨W, hW_pf⟩, _, hmin⟩ := Finset.exists_mem_eq_inf' (hPfin_ne t.1) fun W ↦
          idx ⟨W.1, hW_mem_H t.1 W.1 ((hPgp_fin (M₀ + t.1)).mem_toFinset.mp W.2)⟩
        have hW_mem : W ∈ Pgp (M₀ + t.1) := (hPgp_fin (M₀ + t.1)).mem_toFinset.mp hW_pf
        have hmin' : μ t.1 = idx ⟨W, hW_mem_H t.1 W hW_mem⟩ := hmin
        exact ⟨W, hW_mem, mem_biUnion (Finset.mem_Iic.mpr (hmin' ▸ not_lt.mp t.2)) (hidx _)⟩
      choose W_bad hW_bad_P hW_bad_BK using hex_W
      refine Finite.of_injective (fun t : S_bad ↦ (⟨W_bad t, hW_bad_BK t⟩ : BK)) fun t₁ t₂ hEq ↦
        Subtype.ext <| by_contra fun hne ↦ ?_
      have hW_eq : W_bad t₁ = W_bad t₂ := congr_arg Subtype.val hEq
      exact disjoint_left.mp (hPgp_disj (show M₀ + t₁.1 ≠ M₀ + t₂.1 by omega))
        (hW_bad_P t₁) (hW_eq ▸ hW_bad_P t₂)
    choose next hnext_gt hnext_μ using fun N M : ℕ ↦
      ((eventually_gt_atTop N).and (hμ_tend M)).exists
    let tseq : ℕ → ℕ := fun k ↦ Nat.rec (next 0 0) (fun _ prev ↦ next prev (μ prev)) k
    have htseq_mono : StrictMono tseq :=
      strictMono_nat_of_lt_succ fun k ↦ hnext_gt (tseq k) (μ (tseq k))
    have hμ_mono : StrictMono (fun k ↦ μ (tseq k)) :=
      strictMono_nat_of_lt_succ fun k ↦ hnext_μ (tseq k) (μ (tseq k))
    have hex_out : ∀ k : ℕ, ∃ 𝒢 ⊆ 𝒰 (e k).1, 𝒢.Finite ∧ ⋃₀ (Pgp (M₀ + tseq k)) ⊆ ⋃₀ 𝒢 :=
      fun k ↦ by
        have hW_ref : ∀ W : Pgp (M₀ + tseq k), ∃ 𝒢 ⊆ 𝒰 (e k).1, 𝒢.Finite ∧ W.1 ⊆ ⋃₀ 𝒢 :=
          fun W ↦ by
            let r := idx ⟨W.1, hW_mem_H (tseq k) W.1 W.2⟩
            obtain ⟨_, ⟨𝒢, h𝒢_sub, h𝒢_fin, rfl⟩, hWV⟩ := (Topology.isRefinement_iff.mp
              (href ((hμ_mono.id_le k).trans (hμ_le (tseq k) W.1 W.2)))) W.1 ((hℋ r).1 (hidx _))
            exact ⟨𝒢, h𝒢_sub, h𝒢_fin, hWV⟩
        choose 𝒢_W h𝒢_W_sub h𝒢_W_fin h𝒢_W_cov using hW_ref
        have : Finite (Pgp (M₀ + tseq k)) := (hPgp_fin (M₀ + tseq k)).to_subtype
        refine ⟨⋃ W : Pgp (M₀ + tseq k), 𝒢_W W, iUnion_subset h𝒢_W_sub, finite_iUnion h𝒢_W_fin,
          fun x hx ↦ ?_⟩
        rcases mem_sUnion.mp hx with ⟨W, hW, hxW⟩
        rcases mem_sUnion.mp (h𝒢_W_cov ⟨W, hW⟩ hxW) with ⟨U, hU, hxU⟩
        exact mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨⟨W, hW⟩, hU⟩, hxU⟩
    choose ℋ_out hℋ_out_sub hℋ_out_fin hℋ_out_cov using hex_out
    refine ⟨ℋ_out, fun k ↦ ⟨hℋ_out_sub k, hℋ_out_fin k⟩, fun x ↦
      (eventually_atTop.mp (hPgp_evt x)).elim fun Mx hMx ↦ eventually_atTop.mpr ⟨Mx, fun k hk ↦
        hℋ_out_cov k (hMx _ (hk.trans ((htseq_mono.id_le k).trans (Nat.le_add_left _ M₀))))⟩⟩

private lemma exists_countable_omegaOpenSubcover {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [Nonempty Y] {𝒲 : Set (Set Y)}
    (h𝒲 : 𝒲 ∈ Topology.omegaOpenCovers Y) :
    ∃ 𝒲' ⊆ 𝒲, 𝒲'.Countable ∧ 𝒲' ∈ Topology.omegaOpenCovers Y := by
  classical
  obtain ⟨hopen, hom⟩ := Topology.mem_omegaOpenCovers_iff.mp h𝒲
  obtain ⟨hprop, hfin_cov⟩ := Topology.isOmegaCover_iff.mp hom
  obtain ⟨_, huniv⟩ := Topology.isProperCover_iff.mp hprop
  let P : ℕ → Type _ := fun k ↦ Fin (k + 1) → Y
  have hex_U : ∀ (k : ℕ) (p : P k), ∃ U : 𝒲, p ∈ Set.pi Set.univ fun _ ↦ U.1 := fun k p ↦ by
    obtain ⟨U, hU, hpU⟩ := hfin_cov (Finset.univ.image p)
    exact ⟨⟨U, hU⟩, fun i _ ↦
      hpU (Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i)))⟩
  choose U hpU using hex_U
  have hcnt : ∀ k : ℕ, ∃ q : ℕ → P k,
      (⋃ m, Set.pi Set.univ fun _ : Fin (k + 1) ↦ (U k (q m)).1) = Set.univ := fun k ↦ by
    obtain ⟨q, hq⟩ := eq_open_union_nat
      (fun p : P k ↦ Set.pi Set.univ fun _ : Fin (k + 1) ↦ (U k p).1)
      fun p ↦ isOpen_set_pi finite_univ fun _ _ ↦ hopen _ (U k p).2
    exact ⟨q, hq.trans (eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr ⟨p, hpU k p⟩)⟩
  choose q hq_cov using hcnt
  let 𝒲' : Set (Set Y) := range fun r : ℕ × ℕ ↦ (U r.1 (q r.1 r.2)).1
  have hsub : 𝒲' ⊆ 𝒲 := by rintro _ ⟨r, rfl⟩; exact (U r.1 (q r.1 r.2)).2
  refine ⟨𝒲', hsub, countable_range _,
    Topology.mem_omegaOpenCovers_iff.mpr ⟨fun V hV ↦ hopen V (hsub hV),
      Topology.isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
        ⟨Topology.isUnrestrictedOmegaCover_iff.mpr fun A ↦ ?_, fun h ↦ huniv (hsub h)⟩⟩⟩
  by_cases hAne : A.Nonempty
  · let k := A.card - 1
    let eqv : Fin (k + 1) ≃ A :=
      (A.equivFinOfCardEq (Nat.sub_add_cancel (Finset.card_pos.mpr hAne)).symm).symm
    rcases mem_iUnion.mp (hq_cov k ▸ mem_univ (fun i ↦ (eqv i).1 : P k)) with ⟨m, hpm⟩
    exact ⟨(U k (q k m)).1, ⟨(k, m), rfl⟩, fun y hy ↦ by simpa using hpm (eqv.symm ⟨y, hy⟩) trivial⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    exact ⟨(U 0 (q 0 0)).1, ⟨(0, 0), rfl⟩, by simp⟩

/-- Every Hurewicz subset of a second-countable space satisfies
$\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$. -/
theorem IsHurewiczSet.isSfinOmegaOgp {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    {X : Set E} (hX : IsHurewiczSet X) : IsSfinOmegaOgp X := by
  classical
  rw [isHurewiczSet_iff] at hX; rw [isSfinOmegaOgp_iff]; intro 𝒰 h𝒰
  have : Infinite X := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin; let _ : Fintype X := Fintype.ofFinite X
    obtain ⟨_, hom₀⟩ := Topology.mem_omegaOpenCovers_iff.mp (h𝒰 0)
    obtain ⟨hprop₀, hfin₀⟩ := Topology.isOmegaCover_iff.mp hom₀
    obtain ⟨U, hU, hsub⟩ := hfin₀ Finset.univ
    exact (Topology.isProperCover_iff.mp hprop₀).2
      ((eq_univ_iff_forall.mpr fun x ↦ hsub (by simp)) ▸ hU)
  choose 𝒰' h𝒰'_sub h𝒰'_cnt h𝒰'_om using fun n ↦ exists_countable_omegaOpenSubcover (h𝒰 n)
  let 𝒜 : Set (Set X) := ⋃ n, 𝒰' n
  have : Countable 𝒜 := (countable_iUnion h𝒰'_cnt).to_subtype
  have : Infinite 𝒜 := (((Topology.mem_omegaOpenCovers_iff.mp (h𝒰'_om 0)).2.infinite).mono
    (subset_iUnion 𝒰' 0)).to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := 𝒜)
  let 𝒱 : ℕ → Set (Set X) := fun n ↦ 𝒰' n \ ((fun j : ℕ ↦ (e j).1) '' Iio n)
  obtain ⟨ℱ, hℱ, hevt⟩ := hX 𝒱 fun n ↦
    let ⟨ho, hom⟩ := Topology.mem_omegaOpenCovers_iff.mp (h𝒰'_om n)
    ⟨fun U hU ↦ ho U hU.1, (Topology.isProperCover_iff.mp
      (Topology.isOmegaCover_iff.mp (hom.diff_finite ((finite_Iio n).image _))).1).1⟩
  have hℱ_fin_idx : ∀ U : Set X, {n : ℕ | U ∈ ℱ n}.Finite := fun U ↦ by
    by_cases hU𝒜 : U ∈ 𝒜
    · refine (finite_Iic (e.symm ⟨U, hU𝒜⟩)).subset fun n hn ↦ by_contra fun hgt ↦ ?_
      exact ((hℱ n).1 hn).2 ⟨e.symm ⟨U, hU𝒜⟩, Nat.lt_of_not_ge hgt, by simp⟩
    · exact finite_empty.subset fun n hn ↦ hU𝒜 (mem_iUnion.mpr ⟨n, ((hℱ n).1 hn).1⟩)
  have hdisj_step : ∀ N : ℕ, ∃ N' : ℕ, N < N' ∧
      ∀ m ≥ N', Disjoint (ℱ m) (⋃ i ∈ Finset.Iic N, ℱ i) := fun N ↦ by
    let BN : Set (Set X) := ⋃ i ∈ Finset.Iic N, ℱ i
    have hBN_fin : BN.Finite := (Finset.finite_toSet _).biUnion fun i _ ↦ (hℱ i).2
    obtain ⟨M, hM⟩ := (hBN_fin.biUnion fun U _ ↦ hℱ_fin_idx U).bddAbove
    refine ⟨max (N + 1) (M + 1), by omega, fun m hm ↦ disjoint_left.mpr fun U hUm hUBN ↦ ?_⟩
    have := hM (mem_biUnion hUBN hUm); omega
  choose nextN hnextN_gt hnextN_disj using hdisj_step
  let nseq : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ nextN prev) k
  have hnseq_mono : StrictMono nseq := strictMono_nat_of_lt_succ fun k ↦ hnextN_gt (nseq k)
  let A : ℕ → Set (Set X) := fun k ↦ ⋃ i ∈ Finset.Iic (nseq k), ℱ i
  have hA_mono : Monotone A := fun _ _ hle ↦
    biUnion_mono (Finset.Iic_subset_Iic.mpr (hnseq_mono.monotone hle)) fun _ _ ↦ Subset.rfl
  have hA_eq : (⋃ k, A k) = ⋃ i, ℱ i := Subset.antisymm
    (iUnion_subset fun _ ↦ iUnion₂_subset fun i _ ↦ subset_iUnion ℱ i)
    (iUnion_subset fun i ↦ subset_iUnion_of_subset i <|
      subset_biUnion_of_mem (u := fun j ↦ ℱ j) (Finset.mem_Iic.mpr (hnseq_mono.id_le i)))
  refine ⟨ℱ, fun n ↦ ⟨((hℱ n).1.trans sdiff_subset).trans (h𝒰'_sub n), (hℱ n).2⟩,
    isGroupableCover_iff.mpr ⟨countable_iUnion fun n ↦ (hℱ n).2.countable, ?_, disjointed A,
      fun k ↦ ((Finset.finite_toSet _).biUnion fun i _ ↦ (hℱ i).2).subset (disjointed_subset A k),
      ?_, iUnion_disjointed.trans hA_eq, fun x ↦ ?_⟩⟩
  · rintro hu; rcases mem_iUnion.mp hu with ⟨n, hun⟩
    exact (Topology.isProperCover_iff.mp (Topology.isOmegaCover_iff.mp
      (Topology.mem_omegaOpenCovers_iff.mp (h𝒰 n)).2).1).2 (h𝒰'_sub n (((hℱ n).1 hun).1))
  · intro k₁ k₂ hne; rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact disjoint_disjointed_of_lt A hlt
    · exact False.elim (hne rfl)
    · exact (disjoint_disjointed_of_lt A hgt).symm
  · obtain ⟨Mx, hMx⟩ := eventually_atTop.mp (hevt x)
    refine eventually_atTop.mpr ⟨Mx + 1, fun k hk ↦ ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hm_ge : Mx ≤ nseq (k' + 1) := (by omega : Mx ≤ k' + 1).trans (hnseq_mono.id_le _)
    rcases mem_sUnion.mp (hMx (nseq (k' + 1)) hm_ge) with ⟨U, hU_mem, hxU⟩
    refine mem_sUnion.mpr ⟨U, ?_, hxU⟩; rw [disjointed_eq_inter_compl]
    exact ⟨mem_biUnion (Finset.mem_Iic.mpr le_rfl) hU_mem, mem_iInter₂.mpr fun j hj hUj ↦
      disjoint_left.mp (hnextN_disj (nseq k') (nseq (k' + 1)) le_rfl) hU_mem
        (hA_mono (Nat.lt_succ_iff.mp hj) hUj)⟩

/-- Kočinac--Scheepers equivalence: a subset $X$ of a second-countable space is Hurewicz if and
only if $X$ satisfies $\mathsf{S}_{\mathrm{fin}}(\Omega, \mathcal{O}^{\mathrm{gp}})$. -/
theorem isHurewiczSet_iff_isSfinOmegaOgp {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] {X : Set E} : IsHurewiczSet X ↔ IsSfinOmegaOgp X :=
  ⟨IsHurewiczSet.isSfinOmegaOgp, IsSfinOmegaOgp.isHurewiczSet⟩

end OmegaCoversAndGroupability

/-! ### 7. The property $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$ and $\gamma$-selection chains -/

section GammaSelectionChain

variable {E : Type*} [TopologicalSpace E]

/-- Monotonicity of $\mathsf{U}_k(\Gamma, \Gamma)$ in positive $k$. -/
theorem IsUkGammaGamma.mono {X : Set E} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂)
    (hX : IsUkGammaGamma k₁ X) : IsUkGammaGamma k₂ X := by
  classical
  rw [isUkGammaGamma_iff] at hX ⊢; intro 𝒰 h𝒰
  obtain ⟨𝒢, h𝒢, hevt⟩ := hX 𝒰 h𝒰
  choose ℱ _ hℱ_sup hℱ_sub hℱ_card using fun n : ℕ ↦
    ((Topology.isGammaCover_iff.mp (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2).2.1)
      |>.exists_superset_ncard_eq (k := k₂) (h𝒢 n).1 (h𝒢 n).2.1 (by rw [(h𝒢 n).2.2]; exact hle)
  exact ⟨ℱ, fun n ↦ ⟨hℱ_sub n, finite_of_ncard_ne_zero (by rw [hℱ_card n]; omega), hℱ_card n⟩,
    fun x ↦ (hevt x).mono fun n hx ↦ sUnion_mono (hℱ_sup n) hx⟩

/-- For every $k > 0$, $\mathsf{S}_1(\Gamma, \Gamma)$ implies $\mathsf{U}_k(\Gamma, \Gamma)$. -/
theorem IsS1GammaGamma.isUkGammaGamma {X : Set E} {k : ℕ} (hk : 0 < k)
    (hX : IsS1GammaGamma X) : IsUkGammaGamma k X := by
  have h1 : IsUkGammaGamma 1 X := by
    rw [isS1GammaGamma_iff] at hX; rw [isUkGammaGamma_iff]; intro 𝒰 h𝒰
    obtain ⟨U, hU, hevt⟩ := hX 𝒰 h𝒰
    exact ⟨fun n ↦ {U n}, fun n ↦ ⟨singleton_subset_iff.mpr (hU n), finite_singleton _,
      ncard_singleton _⟩, fun x ↦ (hevt x).mono fun n hx ↦ mem_sUnion.mpr ⟨U n, rfl, hx⟩⟩
  exact h1.mono Nat.one_pos hk

/-- For every $k > 0$, $\mathsf{U}_k(\Gamma, \Gamma)$ implies
$\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$. -/
theorem IsUkGammaGamma.isUidGammaGamma {X : Set E} {k : ℕ} (hk : 0 < k)
    (hX : IsUkGammaGamma k X) : IsUidGammaGamma X := by
  classical
  rw [isUkGammaGamma_iff] at hX; rw [isUidGammaGamma_iff]; intro 𝒰 h𝒰
  obtain ⟨𝒢, h𝒢, hevt⟩ := hX 𝒰 h𝒰
  have hex : ∀ n : ℕ, ∃ ℱ : Set (Set X),
      ℱ ⊆ 𝒰 n ∧ ℱ.Finite ∧ ℱ.ncard = n ∧ (k ≤ n → 𝒢 n ⊆ ℱ) := fun n ↦ by
    have hinf := (Topology.isGammaCover_iff.mp (Topology.mem_gammaOpenCovers_iff.mp (h𝒰 n)).2).2.1
    rcases lt_or_ge n k with _ | hge
    · obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := hinf.exists_subset_ncard_eq n
      exact ⟨t, ht_sub, ht_fin, ht_card, fun _ ↦ False.elim (by omega)⟩
    · obtain ⟨s', _, hs'_sup, hs'_sub, hs'_card⟩ := hinf.exists_superset_ncard_eq (k := n)
        (h𝒢 n).1 (h𝒢 n).2.1 (by rw [(h𝒢 n).2.2]; exact hge)
      exact ⟨s', hs'_sub, finite_of_ncard_ne_zero (by rw [hs'_card]; omega),
        hs'_card, fun _ ↦ hs'_sup⟩
  choose ℱ hℱ_sub hℱ_fin hℱ_card hℱ_sup using hex
  exact ⟨ℱ, fun n ↦ ⟨hℱ_sub n, hℱ_fin n, hℱ_card n⟩, fun x ↦
    ((hevt x).and (eventually_ge_atTop k)).mono fun n ⟨hxn, hkn⟩ ↦ sUnion_mono (hℱ_sup n hkn) hxn⟩

/-- Every $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$ subset of a second-countable space is
Hurewicz. -/
theorem IsUidGammaGamma.isHurewiczSet [SecondCountableTopology E] {X : Set E}
    (hX : IsUidGammaGamma X) : IsHurewiczSet X := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact isHurewiczSet_empty
  · have : Nonempty X := hXne.to_subtype
    rw [isUidGammaGamma_iff] at hX; rw [isHurewiczSet_iff]; intro 𝒰 h𝒰
    choose 𝒢 h𝒢_sub h𝒢_gam using fun n ↦ exists_monotone_fin_subcovers (h𝒰 n)
    refine splice_hurewicz_of_infinite_compl (S := {n : ℕ | ∃ m : ℕ, ⋃₀ (𝒢 n m) = Set.univ})
      (fun n ⟨m, hm⟩ ↦ ⟨𝒢 n m, (h𝒢_sub n m).1, (h𝒢_sub n m).2, hm⟩) fun hSc_inf ↦ ?_
    have : Infinite ↑({n : ℕ | ∃ m : ℕ, ⋃₀ (𝒢 n m) = Set.univ}ᶜ) := hSc_inf.to_subtype
    let e := Nat.Subtype.orderIsoOfNat ({n : ℕ | ∃ m : ℕ, ⋃₀ (𝒢 n m) = Set.univ}ᶜ)
    obtain ⟨ℋ_gam, hℋ_gam, hevt⟩ := hX _ fun k ↦ h𝒢_gam (e k).1 fun m hm ↦ (e k).2 ⟨m, hm⟩
    have hex_lift : ∀ k : ℕ, ∃ ℋ ⊆ 𝒰 (e k).1, ℋ.Finite ∧ ⋃₀ (ℋ_gam k) ⊆ ⋃₀ ℋ := fun k ↦ by
      choose idx_m hidx_m using fun Z : ℋ_gam k ↦ (hℋ_gam k).1 Z.2
      have : Finite (ℋ_gam k) := (hℋ_gam k).2.1.to_subtype
      refine ⟨⋃ Z : ℋ_gam k, 𝒢 (e k).1 (idx_m Z),
        iUnion_subset fun Z ↦ (h𝒢_sub (e k).1 (idx_m Z)).1,
        finite_iUnion fun Z ↦ (h𝒢_sub (e k).1 (idx_m Z)).2, fun x hx ↦ ?_⟩
      rcases mem_sUnion.mp hx with ⟨Z, hZ, hxZ⟩
      rcases mem_sUnion.mp (show x ∈ ⋃₀ (𝒢 (e k).1 (idx_m ⟨Z, hZ⟩)) from by
        change x ∈ (fun m ↦ ⋃₀ (𝒢 (e k).1 m)) (idx_m ⟨Z, hZ⟩); rwa [hidx_m ⟨Z, hZ⟩]) with
        ⟨U, hU, hxU⟩
      exact mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨⟨Z, hZ⟩, hU⟩, hxU⟩
    choose ℋ_out hℋ_out_sub hℋ_out_fin hℋ_out_cov using hex_lift
    exact ⟨ℋ_out, fun k ↦ ⟨hℋ_out_sub k, hℋ_out_fin k⟩,
      fun x ↦ (hevt x).mono fun k hxk ↦ hℋ_out_cov k hxk⟩

private def tri : ℕ → ℕ | 0 => 0 | m + 1 => tri m + (m + 1)

private lemma strictMono_tri : StrictMono tri :=
  strictMono_nat_of_lt_succ fun m ↦ by change tri m < tri m + (m + 1); omega

private lemma exists_mem_tri_Ico (n : ℕ) : ∃ d : ℕ, n ∈ Finset.Ico (tri d) (tri (d + 1)) := by
  induction n with
  | zero => exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by decide⟩⟩
  | succ n ih =>
    rcases ih with ⟨d, hd⟩; obtain ⟨hle, hlt⟩ := Finset.mem_Ico.mp hd
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | _
    · exact ⟨d, Finset.mem_Ico.mpr ⟨by omega, hlt'⟩⟩
    · exact ⟨d + 1, Finset.mem_Ico.mpr ⟨by omega, by change n + 1 < tri (d + 1) + (d + 2); omega⟩⟩

private lemma mem_tri_Ico_unique {n d₁ d₂ : ℕ} (h₁ : n ∈ Finset.Ico (tri d₁) (tri (d₁ + 1)))
    (h₂ : n ∈ Finset.Ico (tri d₂) (tri (d₂ + 1))) : d₁ = d₂ := by
  obtain ⟨_, hlt₁⟩ := Finset.mem_Ico.mp h₁; obtain ⟨_, hlt₂⟩ := Finset.mem_Ico.mp h₂
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hmono : tri (d₁ + 1) ≤ tri d₂ := strictMono_tri.monotone (Nat.succ_le_of_lt hlt); omega
  · rfl
  · have hmono : tri (d₂ + 1) ≤ tri d₁ := strictMono_tri.monotone (Nat.succ_le_of_lt hgt); omega

private lemma exists_finset_common_refinement_gamma {Y : Type*} [TopologicalSpace Y]
    {𝒰 : ℕ → Set (Set Y)} (h𝒰 : ∀ n, 𝒰 n ∈ Topology.gammaOpenCovers Y) :
    ∀ s : Finset ℕ, s.Nonempty →
      ∃ 𝒲 ∈ Topology.gammaOpenCovers Y, ∀ n ∈ s, Topology.IsRefinement 𝒲 (𝒰 n) := by
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨𝒰 a, h𝒰 a, fun n hn ↦ (Finset.mem_singleton.mp hn) ▸ .refl _⟩
  | cons a t _ _ ih =>
    obtain ⟨𝒲₀, h𝒲₀, href₀⟩ := ih
    rw [Topology.gammaOpenCovers_def] at h𝒲₀
    obtain ⟨𝒲, h𝒲, href_a, href_0⟩ := Topology.exists_common_refinement_gammaCoversIn
      (𝒜 := {U : Set Y | IsOpen U}) (fun _ h₁ _ h₂ ↦ h₁.inter h₂)
      (by rw [← Topology.gammaOpenCovers_def]; exact h𝒰 a) h𝒲₀
    refine ⟨𝒲, by rw [Topology.gammaOpenCovers_def]; exact h𝒲, fun n hn ↦ ?_⟩
    rcases Finset.mem_cons.mp hn with rfl | hnt
    · exact href_a
    · exact href_0.trans (href₀ n hnt)

/-- Every $\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$ set satisfies
$\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem IsUidGammaGamma.isS1GammaO {X : Set E} (hX : IsUidGammaGamma X) : IsS1GammaO X := by
  classical
  rw [isUidGammaGamma_iff] at hX; rw [isS1GammaO_iff]; intro 𝒰 h𝒰
  let B : ℕ → Finset ℕ := fun d ↦ Finset.Ico (tri d) (tri (d + 1))
  have hB_card : ∀ d, (B d).card = d + 1 := fun d ↦ by
    rw [Nat.card_Ico]; change tri d + (d + 1) - tri d = d + 1; omega
  choose 𝒲 h𝒲_gam h𝒲_ref using fun d ↦ exists_finset_common_refinement_gamma h𝒰 (B d)
    (Finset.card_pos.mp (by rw [hB_card]; omega))
  let 𝒱 : ℕ → Set (Set X) := fun m ↦ Nat.casesOn m (𝒰 0) 𝒲
  obtain ⟨ℱ, hℱ, hevt⟩ := hX 𝒱 fun m ↦ by
    cases m with | zero => exact h𝒰 0 | succ d => exact h𝒲_gam d
  let Ffin : ℕ → Finset (Set X) := fun d ↦ (hℱ (d + 1)).2.1.toFinset
  have hFfin_card : ∀ d, (Ffin d).card = (B d).card := fun d ↦ by
    rw [← Set.ncard_eq_toFinset_card (ℱ (d + 1)) (hℱ (d + 1)).2.1, (hℱ (d + 1)).2.2, hB_card]
  let eqv : ∀ d, ↥(B d) ≃ ↥(Ffin d) := fun d ↦ Finset.equivOfCardEq (hFfin_card d).symm
  choose blk hblk using exists_mem_tri_Ico
  have hex_U : ∀ n : ℕ, ∃ U ∈ 𝒰 n, (eqv (blk n) ⟨n, hblk n⟩).1 ⊆ U := fun n ↦
    (Topology.isRefinement_iff.mp (h𝒲_ref (blk n) n (hblk n))) _
      ((hℱ (blk n + 1)).1 ((hℱ (blk n + 1)).2.1.mem_toFinset.mp (eqv (blk n) ⟨n, hblk n⟩).2))
  choose U hU_mem hU_sub using hex_U
  refine ⟨U, hU_mem, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hevt x)
  rcases mem_sUnion.mp (hM (M + 1) (Nat.le_succ M)) with ⟨W, hW, hxW⟩
  have hW_fin : W ∈ Ffin M := (hℱ (M + 1)).2.1.mem_toFinset.mpr hW
  let nb := (eqv M).symm ⟨W, hW_fin⟩
  have hW_eq : ∀ d (hd : d = M) (hnb : nb.1 ∈ B d), (eqv d ⟨nb.1, hnb⟩).1 = W := by
    rintro d rfl _; exact congr_arg Subtype.val ((eqv d).apply_symm_apply ⟨W, hW_fin⟩)
  refine mem_iUnion.mpr ⟨nb.1, hU_sub nb.1 ?_⟩
  rwa [hW_eq (blk nb.1) (mem_tri_Ico_unique (hblk nb.1) nb.2) (hblk nb.1)]

/-- Every $\mathsf{S}_1(\Gamma, \Gamma)$ set satisfies
$\mathsf{U}_{\mathrm{id}}(\Gamma, \Gamma)$. -/
theorem IsS1GammaGamma.isUidGammaGamma {X : Set E} (hX : IsS1GammaGamma X) : IsUidGammaGamma X :=
  (hX.isUkGammaGamma Nat.one_pos).isUidGammaGamma Nat.one_pos

/-- Every $\mathsf{S}_1(\Gamma, \Gamma)$ subset of a second-countable space is Hurewicz. -/
theorem IsS1GammaGamma.isHurewiczSet [SecondCountableTopology E] {X : Set E}
    (hX : IsS1GammaGamma X) : IsHurewiczSet X := hX.isUidGammaGamma.isHurewiczSet

/-- Every $\mathsf{S}_1(\Gamma, \Gamma)$ set satisfies $\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem IsS1GammaGamma.isS1GammaO {X : Set E} (hX : IsS1GammaGamma X) : IsS1GammaO X :=
  hX.isUidGammaGamma.isS1GammaO

end GammaSelectionChain
end Papers.arxiv_2406_12609
