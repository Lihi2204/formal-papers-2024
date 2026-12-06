module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.ComponentsAndNBO
public import Papers.arxiv_2403_15595.SolenoidAndCantorSpaces

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.ConnectedComponents

/-!
# Hyperspace Relations, Semi-Local Connectivity, and Indecomposable Continua

Formalizes the hyperspace coincidence, aposyndesis, semi-local connectivity, and indecomposability
results of Section 5 (`main.tex` L836–970) of `arXiv:2403.15595v1` under standard
Lean axioms:

- **Semi-local connectivity and aposyndesis**: `isSemiLocallyConnectedAt_of_mem_ccHyperspace`,
  `equivalencia` (Proposition 5.7), `apossemi`,
  `semiloc`, `ncccc`, `semilocallyn`, `ccnncnaposyndetic`, and
  `nbStar_one_of_nsc_one_of_isAposyndeticAtWith` (Proposition 5.15, `main.tex` L963).
- **Locally connected continua**: `isAposyndeticWith_of_isClosed_of_locallyConnectedSpace`,
  `isAposyndeticWith_of_locallyConnectedSpace`, `localyconnect`, and
  `localyconnectn`.
- **Indecomposable continua**: `composant_eq_of_inter_nonempty`,
  `composant_eq_or_disjoint`, `exists_proper_isContinuum_mem_inter_of_isOpen`,
  `nboHyperspace_eq_singleton_top_of_isIndecomposableSpace`,
  `nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace`,
  `ccHyperspace_eq_singleton_top_of_isIndecomposableSpace`,
  `compactsLeComponents_subset_nbStarHyperspace_of_isIndecomposableSpace`, and `indecompo`.

## Source correspondence & errata

- `arXiv:2403.15595v1`: Theorem 5.1, Corollary 5.2, Note 5.5, Proposition 5.7,
  Theorems 5.9–5.10, Corollaries 5.11–5.13, and Proposition 5.15 (`main.tex` L963–969).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

section SemiLocalConnectivityAndAposyndesis

variable {X : Type*} [TopologicalSpace X]

private lemma isContinuum_union_hr {K L : Set X} (hK : IsContinuum K) (hL : IsContinuum L)
    (hKL : (K ∩ L).Nonempty) : IsContinuum (K ∪ L) :=
  isContinuum_iff.mpr
    ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hL.isCompact,
      hK.nonempty.mono subset_union_left, hK.isPreconnected.union' hKL hL.isPreconnected⟩

private lemma isContinuum_connectedComponentIn_of_isCompact_hr {D : Set X} (hD : IsCompact D)
    {x : X} (hx : x ∈ D) : IsContinuum (connectedComponentIn D x) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  exact isContinuum_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩,
      (connectedComponentIn_eq_image hx) ▸
        isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponentIn_iff.mpr hx⟩

private lemma finite_connectedComponents_compl_univ :
    Finite (ConnectedComponents ↥((univ : Set X)ᶜ)) := by
  have : IsEmpty ↥((univ : Set X)ᶜ) := by
    rw [compl_univ]
    infer_instance
  have : IsEmpty (ConnectedComponents ↥((univ : Set X)ᶜ)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr ‹_›
  exact Finite.of_subsingleton

/-- Every member of `ccHyperspace X i` is a set of semi-local connectivity in a compact
Hausdorff space `X`. -/
theorem isSemiLocallyConnectedAt_of_mem_ccHyperspace [CompactSpace X] [T2Space X]
    {i : ℕ} {A : NonemptyCompacts X} (hA : A ∈ ccHyperspace X i) :
    IsSemiLocallyConnectedAt X (A : Set X) := by
  rw [isSemiLocallyConnectedAt_iff]
  intro U hUo hAU
  by_cases hAu : (A : Set X) = univ
  · have hUu : U = univ := eq_univ_of_univ_subset (hAu ▸ hAU)
    exact ⟨univ, isOpen_univ, subset_univ _, hUu.symm ▸ Subset.rfl,
      finite_connectedComponents_compl_univ⟩
  · obtain ⟨V, hVo, hAV, hVU, -, hVn⟩ := lemacc.mp ⟨hA, hAu⟩ U hUo hAU
    exact ⟨V, hVo, hAV, hVU, ENat.card_lt_top.mp (hVn.trans_lt (WithTop.coe_lt_top i))⟩

/-- Every element in the union of `ccHyperspace X i` (`i ≥ 1`) is a set of semi-local
connectivity in a compact Hausdorff space `X`. -/
theorem equivalencia [CompactSpace X] [T2Space X] {A : NonemptyCompacts X}
    (hA : A ∈ ⋃ (i : ℕ) (_ : 1 ≤ i), ccHyperspace X i) :
    IsSemiLocallyConnectedAt X (A : Set X) :=
  let ⟨_, _, hAi⟩ := mem_iUnion₂.mp hA
  isSemiLocallyConnectedAt_of_mem_ccHyperspace hAi

/-- A compact Hausdorff space `X` is aposyndetic with respect to a nonempty compact subset `A`
if and only if `X` is semi-locally connected at `A`. -/
theorem apossemi [CompactSpace X] [T2Space X] {A : NonemptyCompacts X} :
    IsAposyndeticWith X (A : Set X) ↔ IsSemiLocallyConnectedAt X (A : Set X) := by
  rw [isAposyndeticWith_iff, isSemiLocallyConnectedAt_iff]
  refine ⟨fun hapos U hUo hAU ↦ ?_, fun hslc x hx ↦ ?_⟩
  · have hcov_point : ∀ p ∈ (Uᶜ : Set X),
        ∃ C : Set X, IsContinuum C ∧ C ⊆ (A : Set X)ᶜ ∧ p ∈ interior C :=
      fun p hp ↦ isAposyndeticAtWith_iff.mp (hapos p (compl_subset_compl.mpr hAU hp))
    choose! C hCc hCA hpC using hcov_point
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      hUo.isClosed_compl.isCompact.elim_finite_subcover_image
        (fun p _ ↦ isOpen_interior (s := C p))
        (fun p hp ↦ mem_iUnion₂.mpr ⟨p, hp, hpC p hp⟩)
    refine ⟨(⋃ p ∈ t, C p)ᶜ, ?_, ?_, ?_, ?_⟩
    · exact (ht_fin.isClosed_biUnion fun p hp ↦ (hCc p (ht_sub hp)).isClosed).isOpen_compl
    · refine subset_compl_comm.mp (iUnion₂_subset fun p hp ↦ hCA p (ht_sub hp))
    · refine compl_subset_comm.mp ?_
      exact ht_cov.trans (iUnion₂_mono fun p _ ↦ interior_subset)
    · rw [compl_compl]
      have hcard : ENat.card (ConnectedComponents ↥(⋃ p ∈ t, C p)) ≤ t.ncard :=
        enatCard_connectedComponents_biUnion_le_of_finite ht_fin le_rfl
          fun p hp ↦ (hCc p (ht_sub hp)).isConnected
      exact ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top t.ncard))
  · obtain ⟨U, Ox, hUo, hOxo, hAU, hxOx, hUOx⟩ :=
      normal_separation A.isCompact.isClosed isClosed_singleton (disjoint_singleton_right.mpr hx)
    obtain ⟨V, hVo, hAV, hVU, hVfin⟩ := hslc U hUo hAU
    have hx_int : x ∈ interior (Vᶜ : Set X) := interior_maximal
      (hUOx.symm.subset_compl_right.trans (compl_subset_compl.mpr hVU)) hOxo (hxOx rfl)
    refine isAposyndeticAtWith_iff.mpr ⟨connectedComponentIn (Vᶜ : Set X) x,
      isContinuum_connectedComponentIn_of_isCompact_hr hVo.isClosed_compl.isCompact
        (interior_subset hx_int),
      (connectedComponentIn_subset _ x).trans (compl_subset_compl.mpr hAV),
      mem_interior_connectedComponentIn_of_mem_interior_of_finite hx_int⟩

/-- If a compact Hausdorff space `X` is semi-locally connected at a nonempty compact subset `A`,
then every connected component of `Aᶜ` is open and continuumwise connected. -/
theorem semiloc [CompactSpace X] [T2Space X] {A : NonemptyCompacts X}
    (h : IsSemiLocallyConnectedAt X (A : Set X)) (x : X) :
    IsOpen (connectedComponentIn (A : Set X)ᶜ x) ∧
      IsContinuumwiseConnected ↥(connectedComponentIn (A : Set X)ᶜ x) := by
  have hapos : ∀ z ∈ (A : Set X)ᶜ,
      ∃ E : Set X, IsContinuum E ∧ E ⊆ (A : Set X)ᶜ ∧ z ∈ interior E :=
    fun z hz ↦ isAposyndeticAtWith_iff.mp (isAposyndeticWith_iff.mp (apossemi.mpr h) z hz)
  choose! E hEc hEA hzE using hapos
  let D : Set X := connectedComponentIn (A : Set X)ᶜ x
  have hE_sub_D : ∀ z ∈ D, E z ⊆ D := fun z hz ↦ by
    have hzAc : z ∈ (A : Set X)ᶜ := connectedComponentIn_subset _ x hz
    dsimp only [D]
    rw [connectedComponentIn_eq hz]
    exact (hEc z hzAc).isPreconnected.subset_connectedComponentIn
      (interior_subset (hzE z hzAc)) (hEA z hzAc)
  have hD_open : IsOpen D := isOpen_iff_forall_mem_open.mpr fun z hz ↦
    let hzAc := connectedComponentIn_subset _ x hz
    ⟨interior (E z), interior_subset.trans (hE_sub_D z hz), isOpen_interior, hzE z hzAc⟩
  refine ⟨hD_open, isContinuumwiseConnected_iff.mpr fun a b ↦ ?_⟩
  let Ca : Set X := {z ∈ D | ∃ K : Set X, IsContinuum K ∧ K ⊆ D ∧ a.1 ∈ K ∧ z ∈ interior K}
  have hCa_open : IsOpen Ca :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨_, K, hKc, hKD, haK, hzK⟩ ↦
      ⟨interior K, fun _ hw ↦ ⟨hKD (interior_subset hw), K, hKc, hKD, haK, hw⟩,
        isOpen_interior, hzK⟩
  have hDCa_open : IsOpen (D \ Ca) := isOpen_iff_forall_mem_open.mpr fun z ⟨hzD, hzCa⟩ ↦ by
    have hzAc : z ∈ (A : Set X)ᶜ := connectedComponentIn_subset _ x hzD
    refine ⟨interior (E z), fun w hw ↦ ⟨hE_sub_D z hzD (interior_subset hw), ?_⟩,
      isOpen_interior, hzE z hzAc⟩
    rintro ⟨_, K, hKc, hKD, haK, hwK⟩
    exact hzCa ⟨hzD, K ∪ E z,
      isContinuum_union_hr hKc (hEc z hzAc) ⟨w, interior_subset hwK, interior_subset hw⟩,
      union_subset hKD (hE_sub_D z hzD), Or.inl haK,
      interior_mono subset_union_right (hzE z hzAc)⟩
  have ha_mem_Ca : a.1 ∈ Ca :=
    ⟨a.2, E a.1, hEc a.1 (connectedComponentIn_subset _ x a.2), hE_sub_D a.1 a.2,
      interior_subset (hzE a.1 (connectedComponentIn_subset _ x a.2)),
      hzE a.1 (connectedComponentIn_subset _ x a.2)⟩
  have hdisj : D ∩ (Ca ∩ (D \ Ca)) = ∅ := by
    rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right, inter_empty]
  have hD_sub_Ca : D ⊆ Ca :=
    (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn
      Ca (D \ Ca) hCa_open hDCa_open (fun z hz ↦ by_cases Or.inl fun hzCa ↦ Or.inr ⟨hz, hzCa⟩)
      hdisj).resolve_right fun hsub ↦ (hsub a.2).2 ha_mem_Ca
  obtain ⟨_, K, hKc, hKD, haK, hbK⟩ := hD_sub_Ca b.2
  exact ⟨Subtype.val ⁻¹' K, (isContinuum_preimage_val_iff hKD).mpr hKc, haK,
    mem_preimage.mpr (interior_subset hbK)⟩

private lemma exists_isContinuum_mem_and_mem_interior_of_slc [CompactSpace X] [T2Space X]
    {A : NonemptyCompacts X} (hslc : IsSemiLocallyConnectedAt X (A : Set X)) {b y : X}
    (hb : b ∈ (A : Set X)ᶜ) (hy : y ∈ connectedComponentIn (A : Set X)ᶜ b) :
    ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ b ∈ D ∧ y ∈ interior D := by
  have hyAc : y ∈ (A : Set X)ᶜ := connectedComponentIn_subset _ b hy
  obtain ⟨K', hK', hbK', hyK'⟩ := isContinuumwiseConnected_iff.mp (semiloc hslc b).2
    ⟨b, mem_connectedComponentIn hb⟩ ⟨y, hy⟩
  let K : Set X := Subtype.val '' K'
  have hKc : IsContinuum K := isContinuum_image_val_iff.mpr hK'
  have hKA : K ⊆ (A : Set X)ᶜ :=
    (Subtype.coe_image_subset _ K').trans (connectedComponentIn_subset _ b)
  obtain ⟨Ky, hKyc, hKyA, hy_int⟩ :=
    isAposyndeticAtWith_iff.mp (isAposyndeticWith_iff.mp (apossemi.mpr hslc) y hyAc)
  exact ⟨K ∪ Ky,
    isContinuum_union_hr hKc hKyc ⟨y, ⟨⟨y, hy⟩, hyK', rfl⟩, interior_subset hy_int⟩,
    union_subset hKA hKyA, Or.inl ⟨⟨b, mem_connectedComponentIn hb⟩, hbK', rfl⟩,
    interior_mono subset_union_right hy_int⟩

/-- If `X` is a compact Hausdorff space semi-locally connected at `A` and
`A ∈ ncHyperspace X 1`, then `A ∈ ccHyperspace X 1`. -/
theorem ncccc [CompactSpace X] [T2Space X] {A : NonemptyCompacts X}
    (hslc : IsSemiLocallyConnectedAt X (A : Set X)) (hnc : A ∈ ncHyperspace X 1) :
    A ∈ ccHyperspace X 1 := by
  by_cases hAu : (A : Set X) = univ
  · exact mem_ccHyperspace_iff.mpr (Or.inl hAu)
  · obtain ⟨b, hb⟩ := nonempty_compl.mpr hAu
    have hpre : IsPreconnected (A : Set X)ᶜ :=
      enatCard_connectedComponents_le_one_iff_isPreconnected.mp
        (by simpa only [Nat.cast_one] using mem_ncHyperspace_iff.mp hnc)
    have hcomp_eq : connectedComponentIn (A : Set X)ᶜ b = (A : Set X)ᶜ :=
      hpre.connectedComponentIn hb
    refine mem_ccHyperspace_iff.mpr (Or.inr
      ((isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mpr
        ⟨{b}, singleton_nonempty b, finite_singleton b, singleton_subset_iff.mpr hb,
          (ncard_singleton b).le, fun y hy ↦ ?_⟩))
    obtain ⟨D, hDc, hDA, hbD, hyD⟩ :=
      exists_isContinuum_mem_and_mem_interior_of_slc hslc hb (hcomp_eq.symm ▸ hy)
    exact ⟨D, hDc, hDA, hyD, ⟨b, rfl, hbD⟩⟩

/-- If `X` is a compact Hausdorff space semi-locally connected at `A` and
`A ∈ ncHyperspace X n`, then `A ∈ ccHyperspace X n`. -/
theorem semilocallyn [CompactSpace X] [T2Space X] {n : ℕ} {A : NonemptyCompacts X}
    (hslc : IsSemiLocallyConnectedAt X (A : Set X)) (hnc : A ∈ ncHyperspace X n) :
    A ∈ ccHyperspace X n := by
  classical
  by_cases hAu : (A : Set X) = univ
  · exact mem_ccHyperspace_iff.mpr (Or.inl hAu)
  · obtain ⟨x₀, hx₀⟩ := nonempty_compl.mpr hAu
    have hcard : ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n :=
      mem_ncHyperspace_iff.mp hnc
    have : Finite (ConnectedComponents ↥(A : Set X)ᶜ) :=
      ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top n))
    let _ : Fintype (ConnectedComponents ↥(A : Set X)ᶜ) := Fintype.ofFinite _
    choose rep hrep using ConnectedComponents.surjective_coe (α := ↥(A : Set X)ᶜ)
    let B : Set X := Subtype.val '' range rep
    have hB_ne : B.Nonempty := ⟨(rep (ConnectedComponents.mk ⟨x₀, hx₀⟩)).1,
      ⟨_, ⟨_, rfl⟩, rfl⟩⟩
    have hB_fin : B.Finite := (finite_range rep).image Subtype.val
    have hBS : B ⊆ (A : Set X)ᶜ := Subtype.coe_image_subset _ (range rep)
    have hB_card : B.ncard ≤ n := by
      have h1 : B.ncard ≤ (range rep).ncard := Set.ncard_image_le (finite_range rep)
      have h2 : (range rep).ncard ≤ Fintype.card (ConnectedComponents ↥(A : Set X)ᶜ) := by
        rw [← image_univ]
        exact (Set.ncard_image_le (toFinite univ)).trans (by simp)
      have h3 : Fintype.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n := by
        rw [← Nat.card_eq_fintype_card, ← ENat.toNat_card]
        exact ENat.toNat_le_of_le_natCast hcard
      exact h1.trans (h2.trans h3)
    refine mem_ccHyperspace_iff.mpr (Or.inr
      ((isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mpr
        ⟨B, hB_ne, hB_fin, hBS, hB_card, fun y hy ↦ ?_⟩))
    let c := ConnectedComponents.mk (⟨y, hy⟩ : ↥(A : Set X)ᶜ)
    have hEq : ConnectedComponents.mk (⟨y, hy⟩ : ↥(A : Set X)ᶜ) =
        ConnectedComponents.mk ⟨(rep c).1, (rep c).2⟩ := (hrep c).symm
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hy (rep c).2] at hEq
    obtain ⟨D, hDc, hDA, hbD, hyD⟩ :=
      exists_isContinuum_mem_and_mem_interior_of_slc hslc (rep c).2
        (hEq ▸ mem_connectedComponentIn hy)
    exact ⟨D, hDc, hDA, hyD, ⟨(rep c).1, ⟨rep c, ⟨c, rfl⟩, rfl⟩, hbD⟩⟩

/-- Characterization of `ccHyperspace X n` on a compact Hausdorff space `X`:
`A ∈ ccHyperspace X n` iff `X` is aposyndetic with respect to `A` and `A ∈ ncHyperspace X n`. -/
theorem ccnncnaposyndetic [CompactSpace X] [T2Space X] {n : ℕ} {A : NonemptyCompacts X} :
    A ∈ ccHyperspace X n ↔ IsAposyndeticWith X (A : Set X) ∧ A ∈ ncHyperspace X n :=
  ⟨fun h ↦ ⟨apossemi.mpr (isSemiLocallyConnectedAt_of_mem_ccHyperspace h),
      nonCutHyperspace_nc (X := X) ▸ ccHyperspace_subset_nonCutHyperspace .nc n h⟩,
    fun ⟨hapos, hnc⟩ ↦ semilocallyn (apossemi.mp hapos) hnc⟩

/-- Every compact Hausdorff locally connected space is aposyndetic with respect to every closed
subset. -/
theorem isAposyndeticWith_of_isClosed_of_locallyConnectedSpace [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] {A : Set X} (hA : IsClosed A) : IsAposyndeticWith X A := by
  rw [isAposyndeticWith_iff]
  intro p hp
  obtain ⟨U, W, hUo, hWo, hAU, hpW, hUW⟩ :=
    normal_separation hA isClosed_singleton (disjoint_singleton_right.mpr hp)
  have hWU : W ⊆ Uᶜ := hUW.symm.subset_compl_right
  have hUcompl_sub : Uᶜ ⊆ Aᶜ := compl_subset_compl.mpr hAU
  obtain ⟨V, hVW, hVo, hpV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹_› p W (hWo.mem_nhds (hpW rfl))
  exact isAposyndeticAtWith_iff.mpr ⟨closure V, IsContinuum.of_closure hVc,
    (closure_minimal (hVW.trans hWU) hUo.isClosed_compl).trans hUcompl_sub,
    interior_maximal subset_closure hVo hpV⟩

/-- Every compact Hausdorff locally connected space is aposyndetic with respect to every
nonempty compact subset. -/
theorem isAposyndeticWith_of_locallyConnectedSpace [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] (A : NonemptyCompacts X) : IsAposyndeticWith X (A : Set X) :=
  isAposyndeticWith_of_isClosed_of_locallyConnectedSpace A.isCompact.isClosed

/-- In a compact Hausdorff locally connected space `X`, `ncHyperspace X 1 = ccHyperspace X 1`. -/
theorem localyconnect [CompactSpace X] [T2Space X] [LocallyConnectedSpace X] :
    ncHyperspace X 1 = ccHyperspace X 1 := by
  ext A
  rw [ccnncnaposyndetic]
  exact ⟨fun h ↦ ⟨isAposyndeticWith_of_locallyConnectedSpace A, h⟩, And.right⟩

/-- In a compact Hausdorff locally connected space `X`, `ccHyperspace X n = ncHyperspace X n`
for every `n : ℕ`. -/
theorem localyconnectn [CompactSpace X] [T2Space X] [LocallyConnectedSpace X] (n : ℕ) :
    ccHyperspace X n = ncHyperspace X n :=
  nonCutHyperspace_cc (X := X) ▸ h1_eq_nc1 (H := .cc)
    ((nonCutHyperspace_cc (X := X)).symm ▸ localyconnect.symm) n

/-- In a Hausdorff space `X`, if `A ∈ nscHyperspace X 1` and `X` is aposyndetic at some
`p ∈ Aᶜ` with respect to `A`, then `A ∈ nbStarHyperspace X 1`. -/
theorem nbStar_one_of_nsc_one_of_isAposyndeticAtWith [T2Space X] {A : NonemptyCompacts X}
    (hA : A ∈ nscHyperspace X 1) {p : X} (hp : p ∈ (A : Set X)ᶜ)
    (hapos : IsAposyndeticAtWith X p (A : Set X)) : A ∈ nbStarHyperspace X 1 := by
  have hAo : IsOpen (A : Set X)ᶜ := A.isCompact.isClosed.isOpen_compl
  have hAu : (A : Set X) ≠ univ := fun h ↦ by rw [h, compl_univ] at hp; exact hp
  obtain ⟨-, hQ6⟩ :=
    (isDegQ6_subtype_iff_of_isOpen hAo).mp ((mem_nscHyperspace_iff.mp hA).resolve_left hAu)
  obtain ⟨C, hCc, hCA, hpC⟩ := isAposyndeticAtWith_iff.mp hapos
  refine mem_nbStarHyperspace_iff.mpr (Or.inr
    ((isDegQ4_subtype_iff_of_isOpen hAo).mpr
      ⟨{p}, singleton_nonempty p, finite_singleton p, singleton_subset_iff.mpr hp,
        (ncard_singleton p).le, fun U hUo hUne hUA ↦ ?_⟩))
  obtain ⟨D, hDne, hDc, hDA, hDcard, hDhit⟩ := hQ6 ![U, interior C]
    (Fin.forall_fin_two.mpr ⟨⟨hUo, hUne, hUA⟩,
      isOpen_interior, ⟨p, hpC⟩, interior_subset.trans hCA⟩)
  have hDcont : IsContinuum D := ⟨hDne, hDc, hDne,
    enatCard_connectedComponents_le_one_iff_isPreconnected.mp
      (by simpa only [Nat.cast_one] using hDcard)⟩
  obtain ⟨q, hqD, hqC⟩ := hDhit 1
  exact ⟨C ∪ D, isContinuum_union_hr hCc hDcont ⟨q, interior_subset hqC, hqD⟩,
    union_subset hCA hDA, ⟨p, rfl, Or.inl (interior_subset hpC)⟩,
    (hDhit 0).mono (inter_subset_inter_left U subset_union_right)⟩

end SemiLocalConnectivityAndAposyndesis

section IndecomposableContinua

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma singleton_ne_univ_of_nontrivial_hr [Nontrivial X] (p : X) :
    ({p} : Set X) ≠ univ := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((mem_singleton_iff.mp (h ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (h ▸ mem_univ b)).symm)

private lemma mem_composant_self [Nontrivial X] (p : X) : p ∈ composant X p :=
  mem_composant_iff.mpr ⟨{p}, ⟨singleton_nonempty p, isCompact_singleton, isConnected_singleton⟩,
    singleton_ne_univ_of_nontrivial_hr p, rfl, rfl⟩

/-- In an indecomposable continuum, intersecting composants coincide. -/
theorem composant_eq_of_inter_nonempty [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hX : IsIndecomposableSpace X) {p₁ p₂ : X}
    (hinter : (composant X p₁ ∩ composant X p₂).Nonempty) :
    composant X p₁ = composant X p₂ := by
  have hnotdec : ¬ IsDecomposableSpace X :=
    isIndecomposableSpace_iff_not_isDecomposableSpace.mp hX
  obtain ⟨q, hq₁, hq₂⟩ := hinter
  obtain ⟨K₁, hK₁, hK₁_ne, hp₁K₁, hqK₁⟩ := mem_composant_iff.mp hq₁
  obtain ⟨K₂, hK₂, hK₂_ne, hp₂K₂, hqK₂⟩ := mem_composant_iff.mp hq₂
  have hK₁₂ : IsContinuum (K₁ ∪ K₂) := isContinuum_union_hr hK₁ hK₂ ⟨q, hqK₁, hqK₂⟩
  have hK₁₂_ne : K₁ ∪ K₂ ≠ univ := fun h ↦
    hnotdec (isDecomposableSpace_iff.mpr ⟨K₁, K₂, hK₁, hK₂, hK₁_ne, hK₂_ne, h⟩)
  have hsub : ∀ {a b : X}, a ∈ K₁ ∪ K₂ → b ∈ K₁ ∪ K₂ → composant X a ⊆ composant X b := by
    intro a b ha hb r hr
    obtain ⟨L, hL, hL_ne, haL, hrL⟩ := mem_composant_iff.mp hr
    have hML_ne : (K₁ ∪ K₂) ∪ L ≠ univ := fun h ↦
      hnotdec (isDecomposableSpace_iff.mpr ⟨K₁ ∪ K₂, L, hK₁₂, hL, hK₁₂_ne, hL_ne, h⟩)
    exact mem_composant_iff.mpr ⟨(K₁ ∪ K₂) ∪ L,
      isContinuum_union_hr hK₁₂ hL ⟨a, ha, haL⟩, hML_ne, Or.inl hb, Or.inr hrL⟩
  exact Subset.antisymm (hsub (Or.inl hp₁K₁) (Or.inr hp₂K₂)) (hsub (Or.inr hp₂K₂) (Or.inl hp₁K₁))

/-- In an indecomposable continuum, any two composants are either disjoint or equal. -/
theorem composant_eq_or_disjoint [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (hX : IsIndecomposableSpace X) (p₁ p₂ : X) :
    Disjoint (composant X p₁) (composant X p₂) ∨ composant X p₁ = composant X p₂ :=
  or_iff_not_imp_left.mpr fun hnd ↦
    composant_eq_of_inter_nonempty hX (not_disjoint_iff_nonempty_inter.mp hnd)

/-- In a nontrivial continuum `X`, every point `b` lies in a proper subcontinuum meeting any
prescribed nonempty open set `U`. -/
theorem exists_proper_isContinuum_mem_inter_of_isOpen [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [Nontrivial X] (b : X) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ D : Set X, IsContinuum D ∧ D ≠ univ ∧ b ∈ D ∧ (D ∩ U).Nonempty := by
  by_cases hbU : b ∈ U
  · exact ⟨{b}, ⟨singleton_nonempty b, isCompact_singleton, isConnected_singleton⟩,
      singleton_ne_univ_of_nontrivial_hr b, rfl, b, rfl, hbU⟩
  · obtain ⟨u, huU⟩ := hUne
    obtain ⟨W, V, hWo, hVo, huW, hUcV, hWV⟩ :=
      normal_separation isClosed_singleton hUo.isClosed_compl
        (disjoint_singleton_left.mpr (notMem_compl_iff.mpr huU))
    have hWU : W ⊆ U := hWV.subset_compl_right.trans (compl_subset_comm.mp hUcV)
    have hclW : closure W ⊆ U :=
      (closure_minimal hWV.subset_compl_right hVo.isClosed_compl).trans
        (compl_subset_comm.mp hUcV)
    have hbWc : b ∈ Wᶜ := fun hbW ↦ hbU (hWU hbW)
    have hWc_ne : Wᶜ ≠ univ := fun h ↦ (h ▸ mem_univ u) (huW rfl)
    obtain ⟨y, hyD, hyfr⟩ :=
      exists_mem_connectedComponentIn_inter_frontier hWo.isClosed_compl hWc_ne hbWc
    rw [frontier_compl] at hyfr
    exact ⟨connectedComponentIn Wᶜ b,
      isContinuum_connectedComponentIn_of_isCompact_hr hWo.isClosed_compl.isCompact hbWc,
      fun hDu ↦ (connectedComponentIn_subset Wᶜ b) (hDu.symm ▸ mem_univ u) (huW rfl),
      mem_connectedComponentIn hbWc,
      ⟨y, hyD, hclW (frontier_subset_closure hyfr)⟩⟩

/-- For an indecomposable Hausdorff continuum `X`, `nboHyperspace X n = {⊤}` for every `n`. -/
theorem nboHyperspace_eq_singleton_top_of_isIndecomposableSpace [CompactSpace X]
    [ConnectedSpace X] [T2Space X] (hX : IsIndecomposableSpace X) (n : ℕ) :
    nboHyperspace X n = {⊤} := by
  obtain ⟨-, -, hind⟩ := isIndecomposableSpace_iff.mp hX
  refine Subset.antisymm (fun A hA ↦ mem_singleton_iff.mpr (by_contra fun hAne ↦ ?_))
    (singleton_subset_iff.mpr top_mem_nboHyperspace)
  have hAu : (A : Set X) ≠ univ := fun h ↦
    hAne (SetLike.coe_injective (h.trans NonemptyCompacts.coe_top.symm))
  obtain ⟨D, -, hDc, hDA, hDn, hhit⟩ := lemanbo.mp hA {(A : Set X)ᶜ} (finite_singleton _)
    (singleton_nonempty _)
    (by simp [A.isCompact.isClosed.isOpen_compl, nonempty_compl.mpr hAu])
  obtain ⟨x, hxD, -⟩ := hhit _ rfl
  have : Finite (ConnectedComponents D) :=
    ENat.card_lt_top.mp (hDn.trans_lt (WithTop.coe_lt_top n))
  let K : Set X := connectedComponentIn D x
  have hKc : IsContinuum K :=
    isContinuum_connectedComponentIn_of_isCompact_hr hDc (interior_subset hxD)
  obtain ⟨a, ha⟩ := A.nonempty
  have hKu : K ≠ univ := fun h ↦
    hDA (connectedComponentIn_subset D x (show a ∈ K from h.symm ▸ mem_univ a)) ha
  have hxK : x ∈ interior K := mem_interior_connectedComponentIn_of_mem_interior_of_finite hxD
  rw [hind K hKc hKu] at hxK
  exact hxK

/-- For an indecomposable Hausdorff continuum `X`, `ccHyperspace X n = {⊤}` for every `n`. -/
theorem ccHyperspace_eq_singleton_top_of_isIndecomposableSpace [CompactSpace X] [ConnectedSpace X]
    [T2Space X] (hX : IsIndecomposableSpace X) (n : ℕ) : ccHyperspace X n = {⊤} :=
  Subset.antisymm
    (ccHyperspace_subset_nboHyperspace.trans
      (nboHyperspace_eq_singleton_top_of_isIndecomposableSpace hX n).le)
    (singleton_subset_iff.mpr top_mem_ccHyperspace)

/-- For an indecomposable second-countable Hausdorff continuum `X`, `nwcHyperspace X n = {⊤}` for
every `n`. -/
theorem nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace [CompactSpace X]
    [ConnectedSpace X] [T2Space X] [SecondCountableTopology X] (hX : IsIndecomposableSpace X)
    (n : ℕ) : nwcHyperspace X n = {⊤} := by
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  refine Subset.antisymm (fun A hA ↦ mem_singleton_iff.mpr (by_contra fun hAne ↦ ?_))
    (singleton_subset_iff.mpr top_mem_nwcHyperspace)
  have hAu : (A : Set X) ≠ univ := fun h ↦
    hAne (SetLike.coe_injective (h.trans NonemptyCompacts.coe_top.symm))
  obtain ⟨B, -, hBfin, -, -, hB⟩ :=
    isDegQ2_subtype_iff.mp ((mem_nwcHyperspace_iff.mp hA).resolve_left hAu)
  obtain ⟨a, ha⟩ := A.nonempty
  have hsub : (A : Set X)ᶜ ⊆ ⋃ b ∈ B, composant X b := fun x hx ↦ by
    obtain ⟨D, hDc, hDA, hxD, b, hbB, hbD⟩ := hB x hx
    exact mem_iUnion₂.mpr ⟨b, hbB, mem_composant_iff.mpr
      ⟨D, hDc, fun h ↦ hDA (h.symm ▸ mem_univ a) ha, hbD, hxD⟩⟩
  have hmeagre : IsMeagre (A : Set X)ᶜ :=
    (isMeagre_biUnion hBfin.countable fun b _ ↦
      isMeagre_composant_of_isIndecomposableSpace hX b).mono hsub
  exact not_isMeagre_of_isOpen A.isCompact.isClosed.isOpen_compl
    (nonempty_compl.mpr hAu) hmeagre

/-- For an indecomposable second-countable Hausdorff continuum `X`, `compactsLeComponents X n` is
contained in `nbStarHyperspace X n` for every `n : ℕ`. -/
theorem compactsLeComponents_subset_nbStarHyperspace_of_isIndecomposableSpace [T2Space X]
    [SecondCountableTopology X] (hX : IsIndecomposableSpace X) (n : ℕ) :
    compactsLeComponents X n ⊆ nbStarHyperspace X n := by
  obtain ⟨hcomp, hconn, -⟩ := isIndecomposableSpace_iff.mp hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · intro A hA
    by_cases hnt : Nontrivial X
    · by_cases hAu : (A : Set X) = univ
      · exact mem_nbStarHyperspace_iff.mpr (Or.inl hAu)
      · have hcard : ENat.card (ConnectedComponents ↥(A : Set X)) ≤ n :=
          mem_compactsLeComponents_iff.mp hA
        have : Finite (ConnectedComponents ↥(A : Set X)) :=
          ENat.card_lt_top.mp (hcard.trans_lt (WithTop.coe_lt_top n))
        let _ : Countable (ConnectedComponents ↥(A : Set X)) := Finite.to_countable
        choose rep hrep using ConnectedComponents.surjective_coe (α := ↥(A : Set X))
        have hA_sub : (A : Set X) ⊆ ⋃ c : ConnectedComponents ↥(A : Set X),
            composant X (rep c).1 := fun x hx ↦ by
          let c := ConnectedComponents.mk (⟨x, hx⟩ : ↥(A : Set X))
          have hEq : ConnectedComponents.mk (⟨x, hx⟩ : ↥(A : Set X)) =
              ConnectedComponents.mk ⟨(rep c).1, (rep c).2⟩ := (hrep c).symm
          rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx (rep c).2] at hEq
          have hx_comp : x ∈ connectedComponentIn (A : Set X) (rep c).1 :=
            hEq ▸ mem_connectedComponentIn hx
          exact mem_iUnion.mpr ⟨c, mem_composant_iff.mpr
            ⟨connectedComponentIn (A : Set X) (rep c).1,
              isContinuum_connectedComponentIn_of_isCompact_hr A.isCompact (rep c).2,
              fun h ↦ hAu (eq_univ_of_univ_subset (h ▸ connectedComponentIn_subset _ _)),
              mem_connectedComponentIn (rep c).2, hx_comp⟩⟩
        have hU_meagre :
            IsMeagre (⋃ c : ConnectedComponents ↥(A : Set X), composant X (rep c).1) :=
          isMeagre_iUnion fun c ↦ isMeagre_composant_of_isIndecomposableSpace hX (rep c).1
        have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
        obtain ⟨b, -, hb_not⟩ := not_subset.mp fun hsub : univ ⊆ _ ↦
          not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hU_meagre.mono hsub)
        have hcomp_disj : Disjoint (composant X b) (A : Set X) :=
          disjoint_left.mpr fun y hyb hyA ↦ by
            obtain ⟨c, hyc⟩ := mem_iUnion.mp (hA_sub hyA)
            have hEq := composant_eq_of_inter_nonempty hX ⟨y, hyb, hyc⟩
            exact hb_not (mem_iUnion.mpr ⟨c, hEq ▸ mem_composant_self b⟩)
        have hbAc : b ∈ (A : Set X)ᶜ := fun hbA ↦
          disjoint_left.mp hcomp_disj (mem_composant_self b) hbA
        have hnb1 : A ∈ nbStarHyperspace X 1 := mem_nbStarHyperspace_iff.mpr <| Or.inr <|
          (isDegQ4_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mpr
            ⟨{b}, singleton_nonempty b, finite_singleton b, singleton_subset_iff.mpr hbAc,
              (ncard_singleton b).le, fun U hUo hUne _ ↦ by
                obtain ⟨D, hDc, hDu, hbD, hDU⟩ :=
                  exists_proper_isContinuum_mem_inter_of_isOpen b hUo hUne
                have hDA : D ⊆ (A : Set X)ᶜ := fun z hzD ↦
                  disjoint_left.mp hcomp_disj (mem_composant_iff.mpr ⟨D, hDc, hDu, hbD, hzD⟩)
                exact ⟨D, hDc, hDA, ⟨b, rfl, hbD⟩, hDU⟩⟩
        rw [← nonCutHyperspace_nbStar (X := X)]
        exact nonCutHyperspace_mono .nbStar hn (nonCutHyperspace_nbStar (X := X) ▸ hnb1)
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨a, ha⟩ := A.nonempty
      exact mem_nbStarHyperspace_iff.mpr
        (Or.inl (eq_univ_of_forall fun x ↦ Subsingleton.elim x a ▸ ha))

/-- For an indecomposable second-countable Hausdorff continuum `X` and every `n : ℕ`,
`ccHyperspace X n = {⊤}`, `nwcHyperspace X n = {⊤}`, `nboHyperspace X n = {⊤}`, and
`compactsLeComponents X n ⊆ nbStarHyperspace X n`. -/
theorem indecompo [CompactSpace X] [ConnectedSpace X] [T2Space X] [SecondCountableTopology X]
    (hX : IsIndecomposableSpace X) (n : ℕ) :
    ccHyperspace X n = {⊤} ∧ nwcHyperspace X n = {⊤} ∧ nboHyperspace X n = {⊤} ∧
      compactsLeComponents X n ⊆ nbStarHyperspace X n :=
  ⟨ccHyperspace_eq_singleton_top_of_isIndecomposableSpace hX n,
    nwcHyperspace_eq_singleton_top_of_isIndecomposableSpace hX n,
    nboHyperspace_eq_singleton_top_of_isIndecomposableSpace hX n,
    compactsLeComponents_subset_nbStarHyperspace_of_isIndecomposableSpace hX n⟩

end IndecomposableContinua

end Papers.arxiv_2403_15595
