module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some properties of selectively
   star-ccc spaces", arXiv:2409.15726, https://arxiv.org/abs/2409.15726. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2409_15726.Defs

import PaperLib.SetTheory.Descriptive.BernsteinSet
import PaperLib.Topology.Compactness.NowhereLocallyConstant
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Perfect

/-!
# Ordinal, Isbell–Mrówka, and Product Examples for Selectively Star-CCC Spaces

This module formalizes under standard Lean axioms the ordinal, Isbell–Mrówka $\Psi(\omega)$, and
product counterexamples from Sections 1 and 3 of Yuan Sun, *Some properties of selectively
star-ccc spaces* (`arXiv:2409.15726`).

## Main declarations

- `isStronglyStarLindelof_one_of_countablyCompactSpace`, `hasDCCC_of_feeblyCompactSpace`,
  `isSelectivelyCCC_of_countable_dense_isolated`: general sufficient conditions for strongly
  $1$-star-Lindelöf, DCCC, and selectively ccc spaces.
- `isSelectivelyStarCCC_one_firstUncountableOrdinal`,
  `not_isSelectivelyCCC_firstUncountableOrdinal`, `hasDCCC_firstUncountableOrdinal`,
  `not_hasCCC_firstUncountableOrdinal`, `isStronglyStarLindelof_one_firstUncountableOrdinal`,
  `not_isWeaklyLindelof_firstUncountableOrdinal`, `not_lindelofSpace_firstUncountableOrdinal_prop`,
  `firstUncountableOrdinal_example_properties`: distinguishing properties of $[0, \omega_1)$.
- `PsiOmega`, `t2Space_psiOmega`, `firstCountableTopology_psiOmega`, `separableSpace_psiOmega`,
  `locallyCompactSpace_psiOmega`, `isClosed_and_discrete_and_not_countable_rem_psiOmega`,
  `isSelectivelyCCC_psiOmega`, `isSelectivelyStarCCC_one_psiOmega`,
  `not_lindelofSpace_psiOmega`, `not_countablyCompactSpace_psiOmega`, `psiOmega_example_properties`:
  the Isbell–Mrówka space $\Psi(\omega)$ over a continuum-sized MAD family on $\mathbb{N}$.
- `OrdinalCompactProduct`,
  `exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`,
  `exists_t35Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`:
  the ordinal product $[0, \omega_1) \times [0, \omega_1]$ witnessing a Hausdorff (and Tychonoff)
  strongly $1$-star-Lindelöf space that is not selectively $1$-star-ccc.
- `DiscreteMadIndex`, `CompactMadFan`, `not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan`,
  `exists_not_isSelectivelyStarCCC_one_prod_compactSpace`,
  `exists_isSelectivelyStarCCC_one_prod_lindelofSpace_not_isSelectivelyStarCCC_one`,
  `exists_t35Space_hasDCCC_not_isSelectivelyStarCCC_one`,
  `exists_t35Space_isSelectivelyStarCCC_two_not_ssl_not_one`:
  the product $\Psi(\omega) \times (\kappa \cup \{\infty\})$ of $\Psi(\omega)$ with a compact fan.
- `michaelCantorTopology`, `MichaelCantor`,
  `exists_t35Space_lindelofSpace_prod_not_isSelectivelyStarCCC_one`:
  Michael-type Cantor modifications over disjoint Bernstein sets whose product is not selectively
  $1$-star-ccc.

## Source correspondence

- Section 1 (`main.tex`, lines 116–140):
  - Theorem 1.10(2c): `exists_t35Space_hasDCCC_not_isSelectivelyStarCCC_one`.
  - Theorem 1.10(3):
    `exists_t35Space_isSelectivelyStarCCC_two_not_ssl_not_one`.
  - Theorem 1.10(4a):
    `exists_isSelectivelyStarCCC_one_prod_lindelofSpace_not_isSelectivelyStarCCC_one`.
  - Theorem 1.10(4b):
    `exists_t35Space_lindelofSpace_prod_not_isSelectivelyStarCCC_one`.
- Section 3 (`main.tex`, lines 216–263 and 292–305):
  - Example 3.1: `isSelectivelyStarCCC_one_firstUncountableOrdinal`,
    `not_isSelectivelyCCC_firstUncountableOrdinal`, `hasDCCC_firstUncountableOrdinal`,
    `not_hasCCC_firstUncountableOrdinal`, `isStronglyStarLindelof_one_firstUncountableOrdinal`,
    `not_isWeaklyLindelof_firstUncountableOrdinal`,
    `not_lindelofSpace_firstUncountableOrdinal_prop`,
    `firstUncountableOrdinal_example_properties`.
  - Example 3.2: `PsiOmega`, `t2Space_psiOmega`,
    `firstCountableTopology_psiOmega`, `separableSpace_psiOmega`, `locallyCompactSpace_psiOmega`,
    `isClosed_and_discrete_and_not_countable_rem_psiOmega`, `isSelectivelyCCC_psiOmega`,
    `isSelectivelyStarCCC_one_psiOmega`, `not_lindelofSpace_psiOmega`,
    `not_countablyCompactSpace_psiOmega`, `psiOmega_example_properties`.
  - Example 3.3:
    `exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`,
    `exists_t35Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one`.
  - Example 3.5:
    `not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan`,
    `exists_not_isSelectivelyStarCCC_one_prod_compactSpace`,
    `exists_not_isStronglyStarLindelof_one_prod_compactSpace`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace Cardinal
open scoped OnePoint

namespace Papers.arxiv_2409_15726

/-! ### General sufficient criteria -/

section GeneralHelpers

/-- Every countably compact topological space is strongly $1$-star-Lindelöf. -/
theorem isStronglyStarLindelof_one_of_countablyCompactSpace {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : IsStronglyStarLindelof 1 X := by
  rw [isStronglyStarLindelof_iff]
  intro 𝒰 h𝒰
  by_contra! hno
  have hno' : ∀ S : Set X, S.Countable → ∃ y : X, y ∉ Topology.starOf S 𝒰 := fun S hS ↦ by
    have hne : Topology.starOf S 𝒰 ≠ Set.univ := by
      rw [← iteratedStar_one]
      exact hno S hS
    by_contra! hall
    exact hne (eq_univ_iff_forall.mpr hall)
  let pick : {S : Set X // S.Countable} → X := fun s ↦ (hno' s.1 s.2).choose
  let st : ℕ → {S : Set X // S.Countable} :=
    Nat.rec ⟨∅, countable_empty⟩ fun _ s ↦ ⟨insert (pick s) s.1, s.2.insert (pick s)⟩
  let x : ℕ → X := fun n ↦ pick (st n)
  have hx_notMem : ∀ n, x n ∉ Topology.starOf (st n).1 𝒰 :=
    fun n ↦ (hno' (st n).1 (st n).2).choose_spec
  have hst_mono : ∀ {m n : ℕ}, m ≤ n → (st m).1 ⊆ (st n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step _ _ ih => exact ih.trans (subset_insert _ _)
  have hx_mem_lt : ∀ {m n : ℕ}, m < n → x m ∈ (st n).1 := fun hlt ↦
    hst_mono (Nat.succ_le_of_lt hlt) (mem_insert _ _)
  obtain ⟨z, -, hz⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨U, hU𝒰, hzU⟩ := mem_sUnion.mp (h𝒰.sUnion_eq_univ.symm ▸ mem_univ z)
  have hfreq : ∃ᶠ n in atTop, x n ∈ U :=
    mapClusterPt_iff_frequently.mp hz U ((h𝒰.isOpen hU𝒰).mem_nhds hzU)
  obtain ⟨k₀, -, hk₀U⟩ := frequently_atTop.mp hfreq 0
  obtain ⟨k₁, hk₁_ge, hk₁U⟩ := frequently_atTop.mp hfreq (k₀ + 1)
  exact hx_notMem k₁ (Topology.mem_starOf.mpr
    ⟨U, hU𝒰, ⟨x k₀, hk₀U, hx_mem_lt (Nat.lt_of_succ_le hk₁_ge)⟩, hk₁U⟩)

/-- Every feebly compact topological space satisfies the discrete countable chain condition
(DCCC). -/
theorem hasDCCC_of_feeblyCompactSpace {X : Type*} [TopologicalSpace X]
    [FeeblyCompactSpace X] : HasDCCC X := by
  rw [hasDCCC_iff]; intro 𝒟 h𝒟
  have hfin : {D : 𝒟 | (D : Set X).Nonempty}.Finite :=
    FeeblyCompactSpace.finite_nonempty_of_locallyFinite
      (fun D : 𝒟 ↦ h𝒟.isOpen D.2) h𝒟.locallyFinite
  have huniv : (Set.univ : Set 𝒟).Finite := hfin.subset fun D _ ↦ h𝒟.nonempty D.2
  have himg : (Subtype.val : 𝒟 → Set X) '' (Set.univ : Set 𝒟) = 𝒟 := by
    rw [image_univ, Subtype.range_coe]
  exact (himg ▸ huniv.image Subtype.val).countable

/-- Every topological space admitting a nonempty countable dense subset of isolated points is
selectively ccc. -/
theorem isSelectivelyCCC_of_countable_dense_isolated {X : Type*} [TopologicalSpace X]
    {D : Set X} (hcnt : D.Countable) (hdne : D.Nonempty) (hdense : Dense D)
    (hiso : ∀ d ∈ D, IsOpen ({d} : Set X)) : IsSelectivelyCCC X := by
  rw [isSelectivelyCCC_iff]; intro 𝒜 h𝒜
  obtain ⟨d, rfl⟩ := hcnt.exists_eq_range hdne
  have hpick : ∀ n : ℕ, ∃ A ∈ 𝒜 n, d n ∈ A := fun n ↦ by
    obtain ⟨y, hy_eq, hy𝒜⟩ := dense_iff_inter_open.mp (h𝒜 n).dense_sUnion {d n}
      (hiso (d n) (mem_range_self n)) (singleton_nonempty (d n))
    obtain ⟨A, hA𝒜, hyA⟩ := mem_sUnion.mp hy𝒜
    exact ⟨A, hA𝒜, (mem_singleton_iff.mp hy_eq) ▸ hyA⟩
  choose A hA_mem hdA using hpick
  refine ⟨A, hA_mem, ?_⟩
  have hsub : Set.range d ⊆ ⋃ n, A n := by rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, hdA n⟩
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)

end GeneralHelpers

/-! ### Countable ordinal space $[0, \omega_1)$ -/

section FirstUncountableOrdinalExample

private lemma zero_lt_omega_one : (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1

private noncomputable def zeroOrd : TopologicalSpace.FirstUncountableOrdinal :=
  ⟨0, zero_lt_omega_one⟩

private noncomputable def succOrd (x : TopologicalSpace.FirstUncountableOrdinal) :
    TopologicalSpace.FirstUncountableOrdinal :=
  ⟨Order.succ x.1, (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt x.2⟩

private lemma zeroOrd_le (x : TopologicalSpace.FirstUncountableOrdinal) : zeroOrd ≤ x := by
  change (0 : Ordinal.{0}) ≤ x.1; exact zero_le

private lemma lt_succOrd_iff {x y : TopologicalSpace.FirstUncountableOrdinal} :
    y < succOrd x ↔ y ≤ x := by
  change y.1 < Order.succ x.1 ↔ y.1 ≤ x.1; exact Order.lt_succ_iff

private lemma lt_succOrd_self (x : TopologicalSpace.FirstUncountableOrdinal) : x < succOrd x :=
  lt_succOrd_iff.mpr le_rfl

private lemma Iic_eq_Iio_succOrd (x : TopologicalSpace.FirstUncountableOrdinal) :
    Set.Iic x = Set.Iio (succOrd x) := by
  ext y; rw [mem_Iic, mem_Iio]; exact lt_succOrd_iff.symm

private lemma isOpen_Iic_firstUncountableOrdinal (x : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen (Set.Iic x) := by
  rw [Iic_eq_Iio_succOrd]; exact isOpen_Iio

private lemma isOpen_singleton_zeroOrd :
    IsOpen ({zeroOrd} : Set TopologicalSpace.FirstUncountableOrdinal) := by
  have heq : ({zeroOrd} : Set TopologicalSpace.FirstUncountableOrdinal) = Set.Iic zeroOrd := by
    ext y; rw [mem_singleton_iff, mem_Iic]
    exact ⟨fun hy ↦ hy.le, fun hy ↦ le_antisymm hy (zeroOrd_le y)⟩
  rw [heq]; exact isOpen_Iic_firstUncountableOrdinal zeroOrd

private def isolatedOrdinals : Set TopologicalSpace.FirstUncountableOrdinal :=
  {x | IsOpen ({x} : Set TopologicalSpace.FirstUncountableOrdinal)}

private lemma dense_isolatedOrdinals : Dense isolatedOrdinals := by
  refine dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_
  let m : TopologicalSpace.FirstUncountableOrdinal := WellFounded.min wellFounded_lt U hUne
  have hmU : m ∈ U := WellFounded.min_mem wellFounded_lt U hUne
  have hmin : ∀ y ∈ U, m ≤ y := fun y hy ↦
    not_lt.mp (WellFounded.not_lt_min wellFounded_lt U hy)
  have hsing : ({m} : Set TopologicalSpace.FirstUncountableOrdinal) = U ∩ Set.Iic m := by
    ext y; rw [mem_singleton_iff, mem_inter_iff, mem_Iic]
    exact ⟨fun hy ↦ by rw [hy]; exact ⟨hmU, le_rfl⟩,
      fun ⟨hyU, hyle⟩ ↦ le_antisymm hyle (hmin y hyU)⟩
  have hmo : IsOpen ({m} : Set TopologicalSpace.FirstUncountableOrdinal) := by
    rw [hsing]; exact hUo.inter (isOpen_Iic_firstUncountableOrdinal m)
  exact ⟨m, hmU, hmo⟩

private lemma countable_Iic_firstUncountableOrdinal
    (β : TopologicalSpace.FirstUncountableOrdinal) : (Set.Iic β).Countable := by
  let b : Ordinal.{0} := β.1
  have hsucc : Order.succ b < (Cardinal.aleph 1 : Cardinal.{0}).ord := (succOrd β).2
  have hcard : (Order.succ b).card ≤ Cardinal.aleph0 := by
    have hlt : (Order.succ b).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hsucc
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  have hmk : Cardinal.mk ↥(Set.Iio (Order.succ b)) ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]; exact hcard
  let f : ↥(Set.Iic β) → ↥(Set.Iio (Order.succ b)) :=
    fun y ↦ ⟨y.1.1, mem_Iio.mpr (Order.lt_succ_of_le (mem_Iic.mp y.2))⟩
  have hf : Injective f := fun _ _ hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  have hle : Cardinal.mk ↥(Set.Iic β) ≤ Cardinal.aleph0 :=
    (Cardinal.mk_le_of_injective hf).trans (hmk.trans_eq Cardinal.lift_aleph0)
  have : Countable ↥(Set.Iic β) := Cardinal.mk_le_aleph0_iff.mp hle
  exact Set.to_countable (Set.Iic β)

private lemma exists_upper_bound_of_countable
    {S : Set TopologicalSpace.FirstUncountableOrdinal} (hS : S.Countable) :
    ∃ β : TopologicalSpace.FirstUncountableOrdinal, ∀ x ∈ S, x ≤ β := by
  have : Countable S := hS.to_subtype
  let b : Ordinal.{0} := ⨆ x : S, x.1.1
  have hb : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun x ↦ (Cardinal.ord_aleph 1) ▸ x.1.2
  exact ⟨⟨b, hb⟩, fun x hx ↦ le_ciSup Ordinal.bddAbove_of_small (⟨x, hx⟩ : S)⟩

private lemma exists_Iic_starOf_eq_univ_firstUncountableOrdinal
    {𝒰 : Set (Set TopologicalSpace.FirstUncountableOrdinal)} (h𝒰 : Topology.IsOpenCover 𝒰) :
    ∃ β₀ : TopologicalSpace.FirstUncountableOrdinal,
      Topology.starOf (Set.Iic β₀) 𝒰 = Set.univ := by
  by_contra! hnot
  have hex : ∀ α : TopologicalSpace.FirstUncountableOrdinal,
      ∃ γ : TopologicalSpace.FirstUncountableOrdinal,
        α < γ ∧ γ ∉ Topology.starOf (Set.Iic α) 𝒰 := fun α ↦ by
    have hex' : ∃ γ, γ ∉ Topology.starOf (Set.Iic α) 𝒰 := by
      by_contra! hall; exact hnot α (eq_univ_iff_forall.mpr hall)
    obtain ⟨γ, hγ⟩ := hex'
    refine ⟨γ, ?_, hγ⟩
    by_contra! hge
    exact hγ (Topology.subset_starOf_of_sUnion_eq_univ h𝒰.sUnion_eq_univ (mem_Iic.mpr hge))
  let β : ℕ → TopologicalSpace.FirstUncountableOrdinal :=
    Nat.rec zeroOrd fun _ α ↦ (hex α).choose
  have hβ_lt : ∀ k : ℕ, β k < β (k + 1) := fun k ↦ (hex (β k)).choose_spec.1
  have hβ_notMem : ∀ k : ℕ, β (k + 1) ∉ Topology.starOf (Set.Iic (β k)) 𝒰 :=
    fun k ↦ (hex (β k)).choose_spec.2
  have hβ_mono : Monotone β := (strictMono_nat_of_lt_succ hβ_lt).monotone
  let b : Ordinal.{0} := ⨆ k : ℕ, (β k).1
  have hb : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun k ↦ (Cardinal.ord_aleph 1) ▸ (β k).2
  let lam : TopologicalSpace.FirstUncountableOrdinal := ⟨b, hb⟩
  have hβ_le : ∀ k : ℕ, β k ≤ lam := fun k ↦ le_ciSup Ordinal.bddAbove_of_small k
  have htend : Tendsto β atTop (𝓝 lam) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦
      Eventually.of_forall fun k ↦ (hβ_le k).trans_lt hc⟩
    have hnot_ub : ¬ ∀ k : ℕ, (β k).1 ≤ a.1 := fun hub ↦ ha.not_ge (ciSup_le hub)
    push Not at hnot_ub
    obtain ⟨k₀, hk₀⟩ := hnot_ub
    exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ lt_of_lt_of_le hk₀ (hβ_mono hk)⟩
  obtain ⟨U, hU𝒰, hlamU⟩ := mem_sUnion.mp (h𝒰.sUnion_eq_univ.symm ▸ mem_univ lam)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend ((h𝒰.isOpen hU𝒰).mem_nhds hlamU))
  exact hβ_notMem K (Topology.mem_starOf.mpr
    ⟨U, hU𝒰, ⟨β K, hK K le_rfl, mem_Iic.mpr le_rfl⟩, hK (K + 1) (Nat.le_succ K)⟩)

/-- The ordinal space $[0, \omega_1)$ is selectively $1$-star-ccc. -/
theorem isSelectivelyStarCCC_one_firstUncountableOrdinal :
    IsSelectivelyStarCCC 1 TopologicalSpace.FirstUncountableOrdinal := by
  rw [isSelectivelyStarCCC_iff]
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨β₀, hβ₀⟩ := exists_Iic_starOf_eq_univ_firstUncountableOrdinal h𝒰
  let D : Set TopologicalSpace.FirstUncountableOrdinal := Set.Iic β₀ ∩ isolatedOrdinals
  have hIic_sub_cl : Set.Iic β₀ ⊆ closure D := fun x hx ↦
    mem_closure_iff.mpr fun V hVo hxV ↦
      let ⟨z, ⟨hzV, hzβ⟩, hzi⟩ := dense_iff_inter_open.mp dense_isolatedOrdinals
        (V ∩ Set.Iic β₀) (hVo.inter (isOpen_Iic_firstUncountableOrdinal β₀)) ⟨x, hxV, hx⟩
      ⟨z, hzV, hzβ, hzi⟩
  have hDstar : Topology.starOf D 𝒰 = Set.univ := by
    rw [← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU)]
    exact eq_univ_of_univ_subset (hβ₀ ▸ Topology.starOf_mono_left hIic_sub_cl 𝒰)
  have hDcnt : D.Countable := (countable_Iic_firstUncountableOrdinal β₀).mono inter_subset_left
  have hDne : D.Nonempty := ⟨zeroOrd, mem_Iic.mpr (zeroOrd_le β₀), isOpen_singleton_zeroOrd⟩
  obtain ⟨d, hd⟩ := hDcnt.exists_eq_range hDne
  have hpick : ∀ n : ℕ, ∃ A ∈ 𝒜 n, d n ∈ A := fun n ↦ by
    have hdn : d n ∈ D := hd ▸ mem_range_self n
    obtain ⟨y, hy_eq, hy𝒜⟩ := dense_iff_inter_open.mp (h𝒜 n).dense_sUnion {d n}
      hdn.2 (singleton_nonempty (d n))
    obtain ⟨A, hA𝒜, hyA⟩ := mem_sUnion.mp hy𝒜
    exact ⟨A, hA𝒜, (mem_singleton_iff.mp hy_eq) ▸ hyA⟩
  choose A hA_mem hdA using hpick
  refine ⟨A, hA_mem, ?_⟩
  have hD_sub : D ⊆ ⋃ n, A n := by
    rw [hd]; rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, hdA n⟩
  rw [iteratedStar_one]
  exact eq_univ_of_univ_subset (hDstar ▸ Topology.starOf_mono_left hD_sub 𝒰)

/-- The ordinal space $[0, \omega_1)$ is not weakly Lindelöf. -/
theorem not_isWeaklyLindelof_firstUncountableOrdinal :
    ¬ IsWeaklyLindelof TopologicalSpace.FirstUncountableOrdinal := by
  intro hWL
  let 𝒰 : Set (Set TopologicalSpace.FirstUncountableOrdinal) := Set.range Set.Iic
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦
      mem_sUnion.mpr ⟨Set.Iic x, ⟨x, rfl⟩, mem_Iic.mpr le_rfl⟩⟩
    rintro _ ⟨x, rfl⟩; exact isOpen_Iic_firstUncountableOrdinal x
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcl⟩ := hWL.exists_countable_subfamily h𝒰
  have : Countable 𝒰' := h𝒰'cnt.to_subtype
  choose α hα using fun U : 𝒰' ↦ h𝒰'sub U.2
  obtain ⟨β, hβ⟩ := exists_upper_bound_of_countable (countable_range α)
  have hsub : ⋃₀ 𝒰' ⊆ Set.Iic β := fun x hx ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
    let u : 𝒰' := ⟨U, hU⟩
    have hxα : x ∈ Set.Iic (α u) := (hα u).symm ▸ hxU
    exact mem_Iic.mpr (le_trans (mem_Iic.mp hxα) (hβ (α u) (mem_range_self u)))
  have hcl_sub : closure (⋃₀ 𝒰') ⊆ Set.Iic β := isClosed_Iic.closure_subset_iff.mpr hsub
  have hmem : succOrd β ∈ Set.Iic β := hcl_sub (hcl.symm ▸ mem_univ (succOrd β))
  exact (lt_succOrd_self β).not_ge (mem_Iic.mp hmem)

/-- The ordinal space $[0, \omega_1)$ is not selectively ccc. -/
theorem not_isSelectivelyCCC_firstUncountableOrdinal :
    ¬ IsSelectivelyCCC TopologicalSpace.FirstUncountableOrdinal :=
  fun h ↦ not_isWeaklyLindelof_firstUncountableOrdinal h.isWeaklyLindelof

/-- The ordinal space $[0, \omega_1)$ satisfies the discrete countable chain condition (DCCC). -/
theorem hasDCCC_firstUncountableOrdinal :
    HasDCCC TopologicalSpace.FirstUncountableOrdinal := by
  have : CountablyCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  exact hasDCCC_of_feeblyCompactSpace

/-- The ordinal space $[0, \omega_1)$ does not satisfy the countable chain condition (CCC). -/
theorem not_hasCCC_firstUncountableOrdinal :
    ¬ HasCCC TopologicalSpace.FirstUncountableOrdinal :=
  fun h ↦ not_isWeaklyLindelof_firstUncountableOrdinal h.isWeaklyLindelof

/-- The ordinal space $[0, \omega_1)$ is strongly $1$-star-Lindelöf. -/
theorem isStronglyStarLindelof_one_firstUncountableOrdinal :
    IsStronglyStarLindelof 1 TopologicalSpace.FirstUncountableOrdinal := by
  have : CountablyCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  exact isStronglyStarLindelof_one_of_countablyCompactSpace

/-- The ordinal space $[0, \omega_1)$ is not Lindelöf, deduced from the failure of the weakly
Lindelöf property. -/
theorem not_lindelofSpace_firstUncountableOrdinal_prop :
    ¬ LindelofSpace TopologicalSpace.FirstUncountableOrdinal :=
  fun _ ↦ not_isWeaklyLindelof_firstUncountableOrdinal isWeaklyLindelof_of_lindelofSpace

/-- Complete summary of selective chain-condition and star-Lindelöf properties on the countable
ordinal space $[0, \omega_1)$. -/
theorem firstUncountableOrdinal_example_properties :
    (IsSelectivelyStarCCC 1 TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ IsSelectivelyCCC TopologicalSpace.FirstUncountableOrdinal) ∧
    (HasDCCC TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ HasCCC TopologicalSpace.FirstUncountableOrdinal) ∧
    (IsStronglyStarLindelof 1 TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ IsWeaklyLindelof TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ LindelofSpace TopologicalSpace.FirstUncountableOrdinal) :=
  ⟨⟨isSelectivelyStarCCC_one_firstUncountableOrdinal,
      not_isSelectivelyCCC_firstUncountableOrdinal⟩,
   ⟨hasDCCC_firstUncountableOrdinal, not_hasCCC_firstUncountableOrdinal⟩,
   ⟨isStronglyStarLindelof_one_firstUncountableOrdinal,
      not_isWeaklyLindelof_firstUncountableOrdinal,
      not_lindelofSpace_firstUncountableOrdinal_prop⟩⟩

end FirstUncountableOrdinalExample

/-! ### The Isbell–Mrówka space $\Psi(\omega)$ -/

section PsiOmegaExample

/-- The Isbell–Mrówka space $\Psi(\omega)$ built from the canonical continuum-sized maximal almost
disjoint family `Topology.continuumMadFamily` on $\mathbb{N}$. -/
abbrev PsiOmega : Type := Topology.PsiSpace Topology.continuumMadFamily

/-- Definitional unfolding equation for `PsiOmega`. -/
theorem psiOmega_def : PsiOmega = Topology.PsiSpace Topology.continuumMadFamily := rfl

private lemma dense_range_nat_psiOmega :
    Dense (Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily))) := by
  refine dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_
  rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
  · exact ⟨Topology.PsiSpace.nat n, hxU, mem_range_self n⟩
  · have hmad := Topology.isMaximalAlmostDisjointFamily_continuumMadFamily
    have hAinf : (A : Set ℕ).Infinite := hmad.isAlmostDisjointFamily.infinite_of_mem A.2
    have hFfin : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U}.Finite :=
      Topology.isOpen_psiSpace_iff.mp hUo A hxU
    obtain ⟨n, hnA, hnnot⟩ := (hAinf.sdiff hFfin).nonempty
    have hnU : Topology.PsiSpace.nat n ∈ U := by
      by_contra hnot
      exact hnnot ⟨hnA, hnot⟩
    exact ⟨Topology.PsiSpace.nat n, hnU, mem_range_self n⟩

private lemma not_countable_continuumMadFamily :
    ¬ Countable ↥Topology.continuumMadFamily := by
  intro hcnt
  have : Countable (ℕ → ℕ) := Topology.baireToContinuumMadFamily.injective.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf fun k ↦ f k k + 1
  exact Nat.succ_ne_self (f n n) (congrFun hn n).symm

/-- The Isbell–Mrówka space `PsiOmega` is Hausdorff ($T_2$). -/
theorem t2Space_psiOmega : T2Space PsiOmega :=
  Topology.t2Space_psiSpace
    Topology.isMaximalAlmostDisjointFamily_continuumMadFamily.isAlmostDisjointFamily

/-- The Isbell–Mrówka space `PsiOmega` is Tychonoff ($T_{3.5}$). -/
theorem t35Space_psiOmega : T35Space PsiOmega := by
  have hmad := Topology.isMaximalAlmostDisjointFamily_continuumMadFamily.isAlmostDisjointFamily
  have : T2Space PsiOmega := t2Space_psiOmega
  have : ZeroDimensionalSpace PsiOmega := Topology.zeroDimensionalSpace_psiSpace hmad
  infer_instance

/-- The Isbell–Mrówka space `PsiOmega` is separable. -/
theorem separableSpace_psiOmega : SeparableSpace PsiOmega :=
  ⟨⟨Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)),
    countable_range _, dense_range_nat_psiOmega⟩⟩

/-- The Isbell–Mrówka space `PsiOmega` is strongly $1$-star-Lindelöf (as it is separable). -/
theorem isStronglyStarLindelof_one_psiOmega : IsStronglyStarLindelof 1 PsiOmega := by
  refine isStronglyStarLindelof_iff.mpr fun 𝒰 h𝒰 ↦
    ⟨Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)), countable_range _, ?_⟩
  rw [iteratedStar_one, ← starOf_closure_eq (fun _ hU ↦ h𝒰.isOpen hU),
    dense_range_nat_psiOmega.closure_eq]
  exact eq_univ_of_univ_subset (Topology.subset_starOf_of_sUnion_eq_univ h𝒰.sUnion_eq_univ)

private lemma exists_subset_Iio_of_finite {F : Set ℕ} (hF : F.Finite) :
    ∃ m : ℕ, F ⊆ Set.Iio m := by
  classical
  exact ⟨hF.toFinset.sup id + 1, fun x hx ↦
    mem_Iio.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hF.mem_toFinset.mpr hx)))⟩

/-- The Isbell–Mrówka space `PsiOmega` is first-countable. -/
theorem firstCountableTopology_psiOmega : FirstCountableTopology PsiOmega := by
  refine ⟨fun x ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
  · have hbasis : (𝓝 (Topology.PsiSpace.nat n : PsiOmega)).HasBasis
        (fun _ : Unit ↦ True) (fun _ ↦ ({Topology.PsiSpace.nat n} : Set PsiOmega)) :=
      Filter.hasBasis_iff.mpr fun U ↦
        ⟨fun hU ↦ ⟨(), trivial, singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩,
         fun ⟨_, _, hsub⟩ ↦
           mem_of_superset ((Topology.isClopen_singleton_nat n).isOpen.mem_nhds rfl) hsub⟩
    exact HasCountableBasis.isCountablyGenerated ⟨hbasis, to_countable _⟩
  · have hbasis : (𝓝 (Topology.PsiSpace.rem A : PsiOmega)).HasBasis
        (fun _ : ℕ ↦ True) (fun m ↦ Topology.psiBasicNbhd A (Set.Iio m)) :=
      Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ by
        obtain ⟨W, hWU, hWo, hAW⟩ := mem_nhds_iff.mp hU
        obtain ⟨m, hm⟩ := exists_subset_Iio_of_finite (Topology.isOpen_psiSpace_iff.mp hWo A hAW)
        refine ⟨m, trivial, fun z hz ↦ hWU ?_⟩
        rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨k, rfl⟩ | ⟨B, rfl⟩
        · obtain ⟨hkA, hk_not⟩ := Topology.mem_psiBasicNbhd_nat.mp hz
          by_contra hkW
          exact hk_not (hm ⟨hkA, hkW⟩)
        · rwa [Topology.mem_psiBasicNbhd_rem.mp hz],
      fun ⟨m, _, hsub⟩ ↦ mem_of_superset
        ((Topology.isOpen_psiBasicNbhd A (Set.finite_Iio m)).mem_nhds
          (Topology.rem_mem_psiBasicNbhd A _)) hsub⟩
    exact HasCountableBasis.isCountablyGenerated ⟨hbasis, to_countable _⟩

private lemma isCompact_psiBasicNbhd_empty (A : ↥Topology.continuumMadFamily) :
    IsCompact (Topology.psiBasicNbhd A ∅ : Set PsiOmega) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (Topology.rem_mem_psiBasicNbhd A ∅))
  have hG : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀}.Finite :=
    Topology.isOpen_psiSpace_iff.mp (hUo i₀) A hi₀
  have hcov_nat : ∀ n : ↥{n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀},
      ∃ i : ι, Topology.PsiSpace.nat n.1 ∈ U i := fun n ↦
    mem_iUnion.mp (hUcov (Topology.mem_psiBasicNbhd_nat.mpr ⟨n.2.1, notMem_empty _⟩))
  choose idx hidx using hcov_nat
  refine ⟨insert i₀ (hG.toFinset.attach.image fun n ↦ idx ⟨n.1, hG.mem_toFinset.mp n.2⟩),
    fun z hz ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · by_cases hn : Topology.PsiSpace.nat n ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
    · have hnG : n ∈ hG.toFinset :=
        hG.mem_toFinset.mpr ⟨(Topology.mem_psiBasicNbhd_nat.mp hz).1, hn⟩
      refine mem_iUnion₂.mpr ⟨idx ⟨n, hG.mem_toFinset.mp hnG⟩, Finset.mem_insert_of_mem ?_,
        hidx ⟨n, hG.mem_toFinset.mp hnG⟩⟩
      exact Finset.mem_image.mpr ⟨⟨n, hnG⟩, Finset.mem_attach _ _, rfl⟩
  · rw [Topology.mem_psiBasicNbhd_rem.mp hz]
    exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩

/-- The Isbell–Mrówka space `PsiOmega` is locally compact. -/
theorem locallyCompactSpace_psiOmega : LocallyCompactSpace PsiOmega := by
  have : T2Space PsiOmega := t2Space_psiOmega
  have : WeaklyLocallyCompactSpace PsiOmega := ⟨fun x ↦ by
    rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨{Topology.PsiSpace.nat n}, isCompact_singleton,
        (Topology.isClopen_singleton_nat n).isOpen.mem_nhds rfl⟩
    · exact ⟨Topology.psiBasicNbhd A ∅, isCompact_psiBasicNbhd_empty A,
        (Topology.isOpen_psiBasicNbhd A Set.finite_empty).mem_nhds
          (Topology.rem_mem_psiBasicNbhd A ∅)⟩⟩
  infer_instance

/-- The remainder $S \subseteq \Psi(\omega)$ is an uncountable closed discrete subset. -/
theorem isClosed_and_discrete_and_not_countable_rem_psiOmega :
    IsClosed (Set.range (Topology.PsiSpace.rem (𝒜 := Topology.continuumMadFamily))) ∧
      DiscreteTopology ↥(Set.range (Topology.PsiSpace.rem (𝒜 := Topology.continuumMadFamily))) ∧
      ¬ (Set.range (Topology.PsiSpace.rem (𝒜 := Topology.continuumMadFamily))).Countable := by
  refine ⟨image_univ ▸ Topology.isClosed_image_rem Set.univ,
    discreteTopology_iff_isOpen_singleton.mpr ?_, fun hcnt ↦ ?_⟩
  · rintro ⟨_, A, rfl⟩
    refine isOpen_induced_iff.mpr
      ⟨Topology.psiBasicNbhd A ∅, Topology.isOpen_psiBasicNbhd A Set.finite_empty, ?_⟩
    ext ⟨_, B, rfl⟩
    simp [Subtype.ext_iff]
  · have hpre : Topology.PsiSpace.rem ⁻¹'
        Set.range (Topology.PsiSpace.rem (𝒜 := Topology.continuumMadFamily)) = Set.univ :=
      eq_univ_iff_forall.mpr mem_range_self
    exact not_countable_continuumMadFamily
      (countable_univ_iff.mp (hpre ▸ hcnt.preimage Topology.PsiSpace.rem_injective))

/-- The Isbell–Mrówka space `PsiOmega` is selectively ccc. -/
theorem isSelectivelyCCC_psiOmega : IsSelectivelyCCC PsiOmega := by
  refine isSelectivelyCCC_of_countable_dense_isolated
    (countable_range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)))
    ⟨Topology.PsiSpace.nat 0, 0, rfl⟩ dense_range_nat_psiOmega ?_
  rintro _ ⟨n, rfl⟩; exact (Topology.isClopen_singleton_nat n).isOpen

/-- The Isbell–Mrówka space `PsiOmega` is selectively $1$-star-ccc. -/
theorem isSelectivelyStarCCC_one_psiOmega : IsSelectivelyStarCCC 1 PsiOmega :=
  isSelectivelyCCC_psiOmega.isSelectivelyStarCCC_one

/-- The Isbell–Mrówka space `PsiOmega` is not Lindelöf. -/
theorem not_lindelofSpace_psiOmega : ¬ LindelofSpace PsiOmega := by
  intro hL
  let 𝒰 : Set (Set PsiOmega) :=
    (Set.range fun A : ↥Topology.continuumMadFamily ↦ Topology.psiBasicNbhd A ∅) ∪
    (Set.range fun n : ℕ ↦ ({Topology.PsiSpace.nat n} : Set PsiOmega))
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro U (⟨A, rfl⟩ | ⟨n, rfl⟩)
      · exact Topology.isOpen_psiBasicNbhd A Set.finite_empty
      · exact (Topology.isClopen_singleton_nat n).isOpen
    · rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
      · exact mem_sUnion.mpr ⟨{Topology.PsiSpace.nat n}, Or.inr ⟨n, rfl⟩, rfl⟩
      · exact mem_sUnion.mpr
          ⟨Topology.psiBasicNbhd A ∅, Or.inl ⟨A, rfl⟩, Topology.rem_mem_psiBasicNbhd A ∅⟩
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ :=
    (isStarLindelof_zero_iff_lindelofSpace.mpr hL).exists_countable_subfamily h𝒰
  rw [iteratedStar_zero] at hcov
  let g : ↥Topology.continuumMadFamily → Set PsiOmega := fun A ↦ Topology.psiBasicNbhd A ∅
  have hg_inj : Injective g := fun A B hAB ↦ by
    change Topology.psiBasicNbhd A ∅ = Topology.psiBasicNbhd B ∅ at hAB
    exact Topology.mem_psiBasicNbhd_rem.mp (hAB ▸ Topology.rem_mem_psiBasicNbhd A ∅)
  have hpre_univ : g ⁻¹' 𝒰' = Set.univ := eq_univ_iff_forall.mpr fun A ↦ by
    obtain ⟨U, hU𝒰', hremU⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ (Topology.PsiSpace.rem A))
    rcases h𝒰'sub hU𝒰' with ⟨B, rfl⟩ | ⟨n, rfl⟩
    · obtain rfl : A = B := Topology.mem_psiBasicNbhd_rem.mp hremU; exact hU𝒰'
    · exact (Topology.PsiSpace.rem_ne_nat A n (mem_singleton_iff.mp hremU)).elim
  have huniv_cnt : (Set.univ : Set ↥Topology.continuumMadFamily).Countable :=
    hpre_univ ▸ h𝒰'cnt.preimage hg_inj
  exact not_countable_continuumMadFamily (countable_univ_iff.mp huniv_cnt)

/-- The Isbell–Mrówka space `PsiOmega` is not countably compact. -/
theorem not_countablyCompactSpace_psiOmega : ¬ CountablyCompactSpace PsiOmega :=
  Topology.not_countablyCompactSpace_psiSpace
    Topology.isMaximalAlmostDisjointFamily_continuumMadFamily.infinite

/-- Bundled summary of the properties of the Isbell–Mrówka space `PsiOmega` in Example 3.2. -/
theorem psiOmega_example_properties :
    T35Space PsiOmega ∧ T2Space PsiOmega ∧ FirstCountableTopology PsiOmega ∧
      SeparableSpace PsiOmega ∧ LocallyCompactSpace PsiOmega ∧
      IsSelectivelyCCC PsiOmega ∧ IsSelectivelyStarCCC 1 PsiOmega ∧
      ¬ LindelofSpace PsiOmega ∧ ¬ CountablyCompactSpace PsiOmega :=
  ⟨t35Space_psiOmega, t2Space_psiOmega, firstCountableTopology_psiOmega,
   separableSpace_psiOmega, locallyCompactSpace_psiOmega,
   isSelectivelyCCC_psiOmega, isSelectivelyStarCCC_one_psiOmega,
   not_lindelofSpace_psiOmega, not_countablyCompactSpace_psiOmega⟩

end PsiOmegaExample

/-! ### Hausdorff and Tychonoff SSL space failing selectively $1$-star-ccc -/

section OrdinalProductExample

private lemma countablyCompactSpace_of_seqCompactSpace_prod_compactSpace
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [SeqCompactSpace X₁] [CompactSpace X₂] : CountablyCompactSpace (X₁ × X₂) where
  isCountablyCompact_univ := IsCountablyCompact.of_seq_clusterPt fun p _ ↦ by
    obtain ⟨x₁, -, φ, hφ, hlim₁⟩ := isSeqCompact_univ (fun n ↦ mem_univ (p n).1)
    obtain ⟨x₂, -, hcl₂⟩ := isCompact_univ.isCountablyCompact.seq_clusterPt
      (fun k ↦ (p (φ k)).2) (Eventually.of_forall fun _ ↦ mem_univ _)
    have hcl_sub : MapClusterPt (x₁, x₂) atTop (p ∘ φ) := by
      refine mapClusterPt_iff_frequently.mpr fun W hW ↦ ?_
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp hW
      have hev₁ : ∀ᶠ k in atTop, (p (φ k)).1 ∈ U₁ := hlim₁ hU₁
      have hfr₂ : ∃ᶠ k in atTop, (p (φ k)).2 ∈ U₂ :=
        mapClusterPt_iff_frequently.mp hcl₂ U₂ hU₂
      exact (hev₁.and_frequently hfr₂).mono fun k hk ↦ hsub hk
    exact ⟨(x₁, x₂), mem_univ _, hcl_sub.of_comp hφ.tendsto_atTop⟩

/-- The compact ordinal interval $[0, \omega_1]$ in `Ordinal.{0}` equipped with its subtype (order)
topology. -/
abbrev CompactFirstUncountableOrdinal : Type 1 :=
  ↥(Set.Icc (0 : Ordinal.{0}) ((Cardinal.aleph 1 : Cardinal.{0}).ord))

/-- Definitional unfolding equation for `CompactFirstUncountableOrdinal`. -/
theorem compactFirstUncountableOrdinal_def :
    CompactFirstUncountableOrdinal =
      ↥(Set.Icc (0 : Ordinal.{0}) ((Cardinal.aleph 1 : Cardinal.{0}).ord)) := rfl

/-- The ordinal product $[0, \omega_1) \times [0, \omega_1]$ witnessing a Tychonoff countably
compact (hence strongly $1$-star-Lindelöf) space that is not selectively $1$-star-ccc. -/
abbrev OrdinalCompactProduct : Type 1 :=
  TopologicalSpace.FirstUncountableOrdinal × CompactFirstUncountableOrdinal

/-- Definitional unfolding equation for `OrdinalCompactProduct`. -/
theorem ordinalCompactProduct_def :
    OrdinalCompactProduct =
      (TopologicalSpace.FirstUncountableOrdinal × CompactFirstUncountableOrdinal) := rfl

private noncomputable def inclOrd (x : TopologicalSpace.FirstUncountableOrdinal) :
    CompactFirstUncountableOrdinal := ⟨x.1, zero_le, x.2.le⟩

private noncomputable def topOrd : CompactFirstUncountableOrdinal :=
  ⟨(Cardinal.aleph 1 : Cardinal.{0}).ord, zero_le, le_rfl⟩

private lemma inclOrd_lt_iff {x y : TopologicalSpace.FirstUncountableOrdinal} :
    inclOrd x < inclOrd y ↔ x < y := Iff.rfl

private lemma Iic_inclOrd_eq_Iio (x : TopologicalSpace.FirstUncountableOrdinal) :
    Set.Iic (inclOrd x) = Set.Iio (inclOrd (succOrd x)) := by
  ext y; rw [mem_Iic, mem_Iio]
  change y.1 ≤ x.1 ↔ y.1 < Order.succ x.1; exact Order.lt_succ_iff.symm

private lemma isOpen_Iic_inclOrd (x : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen (Set.Iic (inclOrd x)) := by
  rw [Iic_inclOrd_eq_Iio]; exact isOpen_Iio

private lemma isOpen_singleton_inclOrd_of_mem {x : TopologicalSpace.FirstUncountableOrdinal}
    (hx : x ∈ isolatedOrdinals) : IsOpen ({inclOrd x} : Set CompactFirstUncountableOrdinal) := by
  have hx_ord : IsOpen ((Subtype.val : TopologicalSpace.FirstUncountableOrdinal → Ordinal.{0}) ''
      ({x} : Set TopologicalSpace.FirstUncountableOrdinal)) :=
    isOpen_Iio.isOpenMap_subtype_val _ hx
  rw [image_singleton] at hx_ord
  have hpre : (Subtype.val : CompactFirstUncountableOrdinal → Ordinal.{0}) ⁻¹' {x.1} =
      {inclOrd x} := by
    ext y
    exact ⟨fun hy ↦ Subtype.ext (mem_singleton_iff.mp hy),
      fun hy ↦ by rw [mem_singleton_iff.mp hy]; rfl⟩
  rw [← hpre]; exact hx_ord.preimage continuous_subtype_val

private lemma dense_image_inclOrd_isolatedOrdinals : Dense (inclOrd '' isolatedOrdinals) := by
  refine dense_iff_inter_open.mpr fun V hVo ⟨y, hyV⟩ ↦ ?_
  have hex_lt : ∃ z ∈ V, z.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rcases lt_or_eq_of_le y.2.2 with hlt | heq
    · exact ⟨y, hyV, hlt⟩
    · have hy_top : y = topOrd := Subtype.ext heq
      rw [hy_top] at hyV
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
      let s : Set Ordinal.{0} := Set.Iio ((Cardinal.aleph 1 : Cardinal.{0}).ord)
      have hs_ne : s.Nonempty := ⟨0, zero_lt_omega_one⟩
      have hs_sup : sSup s = (Cardinal.aleph 1 : Cardinal.{0}).ord := by
        refine le_antisymm (csSup_le hs_ne fun a ha ↦ (mem_Iio.mp ha).le) ?_
        by_contra! hlt
        have hsa : Order.succ (sSup s) ∈ s :=
          (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hlt
        exact (Order.lt_succ _).not_ge (le_csSup bddAbove_Iio hsa)
      have hcl : (Cardinal.aleph 1 : Cardinal.{0}).ord ∈ closure s :=
        hs_sup ▸ csSup_mem_closure hs_ne bddAbove_Iio
      obtain ⟨a, haW, ha_lt⟩ := mem_closure_iff.mp hcl W hWo hyV
      exact ⟨⟨a, zero_le, (mem_Iio.mp ha_lt).le⟩, haW, mem_Iio.mp ha_lt⟩
  obtain ⟨z, hzV, hzlt⟩ := hex_lt
  let U : Set TopologicalSpace.FirstUncountableOrdinal := inclOrd ⁻¹' V
  have hUo : IsOpen U := hVo.preimage (continuous_subtype_val.subtype_mk _)
  have hUne : U.Nonempty := ⟨⟨z.1, hzlt⟩, by
    have heq : inclOrd ⟨z.1, hzlt⟩ = z := Subtype.ext rfl
    change inclOrd ⟨z.1, hzlt⟩ ∈ V; rwa [heq]⟩
  obtain ⟨w, hwU, hwi⟩ := dense_iff_inter_open.mp dense_isolatedOrdinals U hUo hUne
  exact ⟨inclOrd w, hwU, w, hwi, rfl⟩

/-- The ordinal product `OrdinalCompactProduct` is countably compact. -/
theorem countablyCompactSpace_ordinalCompactProduct :
    CountablyCompactSpace OrdinalCompactProduct := by
  have : SeqCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.seqCompactSpace_firstUncountableOrdinal
  have : CompactSpace CompactFirstUncountableOrdinal :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact countablyCompactSpace_of_seqCompactSpace_prod_compactSpace

/-- The ordinal product `OrdinalCompactProduct` is strongly $1$-star-Lindelöf. -/
theorem isStronglyStarLindelof_one_ordinalCompactProduct :
    IsStronglyStarLindelof 1 OrdinalCompactProduct := by
  have := countablyCompactSpace_ordinalCompactProduct
  exact isStronglyStarLindelof_one_of_countablyCompactSpace

/-- The ordinal product `OrdinalCompactProduct` is not selectively $1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_ordinalCompactProduct :
    ¬ IsSelectivelyStarCCC 1 OrdinalCompactProduct := by
  intro hsel
  let 𝒰₁ : Set (Set OrdinalCompactProduct) :=
    Set.range fun α : TopologicalSpace.FirstUncountableOrdinal ↦
      Set.Iic α ×ˢ Set.Ioi (inclOrd α)
  let 𝒰₂ : Set (Set OrdinalCompactProduct) :=
    Set.range fun β : TopologicalSpace.FirstUncountableOrdinal ↦
      Set.univ ×ˢ Set.Iic (inclOrd β)
  let 𝒰 : Set (Set OrdinalCompactProduct) := 𝒰₁ ∪ 𝒰₂
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_⟩
    · rintro U (⟨α, rfl⟩ | ⟨β, rfl⟩)
      · exact (isOpen_Iic_firstUncountableOrdinal α).prod isOpen_Ioi
      · exact isOpen_univ.prod (isOpen_Iic_inclOrd β)
    · rcases lt_or_eq_of_le y.2.2 with hlt | heq
      · let β : TopologicalSpace.FirstUncountableOrdinal := ⟨y.1, hlt⟩
        exact mem_sUnion.mpr
          ⟨Set.univ ×ˢ Set.Iic (inclOrd β), Or.inr ⟨β, rfl⟩, trivial, mem_Iic.mpr le_rfl⟩
      · have hy : inclOrd x < y := by change x.1 < y.1; rw [heq]; exact x.2
        exact mem_sUnion.mpr
          ⟨Set.Iic x ×ˢ Set.Ioi (inclOrd x), Or.inl ⟨x, rfl⟩, mem_Iic.mpr le_rfl, mem_Ioi.mpr hy⟩
  let 𝒜 : Set (Set OrdinalCompactProduct) :=
    Set.range fun p : ↥isolatedOrdinals × ↥isolatedOrdinals ↦
      ({(p.1.1, inclOrd p.2.1)} : Set OrdinalCompactProduct)
  have h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜 := by
    rw [isMaximalPairwiseDisjointOpenFamily_iff_dense]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨p, rfl⟩
      dsimp only
      have hp1 : IsOpen ({p.1.1} : Set TopologicalSpace.FirstUncountableOrdinal) := p.1.2
      rw [← singleton_prod_singleton]
      exact ⟨hp1.prod (isOpen_singleton_inclOrd_of_mem p.2.2),
        (singleton_nonempty _).prod (singleton_nonempty _)⟩
    · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
      exact Set.disjoint_singleton.mpr fun hp ↦ hne (congrArg singleton hp)
    · have hsU : ⋃₀ 𝒜 = isolatedOrdinals ×ˢ (inclOrd '' isolatedOrdinals) := by
        ext ⟨x, y⟩
        constructor
        · intro hxy
          obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_sUnion.mp hxy
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp hp)
          exact ⟨p.1.2, p.2.1, p.2.2, rfl⟩
        · rintro ⟨hx, δ, hδ, rfl⟩
          exact mem_sUnion.mpr ⟨{(x, inclOrd δ)}, ⟨(⟨x, hx⟩, ⟨δ, hδ⟩), rfl⟩, rfl⟩
      rw [hsU]; exact dense_isolatedOrdinals.prod dense_image_inclOrd_isolatedOrdinals
  obtain ⟨A, hA_mem, hcov⟩ := hsel.exists_selection_iteratedStar_eq_univ h𝒰 (fun _ ↦ h𝒜)
  rw [iteratedStar_one] at hcov
  choose p hp using hA_mem
  obtain ⟨η, hη⟩ := exists_upper_bound_of_countable (countable_range fun n : ℕ ↦ (p n).2.1)
  obtain ⟨U, hU𝒰, ⟨z, hzU, hzA⟩, htopU⟩ :=
    Topology.mem_starOf.mp (hcov.symm ▸ mem_univ (η, topOrd))
  obtain ⟨n, hzn⟩ := mem_iUnion.mp hzA
  rw [← hp n, mem_singleton_iff] at hzn; subst hzn
  rcases hU𝒰 with ⟨α, rfl⟩ | ⟨β, rfl⟩
  · exact ((mem_Iic.mp htopU.1).trans_lt (inclOrd_lt_iff.mp (mem_Ioi.mp hzU.2))).not_ge
      (hη _ (mem_range_self n))
  · exact β.2.not_ge (mem_Iic.mp htopU.2)

/-- There exists a nonempty Tychonoff ($T_{3.5}$) topological space that is strongly
$1$-star-Lindelöf yet not selectively $1$-star-ccc. -/
theorem exists_t35Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one :
    ∃ (X : Type 1) (_ : TopologicalSpace X),
      T35Space X ∧ Nonempty X ∧ IsStronglyStarLindelof 1 X ∧ ¬ IsSelectivelyStarCCC 1 X :=
  ⟨OrdinalCompactProduct, inferInstance, inferInstance, ⟨(zeroOrd, topOrd)⟩,
   isStronglyStarLindelof_one_ordinalCompactProduct,
   not_isSelectivelyStarCCC_one_ordinalCompactProduct⟩

/-- There exists a nonempty Hausdorff ($T_2$) topological space that is strongly
$1$-star-Lindelöf yet not selectively $1$-star-ccc. -/
theorem exists_t2Space_isStronglyStarLindelof_one_not_isSelectivelyStarCCC_one :
    ∃ (X : Type 1) (_ : TopologicalSpace X),
      T2Space X ∧ Nonempty X ∧ IsStronglyStarLindelof 1 X ∧ ¬ IsSelectivelyStarCCC 1 X :=
  ⟨OrdinalCompactProduct, inferInstance, inferInstance, ⟨(zeroOrd, topOrd)⟩,
   isStronglyStarLindelof_one_ordinalCompactProduct,
   not_isSelectivelyStarCCC_one_ordinalCompactProduct⟩

end OrdinalProductExample

/-! ### Product of $\Psi(\omega)$ with a compact one-point fan -/

section PsiCompactProductExample

private lemma feeblyCompactSpace_prod_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FeeblyCompactSpace X] [CompactSpace Y] :
    FeeblyCompactSpace (X × Y) where
  finite_nonempty_of_locallyFinite_nat U hUo hUlf := by
    let V : ℕ → Set X := fun n ↦ Prod.fst '' U n
    have hVo : ∀ n, IsOpen (V n) := fun n ↦ isOpenMap_fst _ (hUo n)
    have hVlf : LocallyFinite V := fun x ↦ by
      have hex : ∀ y : Y, ∃ (A : Set X) (B : Set Y),
          IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
            {n : ℕ | (U n ∩ (A ×ˢ B)).Nonempty}.Finite := fun y ↦ by
        obtain ⟨W, hW, hWfin⟩ := hUlf (x, y)
        obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
        obtain ⟨A', hA'A, hA'o, hxA'⟩ := mem_nhds_iff.mp hA
        obtain ⟨B', hB'B, hB'o, hyB'⟩ := mem_nhds_iff.mp hB
        refine ⟨A', B', hA'o, hB'o, hxA', hyB', hWfin.subset fun n hn ↦ ?_⟩
        exact hn.mono (inter_subset_inter_right _ ((Set.prod_mono hA'A hB'B).trans hAB))
      choose A B hAo hBo hxA hyB hfin using hex
      obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover B hBo
        fun y _ ↦ mem_iUnion.mpr ⟨y, hyB y⟩
      let A₀ : Set X := ⋂ y ∈ S, A y
      have hA₀nhds : A₀ ∈ 𝓝 x :=
        (isOpen_biInter_finset fun y _ ↦ hAo y).mem_nhds
          (mem_iInter₂.mpr fun y _ ↦ hxA y)
      refine ⟨A₀, hA₀nhds, (S.finite_toSet.biUnion fun y _ ↦ hfin y).subset ?_⟩
      rintro n ⟨x', ⟨⟨x'', y'⟩, hpU, rfl⟩, hx'A₀⟩
      obtain ⟨y, hyS, hy'B⟩ := mem_iUnion₂.mp (hS (mem_univ y'))
      exact mem_biUnion hyS ⟨(x'', y'), hpU, mem_iInter₂.mp hx'A₀ y hyS, hy'B⟩
    exact (FeeblyCompactSpace.finite_nonempty_of_locallyFinite_nat V hVo hVlf).subset
      fun n hn ↦ hn.image Prod.fst

/-- Discrete index space of cardinality $\mathfrak{c}$ parameterizing `Topology.continuumMadFamily`.
-/
def DiscreteMadIndex : Type := WithTopology (↥Topology.continuumMadFamily) ⊥

/-- Definitional unfolding equation for `DiscreteMadIndex`. -/
theorem discreteMadIndex_def :
    DiscreteMadIndex = WithTopology (↥Topology.continuumMadFamily) ⊥ := rfl

/-- Discrete topology on `DiscreteMadIndex`. -/
instance instTopologicalSpaceDiscreteMadIndex : TopologicalSpace DiscreteMadIndex :=
  inferInstanceAs (TopologicalSpace (WithTopology (↥Topology.continuumMadFamily) ⊥))

/-- `DiscreteMadIndex` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteMadIndex : DiscreteTopology DiscreteMadIndex :=
  discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial

/-- `DiscreteMadIndex` is infinite. -/
instance instInfiniteDiscreteMadIndex : Infinite DiscreteMadIndex := by
  have : Infinite ↥Topology.continuumMadFamily :=
    Topology.isMaximalAlmostDisjointFamily_continuumMadFamily.infinite.to_subtype
  exact inferInstanceAs (Infinite (WithTopology (↥Topology.continuumMadFamily) ⊥))

private def madIndexEquiv : ↥Topology.continuumMadFamily ≃ DiscreteMadIndex :=
  (WithTopology.equiv (↥Topology.continuumMadFamily) ⊥).symm

private lemma not_countable_discreteMadIndex : ¬ Countable DiscreteMadIndex := by
  intro hcnt
  exact not_countable_continuumMadFamily (madIndexEquiv.injective.countable)

private instance instNoncompactSpaceDiscreteMadIndex : NoncompactSpace DiscreteMadIndex := by
  rw [← not_compactSpace_iff]
  intro hcomp
  exact infinite_univ (isCompact_univ (X := DiscreteMadIndex)).finite_of_discrete

/-- The Alexandroff one-point compactification of `DiscreteMadIndex`. -/
abbrev CompactMadFan : Type := OnePoint DiscreteMadIndex

/-- Definitional unfolding equation for `CompactMadFan`. -/
theorem compactMadFan_def : CompactMadFan = OnePoint DiscreteMadIndex := rfl

/-- The one-point compactification `CompactMadFan` is Tychonoff ($T_{3.5}$). -/
theorem t35Space_compactMadFan : T35Space CompactMadFan := inferInstance

/-- The product `PsiOmega × CompactMadFan` is Tychonoff ($T_{3.5}$). -/
theorem t35Space_psiOmega_prod_compactMadFan : T35Space (PsiOmega × CompactMadFan) := by
  have := t35Space_psiOmega; infer_instance

private noncomputable def psiFanCover : Set (Set (PsiOmega × CompactMadFan)) :=
  (Set.range fun d : DiscreteMadIndex ↦ Set.univ ×ˢ ({(d : CompactMadFan)} : Set CompactMadFan)) ∪
  (Set.range fun d : DiscreteMadIndex ↦
    Topology.psiBasicNbhd (madIndexEquiv.symm d) ∅ ×ˢ
      ({(d : CompactMadFan)}ᶜ : Set CompactMadFan)) ∪
  (Set.range fun n : ℕ ↦ ({Topology.PsiSpace.nat n} : Set PsiOmega) ×ˢ Set.univ)

private lemma isOpenCover_psiFanCover : Topology.IsOpenCover psiFanCover := by
  rw [Topology.isOpenCover_iff]
  refine ⟨?_, eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_⟩
  · rintro U ((⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨n, rfl⟩)
    · have hdo : IsOpen ({(d : CompactMadFan)} : Set CompactMadFan) := by
        rw [← image_singleton]; exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete {d})
      exact isOpen_univ.prod hdo
    · exact (Topology.isOpen_psiBasicNbhd _ Set.finite_empty).prod isOpen_compl_singleton
    · exact (Topology.isClopen_singleton_nat n).isOpen.prod isOpen_univ
  · rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact mem_sUnion.mpr ⟨({Topology.PsiSpace.nat n} : Set PsiOmega) ×ˢ Set.univ,
        Or.inr ⟨n, rfl⟩, mem_singleton_iff.mpr rfl, trivial⟩
    · induction y using OnePoint.rec with
      | infty =>
        let d : DiscreteMadIndex := madIndexEquiv A
        refine mem_sUnion.mpr ⟨Topology.psiBasicNbhd (madIndexEquiv.symm d) ∅ ×ˢ
          ({(d : CompactMadFan)}ᶜ : Set CompactMadFan), Or.inl (Or.inr ⟨d, rfl⟩), ?_,
          OnePoint.infty_ne_coe d⟩
        rw [madIndexEquiv.symm_apply_apply A]; exact Topology.rem_mem_psiBasicNbhd A ∅
      | coe d =>
        exact mem_sUnion.mpr ⟨Set.univ ×ˢ ({(d : CompactMadFan)} : Set CompactMadFan),
          Or.inl (Or.inl ⟨d, rfl⟩), trivial, mem_singleton_iff.mpr rfl⟩

private lemma psiFanCover_eq_of_diag_mem {d : DiscreteMadIndex}
    {U : Set (PsiOmega × CompactMadFan)} (hU : U ∈ psiFanCover)
    (hmem : (Topology.PsiSpace.rem (madIndexEquiv.symm d), (d : CompactMadFan)) ∈ U) :
    U = Set.univ ×ˢ ({(d : CompactMadFan)} : Set CompactMadFan) := by
  rcases hU with (⟨d', rfl⟩ | ⟨d', rfl⟩) | ⟨n, rfl⟩
  · rw [OnePoint.coe_injective (mem_singleton_iff.mp hmem.2)]
  · have hd : d = d' := madIndexEquiv.symm.injective (Topology.mem_psiBasicNbhd_rem.mp hmem.1)
    exact (hmem.2 (mem_singleton_iff.mpr (congrArg OnePoint.some hd))).elim
  · exact (Topology.PsiSpace.rem_ne_nat _ n (mem_singleton_iff.mp hmem.1)).elim

private lemma starOf_ne_univ_psiFanCover_of_countable
    {B : Set (PsiOmega × CompactMadFan)} (hB : B.Countable) :
    Topology.starOf B psiFanCover ≠ Set.univ := by
  intro hcov
  have hpre_cnt :
      ((OnePoint.some : DiscreteMadIndex → CompactMadFan) ⁻¹' (Prod.snd '' B)).Countable :=
    (hB.image Prod.snd).preimage OnePoint.coe_injective
  have hpre_univ :
      (OnePoint.some : DiscreteMadIndex → CompactMadFan) ⁻¹' (Prod.snd '' B) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun d ↦ ?_
    obtain ⟨U, hU, ⟨p, hpU, hpB⟩, hmem⟩ :=
      Topology.mem_starOf.mp (hcov.symm ▸ mem_univ
        (Topology.PsiSpace.rem (madIndexEquiv.symm d), (d : CompactMadFan)))
    rw [psiFanCover_eq_of_diag_mem hU hmem] at hpU
    exact ⟨p, hpB, mem_singleton_iff.mp hpU.2⟩
  rw [hpre_univ] at hpre_cnt
  exact not_countable_discreteMadIndex (countable_univ_iff.mp hpre_cnt)

/-- The product `PsiOmega × CompactMadFan` is not strongly $1$-star-Lindelöf. -/
theorem not_isStronglyStarLindelof_one_psiOmega_prod_compactMadFan :
    ¬ IsStronglyStarLindelof 1 (PsiOmega × CompactMadFan) := by
  intro hssl
  obtain ⟨B, hBcnt, hcov⟩ := hssl.exists_countable_set isOpenCover_psiFanCover
  rw [iteratedStar_one] at hcov
  exact starOf_ne_univ_psiFanCover_of_countable hBcnt hcov

/-- The product `PsiOmega × CompactMadFan` is not selectively $1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan :
    ¬ IsSelectivelyStarCCC 1 (PsiOmega × CompactMadFan) := by
  intro hsel
  let 𝒜 : Set (Set (PsiOmega × CompactMadFan)) :=
    Set.range fun p : ℕ × DiscreteMadIndex ↦
      ({(Topology.PsiSpace.nat p.1, (p.2 : CompactMadFan))} : Set (PsiOmega × CompactMadFan))
  have h𝒜 : IsMaximalPairwiseDisjointOpenFamily 𝒜 := by
    rw [isMaximalPairwiseDisjointOpenFamily_iff_dense]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨⟨n, d⟩, rfl⟩
      dsimp only
      have hdo : IsOpen ({(d : CompactMadFan)} : Set CompactMadFan) := by
        rw [← image_singleton]; exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete {d})
      rw [← singleton_prod_singleton]
      exact ⟨(Topology.isClopen_singleton_nat n).isOpen.prod hdo,
        (singleton_nonempty _).prod (singleton_nonempty _)⟩
    · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
      exact Set.disjoint_singleton.mpr fun hp ↦ hne (congrArg singleton hp)
    · have hsU : ⋃₀ 𝒜 =
          Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)) ×ˢ
            Set.range (OnePoint.some : DiscreteMadIndex → CompactMadFan) := by
        ext ⟨x, y⟩
        constructor
        · intro hxy
          obtain ⟨_, ⟨⟨n, d⟩, rfl⟩, hp⟩ := mem_sUnion.mp hxy
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp hp)
          exact ⟨⟨n, rfl⟩, ⟨d, rfl⟩⟩
        · rintro ⟨⟨n, rfl⟩, ⟨d, rfl⟩⟩
          exact mem_sUnion.mpr ⟨_, ⟨(n, d), rfl⟩, rfl⟩
      rw [hsU]; exact dense_range_nat_psiOmega.prod OnePoint.denseRange_coe
  obtain ⟨A, hA_mem, hcov⟩ :=
    hsel.exists_selection_iteratedStar_eq_univ isOpenCover_psiFanCover (fun _ ↦ h𝒜)
  rw [iteratedStar_one] at hcov
  have hcnt : (⋃ k, A k).Countable := countable_iUnion fun k ↦ by
    obtain ⟨p, hp⟩ := hA_mem k; rw [← hp]; exact countable_singleton _
  exact starOf_ne_univ_psiFanCover_of_countable hcnt hcov

/-- The product `PsiOmega × CompactMadFan` is weakly Lindelöf. -/
theorem isWeaklyLindelof_psiOmega_prod_compactMadFan :
    IsWeaklyLindelof (PsiOmega × CompactMadFan) := by
  rw [isWeaklyLindelof_iff]
  intro 𝒰 h𝒰
  have hex : ∀ n : ℕ, ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧
      ({Topology.PsiSpace.nat n} : Set PsiOmega) ×ˢ (Set.univ : Set CompactMadFan) ⊆ ⋃₀ ℱ :=
    fun n ↦ by
      have hK : IsCompact (({Topology.PsiSpace.nat n} : Set PsiOmega) ×ˢ
          (Set.univ : Set CompactMadFan)) := isCompact_singleton.prod isCompact_univ
      obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hK.elim_finite_subcover_image
        (b := 𝒰) (c := id) (fun _ hU ↦ h𝒰.isOpen hU)
        (by simpa [← sUnion_eq_biUnion] using (subset_univ _).trans h𝒰.sUnion_eq_univ.symm.subset)
      exact ⟨ℱ, hℱsub, hℱfin, by simpa [← sUnion_eq_biUnion] using hℱcov⟩
  choose ℱ hℱsub hℱfin hℱcov using hex
  refine ⟨⋃ n, ℱ n, iUnion_subset hℱsub, countable_iUnion fun n ↦ (hℱfin n).countable, ?_⟩
  have hdense_sub :
      Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)) ×ˢ
        (Set.univ : Set CompactMadFan) ⊆ ⋃₀ (⋃ n, ℱ n) := by
    rintro ⟨_, y⟩ ⟨⟨n, rfl⟩, -⟩
    have hp_mem : (Topology.PsiSpace.nat n, y) ∈ ⋃₀ (ℱ n) :=
      hℱcov n ⟨mem_singleton_iff.mpr rfl, trivial⟩
    obtain ⟨U, hUℱ, hpU⟩ := mem_sUnion.mp hp_mem
    exact mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨n, hUℱ⟩, hpU⟩
  have hdense : Dense (Set.range (Topology.PsiSpace.nat (𝒜 := Topology.continuumMadFamily)) ×ˢ
      (Set.univ : Set CompactMadFan)) := dense_range_nat_psiOmega.prod dense_univ
  exact eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hdense_sub)

/-- The product `PsiOmega × CompactMadFan` is $1$-star-Lindelöf. -/
theorem isStarLindelof_one_psiOmega_prod_compactMadFan :
    IsStarLindelof 1 (PsiOmega × CompactMadFan) :=
  isWeaklyLindelof_psiOmega_prod_compactMadFan.isStarLindelof_one

/-- The product `PsiOmega × CompactMadFan` is selectively $2$-star-ccc. -/
theorem isSelectivelyStarCCC_two_psiOmega_prod_compactMadFan :
    IsSelectivelyStarCCC 2 (PsiOmega × CompactMadFan) :=
  isStarLindelof_one_psiOmega_prod_compactMadFan.isSelectivelyStarCCC_two

/-- The product `PsiOmega × CompactMadFan` is feebly compact. -/
theorem feeblyCompactSpace_psiOmega_prod_compactMadFan :
    FeeblyCompactSpace (PsiOmega × CompactMadFan) := by
  have : FeeblyCompactSpace PsiOmega :=
    Topology.feeblyCompactSpace_psiSpace Topology.isMaximalAlmostDisjointFamily_continuumMadFamily
  exact feeblyCompactSpace_prod_of_compactSpace

/-- The product `PsiOmega × CompactMadFan` satisfies the discrete countable chain condition
(DCCC). -/
theorem hasDCCC_psiOmega_prod_compactMadFan :
    HasDCCC (PsiOmega × CompactMadFan) := by
  have := feeblyCompactSpace_psiOmega_prod_compactMadFan
  exact hasDCCC_of_feeblyCompactSpace

/-- There exist nonempty Tychonoff spaces $X$ and $Y$ such that $X$ is selectively $1$-star-ccc,
$Y$ is compact, and $X \times Y$ is not selectively $1$-star-ccc. -/
theorem exists_not_isSelectivelyStarCCC_one_prod_compactSpace :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T35Space X ∧ T35Space Y ∧ Nonempty X ∧ Nonempty Y ∧
        IsSelectivelyStarCCC 1 X ∧ CompactSpace Y ∧ ¬ IsSelectivelyStarCCC 1 (X × Y) :=
  ⟨PsiOmega, CompactMadFan, inferInstance, inferInstance,
   t35Space_psiOmega, t35Space_compactMadFan, inferInstance, inferInstance,
   isSelectivelyStarCCC_one_psiOmega, inferInstance,
   not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan⟩

/-- There exist nonempty Tychonoff spaces $X$ and $Y$ such that $X$ is strongly $1$-star-Lindelöf,
$Y$ is compact, and $X \times Y$ is not strongly $1$-star-Lindelöf (`main.tex:292`). -/
theorem exists_not_isStronglyStarLindelof_one_prod_compactSpace :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T35Space X ∧ T35Space Y ∧ Nonempty X ∧ Nonempty Y ∧
        IsStronglyStarLindelof 1 X ∧ CompactSpace Y ∧ ¬ IsStronglyStarLindelof 1 (X × Y) :=
  ⟨PsiOmega, CompactMadFan, inferInstance, inferInstance,
   t35Space_psiOmega, t35Space_compactMadFan, inferInstance, inferInstance,
   isStronglyStarLindelof_one_psiOmega, inferInstance,
   not_isStronglyStarLindelof_one_psiOmega_prod_compactMadFan⟩

/-- There exist nonempty Tychonoff spaces $X$ and $Y$ such that $X$ is selectively $1$-star-ccc,
$Y$ is Lindelöf, and $X \times Y$ is not selectively $1$-star-ccc. -/
theorem exists_isSelectivelyStarCCC_one_prod_lindelofSpace_not_isSelectivelyStarCCC_one :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T35Space X ∧ T35Space Y ∧ Nonempty X ∧ Nonempty Y ∧
        IsSelectivelyStarCCC 1 X ∧ LindelofSpace Y ∧ ¬ IsSelectivelyStarCCC 1 (X × Y) :=
  ⟨PsiOmega, CompactMadFan, inferInstance, inferInstance,
   t35Space_psiOmega, t35Space_compactMadFan, inferInstance, inferInstance,
   isSelectivelyStarCCC_one_psiOmega, inferInstance,
   not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan⟩

/-- There exists a nonempty Tychonoff ($T_{3.5}$) space satisfying the discrete countable chain
condition (DCCC) that is not selectively $1$-star-ccc. -/
theorem exists_t35Space_hasDCCC_not_isSelectivelyStarCCC_one :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ Nonempty X ∧ HasDCCC X ∧ ¬ IsSelectivelyStarCCC 1 X :=
  ⟨PsiOmega × CompactMadFan, inferInstance, t35Space_psiOmega_prod_compactMadFan,
   inferInstance, hasDCCC_psiOmega_prod_compactMadFan,
   not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan⟩

/-- There exists a nonempty Tychonoff ($T_{3.5}$) selectively $2$-star-ccc space that is neither
strongly $1$-star-Lindelöf nor selectively $1$-star-ccc. -/
theorem exists_t35Space_isSelectivelyStarCCC_two_not_ssl_not_one :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ Nonempty X ∧ IsSelectivelyStarCCC 2 X ∧
        ¬ IsStronglyStarLindelof 1 X ∧ ¬ IsSelectivelyStarCCC 1 X :=
  ⟨PsiOmega × CompactMadFan, inferInstance, t35Space_psiOmega_prod_compactMadFan,
   inferInstance, isSelectivelyStarCCC_two_psiOmega_prod_compactMadFan,
   not_isStronglyStarLindelof_one_psiOmega_prod_compactMadFan,
   not_isSelectivelyStarCCC_one_psiOmega_prod_compactMadFan⟩

end PsiCompactProductExample

/-! ### Product of two Tychonoff Lindelöf spaces failing selectively $1$-star-ccc -/

section MichaelCantorProductExample

private lemma continuum_le_card_cantor_of_isClosed_not_countable {F : Set (ℕ → Bool)}
    (hF : IsClosed F) (hnc : ¬ F.Countable) : 𝔠 ≤ #F := by
  obtain ⟨P, hP, hPne, hPF⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hF hnc
  have : Nonempty ↥P := hPne.to_subtype
  have : CompactSpace ↥P := isCompact_iff_compactSpace.mp hP.closed.isCompact
  have : TotallySeparatedSpace (ℕ → Bool) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro f g hfg
    have ⟨k, hk⟩ : ∃ k : ℕ, f k ≠ g k := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    exact ⟨(fun x : ℕ → Bool ↦ x k) ⁻¹' {f k},
      (isClopen_discrete {f k}).preimage (continuous_apply k), rfl,
      fun hgk ↦ hk (mem_singleton_iff.mp hgk).symm⟩
  have hno_iso : ∀ x : ↥P, ¬ IsOpen ({x} : Set ↥P) := fun x hxo ↦ by
    obtain ⟨W, hWo, hWx⟩ := isOpen_induced_iff.mp hxo
    have hxW : x.1 ∈ W := by
      have : x ∈ (Subtype.val : ↥P → (ℕ → Bool)) ⁻¹' W := hWx.symm ▸ mem_singleton x; exact this
    obtain ⟨y, ⟨hyW, hyP⟩, hyne⟩ := preperfect_iff_nhds.mp hP.acc x.1 x.2 W (hWo.mem_nhds hxW)
    have hy_mem : (⟨y, hyP⟩ : ↥P) ∈ ({x} : Set ↥P) := by rw [← hWx]; exact hyW
    exact hyne (congrArg Subtype.val (mem_singleton_iff.mp hy_mem))
  exact (TopologicalSpace.continuum_le_mk_of_not_isOpen_singleton hno_iso).trans
    (Cardinal.mk_le_mk_of_subset hPF)

private lemma not_countable_univ_cantor : ¬ (Set.univ : Set (ℕ → Bool)).Countable := fun hcnt ↦ by
  have hge : 𝔠 ≤ #(Set.univ : Set (ℕ → Bool)) := by
    simpa only [range_id] using TopologicalSpace.continuum_le_mk_nat_fun_bool
  exact not_lt_of_ge (hge.trans hcnt.le_aleph0) Cardinal.aleph0_lt_continuum

private def UncountableClosedCantor : Type := {F : Set (ℕ → Bool) // IsClosed F ∧ ¬ F.Countable}

private instance instNonemptyUncountableClosedCantor : Nonempty UncountableClosedCantor :=
  ⟨⟨Set.univ, isClosed_univ, not_countable_univ_cantor⟩⟩

private lemma exists_surjective_uncountableClosedCantor :
    ∃ enum : Cardinal.continuum.{0}.ord.ToType → UncountableClosedCantor, Surjective enum := by
  let g : UncountableClosedCantor → {F : Set (ℕ → Bool) | IsClosed F} := fun F ↦ ⟨F.1, F.2.1⟩
  have hg : Injective g := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hle : #UncountableClosedCantor ≤ #Cardinal.continuum.{0}.ord.ToType := by
    rw [Cardinal.mk_ord_toType 𝔠]
    exact (Cardinal.mk_le_of_injective hg).trans (Descriptive.card_isClosed_le_continuum (ℕ → Bool))
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

private noncomputable def cantorClosedEnum :
    Cardinal.continuum.{0}.ord.ToType → UncountableClosedCantor :=
  exists_surjective_uncountableClosedCantor.choose

private lemma surjective_cantorClosedEnum : Surjective cantorClosedEnum :=
  exists_surjective_uncountableClosedCantor.choose_spec

private def prevTripleUnion {α : Cardinal.continuum.{0}.ord.ToType}
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α →
      (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) : Set (ℕ → Bool) :=
  (Set.range fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦ (prev β.1 β.2).1) ∪
  (Set.range fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦ (prev β.1 β.2).2.1) ∪
  (Set.range fun β : {β : Cardinal.continuum.{0}.ord.ToType // β < α} ↦ (prev β.1 β.2).2.2)

private lemma exists_three_distinct_cantor_step (α : Cardinal.continuum.{0}.ord.ToType)
    (prev : ∀ β : Cardinal.continuum.{0}.ord.ToType, β < α →
      (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) :
    ∃ t : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool),
      t.1 ∈ (cantorClosedEnum α).1 \ prevTripleUnion prev ∧
      t.2.1 ∈ (cantorClosedEnum α).1 \ prevTripleUnion prev ∧
      t.2.2 ∈ (cantorClosedEnum α).1 \ prevTripleUnion prev ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  let F : Set (ℕ → Bool) := (cantorClosedEnum α).1
  have hF : 𝔠 ≤ #F := continuum_le_card_cantor_of_isClosed_not_countable
    (cantorClosedEnum α).2.1 (cantorClosedEnum α).2.2
  let ι := {β : Cardinal.continuum.{0}.ord.ToType // β < α}
  have hι : #ι < 𝔠 := Descriptive.card_Iio_continuum_ord_toType_lt α
  let U : Set (ℕ → Bool) := prevTripleUnion prev
  have hU : #U < 𝔠 := by
    let S₁₂ : Set (ℕ → Bool) :=
      Set.range (fun β : ι ↦ (prev β.1 β.2).1) ∪ Set.range (fun β : ι ↦ (prev β.1 β.2).2.1)
    have h12 : #S₁₂ < 𝔠 := lt_of_le_of_lt
      ((Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le))
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι hι)
    exact lt_of_le_of_lt
      ((Cardinal.mk_union_le _ _).trans (add_le_add le_rfl Cardinal.mk_range_le))
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h12 hι)
  have hdiff_inf : (F \ U).Infinite := fun hfin ↦ by
    have : Finite ↥(F \ U) := hfin.to_subtype
    have hdiff_lt : #↥(F \ U) < 𝔠 :=
      (Cardinal.lt_aleph0_of_finite _).trans_le Cardinal.aleph0_le_continuum
    have hF_lt : #F < 𝔠 := by
      calc #F = #(F ∩ U ∪ F \ U : Set (ℕ → Bool)) := by rw [Set.inter_union_sdiff]
        _ ≤ #↥(F ∩ U) + #↥(F \ U) := Cardinal.mk_union_le _ _
        _ ≤ #U + #↥(F \ U) :=
          add_le_add (Cardinal.mk_le_mk_of_subset inter_subset_right) le_rfl
        _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hU hdiff_lt
    exact hF_lt.not_ge hF
  obtain ⟨x₁, hx₁⟩ := hdiff_inf.nonempty
  have hinf₂ : ((F \ U) \ {x₁}).Infinite := hdiff_inf.sdiff (finite_singleton x₁)
  obtain ⟨x₂, hx₂, hx₂₁⟩ := hinf₂.nonempty
  obtain ⟨x₃, ⟨hx₃, hx₃₁⟩, hx₃₂⟩ := (hinf₂.sdiff (finite_singleton x₂)).nonempty
  exact ⟨(x₁, x₂, x₃), hx₁, hx₂, hx₃, Ne.symm (mem_singleton_iff.not.mp hx₂₁),
    Ne.symm (mem_singleton_iff.not.mp hx₃₁), Ne.symm (mem_singleton_iff.not.mp hx₃₂)⟩

private noncomputable def cantorBernsteinTriples :
    Cardinal.continuum.{0}.ord.ToType → (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool) :=
  WellFoundedLT.fix fun α prev ↦ (exists_three_distinct_cantor_step α prev).choose

private lemma cantorBernsteinTriples_spec (α : Cardinal.continuum.{0}.ord.ToType) :
    let t := cantorBernsteinTriples α
    let U := prevTripleUnion (α := α) fun β _ ↦ cantorBernsteinTriples β
    t.1 ∈ (cantorClosedEnum α).1 \ U ∧ t.2.1 ∈ (cantorClosedEnum α).1 \ U ∧
    t.2.2 ∈ (cantorClosedEnum α).1 \ U ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have heq : cantorBernsteinTriples α =
      (exists_three_distinct_cantor_step α fun β _ ↦ cantorBernsteinTriples β).choose :=
    WellFoundedLT.fix_eq _ α
  simpa only [← heq] using
    (exists_three_distinct_cantor_step α fun β _ ↦ cantorBernsteinTriples β).choose_spec

private noncomputable def bernsteinCantor₁ : Set (ℕ → Bool) :=
  Set.range fun α ↦ (cantorBernsteinTriples α).1

private noncomputable def bernsteinCantor₂ : Set (ℕ → Bool) :=
  Set.range fun α ↦ (cantorBernsteinTriples α).2.1

private noncomputable def bernsteinCantor₃ : Set (ℕ → Bool) :=
  Set.range fun α ↦ (cantorBernsteinTriples α).2.2

private lemma disjoint_bernsteinCantor_12 : Disjoint bernsteinCantor₁ bernsteinCantor₂ := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact (cantorBernsteinTriples_spec β).2.1.2 (Or.inl (Or.inl ⟨⟨α, hlt⟩, hβ.symm⟩))
  · exact (cantorBernsteinTriples_spec α).2.2.2.1 hβ.symm
  · exact (cantorBernsteinTriples_spec α).1.2 (Or.inl (Or.inr ⟨⟨β, hgt⟩, hβ⟩))

private lemma disjoint_bernsteinCantor_13 : Disjoint bernsteinCantor₁ bernsteinCantor₃ := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact (cantorBernsteinTriples_spec β).2.2.1.2 (Or.inl (Or.inl ⟨⟨α, hlt⟩, hβ.symm⟩))
  · exact (cantorBernsteinTriples_spec α).2.2.2.2.1 hβ.symm
  · exact (cantorBernsteinTriples_spec α).1.2 (Or.inr ⟨⟨β, hgt⟩, hβ⟩)

private lemma disjoint_bernsteinCantor_23 : Disjoint bernsteinCantor₂ bernsteinCantor₃ := by
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact (cantorBernsteinTriples_spec β).2.2.1.2 (Or.inl (Or.inr ⟨⟨α, hlt⟩, hβ.symm⟩))
  · exact (cantorBernsteinTriples_spec α).2.2.2.2.2 hβ.symm
  · exact (cantorBernsteinTriples_spec α).2.1.2 (Or.inr ⟨⟨β, hgt⟩, hβ⟩)

private lemma countable_of_isClosed_subset_compl_bernsteinCantor₁ (F : Set (ℕ → Bool))
    (hF : IsClosed F) (hsub : F ⊆ bernsteinCantor₁ᶜ) : F.Countable := by
  by_contra hnc; obtain ⟨α, hα⟩ := surjective_cantorClosedEnum ⟨F, hF, hnc⟩
  have hF_eq : (cantorClosedEnum α).1 = F := congrArg Subtype.val hα
  exact hsub (hF_eq ▸ (cantorBernsteinTriples_spec α).1.1) ⟨α, rfl⟩

private lemma countable_of_isClosed_subset_compl_bernsteinCantor₂ (F : Set (ℕ → Bool))
    (hF : IsClosed F) (hsub : F ⊆ bernsteinCantor₂ᶜ) : F.Countable := by
  by_contra hnc; obtain ⟨α, hα⟩ := surjective_cantorClosedEnum ⟨F, hF, hnc⟩
  have hF_eq : (cantorClosedEnum α).1 = F := congrArg Subtype.val hα
  exact hsub (hF_eq ▸ (cantorBernsteinTriples_spec α).2.1.1) ⟨α, rfl⟩

private lemma not_countable_bernsteinCantor₃ : ¬ bernsteinCantor₃.Countable := fun hcnt ↦ by
  have hinj : Injective (fun α : Cardinal.continuum.{0}.ord.ToType ↦
      (cantorBernsteinTriples α).2.2) := fun α β h ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact ((cantorBernsteinTriples_spec β).2.2.1.2 (Or.inr ⟨⟨α, hlt⟩, h⟩)).elim
    · rfl
    · exact ((cantorBernsteinTriples_spec α).2.2.1.2 (Or.inr ⟨⟨β, hgt⟩, h.symm⟩)).elim
  have hge : 𝔠 ≤ #↥bernsteinCantor₃ := by
    rw [← Cardinal.mk_ord_toType 𝔠]
    exact Cardinal.mk_le_of_injective
      (f := fun α ↦ (⟨(cantorBernsteinTriples α).2.2, ⟨α, rfl⟩⟩ : ↥bernsteinCantor₃))
      fun _ _ h ↦ hinj (Subtype.mk.inj h)
  exact not_lt_of_ge (hge.trans hcnt.le_aleph0) Cardinal.aleph0_lt_continuum

/-- Michael-type topology on $\mathbb{N} \to \mathrm{Bool}$ isolating every point outside
$B \subseteq (\mathbb{N} \to \mathrm{Bool})$. -/
@[instance_reducible]
def michaelCantorTopology (B : Set (ℕ → Bool)) : TopologicalSpace (ℕ → Bool) where
  IsOpen W := ∀ x ∈ W, x ∈ B → W ∈ 𝓝 x
  isOpen_univ _ _ _ := univ_mem
  isOpen_inter _ _ h₁ h₂ x hx hxB := inter_mem (h₁ x hx.1 hxB) (h₂ x hx.2 hxB)
  isOpen_sUnion _ hS x hx hxB :=
    let ⟨W, hWS, hxW⟩ := mem_sUnion.mp hx
    mem_of_superset (hS W hWS x hxW hxB) (subset_sUnion_of_mem hWS)

/-- Characterization of open sets in `michaelCantorTopology B`. -/
theorem michaelCantorTopology_isOpen_iff {B W : Set (ℕ → Bool)} :
    IsOpen[michaelCantorTopology B] W ↔ ∀ x ∈ W, x ∈ B → W ∈ 𝓝 x := Iff.rfl

/-- The Cantor space $\mathbb{N} \to \mathrm{Bool}$ equipped with `michaelCantorTopology B`. -/
abbrev MichaelCantor (B : Set (ℕ → Bool)) : Type :=
  WithTopology (ℕ → Bool) (michaelCantorTopology B)

/-- Definitional unfolding equation for `MichaelCantor`. -/
theorem michaelCantor_def (B : Set (ℕ → Bool)) :
    MichaelCantor B = WithTopology (ℕ → Bool) (michaelCantorTopology B) := rfl

private lemma isOpen_michaelCantor_iff {B : Set (ℕ → Bool)} {W : Set (MichaelCantor B)} :
    IsOpen W ↔ ∀ x ∈ W, WithTopology.ofTopology x ∈ B →
      (WithTopology.toTopology (michaelCantorTopology B) ⁻¹' W) ∈
        𝓝 (WithTopology.ofTopology x) := by
  rw [WithTopology.isOpen_iff, michaelCantorTopology_isOpen_iff]
  exact ⟨fun h x hx hxB ↦ h (WithTopology.ofTopology x) (by simpa using hx) hxB,
    fun h y hy hyB ↦ h (WithTopology.toTopology _ y) hy hyB⟩

private lemma continuous_ofTopology_michaelCantor (B : Set (ℕ → Bool)) :
    Continuous (WithTopology.ofTopology : MichaelCantor B → (ℕ → Bool)) :=
  continuous_def.mpr fun _ hU ↦ isOpen_michaelCantor_iff.mpr fun _ hx _ ↦ hU.mem_nhds hx

private lemma isOpen_singleton_michaelCantor {B : Set (ℕ → Bool)} {x : MichaelCantor B}
    (hx : WithTopology.ofTopology x ∉ B) : IsOpen ({x} : Set (MichaelCantor B)) :=
  isOpen_michaelCantor_iff.mpr fun _ hy hyB ↦ (hx ((mem_singleton_iff.mp hy) ▸ hyB)).elim

private lemma t2Space_michaelCantor (B : Set (ℕ → Bool)) : T2Space (MichaelCantor B) where
  t2 x y hxy := by
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ :=
      t2_separation ((WithTopology.ofTopology_injective _).ne hxy)
    exact ⟨WithTopology.ofTopology ⁻¹' U, WithTopology.ofTopology ⁻¹' V,
      hUo.preimage (continuous_ofTopology_michaelCantor B),
      hVo.preimage (continuous_ofTopology_michaelCantor B),
      hxU, hyV, hUV.preimage WithTopology.ofTopology⟩

private lemma zeroDimensionalSpace_michaelCantor (B : Set (ℕ → Bool)) :
    ZeroDimensionalSpace (MichaelCantor B) :=
  zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.mpr fun x ↦
    Filter.hasBasis_iff.mpr fun W ↦ ⟨fun hW ↦ by
      obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.mp hW
      by_cases hxB : WithTopology.ofTopology x ∈ B
      · have hOnhds := isOpen_michaelCantor_iff.mp hOo x hxO hxB
        rw [nhds_pi] at hOnhds
        obtain ⟨I, hIfin, t, ht, hIt⟩ := Filter.mem_pi.mp hOnhds
        let C₀ : Set (ℕ → Bool) :=
          ⋂ i ∈ I, (fun y : ℕ → Bool ↦ y i) ⁻¹' {WithTopology.ofTopology x i}
        have hC₀cl : IsClopen C₀ :=
          ⟨isClosed_biInter fun i _ ↦
             (isClosed_discrete {WithTopology.ofTopology x i}).preimage (continuous_apply i),
           hIfin.isOpen_biInter fun i _ ↦
             (isOpen_discrete {WithTopology.ofTopology x i}).preimage (continuous_apply i)⟩
        have hC₀sub : C₀ ⊆ WithTopology.toTopology (michaelCantorTopology B) ⁻¹' O := fun y hy ↦
          hIt fun i hi ↦ by
            have hyi : y i = WithTopology.ofTopology x i :=
              mem_singleton_iff.mp (mem_iInter₂.mp hy i hi)
            rw [hyi]; exact mem_of_mem_nhds (ht i)
        refine ⟨WithTopology.ofTopology ⁻¹' C₀,
          ⟨hC₀cl.preimage (continuous_ofTopology_michaelCantor B),
           mem_iInter₂.mpr fun _ _ ↦ rfl⟩, fun z hz ↦ ?_⟩
        simpa using hOW (hC₀sub hz)
      · have hxc : IsClosed ({x} : Set (MichaelCantor B)) :=
          have := t2Space_michaelCantor B; isClosed_singleton
        exact ⟨{x}, ⟨⟨hxc, isOpen_singleton_michaelCantor hxB⟩, rfl⟩,
          singleton_subset_iff.mpr (hOW hxO)⟩,
    fun ⟨_, ⟨hVc, hxV⟩, hVW⟩ ↦ mem_of_superset (hVc.isOpen.mem_nhds hxV) hVW⟩

/-- For every $B \subseteq (\mathbb{N} \to \mathrm{Bool})$, `MichaelCantor B` is Tychonoff
($T_{3.5}$). -/
theorem t35Space_michaelCantor (B : Set (ℕ → Bool)) : T35Space (MichaelCantor B) := by
  have := t2Space_michaelCantor B
  have := zeroDimensionalSpace_michaelCantor B
  infer_instance

/-- Whenever every Cantor-closed subset disjoint from $B$ is countable, `MichaelCantor B` is a
Lindelöf space. -/
theorem lindelofSpace_michaelCantor {B : Set (ℕ → Bool)}
    (hBc : ∀ F : Set (ℕ → Bool), IsClosed F → F ⊆ Bᶜ → F.Countable) :
    LindelofSpace (MichaelCantor B) := by
  rw [← isLindelof_univ_iff]
  refine isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_
  have hex₁ : ∀ x : ↥B, ∃ (i : ι) (V : Set (ℕ → Bool)), IsOpen V ∧ x.1 ∈ V ∧
      V ⊆ WithTopology.toTopology (michaelCantorTopology B) ⁻¹' U i := fun x ↦ by
    obtain ⟨i, hxi⟩ :=
      mem_iUnion.mp (hUcov (mem_univ (WithTopology.toTopology (michaelCantorTopology B) x.1)))
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp
      (isOpen_michaelCantor_iff.mp (hUo i) _ hxi x.2)
    exact ⟨i, V, hVo, hxV, hVU⟩
  choose idx₁ V hVo hxV hVU using hex₁
  obtain ⟨S₁, hS₁cnt, hS₁eq⟩ := eq_open_union_countable V hVo
  let G : Set (ℕ → Bool) := ⋃ x : ↥B, V x
  have hGc_cnt : Gᶜ.Countable := hBc Gᶜ (isOpen_iUnion hVo).isClosed_compl
    fun y hy hyB ↦ hy (mem_iUnion.mpr ⟨⟨y, hyB⟩, hxV ⟨y, hyB⟩⟩)
  have : Countable ↥Gᶜ := hGc_cnt.to_subtype
  choose idx₂ hidx₂ using fun y : ↥Gᶜ ↦
    mem_iUnion.mp (hUcov (mem_univ (WithTopology.toTopology (michaelCantorTopology B) y.1)))
  refine ⟨idx₁ '' S₁ ∪ Set.range idx₂,
    (hS₁cnt.image idx₁).union (countable_range idx₂), fun z _ ↦ ?_⟩
  by_cases hzG : WithTopology.ofTopology z ∈ G
  · change WithTopology.ofTopology z ∈ ⋃ x : ↥B, V x at hzG
    rw [← hS₁eq] at hzG
    obtain ⟨x, hxS₁, hzV⟩ := mem_iUnion₂.mp hzG
    exact mem_iUnion₂.mpr ⟨idx₁ x, Or.inl ⟨x, hxS₁, rfl⟩, by simpa using hVU x hzV⟩
  · exact mem_iUnion₂.mpr
      ⟨idx₂ ⟨WithTopology.ofTopology z, hzG⟩, Or.inr ⟨⟨_, hzG⟩, rfl⟩,
       by simpa using hidx₂ ⟨WithTopology.ofTopology z, hzG⟩⟩

private lemma not_isStarLindelof_one_michaelCantor_prod :
    ¬ IsStarLindelof 1 (MichaelCantor bernsteinCantor₁ × MichaelCantor bernsteinCantor₂) := by
  intro hSL
  let D₃ : Set (MichaelCantor bernsteinCantor₁ × MichaelCantor bernsteinCantor₂) :=
    {p | WithTopology.ofTopology p.1 = WithTopology.ofTopology p.2 ∧
      WithTopology.ofTopology p.1 ∈ bernsteinCantor₃}
  have hD₃c_open : IsOpen D₃ᶜ := by
    refine isOpen_iff_forall_mem_open.mpr fun ⟨a, b⟩ hab ↦ ?_
    by_cases heq : WithTopology.ofTopology a = WithTopology.ofTopology b
    · have ha₃ : WithTopology.ofTopology a ∉ bernsteinCantor₃ := fun ha₃ ↦ hab ⟨heq, ha₃⟩
      by_cases ha₁ : WithTopology.ofTopology a ∈ bernsteinCantor₁
      · have hb₂ : WithTopology.ofTopology b ∉ bernsteinCantor₂ :=
          heq ▸ Set.disjoint_left.mp disjoint_bernsteinCantor_12 ha₁
        refine ⟨Set.univ ×ˢ {b}, ?_,
          isOpen_univ.prod (isOpen_singleton_michaelCantor hb₂), trivial, rfl⟩
        rintro ⟨x, y⟩ ⟨-, hyb⟩ ⟨hxy, hx₃⟩; rw [mem_singleton_iff] at hyb
        exact ha₃ (heq ▸ (congrArg WithTopology.ofTopology hyb) ▸ hxy ▸ hx₃)
      · refine ⟨{a} ×ˢ Set.univ, ?_,
          (isOpen_singleton_michaelCantor ha₁).prod isOpen_univ, rfl, trivial⟩
        rintro ⟨x, y⟩ ⟨hxa, -⟩ ⟨_, hx₃⟩; rw [mem_singleton_iff] at hxa
        exact ha₃ ((congrArg WithTopology.ofTopology hxa) ▸ hx₃)
    · obtain ⟨U₁, U₂, hU₁o, hU₂o, haU₁, hbU₂, hdisj⟩ := t2_separation heq
      refine ⟨(WithTopology.ofTopology ⁻¹' U₁) ×ˢ (WithTopology.ofTopology ⁻¹' U₂), ?_,
        (hU₁o.preimage (continuous_ofTopology_michaelCantor _)).prod
          (hU₂o.preimage (continuous_ofTopology_michaelCantor _)), haU₁, hbU₂⟩
      rintro ⟨x, y⟩ ⟨hxU₁, hyU₂⟩ ⟨hxy, -⟩; exact hdisj.le_bot ⟨hxU₁, hxy ▸ hyU₂⟩
  let diagPt : ↥bernsteinCantor₃ →
      MichaelCantor bernsteinCantor₁ × MichaelCantor bernsteinCantor₂ :=
    fun x ↦ (WithTopology.toTopology _ x.1, WithTopology.toTopology _ x.1)
  have hdiag_open : ∀ x : ↥bernsteinCantor₃, IsOpen ({diagPt x} : Set _) := fun x ↦ by
    have hx₁ : WithTopology.ofTopology (WithTopology.toTopology
        (michaelCantorTopology bernsteinCantor₁) x.1) ∉ bernsteinCantor₁ :=
      Set.disjoint_right.mp disjoint_bernsteinCantor_13 x.2
    have hx₂ : WithTopology.ofTopology (WithTopology.toTopology
        (michaelCantorTopology bernsteinCantor₂) x.1) ∉ bernsteinCantor₂ :=
      Set.disjoint_right.mp disjoint_bernsteinCantor_23 x.2
    rw [← singleton_prod_singleton]
    exact (isOpen_singleton_michaelCantor hx₁).prod (isOpen_singleton_michaelCantor hx₂)
  let 𝒰 : Set (Set (MichaelCantor bernsteinCantor₁ × MichaelCantor bernsteinCantor₂)) :=
    insert D₃ᶜ (Set.range fun x : ↥bernsteinCantor₃ ↦ ({diagPt x} : Set _))
  have h𝒰 : Topology.IsOpenCover 𝒰 := by
    rw [Topology.isOpenCover_iff]
    refine ⟨?_, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
    · rintro U (rfl | ⟨x, rfl⟩)
      · exact hD₃c_open
      · exact hdiag_open x
    · by_cases hp : p ∈ D₃
      · have hp_eq : p = diagPt ⟨WithTopology.ofTopology p.1, hp.2⟩ :=
          Prod.ext rfl ((WithTopology.ofTopology_injective _) hp.1.symm)
        exact mem_sUnion.mpr ⟨{diagPt ⟨WithTopology.ofTopology p.1, hp.2⟩},
          Or.inr ⟨⟨WithTopology.ofTopology p.1, hp.2⟩, rfl⟩, hp_eq ▸ rfl⟩
      · exact mem_sUnion.mpr ⟨D₃ᶜ, Or.inl rfl, hp⟩
  have hU_uniq : ∀ (x : ↥bernsteinCantor₃) {U}, U ∈ 𝒰 → diagPt x ∈ U → U = {diagPt x} := by
    rintro x U (rfl | ⟨y, rfl⟩) hxU
    · exact (hxU ⟨rfl, x.2⟩).elim
    · rw [mem_singleton_iff.mp hxU]
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hSL.exists_countable_subfamily h𝒰
  rw [iteratedStar_one] at hcov
  let g : ↥bernsteinCantor₃ →
      Set (MichaelCantor bernsteinCantor₁ × MichaelCantor bernsteinCantor₂) := fun x ↦ {diagPt x}
  have hg_inj : Injective g := fun x y hxy ↦
    Subtype.ext (congrArg (fun p ↦ WithTopology.ofTopology p.1) (singleton_injective hxy))
  have hpre_univ : g ⁻¹' 𝒰' = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU𝒰, ⟨q, hqU, hqU'⟩, hxU⟩ :=
      Topology.mem_starOf.mp (hcov.symm ▸ mem_univ (diagPt x))
    rw [hU_uniq x hU𝒰 hxU, mem_singleton_iff] at hqU; subst hqU
    obtain ⟨V, hV𝒰', hxV⟩ := mem_sUnion.mp hqU'
    change {diagPt x} ∈ 𝒰'; rwa [← hU_uniq x (h𝒰'sub hV𝒰') hxV]
  have huniv_cnt : (Set.univ : Set ↥bernsteinCantor₃).Countable :=
    hpre_univ ▸ h𝒰'cnt.preimage hg_inj
  have : Countable ↥bernsteinCantor₃ := countable_univ_iff.mp huniv_cnt
  exact not_countable_bernsteinCantor₃ (Set.to_countable bernsteinCantor₃)

/-- There exist two nonempty Tychonoff ($T_{3.5}$) Lindelöf spaces whose product is not selectively
$1$-star-ccc. -/
theorem exists_t35Space_lindelofSpace_prod_not_isSelectivelyStarCCC_one :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      T35Space X ∧ T35Space Y ∧ Nonempty X ∧ Nonempty Y ∧
        LindelofSpace X ∧ LindelofSpace Y ∧ ¬ IsSelectivelyStarCCC 1 (X × Y) :=
  ⟨MichaelCantor bernsteinCantor₁, MichaelCantor bernsteinCantor₂, inferInstance, inferInstance,
   t35Space_michaelCantor bernsteinCantor₁, t35Space_michaelCantor bernsteinCantor₂,
   ⟨WithTopology.toTopology _ fun _ ↦ false⟩, ⟨WithTopology.toTopology _ fun _ ↦ false⟩,
   lindelofSpace_michaelCantor countable_of_isClosed_subset_compl_bernsteinCantor₁,
   lindelofSpace_michaelCantor countable_of_isClosed_subset_compl_bernsteinCantor₂,
   fun h ↦ not_isStarLindelof_one_michaelCantor_prod h.isStarLindelof_one⟩

end MichaelCantorProductExample

end Papers.arxiv_2409_15726
