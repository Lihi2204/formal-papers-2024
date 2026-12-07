module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

/-!
# Kakutani Induced Transformations and Kac's Return-Time Formula

This module formalizes Section 5's two foundational ergodic lemmas (`Lemma 5.1` and `Lemma 5.2`)
from `arXiv:2404.00078`:

- **Poincaré recurrence and first return** (`firstReturnTime`, `returnLevelSet`,
  `measure_diff_iUnion_returnLevelSet_eq_zero`): for any measure-preserving map `T` on a finite
  measure space and measurable `S`, `μ`-almost every `x ∈ S` returns to `S`, yielding the
  measurable pairwise disjoint partition `S_n = { x ∈ S | n_S(x) = n }` (`n ≥ 1`, eq. (5.2)).
- **Lemma 5.1 (`lem51_comap`, `lem51_inducedProb`)**: for a measurable bijection `e : X ≃ᵐ X`
  preserving a finite measure `μ` and measurable `S ⊆ X`, the Kakutani induced transformation
  `inducedMapSubtype e S : S → S` preserves both `μ.comap Subtype.val` and its normalized induced
  probability measure `inducedProbMeasure μ S`.
- **Lemma 5.2 (`lem52`, `lem52_tsum`)**: for an ergodic measure-preserving transformation `T` on a
  probability space `(X, μ)` and measurable `S` with `0 < μ S`, Kac's formula
  `∫⁻ x in S, (firstReturnTime T S x : ℝ≥0∞) ∂μ = 1` holds (eq. (5.1)), together with the
  pairwise disjoint Kakutani skyscraper partition `S_{n,k} = e^[k] '' S_n` (eqs. (5.6)–(5.11)).
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section FirstReturn

variable {X : Type*}

/-- First return time `n_S(x) = inf { n ≥ 1 | T^[n] x ∈ S }` (`0` if `x` never returns). -/
@[expose]
noncomputable def firstReturnTime (T : X → X) (S : Set X) (x : X) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ T^[n] x ∈ S }

lemma firstReturnTime_def (T : X → X) (S : Set X) (x : X) :
    firstReturnTime T S x = sInf { n : ℕ | 1 ≤ n ∧ T^[n] x ∈ S } := rfl

/-- Induced transformation `T|_S(x) = T^{n_S(x)}(x)` (identity on points that never return). -/
@[expose]
noncomputable def inducedMap (T : X → X) (S : Set X) (x : X) : X :=
  T^[firstReturnTime T S x] x

lemma inducedMap_def (T : X → X) (S : Set X) (x : X) :
    inducedMap T S x = T^[firstReturnTime T S x] x := rfl

/-- Subtype-valued induced transformation `T|_S : S → S` (`x` on the null non-returning set). -/
@[expose]
noncomputable def inducedMapSubtype (T : X → X) (S : Set X) (x : S) : S :=
  by classical
     exact if h : ∃ n : ℕ, 1 ≤ n ∧ T^[n] x.1 ∈ S then
       ⟨T^[firstReturnTime T S x.1] x.1, (Nat.sInf_mem (show ({n | _}).Nonempty from h)).2⟩
     else x

/-- Equation (5.2) level set `S_n = { x ∈ S | n_S(x) = n }` for `n ≥ 1` (`∅` for `n = 0`). -/
@[expose]
def returnLevelSet (T : X → X) (S : Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => (S ∩ T^[n + 1] ⁻¹' S) \ ⋃ m ∈ Ico 1 (n + 1), (S ∩ T^[m] ⁻¹' S)

lemma mem_returnLevelSet_iff {T : X → X} {S : Set X} {n : ℕ} {x : X} :
    x ∈ returnLevelSet T S n ↔
      1 ≤ n ∧ x ∈ S ∧ T^[n] x ∈ S ∧ ∀ m, 1 ≤ m → m < n → T^[m] x ∉ S := by
  cases n with
  | zero => simp [returnLevelSet]
  | succ n =>
    simp only [returnLevelSet, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_iUnion, mem_Ico,
      not_exists, not_and, exists_prop, Nat.succ_le_iff, Nat.zero_lt_succ, true_and]
    constructor
    · rintro ⟨⟨hxS, hnx⟩, hno⟩
      exact ⟨hxS, hnx, fun m hm1 hmn hmS ↦ hno m ⟨hm1, hmn⟩ hxS hmS⟩
    · rintro ⟨hxS, hnx, hno⟩
      exact ⟨⟨hxS, hnx⟩, fun m ⟨hm1, hmn⟩ _ hmS ↦ hno m hm1 hmn hmS⟩

lemma measurableSet_returnLevelSet [MeasurableSpace X] {T : X → X} (hTm : Measurable T)
    {S : Set X} (hSm : MeasurableSet S) (n : ℕ) : MeasurableSet (returnLevelSet T S n) := by
  cases n with
  | zero => exact MeasurableSet.empty
  | succ n =>
    refine (hSm.inter (hSm.preimage (hTm.iterate (n + 1)))).diff ?_
    exact MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
      hSm.inter (hSm.preimage (hTm.iterate m))

lemma returnLevelSet_subset {T : X → X} {S : Set X} (n : ℕ) :
    returnLevelSet T S n ⊆ S := fun _ hx ↦ (mem_returnLevelSet_iff.mp hx).2.1

lemma pairwise_disjoint_returnLevelSet (T : X → X) (S : Set X) :
    Pairwise (fun m n ↦ Disjoint (returnLevelSet T S m) (returnLevelSet T S n)) := by
  intro m n hmn
  rw [disjoint_left]
  intro x hxm hxn
  rw [mem_returnLevelSet_iff] at hxm hxn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · exact hxn.2.2.2 m hxm.1 hlt hxm.2.2.1
  · exact hxm.2.2.2 n hxn.1 hgt hxn.2.2.1

lemma firstReturnTime_eq_of_mem_returnLevelSet {T : X → X} {S : Set X} {n : ℕ} {x : X}
    (hx : x ∈ returnLevelSet T S n) : firstReturnTime T S x = n := by
  rcases mem_returnLevelSet_iff.mp hx with ⟨hn1, _, hnx, hno⟩
  refine le_antisymm (Nat.sInf_le ⟨hn1, hnx⟩) ?_
  by_contra! hlt
  have hne : ({ m : ℕ | 1 ≤ m ∧ T^[m] x ∈ S }).Nonempty := ⟨n, hn1, hnx⟩
  have hspec := Nat.sInf_mem hne
  exact hno _ hspec.1 hlt hspec.2

lemma mem_returnLevelSet_firstReturnTime {T : X → X} {S : Set X} {x : X}
    (hxS : x ∈ S) (hret : ∃ n : ℕ, 1 ≤ n ∧ T^[n] x ∈ S) :
    x ∈ returnLevelSet T S (firstReturnTime T S x) := by
  have hspec := Nat.sInf_mem (show ({ n : ℕ | 1 ≤ n ∧ T^[n] x ∈ S }).Nonempty from hret)
  refine mem_returnLevelSet_iff.mpr ⟨hspec.1, hxS, hspec.2, fun m hm1 hmlt hmS ↦ ?_⟩
  exact hmlt.not_ge (Nat.sInf_le ⟨hm1, hmS⟩)

lemma iUnion_returnLevelSet_eq (T : X → X) (S : Set X) :
    (⋃ n : ℕ, returnLevelSet T S (n + 1)) = { x ∈ S | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x ∈ S } := by
  ext x
  simp only [mem_iUnion, mem_sep_iff, mem_returnLevelSet_iff]
  constructor
  · rintro ⟨n, _, hxS, hnx, _⟩
    exact ⟨hxS, n + 1, Nat.succ_pos n, hnx⟩
  · rintro ⟨hxS, hret⟩
    have hm := mem_returnLevelSet_firstReturnTime hxS hret
    obtain ⟨hn1, _, hnx, hno⟩ := mem_returnLevelSet_iff.mp hm
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : firstReturnTime T S x ≠ 0)
    rw [Nat.succ_eq_add_one] at hk
    refine ⟨k, ?_⟩
    rw [← hk]
    exact ⟨hn1, hxS, hnx, hno⟩

/-- Poincaré recurrence: for any measure-preserving map `T` on a finite measure space and any
measurable `S`, the non-returning subset `S \ ⋃_{n≥1} S_n` has measure `0`. -/
theorem measure_diff_iUnion_returnLevelSet_eq_zero [MeasurableSpace X] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hmp : MeasurePreserving T μ μ) {S : Set X} (hSm : MeasurableSet S) :
    μ (S \ ⋃ n : ℕ, returnLevelSet T S (n + 1)) = 0 := by
  let N := S \ ⋃ n : ℕ, returnLevelSet T S (n + 1)
  have hNm : MeasurableSet N :=
    hSm.diff (MeasurableSet.iUnion fun n ↦ measurableSet_returnLevelSet hmp.measurable hSm _)
  have hN_spec : ∀ x, x ∈ N ↔ x ∈ S ∧ ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ S := fun x ↦ by
    simp only [N, Set.mem_sdiff, iUnion_returnLevelSet_eq, mem_sep_iff, not_and, not_exists]
    exact ⟨fun ⟨hxS, h⟩ ↦ ⟨hxS, fun n hn1 ↦ h hxS n hn1⟩, fun ⟨hxS, h⟩ ↦ ⟨hxS, fun _ ↦ h⟩⟩
  have hdisj : Pairwise (fun j k : ℕ ↦ Disjoint (T^[j] ⁻¹' N) (T^[k] ⁻¹' N)) := by
    intro j k hjk
    rw [disjoint_left]
    intro x hxj hxk
    rw [mem_preimage, hN_spec] at hxj hxk
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
    · have hk_eq : T^[k] x = T^[k - j] (T^[j] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hxj.2 (k - j) (by omega) (hk_eq ▸ hxk.1)
    · have hj_eq : T^[j] x = T^[j - k] (T^[k] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      exact hxk.2 (j - k) (by omega) (hj_eq ▸ hxj.1)
  by_contra hne
  have hpos : 0 < μ N := pos_iff_ne_zero.mpr hne
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt hpos.ne' (measure_ne_top μ univ)
  have hsum_eq : μ (⋃ j ∈ Finset.range K, T^[j] ⁻¹' N) = (K : ℝ≥0∞) * μ N := by
    rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
      (fun j _ ↦ hNm.preimage (hmp.measurable.iterate j))]
    have hconst : ∀ j : ℕ, μ (T^[j] ⁻¹' N) = μ N := fun j ↦
      (hmp.iterate j).measure_preimage hNm.nullMeasurableSet
    simp [hconst]
  exact absurd (hsum_eq ▸ measure_mono (subset_univ _)) hK.not_ge

lemma measurable_firstReturnTime_on_subtype [MeasurableSpace X] {T : X → X} (hTm : Measurable T)
    {S : Set X} (hSm : MeasurableSet S) : Measurable (fun x : S ↦ firstReturnTime T S x.1) := by
  refine measurable_to_countable' fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hpre : (fun x : S ↦ firstReturnTime T S x.1) ⁻¹' {0} =
        Subtype.val ⁻¹' (S \ ⋃ k : ℕ, returnLevelSet T S (k + 1)) := by
      ext ⟨x, hxS⟩
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, iUnion_returnLevelSet_eq,
        mem_sep_iff]
      constructor
      · intro h0
        refine ⟨hxS, fun ⟨_, k, hk1, hkx⟩ ↦ ?_⟩
        have hne : ({ m : ℕ | 1 ≤ m ∧ T^[m] x ∈ S }).Nonempty := ⟨k, hk1, hkx⟩
        have hpos : 1 ≤ firstReturnTime T S x := (Nat.sInf_mem hne).1
        omega
      · rintro ⟨_, hno⟩
        have hemp : { k : ℕ | 1 ≤ k ∧ T^[k] x ∈ S } = ∅ :=
          eq_empty_of_forall_notMem fun k ⟨hk1, hkx⟩ ↦ hno ⟨hxS, k, hk1, hkx⟩
        simp [firstReturnTime, hemp]
    rw [hpre]
    exact (hSm.diff (MeasurableSet.iUnion fun k ↦ measurableSet_returnLevelSet hTm hSm _)).preimage
      measurable_subtype_coe
  · have hpre : (fun x : S ↦ firstReturnTime T S x.1) ⁻¹' {n} =
        Subtype.val ⁻¹' (returnLevelSet T S n) := by
      ext ⟨x, hxS⟩
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hn
        have hne : ({ k : ℕ | 1 ≤ k ∧ T^[k] x ∈ S }).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          simp [firstReturnTime, hemp] at hn
          omega
        exact hn ▸ mem_returnLevelSet_firstReturnTime hxS hne
      · intro hmem
        exact firstReturnTime_eq_of_mem_returnLevelSet hmem
    rw [hpre]
    exact (measurableSet_returnLevelSet hTm hSm n).preimage measurable_subtype_coe

lemma measurable_inducedMapSubtype [MeasurableSpace X] {T : X → X} (hTm : Measurable T)
    {S : Set X} (hSm : MeasurableSet S) : Measurable (inducedMapSubtype T S) := by
  have hfun : (fun x : S ↦ (inducedMapSubtype T S x).1) =
      fun x : S ↦ T^[firstReturnTime T S x.1] x.1 := by
    ext ⟨x, hxS⟩
    dsimp only [inducedMapSubtype]
    split_ifs with h
    · rfl
    · have hemp : { k : ℕ | 1 ≤ k ∧ T^[k] x ∈ S } = ∅ :=
        eq_empty_of_forall_notMem fun k hk ↦ h ⟨k, hk⟩
      simp [firstReturnTime, hemp]
  have hr : Measurable (fun x : S ↦ firstReturnTime T S x.1) :=
    measurable_firstReturnTime_on_subtype hTm hSm
  have hm : Measurable (fun x : S ↦ T^[firstReturnTime T S x.1] x.1) := by
    intro U hU
    have hpre : (fun x : S ↦ T^[firstReturnTime T S x.1] x.1) ⁻¹' U =
        ⋃ k : ℕ, { x : S | firstReturnTime T S x.1 = k } ∩ { x : S | T^[k] x.1 ∈ U } := by
      ext x; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hr (measurableSet_singleton k)).inter
        ((hU.preimage (hTm.iterate k)).preimage measurable_subtype_coe)
  have hmem : ∀ x : S, T^[firstReturnTime T S x.1] x.1 ∈ S := fun x ↦ by
    rw [← congr_fun hfun x]; exact (inducedMapSubtype T S x).2
  have heq : inducedMapSubtype T S = fun x : S ↦ ⟨T^[firstReturnTime T S x.1] x.1, hmem x⟩ :=
    funext fun x ↦ Subtype.ext (congr_fun hfun x)
  rw [heq]
  exact hm.subtype_mk

end FirstReturn

section KakutaniLemma51

variable {X : Type*} [MeasurableSpace X]

private lemma iterate_apply_symm (e : X ≃ᵐ X) (n : ℕ) (x : X) :
    e^[n] ((e.symm)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply]
    exact ih x

private lemma iterate_symm_apply (e : X ≃ᵐ X) (n : ℕ) (x : X) :
    (e.symm)^[n] (e^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply]
    exact ih x

private lemma iterate_symm_iterate_sub {e : X ≃ᵐ X} {m n : ℕ} (hmn : m ≤ n) (x : X) :
    (e.symm)^[m] (e^[n] x) = e^[n - m] x := by
  have hcomp : e^[n] x = e^[m] (e^[n - m] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn]
  rw [hcomp, iterate_symm_apply]

private lemma iterate_iterate_symm_sub {e : X ≃ᵐ X} {m n : ℕ} (hmn : m ≤ n) (y : X) :
    e^[m] ((e.symm)^[n] y) = (e.symm)^[n - m] y := by
  have hcomp : (e.symm)^[n] y = (e.symm)^[m] ((e.symm)^[n - m] y) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn]
  rw [hcomp, iterate_apply_symm]

lemma returnLevelSet_symm_eq_image (e : X ≃ᵐ X) (S : Set X) (n : ℕ) :
    returnLevelSet (⇑e.symm) S n = e^[n] '' returnLevelSet e S n := by
  ext y
  simp only [mem_returnLevelSet_iff, mem_image]
  constructor
  · rintro ⟨hn1, hyS, hyn, hno⟩
    refine ⟨(e.symm)^[n] y, ⟨hn1, hyn, ?_, ?_⟩, iterate_apply_symm e n y⟩
    · rwa [iterate_apply_symm]
    · intro m hm1 hmn
      rw [iterate_iterate_symm_sub hmn.le]
      exact hno (n - m) (by omega) (by omega)
  · rintro ⟨x, ⟨hn1, hxS, hnx, hno⟩, rfl⟩
    refine ⟨hn1, hnx, ?_, ?_⟩
    · rwa [iterate_symm_apply]
    · intro m hm1 hmn
      rw [iterate_symm_iterate_sub hmn.le]
      exact hno (n - m) (by omega) (by omega)

/-- **Lemma 5.1** (Kakutani 1943, unnormalized induced measure): for a measurable bijection
`e : X ≃ᵐ X` preserving a finite measure `μ` and measurable `S ⊆ X`, `inducedMapSubtype e S`
preserves `μ.comap Subtype.val`. -/
theorem lem51_comap (e : X ≃ᵐ X) {μ : Measure X} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving e μ μ) {S : Set X} (hSm : MeasurableSet S) :
    MeasurePreserving (inducedMapSubtype e S) (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  have hm_emb : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hSm
  refine ⟨measurable_inducedMapSubtype hmp.measurable hSm, ?_⟩
  ext A hAm
  rw [Measure.map_apply (measurable_inducedMapSubtype hmp.measurable hSm) hAm,
    hm_emb.comap_apply, hm_emb.comap_apply]
  have hAm_val : MeasurableSet (Subtype.val '' A) := hm_emb.measurableSet_image.mpr hAm
  let A' : Set X := Subtype.val '' A
  let P : Set X := Subtype.val '' ((inducedMapSubtype e S) ⁻¹' A)
  have hP_sub : P ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hA'_sub : A' ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let S_ret := ⋃ n : ℕ, returnLevelSet e S (n + 1)
  let S_symm := ⋃ n : ℕ, returnLevelSet (⇑e.symm) S (n + 1)
  have hS_ret_m : MeasurableSet S_ret :=
    MeasurableSet.iUnion fun n ↦ measurableSet_returnLevelSet hmp.measurable hSm _
  have hmp_symm : MeasurePreserving e.symm μ μ := hmp.symm e
  have hN_ret : μ (S \ S_ret) = 0 := measure_diff_iUnion_returnLevelSet_eq_zero hmp hSm
  have hN_symm : μ (S \ S_symm) = 0 := measure_diff_iUnion_returnLevelSet_eq_zero hmp_symm hSm
  have hP_ae : μ P = μ (P ∩ S_ret) := by
    have heq : P = (P ∩ S_ret) ∪ (P \ S_ret) := (inter_union_sdiff P S_ret).symm
    nth_rw 1 [heq]
    rw [measure_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [mem_inter_iff] at h1; rw [Set.mem_sdiff] at h2; exact h2.2 h1.2)
      ((hm_emb.measurableSet_image.mpr
        (hAm.preimage (measurable_inducedMapSubtype hmp.measurable hSm))).diff hS_ret_m),
      measure_mono_null (sdiff_subset_sdiff_left hP_sub) hN_ret, add_zero]
  have hA'_ae : μ A' = μ (A' ∩ S_symm) := by
    have heq : A' = (A' ∩ S_symm) ∪ (A' \ S_symm) := (inter_union_sdiff A' S_symm).symm
    nth_rw 1 [heq]
    rw [measure_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [mem_inter_iff] at h1; rw [Set.mem_sdiff] at h2; exact h2.2 h1.2)
      (hAm_val.diff (MeasurableSet.iUnion fun n ↦
        measurableSet_returnLevelSet hmp_symm.measurable hSm _)),
      measure_mono_null (sdiff_subset_sdiff_left hA'_sub) hN_symm, add_zero]
  rw [hP_ae, hA'_ae]
  have hP_decomp : P ∩ S_ret = ⋃ n : ℕ, (returnLevelSet e S (n + 1) ∩ (e^[n + 1]) ⁻¹' A') := by
    ext x
    simp only [P, S_ret, mem_inter_iff, mem_image, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨⟨⟨x', hx'S⟩, hx'A, rfl⟩, n, hxn⟩
      refine ⟨n, hxn, ?_⟩
      have hret : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x' ∈ S := ⟨n + 1, Nat.succ_pos n,
        (mem_returnLevelSet_iff.mp hxn).2.2.1⟩
      have hfr := firstReturnTime_eq_of_mem_returnLevelSet hxn
      dsimp only [inducedMapSubtype] at hx'A
      simp only [hret, ↓reduceDIte, hfr] at hx'A
      exact ⟨_, hx'A, rfl⟩
    · rintro ⟨n, hxn, hnxA⟩
      have hxS : x ∈ S := returnLevelSet_subset (n + 1) hxn
      have hret : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ S := ⟨n + 1, Nat.succ_pos n,
        (mem_returnLevelSet_iff.mp hxn).2.2.1⟩
      have hfr := firstReturnTime_eq_of_mem_returnLevelSet hxn
      refine ⟨⟨⟨x, hxS⟩, ?_, rfl⟩, n, hxn⟩
      dsimp only [inducedMapSubtype]
      simp only [hret, ↓reduceDIte, hfr]
      rcases hnxA with ⟨y, hyA, hyx⟩
      exact (Subtype.ext hyx.symm : ⟨_, _⟩ = y) ▸ hyA
  have hA'_decomp :
      A' ∩ S_symm = ⋃ n : ℕ, ((e^[n + 1] '' returnLevelSet e S (n + 1)) ∩ A') := by
    ext y
    simp only [S_symm, mem_inter_iff, mem_iUnion, returnLevelSet_symm_eq_image, mem_image]
    tauto
  rw [hP_decomp, hA'_decomp]
  rw [measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun x hxi hxj ↦ by
      rw [mem_inter_iff] at hxi hxj
      exact disjoint_left.mp (pairwise_disjoint_returnLevelSet e S (by omega)) hxi.1 hxj.1)
      (fun n ↦ (measurableSet_returnLevelSet hmp.measurable hSm _).inter
        (hAm_val.preimage (hmp.measurable.iterate (n + 1)))),
    measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun y hyi hyj ↦ by
      rw [mem_inter_iff] at hyi hyj
      rw [← returnLevelSet_symm_eq_image] at hyi hyj
      exact disjoint_left.mp (pairwise_disjoint_returnLevelSet e.symm S (by omega)) hyi.1 hyj.1)
      (fun n ↦ by
        rw [← returnLevelSet_symm_eq_image]
        exact (measurableSet_returnLevelSet hmp_symm.measurable hSm _).inter hAm_val)]
  refine tsum_congr fun n ↦ ?_
  have hpre_eq : returnLevelSet e S (n + 1) ∩ (e^[n + 1]) ⁻¹' A' =
      (e^[n + 1]) ⁻¹' ((e^[n + 1] '' returnLevelSet e S (n + 1)) ∩ A') := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hx, hnx⟩
      exact ⟨⟨x, hx, rfl⟩, hnx⟩
    · rintro ⟨⟨x', hx', hxx'⟩, hnx⟩
      have hinj : Function.Injective (e^[n + 1]) := e.injective.iterate (n + 1)
      exact ⟨(hinj hxx') ▸ hx', hnx⟩
  rw [hpre_eq]
  refine (hmp.iterate (n + 1)).measure_preimage ?_
  rw [← returnLevelSet_symm_eq_image]
  exact ((measurableSet_returnLevelSet hmp_symm.measurable hSm _).inter hAm_val).nullMeasurableSet

/-- Normalized induced probability measure `μ_S(A) = μ(A) / μ(S)` on `S`. -/
@[expose]
noncomputable def inducedProbMeasure (μ : Measure X) (S : Set X) : Measure S :=
  (μ S)⁻¹ • μ.comap Subtype.val

lemma inducedProbMeasure_def (μ : Measure X) (S : Set X) :
    inducedProbMeasure μ S = (μ S)⁻¹ • μ.comap Subtype.val := rfl

lemma isProbabilityMeasure_inducedProbMeasure {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hSm : MeasurableSet S) (hS0 : μ S ≠ 0) :
    IsProbabilityMeasure (inducedProbMeasure μ S) := by
  constructor
  have hm_emb : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtype_coe hSm
  rw [inducedProbMeasure, smul_apply, smul_eq_mul, hm_emb.comap_apply, Subtype.coe_image_univ]
  exact ENNReal.inv_mul_cancel hS0 (measure_ne_top μ S)

/-- **Lemma 5.1** (normalized probability measure): `inducedMapSubtype e S` preserves the
normalized induced probability measure `inducedProbMeasure μ S`. -/
theorem lem51_inducedProb (e : X ≃ᵐ X) {μ : Measure X} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving e μ μ) {S : Set X} (hSm : MeasurableSet S) :
    MeasurePreserving (inducedMapSubtype e S)
      (inducedProbMeasure μ S) (inducedProbMeasure μ S) :=
  (lem51_comap e hmp hSm).smul_measure (μ S)⁻¹

end KakutaniLemma51

section KacLemma52

variable {X : Type*}

private def avoidSet (T : X → X) (S : Set X) (k : ℕ) : Set X :=
  { x | ∀ j < k, T^[j] x ∉ S }

private lemma measurableSet_avoidSet [MeasurableSpace X] {T : X → X} (hTm : Measurable T)
    {S : Set X} (hSm : MeasurableSet S) (k : ℕ) : MeasurableSet (avoidSet T S k) := by
  have heq : avoidSet T S k = ⋂ j ∈ Finset.range k, (T^[j] ⁻¹' S)ᶜ := by
    ext x; simp [avoidSet]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ (hSm.preimage (hTm.iterate j)).compl

private lemma avoidSet_zero (T : X → X) (S : Set X) : avoidSet T S 0 = univ := by
  ext x; simp [avoidSet]

private lemma avoidSet_succ (T : X → X) (S : Set X) (k : ℕ) :
    avoidSet T S (k + 1) = Sᶜ ∩ T ⁻¹' avoidSet T S k := by
  ext x
  simp only [avoidSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage]
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ k), fun j hj ↦ by
      rw [← Function.iterate_succ_apply]; exact h (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨h0, hs⟩ j hj
    cases j with
    | zero => exact h0
    | succ j => rw [Function.iterate_succ_apply]; exact hs j (Nat.lt_of_succ_lt_succ hj)

private lemma avoidSet_anti (T : X → X) (S : Set X) : Antitone (avoidSet T S) :=
  fun _ _ hmn _ hx j hj ↦ hx j (hj.trans_le hmn)

private lemma fin_heq_mk {m n : ℕ} (h : m = n) (a : ℕ) (h1 : a < m) (h2 : a < n) :
    HEq (⟨a, h1⟩ : Fin m) (⟨a, h2⟩ : Fin n) := by
  subst h; rfl

/-- Equation (5.1) in series form for Kac's lemma: `∑' n, (n + 1) * μ(S_{n+1}) = 1`. -/
theorem lem52_tsum [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving T μ μ) (herg : Ergodic T μ) {S : Set X}
    (hSm : MeasurableSet S) (hS0 : 0 < μ S) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * μ (returnLevelSet T S (n + 1))) = 1 := by
  let U := avoidSet T S
  let tail : ℕ → Set X := fun k ↦ S ∩ T ⁻¹' U k
  have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ measurableSet_avoidSet hmp.measurable hSm k
  have htailm : ∀ k, MeasurableSet (tail k) := fun k ↦
    hSm.inter ((hUm k).preimage hmp.measurable)
  have hstep : ∀ k : ℕ, μ (U k) = μ (tail k) + μ (U (k + 1)) := fun k ↦ by
    have hpre : μ (U k) = μ (T ⁻¹' U k) := (hmp.measure_preimage (hUm k).nullMeasurableSet).symm
    have hsplit : T ⁻¹' U k = tail k ∪ U (k + 1) := by
      ext x
      simp only [mem_preimage, mem_union]
      change T x ∈ avoidSet T S k ↔ (x ∈ S ∧ T x ∈ avoidSet T S k) ∨ x ∈ avoidSet T S (k + 1)
      rw [avoidSet_succ, mem_inter_iff, mem_compl_iff, mem_preimage]
      tauto
    have hdisj : Disjoint (tail k) (U (k + 1)) := disjoint_left.mpr fun x ⟨hxS, _⟩ h2 ↦ by
      dsimp only [U] at h2
      rw [avoidSet_succ] at h2
      exact h2.1 hxS
    rw [hpre, hsplit, measure_union hdisj (hUm (k + 1))]
  have hpart_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, μ (tail k) + μ (U N) = 1 := fun N ↦ by
    induction N with
    | zero => simp [U, avoidSet_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, ← hstep N, ih]
  have hInter_zero : μ (⋂ k : ℕ, U k) = 0 := by
    let E := (⋂ k : ℕ, U k)ᶜ
    have hEm : MeasurableSet E := (MeasurableSet.iInter hUm).compl
    have hinv : T ⁻¹' E ⊆ E := by
      intro x hx hx_mem
      apply hx
      rw [mem_iInter] at hx_mem ⊢
      intro k
      have hk := hx_mem (k + 1)
      dsimp only [U] at hk ⊢
      rw [avoidSet_succ] at hk
      exact hk.2
    have hpre_ae : T ⁻¹' E =ᵐ[μ] E := by
      have hm_eq : μ (T ⁻¹' E) = μ E := hmp.measure_preimage hEm.nullMeasurableSet
      exact ae_eq_of_subset_of_measure_ge hinv hm_eq.ge
        (hEm.preimage hmp.measurable).nullMeasurableSet (measure_ne_top μ _)
    rcases herg.ae_empty_or_univ hEm.nullMeasurableSet hpre_ae with h0 | h1
    · have hS_sub : S ⊆ E := fun x hxS hmem ↦ by
        rw [mem_iInter] at hmem
        exact hmem 1 0 zero_lt_one hxS
      have h0' : μ E = 0 := ae_eq_empty.mp h0
      exact absurd (h0' ▸ measure_mono hS_sub) hS0.not_ge
    · simpa [E] using ae_eq_univ.mp h1
  have htend : Tendsto (fun N ↦ μ (U N)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hUm k).nullMeasurableSet) (avoidSet_anti T S)
      ⟨0, measure_ne_top μ (U 0)⟩
  have hsum_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, μ (tail k)) atTop (𝓝 1) := by
    have hfun : (fun N ↦ ∑ k ∈ Finset.range N, μ (tail k)) = fun N ↦ 1 - μ (U N) := by
      ext N
      exact ENNReal.eq_sub_of_add_eq (measure_ne_top μ _) (hpart_sum N)
    rw [hfun]
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl ENNReal.one_ne_top)
  have htsum_tail : ∑' k : ℕ, μ (tail k) = 1 :=
    tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) hsum_tend
  have htail_eq : ∀ k : ℕ,
      μ (tail k) = ∑' m : ℕ, μ (returnLevelSet T S (k + m + 1)) := fun k ↦ by
    let S_ret := ⋃ n : ℕ, returnLevelSet T S (n + 1)
    have hN : μ (S \ S_ret) = 0 := measure_diff_iUnion_returnLevelSet_eq_zero hmp hSm
    have hsplit : tail k = (tail k ∩ S_ret) ∪ (tail k \ S_ret) := (inter_union_sdiff _ _).symm
    have hS_ret_m : MeasurableSet S_ret :=
      MeasurableSet.iUnion fun n ↦ measurableSet_returnLevelSet hmp.measurable hSm _
    have hae : μ (tail k) = μ (tail k ∩ S_ret) := by
      nth_rw 1 [hsplit]
      rw [measure_union (disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [mem_inter_iff] at h1; rw [Set.mem_sdiff] at h2; exact h2.2 h1.2)
        ((htailm k).diff hS_ret_m),
        measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hN, add_zero]
    have hdecomp : tail k ∩ S_ret = ⋃ m : ℕ, returnLevelSet T S (k + m + 1) := by
      ext x
      simp only [tail, S_ret, U, avoidSet, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        mem_iUnion, mem_returnLevelSet_iff]
      constructor
      · rintro ⟨⟨hxS, hno⟩, n, hn1, _, hnx, hmin⟩
        have hge : k + 1 ≤ n + 1 := by
          by_contra! hlt
          exact hno n (by omega) (by rwa [← Function.iterate_succ_apply])
        refine ⟨n - k, by omega, hxS, by convert hnx using 2; omega, fun m hm1 hm ↦
          hmin m hm1 (by omega)⟩
      · rintro ⟨m, _, hxS, hnx, hmin⟩
        refine ⟨⟨hxS, fun j hj ↦ ?_⟩, k + m, by omega, hxS, hnx, hmin⟩
        rw [← Function.iterate_succ_apply]
        exact hmin (j + 1) (Nat.succ_pos j) (by omega)
    rw [hae, hdecomp]
    exact measure_iUnion (fun i j hij ↦ pairwise_disjoint_returnLevelSet T S (by omega))
      (fun m ↦ measurableSet_returnLevelSet hmp.measurable hSm _)
  simp_rw [htail_eq] at htsum_tail
  rw [← htsum_tail]
  have hprod :
      (∑' p : ℕ × ℕ, μ (returnLevelSet T S (p.1 + p.2 + 1))) =
        ∑' (k : ℕ) (m : ℕ), μ (returnLevelSet T S (k + m + 1)) := tsum_prod'
  rw [← hprod]
  let e : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) :=
    { toFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      invFun := fun q ↦ (q.2.1, q.1 - q.2.1)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun ⟨n, ⟨a, ha⟩⟩ ↦ by
        have hsub : a + (n - a) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ha)
        exact Sigma.ext hsub (fin_heq_mk (by dsimp only; omega) a _ ha) }
  have he_tsum :
      (∑' p : ℕ × ℕ, μ (returnLevelSet T S (p.1 + p.2 + 1))) =
        ∑' q : (n : ℕ) × Fin (n + 1), μ (returnLevelSet T S (q.1 + 1)) := by
    simpa [e] using e.tsum_eq fun q ↦ μ (returnLevelSet T S (q.1 + 1))
  rw [he_tsum, tsum_sigma']
  refine tsum_congr fun n ↦ ?_
  simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul]

/-- **Lemma 5.2** (Kac's formula, eq. (5.1)): for an ergodic measure-preserving transformation `T`
on a probability space `(X, μ)` and measurable `S` with `0 < μ S`,
`∫⁻ x in S, (firstReturnTime T S x : ℝ≥0∞) ∂μ = 1`. -/
theorem lem52 [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving T μ μ) (herg : Ergodic T μ) {S : Set X}
    (hSm : MeasurableSet S) (hS0 : 0 < μ S) :
    ∫⁻ x in S, (firstReturnTime T S x : ℝ≥0∞) ∂μ = 1 := by
  let S_ret := ⋃ n : ℕ, returnLevelSet T S (n + 1)
  have hS_ret_m : MeasurableSet S_ret :=
    MeasurableSet.iUnion fun n ↦ measurableSet_returnLevelSet hmp.measurable hSm _
  have hN : μ (S \ S_ret) = 0 := measure_diff_iUnion_returnLevelSet_eq_zero hmp hSm
  have hae : S =ᵐ[μ] S_ret := by
    have hsub : S_ret ⊆ S := iUnion_subset fun n ↦ returnLevelSet_subset (n + 1)
    exact (ae_eq_of_subset_of_measure_ge hsub
      (calc μ S = μ (S_ret ∪ (S \ S_ret)) := congrArg μ (union_sdiff_cancel hsub).symm
        _ ≤ μ S_ret + μ (S \ S_ret) := measure_union_le _ _
        _ = μ S_ret := by rw [hN, add_zero])
      hS_ret_m.nullMeasurableSet (measure_ne_top μ _)).symm
  rw [setLIntegral_congr hae,
    lintegral_iUnion (fun n ↦ measurableSet_returnLevelSet hmp.measurable hSm _)
      (fun i j hij ↦ pairwise_disjoint_returnLevelSet T S (by omega))]
  have hpiece : ∀ n : ℕ,
      ∫⁻ x in returnLevelSet T S (n + 1), (firstReturnTime T S x : ℝ≥0∞) ∂μ =
        ((n + 1 : ℕ) : ℝ≥0∞) * μ (returnLevelSet T S (n + 1)) := fun n ↦ by
    have hcongr : EqOn (fun x ↦ (firstReturnTime T S x : ℝ≥0∞)) (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞))
        (returnLevelSet T S (n + 1)) := fun x hx ↦ by
      dsimp only
      rw [firstReturnTime_eq_of_mem_returnLevelSet hx]
    rw [setLIntegral_congr_fun (measurableSet_returnLevelSet hmp.measurable hSm _) hcongr,
      setLIntegral_const]
  simp_rw [hpiece]
  exact lem52_tsum hmp herg hSm hS0

/-- Equation (5.6) skyscraper level `S_{n,k} = e^[k] '' S_n` for `0 ≤ k < n`. -/
@[expose]
def skyscraperPiece [MeasurableSpace X] (e : X ≃ᵐ X) (S : Set X) (n k : ℕ) : Set X :=
  e^[k] '' returnLevelSet e S n

lemma skyscraperPiece_def [MeasurableSpace X] (e : X ≃ᵐ X) (S : Set X) (n k : ℕ) :
    skyscraperPiece e S n k = e^[k] '' returnLevelSet e S n := rfl

/-- Pairwise disjointness of Kakutani skyscraper levels `S_{n,k}` (`0 ≤ k < n`, eq. (5.7)). -/
theorem pairwise_disjoint_skyscraperPiece [MeasurableSpace X] (e : X ≃ᵐ X) (S : Set X) :
    Pairwise (fun p q : Σ n : ℕ, Fin (n + 1) ↦
      Disjoint (skyscraperPiece e S (p.1 + 1) p.2) (skyscraperPiece e S (q.1 + 1) q.2)) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ hne
  dsimp only
  rw [disjoint_left]
  intro y hy₁ hy₂
  rcases hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases hy₂ with ⟨x₂, hx₂, hy_eq⟩
  rcases mem_returnLevelSet_iff.mp hx₁ with ⟨_, hx₁S, _, hno₁⟩
  rcases mem_returnLevelSet_iff.mp hx₂ with ⟨_, hx₂S, _, hno₂⟩
  have hk₁ : k₁.1 < n₁ + 1 := k₁.isLt
  have hk₂ : k₂.1 < n₂ + 1 := k₂.isLt
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hx_back : e^[k₂.1 - k₁.1] x₂ = x₁ := by
      have h := congr_arg ((e.symm)^[k₁.1]) hy_eq
      rw [iterate_symm_apply, iterate_symm_iterate_sub hlt.le] at h
      exact h
    exact hno₂ (k₂.1 - k₁.1) (by omega) (by omega) (hx_back ▸ hx₁S)
  · have hx_eq : x₁ = x₂ := (e.injective.iterate k₁.1) (by simpa [heq] using hy_eq.symm)
    subst hx_eq
    have hn_eq : n₁ = n₂ := by
      have h1 := firstReturnTime_eq_of_mem_returnLevelSet hx₁
      have h2 := firstReturnTime_eq_of_mem_returnLevelSet hx₂
      omega
    exact hne (by subst hn_eq; congr 1; exact Fin.ext heq)
  · have hx_back : e^[k₁.1 - k₂.1] x₁ = x₂ := by
      have h := congr_arg ((e.symm)^[k₂.1]) hy_eq
      rw [iterate_symm_iterate_sub hgt.le, iterate_symm_apply] at h
      exact h.symm
    exact hno₁ (k₁.1 - k₂.1) (by omega) (by omega) (hx_back ▸ hx₂S)

lemma measurableSet_skyscraperPiece [MeasurableSpace X] (e : X ≃ᵐ X) (S : Set X)
    (hSm : MeasurableSet S) (n k : ℕ) : MeasurableSet (skyscraperPiece e S n k) := by
  have him : e^[k] '' returnLevelSet e S n = (e.symm)^[k] ⁻¹' returnLevelSet e S n := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by rwa [iterate_symm_apply],
      fun hy ↦ ⟨_, hy, iterate_apply_symm e k y⟩⟩
  rw [skyscraperPiece, him]
  exact (measurableSet_returnLevelSet e.measurable hSm n).preimage (e.symm.measurable.iterate k)

lemma measure_skyscraperPiece [MeasurableSpace X] (e : X ≃ᵐ X) {μ : Measure X}
    (hmp : MeasurePreserving e μ μ) {S : Set X} (hSm : MeasurableSet S) (n k : ℕ) :
    μ (skyscraperPiece e S n k) = μ (returnLevelSet e S n) := by
  have him : skyscraperPiece e S n k = (e.symm)^[k] ⁻¹' returnLevelSet e S n := by
    ext y
    simp only [skyscraperPiece, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by rwa [iterate_symm_apply],
      fun hy ↦ ⟨_, hy, iterate_apply_symm e k y⟩⟩
  rw [him]
  exact ((hmp.symm e).iterate k).measure_preimage
    (measurableSet_returnLevelSet e.measurable hSm n).nullMeasurableSet

/-- Equation (5.11): under ergodicity on a probability space, the Kakutani skyscraper
`⋃ n, ⋃ k : Fin (n+1), S_{n+1, k}` fills `X` almost everywhere. -/
theorem iUnion_skyscraperPiece_ae_eq_univ [MeasurableSpace X] (e : X ≃ᵐ X) {μ : Measure X}
    [IsProbabilityMeasure μ] (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) {S : Set X}
    (hSm : MeasurableSet S) (hS0 : 0 < μ S) :
    (⋃ p : Σ n : ℕ, Fin (n + 1), skyscraperPiece e S (p.1 + 1) p.2) =ᵐ[μ] univ := by
  let U := ⋃ p : Σ n : ℕ, Fin (n + 1), skyscraperPiece e S (p.1 + 1) p.2
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun p ↦
    measurableSet_skyscraperPiece e S hSm (p.1 + 1) p.2
  have hmeas : μ U = 1 := by
    rw [measure_iUnion (pairwise_disjoint_skyscraperPiece e S)
      (fun p ↦ measurableSet_skyscraperPiece e S hSm (p.1 + 1) p.2),
      tsum_sigma']
    have hpiece : ∀ n : ℕ,
        ∑' k : Fin (n + 1), μ (skyscraperPiece e S (n + 1) k) =
          ((n + 1 : ℕ) : ℝ≥0∞) * μ (returnLevelSet e S (n + 1)) := fun n ↦ by
      simp_rw [measure_skyscraperPiece e hmp hSm (n + 1)]
      simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hpiece]
    exact lem52_tsum hmp herg hSm hS0
  rw [ae_eq_univ]
  have heq : Uᶜ = univ \ U := by ext x; simp
  rw [heq, measure_sdiff (subset_univ _) hUm.nullMeasurableSet (by simp), measure_univ, hmeas,
    tsub_self]

end KacLemma52

end Papers.arxiv_2404_00078
