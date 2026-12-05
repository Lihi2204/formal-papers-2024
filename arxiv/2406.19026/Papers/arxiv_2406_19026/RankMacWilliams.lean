module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19026.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import all Papers.arxiv_2406_19026.Defs
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Papers.arxiv_2406_19026.RankCodesGeometry

/-!
# Rank-Metric MacWilliams Identities (First Three Power Moments)

This module proves the first three power-moment Rank MacWilliams identities (`r = 0, 1, 2`) in
division-free polynomial form for nondegenerate `[n, k]_{E/F}` rank-metric codes over finite
fields `F ⊆ E`, as used in Examples 1 and 2 (`mainnew2.tex` L1301–1334) of Paolo Santonastaso,
*"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`).

## Main results

* `sum_codeWeightCount_eq`: `r = 0` power moment
  `∑ w ≤ n, A_w(C) = q^(m * k)`.
* `sum_codeWeightCount_mul_pow_sub_one_eq`: `r = 1` power moment for nondegenerate codes
  `∑ w ≤ n, A_w(C) * (q^(n - w) - 1) = (q^n - 1) * q^(m * (k - 1))`.
* `sum_codeWeightCount_mul_pow_sub_one_mul_pow_sub_eq`: `r = 2` power moment for nondegenerate
  codes with `2 ≤ k`:
  `∑ w ≤ n, A_w(C) * (q^(n - w) - 1) * (q^(n - w) - q) =
     ((q^n - 1)(q^n - q) + B_2(C⊥) * (q^2 - 1)(q^2 - q)) * q^(m * (k - 2))`.

## Source correspondence

* `mainnew2.tex`:
  * Section 4.2, Examples 1–2 (L1301–1334, MacWilliams equations):
    `sum_codeWeightCount_eq`, `sum_codeWeightCount_mul_pow_sub_one_eq`,
    `sum_codeWeightCount_mul_pow_sub_one_mul_pow_sub_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Submodule TauCeti

section MacWilliamsMoments

private lemma sum_filter_comm {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter fun b ↦ P a b).card = ∑ b ∈ t, (s.filter fun a ↦ P a b).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ({x : α | P x}).ncard := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]
  congr 1
  ext x
  simp

private lemma codeWeightCount_eq_card_filter {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) [Fintype C] (w : ℕ)
    [DecidablePred fun c : C ↦ rankWeight F c.1 = w] :
    codeWeightCount F C w = (Finset.univ.filter fun c : C ↦ rankWeight F c.1 = w).card := by
  rw [codeWeightCount_def, weightCount_def]
  have hcard : (Finset.univ.filter fun c : C ↦ rankWeight F c.1 = w).card =
      ({v ∈ (C : Set (Fin n → E)) | rankWeight F v = w}).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun c _ ↦ c.1)
      (fun c hc ↦ ⟨c.2, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)
  exact hcard.symm

private lemma ncard_indep_pairs {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Finite V] (S : Submodule F V) :
    ({xy : V × V | xy.1 ∈ S ∧ xy.2 ∈ S ∧ xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1}}).ncard =
      (Nat.card F ^ Module.finrank F S - 1) *
        (Nat.card F ^ Module.finrank F S - Nat.card F) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype V := Fintype.ofFinite V
  have _ : FiniteDimensional F S := Module.Finite.of_finite
  rw [← card_filter_eq_ncard]
  let q := Nat.card F
  have hS_card : (Finset.univ.filter (· ∈ S) : Finset V).card = q ^ Module.finrank F S := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F)]
  let nzS : Finset V := (Finset.univ.filter (· ∈ S)).erase 0
  have hnz_card : nzS.card = q ^ Module.finrank F S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.zero_mem⟩),
      hS_card]
  have hP_eq : ((Finset.univ : Finset (V × V)).filter
        fun xy ↦ xy.1 ∈ S ∧ xy.2 ∈ S ∧ xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1}) =
      nzS.biUnion fun x ↦
        ((Finset.univ.filter (· ∈ S)).filter fun y ↦ y ∉ Submodule.span F {x}).image
          (fun y ↦ (x, y)) := by
    ext ⟨x, y⟩
    simp only [nzS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, ne_eq, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hxS, hyS, hx0, hy⟩
      exact ⟨x, ⟨hx0, hxS⟩, y, ⟨hyS, hy⟩, rfl, rfl⟩
    · rintro ⟨x', ⟨hx0, hxS⟩, y', ⟨hyS, hy⟩, rfl, rfl⟩
      exact ⟨hxS, hyS, hx0, hy⟩
  have hdisj : (nzS : Set V).PairwiseDisjoint fun x ↦
      ((Finset.univ.filter (· ∈ S)).filter fun y ↦ y ∉ Submodule.span F {x}).image
        (fun y ↦ (x, y)) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Finset.mem_image, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, rfl⟩
    rcases h₂ with ⟨_, _, rfl, rfl⟩
    exact hne rfl
  rw [hP_eq, Finset.card_biUnion hdisj]
  have hfib : ∀ x ∈ nzS,
      (((Finset.univ.filter (· ∈ S)).filter fun y ↦ y ∉ Submodule.span F {x}).image
        (fun y ↦ (x, y))).card = q ^ Module.finrank F S - q := fun x hx ↦ by
    have hx_mem := Finset.mem_erase.mp hx
    have hx0 : x ≠ 0 := hx_mem.1
    have hxS : x ∈ S := (Finset.mem_filter.mp hx_mem.2).2
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    have hL_le : Submodule.span F {x} ≤ S :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS)
    have hL_card : ((Finset.univ.filter (· ∈ S)).filter fun y ↦
        y ∈ Submodule.span F {x}).card = q := by
      have hfilt : ((Finset.univ.filter (· ∈ S)).filter fun y ↦ y ∈ Submodule.span F {x}) =
          Finset.univ.filter (· ∈ Submodule.span F {x}) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun hy ↦ ⟨hL_le hy, hy⟩⟩
      rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := Submodule.span F {x}),
        finrank_span_singleton hx0, pow_one]
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (· ∈ S))
      (fun y ↦ y ∈ Submodule.span F {x})
    rw [hS_card, hL_card] at hadd
    omega
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hnz_card]

private lemma linearIndependent_pair_iff_not_mem_span {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (x y : V) :
    LinearIndependent F ![x, y] ↔ x ≠ 0 ∧ y ∉ Submodule.span F {x} := by
  constructor
  · intro hli
    have hx0 : x ≠ 0 := hli.ne_zero 0
    refine ⟨hx0, fun hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    have h0 : (-a) • ![x, y] 0 + (1 : F) • ![x, y] 1 = 0 := by simp [← ha]
    have hc := Fintype.linearIndependent_iff.mp hli ![-a, 1]
      (by simpa [Fin.sum_univ_two] using h0) 1
    exact one_ne_zero hc
  · rintro ⟨hx0, hy⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hy
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      calc (-(g 1)⁻¹ * g 0) • x
          = (g 1)⁻¹ • (-(g 0 • x)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
        _ = (g 1)⁻¹ • (g 1 • y) := by rw [← eq_neg_of_add_eq_zero_right h0]
        _ = y := inv_smul_smul₀ h1 y
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hx0
    intro i
    fin_cases i <;> assumption

private lemma finrank_span_pair_eq_two {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {x y : V} (hx0 : x ≠ 0) (hy : y ∉ Submodule.span F {x}) :
    Module.finrank F (Submodule.span F {x, y}) = 2 := by
  have hli := (linearIndependent_pair_iff_not_mem_span x y).mpr ⟨hx0, hy⟩
  rw [show ({x, y} : Set V) = Set.range ![x, y] by
      ext z; simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm],
    finrank_span_eq_card hli, Fintype.card_fin]

private def embedF (F E : Type*) [Field F] [Field E] [Algebra F E] {n : ℕ}
    (z : Fin n → F) : Fin n → E :=
  fun i ↦ algebraMap F E (z i)

private lemma evalVec_eq_dotProduct_embedF {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (v : Fin n → E) (z : Fin n → F) :
    evalVec F v z = dotProduct v (embedF F E z) := by
  simp [evalVec_apply, dotProduct, embedF, Algebra.smul_def, mul_comm]

private lemma eq_zero_of_forall_mem_evalVec_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hnd : IsNondegenerateCode F C)
    {x : Fin n → F} (hx : ∀ c ∈ C, evalVec F c x = 0) : x = 0 := by
  have hle : codeSupport F C ≤ (Submodule.span F {x}).euclideanDual := by
    rw [codeSupport_def]
    refine iSup₂_le fun c hc ↦ ?_
    rw [rankSupport_def, Submodule.euclideanDual_le_euclideanDual_iff, Submodule.span_le,
      Set.singleton_subset_iff]
    exact hx c hc
  rw [show codeSupport F C = ⊤ from hnd, top_le_iff, ← Submodule.euclideanDual_bot_eq_top] at hle
  have hsp := congrArg Submodule.euclideanDual hle
  rw [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_euclideanDual] at hsp
  exact (Submodule.mem_bot F).mp (hsp ▸ Submodule.subset_span rfl)

private lemma linearIndependent_embedF_pair {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n : ℕ} {x y : Fin n → F} (hx0 : x ≠ 0)
    (hy : y ∉ Submodule.span F {x}) :
    LinearIndependent E ![embedF F E x, embedF F E y] := by
  let Γ := Module.finBasis F E
  have hli_xy := (linearIndependent_pair_iff_not_mem_span x y).mpr ⟨hx0, hy⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hterm : ∀ (c : E) (r : F),
      ∑ j', (Γ.repr c j' * r) • Γ j' = (∑ j', Γ.repr c j' • Γ j') * algebraMap F E r :=
    fun c r ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [mul_comm _ (algebraMap F E r), ← Algebra.smul_def, smul_smul, mul_comm r]
  have hzero : ∀ j i, (Γ.repr (g 0) j • x i + Γ.repr (g 1) j • y i) = 0 := by
    intro j i
    have hi : g 0 * embedF F E x i + g 1 * embedF F E y i = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using congrFun hg i
    have hexp : ∑ j', (Γ.repr (g 0) j' * x i + Γ.repr (g 1) j' * y i) • Γ j' = 0 := by
      calc ∑ j', (Γ.repr (g 0) j' * x i + Γ.repr (g 1) j' * y i) • Γ j'
          = (∑ j', (Γ.repr (g 0) j' * x i) • Γ j') +
              ∑ j', (Γ.repr (g 1) j' * y i) • Γ j' := by
            simp_rw [add_smul, Finset.sum_add_distrib]
        _ = (∑ j', Γ.repr (g 0) j' • Γ j') * embedF F E x i +
              (∑ j', Γ.repr (g 1) j' • Γ j') * embedF F E y i := by
            rw [hterm, hterm]; rfl
        _ = g 0 * embedF F E x i + g 1 * embedF F E y i := by rw [Γ.sum_repr, Γ.sum_repr]
        _ = 0 := hi
    exact Fintype.linearIndependent_iff.mp Γ.linearIndependent _ hexp j
  have hg0 : g 0 = 0 := by
    rw [← Γ.sum_repr (g 0)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc : (Γ.repr (g 0)) j = 0 :=
      Fintype.linearIndependent_iff.mp hli_xy ![Γ.repr (g 0) j, Γ.repr (g 1) j]
        (funext fun i ↦ by simpa [Fin.sum_univ_two] using hzero j i) 0
    rw [hc, zero_smul]
  have hg1 : g 1 = 0 := by
    rw [← Γ.sum_repr (g 1)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hc : (Γ.repr (g 1)) j = 0 := by
      simpa using Fintype.linearIndependent_iff.mp hli_xy ![Γ.repr (g 0) j, Γ.repr (g 1) j]
        (funext fun i ↦ by simpa [Fin.sum_univ_two] using hzero j i) 1
    rw [hc, zero_smul]
  intro a
  fin_cases a <;> assumption

private lemma mem_span_embedF_pair_iff_rankSupport_le {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n : ℕ} (v : Fin n → E) (x y : Fin n → F) :
    v ∈ Submodule.span E {embedF F E x, embedF F E y} ↔
      rankSupport F v ≤ Submodule.span F {x, y} := by
  let Γ := Module.finBasis F E
  let coord : Fin (Module.finrank F E) → Fin n → F := fun j i ↦ Γ.repr (v i) j
  have hv_col : rankSupport F v = Submodule.span F (Set.range coord) := by
    rw [rankSupport_eq_colsp F Γ v]
    congr 1
  rw [hv_col, Submodule.span_le]
  constructor
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨α, β, rfl⟩ := hv
    rintro _ ⟨j, rfl⟩
    have hterm : ∀ (c : E) (r : F), (Γ.repr (c * algebraMap F E r)) j = (Γ.repr c) j * r :=
      fun c r ↦ by
        rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          mul_comm]
    have hcoord : coord j = Γ.repr α j • x + Γ.repr β j • y := funext fun i ↦ by
      simp only [coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedF, map_add,
        Finsupp.coe_add, hterm]
    rw [hcoord]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hcoord
    have hdecomp : ∀ j : Fin (Module.finrank F E), ∃ a b : F, a • x + b • y = coord j :=
      fun j ↦ Submodule.mem_span_pair.mp (hcoord (Set.mem_range_self j))
    choose a b hab using hdecomp
    rw [Submodule.mem_span_pair]
    refine ⟨∑ j, a j • Γ j, ∑ j, b j • Γ j, funext fun i ↦ ?_⟩
    have hvi : v i = ∑ j, coord j i • Γ j := (Γ.sum_repr (v i)).symm
    have hsum_mul : ∀ (c : Fin (Module.finrank F E) → F) (r : F),
        (∑ j, c j • Γ j) * algebraMap F E r = ∑ j, (c j * r) • Γ j := fun c r ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_comm]
    calc ((∑ j, a j • Γ j) • embedF F E x + (∑ j, b j • Γ j) • embedF F E y) i
        = (∑ j, a j • Γ j) * algebraMap F E (x i) +
            (∑ j, b j • Γ j) * algebraMap F E (y i) := by simp [embedF, smul_eq_mul]
      _ = ∑ j, (a j * x i + b j * y i) • Γ j := by
          rw [hsum_mul, hsum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm
      _ = ∑ j, coord j i • Γ j := Finset.sum_congr rfl fun j _ ↦ by
          have hab_ji : a j * x i + b j * y i = coord j i := by
            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hab j) i
          rw [hab_ji]
      _ = v i := hvi.symm

private lemma rankWeight_ge_two_of_mem_euclideanDual {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hnd : IsNondegenerateCode F C) {v : Fin n → E} (hv : v ∈ C.euclideanDual) (hv0 : v ≠ 0) :
    2 ≤ rankWeight F v := by
  by_contra hlt
  have hw0 : rankWeight F v ≠ 0 := mt (rankWeight_eq_zero_iff F).mp hv0
  have hw1 : rankWeight F v = 1 := by omega
  rw [← finrank_rankSupport_eq_rankWeight] at hw1
  obtain ⟨w, hw_mem, hw0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := rankSupport F v)
    (fun h0 ↦ by rw [h0, finrank_bot] at hw1; omega)
  have hsp : rankSupport F v = Submodule.span F {w} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
      (by rw [finrank_span_singleton hw0', hw1])).symm
  have hv_mem : v ∈ Submodule.span E {embedF F E w, embedF F E 0} := by
    rw [mem_span_embedF_pair_iff_rankSupport_le, hsp]
    exact Submodule.span_mono (by simp)
  rw [Submodule.mem_span_pair] at hv_mem
  obtain ⟨α, _, hα⟩ := hv_mem
  have h0_emb : embedF F E (0 : Fin n → F) = 0 := funext fun _ ↦ map_zero _
  have hv_eq : α • embedF F E w = v := by simpa [h0_emb] using hα
  have hα0 : α ≠ 0 := fun h0 ↦ hv0 (by rw [← hv_eq, h0, zero_smul])
  have hw_dual : embedF F E w ∈ C.euclideanDual := by
    rw [show embedF F E w = α⁻¹ • v by rw [← hv_eq, inv_smul_smul₀ hα0]]
    exact C.euclideanDual.smul_mem α⁻¹ hv
  exact hw0' (eq_zero_of_forall_mem_evalVec_eq_zero hnd fun c hc ↦ by
    rw [evalVec_eq_dotProduct_embedF]
    exact Submodule.mem_euclideanDual.mp hw_dual c hc)

/-- **Rank MacWilliams (`r = 0`)**: for any `[n, k]_{E/F}` code `C` over finite fields,
`∑ w ∈ Finset.range (n + 1), A_w(C) = q^(m * k)`. -/
theorem sum_codeWeightCount_eq {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)} (hk : Module.finrank E C = k) :
    ∑ w ∈ Finset.range (n + 1), codeWeightCount F C w =
      Nat.card F ^ (Module.finrank F E * k) := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  have _ : Fintype C := Fintype.ofFinite C
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hcardC : (Finset.univ : Finset C).card = Nat.card F ^ (Module.finrank F E * k) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := E),
      hk, Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul]
  rw [← hcardC, Finset.card_eq_sum_card_fiberwise (f := fun c : C ↦ rankWeight F c.1)
    (t := Finset.range (n + 1)) (fun c _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (rankWeight_le_length F c.1)))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [codeWeightCount_eq_card_filter]

/-- **Rank MacWilliams (`r = 1`)**: for any nondegenerate `[n, k]_{E/F}` code `C` over finite
fields, `∑ w ∈ Finset.range (n + 1), A_w(C) * (q^(n - w) - 1) = (q^n - 1) * q^(m * (k - 1))`. -/
theorem sum_codeWeightCount_mul_pow_sub_one_eq {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hk : Module.finrank E C = k) (hnd : IsNondegenerateCode F C) :
    let q := Nat.card F
    let m := Module.finrank F E
    ∑ w ∈ Finset.range (n + 1), codeWeightCount F C w * (q ^ (n - w) - 1) =
      (q ^ n - 1) * q ^ (m * (k - 1)) := by
  classical
  dsimp only
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype E := Fintype.ofFinite E
  have _ : Fintype C := Fintype.ofFinite C
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F
  let m := Module.finrank F E
  let nzX : Finset (Fin n → F) := Finset.univ.erase 0
  have hS_left : (∑ c : C, (nzX.filter fun x ↦ evalVec F c.1 x = 0).card) =
      ∑ w ∈ Finset.range (n + 1), codeWeightCount F C w * (q ^ (n - w) - 1) := by
    have hfib : ∀ c : C, (nzX.filter fun x ↦ evalVec F c.1 x = 0).card =
        q ^ (n - rankWeight F c.1) - 1 := fun c ↦ by
      have hker_dim : Module.finrank F (LinearMap.ker (evalVec F c.1)) = n - rankWeight F c.1 := by
        have h := LinearMap.finrank_range_add_finrank_ker (evalVec F c.1)
        rw [range_evalVec, ← rankWeight_def, Module.finrank_fin_fun] at h
        omega
      have hset : nzX.filter (fun x ↦ evalVec F c.1 x = 0) =
          (Finset.univ.filter fun x : Fin n → F ↦ x ∈ LinearMap.ker (evalVec F c.1)).erase 0 := by
        ext x
        simp [nzX, Finset.mem_erase, and_comm, LinearMap.mem_ker]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (LinearMap.ker (evalVec F c.1)).zero_mem⟩), ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hker_dim]
    rw [Finset.sum_congr rfl (fun c _ ↦ hfib c),
      ← Finset.sum_fiberwise_of_maps_to (g := fun c : C ↦ rankWeight F c.1)
        (f := fun c : C ↦ q ^ (n - rankWeight F c.1) - 1)
        (t := Finset.range (n + 1)) (fun c _ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (rankWeight_le_length F c.1)))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, smul_eq_mul, codeWeightCount_eq_card_filter]
  have hS_right : (∑ x ∈ nzX, (Finset.univ.filter fun c : C ↦ evalVec F c.1 x = 0).card) =
      (q ^ n - 1) * q ^ (m * (k - 1)) := by
    have hfib : ∀ x ∈ nzX, (Finset.univ.filter fun c : C ↦ evalVec F c.1 x = 0).card =
        q ^ (m * (k - 1)) := fun x hx ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      let φx : C →ₗ[E] E :=
        { toFun := fun c ↦ evalVec F c.1 x
          map_add' := fun c₁ c₂ ↦ by
            simp only [evalVec_eq_dotProduct_embedF, Submodule.coe_add, add_dotProduct]
          map_smul' := fun α c ↦ by
            simp only [evalVec_eq_dotProduct_embedF, SetLike.val_smul, smul_dotProduct,
              smul_eq_mul, RingHom.id_apply] }
      have hrange : LinearMap.range φx = ⊤ := by
        by_contra hne
        have hbot : LinearMap.range φx = ⊥ := Submodule.finrank_eq_zero.mp (by
          have hle : Module.finrank E (LinearMap.range φx) ≤ 1 :=
            (Submodule.finrank_le _).trans_eq (Module.finrank_self E)
          have hne_eq : Module.finrank E (LinearMap.range φx) ≠ 1 := fun h1 ↦
            hne (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_self E).symm))
          omega)
        exact hx0 (eq_zero_of_forall_mem_evalVec_eq_zero hnd fun c hc ↦
          (Submodule.mem_bot E).mp (hbot ▸ LinearMap.mem_range_self φx ⟨c, hc⟩))
      have hker_dim : Module.finrank E (LinearMap.ker φx) = k - 1 := by
        have h := LinearMap.finrank_range_add_finrank_ker φx
        rw [hrange, finrank_top, Module.finrank_self, hk] at h
        omega
      have hset : (Finset.univ.filter fun c : C ↦ evalVec F c.1 x = 0) =
          Finset.univ.filter fun c : C ↦ c ∈ LinearMap.ker φx := by
        ext c; simp [φx]
      rw [hset, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := E), hker_dim,
        Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Module.finrank_fin_fun]
  have hcomm := sum_filter_comm (Finset.univ : Finset C) nzX (fun c x ↦ evalVec F c.1 x = 0)
  rw [← hS_left, ← hS_right]
  exact hcomm

/-- **Rank MacWilliams (`r = 2`)**: for any nondegenerate `[n, k]_{E/F}` code `C` (`2 ≤ k`) over
finite fields,
`∑ w ≤ n, A_w(C) * (q^(n - w) - 1) * (q^(n - w) - q) =
  ((q^n - 1)(q^n - q) + B_2(C⊥) * (q^2 - 1)(q^2 - q)) * q^(m * (k - 2))`. -/
theorem sum_codeWeightCount_mul_pow_sub_one_mul_pow_sub_eq {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {n k : ℕ} (hk2 : 2 ≤ k)
    {C : TauCeti.LinearCode E (Fin n)} (hk : Module.finrank E C = k)
    (hnd : IsNondegenerateCode F C) :
    let q := Nat.card F
    let m := Module.finrank F E
    ∑ w ∈ Finset.range (n + 1),
        codeWeightCount F C w * ((q ^ (n - w) - 1) * (q ^ (n - w) - q)) =
      ((q ^ n - 1) * (q ^ n - q) +
        codeWeightCount F C.euclideanDual 2 * ((q ^ 2 - 1) * (q ^ 2 - q))) * q ^ (m * (k - 2)) := by
  classical
  dsimp only
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype E := Fintype.ofFinite E
  have _ : Fintype C := Fintype.ofFinite C
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F
  let m := Module.finrank F E
  let P : Finset ((Fin n → F) × (Fin n → F)) :=
    Finset.univ.filter fun xy ↦ xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1}
  have hP_card : P.card = (q ^ n - 1) * (q ^ n - q) := by
    have hP_top : P = Finset.univ.filter fun xy : (Fin n → F) × (Fin n → F) ↦
        xy.1 ∈ (⊤ : Submodule F (Fin n → F)) ∧ xy.2 ∈ (⊤ : Submodule F (Fin n → F)) ∧
          xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1} := by
      ext xy; simp [P]
    rw [hP_top, card_filter_eq_ncard, ncard_indep_pairs, finrank_top, Module.finrank_fin_fun]
  have hT_left :
      (∑ c : C, (P.filter fun xy ↦ evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0).card) =
        ∑ w ∈ Finset.range (n + 1),
          codeWeightCount F C w * ((q ^ (n - w) - 1) * (q ^ (n - w) - q)) := by
    have hfib : ∀ c : C,
        (P.filter fun xy ↦ evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0).card =
          (q ^ (n - rankWeight F c.1) - 1) * (q ^ (n - rankWeight F c.1) - q) := fun c ↦ by
      have hker_dim : Module.finrank F (LinearMap.ker (evalVec F c.1)) = n - rankWeight F c.1 := by
        have h := LinearMap.finrank_range_add_finrank_ker (evalVec F c.1)
        rw [range_evalVec, ← rankWeight_def, Module.finrank_fin_fun] at h
        omega
      have hset : (P.filter fun xy ↦ evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0) =
          Finset.univ.filter fun xy ↦
            xy.1 ∈ LinearMap.ker (evalVec F c.1) ∧ xy.2 ∈ LinearMap.ker (evalVec F c.1) ∧
              xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1} := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
        tauto
      rw [hset, card_filter_eq_ncard, ncard_indep_pairs, hker_dim]
    rw [Finset.sum_congr rfl (fun c _ ↦ hfib c),
      ← Finset.sum_fiberwise_of_maps_to (g := fun c : C ↦ rankWeight F c.1)
        (f := fun c : C ↦ (q ^ (n - rankWeight F c.1) - 1) * (q ^ (n - rankWeight F c.1) - q))
        (t := Finset.range (n + 1)) (fun c _ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (rankWeight_le_length F c.1)))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, smul_eq_mul, codeWeightCount_eq_card_filter]
  let I : ((Fin n → F) × (Fin n → F)) → Submodule E (Fin n → E) :=
    fun xy ↦ C.euclideanDual ⊓ Submodule.span E {embedF F E xy.1, embedF F E xy.2}
  have hI_le_one : ∀ xy ∈ P, Module.finrank E (I xy) ≤ 1 := fun xy hxy ↦ by
    have hxy_mem := (Finset.mem_filter.mp hxy).2
    have hli := linearIndependent_embedF_pair (F := F) (E := E) hxy_mem.1 hxy_mem.2
    have hsp_dim : Module.finrank E (Submodule.span E {embedF F E xy.1, embedF F E xy.2}) = 2 := by
      rw [show ({embedF F E xy.1, embedF F E xy.2} : Set (Fin n → E)) =
          Set.range ![embedF F E xy.1, embedF F E xy.2] by
        ext v; simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm],
        finrank_span_eq_card hli, Fintype.card_fin]
    by_contra hgt
    have hge2 : 2 ≤ Module.finrank E (I xy) := by omega
    have hle_sp : I xy ≤ Submodule.span E {embedF F E xy.1, embedF F E xy.2} := inf_le_right
    have heq_sp : I xy = Submodule.span E {embedF F E xy.1, embedF F E xy.2} :=
      Submodule.eq_of_le_of_finrank_eq hle_sp
        (le_antisymm (Submodule.finrank_mono hle_sp) (hsp_dim ▸ hge2))
    have hx_mem : embedF F E xy.1 ∈ C.euclideanDual := by
      have h1 : embedF F E xy.1 ∈ I xy := heq_sp ▸ Submodule.subset_span (by simp)
      exact h1.1
    exact hxy_mem.1 (eq_zero_of_forall_mem_evalVec_eq_zero hnd fun c hc ↦ by
      rw [evalVec_eq_dotProduct_embedF]
      exact Submodule.mem_euclideanDual.mp hx_mem c hc)
  have hT_right :
      (∑ xy ∈ P, (Finset.univ.filter fun c : C ↦
          evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0).card) =
        (P.card + (q ^ m - 1) * ∑ xy ∈ P, Module.finrank E (I xy)) * q ^ (m * (k - 2)) := by
    have hfib : ∀ xy ∈ P,
        (Finset.univ.filter fun c : C ↦ evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0).card =
          (1 + (q ^ m - 1) * Module.finrank E (I xy)) * q ^ (m * (k - 2)) := fun xy hxy ↦ by
      have hxy_mem := (Finset.mem_filter.mp hxy).2
      have hli := linearIndependent_embedF_pair (F := F) (E := E) hxy_mem.1 hxy_mem.2
      let ψxy : C →ₗ[E] (Fin 2 → E) :=
        { toFun := fun c ↦ ![evalVec F c.1 xy.1, evalVec F c.1 xy.2]
          map_add' := fun c₁ c₂ ↦ by
            ext i
            fin_cases i
            · change evalVec F (c₁ + c₂).1 xy.1 = evalVec F c₁.1 xy.1 + evalVec F c₂.1 xy.1
              simp only [evalVec_eq_dotProduct_embedF, Submodule.coe_add, add_dotProduct]
            · change evalVec F (c₁ + c₂).1 xy.2 = evalVec F c₁.1 xy.2 + evalVec F c₂.1 xy.2
              simp only [evalVec_eq_dotProduct_embedF, Submodule.coe_add, add_dotProduct]
          map_smul' := fun α c ↦ by
            ext i
            fin_cases i
            · change evalVec F (α • c).1 xy.1 = α * evalVec F c.1 xy.1
              simp only [evalVec_eq_dotProduct_embedF, SetLike.val_smul, smul_dotProduct,
                smul_eq_mul]
            · change evalVec F (α • c).1 xy.2 = α * evalVec F c.1 xy.2
              simp only [evalVec_eq_dotProduct_embedF, SetLike.val_smul, smul_dotProduct,
                smul_eq_mul] }
      let θ : (Fin 2 → E) →ₗ[E] (Fin n → E) :=
        { toFun := fun a ↦ a 0 • embedF F E xy.1 + a 1 • embedF F E xy.2
          map_add' := fun a b ↦ by simp [add_smul]; abel
          map_smul' := fun α a ↦ by simp [smul_add, smul_smul] }
      have hθ_inj : Function.Injective θ := (injective_iff_map_eq_zero θ).mpr fun a ha ↦ by
        have ha' : ∑ i : Fin 2, a i • ![embedF F E xy.1, embedF F E xy.2] i = 0 := by
          simpa [θ, Fin.sum_univ_two] using ha
        exact funext fun i ↦ Fintype.linearIndependent_iff.mp hli a ha' i
      have hθ_range : LinearMap.range θ = Submodule.span E {embedF F E xy.1, embedF F E xy.2} := by
        ext v
        rw [LinearMap.mem_range, Submodule.mem_span_pair]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, a 1, ha⟩, fun ⟨α, β, hab⟩ ↦ ⟨![α, β], hab⟩⟩
      have hdot_eq : ∀ (a : Fin 2 → E) (c : C),
          dotProduct c.1 (θ a) = dotProduct (ψxy c) a := fun a c ↦ by
        calc dotProduct c.1 (θ a)
            = a 0 * dotProduct c.1 (embedF F E xy.1) +
                a 1 * dotProduct c.1 (embedF F E xy.2) := by
              simp [θ, dotProduct_add, dotProduct_smul]
          _ = a 0 * evalVec F c.1 xy.1 + a 1 * evalVec F c.1 xy.2 := by
              rw [← evalVec_eq_dotProduct_embedF, ← evalVec_eq_dotProduct_embedF]
          _ = dotProduct (ψxy c) a := by
              simp [ψxy, dotProduct, Fin.sum_univ_two, mul_comm]
      have hθ_dual : ∀ a : Fin 2 → E,
          θ a ∈ C.euclideanDual ↔ a ∈ (LinearMap.range ψxy).euclideanDual := fun a ↦ by
        rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
        constructor
        · intro ha y hy
          obtain ⟨c, rfl⟩ := hy
          rw [← hdot_eq a c]
          exact ha c.1 c.2
        · intro ha c hc
          rw [hdot_eq a ⟨c, hc⟩]
          exact ha (ψxy ⟨c, hc⟩) (LinearMap.mem_range_self ψxy ⟨c, hc⟩)
      have hmem_range_of_I : ∀ v : I xy, v.1 ∈ LinearMap.range θ := fun v ↦ hθ_range ▸ v.2.2
      let eDual : (LinearMap.range ψxy).euclideanDual ≃ₗ[E] I xy :=
        { toFun := fun a ↦ ⟨θ a.1, (hθ_dual a.1).mpr a.2, hθ_range ▸ LinearMap.mem_range_self θ a.1⟩
          invFun := fun v ↦
            ⟨Classical.choose (LinearMap.mem_range.mp (hmem_range_of_I v)),
              (hθ_dual _).mp (by
                rw [Classical.choose_spec (LinearMap.mem_range.mp (hmem_range_of_I v))]
                exact v.2.1)⟩
          left_inv := fun a ↦ Subtype.ext (hθ_inj
            (Classical.choose_spec (LinearMap.mem_range.mp
              (hmem_range_of_I ⟨θ a.1, (hθ_dual a.1).mpr a.2,
                hθ_range ▸ LinearMap.mem_range_self θ a.1⟩))))
          right_inv := fun v ↦ Subtype.ext
            (Classical.choose_spec (LinearMap.mem_range.mp (hmem_range_of_I v)))
          map_add' := fun _ _ ↦ Subtype.ext (map_add θ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul θ _ _) }
      have hcod : Module.finrank E (LinearMap.range ψxy) + Module.finrank E (I xy) = 2 := by
        have h := Submodule.finrank_add_finrank_euclideanDual (LinearMap.range ψxy)
        rw [Fintype.card_fin, eDual.finrank_eq] at h
        exact h
      have hker_dim : Module.finrank E (LinearMap.ker ψxy) = k - 2 + Module.finrank E (I xy) := by
        have h := LinearMap.finrank_range_add_finrank_ker ψxy
        rw [hk] at h
        omega
      have hset : (Finset.univ.filter fun c : C ↦
            evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0) =
          Finset.univ.filter fun c : C ↦ c ∈ LinearMap.ker ψxy := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, ψxy]
        constructor
        · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> assumption
        · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      rw [hset, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := E), hker_dim,
        Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul]
      have hd_le := hI_le_one xy hxy
      have hq_pos : 1 ≤ q ^ m := Nat.one_le_pow m q Finite.card_pos
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with hd0 | hd1
      · rw [hd0, mul_zero, add_zero, add_zero, one_mul]
      · rw [hd1, mul_one, mul_add, mul_one, pow_add, Nat.add_sub_cancel' hq_pos, mul_comm (q ^ m)]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum]
  let nzDual : Finset (Fin n → E) := Finset.univ.filter fun v ↦ v ∈ C.euclideanDual ∧ v ≠ 0
  have hQ_left : (∑ xy ∈ P, (nzDual.filter fun v ↦
        v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}).card) =
      (q ^ m - 1) * ∑ xy ∈ P, Module.finrank E (I xy) := by
    have hfib : ∀ xy ∈ P, (nzDual.filter fun v ↦
        v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}).card =
          (q ^ m - 1) * Module.finrank E (I xy) := fun xy hxy ↦ by
      have hset : nzDual.filter (fun v ↦ v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}) =
          (Finset.univ.filter fun v : Fin n → E ↦ v ∈ I xy).erase 0 := by
        ext v
        simp [nzDual, I, Finset.mem_erase, and_comm, and_left_comm]
      rw [hset,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (I xy).zero_mem⟩),
        ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := E), Module.natCard_eq_pow_finrank (K := F) (V := E),
        ← pow_mul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hI_le_one xy hxy) with hd0 | hd1
      · rw [hd0, mul_zero, pow_zero, Nat.sub_self, mul_zero]
      · rw [hd1, mul_one, mul_one]
    rw [Finset.sum_congr rfl hfib, Finset.mul_sum]
  have hQ_right : (∑ v ∈ nzDual, (P.filter fun xy ↦
        v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}).card) =
      codeWeightCount F C.euclideanDual 2 * ((q ^ 2 - 1) * (q ^ 2 - q)) := by
    have hfib : ∀ v ∈ nzDual, (P.filter fun xy ↦
        v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}).card =
          if rankWeight F v = 2 then (q ^ 2 - 1) * (q ^ 2 - q) else 0 := fun v hv ↦ by
      have hv_mem := Finset.mem_filter.mp hv
      have hge2 := rankWeight_ge_two_of_mem_euclideanDual hnd hv_mem.2.1 hv_mem.2.2
      by_cases hw2 : rankWeight F v = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw2 h]
        have hsupp_dim : Module.finrank F (rankSupport F v) = 2 :=
          (finrank_rankSupport_eq_rankWeight F v).trans hw2
        have hset : (P.filter fun xy ↦ v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2}) =
            Finset.univ.filter fun xy ↦ xy.1 ∈ rankSupport F v ∧ xy.2 ∈ rankSupport F v ∧
              xy.1 ≠ 0 ∧ xy.2 ∉ Submodule.span F {xy.1} := by
          ext ⟨x, y⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_span_embedF_pair_iff_rankSupport_le]
          constructor
          · rintro ⟨⟨hx0, hy⟩, hle⟩
            have hsp_dim := finrank_span_pair_eq_two hx0 hy
            have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hsupp_dim, hsp_dim])
            refine ⟨heq ▸ Submodule.subset_span (by simp),
              heq ▸ Submodule.subset_span (by simp), hx0, hy⟩
          · rintro ⟨hx, hy, hx0, hy_sp⟩
            have hsp_dim := finrank_span_pair_eq_two hx0 hy_sp
            have hle_sp : Submodule.span F {x, y} ≤ rankSupport F v :=
              Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
            have heq := Submodule.eq_of_le_of_finrank_eq hle_sp (by rw [hsupp_dim, hsp_dim])
            exact ⟨⟨hx0, hy_sp⟩, heq ▸ le_rfl⟩
        rw [hset, card_filter_eq_ncard, ncard_indep_pairs, hsupp_dim]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw2, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro xy hxy hsp
        rw [mem_span_embedF_pair_iff_rankSupport_le] at hsp
        have hle :=
          (finrank_rankSupport_eq_rankWeight F v).symm.trans_le (Submodule.finrank_mono hsp)
        have hxy_mem := (Finset.mem_filter.mp hxy).2
        have hsp_dim := finrank_span_pair_eq_two hxy_mem.1 hxy_mem.2
        omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    congr 1
    have _ : Fintype C.euclideanDual := Fintype.ofFinite C.euclideanDual
    rw [codeWeightCount_eq_card_filter]
    refine Finset.card_bij
      (fun v hv ↦ (⟨v, (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1⟩ :
        C.euclideanDual))
      (fun v hv ↦ by
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, hv.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v hv ↦ by
        have hw2 : rankWeight F v.1 = 2 := (Finset.mem_filter.mp hv).2
        have hv0 : v.1 ≠ 0 := fun h0 ↦ by simp [h0] at hw2
        exact ⟨v.1,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, hv0⟩, hw2⟩,
          Subtype.eta v v.2⟩)
  have hT_comm := sum_filter_comm (Finset.univ : Finset C) P
    (fun c xy ↦ evalVec F c.1 xy.1 = 0 ∧ evalVec F c.1 xy.2 = 0)
  have hQ_comm := sum_filter_comm P nzDual
    (fun xy v ↦ v ∈ Submodule.span E {embedF F E xy.1, embedF F E xy.2})
  rw [← hT_left, hT_comm, hT_right, hP_card, ← hQ_left, hQ_comm, hQ_right]

end MacWilliamsMoments

end Papers.arxiv_2406_19026
