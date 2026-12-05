/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12919.WeightedBasic

import Papers.arxiv_2403_12919.WeightedTwoPart

/-!
# Full Structure of Extremal Weighted Graphs: Properties `(A3)`–`(A5)` and Main Theorem

Formalizes Sections 3.4, 3.5, and the weighted-graph structure theorem of
Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for cliques*:
extending `(A3)` and `(A4)` from $a = 2$ to arbitrary $a$ parts, proving the part-size bound
`(A5)`, and establishing that every minimum-order extremal $\mathcal{K}_t$-free weighted graph
admits a $(b, a)$-partition with $a + b = t - 1$.

## Main declarations

- `RamseyTuran.satisfiesA3_and_satisfiesA4_of_hasBlockPartition`: properties `(A3)` and `(A4)` for
  all $a \ge 1$.
- `RamseyTuran.satisfiesA5_of_hasBlockPartition`: property `(A5)` given `(A4)`.
- `RamseyTuran.IsMinOrderExtremal.admitsWeightedPartition`: every minimum-order extremal weighted
  graph admits a $(b, a)$-partition with $a + b = t - 1$.
- `RamseyTuran.exists_extremal_weightedGraph_admitsWeightedPartition`: existence of an extremal
  $\mathcal{K}_t$-free weighted graph admitting a $(b, a)$-partition with $a + b = t - 1$, together
  with the universal characterization for all minimum-order extremals.

## Source correspondence

`main.tex`:
- Theorem `\ref{thm:weight:main}` (lines 912–924): `IsMinOrderExtremal.admitsWeightedPartition`,
  `exists_extremal_weightedGraph_admitsWeightedPartition`.
- Section 3.4 (lines 1233–1253): `satisfiesA3_and_satisfiesA4_of_hasBlockPartition`.
- Section 3.5 (lines 1256–1301): `satisfiesA5_of_hasBlockPartition`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Section 3.4: Properties `(A3)` and `(A4)` for All `a` -/

section Section34

private lemma eWeight_pos_of_hasBlockPartition {V : Type*} [Fintype V] {R : WeightedGraph V}
    {a : ℕ} {B : Fin a → Finset V} (hB : R.HasBlockPartition a B) {u v : V} (huv : u ≠ v) :
    0 < R.eWeight u v := by
  rcases WeightedGraph.satisfiesA1_of_hasBlockPartition hB u v huv with h | h <;> linarith

private lemma cliqueDensityAvoid_pos_of_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (hvpos : ∀ v, 0 < R.vWeight v)
    (hepos : ∀ u v, u ≠ v → 0 < R.eWeight u v)
    (S : Finset V) {k : ℕ} (hk : k ≤ (univ \ S).card) :
    0 < R.cliqueDensityAvoid k S := by
  rw [WeightedGraph.cliqueDensityAvoid_def, R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard]
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_
  obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr hk
  refine sum_pos' (fun T _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
      (R.edgeProdOn_nonneg T))
    ⟨A, hA, mul_pos (prod_pos fun v _ ↦ hvpos v)
      (R.edgeProdOn_pos A fun u _ v _ huv ↦ hepos u v huv)⟩

private lemma exists_twoPart_strict_gt_of_violate {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hQP : Q ≤ P) {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hsum : (P : ℝ) * p + (Q : ℝ) * q = 1) (hviol : Q + 2 ≤ P ∨ q < p) :
    ∃ R'₀ : WeightedGraph (Fin P ⊕ Fin Q),
      (R'₀.thresholdGraph (1 / 2)).Colorable 2 ∧
      ∀ m, 2 ≤ m → m ≤ P + Q →
        (twoPartWeightedGraph P Q p q hp0.le hq0.le hsum).cliqueDensity m <
          R'₀.cliqueDensity m := by
  by_cases hPQ2 : Q + 2 ≤ P
  · by_cases hlt : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p
    · exact exists_twoPart_flip_strict_gt hP hQ hp0 hq0 hsum (by omega) hlt
    · exact exists_twoPart_shift_strict_gt hQ hPQ2 hp0 hq0 hsum (le_of_not_gt hlt)
  · have hqp : q < p := hviol.resolve_left hPQ2
    rcases eq_or_lt_of_le hQP with rfl | hlt_QP
    · simpa [two_mul] using exists_twoPart_equal_strict_gt hP hp0 hq0 hsum (ne_of_gt hqp)
    · have hPQ1 : P - 1 = Q := by omega
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      have hflip : (Q : ℝ) * q < ((P - 1 : ℕ) : ℝ) * p := by
        rw [hPQ1]; exact mul_lt_mul_of_pos_left hqp hQpos
      exact exists_twoPart_flip_strict_gt hP hQ hp0 hq0 hsum (by omega) hflip

private noncomputable def twoPartBlockEquiv {V : Type*} [DecidableEq V]
    {a : ℕ} {B : Fin a → Finset V} (hdisj : ∀ i j : Fin a, i ≠ j → Disjoint (B i) (B j))
    {i j : Fin a} (hij : i ≠ j) :
    (Fin (B i).card ⊕ Fin (B j).card) ≃ (B i ∪ B j : Finset V) :=
  let e₁ : Fin (B i).card ≃ B i := (Fintype.equivFinOfCardEq (Fintype.card_coe (B i))).symm
  let e₂ : Fin (B j).card ≃ B j := (Fintype.equivFinOfCardEq (Fintype.card_coe (B j))).symm
  { toFun := fun
      | Sum.inl k => ⟨(e₁ k).val, mem_union_left _ (e₁ k).property⟩
      | Sum.inr k => ⟨(e₂ k).val, mem_union_right _ (e₂ k).property⟩
    invFun := fun x ↦
      if hx : x.val ∈ B i then Sum.inl (e₁.symm ⟨x.val, hx⟩)
      else Sum.inr (e₂.symm ⟨x.val, (mem_union.mp x.property).resolve_left hx⟩)
    left_inv := by
      rintro (k | k)
      · simp
      · have hnot : (e₂ k).val ∉ B i := disjoint_right.mp (hdisj i j hij) (e₂ k).property
        simp [hnot]
    right_inv := fun x ↦ by
      by_cases hx : x.val ∈ B i
      · simp [hx]
      · simp [hx] }

private noncomputable def replaceTwoParts {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a : ℕ} {B : Fin a → Finset V}
    (hdisj : ∀ i j : Fin a, i ≠ j → Disjoint (B i) (B j))
    {i j : Fin a} (hij : i ≠ j) {α : ℝ} (hα_pos : 0 < α)
    (hα_eq : ∑ v ∈ B i ∪ B j, R.vWeight v = α)
    (R'₀ : WeightedGraph (Fin (B i).card ⊕ Fin (B j).card)) : WeightedGraph V :=
  let S : Finset V := B i ∪ B j
  let e := twoPartBlockEquiv hdisj hij
  { vWeight := fun x ↦ if hx : x ∈ S then α * R'₀.vWeight (e.symm ⟨x, hx⟩) else R.vWeight x
    eWeight := fun x y ↦
      if hx : x ∈ S then
        if hy : y ∈ S then R'₀.eWeight (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) else 1
      else if y ∈ S then 1 else R.eWeight x y
    vWeight_nonneg := fun x ↦ by
      split_ifs with hx
      · exact mul_nonneg hα_pos.le (R'₀.vWeight_nonneg _)
      · exact R.vWeight_nonneg x
    sum_vWeight := by
      have hS : ∑ x ∈ S,
          (if hx : x ∈ S then α * R'₀.vWeight (e.symm ⟨x, hx⟩) else R.vWeight x) = α := by
        calc
          ∑ x ∈ S, (if hx : x ∈ S then α * R'₀.vWeight (e.symm ⟨x, hx⟩) else R.vWeight x)
              = ∑ x : S, α * R'₀.vWeight (e.symm x) := by
            rw [← sum_coe_sort S]
            exact sum_congr rfl fun x _ ↦ by
              split_ifs with h
              · rfl
              · exact absurd x.property h
          _ = α * ∑ z : Fin (B i).card ⊕ Fin (B j).card, R'₀.vWeight z := by
            rw [← mul_sum]; congr 1
            exact Fintype.sum_equiv e.symm (fun x ↦ R'₀.vWeight (e.symm x)) R'₀.vWeight
              fun _ ↦ rfl
          _ = α := by rw [R'₀.sum_vWeight, mul_one]
      have hcompl : ∑ x ∈ univ \ S,
          (if hx : x ∈ S then α * R'₀.vWeight (e.symm ⟨x, hx⟩) else R.vWeight x) =
          ∑ x ∈ univ \ S, R.vWeight x :=
        sum_congr rfl fun x hx ↦ by
          split_ifs with h
          · exact absurd h (mem_sdiff.mp hx).2
          · rfl
      rw [← sum_sdiff (subset_univ S), hcompl, hS, ← hα_eq, sum_sdiff (subset_univ S),
        R.sum_vWeight]
    eWeight_nonneg := fun x y ↦ by
      split_ifs <;> first | exact R'₀.eWeight_nonneg _ _ | exact R.eWeight_nonneg x y | norm_num
    eWeight_le_one := fun x y ↦ by
      split_ifs <;> first | exact R'₀.eWeight_le_one _ _ | exact R.eWeight_le_one x y | norm_num
    eWeight_symm := fun x y ↦ by
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp [hx, hy, R'₀.eWeight_symm, R.eWeight_symm]
    eWeight_self := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx, R'₀.eWeight_self, R.eWeight_self] }

private lemma replaceTwoParts_isWeightedCliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a t : ℕ} {B : Fin a → Finset V}
    (hB : R.HasBlockPartition a B) {i j : Fin a} (hij : i ≠ j) {α : ℝ} (hα_pos : 0 < α)
    (hα_eq : ∑ v ∈ B i ∪ B j, R.vWeight v = α)
    (R'₀ : WeightedGraph (Fin (B i).card ⊕ Fin (B j).card))
    (hcol : (R'₀.thresholdGraph (1 / 2)).Colorable 2) (hab : a + Fintype.card V = t - 1) :
    (replaceTwoParts R hB.2.1 hij hα_pos hα_eq R'₀).IsWeightedCliqueFree t := by
  let R' := replaceTwoParts R hB.2.1 hij hα_pos hα_eq R'₀
  let S : Finset V := B i ∪ B j
  let e := twoPartBlockEquiv hB.2.1 hij
  obtain ⟨C⟩ := hcol
  intro S₁ S₂ hwc
  have hS₁ : S₁.card ≤ Fintype.card V := card_le_univ S₁
  have hS_cap : (S₂ ∩ S).card ≤ 2 := by
    let f : (S₂ ∩ S : Finset V) → Fin 2 := fun x ↦
      C (e.symm ⟨x.val, (mem_inter.mp x.property).2⟩)
    have hinj : Function.Injective f := fun x y hxy ↦ by
      by_contra hne
      have hx_mem := mem_inter.mp x.property
      have hy_mem := mem_inter.mp y.property
      have hne_val : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
      have hgt := (hwc.2.2.2.2.2 hx_mem.1 hy_mem.1 hne_val).2
      have hxS : x.val ∈ B i ∪ B j := hx_mem.2
      have hyS : y.val ∈ B i ∪ B j := hy_mem.2
      dsimp only [R', replaceTwoParts] at hgt
      simp only [hxS, hyS, ↓reduceDIte] at hgt
      have he_ne : e.symm ⟨x.val, hx_mem.2⟩ ≠ e.symm ⟨y.val, hy_mem.2⟩ := fun h ↦
        hne_val (congrArg (Subtype.val : ↥S → V) (e.symm.injective h))
      exact C.valid ⟨he_ne, hgt⟩ hxy
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have hS_sdiff : (S₂ \ S).card ≤ a - 2 := by
    choose part hpart using fun v : V ↦ hB.2.2.1 v
    let g : (S₂ \ S : Finset V) → ((univ : Finset (Fin a)) \ {i, j} : Finset (Fin a)) :=
      fun x ↦ ⟨part x.val, mem_sdiff.mpr ⟨mem_univ _, by
        have hxS : x.val ∉ S := (mem_sdiff.mp x.property).2
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun hi ↦ hxS (mem_union_left _ (hi ▸ hpart x.val)),
          fun hj ↦ hxS (mem_union_right _ (hj ▸ hpart x.val))⟩⟩⟩
    have hinj : Function.Injective g := fun x y hxy ↦ by
      by_contra hne
      have hx_mem := mem_sdiff.mp x.property
      have hy_mem := mem_sdiff.mp y.property
      have hne_val : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
      have hgt := (hwc.2.2.2.2.2 hx_mem.1 hy_mem.1 hne_val).2
      have hxS : x.val ∉ B i ∪ B j := hx_mem.2
      have hyS : y.val ∉ B i ∪ B j := hy_mem.2
      dsimp only [R', replaceTwoParts] at hgt
      simp only [hxS, hyS, ↓reduceDIte, ↓reduceIte] at hgt
      have hpart_eq : part x.val = part y.val := congrArg Subtype.val hxy
      rw [hB.2.2.2.2.1 (part x.val) x.val (hpart x.val) y.val
        (hpart_eq ▸ hpart y.val) hne_val] at hgt
      linarith
    have hle := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_coe, Fintype.card_coe,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij] at hle
    exact hle
  have h2a : 2 ≤ a := by
    have h := Finset.one_lt_card.mpr ⟨i, mem_univ i, j, mem_univ j, hij⟩
    rw [card_univ, Fintype.card_fin] at h; omega
  have hS₂ : S₂.card ≤ a := by
    have := card_inter_add_card_sdiff S₂ S; omega
  have hsum := hwc.2.2.2.1
  omega

private lemma replaceTwoParts_cliqueDensity_lt {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a s t : ℕ} {B : Fin a → Finset V}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hB : R.HasBlockPartition a B)
    (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hvpos : ∀ v, 0 < R.vWeight v) {i j : Fin a} (hij : i ≠ j)
    {p q α : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hsum : ((B i).card : ℝ) * p + ((B j).card : ℝ) * q = 1)
    (hα_pos : 0 < α) (hα_eq : ∑ v ∈ B i ∪ B j, R.vWeight v = α)
    (hwi : ∀ v ∈ B i, R.vWeight v = α * p) (hwj : ∀ v ∈ B j, R.vWeight v = α * q)
    (R'₀ : WeightedGraph (Fin (B i).card ⊕ Fin (B j).card))
    (hlt_m : ∀ m, 2 ≤ m → m ≤ (B i).card + (B j).card →
      (twoPartWeightedGraph (B i).card (B j).card p q hp0.le hq0.le hsum).cliqueDensity m <
        R'₀.cliqueDensity m) :
    R.cliqueDensity s < (replaceTwoParts R hB.2.1 hij hα_pos hα_eq R'₀).cliqueDensity s := by
  let R' := replaceTwoParts R hB.2.1 hij hα_pos hα_eq R'₀
  let R₀ := twoPartWeightedGraph (B i).card (B j).card p q hp0.le hq0.le hsum
  let S : Finset V := B i ∪ B j
  let e := twoPartBlockEquiv hB.2.1 hij
  have hedgeR : ∀ u ∈ S, ∀ v ∈ univ \ S, R.eWeight u v = 1 := fun u hu v hv ↦ by
    have hvS : v ∉ S := (mem_sdiff.mp hv).2
    rcases hB.2.2.1 v with ⟨k, hvk⟩
    have hki : k ≠ i := fun h ↦ hvS (mem_union_left _ (h ▸ hvk))
    have hkj : k ≠ j := fun h ↦ hvS (mem_union_right _ (h ▸ hvk))
    rcases mem_union.mp hu with hui | huj
    · exact hB.2.2.2.2.2 i k hki.symm u hui v hvk
    · exact hB.2.2.2.2.2 j k hkj.symm u huj v hvk
  have hedgeR' : ∀ u ∈ S, ∀ v ∈ univ \ S, R'.eWeight u v = 1 := fun u hu v hv ↦ by
    have hu' : u ∈ B i ∪ B j := hu
    have hv' : v ∉ B i ∪ B j := (mem_sdiff.mp hv).2
    dsimp only [R', replaceTwoParts]
    simp only [hu', hv', ↓reduceDIte]
  rw [R.cliqueDensity_eq_sum_choose_mul_sub_avoid s S hedgeR,
    R'.cliqueDensity_eq_sum_choose_mul_sub_avoid s S hedgeR']
  have he_inl : ∀ k, (e (Sum.inl k)).val ∈ B i := fun k ↦ by simp [e, twoPartBlockEquiv]
  have he_inr : ∀ k, (e (Sum.inr k)).val ∈ B j := fun k ↦ by simp [e, twoPartBlockEquiv]
  have hsubR : ∀ m, R.cliqueDensitySub m S = α ^ m * R₀.cliqueDensity m := fun m ↦ by
    refine R.cliqueDensitySub_eq_pow_mul_cliqueDensity R₀ e (fun z ↦ ?_) (fun z₁ z₂ ↦ ?_) m
    · rcases z with k | k
      · simp [hwi _ (he_inl k), R₀]
      · simp [hwj _ (he_inr k), R₀]
    · rcases z₁ with k₁ | k₁ <;> rcases z₂ with k₂ | k₂
      · by_cases hkk : k₁ = k₂
        · subst hkk; simp [R.eWeight_self, R₀]
        · have hne : (e (Sum.inl k₁)).val ≠ (e (Sum.inl k₂)).val :=
            fun h ↦ hkk (Sum.inl.inj (e.injective (Subtype.ext h)))
          rw [hB.2.2.2.2.1 i _ (he_inl k₁) _ (he_inl k₂) hne]
          simp [R₀, hkk]
      · exact (hB.2.2.2.2.2 i j hij _ (he_inl k₁) _ (he_inr k₂)).trans (by simp [R₀])
      · exact (hB.2.2.2.2.2 j i hij.symm _ (he_inr k₁) _ (he_inl k₂)).trans (by simp [R₀])
      · by_cases hkk : k₁ = k₂
        · subst hkk; simp [R.eWeight_self, R₀]
        · have hne : (e (Sum.inr k₁)).val ≠ (e (Sum.inr k₂)).val :=
            fun h ↦ hkk (Sum.inr.inj (e.injective (Subtype.ext h)))
          rw [hB.2.2.2.2.1 j _ (he_inr k₁) _ (he_inr k₂) hne]
          simp [R₀, hkk]
  have hsubR' : ∀ m, R'.cliqueDensitySub m S = α ^ m * R'₀.cliqueDensity m := fun m ↦ by
    refine R'.cliqueDensitySub_eq_pow_mul_cliqueDensity R'₀ e (fun z ↦ ?_) (fun z₁ z₂ ↦ ?_) m
    · have hz : (e z).val ∈ B i ∪ B j := (e z).property
      dsimp only [R', replaceTwoParts]
      simp only [hz, ↓reduceDIte]
      congr 1; change R'₀.vWeight (e.symm ⟨(e z).val, hz⟩) = R'₀.vWeight z
      rw [Subtype.coe_eta, e.symm_apply_apply]
    · have hz₁ : (e z₁).val ∈ B i ∪ B j := (e z₁).property
      have hz₂ : (e z₂).val ∈ B i ∪ B j := (e z₂).property
      dsimp only [R', replaceTwoParts]
      simp only [hz₁, hz₂, ↓reduceDIte]
      change R'₀.eWeight (e.symm ⟨(e z₁).val, hz₁⟩) (e.symm ⟨(e z₂).val, hz₂⟩) =
        R'₀.eWeight z₁ z₂
      rw [Subtype.coe_eta, Subtype.coe_eta, e.symm_apply_apply, e.symm_apply_apply]
  have havoid : ∀ k, R'.cliqueDensityAvoid k S = R.cliqueDensityAvoid k S := fun k ↦ by
    simp only [WeightedGraph.cliqueDensityAvoid_def, WeightedGraph.cliqueDensitySub_def]
    refine sum_congr rfl fun σ hσ ↦ ?_
    have hmem : ∀ r, σ r ∉ S := fun r ↦ (mem_sdiff.mp ((mem_filter.mp hσ).2 r)).2
    simp only [WeightedGraph.cliqueTupleWeight_def]
    refine congrArg₂ (· * ·) (prod_congr rfl fun r _ ↦ ?_)
      (prod_congr rfl fun r₁ _ ↦ prod_congr rfl fun r₂ _ ↦ ?_)
    · dsimp only [R', replaceTwoParts]
      split_ifs <;> first | exact absurd ‹_› (hmem r) | rfl
    · dsimp only [R', replaceTwoParts]
      split_ifs <;> first | exact absurd ‹_› (hmem r₁) | exact absurd ‹_› (hmem r₂) | rfl
  have hle_m : ∀ m, R₀.cliqueDensity m ≤ R'₀.cliqueDensity m := fun m ↦ by
    rcases lt_trichotomy m 2 with hm2 | hm2 | hm2
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
    · subst hm2
      exact (hlt_m 2 le_rfl (by
        have hP : 1 ≤ (B i).card := (hB.1 i).card_pos
        have hQ : 1 ≤ (B j).card := (hB.1 j).card_pos
        omega)).le
    · by_cases hmPQ : m ≤ (B i).card + (B j).card
      · exact (hlt_m m hm2.le hmPQ).le
      · have hcard_lt : Fintype.card (Fin (B i).card ⊕ Fin (B j).card) < m := by
          simpa [Fintype.card_sum, Fintype.card_fin] using not_le.mp hmPQ
        rw [R₀.cliqueDensity_eq_zero_of_card_lt hcard_lt,
          R'₀.cliqueDensity_eq_zero_of_card_lt hcard_lt]
  have hle_term : ∀ m ∈ range (s + 1),
      (Nat.choose s m : ℝ) * R.cliqueDensitySub m S * R.cliqueDensityAvoid (s - m) S ≤
      (Nat.choose s m : ℝ) * R'.cliqueDensitySub m S * R'.cliqueDensityAvoid (s - m) S := by
    intro m _
    rw [hsubR m, hsubR' m, havoid (s - m)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle_m m) (by positivity))
        (Nat.cast_nonneg _)) (R.cliqueDensityAvoid_nonneg _ _)
  have hS_card : S.card = (B i).card + (B j).card :=
    card_union_of_disjoint (hB.2.1 i j hij)
  have hV_ge_s : s ≤ Fintype.card V := card_ge_of_extremal (by omega) hst hext
  have hP1 : 1 ≤ (B i).card := (hB.1 i).card_pos
  have hQ1 : 1 ≤ (B j).card := (hB.1 j).card_pos
  have hS_le_V : (B i).card + (B j).card ≤ Fintype.card V := by
    rw [← hS_card]; exact card_le_univ S
  let m₀ : ℕ := max 2 (s - (Fintype.card V - ((B i).card + (B j).card)))
  have hm₀_le_s : m₀ ≤ s := max_le (by omega) (Nat.sub_le _ _)
  have hm₀_ge_2 : 2 ≤ m₀ := le_max_left _ _
  have hm₀_le_PQ : m₀ ≤ (B i).card + (B j).card := max_le (by omega) (by omega)
  have hsm₀_le : s - m₀ ≤ (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hS_card]
    have : s - (Fintype.card V - ((B i).card + (B j).card)) ≤ m₀ := le_max_right _ _
    omega
  refine sum_lt_sum hle_term ⟨m₀, mem_range.mpr (Nat.lt_succ_of_le hm₀_le_s), ?_⟩
  rw [hsubR m₀, hsubR' m₀, havoid (s - m₀)]
  refine mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hlt_m m₀ hm₀_ge_2 hm₀_le_PQ) (by positivity))
      (Nat.cast_pos.mpr (Nat.choose_pos hm₀_le_s)))
    (cliqueDensityAvoid_pos_of_le_card R hvpos
      (fun _ _ huv ↦ eWeight_pos_of_hasBlockPartition hB huv) S hsm₀_le)

/-- **Properties `(A3)` and `(A4)` for all $a \ge 1$**: any extremal $\mathcal{K}_t$-free
weighted graph admitting a block partition $V = B_1 \sqcup \cdots \sqcup B_a$ with
$a + |V| = t - 1$ satisfies $||B_i| - |B_j|| \le 1$ and $w(v_i) \le w(v_j)$ whenever
$|B_j| \le |B_i|$. -/
theorem satisfiesA3_and_satisfiesA4_of_hasBlockPartition {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a s t : ℕ} {B : Fin a → Finset V}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hB : R.HasBlockPartition a B) (hab : a + Fintype.card V = t - 1) :
    WeightedGraph.SatisfiesA3 B ∧ R.SatisfiesA4 B := by
  classical
  have hA1 : R.SatisfiesA1 := WeightedGraph.satisfiesA1_of_hasBlockPartition hB
  have hvpos : ∀ v, 0 < R.vWeight v := vWeight_pos_of_extremal_satisfiesA1 hs hst hfree hext hA1
  by_contra hnot
  have hex : ∃ i j : Fin a, i ≠ j ∧ (B j).card ≤ (B i).card ∧
      ((B j).card + 2 ≤ (B i).card ∨
        ∃ u ∈ B i, ∃ v ∈ B j, R.vWeight v < R.vWeight u) := by
    by_cases hA3 : WeightedGraph.SatisfiesA3 B
    · rw [WeightedGraph.satisfiesA4_iff] at hnot
      push Not at hnot
      obtain ⟨i, j, hcard, u, hu, v, hv, hlt⟩ := hnot hA3
      have hij : i ≠ j := by
        rintro rfl
        linarith [hB.2.2.2.1 i u hu v hv]
      exact ⟨i, j, hij, hcard, Or.inr ⟨u, hu, v, hv, hlt⟩⟩
    · rw [WeightedGraph.satisfiesA3_iff] at hA3
      push Not at hA3
      obtain ⟨i, j, hlt⟩ := hA3
      have hij : i ≠ j := by rintro rfl; omega
      exact ⟨i, j, hij, by omega, Or.inl (by omega)⟩
  obtain ⟨i, j, hij, hQP, hviol_raw⟩ := hex
  obtain ⟨u₀, hu₀⟩ := hB.1 i
  obtain ⟨v₀, hv₀⟩ := hB.1 j
  have hP : 1 ≤ (B i).card := (hB.1 i).card_pos
  have hQ : 1 ≤ (B j).card := (hB.1 j).card_pos
  let wᵢ := R.vWeight u₀
  let wⱼ := R.vWeight v₀
  have hwi_eq : ∀ u ∈ B i, R.vWeight u = wᵢ := fun u hu ↦ hB.2.2.2.1 i u hu u₀ hu₀
  have hwj_eq : ∀ v ∈ B j, R.vWeight v = wⱼ := fun v hv ↦ hB.2.2.2.1 j v hv v₀ hv₀
  let α : ℝ := ∑ v ∈ B i ∪ B j, R.vWeight v
  have hα_pos : 0 < α := by
    refine sum_pos' (fun v _ ↦ (hvpos v).le) ⟨u₀, mem_union_left _ hu₀, hvpos u₀⟩
  have hα_form : ((B i).card : ℝ) * wᵢ + ((B j).card : ℝ) * wⱼ = α := by
    dsimp only [α]
    rw [sum_union (hB.2.1 i j hij),
      sum_congr rfl (fun u hu ↦ hwi_eq u hu), sum_const, nsmul_eq_mul,
      sum_congr rfl (fun v hv ↦ hwj_eq v hv), sum_const, nsmul_eq_mul]
  let p : ℝ := wᵢ / α
  let q : ℝ := wⱼ / α
  have hp0 : 0 < p := div_pos (hvpos u₀) hα_pos
  have hq0 : 0 < q := div_pos (hvpos v₀) hα_pos
  have hsum : ((B i).card : ℝ) * p + ((B j).card : ℝ) * q = 1 := by
    dsimp only [p, q]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hα_form, div_self hα_pos.ne']
  have hviol : (B j).card + 2 ≤ (B i).card ∨ q < p := hviol_raw.imp id fun ⟨u, hu, v, hv, hlt⟩ ↦ by
    rw [hwi_eq u hu, hwj_eq v hv] at hlt
    exact div_lt_div_of_pos_right hlt hα_pos
  obtain ⟨R'₀, hcol, hlt_m⟩ := exists_twoPart_strict_gt_of_violate hP hQ hQP hp0 hq0 hsum hviol
  let R' := replaceTwoParts R hB.2.1 hij hα_pos rfl R'₀
  have hfree' : R'.IsWeightedCliqueFree t :=
    replaceTwoParts_isWeightedCliqueFree R hB hij hα_pos rfl R'₀ hcol hab
  have hlt_s : R.cliqueDensity s < R'.cliqueDensity s :=
    replaceTwoParts_cliqueDensity_lt R hs hst hB hext hvpos hij hp0 hq0 hsum hα_pos rfl
      (fun u hu ↦ by rw [hwi_eq u hu]; dsimp only [p]; rw [mul_div_cancel₀ _ hα_pos.ne'])
      (fun v hv ↦ by rw [hwj_eq v hv]; dsimp only [q]; rw [mul_div_cancel₀ _ hα_pos.ne'])
      R'₀ hlt_m
  linarith [cliqueDensity_le_weightedTuranDensity (s := s) R' hfree']

end Section34

/-! ### 2. Section 3.5: Property `(A5)` -/

section Section35

private lemma edgeProdOn_eq_half_pow {W : Type*} [Fintype W] [DecidableEq W]
    (R : WeightedGraph W) (A : Finset W)
    (he : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → R.eWeight u v = 1 / 2) :
    R.edgeProdOn A = (1 / 2 : ℝ) ^ (A.card.choose 2) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert x T hx ih =>
    rw [R.edgeProdOn_insert hx,
      ih (fun u hu v hv ↦ he u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)),
      prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun y hy ↦
        he x (mem_insert_self _ _) y (mem_insert_of_mem hy) (fun h ↦ hx (h ▸ hy)),
      prod_const, card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right,
      add_comm T.card, pow_add]

private lemma cliqueDensitySub_eq_of_const_half {W : Type*} [Fintype W] [DecidableEq W]
    (R : WeightedGraph W) (S : Finset W) (p : ℝ)
    (hv : ∀ x ∈ S, R.vWeight x = p)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.eWeight x y = 1 / 2) (m : ℕ) :
    R.cliqueDensitySub m S =
      (m.factorial : ℝ) * ((S.card.choose m : ℝ) * p ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) := by
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard]
  congr 1
  rw [sum_congr rfl (g := fun _ ↦ p ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) fun A hA ↦ by
      have hsub := (mem_powersetCard.mp hA).1
      have hcard := (mem_powersetCard.mp hA).2
      rw [prod_congr rfl (fun x hx ↦ hv x (hsub hx)), prod_const, hcard,
        edgeProdOn_eq_half_pow R A fun x hx y hy ↦ he x (hsub hx) y (hsub hy), hcard],
    sum_const, card_powersetCard, nsmul_eq_mul]
  ring

private noncomputable def mergePairGraph {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (u v : V) (huv : u ≠ v) (p : ℝ) (hp_pos : 0 < p)
    (hvu : R.vWeight u = p) (hvv : R.vWeight v = p) : WeightedGraph {x : V // x ≠ v} where
  vWeight x := if x.val = u then 2 * p else R.vWeight x.val
  eWeight x y :=
    if x.val = y.val then 0
    else if x.val = u ∨ y.val = u then 1 else R.eWeight x.val y.val
  vWeight_nonneg x := by
    split_ifs
    · linarith
    · exact R.vWeight_nonneg x.val
  sum_vWeight := by
    let u' : {x : V // x ≠ v} := ⟨u, huv⟩
    rw [← add_sum_erase _ _ (mem_univ u')]
    have hu' : (if u'.val = u then 2 * p else R.vWeight u'.val) = 2 * p := by simp [u']
    have hrest : ∑ x ∈ univ.erase u', (if x.val = u then 2 * p else R.vWeight x.val) =
        ∑ y ∈ (univ.erase u).erase v, R.vWeight y := by
      refine sum_bij (fun x _ ↦ x.val)
        (fun x hx ↦ mem_erase.mpr ⟨x.property, mem_erase.mpr
          ⟨fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h), mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (mem_erase.mp hy).1⟩,
          mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (mem_erase.mp hy).2).1 (congrArg Subtype.val h),
            mem_univ _⟩, rfl⟩)
        (fun x hx ↦ by simp [show x.val ≠ u from fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h)])
    rw [hu', hrest]
    have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    have hsumR := R.sum_vWeight
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _ hv_mem] at hsumR
    linarith
  eWeight_nonneg x y := by
    split_ifs
    · norm_num
    · norm_num
    · exact R.eWeight_nonneg _ _
  eWeight_le_one x y := by
    split_ifs
    · norm_num
    · norm_num
    · exact R.eWeight_le_one _ _
  eWeight_symm x y := by
    by_cases hxy : x.val = y.val
    · simp [hxy]
    · have hyx : y.val ≠ x.val := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases hx : x.val = u <;> by_cases hy : y.val = u
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp only [hx, hy, or_self, ↓reduceIte]; exact R.eWeight_symm x.val y.val
  eWeight_self _ := by simp

private lemma mergePairGraph_isWeightedCliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a t : ℕ} {B : Fin a → Finset V} (hB : R.HasBlockPartition a B)
    (hab : a + Fintype.card V = t - 1) {i₁ : Fin a} {u v : V} (hu : u ∈ B i₁) (hv : v ∈ B i₁)
    (huv : u ≠ v) {p : ℝ} (hp_pos : 0 < p) (hvu : R.vWeight u = p) (hvv : R.vWeight v = p) :
    (mergePairGraph R u v huv p hp_pos hvu hvv).IsWeightedCliqueFree t := by
  let R' := mergePairGraph R u v huv p hp_pos hvu hvv
  let u' : {x : V // x ≠ v} := ⟨u, huv⟩
  intro S₁ S₂ hwc
  have hV_pos : 1 ≤ Fintype.card V := by
    have : 2 ≤ (B i₁).card := one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
    exact (by omega : 1 ≤ 2).trans (this.trans (card_le_univ _))
  have hS₁ : S₁.card ≤ Fintype.card V - 1 := by
    have h1 := card_le_univ S₁
    have hcard_eq : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    rwa [Fintype.card_subtype_compl, hcard_eq] at h1
  choose part hpart using fun x : V ↦ hB.2.2.1 x
  let φ : S₂ → Option (Fin a) := fun z ↦ if z.val = u' then none else some (part z.val.val)
  have hinj : Function.Injective φ := fun z₁ z₂ hφ ↦ by
    by_contra hne
    have hne_sub : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
    have hne_val : z₁.val.val ≠ z₂.val.val := fun h ↦ hne_sub (Subtype.ext h)
    by_cases hz₁ : z₁.val = u' <;> by_cases hz₂ : z₂.val = u'
    · exact hne_sub (hz₁.trans hz₂.symm)
    · simp [φ, hz₁, hz₂] at hφ
    · simp [φ, hz₁, hz₂] at hφ
    · simp only [φ, hz₁, hz₂, ↓reduceIte, Option.some.injEq] at hφ
      have hgt := (hwc.2.2.2.2.2 z₁.property z₂.property hne_sub).2
      have h1 : z₁.val.val ≠ u := fun h ↦ hz₁ (Subtype.ext h)
      have h2 : z₂.val.val ≠ u := fun h ↦ hz₂ (Subtype.ext h)
      dsimp only [R', mergePairGraph] at hgt
      simp only [hne_val, h1, h2, or_self, ↓reduceIte] at hgt
      rw [hB.2.2.2.2.1 (part z₁.val.val) z₁.val.val (hpart _) z₂.val.val
        (hφ ▸ hpart _) hne_val] at hgt
      linarith
  have hS₂ : S₂.card ≤ a + 1 := by
    have := Fintype.card_le_of_injective φ hinj
    simpa [Fintype.card_coe, Fintype.card_option, Fintype.card_fin] using this
  have hsum := hwc.2.2.2.1
  omega

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma mergePairGraph_cliqueDensitySub_B' {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a : ℕ} {B : Fin a → Finset V} (hB : R.HasBlockPartition a B)
    {i₁ : Fin a} {u v : V} (hu : u ∈ B i₁) (hv : v ∈ B i₁) (huv : u ≠ v)
    {p : ℝ} (hp_pos : 0 < p) (hvu : R.vWeight u = p) (hvv : R.vWeight v = p) :
    let R' := mergePairGraph R u v huv p hp_pos hvu hvv
    let B' : Finset {x : V // x ≠ v} := univ.filter (fun z ↦ z.val ∈ B i₁)
    let r := (B i₁).card
    ∀ m : ℕ, R'.cliqueDensitySub m B' =
      (m.factorial : ℝ) *
        (if m = 0 then 1
        else (((r - 2).choose m : ℝ) + (2 : ℝ) ^ m * ((r - 2).choose (m - 1) : ℝ)) *
          p ^ m * (1 / 2 : ℝ) ^ (m.choose 2)) := by
  intro R' B' r m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let u' : {x : V // x ≠ v} := ⟨u, huv⟩
  let B'' : Finset {x : V // x ≠ v} := B'.erase u'
  have hu'B' : u' ∈ B' := mem_filter.mpr ⟨mem_univ _, hu⟩
  have hB'_eq : {u'} ∪ B'' = B' := by
    rw [singleton_union, insert_erase hu'B']
  have hB''_card : B''.card = r - 2 := by
    have hB'bij : B'.card = ((B i₁).erase v).card :=
      card_bij (fun z _ ↦ z.val)
        (fun z hz ↦ mem_erase.mpr ⟨z.property, (mem_filter.mp hz).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (mem_erase.mp hy).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hy).2⟩, rfl⟩)
    rw [card_erase_of_mem hu'B', hB'bij, card_erase_of_mem hv]; rfl
  have hB''_sub : ∀ k, R'.cliqueDensitySub k B'' =
      (k.factorial : ℝ) * (((r - 2).choose k : ℝ) * p ^ k * (1 / 2 : ℝ) ^ (k.choose 2)) :=
    fun k ↦ by
      rw [← hB''_card]
      refine cliqueDensitySub_eq_of_const_half R' B'' p
        (fun z hz ↦ ?_) (fun x hx y hy hxy ↦ ?_) k
      · have hzu : z.val ≠ u := fun h ↦ (mem_erase.mp hz).1 (Subtype.ext h)
        have hzB : z.val ∈ B i₁ := (mem_filter.mp (erase_subset _ _ hz)).2
        dsimp only [R', mergePairGraph]
        simp only [hzu, ↓reduceIte]
        exact (hB.2.2.2.1 i₁ z.val hzB u hu).trans hvu
      · have hxu : x.val ≠ u := fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h)
        have hyu : y.val ≠ u := fun h ↦ (mem_erase.mp hy).1 (Subtype.ext h)
        have hxB : x.val ∈ B i₁ := (mem_filter.mp (erase_subset _ _ hx)).2
        have hyB : y.val ∈ B i₁ := (mem_filter.mp (erase_subset _ _ hy)).2
        have hval_ne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
        dsimp only [R', mergePairGraph]
        simp only [hval_ne, hxu, hyu, or_self, ↓reduceIte]
        exact hB.2.2.2.2.1 i₁ x.val hxB y.val hyB hval_ne
  have hedge_u' : ∀ x ∈ ({u'} : Finset {x : V // x ≠ v}), ∀ y ∈ B'', R'.eWeight x y = 1 :=
    fun x hx y hy ↦ by
      rw [mem_singleton.mp hx]
      have hyu' : y ≠ u' := (mem_erase.mp hy).1
      have hyu : y.val ≠ u := fun h ↦ hyu' (Subtype.ext h)
      dsimp only [R', mergePairGraph]
      simp [u', hyu.symm]
  rw [← hB'_eq,
    R'.cliqueDensitySub_union_eq_sum_choose m (disjoint_singleton_left.mpr (notMem_erase u' B'))
      hedge_u']
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ',
    sum_eq_zero (fun j hj ↦ by
      have hpow0 : ({u'} : Finset {x : V // x ≠ v}).powersetCard (j + 2) = ∅ := by
        rw [powersetCard_eq_empty]; simp
      rw [R'.cliqueDensitySub_eq_factorial_mul_sum_powersetCard, hpow0, sum_empty, mul_zero,
        mul_zero, zero_mul]),
    zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, WeightedGraph.cliqueDensitySub_zero,
    one_mul, Nat.sub_zero, Nat.choose_one_right, WeightedGraph.cliqueDensitySub_one, sum_singleton,
    show R'.vWeight u' = 2 * p by simp [R', mergePairGraph, u'],
    Nat.add_sub_cancel, hB''_sub (k + 1), hB''_sub k, choose_two_succ k]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hfact : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfact, pow_add (1 / 2 : ℝ) (k.choose 2) k, pow_succ (2 : ℝ) k, pow_succ p k]
  have hhalf : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) *
    ((r - 2).choose k : ℝ) * p ^ (k + 1) * (1 / 2 : ℝ) ^ (k.choose 2)) * hhalf.symm

private lemma mergePairGraph_avoid_eq {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {a : ℕ} {B : Fin a → Finset V}
    {i₁ : Fin a} {u v : V} (hu : u ∈ B i₁) (hv : v ∈ B i₁) (huv : u ≠ v)
    {p : ℝ} (hp_pos : 0 < p) (hvu : R.vWeight u = p) (hvv : R.vWeight v = p) (k : ℕ) :
    let R' := mergePairGraph R u v huv p hp_pos hvu hvv
    let B' : Finset {x : V // x ≠ v} := univ.filter (fun z ↦ z.val ∈ B i₁)
    R'.cliqueDensityAvoid k B' = R.cliqueDensityAvoid k (B i₁) := by
  intro R' B'
  simp only [WeightedGraph.cliqueDensityAvoid_def, WeightedGraph.cliqueDensitySub_def]
  refine sum_bij (fun σ _ i ↦ (σ i).val)
    (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ _, fun i ↦ by
      have hi := mem_sdiff.mp ((mem_filter.mp hσ).2 i)
      exact mem_sdiff.mpr ⟨mem_univ _, fun h ↦ hi.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
    (fun τ hτ ↦ ⟨fun i ↦ ⟨τ i, fun h ↦ (mem_sdiff.mp ((mem_filter.mp hτ).2 i)).2 (h ▸ hv)⟩,
      mem_filter.mpr ⟨mem_univ _, fun i ↦ mem_sdiff.mpr ⟨mem_univ _, fun h ↦
        (mem_sdiff.mp ((mem_filter.mp hτ).2 i)).2 (mem_filter.mp h).2⟩⟩, rfl⟩)
    (fun σ hσ ↦ ?_)
  have hnotB : ∀ i, (σ i).val ∉ B i₁ := fun i h ↦
    (mem_sdiff.mp ((mem_filter.mp hσ).2 i)).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hnotu : ∀ i, (σ i).val ≠ u := fun i h ↦ hnotB i (h ▸ hu)
  simp only [WeightedGraph.cliqueTupleWeight_def]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ ?_)
    (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_)
  · dsimp only [R', mergePairGraph]; simp [hnotu i]
  · by_cases hij : (σ i).val = (σ j).val
    · simp [R', mergePairGraph, hij, R.eWeight_self]
    · simp [R', mergePairGraph, hij, hnotu i, hnotu j]

private lemma choose_sub_two_strict_lt {r m : ℕ} (hm₁ : 2 ≤ m) (hm₂ : m ≤ r - 1) :
    r.choose m < (r - 2).choose m + 2 ^ m * (r - 2).choose (m - 1) := by
  have hr2 : 2 ≤ r := by omega
  have hpow : m + 2 ≤ 2 ^ m := by
    induction m, hm₁ using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have hmul : (r - m) * (r - 1).choose (m - 1) = (r - 1) * (r - 2).choose (m - 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ r - 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ r - 2 by omega)
    rw [show r - 1 - (m - 1) = r - m by omega] at h1
    rw [show r - 2 - (m - 1) = r - m - 1 by omega] at h2
    have hfact_r : (r - 1).factorial = (r - 1) * (r - 2).factorial := by
      rw [show r - 1 = (r - 2) + 1 by omega, Nat.factorial_succ,
        show r - 2 + 1 = r - 1 by omega]
    have hfact_rm : (r - m).factorial = (r - m) * (r - m - 1).factorial := by
      rw [show r - m = (r - m - 1) + 1 by omega, Nat.factorial_succ,
        show r - m - 1 + 1 = r - m by omega]
    have hpos : 0 < (m - 1).factorial * (r - m - 1).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc (r - m) * (r - 1).choose (m - 1) * ((m - 1).factorial * (r - m - 1).factorial)
        = (r - 1).choose (m - 1) * (m - 1).factorial * ((r - m) * (r - m - 1).factorial) := by
          ring
      _ = (r - 1).factorial := by rw [← hfact_rm, h1]
      _ = (r - 1) * (r - 2).factorial := hfact_r
      _ = (r - 1) * ((r - 2).choose (m - 1) * (m - 1).factorial * (r - m - 1).factorial) := by
          rw [h2]
      _ = (r - 1) * (r - 2).choose (m - 1) * ((m - 1).factorial * (r - m - 1).factorial) := by
          ring
  have hsplit : r.choose m = (r - 2).choose m + (r - 2).choose (m - 1) +
      (r - 1).choose (m - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show r' + 2 - 2 = r' by omega, show r' + 2 - 1 = r' + 1 by omega,
      show m' + 1 - 1 = m' by omega, Nat.choose_succ_succ (r' + 1) m',
      Nat.choose_succ_succ r' m']
    simp only [Nat.succ_eq_add_one]
    omega
  have hch_pos : 0 < (r - 2).choose (m - 1) := Nat.choose_pos (by omega)
  have hrm_pos : 0 < r - m := by omega
  refine Nat.lt_of_mul_lt_mul_left (a := r - m) ?_
  have h1 : (r - m) * r.choose m = (r - m) * (r - 2).choose m +
      (r - m) * (r - 2).choose (m - 1) + (r - 1) * (r - 2).choose (m - 1) := by
    rw [hsplit, mul_add, mul_add, hmul]
  have h2 : (r - m) * ((r - 2).choose m + 2 ^ m * (r - 2).choose (m - 1)) =
      (r - m) * (r - 2).choose m + (r - m) * 2 ^ m * (r - 2).choose (m - 1) := by ring
  rw [h1, h2]
  have hcoeff : (r - m) + (r - 1) < (r - m) * 2 ^ m := by
    obtain ⟨d, rfl⟩ : ∃ d, r = m + d + 1 := ⟨r - m - 1, by omega⟩
    rw [show m + d + 1 - m = d + 1 by omega, show m + d + 1 - 1 = m + d by omega]
    have : (d + 1) * (m + 2) ≤ (d + 1) * 2 ^ m := Nat.mul_le_mul_left _ hpow
    nlinarith
  nlinarith

private lemma two_mul_pow_half_bound {s : ℕ} (hs : 3 ≤ s) :
    (s : ℝ) * (1 / 2 : ℝ) ^ (s - 2) + (1 / 2 : ℝ) ^ (2 * s - 3) < 2 := by
  have hpow : s + 1 ≤ 2 ^ (s - 1) := by
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      omega
  have hpow_r : (s : ℝ) + 1 ≤ (2 : ℝ) ^ (s - 1) := by exact_mod_cast hpow
  have hlt1 : (1 / 2 : ℝ) ^ (s - 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hmul : (2 : ℝ) ^ (s - 2) *
      ((s : ℝ) * (1 / 2 : ℝ) ^ (s - 2) + (1 / 2 : ℝ) ^ (2 * s - 3)) =
      (s : ℝ) + (1 / 2 : ℝ) ^ (s - 1) := by
    have hexp : 2 * s - 3 = (s - 2) + (s - 1) := by omega
    rw [mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ (s - 2)) (s : ℝ), mul_assoc, ← mul_pow,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one,
      hexp, pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow,
      one_mul]
  have hrhs : (2 : ℝ) ^ (s - 2) * 2 = (2 : ℝ) ^ (s - 1) := by
    rw [← pow_succ, show s - 2 + 1 = s - 1 by omega]
  refine lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ (s - 2)) ?_ (by positivity)
  rw [hmul, hrhs]
  linarith

private lemma choose_two_s_sub_two {s : ℕ} (hs : 3 ≤ s) :
    (s - 1).choose 2 = (s - 2).choose 2 + (s - 2) ∧
      s.choose 2 = (s - 2).choose 2 + (2 * s - 3) := by
  have h1 : (s - 1).choose 2 = (s - 2).choose 2 + (s - 2) := by
    simpa [show s - 2 + 1 = s - 1 by omega] using choose_two_succ (s - 2)
  have h2 : s.choose 2 = (s - 1).choose 2 + (s - 1) := by
    simpa [show s - 1 + 1 = s by omega] using choose_two_succ (s - 1)
  omega

/-- **Property `(A5)`**: under `(A2)` and `(A4)` ($3 \le s$, $s + 2 \le t$, $a + |V| = t - 1$),
either $a = 1$ and $|B_0| = s$, or $a \ge 2$ and every part has size at most $s - 1$. -/
theorem satisfiesA5_of_hasBlockPartition {V : Type*} [Fintype V]
    {R : WeightedGraph V} {a s t : ℕ} {B : Fin a → Finset V}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hB : R.HasBlockPartition a B) (hab : a + Fintype.card V = t - 1)
    (hA4 : R.SatisfiesA4 B) :
    WeightedGraph.SatisfiesA5 B s := by
  classical
  have hA1 : R.SatisfiesA1 := WeightedGraph.satisfiesA1_of_hasBlockPartition hB
  have hvpos : ∀ v, 0 < R.vWeight v := vWeight_pos_of_extremal_satisfiesA1 hs hst hfree hext hA1
  have ha_pos : 1 ≤ a := by
    obtain ⟨v₀⟩ := R.nonempty_of_weightedGraph
    obtain ⟨i₀, _⟩ := hB.2.2.1 v₀
    exact Fin.pos i₀
  have hV_ge_s : s ≤ Fintype.card V := card_ge_of_extremal (by omega) hst hext
  by_contra hnot
  have ha_univ : (univ : Finset (Fin a)).Nonempty :=
    ⟨⟨0, ha_pos⟩, mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := exists_max_image (univ : Finset (Fin a)) (fun i ↦ (B i).card) ha_univ
  set r := (B i₁).card
  have hcases : (a = 1 ∧ s + 1 ≤ r) ∨ (2 ≤ a ∧ s ≤ r) := by
    rw [WeightedGraph.satisfiesA5_iff] at hnot
    push Not at hnot
    rcases eq_or_lt_of_le ha_pos with ha1 | ha2
    · have ha_eq : a = 1 := ha1.symm
      have hfin1 : ∀ j : Fin a, j = i₁ := fun j ↦
        Fin.ext (by have := j.isLt; have := i₁.isLt; omega)
      have hr_eq : r = Fintype.card V := by
        have hsum := hB.sum_card_eq
        have huniv1 : (univ : Finset (Fin a)) = {i₁} := by
          ext j; simp [hfin1 j]
        rwa [huniv1, sum_singleton] at hsum
      obtain ⟨j, hj⟩ := hnot.1 ha_eq
      rw [hfin1 j] at hj
      exact Or.inl ⟨ha_eq, by omega⟩
    · obtain ⟨j, hj⟩ := hnot.2 ha2
      have hle : (B j).card ≤ r := hi₁_max j (mem_univ j)
      exact Or.inr ⟨ha2, by omega⟩
  have hr_ge_s : s ≤ r := by rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (B i₁).card)
  set p := R.vWeight u
  have hp_pos : 0 < p := hvpos u
  have hvv : R.vWeight v = p := hB.2.2.2.1 i₁ v hv u hu
  have hvp_le : ∀ x : V, p ≤ R.vWeight x := fun x ↦ by
    rcases hB.2.2.1 x with ⟨j, hxj⟩
    exact hA4 i₁ j (hi₁_max j (mem_univ j)) u hu x hxj
  let R' := mergePairGraph R u v huv p hp_pos rfl hvv
  let B' : Finset {x : V // x ≠ v} := univ.filter (fun z ↦ z.val ∈ B i₁)
  have hfree' : R'.IsWeightedCliqueFree t :=
    mergePairGraph_isWeightedCliqueFree R hB hab hu hv huv hp_pos rfl hvv
  have hedgeR : ∀ x ∈ B i₁, ∀ y ∈ univ \ B i₁, R.eWeight x y = 1 := fun x hx y hy ↦ by
    rcases hB.2.2.1 y with ⟨k, hyk⟩
    have hki : i₁ ≠ k := fun h ↦ (mem_sdiff.mp hy).2 (h ▸ hyk)
    exact hB.2.2.2.2.2 i₁ k hki x hx y hyk
  have hedgeR' : ∀ x ∈ B', ∀ y ∈ univ \ B', R'.eWeight x y = 1 := fun x hx y hy ↦ by
    have hxB : x.val ∈ B i₁ := (mem_filter.mp hx).2
    have hyB : y.val ∉ B i₁ := fun h ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hxy : x.val ≠ y.val := fun h ↦ hyB (h ▸ hxB)
    dsimp only [R', mergePairGraph]
    split_ifs
    · exact False.elim (hxy ‹_›)
    · rfl
    · rcases hB.2.2.1 y.val with ⟨k, hyk⟩
      have hki : i₁ ≠ k := fun h ↦ hyB (h ▸ hyk)
      exact hB.2.2.2.2.2 i₁ k hki x.val hxB y.val hyk
  let f : ℕ → ℝ := fun m ↦ (r.choose m : ℝ) * p ^ m * (1 / 2 : ℝ) ^ (m.choose 2)
  let g : ℕ → ℝ := fun m ↦
    if m = 0 then 1
    else (((r - 2).choose m : ℝ) + (2 : ℝ) ^ m * ((r - 2).choose (m - 1) : ℝ)) *
      p ^ m * (1 / 2 : ℝ) ^ (m.choose 2)
  let h : ℕ → ℝ := fun k ↦ R.cliqueDensityAvoid k (B i₁) / (k.factorial : ℝ)
  have hf_sub : ∀ m, R.cliqueDensitySub m (B i₁) = (m.factorial : ℝ) * f m := fun m ↦
    cliqueDensitySub_eq_of_const_half R (B i₁) p (fun x hx ↦ hB.2.2.2.1 i₁ x hx u hu)
      (fun x hx y hy hxy ↦ hB.2.2.2.2.1 i₁ x hx y hy hxy) m
  have hg_sub : ∀ m, R'.cliqueDensitySub m B' = (m.factorial : ℝ) * g m :=
    mergePairGraph_cliqueDensitySub_B' R hB hu hv huv hp_pos rfl hvv
  have hdensR : R.cliqueDensity s =
      (s.factorial : ℝ) * ∑ m ∈ range (s + 1), f m * h (s - m) := by
    rw [R.cliqueDensity_eq_sum_choose_mul_sub_avoid s (B i₁) hedgeR, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hch : (s.choose m : ℝ) * (m.factorial : ℝ) * ((s - m).factorial : ℝ) =
        (s.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    have hsm_ne : ((s - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hf_sub m]; dsimp only [h]; field_simp [hsm_ne]; rw [← hch]; ring
  have hdensR' : R'.cliqueDensity s =
      (s.factorial : ℝ) * ∑ m ∈ range (s + 1), g m * h (s - m) := by
    rw [R'.cliqueDensity_eq_sum_choose_mul_sub_avoid s B' hedgeR', mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hch : (s.choose m : ℝ) * (m.factorial : ℝ) * ((s - m).factorial : ℝ) =
        (s.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    have hsm_ne : ((s - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hg_sub m, mergePairGraph_avoid_eq R hu hv huv hp_pos rfl hvv (s - m)]
    dsimp only [h]; field_simp [hsm_ne]; rw [← hch]; ring
  have h_nn : ∀ k, 0 ≤ h k := fun k ↦
    div_nonneg (R.cliqueDensityAvoid_nonneg k (B i₁)) (Nat.cast_nonneg _)
  have hf_lt_g : ∀ m, 2 ≤ m → m ≤ r - 1 → f m < g m := fun m hm1 hm2 ↦ by
    have hlt_ch : (r.choose m : ℝ) <
        ((r - 2).choose m : ℝ) + (2 : ℝ) ^ m * ((r - 2).choose (m - 1) : ℝ) := by
      exact_mod_cast choose_sub_two_strict_lt hm1 hm2
    have hm_ne : m ≠ 0 := by omega
    dsimp only [f, g]; simp only [hm_ne, ↓reduceIte]
    have hpow_pos : (0 : ℝ) < p ^ m := by positivity
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m.choose 2) := by positivity
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt_ch hpow_pos) hhalf_pos
  have hf_le_g : ∀ m, m ≤ r - 1 → f m ≤ g m := fun m hm ↦ by
    rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
    · have : m = 0 := by omega
      subst this; simp [f, g]
    · subst hm1
      simp only [f, g, one_ne_zero, ↓reduceIte, Nat.choose_one_right, pow_one,
        Nat.choose_zero_right, Nat.cast_one, Nat.sub_self]
      rw [Nat.cast_sub hr2]; push_cast; ring_nf; exact le_rfl
    · exact (hf_lt_g m hm2 hm).le
  have hdens_lt : R.cliqueDensity s < R'.cliqueDensity s := by
    rw [hdensR, hdensR']
    refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos s))
    by_cases hrs : s + 1 ≤ r
    · refine sum_lt_sum (fun m hm ↦ mul_le_mul_of_nonneg_right
          (hf_le_g m (by have := mem_range.mp hm; omega)) (h_nn (s - m)))
        ⟨s, mem_range.mpr (Nat.lt_succ_self s), ?_⟩
      rw [Nat.sub_self]
      have hh0 : h 0 = 1 := by simp [h]
      rw [hh0, mul_one, mul_one]
      exact hf_lt_g s (by omega) (by omega)
    · have hr_eq : r = s := by omega
      have ha2 : 2 ≤ a := by rcases hcases with ⟨_, h⟩ | ⟨h, _⟩ <;> [omega; exact h]
      have hhead : ∑ m ∈ range (s - 1), f m * h (s - m) ≤
          ∑ m ∈ range (s - 1), g m * h (s - m) :=
        sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
          (hf_le_g m (by have := mem_range.mp hm; omega)) (h_nn (s - m))
      have hsplit : ∀ F : ℕ → ℝ, ∑ m ∈ range (s + 1), F m =
          (∑ m ∈ range (s - 1), F m) + (F (s - 1) + F s) := fun F ↦ by
        have hs1 : s - 1 + 1 = s := by omega
        conv_lhs => rw [sum_range_succ, ← hs1, sum_range_succ, add_assoc]
        rw [hs1]
      rw [hsplit (fun m ↦ f m * h (s - m)), hsplit (fun m ↦ g m * h (s - m))]
      refine add_lt_add_of_le_of_lt hhead ?_
      rw [show s - (s - 1) = 1 by omega, Nat.sub_self]
      have hh0 : h 0 = 1 := by simp [h]
      have hh1_ge : p ≤ h 1 := by
        rw [show h 1 = R.cliqueDensityAvoid 1 (B i₁) by simp [h],
          WeightedGraph.cliqueDensityAvoid_def, WeightedGraph.cliqueDensitySub_one]
        obtain ⟨j, hj⟩ : ∃ j : Fin a, j ≠ i₁ := by
          by_cases h0 : i₁ = ⟨0, ha_pos⟩
          · exact ⟨⟨1, ha2⟩, by subst h0; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, ha_pos⟩, Ne.symm h0⟩
        obtain ⟨y, hy⟩ := hB.1 j
        have hy_diff : y ∈ univ \ B i₁ := mem_sdiff.mpr ⟨mem_univ _, fun hyi ↦
          disjoint_left.mp (hB.2.1 j i₁ hj) hy hyi⟩
        exact (hvp_le y).trans (single_le_sum (fun x _ ↦ (hvpos x).le) hy_diff)
      have hh1_pos : 0 < h 1 := lt_of_lt_of_le hp_pos hh1_ge
      have hch_s := choose_two_s_sub_two hs
      have hf_sm1 : f (s - 1) = (s : ℝ) * p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) *
          (1 / 2 : ℝ) ^ (s - 2) := by
        dsimp only [f]
        rw [hr_eq, Nat.choose_symm (by omega : 1 ≤ s), Nat.choose_one_right, hch_s.1, pow_add]
        ring
      have hf_s : f s = p ^ s * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * (1 / 2 : ℝ) ^ (2 * s - 3) := by
        dsimp only [f]
        rw [hr_eq, Nat.choose_self, Nat.cast_one, one_mul, hch_s.2, pow_add]
        ring
      have hg_sm1 : g (s - 1) = 2 * p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) := by
        have hsm1_ne : s - 1 ≠ 0 := by omega
        dsimp only [g]
        simp only [hsm1_ne, ↓reduceIte]
        rw [hr_eq, Nat.choose_eq_zero_of_lt (by omega : s - 2 < s - 1),
          Nat.cast_zero, zero_add, show s - 1 - 1 = s - 2 by omega, Nat.choose_self, Nat.cast_one,
          mul_one, hch_s.1, pow_add,
          show (2 : ℝ) ^ (s - 1) = 2 * (2 : ℝ) ^ (s - 2) by
            rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]]
        have hhalf : (2 : ℝ) ^ (s - 2) * (1 / 2 : ℝ) ^ (s - 2) = 1 := by rw [← mul_pow]; norm_num
        linear_combination (2 * p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2)) * hhalf
      have hg_s_nn : 0 ≤ g s := by dsimp only [g]; split_ifs <;> positivity
      have hbase_pos : 0 < p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * h 1 := by positivity
      have h1_bound : f (s - 1) * h 1 + f s * h 0 ≤
          ((s : ℝ) * (1 / 2 : ℝ) ^ (s - 2) + (1 / 2 : ℝ) ^ (2 * s - 3)) *
            (p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * h 1) := by
        rw [hf_sm1, hf_s, hh0, mul_one, show p ^ s = p ^ (s - 1) * p by
          rw [← pow_succ, show s - 1 + 1 = s by omega]]
        have hfp : p ^ (s - 1) * p * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * (1 / 2 : ℝ) ^ (2 * s - 3) ≤
            p ^ (s - 1) * h 1 * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * (1 / 2 : ℝ) ^ (2 * s - 3) := by
          gcongr
        linarith
      have h2_bound : g (s - 1) * h 1 ≤ g (s - 1) * h 1 + g s * h 0 := by
        rw [hh0, mul_one]; linarith
      have hstrict : ((s : ℝ) * (1 / 2 : ℝ) ^ (s - 2) + (1 / 2 : ℝ) ^ (2 * s - 3)) *
            (p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * h 1) <
          2 * (p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * h 1) :=
        mul_lt_mul_of_pos_right (two_mul_pow_half_bound hs) hbase_pos
      have hg_eq : g (s - 1) * h 1 =
          2 * (p ^ (s - 1) * (1 / 2 : ℝ) ^ ((s - 2).choose 2) * h 1) := by
        rw [hg_sm1]; ring
      linarith
  linarith [cliqueDensity_le_weightedTuranDensity (s := s) R' hfree']

end Section35

/-! ### 3. Main Structure Theorem for Extremal Weighted Graphs -/

section MainTheorem

/-- **Main structure theorem (universal part)**: for $3 \le s$ and $s + 2 \le t$, every
minimum-order extremal $\mathcal{K}_t$-free weighted graph $R$ on $\mathrm{Fin}\,b$ admits a
$(b, a)$-partition with $a + b = t - 1$. -/
theorem IsMinOrderExtremal.admitsWeightedPartition {b s t : ℕ} {R : WeightedGraph (Fin b)}
    (hmin : IsMinOrderExtremal R s t) (hs : 3 ≤ s) (hst : s + 2 ≤ t) :
    ∃ a : ℕ, a + b = t - 1 ∧ R.AdmitsWeightedPartition s b a := by
  have hA1 : R.SatisfiesA1 := hmin.satisfiesA1 (by omega) hst
  obtain ⟨a, B, hB, ha_pos, hsb, hab⟩ := hmin.exists_hasBlockPartition hs hst
  have hab' : a + Fintype.card (Fin b) = t - 1 := by simpa using hab
  obtain ⟨hA3, hA4⟩ :=
    satisfiesA3_and_satisfiesA4_of_hasBlockPartition hs hst hmin.1 hmin.2.1 hB hab'
  have hA5 := satisfiesA5_of_hasBlockPartition hs hst hmin.1 hmin.2.1 hB hab' hA4
  have hab_le : a ≤ b := by
    have hsum := hB.sum_card_eq
    rw [Fintype.card_fin] at hsum
    have h1 : a = ∑ _i : Fin a, 1 := by simp
    have h2 : ∑ _i : Fin a, 1 ≤ ∑ i : Fin a, (B i).card :=
      sum_le_sum fun i _ ↦ (hB.1 i).card_pos
    omega
  exact ⟨a, hab, Fintype.card_fin b, hsb, ha_pos, hab_le, hA1, B, hB, hA3, hA4, hA5⟩

/-- **Main structure theorem**: for $3 \le s$ and $s + 2 \le t$, there exists a
$\mathcal{K}_t$-free weighted graph achieving $K_s$-density $\pi_s(\mathcal{K}_t)$ and admitting a
$(b, a)$-partition with $a + b = t - 1$; moreover, every minimum-order extremal
$\mathcal{K}_t$-free weighted graph satisfies this conclusion. -/
theorem exists_extremal_weightedGraph_admitsWeightedPartition {s t : ℕ}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) :
    (∃ (b a : ℕ) (R : WeightedGraph (Fin b)),
      R.IsWeightedCliqueFree t ∧ R.cliqueDensity s = weightedTuranDensity s t ∧
        a + b = t - 1 ∧ R.AdmitsWeightedPartition s b a) ∧
    (∀ (b : ℕ) (R : WeightedGraph (Fin b)),
      IsMinOrderExtremal R s t → ∃ a : ℕ, a + b = t - 1 ∧ R.AdmitsWeightedPartition s b a) := by
  refine ⟨?_, fun _ _ hmin ↦ hmin.admitsWeightedPartition hs hst⟩
  obtain ⟨b, R, _, _, hmin⟩ := exists_minOrder_extremal_weightedGraph s t (by omega)
  obtain ⟨a, hab, hpart⟩ := hmin.admitsWeightedPartition hs hst
  exact ⟨b, a, R, hmin.1, hmin.2.1, hab, hpart⟩

end MainTheorem

end RamseyTuran

end Papers.arxiv_2403_12919
