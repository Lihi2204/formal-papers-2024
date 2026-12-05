module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.Accounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Bundle Agreement (`arXiv:2411.06924`, Section 3)

Proves that any NSW-optimal allocation `O` closest to the algorithm's output `A` agrees with `A`
on all large bundles (agents owning at least `k₀` heavy goods):

* `largeAgents_eq_setR_union_unionGe` and `candidate_heavy_invariants`: structural relation
  between small/large bundles and the LexMin decomposition `R_ℓ, R'_ℓ`.
* `ldeg_eq_zero_of_gt_min_add_two`: optimal positive-product allocations put no light good on
  any bundle exceeding the minimum value by more than `1`.
* `lemma_x0`: Lemma `x0` (`main.tex:775`), proving `x_O ≤ x + 1/2 ≤ k₀ s - 1` unconditionally
  and that bundles `> k₀ s` contain no light good in `O` (when `x > 0`).
* `lemma_agree_on_heavy`: Lemma `agree on heavy` (`main.tex:782`), proving `A^H` and `O^H` agree
  on `⋃_{ℓ ≥ k₀} (R_ℓ ∪ R'_ℓ)` and every bundle in `N_s` contains at most `k₀ - 1` heavy goods
  in `O`.
* `lemma_agree_on_large`: Lemma at `main.tex:800`, proving `A` and `O` agree identically on
  `R_{k₀} ∪ ⋃_{h > k₀} (R_h ∪ R'_h)`.
-/

public section

namespace Papers.arxiv_2411_06924

open Cslib.GameTheory.FairDivision.Indivisible

section LargeBundleAgreement

variable {n m : ℕ} {I : HalfIntInstance n m}

/-! ### 1. Product-update helpers and light-good optimality bound -/

/-- Replacing two factors `(i, j)` in `doubledProd` when all other factors are unchanged and
positive preserves/improves `doubledProd` according to the pair product. -/
theorem doubledProd_le_of_pair {O O' : BundleAllocation n m} {i j : Fin n} (hij : i ≠ j)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j → I.doubledVal O' k = I.doubledVal O k)
    (hpair : I.doubledVal O i * I.doubledVal O j ≤ I.doubledVal O' i * I.doubledVal O' j) :
    I.doubledProd O ≤ I.doubledProd O' := by
  have hexp (X : BundleAllocation n m) :
      I.doubledProd X = (I.doubledVal X i * I.doubledVal X j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal X k := by
    simp only [HalfIntInstance.doubledProd_eq_prod]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj, mul_assoc]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal O' k =
      ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal O k :=
    Finset.prod_congr rfl fun k hk =>
      hother k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1
  rw [hexp O, hexp O', hrest]
  exact Nat.mul_le_mul_right _ hpair

theorem doubledProd_lt_of_pair {O O' : BundleAllocation n m} {i j : Fin n} (hij : i ≠ j)
    (hpos : ∀ k : Fin n, k ≠ i → k ≠ j → 0 < I.doubledVal O k)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j → I.doubledVal O' k = I.doubledVal O k)
    (hpair : I.doubledVal O i * I.doubledVal O j < I.doubledVal O' i * I.doubledVal O' j) :
    I.doubledProd O < I.doubledProd O' := by
  have hexp (X : BundleAllocation n m) :
      I.doubledProd X = (I.doubledVal X i * I.doubledVal X j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal X k := by
    simp only [HalfIntInstance.doubledProd_eq_prod]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj, mul_assoc]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal O' k =
      ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal O k :=
    Finset.prod_congr rfl fun k hk =>
      hother k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1
  have hpos_rest : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, I.doubledVal O k :=
    Finset.prod_pos fun k hk =>
      hpos k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1
  rw [hexp O, hexp O', hrest]
  exact Nat.mul_lt_mul_of_pos_right hpair hpos_rest

theorem doubledProd_lt_of_triple {O O' : BundleAllocation n m} {i j u : Fin n}
    (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u)
    (hpos : ∀ k : Fin n, k ≠ i → k ≠ j → k ≠ u → 0 < I.doubledVal O k)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j → k ≠ u → I.doubledVal O' k = I.doubledVal O k)
    (htriple : I.doubledVal O i * I.doubledVal O j * I.doubledVal O u <
      I.doubledVal O' i * I.doubledVal O' j * I.doubledVal O' u) :
    I.doubledProd O < I.doubledProd O' := by
  have hexp (X : BundleAllocation n m) :
      I.doubledProd X = (I.doubledVal X i * I.doubledVal X j * I.doubledVal X u) *
        ∏ k ∈ ((Finset.univ.erase i).erase j).erase u, I.doubledVal X k := by
    simp only [HalfIntInstance.doubledProd_eq_prod]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have hu : u ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.2 ⟨hju.symm, Finset.mem_erase.2 ⟨hiu.symm, Finset.mem_univ u⟩⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj,
      ← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _ hu]
    ring
  have hrest : ∏ k ∈ ((Finset.univ.erase i).erase j).erase u, I.doubledVal O' k =
      ∏ k ∈ ((Finset.univ.erase i).erase j).erase u, I.doubledVal O k :=
    Finset.prod_congr rfl fun k hk => by
      have hku := (Finset.mem_erase.1 hk).1
      have hkj := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2).1
      exact hother k hki hkj hku
  have hpos_rest : 0 < ∏ k ∈ ((Finset.univ.erase i).erase j).erase u, I.doubledVal O k :=
    Finset.prod_pos fun k hk => by
      have hku := (Finset.mem_erase.1 hk).1
      have hkj := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2).1
      exact hpos k hki hkj hku
  rw [hexp O, hexp O', hrest]
  exact Nat.mul_lt_mul_of_pos_right htriple hpos_rest

/-- In any NSW-optimal allocation `O` with positive Nash product, no bundle whose doubled value
exceeds `minDoubledVal O + 2` (i.e., `value > x_O + 1`) can contain a light good. -/
theorem ldeg_eq_zero_of_gt_min_add_two {O : BundleAllocation n m} {hn : 0 < n}
    (hO : I.IsNSWOptimal O) (hpos_prod : 0 < I.doubledProd O) {i : Fin n}
    (hgt : I.minDoubledVal O hn + 2 < I.doubledVal O i) :
    I.ldeg O i = 0 := by
  by_contra hne
  have hld_pos : 0 < I.ldeg O i := Nat.pos_of_ne_zero hne
  have hO_pos (k : Fin n) : 0 < I.doubledVal O k := by
    by_contra h0
    have hk0 : I.doubledVal O k = 0 := by omega
    have : I.doubledProd O = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk0
    omega
  obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal O hn
  have hiu : i ≠ u := by intro h; subst h; omega
  let c : Fin n → ℕ := fun k =>
    if k = i then I.ldeg O i - 1 else if k = u then I.ldeg O u + 1 else I.ldeg O k
  have hsum_c : ∑ k : Fin n, c k = I.lightGoods.card := by
    rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1]
    have hexp (f : Fin n → ℕ) : ∑ k : Fin n, f k =
        f i + f u + ∑ k ∈ (Finset.univ.erase i).erase u, f k := by
      have hu' : u ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hiu.symm, Finset.mem_univ u⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _ hu', add_assoc]
    rw [hexp c, hexp (I.ldeg O)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase u, c k =
        ∑ k ∈ (Finset.univ.erase i).erase u, I.ldeg O k :=
      Finset.sum_congr rfl fun k hk => by
        have hku := (Finset.mem_erase.1 hk).1
        have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [c, hki, hku]
    rw [hrest]
    simp only [c, ↓reduceIte, hiu.symm]
    omega
  obtain ⟨O', hO'hr, _, _, _, hO'dv⟩ := recombine_heavy_light (HeavyAlloc.ofBundle O hO.1) c hsum_c
  have hdv_i : I.doubledVal O' i = I.doubledVal O i - 2 := by
    rw [hO'dv i, HeavyAlloc.ofBundle_hdeg hO.1 i]
    simp only [c, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    omega
  have hdv_u : I.doubledVal O' u = I.doubledVal O u + 2 := by
    rw [hO'dv u, HeavyAlloc.ofBundle_hdeg hO.1 u]
    simp only [c, hiu.symm, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    omega
  have hdv_other (k : Fin n) (hki : k ≠ i) (hku : k ≠ u) :
      I.doubledVal O' k = I.doubledVal O k := by
    rw [hO'dv k, HeavyAlloc.ofBundle_hdeg hO.1 k]
    simp only [c, hki, hku, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
  have hpair : I.doubledVal O i * I.doubledVal O u < I.doubledVal O' i * I.doubledVal O' u := by
    rw [hdv_i, hdv_u]
    have h2 : 2 ≤ I.doubledVal O i := by omega
    have hlt : I.doubledVal O u + 2 < I.doubledVal O i := by omega
    zify [h2]
    nlinarith
  have hlt_prod := doubledProd_lt_of_pair hiu (fun k _ _ => hO_pos k) hdv_other hpair
  have hle_prod := (I.nsw_le_nsw_iff_doubledProd_le hn hO'hr hO.1).1 (hO.2 O' hO'hr)
  omega

/-! ### 2. Structural partition of small/large bundles and Lemma `x0` (`main.tex:775`) -/

theorem largeAgents_eq_setR_union_unionGe {H : HeavyAlloc I} {B : BundleAllocation n m}
    {hn : 0 < n} (hB : I.IsGreedyLightExt H B hn) :
    let k₀ := I.thresholdK0 (I.minDoubledVal B hn)
    (∀ i : Fin n, I.hdeg B i = H.hdeg i) ∧
    (∀ i ∈ I.largeAgents B hn, I.ldeg B i = 0 ∧ k₀ ≤ H.hdeg i) ∧
    (∀ i ∈ I.smallAgents B hn, H.hdeg i < k₀) ∧
    I.largeAgents B hn = H.setR k₀ ∪ H.unionGe (k₀ + 1) := by
  intro k₀
  have hhdeg (i : Fin n) : I.hdeg B i = H.hdeg i := by
    have heq : HeavyAlloc.ofBundle B hB.1 = H := HeavyAlloc.ext <| funext fun g =>
      (HeavyAlloc.ofBundle_owner_eq_iff hB.1 g (H.owner g)).2 (hB.2.1 g)
    rw [← HeavyAlloc.ofBundle_hdeg hB.1 i, heq]
  have hlarge (i : Fin n) (hi : i ∈ I.largeAgents B hn) : I.ldeg B i = 0 ∧ k₀ ≤ H.hdeg i := by
    have hgt : I.minDoubledVal B hn + 2 < I.doubledVal B i := I.mem_largeAgents.1 hi
    have hld0 : I.ldeg B i = 0 := by
      by_contra hne
      have hle := hB.2.2 i (Nat.pos_of_ne_zero hne)
      omega
    refine ⟨hld0, ?_⟩
    by_contra hlt
    have hle : H.hdeg i ≤ k₀ - 1 := by omega
    have hdv : I.doubledVal B i = I.heavyDoubled * H.hdeg i := by
      rw [HalfIntInstance.doubledVal_eq_mul_add, hhdeg, hld0]; omega
    have hmul : I.heavyDoubled * H.hdeg i ≤ (k₀ - 1) * I.heavyDoubled := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
    have hk0 : (k₀ - 1) * I.heavyDoubled ≤ I.minDoubledVal B hn + 2 :=
      I.thresholdK0_pred_mul_le (I.minDoubledVal B hn)
    omega
  have hsmall (i : Fin n) (hi : i ∈ I.smallAgents B hn) : H.hdeg i < k₀ := by
    have hle : I.doubledVal B i ≤ I.minDoubledVal B hn + 2 := I.mem_smallAgents.1 hi
    by_contra hge
    have hk : k₀ ≤ H.hdeg i := not_lt.1 hge
    have hmul : k₀ * I.heavyDoubled ≤ I.heavyDoubled * H.hdeg i := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
    have hgt : I.minDoubledVal B hn + 2 < k₀ * I.heavyDoubled :=
      I.thresholdK0_mul_gt (I.minDoubledVal B hn)
    have hdv : I.heavyDoubled * H.hdeg i ≤ I.doubledVal B i := by
      rw [HalfIntInstance.doubledVal_eq_mul_add, hhdeg]; omega
    omega
  refine ⟨hhdeg, hlarge, hsmall, ?_⟩
  ext i
  rw [Finset.mem_union, HeavyAlloc.mem_unionGe_iff]
  constructor
  · intro hi
    have hk : k₀ ≤ H.hdeg i := (hlarge i hi).2
    rcases eq_or_lt_of_le hk with heq | hgt
    · by_cases hr' : i ∈ H.setR' (k₀ + 1)
      · exact Or.inr ⟨k₀ + 1, le_rfl, Finset.mem_union_right _ hr'⟩
      · exact Or.inl (H.mem_setR_iff.2 ⟨heq.symm, hr'⟩)
    · exact Or.inr (H.mem_unionGe_iff.1 (H.mem_unionGe_of_le_hdeg hgt))
  · rintro (hR | ⟨ℓ, hℓ, hmem⟩)
    · have heq := (H.mem_setR_iff.1 hR).1
      by_contra hnot
      have hs : i ∈ I.smallAgents B hn := by
        simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnot ⊢
        omega
      have := hsmall i hs; omega
    · have hge : k₀ + 1 ≤ H.hdeg i + 1 := H.hdeg_ge_pred_of_mem_unionGe
        (H.mem_unionGe_iff.2 ⟨ℓ, hℓ, hmem⟩)
      by_contra hnot
      have hs : i ∈ I.smallAgents B hn := by
        simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnot ⊢
        omega
      have := hsmall i hs; omega

/-- Every Phase 2 candidate `A` keeps all heavy goods of `H.unionGe k` inside `H.unionGe k`
for all `k ≥ k₀`, and keeps every agent in `H.setR' k₀` at heavy degree `k₀ - 1`. -/
theorem candidate_heavy_invariants {H : HeavyAlloc I} {B A : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsSmallBundleCandidate B hn A) :
    let k₀ := I.thresholdK0 (I.minDoubledVal B hn)
    (∀ i ∈ I.smallAgents B hn, I.hdeg A i < k₀) ∧
    (∀ i ∈ H.setR' k₀, I.hdeg A i + 1 = k₀) ∧
    (∀ k ≥ k₀, ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HeavyAlloc.ofBundle A hA.1).owner g ∈ H.unionGe k ↔ H.owner g ∈ H.unionGe k) ∧
    (∀ k ≥ k₀, ∀ i ∈ H.setR k ∪ H.setR' k, k ≤ I.hdeg A i + 1) := by
  intro k₀
  have hno := (H.isLexMin_iff_hasNoAugmentingPath).1 hH
  obtain ⟨hhdegB, _, _, hlarge_eq⟩ := largeAgents_eq_setR_union_unionGe hB
  have hsmallA (i : Fin n) (hi : i ∈ I.smallAgents B hn) : I.hdeg A i < k₀ := by
    have hle := (hA.2.2 i hi).2
    by_contra hge
    have hk : k₀ ≤ I.hdeg A i := not_lt.1 hge
    have hmul : k₀ * I.heavyDoubled ≤ I.heavyDoubled * I.hdeg A i := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
    have hgt : I.minDoubledVal B hn + 2 < k₀ * I.heavyDoubled :=
      I.thresholdK0_mul_gt (I.minDoubledVal B hn)
    have hdv : I.heavyDoubled * I.hdeg A i ≤ I.doubledVal A i := by
      rw [HalfIntInstance.doubledVal_eq_mul_add]; omega
    omega
  have hA_large_back (g : { g : Fin m // I.IsHeavyGood g })
      (hg : (HeavyAlloc.ofBundle A hA.1).owner g ∈ I.largeAgents B hn) :
      H.owner g = (HeavyAlloc.ofBundle A hA.1).owner g := by
    have hmemA : g.1 ∈ A.bundle ((HeavyAlloc.ofBundle A hA.1).owner g) :=
      HeavyAlloc.ofBundle_owner_mem hA.1 g
    have hmemB : g.1 ∈ B.bundle ((HeavyAlloc.ofBundle A hA.1).owner g) :=
      (hA.2.1 _ hg) ▸ hmemA
    exact B.eq_of_mem_bundle (hB.2.1 g) hmemB
  have hunion_iff (k : ℕ) (hk : k₀ ≤ k) (g : { g : Fin m // I.IsHeavyGood g }) :
      (HeavyAlloc.ofBundle A hA.1).owner g ∈ H.unionGe k ↔ H.owner g ∈ H.unionGe k := by
    constructor
    · intro hAg
      by_cases hkgt : k₀ < k
      · have hAgL : (HeavyAlloc.ofBundle A hA.1).owner g ∈ I.largeAgents B hn := by
          obtain ⟨ℓ, hℓ, hm⟩ := H.mem_unionGe_iff.1 hAg
          have hmem : (HeavyAlloc.ofBundle A hA.1).owner g ∈ H.setR k₀ ∪ H.unionGe (k₀ + 1) :=
            Finset.mem_union_right _ (H.mem_unionGe_iff.2 ⟨ℓ, by omega, hm⟩)
          exact (Finset.ext_iff.1 hlarge_eq _).2 hmem
        rw [hA_large_back g hAgL]; exact hAg
      · have hkeq : k = k₀ := by omega
        subst hkeq
        by_contra hnot
        have hsub : Finset.univ.filter (fun x : { g : Fin m // I.IsHeavyGood g } =>
            H.owner x ∈ H.unionGe k₀) ⊂
            Finset.univ.filter (fun x : { g : Fin m // I.IsHeavyGood g } =>
            (HeavyAlloc.ofBundle A hA.1).owner x ∈ H.unionGe k₀) := by
          refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2
            ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hAg⟩,
              fun hm => hnot (Finset.mem_filter.1 hm).2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ((H.lexMin_sets_properties hno).2.2 k₀ x hx).2 (HeavyAlloc.ofBundle A hA.1)
        have hlt_card := Finset.card_lt_card hsub
        have hcard_eq (K : HeavyAlloc I) :
            (Finset.univ.filter fun x : { g : Fin m // I.IsHeavyGood g } =>
              K.owner x ∈ H.unionGe k₀).card = ∑ i ∈ H.unionGe k₀, K.hdeg i := by
          simp only [HeavyAlloc.hdeg_eq_card]
          rw [← Finset.card_biUnion]
          · congr 1; ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hx => ⟨K.owner x, hx, rfl⟩, fun ⟨i, hi, heq⟩ => heq ▸ hi⟩
          · intro a _ b _ hab
            refine Finset.disjoint_left.2 fun x hx hy => hab ?_
            exact ((Finset.mem_filter.1 hx).2).symm.trans (Finset.mem_filter.1 hy).2
        rw [hcard_eq H, hcard_eq (HeavyAlloc.ofBundle A hA.1)] at hlt_card
        have hle_sum : ∑ i ∈ H.unionGe k₀, (HeavyAlloc.ofBundle A hA.1).hdeg i ≤
            ∑ i ∈ H.unionGe k₀, H.hdeg i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [HeavyAlloc.ofBundle_hdeg hA.1 i]
          by_cases hiL : i ∈ I.largeAgents B hn
          · have : I.hdeg A i = I.hdeg B i := by
              simp only [HalfIntInstance.hdeg_eq_card, hA.2.1 i hiL]
            rw [this, hhdegB i]
          · have hiS : i ∈ I.smallAgents B hn := by
              simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hiL ⊢
              omega
            have h1 := hsmallA i hiS
            have h2 := H.hdeg_ge_pred_of_mem_unionGe hi
            omega
        omega
    · intro hHg
      exact ((H.lexMin_sets_properties hno).2.2 k g hHg).2 (HeavyAlloc.ofBundle A hA.1)
  have hR'_deg (i : Fin n) (hi : i ∈ H.setR' k₀) : I.hdeg A i + 1 = k₀ := by
    have hsum_eq : ∑ j ∈ H.unionGe k₀, (HeavyAlloc.ofBundle A hA.1).hdeg j =
        ∑ j ∈ H.unionGe k₀, H.hdeg j := by
      have hcard_eq (K : HeavyAlloc I) :
          ∑ j ∈ H.unionGe k₀, K.hdeg j = (Finset.univ.filter fun x :
            { g : Fin m // I.IsHeavyGood g } => K.owner x ∈ H.unionGe k₀).card := by
        simp only [HeavyAlloc.hdeg_eq_card]
        rw [← Finset.card_biUnion]
        · congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ hj, fun hx => ⟨K.owner x, hx, rfl⟩⟩
        · intro a _ b _ hab
          refine Finset.disjoint_left.2 fun x hx hy => hab ?_
          exact ((Finset.mem_filter.1 hx).2).symm.trans (Finset.mem_filter.1 hy).2
      rw [hcard_eq, hcard_eq]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hunion_iff k₀ le_rfl x
    have hle_each (j : Fin n) (hj : j ∈ H.unionGe k₀) :
        (HeavyAlloc.ofBundle A hA.1).hdeg j ≤ H.hdeg j := by
      rw [HeavyAlloc.ofBundle_hdeg hA.1 j]
      by_cases hjL : j ∈ I.largeAgents B hn
      · have : I.hdeg A j = I.hdeg B j := by simp only [HalfIntInstance.hdeg_eq_card, hA.2.1 j hjL]
        rw [this, hhdegB j]
      · have hjS : j ∈ I.smallAgents B hn := by
          simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hjL ⊢
          omega
        have h1 := hsmallA j hjS
        have h2 := H.hdeg_ge_pred_of_mem_unionGe hj
        omega
    have hiU : i ∈ H.unionGe k₀ := H.mem_unionGe_iff.2 ⟨k₀, le_rfl, Finset.mem_union_right _ hi⟩
    have heq_i : (HeavyAlloc.ofBundle A hA.1).hdeg i = H.hdeg i := by
      by_contra hne
      have hlt_i : (HeavyAlloc.ofBundle A hA.1).hdeg i < H.hdeg i :=
        lt_of_le_of_ne (hle_each i hiU) hne
      have hlt_sum := Finset.sum_lt_sum hle_each ⟨i, hiU, hlt_i⟩
      omega
    rw [← HeavyAlloc.ofBundle_hdeg hA.1 i, heq_i]
    exact (H.mem_setR'_iff.1 hi).1
  refine ⟨hsmallA, hR'_deg, hunion_iff, fun k hk i hi => ?_⟩
  rcases Finset.mem_union.1 hi with hR | hR'
  · have hiL : i ∈ I.largeAgents B hn := by
      rw [hlarge_eq]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact Finset.mem_union_left _ hR
      · exact Finset.mem_union_right _ (H.mem_unionGe_iff.2 ⟨k, hgt, Finset.mem_union_left _ hR⟩)
    have : I.hdeg A i = I.hdeg B i := by simp only [HalfIntInstance.hdeg_eq_card, hA.2.1 i hiL]
    rw [this, hhdegB i, (H.mem_setR_iff.1 hR).1]
    omega
  · rcases eq_or_lt_of_le hk with rfl | hgt
    · have := hR'_deg i hR'; omega
    · have hiL : i ∈ I.largeAgents B hn := by
        rw [hlarge_eq]
        exact Finset.mem_union_right _ (H.mem_unionGe_iff.2 ⟨k, hgt, Finset.mem_union_right _ hR'⟩)
      have : I.hdeg A i = I.hdeg B i := by simp only [HalfIntInstance.hdeg_eq_card, hA.2.1 i hiL]
      rw [this, hhdegB i, (H.mem_setR'_iff.1 hR').1]

/-- **Lemma `x0` (`main.tex:775`)**:
1. For EVERY heavy-respecting allocation `O`, `x_O ≤ x + 1/2 ≤ k₀ s - 1` (in doubled values,
   `minDoubledVal O ≤ 2x + 1 ≤ k₀ (2q + 1) - 2`).
2. When `0 < x` (equivalently `0 < minDoubledVal B hn`) and `O` is NSW-optimal, no bundle of
   value strictly greater than `k₀ s` contains a light good in `O`. -/
theorem lemma_x0 {H : HeavyAlloc I} {B O : BundleAllocation n m} {hn : 0 < n}
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn) :
    let twoX := I.minDoubledVal B hn
    let k₀ := I.thresholdK0 twoX
    (I.IsHeavyRespecting O →
      I.minDoubledVal O hn ≤ twoX + 1 ∧ twoX + 1 + 2 ≤ k₀ * I.heavyDoubled) ∧
    (0 < twoX → I.IsNSWOptimal O →
      ∀ i : Fin n, k₀ * I.heavyDoubled < I.doubledVal O i → I.ldeg O i = 0) := by
  intro twoX k₀
  have hno := (H.isLexMin_iff_hasNoAugmentingPath).1 hH
  obtain ⟨hhdegB, hlargeB, _, hlarge_eq⟩ := largeAgents_eq_setR_union_unionGe hB
  have hgap : twoX + 1 + 2 ≤ k₀ * I.heavyDoubled := by
    have : twoX + 2 < k₀ * I.heavyDoubled := I.thresholdK0_mul_gt twoX
    omega
  have hpart1 : I.IsHeavyRespecting O →
      I.minDoubledVal O hn ≤ twoX + 1 ∧ twoX + 1 + 2 ≤ k₀ * I.heavyDoubled := by
    intro hO
    refine ⟨?_, hgap⟩
    by_contra hnot
    have hminO : twoX + 2 ≤ I.minDoubledVal O hn := by omega
    have hO_ge (i : Fin n) : twoX + 2 ≤ I.doubledVal O i :=
      le_trans hminO (I.minDoubledVal_le O hn i)
    let Lplus := H.unionGe (k₀ + 1)
    let U := Lplusᶜ
    let Q := U.filter fun i => k₀ ≤ I.hdeg O i
    let M := H.setR k₀ ∪ H.setR' k₀
    have hM_sub_U : M ⊆ U := by
      intro i hi
      simp only [U, Lplus, Finset.mem_compl, HeavyAlloc.mem_unionGe_iff]
      rintro ⟨ℓ, hℓ, hm⟩
      rcases Finset.mem_union.1 hi with hRk0 | hR'k0
      · have hdeg := (H.mem_setR_iff.1 hRk0).1
        have hnot' := (H.mem_setR_iff.1 hRk0).2
        rcases Finset.mem_union.1 hm with hRℓ | hR'ℓ
        · have := (H.mem_setR_iff.1 hRℓ).1; omega
        · have hdeg' := (H.mem_setR'_iff.1 hR'ℓ).1
          have hℓeq : ℓ = k₀ + 1 := by omega
          exact hnot' (hℓeq ▸ hR'ℓ)
      · have hdeg := (H.mem_setR'_iff.1 hR'k0).1
        rcases Finset.mem_union.1 hm with hRℓ | hR'ℓ
        · have := (H.mem_setR_iff.1 hRℓ).1; omega
        · have := (H.mem_setR'_iff.1 hR'ℓ).1; omega
    have hU_eq : U = I.smallAgents B hn ∪ H.setR k₀ := by
      ext i
      simp only [U, Lplus, Finset.mem_compl, Finset.mem_union]
      have huniv : i ∈ I.smallAgents B hn ∨ i ∈ I.largeAgents B hn := by
        have := I.smallAgents_union_largeAgents B hn
        rw [← Finset.mem_union, this]; exact Finset.mem_univ i
      rw [hlarge_eq, Finset.mem_union] at huniv
      have hdisj_SL := I.disjoint_smallAgents_largeAgents B hn
      rw [hlarge_eq] at hdisj_SL
      have hdisj_RR : Disjoint (H.setR k₀) (H.unionGe (k₀ + 1)) :=
        Finset.disjoint_left.2 fun x hxR hxU =>
          (Finset.mem_compl.1 (hM_sub_U (Finset.mem_union_left _ hxR))) hxU
      constructor
      · intro hnotL
        rcases huniv with hS | (hR | hL)
        · exact Or.inl hS
        · exact Or.inr hR
        · exact absurd hL hnotL
      · rintro (hS | hR) hL
        · exact Finset.disjoint_left.1 hdisj_SL hS (Finset.mem_union_right _ hL)
        · exact Finset.disjoint_left.1 hdisj_RR hR hL
    have hdisj_SR : Disjoint (I.smallAgents B hn) (H.setR k₀) := by
      have hdisj_SL := I.disjoint_smallAgents_largeAgents B hn
      rw [hlarge_eq] at hdisj_SL
      exact hdisj_SL.mono_right Finset.subset_union_left
    have hsum_Lplus : ∑ i ∈ Lplus, H.hdeg i ≤ ∑ i ∈ Lplus, I.hdeg O i := by
      have hcard (K : HeavyAlloc I) :
          ∑ i ∈ Lplus, K.hdeg i = (Finset.univ.filter fun g :
            { g : Fin m // I.IsHeavyGood g } => K.owner g ∈ Lplus).card := by
        simp only [HeavyAlloc.hdeg_eq_card]
        rw [← Finset.card_biUnion]
        · congr 1; ext g
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hg => ⟨K.owner g, hg, rfl⟩⟩
        · intro a _ b _ hab
          refine Finset.disjoint_left.2 fun g ha hb => hab ?_
          exact ((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2
      have hOeq : ∑ i ∈ Lplus, I.hdeg O i = ∑ i ∈ Lplus, (HeavyAlloc.ofBundle O hO).hdeg i :=
        Finset.sum_congr rfl fun i _ => (HeavyAlloc.ofBundle_hdeg hO i).symm
      rw [hOeq, hcard H, hcard (HeavyAlloc.ofBundle O hO)]
      refine Finset.card_le_card fun g hg => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ((H.lexMin_sets_properties hno).2.2 (k₀ + 1) g hg).2 (HeavyAlloc.ofBundle O hO)
    have hsum_U_le : ∑ i ∈ U, I.hdeg O i ≤ ∑ i ∈ U, H.hdeg i := by
      have htotH : ∑ i ∈ Lplus, H.hdeg i + ∑ i ∈ U, H.hdeg i = I.heavyGoods.card := by
        rw [Finset.sum_add_sum_compl, H.sum_hdeg]
      have htotO : ∑ i ∈ Lplus, I.hdeg O i + ∑ i ∈ U, I.hdeg O i = I.heavyGoods.card := by
        rw [Finset.sum_add_sum_compl, I.sum_hdeg_eq_card_heavyGoods hO.1]
      omega
    set t : ℕ := ∑ i ∈ U, H.hdeg i - ∑ i ∈ U, I.hdeg O i
    have hLplus_union_M : Lplus ∪ M = H.unionGe k₀ := by
      ext i
      simp only [Lplus, M, Finset.mem_union, HeavyAlloc.mem_unionGe_iff]
      constructor
      · rintro (⟨ℓ, hℓ, hm⟩ | hM)
        · exact ⟨ℓ, by omega, hm⟩
        · exact ⟨k₀, le_rfl, hM⟩
      · rintro ⟨ℓ, hℓ, hm⟩
        rcases eq_or_lt_of_le hℓ with rfl | hgt
        · exact Or.inr hm
        · exact Or.inl ⟨ℓ, hgt, hm⟩
    have hdisj_LM : Disjoint Lplus M :=
      Finset.disjoint_left.2 fun x hxL hxM => (Finset.mem_compl.1 (hM_sub_U hxM)) hxL
    have hsum_M_ge : ∑ i ∈ M, H.hdeg i ≤ ∑ i ∈ M, I.hdeg O i + t := by
      have hsum_k0 : ∑ i ∈ H.unionGe k₀, H.hdeg i ≤ ∑ i ∈ H.unionGe k₀, I.hdeg O i := by
        have hcard (K : HeavyAlloc I) :
            ∑ i ∈ H.unionGe k₀, K.hdeg i = (Finset.univ.filter fun g :
              { g : Fin m // I.IsHeavyGood g } => K.owner g ∈ H.unionGe k₀).card := by
          simp only [HeavyAlloc.hdeg_eq_card]
          rw [← Finset.card_biUnion]
          · congr 1; ext g
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hg => ⟨K.owner g, hg, rfl⟩⟩
          · intro a _ b _ hab
            refine Finset.disjoint_left.2 fun g ha hb => hab ?_
            exact ((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2
        have hOeq : ∑ i ∈ H.unionGe k₀, I.hdeg O i =
            ∑ i ∈ H.unionGe k₀, (HeavyAlloc.ofBundle O hO).hdeg i :=
          Finset.sum_congr rfl fun i _ => (HeavyAlloc.ofBundle_hdeg hO i).symm
        rw [hOeq, hcard H, hcard (HeavyAlloc.ofBundle O hO)]
        refine Finset.card_le_card fun g hg => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact ((H.lexMin_sets_properties hno).2.2 k₀ g hg).2 (HeavyAlloc.ofBundle O hO)
      rw [← hLplus_union_M, Finset.sum_union hdisj_LM, Finset.sum_union hdisj_LM] at hsum_k0
      have htotH : ∑ i ∈ Lplus, H.hdeg i + ∑ i ∈ U, H.hdeg i = I.heavyGoods.card := by
        rw [Finset.sum_add_sum_compl, H.sum_hdeg]
      have htotO : ∑ i ∈ Lplus, I.hdeg O i + ∑ i ∈ U, I.hdeg O i = I.heavyGoods.card := by
        rw [Finset.sum_add_sum_compl, I.sum_hdeg_eq_card_heavyGoods hO.1]
      omega
    have hdisj_RR' : Disjoint (H.setR k₀) (H.setR' k₀) :=
      Finset.disjoint_left.2 fun x h1 h2 => by
        have := (H.mem_setR_iff.1 h1).1; have := (H.mem_setR'_iff.1 h2).1; omega
    have hsum_MH : ∑ i ∈ M, H.hdeg i = (k₀ - 1) * M.card + (H.setR k₀).card := by
      have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
      rw [show M = H.setR k₀ ∪ H.setR' k₀ from rfl, Finset.sum_union hdisj_RR',
        Finset.card_union_of_disjoint hdisj_RR']
      have h1 : ∑ i ∈ H.setR k₀, H.hdeg i = (H.setR k₀).card * k₀ := by
        rw [Finset.sum_congr rfl (fun i hi => (H.mem_setR_iff.1 hi).1), Finset.sum_const,
          smul_eq_mul]
      have h2 : ∑ i ∈ H.setR' k₀, H.hdeg i = (H.setR' k₀).card * (k₀ - 1) := by
        calc ∑ i ∈ H.setR' k₀, H.hdeg i
            = ∑ _i ∈ H.setR' k₀, (k₀ - 1) :=
              Finset.sum_congr rfl fun i hi => by have := (H.mem_setR'_iff.1 hi).1; omega
          _ = (H.setR' k₀).card * (k₀ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have h1' : (H.setR k₀).card * k₀ = (k₀ - 1) * (H.setR k₀).card + (H.setR k₀).card := by
        set c := (H.setR k₀).card
        have hk : k₀ = (k₀ - 1) + 1 := by omega
        conv_lhs => rw [hk]
        ring
      rw [h1, h2, h1']
      ring
    have hexcess_Q : (H.setR k₀).card ≤ ∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) + t := by
      have h1 : ∑ i ∈ M, I.hdeg O i ≤ (k₀ - 1) * M.card + ∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) := by
        have hM_le : ∑ i ∈ M, I.hdeg O i ≤ ∑ i ∈ M, ((k₀ - 1) + (I.hdeg O i - (k₀ - 1))) :=
          Finset.sum_le_sum fun i _ => by omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm M.card] at hM_le
        have hMQ : ∑ i ∈ M, (I.hdeg O i - (k₀ - 1)) ≤ ∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) := by
          have hsub : M.filter (fun i => k₀ ≤ I.hdeg O i) ⊆ Q :=
            Finset.filter_subset_filter _ hM_sub_U
          calc ∑ i ∈ M, (I.hdeg O i - (k₀ - 1))
              = ∑ i ∈ M.filter (fun i => k₀ ≤ I.hdeg O i), (I.hdeg O i - (k₀ - 1)) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                simp only [Finset.mem_filter] at hi
                have : ¬ k₀ ≤ I.hdeg O i := fun h => hi ⟨‹_›, h⟩
                omega
            _ ≤ ∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) := Finset.sum_le_sum_of_subset hsub
        omega
      omega
    have h2L_B : 2 * I.lightGoods.card + I.heavyDoubled * ∑ i ∈ I.smallAgents B hn, H.hdeg i <
        (I.smallAgents B hn).card * (twoX + 2) := by
      have hsum_lB : ∑ i ∈ I.smallAgents B hn, I.ldeg B i = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hB.1.1]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hiL : i ∈ I.largeAgents B hn := by
          simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hi ⊢
          omega
        exact (hlargeB i hiL).1
      have hsum_B : ∑ i ∈ I.smallAgents B hn, I.doubledVal B i =
          I.heavyDoubled * ∑ i ∈ I.smallAgents B hn, H.hdeg i + 2 * I.lightGoods.card := by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
          hhdegB, hsum_lB]
      obtain ⟨i₀, hi₀⟩ := I.exists_eq_minDoubledVal B hn
      have hi₀S : i₀ ∈ I.smallAgents B hn := I.mem_smallAgents.2 (by omega)
      have hlt_B : ∑ i ∈ I.smallAgents B hn, I.doubledVal B i <
          ∑ _i ∈ I.smallAgents B hn, (twoX + 2) :=
        Finset.sum_lt_sum (fun i hi => I.mem_smallAgents.1 hi) ⟨i₀, hi₀S, by omega⟩
      rw [Finset.sum_const, smul_eq_mul] at hlt_B
      omega
    have h2L_O : (U \ Q).card * (twoX + 2) ≤
        I.heavyDoubled * ∑ i ∈ U \ Q, I.hdeg O i + 2 * I.lightGoods.card := by
      have h1 : ∑ i ∈ U \ Q, (twoX + 2) ≤ ∑ i ∈ U \ Q, I.doubledVal O i :=
        Finset.sum_le_sum fun i _ => hO_ge i
      rw [Finset.sum_const, smul_eq_mul] at h1
      have h2 : ∑ i ∈ U \ Q, I.doubledVal O i =
          I.heavyDoubled * ∑ i ∈ U \ Q, I.hdeg O i + 2 * ∑ i ∈ U \ Q, I.ldeg O i := by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h3 : ∑ i ∈ U \ Q, I.ldeg O i ≤ I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO.1]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    set α : ℕ := k₀ * I.heavyDoubled - (twoX + 2)
    have hα_le : α ≤ I.heavyDoubled := by
      have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
      have hpred : (k₀ - 1) * I.heavyDoubled ≤ twoX + 2 := I.thresholdK0_pred_mul_le twoX
      have hmul : k₀ * I.heavyDoubled = (k₀ - 1) * I.heavyDoubled + I.heavyDoubled := by
        have hk : k₀ = (k₀ - 1) + 1 := by omega
        conv_lhs => rw [hk]
        rw [Nat.add_mul, one_mul]
      omega
    have hQ_sub : Q ⊆ U := Finset.filter_subset _ _
    have hU_card : U.card = (I.smallAgents B hn).card + (H.setR k₀).card := by
      rw [hU_eq, Finset.card_union_of_disjoint hdisj_SR]
    have hUQ_card : (U \ Q).card + Q.card = U.card := by
      rw [Finset.card_sdiff_add_card_eq_card hQ_sub]
    have hU_hdeg_B : ∑ i ∈ U, H.hdeg i =
        ∑ i ∈ I.smallAgents B hn, H.hdeg i + (H.setR k₀).card * k₀ := by
      rw [hU_eq, Finset.sum_union hdisj_SR]
      congr 1
      rw [Finset.sum_congr rfl (fun i hi => (H.mem_setR_iff.1 hi).1), Finset.sum_const, smul_eq_mul]
    have hU_hdeg_O : ∑ i ∈ U, I.hdeg O i = ∑ i ∈ U \ Q, I.hdeg O i + ∑ i ∈ Q, I.hdeg O i := by
      rw [Finset.sum_sdiff hQ_sub]
    have hQ_ge (i : Fin n) (hi : i ∈ Q) : twoX + 2 ≤ I.heavyDoubled * I.hdeg O i := by
      have hk : k₀ ≤ I.hdeg O i := (Finset.mem_filter.1 hi).2
      have hmul : k₀ * I.heavyDoubled ≤ I.heavyDoubled * I.hdeg O i := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
      have : twoX + 2 < k₀ * I.heavyDoubled := I.thresholdK0_mul_gt twoX
      omega
    have hQ_upper : ∑ i ∈ Q, (I.heavyDoubled * I.hdeg O i - (twoX + 2)) + I.heavyDoubled * t <
        (H.setR k₀).card * α := by
      have hsumQ : ∑ i ∈ Q, (I.heavyDoubled * I.hdeg O i - (twoX + 2)) + Q.card * (twoX + 2) =
          I.heavyDoubled * ∑ i ∈ Q, I.hdeg O i := by
        rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hQ_ge i hi)
      have hRα : (H.setR k₀).card * α + (H.setR k₀).card * (twoX + 2) =
          (H.setR k₀).card * (k₀ * I.heavyDoubled) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (I.thresholdK0_mul_gt twoX).le]
      have hmul_U : I.heavyDoubled * ∑ i ∈ U, I.hdeg O i + I.heavyDoubled * t =
          I.heavyDoubled * ∑ i ∈ U, H.hdeg i := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hsum_U_le]
      rw [hU_hdeg_O, hU_hdeg_B, Nat.mul_add, Nat.mul_add] at hmul_U
      have h1 : (U \ Q).card * (twoX + 2) + Q.card * (twoX + 2) =
          (I.smallAgents B hn).card * (twoX + 2) + (H.setR k₀).card * (twoX + 2) := by
        rw [← Nat.add_mul, ← Nat.add_mul, hUQ_card, hU_card]
      have hcomm : I.heavyDoubled * ((H.setR k₀).card * k₀) =
          (H.setR k₀).card * (k₀ * I.heavyDoubled) := by ring
      rw [hcomm] at hmul_U
      omega
    have hQ_lower : (H.setR k₀).card * α ≤
        ∑ i ∈ Q, (I.heavyDoubled * I.hdeg O i - (twoX + 2)) + I.heavyDoubled * t := by
      have hterm (i : Fin n) (hi : i ∈ Q) :
          (I.hdeg O i - (k₀ - 1)) * α ≤ I.heavyDoubled * I.hdeg O i - (twoX + 2) := by
        have hk : k₀ ≤ I.hdeg O i := (Finset.mem_filter.1 hi).2
        have hk0_pos := I.thresholdK0_pos twoX
        have hsplit : I.hdeg O i - (k₀ - 1) = 1 + (I.hdeg O i - k₀) := by omega
        rw [hsplit, Nat.add_mul, one_mul]
        have hhd : I.heavyDoubled * I.hdeg O i - (twoX + 2) =
            α + (I.hdeg O i - k₀) * I.heavyDoubled := by
          have hm : I.heavyDoubled * I.hdeg O i =
              k₀ * I.heavyDoubled + (I.hdeg O i - k₀) * I.heavyDoubled := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hk, mul_comm]
          have hgt := (I.thresholdK0_mul_gt twoX).le
          omega
        rw [hhd]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hα_le) _
      calc (H.setR k₀).card * α
          ≤ (∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) + t) * α := Nat.mul_le_mul_right α hexcess_Q
        _ = (∑ i ∈ Q, (I.hdeg O i - (k₀ - 1)) * α) + t * α := by
            rw [Nat.add_mul, Finset.sum_mul]
        _ ≤ (∑ i ∈ Q, (I.heavyDoubled * I.hdeg O i - (twoX + 2))) + I.heavyDoubled * t := by
            refine Nat.add_le_add (Finset.sum_le_sum hterm) ?_
            rw [mul_comm I.heavyDoubled t]
            exact Nat.mul_le_mul_left t hα_le
    omega
  refine ⟨hpart1, fun htwoX_pos hO i hi_gt => ?_⟩
  have hB_pos : 0 < I.doubledProd B := Finset.prod_pos fun j _ =>
    lt_of_lt_of_le htwoX_pos (I.minDoubledVal_le B hn j)
  have hO_prod_pos : 0 < I.doubledProd O := by
    have hle := (I.nsw_le_nsw_iff_doubledProd_le hn hB.1 hO.1).1 (hO.2 B hB.1)
    omega
  have hminO := (hpart1 hO.1).1
  exact ldeg_eq_zero_of_gt_min_add_two hO hO_prod_pos (by omega)

/-- When `minDoubledVal B hn = 0`, EVERY heavy-respecting allocation has an empty bundle (value `0`)
and hence zero Nash Social Welfare, so any heavy-respecting allocation (including `A`) is
optimal. -/
theorem isNSWOptimal_of_minDoubledVal_eq_zero {H : HeavyAlloc I} {B A : BundleAllocation n m}
    {hn : 0 < n} (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hA : I.IsHeavyRespecting A) (hzero : I.minDoubledVal B hn = 0) :
    I.IsNSWOptimal A := by
  refine ⟨hA, fun O hO => ?_⟩
  rw [I.nsw_le_nsw_iff_doubledProd_le hn hO hA]
  have hminO := ((lemma_x0 hH hB).1 hO).1
  rw [hzero] at hminO
  obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal O hn
  have hu0 : I.doubledVal O u = 0 := by
    have hne1 := I.doubledVal_ne_one O u
    omega
  have hO0 : I.doubledProd O = 0 := Finset.prod_eq_zero (Finset.mem_univ u) hu0
  omega

/-! ### 3. Lemmas `agree on heavy` (`main.tex:782`) and `agree on large` (`main.tex:800`) -/

/-- Shared contradiction core for both parts of Lemma `agree on heavy` (`main.tex:784–797`). -/
private theorem not_exists_high_heavy_surplus {H : HeavyAlloc I} {B A O : BundleAllocation n m}
    {hn : 0 < n} (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX_pos : 0 < I.minDoubledVal B hn)
    {i : Fin n} (hi_gt : I.hdeg A i < I.hdeg O i)
    (hi_k0 : I.thresholdK0 (I.minDoubledVal B hn) ≤ I.hdeg O i)
    (hother_lt : ∀ j : Fin n, I.hdeg O j < I.hdeg A j → I.hdeg O j < I.hdeg O i) :
    False := by
  obtain ⟨hH, hB, hAcand, _, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  have hB_pos : 0 < I.doubledProd B := Finset.prod_pos fun k _ =>
    lt_of_lt_of_le htwoX_pos (I.minDoubledVal_le B hn k)
  have hO_prod_pos : 0 < I.doubledProd O := by
    have hle := (I.nsw_le_nsw_iff_doubledProd_le hn hB.1 hO.1.1).1 (hO.1.2 B hB.1)
    omega
  have hO_pos (k : Fin n) : 0 < I.doubledVal O k := by
    by_contra h0
    have hk0 : I.doubledVal O k = 0 := by omega
    have : I.doubledProd O = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk0
    omega
  have hx0 := lemma_x0 (O := O) hH hB
  -- `O_i` has heavy value `≥ k₀ s`, so it cannot contain any light good.
  have hld_i : I.ldeg O i = 0 := by
    by_contra hne
    have hpos : 0 < I.ldeg O i := Nat.pos_of_ne_zero hne
    have hmul : k₀ * I.heavyDoubled ≤ I.heavyDoubled * I.hdeg O i := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hi_k0
    have hgt : k₀ * I.heavyDoubled < I.doubledVal O i := by
      rw [HalfIntInstance.doubledVal_eq_mul_add]; omega
    exact hne (hx0.2 htwoX_pos hO.1 i hgt)
  have hdv_i : I.doubledVal O i = I.heavyDoubled * I.hdeg O i := by
    rw [HalfIntInstance.doubledVal_eq_mul_add, hld_i]; omega
  -- Augment a simple alternating path in `O^H ⊕ A^H` from `i` to some `j` with
  -- `hdeg_O j < hdeg_A j`.
  have hi_gt' : HA.hdeg i < HO.hdeg i := by
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]; exact hi_gt
  obtain ⟨j, HO', hj_lt', hHO'i, hHO'j, hHO'other, hHO'dist, _⟩ :=
    exists_symDiff_path_of_gt HO HA hi_gt'
  have hj_lt : I.hdeg O j < I.hdeg A j := by
    rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hj_lt'
  have hj_lt_i : I.hdeg O j < I.hdeg O i := hother_lt j hj_lt
  have hij : i ≠ j := by intro h; subst h; omega
  have hHOi_eq : HO.hdeg i = I.hdeg O i := HeavyAlloc.ofBundle_hdeg hO.1.1 i
  have hHOj_eq : HO.hdeg j = I.hdeg O j := HeavyAlloc.ofBundle_hdeg hO.1.1 j
  set ℓ := I.ldeg O j
  -- Helper to contradict `IsClosestOptimal` from a light-count vector `c` with
  -- `doubledProd O ≤ doubledProd O'`.
  have hcontra_of_c (c : Fin n → ℕ) (hsum_c : ∑ k : Fin n, c k = I.lightGoods.card)
      (hprod_ge : ∀ O' : BundleAllocation n m,
        (∀ k, I.doubledVal O' k = I.heavyDoubled * HO'.hdeg k + 2 * c k) →
        I.doubledProd O ≤ I.doubledProd O') : False := by
    obtain ⟨O', hO'hr, hO'heavy, _, _, hO'dv⟩ := recombine_heavy_light HO' c hsum_c
    have hO'_opt : I.IsNSWOptimal O' := by
      refine ⟨hO'hr, fun X hX => ?_⟩
      have h1 := hO.1.2 X hX
      have h2 := (I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO'hr).2 (hprod_ge O' hO'dv)
      exact le_trans h1 h2
    have hHO'_eq : HeavyAlloc.ofBundle O' hO'hr = HO' := HeavyAlloc.ext <| funext fun g =>
      (HeavyAlloc.ofBundle_owner_eq_iff hO'hr g (HO'.owner g)).2 (hO'heavy g)
    have hdist_lt : I.heavyDist A O' < I.heavyDist A O := by
      rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO'hr, ← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1,
        hHO'_eq]
      have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
        simp only [HeavyAlloc.dist_eq_card]; congr 1; ext g; simp [ne_comm]
      rw [hsym HA HO', hsym HA HO]
      exact hHO'dist
    have hdist_le := hO.2 O' hO'_opt
    omega
  -- Split into the three cases of `main.tex:786–788`.
  by_cases hdiff1 : I.hdeg O j + 1 = I.hdeg O i
  · -- Case 1: `hdeg_O(j) = hdeg_O(i) - 1`. Swap light goods between `i` and `j`.
    let c : Fin n → ℕ := fun k => if k = i then ℓ else if k = j then 0 else I.ldeg O k
    have hsum_c : ∑ k : Fin n, c k = I.lightGoods.card := by
      rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
      have hexp (f : Fin n → ℕ) : ∑ k : Fin n, f k =
          f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
        have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ hj', add_assoc]
      rw [hexp c, hexp (I.ldeg O)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k =
          ∑ k ∈ (Finset.univ.erase i).erase j, I.ldeg O k :=
        Finset.sum_congr rfl fun k hk => by
          simp [c, (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1, (Finset.mem_erase.1 hk).1]
      rw [hrest]
      simp only [c, ↓reduceIte, hij.symm, hld_i, ℓ]
      omega
    refine hcontra_of_c c hsum_c fun O' hO'dv => ?_
    refine doubledProd_le_of_pair hij (fun k hki hkj => ?_) ?_
    · rw [hO'dv k, hHO'other k hki hkj, HeavyAlloc.ofBundle_hdeg hO.1.1 k]
      simp only [c, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    · have hi' : I.doubledVal O' i = I.doubledVal O j := by
        rw [hO'dv i]; simp only [c, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add, ℓ]
        have : HO'.hdeg i = I.hdeg O j := by omega
        rw [this]
      have hj' : I.doubledVal O' j = I.doubledVal O i := by
        rw [hO'dv j]; simp only [c, hij.symm, ↓reduceIte, hdv_i]
        have : HO'.hdeg j = I.hdeg O i := by omega
        rw [this]; omega
      rw [hi', hj', mul_comm]
  · -- Now `hdeg_O(j) + 2 ≤ hdeg_O(i)`.
    have hdiff2 : I.hdeg O j + 2 ≤ I.hdeg O i := by omega
    by_cases hlt_w : I.doubledVal O j < I.doubledVal O i
    · -- Case 2: `w_j^O < w_i^O`. Move `t = min ℓ q` light goods from `j` to `i`.
      set t := min ℓ I.q
      have ht_le_l : t ≤ ℓ := min_le_left _ _
      have ht_le_q : t ≤ I.q := min_le_right _ _
      let c : Fin n → ℕ := fun k => if k = i then t else if k = j then ℓ - t else I.ldeg O k
      have hsum_c : ∑ k : Fin n, c k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
        have hexp (f : Fin n → ℕ) : ∑ k : Fin n, f k =
            f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
          have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ hj', add_assoc]
        rw [hexp c, hexp (I.ldeg O)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k =
            ∑ k ∈ (Finset.univ.erase i).erase j, I.ldeg O k :=
          Finset.sum_congr rfl fun k hk => by
            simp [c, (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1, (Finset.mem_erase.1 hk).1]
        rw [hrest]
        simp only [c, ↓reduceIte, hij.symm, hld_i, ℓ]
        omega
      refine hcontra_of_c c hsum_c fun O' hO'dv => ?_
      refine doubledProd_le_of_pair hij (fun k hki hkj => ?_) ?_
      · rw [hO'dv k, hHO'other k hki hkj, HeavyAlloc.ofBundle_hdeg hO.1.1 k]
        simp only [c, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      · set δ := I.heavyDoubled - 2 * t
        have hδ_pos : 1 ≤ δ := by
          simp only [δ, HalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
        have hi' : I.doubledVal O' i = I.doubledVal O i - δ := by
          rw [hO'dv i, hdv_i]; simp only [c, ↓reduceIte]
          have hstep : I.heavyDoubled * HO'.hdeg i + I.heavyDoubled =
              I.heavyDoubled * I.hdeg O i := by
            have : HO'.hdeg i + 1 = I.hdeg O i := by omega
            rw [← this, mul_add, mul_one]
          have : 2 * t ≤ I.heavyDoubled := by
            simp only [HalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
          omega
        have hj' : I.doubledVal O' j = I.doubledVal O j + δ := by
          rw [hO'dv j]
          simp only [c, hij.symm, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add, ℓ]
          have hstep : I.heavyDoubled * HO'.hdeg j =
              I.heavyDoubled * I.hdeg O j + I.heavyDoubled := by
            have : HO'.hdeg j = I.hdeg O j + 1 := by omega
            rw [this, mul_add, mul_one]
          have : 2 * t ≤ I.heavyDoubled := by
            simp only [HalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
          omega
        have hδ_le : δ ≤ I.doubledVal O i - I.doubledVal O j := by
          by_cases hql : I.q ≤ ℓ
          · have : t = I.q := min_eq_right hql
            have : δ = 1 := by simp only [δ, HalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
            omega
          · have : t = ℓ := min_eq_left (by omega)
            have hhd_diff : 2 * I.heavyDoubled ≤
                I.heavyDoubled * I.hdeg O i - I.heavyDoubled * I.hdeg O j := by
              have hmul : I.heavyDoubled * (I.hdeg O j + 2) ≤ I.heavyDoubled * I.hdeg O i :=
                Nat.mul_le_mul_left _ hdiff2
              rw [mul_add] at hmul; omega
            have hdv_j : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * ℓ := rfl
            omega
        rw [hi', hj']
        have hle_i : δ ≤ I.doubledVal O i := by omega
        zify [hle_i]
        have hdiff_z : (δ : ℤ) ≤ (I.doubledVal O i : ℤ) - (I.doubledVal O j : ℤ) := by omega
        nlinarith
    · -- Case 3: `w_i^O ≤ w_j^O`. Then `j` has `≥ 2s` light goods, `w_j^O = w_i^O = k₀ s = x_O + 1`.
      have hge_w : I.doubledVal O i ≤ I.doubledVal O j := not_lt.1 hlt_w
      have hdv_j : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * ℓ := rfl
      have h2l_ge : 2 * I.heavyDoubled ≤ 2 * ℓ := by
        have hmul : I.heavyDoubled * (I.hdeg O j + 2) ≤ I.heavyDoubled * I.hdeg O i :=
          Nat.mul_le_mul_left _ hdiff2
        rw [mul_add] at hmul
        omega
      have hl_ge : I.heavyDoubled ≤ ℓ := by omega
      have hl_pos : 0 < ℓ := lt_of_lt_of_le I.heavyDoubled_pos hl_ge
      have hq_add : I.q + 1 ≤ ℓ := by
        have := I.hq; simp only [HalfIntInstance.heavyDoubled_eq_two_mul_add_one] at hl_ge; omega
      have hj_le_k0s : I.doubledVal O j ≤ k₀ * I.heavyDoubled := by
        by_contra hgt
        exact hl_pos.ne' (hx0.2 htwoX_pos hO.1 j (not_le.1 hgt))
      have hi_ge_k0s : k₀ * I.heavyDoubled ≤ I.doubledVal O i := by
        rw [hdv_i, mul_comm]; exact Nat.mul_le_mul_left _ hi_k0
      have hw_eq_i : I.doubledVal O i = k₀ * I.heavyDoubled := by omega
      have hw_eq_j : I.doubledVal O j = k₀ * I.heavyDoubled := by omega
      have hj_le_min2 : I.doubledVal O j ≤ I.minDoubledVal O hn + 2 := by
        by_contra hgt
        exact hl_pos.ne' (ldeg_eq_zero_of_gt_min_add_two hO.1 hO_prod_pos (not_le.1 hgt))
      have hminO_le2 : I.minDoubledVal O hn + 2 ≤ k₀ * I.heavyDoubled := by
        have h1 : I.minDoubledVal O hn ≤ twoX + 1 := (hx0.1 hO.1.1).1
        have h2 : twoX + 1 + 2 ≤ k₀ * I.heavyDoubled := (hx0.1 hO.1.1).2
        omega
      have hminO_eq : I.minDoubledVal O hn + 2 = k₀ * I.heavyDoubled := by omega
      obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal O hn
      have hiu : i ≠ u := by intro h; subst h; omega
      have hju : j ≠ u := by intro h; subst h; omega
      let c : Fin n → ℕ := fun k =>
        if k = i then I.q
        else if k = j then ℓ - I.q - 1
        else if k = u then I.ldeg O u + 1
        else I.ldeg O k
      have hsum_c : ∑ k : Fin n, c k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
        have hexp (f : Fin n → ℕ) : ∑ k : Fin n, f k =
            f i + f j + f u + ∑ k ∈ ((Finset.univ.erase i).erase j).erase u, f k := by
          have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
          have hu' : u ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.2 ⟨hju.symm, Finset.mem_erase.2 ⟨hiu.symm, Finset.mem_univ u⟩⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ hj',
            ← Finset.add_sum_erase ((Finset.univ.erase i).erase j) _ hu']
          omega
        rw [hexp c, hexp (I.ldeg O)]
        have hrest : ∑ k ∈ ((Finset.univ.erase i).erase j).erase u, c k =
            ∑ k ∈ ((Finset.univ.erase i).erase j).erase u, I.ldeg O k :=
          Finset.sum_congr rfl fun k hk => by
            have hku := (Finset.mem_erase.1 hk).1
            have hkj := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
            have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2).1
            simp [c, hki, hkj, hku]
        rw [hrest]
        simp only [c, ↓reduceIte, hij.symm, hiu.symm, hju.symm, hld_i, ℓ]
        omega
      obtain ⟨O', hO'hr, _, _, _, hO'dv⟩ := recombine_heavy_light HO' c hsum_c
      have hK_ge3 : 3 ≤ k₀ * I.heavyDoubled := by
        have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
        have h3 := I.three_le_heavyDoubled
        exact le_trans (by omega : 3 ≤ 1 * I.heavyDoubled) (Nat.mul_le_mul_right _ hk0_pos)
      have hi' : I.doubledVal O' i = k₀ * I.heavyDoubled - 1 := by
        rw [hO'dv i]; simp only [c, ↓reduceIte]
        have hstep : I.heavyDoubled * HO'.hdeg i + I.heavyDoubled = k₀ * I.heavyDoubled := by
          have h1 : I.heavyDoubled * (HO'.hdeg i + 1) = I.heavyDoubled * I.hdeg O i := by
            congr 1; omega
          rw [mul_add, mul_one] at h1
          omega
        have hhd : I.heavyDoubled = 2 * I.q + 1 := rfl
        omega
      have hj' : I.doubledVal O' j = k₀ * I.heavyDoubled - 1 := by
        rw [hO'dv j]; simp only [c, hij.symm, ↓reduceIte]
        have hstep : I.heavyDoubled * HO'.hdeg j =
            I.heavyDoubled * I.hdeg O j + I.heavyDoubled := by
          have h1 : HO'.hdeg j = I.hdeg O j + 1 := by omega
          rw [h1, mul_add, mul_one]
        have hdvj : I.heavyDoubled * I.hdeg O j + 2 * ℓ = k₀ * I.heavyDoubled := by
          simpa only [HalfIntInstance.doubledVal_eq_mul_add, ℓ] using hw_eq_j
        have hhd : I.heavyDoubled = 2 * I.q + 1 := rfl
        have h2l : 2 * (ℓ - I.q - 1) + 2 * I.q + 2 = 2 * ℓ := by omega
        omega
      have hu' : I.doubledVal O' u = k₀ * I.heavyDoubled := by
        rw [hO'dv u, hHO'other u hiu.symm hju.symm, HeavyAlloc.ofBundle_hdeg hO.1.1 u]
        simp only [c, hiu.symm, hju.symm, ↓reduceIte]
        have : I.doubledVal O u = I.heavyDoubled * I.hdeg O u + 2 * I.ldeg O u := rfl
        omega
      have hother' (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hku : k ≠ u) :
          I.doubledVal O' k = I.doubledVal O k := by
        rw [hO'dv k, hHO'other k hki hkj, HeavyAlloc.ofBundle_hdeg hO.1.1 k]
        simp only [c, hki, hkj, hku, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      have htriple : I.doubledVal O i * I.doubledVal O j * I.doubledVal O u <
          I.doubledVal O' i * I.doubledVal O' j * I.doubledVal O' u := by
        rw [hw_eq_i, hw_eq_j, hi', hj', hu']
        have hu_eq : I.doubledVal O u = k₀ * I.heavyDoubled - 2 := by omega
        rw [hu_eq]
        have hK3 := hK_ge3
        generalize k₀ * I.heavyDoubled = K at hK3 ⊢
        obtain ⟨t, rfl⟩ : ∃ t, K = t + 3 := ⟨K - 3, by omega⟩
        have h1 : t + 3 - 1 = t + 2 := by omega
        have h2 : t + 3 - 2 = t + 1 := by omega
        rw [h1, h2]
        have hdiff : (t + 3) * (t + 3) * (t + 1) + (t + 3) = (t + 2) * (t + 2) * (t + 3) := by
          ring
        omega
      have hlt_prod := doubledProd_lt_of_triple hij hiu hju (fun k _ _ _ => hO_pos k)
        hother' htriple
      have hle_prod := (I.nsw_le_nsw_iff_doubledProd_le hn hO'hr hO.1.1).1 (hO.1.2 O' hO'hr)
      omega

/-- **Lemma `agree on heavy` (`main.tex:782`)**:
1. `A^H` and `O^H` agree on `⋃_{ℓ ≥ k₀} (R_ℓ ∪ R'_ℓ)`.
2. Every bundle in `N_s` contains at most `k₀ - 1` heavy goods in `O`. -/
theorem lemma_agree_on_heavy {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX_pos : 0 < I.minDoubledVal B hn) :
    let k₀ := I.thresholdK0 (I.minDoubledVal B hn)
    (∀ i ∈ H.unionGe k₀, A.bundle i ∩ I.heavyGoods = O.bundle i ∩ I.heavyGoods) ∧
    (∀ i ∈ I.smallAgents B hn, I.hdeg O i ≤ k₀ - 1) := by
  intro k₀
  have ⟨hH, hB, hAcand, _, _⟩ := hA
  have hno := (H.isLexMin_iff_hasNoAugmentingPath).1 hH
  obtain ⟨hhdegB, _, _, hlarge_eq⟩ := largeAgents_eq_setR_union_unionGe hB
  obtain ⟨hsmallA, _, hunionA, htierA⟩ := candidate_heavy_invariants hH hB hAcand
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  -- Part 1: Downward induction on `k` (via strong induction on `H.kbar + 1 - k`) showing
  -- `HA` and `HO` agree on `H.unionGe k` for all `k ≥ k₀`.
  have hpart1_owner : ∀ k ≥ k₀, ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HA.owner g ∈ H.unionGe k ∨ HO.owner g ∈ H.unionGe k) → HA.owner g = HO.owner g := by
    -- Prove by strong induction on `d := (H.kbar + 1) - k`.
    have hind : ∀ d : ℕ, ∀ k : ℕ, k₀ ≤ k → H.kbar + 1 - k ≤ d →
        ∀ g : { g : Fin m // I.IsHeavyGood g },
          (HA.owner g ∈ H.unionGe k ∨ HO.owner g ∈ H.unionGe k) → HA.owner g = HO.owner g := by
      intro d
      induction d with
      | zero =>
        intro k hk hle g hg
        exfalso
        have hgt : H.kbar < k := by omega
        have hempty : H.unionGe k = ∅ := by
          ext x
          simp only [HeavyAlloc.mem_unionGe_iff, Finset.notMem_empty, iff_false, not_exists,
            not_and]
          intro ℓ hℓ hmem
          rcases Finset.mem_union.1 hmem with hR | hR'
          · have := (H.mem_setR_iff.1 hR).1; have := H.hdeg_le_kbar x; omega
          · obtain ⟨_, r, hr, _⟩ := H.mem_setR'_iff.1 hR'
            have := (H.mem_setR_iff.1 hr).1; have := H.hdeg_le_kbar r; omega
        rw [hempty] at hg
        exact hg.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
      | succ d ih =>
        intro k hk hle
        -- By IH, `HA` and `HO` ALREADY agree on `H.unionGe (k + 1)`!
        have hagree_gt : ∀ g : { g : Fin m // I.IsHeavyGood g },
            (HA.owner g ∈ H.unionGe (k + 1) ∨ HO.owner g ∈ H.unionGe (k + 1)) →
            HA.owner g = HO.owner g :=
          ih (k + 1) (by omega) (by omega)
        have hdeg_eq_gt : ∀ v ∈ H.unionGe (k + 1), HO.hdeg v = HA.hdeg v := by
          intro v hv
          simp only [HeavyAlloc.hdeg_eq_card]
          congr 1; ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => (hagree_gt g (Or.inr (h.symm ▸ hv))).trans h,
            fun h => (hagree_gt g (Or.inl (h.symm ▸ hv))).symm.trans h⟩
        -- Define the tier `T := H.setR k ∪ H.setR' k`.
        let T := H.setR k ∪ H.setR' k
        have hT_sub : T ⊆ H.unionGe k := fun x hx => H.mem_unionGe_iff.2 ⟨k, le_rfl, hx⟩
        -- First show no `i ∈ T` has `HA.hdeg i < HO.hdeg i`!
        have hno_surplus : ∀ i ∈ T, HO.hdeg i ≤ HA.hdeg i := by
          intro i hiT
          by_contra hlt
          have hi_gt : I.hdeg A i < I.hdeg O i := by
            rw [← HeavyAlloc.ofBundle_hdeg hAcand.1, ← HeavyAlloc.ofBundle_hdeg hO.1.1]
            exact not_le.1 hlt
          have hAi_ge : k ≤ I.hdeg A i + 1 := htierA k hk i hiT
          have hi_k0 : k₀ ≤ I.hdeg O i := by omega
          refine not_exists_high_heavy_surplus hA hO htwoX_pos hi_gt hi_k0 fun j hj_lt => ?_
          have hj_not_gt : j ∉ H.unionGe (k + 1) := by
            intro hjU
            have hEq := hdeg_eq_gt j hjU
            rw [HeavyAlloc.ofBundle_hdeg hO.1.1, HeavyAlloc.ofBundle_hdeg hAcand.1] at hEq
            omega
          have hAj_le : I.hdeg A j ≤ k := by
            by_cases hjS : j ∈ I.smallAgents B hn
            · have := hsmallA j hjS; omega
            · have hjL : j ∈ I.largeAgents B hn := by
                simp only [HalfIntInstance.mem_smallAgents,
                  HalfIntInstance.mem_largeAgents] at hjS ⊢
                omega
              have hEq : I.hdeg A j = H.hdeg j := by
                have : I.hdeg A j = I.hdeg B j := by
                  simp only [HalfIntInstance.hdeg_eq_card, hAcand.2.1 j hjL]
                rw [this, hhdegB j]
              have hltH := H.hdeg_lt_of_notMem_unionGe hj_not_gt
              omega
          omega
        -- Every heavy good in `H.unionGe k` under `HA` is also in `H.unionGe k` under `HO`!
        have hclosed_k (g : { g : Fin m // I.IsHeavyGood g }) (hg : HA.owner g ∈ H.unionGe k) :
            HO.owner g ∈ H.unionGe k :=
          ((H.lexMin_sets_properties hno).2.2 k g ((hunionA k hk g).1 hg)).2 HO
        -- Since `HO.hdeg v ≤ HA.hdeg v` on all `v ∈ H.unionGe k` and every `HA`-good in
        -- `H.unionGe k` stays in `H.unionGe k` under `HO`, we get `HO.hdeg v = HA.hdeg v` on
        -- ALL `v ∈ H.unionGe k` AND `HO.owner g ∈ H.unionGe k ↔ HA.owner g ∈ H.unionGe k`!
        have hle_all (v : Fin n) (hv : v ∈ H.unionGe k) : HO.hdeg v ≤ HA.hdeg v := by
          obtain ⟨ℓ, hℓ, hm⟩ := H.mem_unionGe_iff.1 hv
          rcases eq_or_lt_of_le hℓ with rfl | hgt
          · exact hno_surplus v hm
          · exact (hdeg_eq_gt v (H.mem_unionGe_iff.2 ⟨ℓ, hgt, hm⟩)).le
        have hcard_k (K : HeavyAlloc I) :
            ∑ v ∈ H.unionGe k, K.hdeg v = (Finset.univ.filter fun g :
              { g : Fin m // I.IsHeavyGood g } => K.owner g ∈ H.unionGe k).card := by
          simp only [HeavyAlloc.hdeg_eq_card]
          rw [← Finset.card_biUnion]
          · congr 1; ext g
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hv, heq⟩ => heq ▸ hv, fun hg => ⟨K.owner g, hg, rfl⟩⟩
          · intro a _ b _ hab
            refine Finset.disjoint_left.2 fun g ha hb => hab ?_
            exact ((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2
        have hsub_goods : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } =>
            HA.owner g ∈ H.unionGe k) ⊆
            Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } =>
            HO.owner g ∈ H.unionGe k) := fun g hg =>
          Finset.mem_filter.2 ⟨Finset.mem_univ g, hclosed_k g (Finset.mem_filter.1 hg).2⟩
        have hsum_ge : ∑ v ∈ H.unionGe k, HA.hdeg v ≤ ∑ v ∈ H.unionGe k, HO.hdeg v := by
          rw [hcard_k HA, hcard_k HO]; exact Finset.card_le_card hsub_goods
        have hsum_le : ∑ v ∈ H.unionGe k, HO.hdeg v ≤ ∑ v ∈ H.unionGe k, HA.hdeg v :=
          Finset.sum_le_sum hle_all
        have hdeg_eq_k (v : Fin n) (hv : v ∈ H.unionGe k) : HO.hdeg v = HA.hdeg v := by
          by_contra hne
          have hlt := lt_of_le_of_ne (hle_all v hv) hne
          have := Finset.sum_lt_sum hle_all ⟨v, hv, hlt⟩
          omega
        have hgoods_eq : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } =>
            HA.owner g ∈ H.unionGe k) =
            Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } =>
            HO.owner g ∈ H.unionGe k) :=
          Finset.eq_of_subset_of_card_le hsub_goods (by rw [← hcard_k, ← hcard_k]; omega)
        have hclosed_back (g : { g : Fin m // I.IsHeavyGood g }) (hg : HO.owner g ∈ H.unionGe k) :
            HA.owner g ∈ H.unionGe k := by
          have : g ∈ Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } =>
              HO.owner g ∈ H.unionGe k) := Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩
          rw [← hgoods_eq, Finset.mem_filter] at this
          exact this.2
        -- Finally, if any `g` with `HO.owner g ∈ H.unionGe k` had `HO.owner g ≠ HA.owner g`,
        -- alternating-cycle elimination strictly decreases `HO.dist HA` with unchanged degrees!
        intro g hg
        have hgO : HO.owner g ∈ H.unionGe k := hg.elim (hclosed_k g) id
        by_contra hne
        obtain ⟨HO', hHO'_deg, hHO'_dist⟩ :=
          exists_symDiff_cycle_elim HO HA hdeg_eq_k hclosed_back ⟨g, hgO, Ne.symm hne⟩
        obtain ⟨O', hO'hr, hO'heavy, _, _, hO'dv⟩ :=
          recombine_heavy_light HO' (I.ldeg O) (I.sum_ldeg_eq_card_lightGoods hO.1.1.1)
        have hdv_eq (v : Fin n) : I.doubledVal O' v = I.doubledVal O v := by
          rw [hO'dv v, hHO'_deg v, HeavyAlloc.ofBundle_hdeg hO.1.1 v]; rfl
        have hprod_eq : I.doubledProd O' = I.doubledProd O :=
          Finset.prod_congr rfl fun v _ => hdv_eq v
        have hO'_opt : I.IsNSWOptimal O' := by
          refine ⟨hO'hr, fun X hX => ?_⟩
          have h1 := hO.1.2 X hX
          have h2 := (I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO'hr).2 hprod_eq.ge
          exact le_trans h1 h2
        have hHO'_eq : HeavyAlloc.ofBundle O' hO'hr = HO' := HeavyAlloc.ext <| funext fun x =>
          (HeavyAlloc.ofBundle_owner_eq_iff hO'hr x (HO'.owner x)).2 (hO'heavy x)
        have hdist_lt : I.heavyDist A O' < I.heavyDist A O := by
          rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO'hr, ← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1,
            hHO'_eq]
          have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
            simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
          rw [hsym HA HO', hsym HA HO]
          exact hHO'_dist
        have := hO.2 O' hO'_opt
        omega
    intro k hk
    exact hind (H.kbar + 1 - k) k hk le_rfl
  -- Part 1 conclusion in terms of bundle intersections:
  have hpart1 : ∀ i ∈ H.unionGe k₀, A.bundle i ∩ I.heavyGoods = O.bundle i ∩ I.heavyGoods := by
    intro i hi
    ext g
    simp only [Finset.mem_inter, HalfIntInstance.mem_heavyGoods]
    constructor
    · rintro ⟨hgi, hhg⟩
      have hownA : HA.owner ⟨g, hhg⟩ = i :=
        (HeavyAlloc.ofBundle_owner_eq_iff hAcand.1 ⟨g, hhg⟩ i).2 hgi
      have hEq := hpart1_owner k₀ le_rfl ⟨g, hhg⟩ (Or.inl (hownA.symm ▸ hi))
      exact ⟨(HeavyAlloc.ofBundle_owner_eq_iff hO.1.1 ⟨g, hhg⟩ i).1 (hEq.symm.trans hownA), hhg⟩
    · rintro ⟨hgi, hhg⟩
      have hownO : HO.owner ⟨g, hhg⟩ = i :=
        (HeavyAlloc.ofBundle_owner_eq_iff hO.1.1 ⟨g, hhg⟩ i).2 hgi
      have hEq := hpart1_owner k₀ le_rfl ⟨g, hhg⟩ (Or.inr (hownO.symm ▸ hi))
      exact ⟨(HeavyAlloc.ofBundle_owner_eq_iff hAcand.1 ⟨g, hhg⟩ i).1 (hEq.trans hownO), hhg⟩
  -- Part 2: Every agent in `smallAgents` owns at most `k₀ - 1` heavy goods in `O`.
  refine ⟨hpart1, fun i hi => ?_⟩
  by_contra hgt
  have hi_k0 : k₀ ≤ I.hdeg O i := by
    have := I.thresholdK0_pos (I.minDoubledVal B hn); omega
  have hi_ltA : I.hdeg A i < k₀ := hsmallA i hi
  have hi_gt : I.hdeg A i < I.hdeg O i := by omega
  refine not_exists_high_heavy_surplus hA hO htwoX_pos hi_gt hi_k0 fun j hj_lt => ?_
  have hj_notU : j ∉ H.unionGe k₀ := by
    intro hjU
    have hEq := hpart1 j hjU
    have hdeg_eq : I.hdeg A j = I.hdeg O j := by simp only [HalfIntInstance.hdeg_eq_card, hEq]
    omega
  have hjS : j ∈ I.smallAgents B hn := by
    by_contra hnotS
    have hjL : j ∈ I.largeAgents B hn := by
      simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
      omega
    rw [hlarge_eq, Finset.mem_union] at hjL
    exact hj_notU (hjL.elim (fun hR => H.mem_unionGe_iff.2 ⟨k₀, le_rfl, Finset.mem_union_left _ hR⟩)
      (fun hU => let ⟨ℓ, hℓ, hm⟩ := H.mem_unionGe_iff.1 hU
        H.mem_unionGe_iff.2 ⟨ℓ, by omega, hm⟩))
  have := hsmallA j hjS
  omega

/-- **Lemma (`main.tex:800`)**: `A` and `O` agree identically on the large bundles
`R_{k₀} ∪ ⋃_{h > k₀} (R_h ∪ R'_h)`, i.e., on all agents owning `k₀` or more heavy goods in `A`. -/
theorem lemma_agree_on_large {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX_pos : 0 < I.minDoubledVal B hn) :
    let k₀ := I.thresholdK0 (I.minDoubledVal B hn)
    (∀ i ∈ H.setR k₀ ∪ H.unionGe (k₀ + 1), A.bundle i = O.bundle i) ∧
    (∀ i ∈ I.largeAgents B hn, A.bundle i = O.bundle i) := by
  intro k₀
  have ⟨hH, hB, hAcand, _, _⟩ := hA
  obtain ⟨hhdegB, hlargeB, _, hlarge_eq⟩ := largeAgents_eq_setR_union_unionGe hB
  obtain ⟨hagreeH, _⟩ := lemma_agree_on_heavy hA hO htwoX_pos
  have hx0 := lemma_x0 (O := O) hH hB
  have hmain : ∀ i ∈ I.largeAgents B hn, A.bundle i = O.bundle i := by
    intro i hiL
    have hiU : i ∈ H.unionGe k₀ := by
      rw [hlarge_eq, Finset.mem_union] at hiL
      exact hiL.elim (fun hR => H.mem_unionGe_iff.2 ⟨k₀, le_rfl, Finset.mem_union_left _ hR⟩)
        (fun hU => let ⟨ℓ, hℓ, hm⟩ := H.mem_unionGe_iff.1 hU
          H.mem_unionGe_iff.2 ⟨ℓ, by omega, hm⟩)
    have hH_eq : A.bundle i ∩ I.heavyGoods = O.bundle i ∩ I.heavyGoods := hagreeH i hiU
    have hA_ld0 : I.ldeg A i = 0 := by
      have : I.ldeg A i = I.ldeg B i := by
        simp only [HalfIntInstance.ldeg_eq_card, hAcand.2.1 i hiL]
      rw [this, (hlargeB i hiL).1]
    have hO_hd : k₀ ≤ I.hdeg O i := by
      have hdeg_eq : I.hdeg O i = I.hdeg A i := by simp only [HalfIntInstance.hdeg_eq_card, hH_eq]
      have hAB : I.hdeg A i = I.hdeg B i := by
        simp only [HalfIntInstance.hdeg_eq_card, hAcand.2.1 i hiL]
      rw [hdeg_eq, hAB, hhdegB i]
      exact (hlargeB i hiL).2
    have hO_ld0 : I.ldeg O i = 0 := by
      by_contra hne
      have hpos : 0 < I.ldeg O i := Nat.pos_of_ne_zero hne
      have hmul : k₀ * I.heavyDoubled ≤ I.heavyDoubled * I.hdeg O i := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hO_hd
      have hgt : k₀ * I.heavyDoubled < I.doubledVal O i := by
        rw [HalfIntInstance.doubledVal_eq_mul_add]; omega
      exact hne (hx0.2 htwoX_pos hO.1 i hgt)
    have hL_empty (X : BundleAllocation n m) (h0 : I.ldeg X i = 0) :
        X.bundle i ∩ I.lightGoods = ∅ := Finset.card_eq_zero.1 h0
    have hpart (X : BundleAllocation n m) :
        X.bundle i = (X.bundle i ∩ I.heavyGoods) ∪ (X.bundle i ∩ I.lightGoods) := by
      rw [← Finset.inter_union_distrib_left, I.heavyGoods_union_lightGoods, Finset.inter_univ]
    rw [hpart A, hpart O, hH_eq, hL_empty A hA_ld0, hL_empty O hO_ld0]
  exact ⟨fun i hi => hmain i (hlarge_eq.symm ▸ hi), hmain⟩

end LargeBundleAgreement

end Papers.arxiv_2411_06924
