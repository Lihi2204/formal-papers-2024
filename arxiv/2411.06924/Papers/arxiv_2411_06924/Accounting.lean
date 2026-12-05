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

public import Papers.arxiv_2411_06924.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Accounting and Symmetric-Difference Alternating Paths (`arXiv:2411.06924`)

Core combinatorial primitives for Section 3 and Section 4 of Kurt Mehlhorn, *"Maximizing Nash
Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`):

* `recombine_heavy_light` and `lemma_global_accounting`: Lemma `global accounting` (`main.tex:842`).
* `recombine_on_subset`: subset-restricted heavy/light recombination preserving bundles outside `S`.
* `SymDiffEdge`, `exists_symDiff_path_of_gt`, and `exists_symDiff_cycle_elim`: alternating-path
  augmentation and alternating-cycle elimination in `H₁ ⊕ H₂` strictly decreasing heavy distance.
-/

public section

namespace Papers.arxiv_2411_06924

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Global accounting of light goods (`main.tex:842`) -/

section GlobalAccounting

variable {n m : ℕ} {I : HalfIntInstance n m}

private theorem exists_partition_of_sum_card {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (S : Finset α) (c : Fin k → ℕ),
      ∑ i : Fin k, c i = S.card →
      ∃ f : Fin k → Finset α,
        (Pairwise fun i j => Disjoint (f i) (f j)) ∧
        Finset.univ.biUnion f = S ∧
        ∀ i : Fin k, (f i).card = c i
  | 0, S, _, hsum => by
    have hS : S = ∅ := Finset.card_eq_zero.1 (by simpa using hsum.symm)
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hS], fun i => i.elim0⟩
  | k + 1, S, c, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    have hle : c 0 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hrem : ∑ i : Fin k, c i.succ = (S \ T).card := by
      rw [Finset.card_sdiff_of_subset hTS, hTcard]; omega
    obtain ⟨f, hdisj, hunion, hcard⟩ :=
      exists_partition_of_sum_card (S \ T) (fun i => c i.succ) hrem
    refine ⟨Fin.cons T f, ?_, ?_, ?_⟩
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd rfl hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.2 fun x hxT hxf => ?_
        have hx_sdiff : x ∈ S \ T := hunion ▸ Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hxf⟩
        exact (Finset.mem_sdiff.1 hx_sdiff).2 hxT
      · simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_right.2 fun x hxT hxf => ?_
        have hx_sdiff : x ∈ S \ T := hunion ▸ Finset.mem_biUnion.2 ⟨i', Finset.mem_univ _, hxf⟩
        exact (Finset.mem_sdiff.1 hx_sdiff).2 hxT
      · exact hdisj fun h => hij (congrArg Fin.succ h)
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      constructor
      · rintro (hxT | ⟨i', hxi⟩)
        · exact hTS hxT
        · exact (Finset.mem_sdiff.1 (hunion ▸ Finset.mem_biUnion.2 ⟨i', Finset.mem_univ _, hxi⟩)).1
      · intro hxS
        by_cases hxT : x ∈ T
        · exact Or.inl hxT
        · have hx_sdiff : x ∈ S \ T := Finset.mem_sdiff.2 ⟨hxS, hxT⟩
          rw [← hunion, Finset.mem_biUnion] at hx_sdiff
          obtain ⟨i', _, hxi⟩ := hx_sdiff
          exact Or.inr ⟨i', hxi⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hTcard
      · exact hcard i'

/-- Combine any heavy allocation `D` with any vector of light-good counts `c` summing to
`|I.lightGoods|` into a heavy-respecting complete `BundleAllocation`. -/
theorem recombine_heavy_light (D : HeavyAlloc I) (c : Fin n → ℕ)
    (hsum : ∑ i : Fin n, c i = I.lightGoods.card) :
    ∃ A : BundleAllocation n m,
      I.IsHeavyRespecting A ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g }, g.1 ∈ A.bundle (D.owner g)) ∧
      (∀ i : Fin n, I.hdeg A i = D.hdeg i) ∧
      (∀ i : Fin n, I.ldeg A i = c i) ∧
      (∀ i : Fin n, I.doubledVal A i = I.heavyDoubled * D.hdeg i + 2 * c i) := by
  obtain ⟨f, hdisj, hunion, hcard⟩ := exists_partition_of_sum_card I.lightGoods c hsum
  have hf_sub (i : Fin n) : f i ⊆ I.lightGoods := by
    intro g hg
    exact hunion ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩
  let A : BundleAllocation n m :=
    { bundle := fun i => D.toPartialBundle.bundle i ∪ f i
      pairwiseDisjoint := fun i j hij => by
        refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
        · refine Finset.disjoint_union_right.2 ⟨D.toPartialBundle.pairwiseDisjoint hij, ?_⟩
          refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
          have hh : I.IsHeavyGood g := (HeavyAlloc.mem_toPartialBundle.1 hg1).1
          have hl : I.IsLightGood g := I.mem_lightGoods.1 (hf_sub j hg2)
          exact (I.isLightGood_iff_not_isHeavyGood.1 hl) hh
        · refine Finset.disjoint_union_right.2 ⟨?_, hdisj hij⟩
          refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
          have hl : I.IsLightGood g := I.mem_lightGoods.1 (hf_sub i hg1)
          have hh : I.IsHeavyGood g := (HeavyAlloc.mem_toPartialBundle.1 hg2).1
          exact (I.isLightGood_iff_not_isHeavyGood.1 hl) hh }
  have hA_comp : A.IsComplete := by
    intro g
    by_cases hg : I.IsHeavyGood g
    · exact ⟨D.owner ⟨g, hg⟩,
        Finset.mem_union_left _ (HeavyAlloc.mem_toPartialBundle.2 ⟨hg, rfl⟩)⟩
    · have hgl : g ∈ I.lightGoods := I.mem_lightGoods.2 (I.isLightGood_iff_not_isHeavyGood.2 hg)
      rw [← hunion, Finset.mem_biUnion] at hgl
      obtain ⟨i, _, hgi⟩ := hgl
      exact ⟨i, Finset.mem_union_right _ hgi⟩
  have hA_hr : I.IsHeavyRespecting A := by
    refine ⟨hA_comp, fun i g hgi hhg => ?_⟩
    rcases Finset.mem_union.1 hgi with hH | hL
    · obtain ⟨hg', hEq⟩ := HeavyAlloc.mem_toPartialBundle.1 hH
      exact hEq ▸ D.heavy_mem ⟨g, hg'⟩
    · exact absurd hhg (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 (hf_sub i hL)))
  have hA_hdeg (i : Fin n) : I.hdeg A i = D.hdeg i := by
    rw [← D.hdeg_toPartialBundle i, HalfIntInstance.hdeg_eq_card, HalfIntInstance.hdeg_eq_card]
    congr 1
    ext g
    simp only [A, Finset.mem_inter, Finset.mem_union, HalfIntInstance.mem_heavyGoods]
    refine ⟨fun ⟨hg, hh⟩ => ⟨hg.resolve_right (fun hfi => ?_), hh⟩, fun ⟨hg, hh⟩ => ⟨Or.inl hg, hh⟩⟩
    exact (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 (hf_sub i hfi))) hh
  have hA_ldeg (i : Fin n) : I.ldeg A i = c i := by
    rw [← hcard i, HalfIntInstance.ldeg_eq_card]
    congr 1
    ext g
    simp only [A, Finset.mem_inter, Finset.mem_union, HalfIntInstance.mem_lightGoods]
    refine ⟨fun ⟨hg, hl⟩ => hg.resolve_left (fun hD => ?_),
      fun hfi => ⟨Or.inr hfi, I.mem_lightGoods.1 (hf_sub i hfi)⟩⟩
    exact (I.isLightGood_iff_not_isHeavyGood.1 hl) (HeavyAlloc.mem_toPartialBundle.1 hD).1
  refine ⟨A, hA_hr, fun g => Finset.mem_union_left _ (HeavyAlloc.mem_toPartialBundle.2 ⟨g.2, rfl⟩),
    hA_hdeg, hA_ldeg, fun i => by rw [HalfIntInstance.doubledVal_eq_mul_add, hA_hdeg, hA_ldeg]⟩

/-- **Lemma `global accounting` (`main.tex:842`)**: Given target rational values `t i` summing to
the total value `S` of all goods, and a heavy allocation `D` such that `t i - |D_i| s` is a
nonnegative integer for every agent `i`, the light goods can be added to `D` to form a complete
heavy-respecting allocation attaining every target value `t i`. -/
theorem lemma_global_accounting (D : HeavyAlloc I) (t : Fin n → ℚ)
    (hsum : ∑ i : Fin n, t i =
      (I.heavyGoods.card : ℚ) * I.heavyVal + (I.lightGoods.card : ℚ))
    (hfeas : ∀ i : Fin n, ∃ c : ℕ, t i = (D.hdeg i : ℚ) * I.heavyVal + (c : ℚ)) :
    ∃ A : BundleAllocation n m,
      I.IsHeavyRespecting A ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g }, g.1 ∈ A.bundle (D.owner g)) ∧
      (∀ i : Fin n, I.toAdditiveValuation.bundleVal i (A.bundle i) = t i) := by
  classical
  let c : Fin n → ℕ := fun i => Classical.choose (hfeas i)
  have hc (i : Fin n) : t i = (D.hdeg i : ℚ) * I.heavyVal + (c i : ℚ) :=
    Classical.choose_spec (hfeas i)
  have hsum_c : ∑ i : Fin n, c i = I.lightGoods.card := by
    have hq : ((∑ i : Fin n, c i : ℕ) : ℚ) = (I.lightGoods.card : ℚ) := by
      have h1 : ∑ i : Fin n, t i =
          (∑ i : Fin n, (D.hdeg i : ℚ)) * I.heavyVal + ∑ i : Fin n, (c i : ℚ) := by
        simp only [hc, Finset.sum_add_distrib, Finset.sum_mul]
      have h2 : ∑ i : Fin n, (D.hdeg i : ℚ) = (I.heavyGoods.card : ℚ) := by
        exact_mod_cast D.sum_hdeg
      rw [h2, ← Nat.cast_sum] at h1
      linarith
    exact_mod_cast hq
  obtain ⟨A, hA, hheavy, hhdeg, hldeg, hdv⟩ := recombine_heavy_light D c hsum_c
  refine ⟨A, hA, hheavy, fun i => ?_⟩
  rw [I.bundleVal_eq_doubledVal_div_two hA i, hdv i, hc i]
  have h2s := I.two_mul_heavyVal
  push_cast
  linear_combination -(D.hdeg i : ℚ) * h2s / 2

/-- Doubled-value version of `lemma_global_accounting` restricted to any subset `S` of agents,
keeping all bundles outside `S` unchanged. -/
theorem recombine_on_subset {A : BundleAllocation n m} (hA : I.IsHeavyRespecting A)
    {S : Finset (Fin n)} (D : HeavyAlloc I)
    (hagree_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HeavyAlloc.ofBundle A hA).owner g ∉ S → D.owner g = (HeavyAlloc.ofBundle A hA).owner g)
    (hagree_in : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HeavyAlloc.ofBundle A hA).owner g ∈ S → D.owner g ∈ S)
    (t : Fin n → ℕ)
    (hsum : ∑ i ∈ S, t i = ∑ i ∈ S, I.doubledVal A i)
    (hfeas : ∀ i ∈ S, I.heavyDoubled * D.hdeg i ≤ t i ∧
      (t i - I.heavyDoubled * D.hdeg i) % 2 = 0) :
    ∃ B : BundleAllocation n m,
      I.IsHeavyRespecting B ∧
      (∀ i ∉ S, B.bundle i = A.bundle i) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g }, g.1 ∈ B.bundle (D.owner g)) ∧
      (∀ i : Fin n, I.hdeg B i = D.hdeg i) ∧
      (∀ i ∈ S, I.doubledVal B i = t i) := by
  let c : Fin n → ℕ := fun i =>
    if i ∈ S then (t i - I.heavyDoubled * D.hdeg i) / 2 else I.ldeg A i
  -- Sum of heavy degrees on `S` is identical in `D` and `A`.
  have hsum_hdeg_S : ∑ i ∈ S, D.hdeg i = ∑ i ∈ S, I.hdeg A i := by
    have hA_eq : ∑ i ∈ S, I.hdeg A i = ∑ i ∈ S, (HeavyAlloc.ofBundle A hA).hdeg i :=
      Finset.sum_congr rfl fun i _ => (HeavyAlloc.ofBundle_hdeg hA i).symm
    rw [hA_eq]
    have hcard (K : HeavyAlloc I) :
        ∑ i ∈ S, K.hdeg i = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          K.owner g ∈ S).card := by
      simp only [HeavyAlloc.hdeg_eq_card]
      rw [← Finset.card_biUnion]
      · congr 1; ext g
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hg => ⟨K.owner g, hg, rfl⟩⟩
      · intro i _ j _ hij
        refine Finset.disjoint_left.2 fun g hi hj => hij ?_
        exact ((Finset.mem_filter.1 hi).2).symm.trans (Finset.mem_filter.1 hj).2
    rw [hcard D, hcard (HeavyAlloc.ofBundle A hA)]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hD => ?_, hagree_in g⟩
    by_contra hnot
    exact hnot (hagree_out g hnot ▸ hD)
  -- Partition the light goods owned by `S` in `A` according to `c` on `S`.
  let lightsS : Finset (Fin m) := S.biUnion fun i => A.bundle i ∩ I.lightGoods
  have hlightsS_card : lightsS.card = ∑ i ∈ S, I.ldeg A i := by
    rw [Finset.card_biUnion]
    · rfl
    · intro i _ j _ hij
      exact (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_cS : ∑ i ∈ S, c i = lightsS.card := by
    rw [hlightsS_card]
    have h2 : 2 * ∑ i ∈ S, c i = 2 * ∑ i ∈ S, I.ldeg A i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hL : ∑ i ∈ S, 2 * c i = ∑ i ∈ S, (t i - I.heavyDoubled * D.hdeg i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [c, hi, ↓reduceIte]
        have hmod := (hfeas i hi).2
        omega
      have hadd : ∑ i ∈ S, (t i - I.heavyDoubled * D.hdeg i) +
          ∑ i ∈ S, I.heavyDoubled * D.hdeg i = ∑ i ∈ S, t i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hfeas i hi).1
      have hA_sum : ∑ i ∈ S, I.doubledVal A i =
          I.heavyDoubled * ∑ i ∈ S, I.hdeg A i + ∑ i ∈ S, 2 * I.ldeg A i := by
        simp only [HalfIntInstance.doubledVal_eq_mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hL]
      rw [← Finset.mul_sum] at hadd
      rw [hsum_hdeg_S] at hadd
      omega
    omega
  -- Partition `lightsS` among agents in `S` via `exists_partition_of_sum_card` on `Fin n`
  -- with counts `0` outside `S`.
  let cS : Fin n → ℕ := fun i => if i ∈ S then c i else 0
  have hsum_cS_univ : ∑ i : Fin n, cS i = lightsS.card := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [cS, hi])]
    simpa [cS] using hsum_cS
  obtain ⟨f, hdisj_f, hunion_f, hcard_f⟩ := exists_partition_of_sum_card lightsS cS hsum_cS_univ
  have hf_sub (i : Fin n) : f i ⊆ lightsS := fun g hg =>
    hunion_f ▸ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩
  have hf_light (i : Fin n) : f i ⊆ I.lightGoods := fun g hg => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (hf_sub i hg)
    exact (Finset.mem_inter.1 hj).2
  have hD_out (i : Fin n) (hi : i ∉ S) :
      D.toPartialBundle.bundle i = A.bundle i ∩ I.heavyGoods := by
    ext g
    simp only [HeavyAlloc.mem_toPartialBundle, Finset.mem_inter, HalfIntInstance.mem_heavyGoods]
    constructor
    · rintro ⟨hg, hEq⟩
      refine ⟨?_, hg⟩
      have hnotS : (HeavyAlloc.ofBundle A hA).owner ⟨g, hg⟩ ∉ S := fun hin =>
        hi (hEq ▸ hagree_in ⟨g, hg⟩ hin)
      have hEq2 := hagree_out ⟨g, hg⟩ hnotS
      exact (HeavyAlloc.ofBundle_owner_eq_iff hA ⟨g, hg⟩ i).1 (hEq2.symm.trans hEq)
    · rintro ⟨hgi, hg⟩
      refine ⟨hg, ?_⟩
      have hown : (HeavyAlloc.ofBundle A hA).owner ⟨g, hg⟩ = i :=
        (HeavyAlloc.ofBundle_owner_eq_iff hA ⟨g, hg⟩ i).2 hgi
      rw [hagree_out ⟨g, hg⟩ (hown.symm ▸ hi), hown]
  let B : BundleAllocation n m :=
    { bundle := fun i => if i ∈ S then D.toPartialBundle.bundle i ∪ f i else A.bundle i
      pairwiseDisjoint := fun i j hij => by
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp only [hi, hj, ↓reduceIte]
          refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
            ⟨D.toPartialBundle.pairwiseDisjoint hij, ?_⟩, Finset.disjoint_union_right.2
            ⟨?_, hdisj_f hij⟩⟩
          · exact Finset.disjoint_left.2 fun g hg1 hg2 =>
              (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 (hf_light j hg2)))
                (HeavyAlloc.mem_toPartialBundle.1 hg1).1
          · exact Finset.disjoint_left.2 fun g hg1 hg2 =>
              (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 (hf_light i hg1)))
                (HeavyAlloc.mem_toPartialBundle.1 hg2).1
        · simp only [hi, hj, ↓reduceIte]
          refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
          · refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
            obtain ⟨hh, hEq⟩ := HeavyAlloc.mem_toPartialBundle.1 hg1
            have hmem : g ∈ D.toPartialBundle.bundle j :=
              (hD_out j hj).symm ▸ Finset.mem_inter.2 ⟨hg2, I.mem_heavyGoods.2 hh⟩
            exact Finset.disjoint_left.1 (D.toPartialBundle.pairwiseDisjoint hij) hg1 hmem
          · refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
            obtain ⟨k, hkS, hgk⟩ := Finset.mem_biUnion.1 (hf_sub i hg1)
            exact hj ((A.eq_of_mem_bundle (Finset.mem_inter.1 hgk).1 hg2) ▸ hkS)
        · simp only [hi, hj, ↓reduceIte]
          refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
          · refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
            obtain ⟨hh, _⟩ := HeavyAlloc.mem_toPartialBundle.1 hg2
            have hmem : g ∈ D.toPartialBundle.bundle i :=
              (hD_out i hi).symm ▸ Finset.mem_inter.2 ⟨hg1, I.mem_heavyGoods.2 hh⟩
            exact Finset.disjoint_left.1 (D.toPartialBundle.pairwiseDisjoint hij) hmem hg2
          · refine Finset.disjoint_left.2 fun g hg1 hg2 => ?_
            obtain ⟨k, hkS, hgk⟩ := Finset.mem_biUnion.1 (hf_sub j hg2)
            exact hi ((A.eq_of_mem_bundle (Finset.mem_inter.1 hgk).1 hg1) ▸ hkS)
        · simp only [hi, hj, ↓reduceIte]
          exact A.pairwiseDisjoint hij }
  have hB_heavy (g : { g : Fin m // I.IsHeavyGood g }) : g.1 ∈ B.bundle (D.owner g) := by
    dsimp only [B]
    split_ifs with hmem
    · exact Finset.mem_union_left _ (HeavyAlloc.mem_toPartialBundle.2 ⟨g.2, rfl⟩)
    · have hD : g.1 ∈ D.toPartialBundle.bundle (D.owner g) :=
        HeavyAlloc.mem_toPartialBundle.2 ⟨g.2, rfl⟩
      rw [hD_out (D.owner g) hmem] at hD
      exact (Finset.mem_inter.1 hD).1
  have hB_comp : B.IsComplete := by
    intro g
    by_cases hg : I.IsHeavyGood g
    · exact ⟨D.owner ⟨g, hg⟩, hB_heavy ⟨g, hg⟩⟩
    · have hgl : I.IsLightGood g := I.isLightGood_iff_not_isHeavyGood.2 hg
      obtain ⟨i, hgi⟩ := hA.1 g
      by_cases hi : i ∈ S
      · have hg_ls : g ∈ lightsS := Finset.mem_biUnion.2
          ⟨i, hi, Finset.mem_inter.2 ⟨hgi, I.mem_lightGoods.2 hgl⟩⟩
        rw [← hunion_f, Finset.mem_biUnion] at hg_ls
        obtain ⟨j, _, hgj⟩ := hg_ls
        have hjS : j ∈ S := by
          by_contra hnot
          have hcard0 : (f j).card = 0 := by rw [hcard_f j]; simp [cS, hnot]
          exact Finset.notMem_empty g ((Finset.card_eq_zero.1 hcard0) ▸ hgj)
        exact ⟨j, by dsimp only [B]; simp [hjS, hgj]⟩
      · exact ⟨i, by dsimp only [B]; simp [hi, hgi]⟩
  have hB_hr : I.IsHeavyRespecting B := by
    refine ⟨hB_comp, fun i g hgi hhg => ?_⟩
    have hEq := B.eq_of_mem_bundle hgi (hB_heavy ⟨g, hhg⟩)
    exact hEq ▸ D.heavy_mem ⟨g, hhg⟩
  have hB_hdeg (i : Fin n) : I.hdeg B i = D.hdeg i := by
    rw [← D.hdeg_toPartialBundle i, HalfIntInstance.hdeg_eq_card, HalfIntInstance.hdeg_eq_card]
    congr 1; ext g
    dsimp only [B]
    split_ifs with hi
    · simp only [Finset.mem_inter, Finset.mem_union, HalfIntInstance.mem_heavyGoods]
      refine ⟨fun ⟨hg, hh⟩ => ⟨hg.resolve_right (fun hfi => ?_), hh⟩,
        fun ⟨hg, hh⟩ => ⟨Or.inl hg, hh⟩⟩
      exact (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 (hf_light i hfi))) hh
    · rw [hD_out i hi]
      simp only [Finset.mem_inter, HalfIntInstance.mem_heavyGoods]
      exact ⟨fun h => ⟨h, h.2⟩, fun h => h.1⟩
  have hB_ldeg_in {i : Fin n} (hi : i ∈ S) : I.ldeg B i = c i := by
    have hcard_i : (f i).card = c i := by rw [hcard_f i]; simp [cS, hi]
    rw [← hcard_i, HalfIntInstance.ldeg_eq_card]
    congr 1; ext g
    simp only [B, hi, ↓reduceIte, Finset.mem_inter, Finset.mem_union,
      HalfIntInstance.mem_lightGoods]
    refine ⟨fun ⟨hg, hl⟩ => hg.resolve_left (fun hD => ?_),
      fun hfi => ⟨Or.inr hfi, I.mem_lightGoods.1 (hf_light i hfi)⟩⟩
    exact (I.isLightGood_iff_not_isHeavyGood.1 hl) (HeavyAlloc.mem_toPartialBundle.1 hD).1
  refine ⟨B, hB_hr, fun i hi => by simp [B, hi], hB_heavy, hB_hdeg, fun i hi => ?_⟩
  rw [HalfIntInstance.doubledVal_eq_mul_add, hB_hdeg i, hB_ldeg_in hi]
  simp only [c, hi, ↓reduceIte]
  have hle := (hfeas i hi).1
  have hmod := (hfeas i hi).2
  omega

end GlobalAccounting

/-! ### 2. Symmetric-difference alternating paths and cycles in `H₁ ⊕ H₂` -/

section SymDiffPaths

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- Directed edge `u → v` in `H₁ ⊕ H₂`: there is a heavy good assigned to `u` in `H₁` and to
`v ≠ u` in `H₂`. -/
@[expose] def SymDiffEdge (H₁ H₂ : HeavyAlloc I) (u v : Fin n) : Prop :=
  ∃ g : { g : Fin m // I.IsHeavyGood g }, H₁.owner g = u ∧ H₂.owner g = v ∧ u ≠ v

private def IsSymDiffChain (H₁ H₂ : HeavyAlloc I) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => SymDiffEdge H₁ H₂ u v ∧ IsSymDiffChain H₁ H₂ (v :: rest)

private theorem exists_nodup_symDiff_chain (H₁ H₂ : HeavyAlloc I) {u v : Fin n}
    (hreach : Relation.ReflTransGen (SymDiffEdge H₁ H₂) u v) :
    ∃ p : List (Fin n), p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      IsSymDiffChain H₁ H₂ p := by
  have hex : ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧
      IsSymDiffChain H₁ H₂ p := by
    induction hreach with
    | refl => exact ⟨[u], rfl, rfl, trivial⟩
    | @tail w v _ hedge ih =>
      obtain ⟨p, hhead, hlast, hchain⟩ := ih
      have hp_ne : p ≠ [] := by intro h; simp [h] at hhead
      refine ⟨p ++ [v], ?_, by simp, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hp_ne]; exact hhead
      · clear hhead
        induction p with
        | nil => exact absurd rfl hp_ne
        | cons a l ihl =>
          cases l with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast; exact ⟨hedge, trivial⟩
          | cons b rest =>
            simp only [List.cons_append]
            refine ⟨hchain.1, ihl ?_ hchain.2 (List.cons_ne_nil b rest)⟩
            simpa using hlast
  classical
  let P (k : ℕ) : Prop := ∃ p : List (Fin n), p.length = k ∧
    p.head? = some u ∧ p.getLast? = some v ∧ IsSymDiffChain H₁ H₂ p
  have hP : ∃ k, P k := let ⟨p, h1, h2, h3⟩ := hex; ⟨p.length, p, rfl, h1, h2, h3⟩
  obtain ⟨p, hplen, hhead, hlast, hchain⟩ := Nat.find_spec hP
  have hmin : ∀ q : List (Fin n), q.head? = some u → q.getLast? = some v →
      IsSymDiffChain H₁ H₂ q → p.length ≤ q.length := fun q h1 h2 h3 =>
    hplen ▸ Nat.find_min' hP ⟨q, rfl, h1, h2, h3⟩
  refine ⟨p, ?_, hhead, hlast, hchain⟩
  have hchain_append : ∀ {l₁ l₂ : List (Fin n)} {x : Fin n},
      IsSymDiffChain H₁ H₂ (l₁ ++ x :: l₂) →
      IsSymDiffChain H₁ H₂ (l₁ ++ [x]) ∧ IsSymDiffChain H₁ H₂ (x :: l₂) := by
    intro l₁ l₂ x h
    induction l₁ with
    | nil => exact ⟨trivial, h⟩
    | cons a t ih =>
      cases t with
      | nil => exact ⟨⟨h.1, trivial⟩, h.2⟩
      | cons b s =>
        have hrec := ih h.2
        exact ⟨⟨h.1, hrec.1⟩, hrec.2⟩
  have hchain_join : ∀ {l₁ l₂ : List (Fin n)} {x : Fin n},
      IsSymDiffChain H₁ H₂ (l₁ ++ [x]) → IsSymDiffChain H₁ H₂ (x :: l₂) →
      IsSymDiffChain H₁ H₂ (l₁ ++ x :: l₂) := by
    intro l₁ l₂ x h₁ h₂
    induction l₁ with
    | nil => exact h₂
    | cons a t ih =>
      cases t with
      | nil => exact ⟨h₁.1, h₂⟩
      | cons b s => exact ⟨h₁.1, ih h₁.2⟩
  by_contra hnot
  rw [List.nodup_iff_injective_getElem, Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  set x := p[i]
  have hp1 : p = p.take i ++ x :: p.drop (i + 1) := by
    have hsplit := List.take_append_drop i p
    rw [List.drop_eq_getElem_cons i.2] at hsplit
    exact hsplit.symm
  have hp2 : p = p.take j ++ x :: p.drop (j + 1) := by
    have hsplit := List.take_append_drop j p
    have hdrop : p.drop j = x :: p.drop (j + 1) := by
      have hx : x = p[j] := hij
      rw [hx]; exact List.drop_eq_getElem_cons j.2
    rw [hdrop] at hsplit; exact hsplit.symm
  let q := p.take i ++ x :: p.drop (j + 1)
  have hq_chain : IsSymDiffChain H₁ H₂ q :=
    hchain_join (hchain_append (hp1 ▸ hchain)).1 (hchain_append (hp2 ▸ hchain)).2
  have hq_head : q.head? = some u := by
    cases hi0 : i.val with
    | zero =>
      have h0 : p[0]'(by omega) = x := by simp [x, hi0]
      have hp0 : p.head? = some (p[0]'(by omega)) := List.head?_eq_getElem? ▸ by
        simp [List.getElem?_eq_getElem (by omega : 0 < p.length)]
      simpa [q, hi0, ← h0, ← hp0] using hhead
    | succ k =>
      have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) i.2)
      have hne_take : p.take i ≠ [] := by simp [List.take_eq_nil_iff, hi0, hp_ne]
      rw [List.head?_append_of_ne_nil _ hne_take]
      have h1 : (p.take i ++ x :: p.drop (i + 1)).head? = (p.take i).head? :=
        List.head?_append_of_ne_nil _ hne_take
      rw [← h1, ← hp1]; exact hhead
  have hq_last : q.getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    have h2 : (p.take j ++ x :: p.drop (j + 1)).getLast? = (x :: p.drop (j + 1)).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rw [← h2, ← hp2]; exact hlast
  have hq_len : q.length < p.length := by
    simp only [q, List.length_append, List.length_cons, List.length_take, List.length_drop]
    have := i.2; have := j.2; have : i.val < j.val := hlt; omega
  exact not_lt_of_ge (hmin q hq_head hq_last hq_chain) hq_len

private theorem augment_nodup_symDiff_chain :
    ∀ (p : List (Fin n)) (H₁ H₂ : HeavyAlloc I) (u v : Fin n),
      p.Nodup → p.head? = some u → p.getLast? = some v →
      IsSymDiffChain H₁ H₂ p → u ≠ v →
      ∃ H₁' : HeavyAlloc I,
        H₁'.hdeg u + 1 = H₁.hdeg u ∧
        H₁'.hdeg v = H₁.hdeg v + 1 ∧
        (∀ k : Fin n, k ≠ u → k ≠ v → H₁'.hdeg k = H₁.hdeg k) ∧
        H₁'.dist H₂ < H₁.dist H₂ ∧
        (∀ g : { g : Fin m // I.IsHeavyGood g },
          H₁'.owner g = H₁.owner g ∨ H₁'.owner g = H₂.owner g) ∧
        (∀ g : { g : Fin m // I.IsHeavyGood g },
          H₁.owner g ∉ p → H₁'.owner g = H₁.owner g)
  | [], _, _, _, _, _, hhead, _, _, _ => by simp at hhead
  | [a], _, _, u, v, _, hhead, hlast, _, huv => by
    simp only [List.head?_singleton, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd (hhead.symm.trans hlast) huv
  | a :: b :: rest, H₁, H₂, u, v, hnodup, hhead, hlast, hchain, huv => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨ha_not, hnodup_tail⟩ := List.nodup_cons.1 hnodup
    obtain ⟨⟨g, hga, hgb, hab⟩, hchain_tail⟩ := hchain
    have hpos_a : 0 < H₁.hdeg a :=
      Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hga⟩⟩
    have hdist_step (K : HeavyAlloc I) (hKg : K.owner g = a) :
        (K.reassign g b (hgb ▸ H₂.heavy_mem g)).dist H₂ + 1 = K.dist H₂ := by
      set K' := K.reassign g b (hgb ▸ H₂.heavy_mem g)
      have hg_in : g ∈ Finset.univ.filter fun x => K.owner x ≠ H₂.owner x :=
        Finset.mem_filter.2 ⟨Finset.mem_univ g, by rw [hKg, hgb]; exact hab⟩
      have hset : Finset.univ.filter (fun x => K'.owner x ≠ H₂.owner x) =
          (Finset.univ.filter fun x => K.owner x ≠ H₂.owner x).erase g := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [K', HeavyAlloc.reassign_owner]
        split_ifs with hx
        · subst hx; simp [hgb]
        · exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
      rw [HeavyAlloc.dist_eq_card, HeavyAlloc.dist_eq_card, hset, Finset.card_erase_of_mem hg_in]
      have := Finset.card_pos.2 ⟨g, hg_in⟩
      omega
    cases rest with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hspec := H₁.hdeg_reassign_of_ne g b (hgb ▸ H₂.heavy_mem g) (hga ▸ hab.symm)
      rw [hga] at hspec
      have hdist := hdist_step H₁ hga
      refine ⟨H₁.reassign g b (hgb ▸ H₂.heavy_mem g), by omega, hspec.2.1, hspec.2.2,
        by omega, fun x => ?_, fun x hx => ?_⟩
      · simp only [HeavyAlloc.reassign_owner]
        split_ifs with hx
        · subst hx; exact Or.inr hgb.symm
        · exact Or.inl rfl
      · have hxg : x ≠ g := fun h => hx (h ▸ hga ▸ List.mem_cons_self)
        simp [HeavyAlloc.reassign_owner, hxg]
    | cons c tail =>
      have hlast_tail : (b :: c :: tail).getLast? = some v := by simpa using hlast
      have hbv : b ≠ v := fun hbv =>
        (List.nodup_cons.1 hnodup_tail).1 (hbv ▸ List.mem_of_getLast? (by simpa using hlast_tail))
      obtain ⟨K, hKb, hKv, hKother, hKdist, hKor, hKkeep⟩ :=
        augment_nodup_symDiff_chain (b :: c :: tail) H₁ H₂ b v hnodup_tail rfl hlast_tail
          hchain_tail hbv
      have hKg : K.owner g = a := by rw [hKkeep g (hga ▸ ha_not), hga]
      have hKa : K.hdeg a = H₁.hdeg a := hKother a hab huv
      have hspec := K.hdeg_reassign_of_ne g b (hgb ▸ H₂.heavy_mem g) (hKg ▸ hab.symm)
      rw [hKg] at hspec
      have hdist := hdist_step K hKg
      refine ⟨K.reassign g b (hgb ▸ H₂.heavy_mem g), by omega, ?_, ?_, by omega, fun x => ?_,
        fun x hx => ?_⟩
      · rw [hspec.2.2 v huv.symm hbv.symm, hKv]
      · intro k hka hkv
        by_cases hkb : k = b
        · subst hkb; omega
        · rw [hspec.2.2 k hka hkb, hKother k hkb hkv]
      · simp only [HeavyAlloc.reassign_owner]
        split_ifs with hx
        · subst hx; exact Or.inr hgb.symm
        · exact hKor x
      · have hxg : x ≠ g := fun h => hx (h ▸ hga ▸ List.mem_cons_self)
        have hx_tail : H₁.owner x ∉ b :: c :: tail := fun hm => hx (List.mem_cons_of_mem a hm)
        simp only [HeavyAlloc.reassign_owner, hxg, ↓reduceIte, hKkeep x hx_tail]

/-- **Alternating-path augmentation in `H₁ ⊕ H₂`**: if `H₂.hdeg i < H₁.hdeg i`, there exists an
agent `j` with `H₁.hdeg j < H₂.hdeg j` and a heavy allocation `H₁'` strictly closer to `H₂`
obtained by shifting heavy goods along a simple alternating path from `i` to `j` in `H₁ ⊕ H₂`. -/
theorem exists_symDiff_path_of_gt (H₁ H₂ : HeavyAlloc I) {i : Fin n}
    (hi : H₂.hdeg i < H₁.hdeg i) :
    ∃ (j : Fin n) (H₁' : HeavyAlloc I),
      H₁.hdeg j < H₂.hdeg j ∧
      H₁'.hdeg i + 1 = H₁.hdeg i ∧
      H₁'.hdeg j = H₁.hdeg j + 1 ∧
      (∀ k : Fin n, k ≠ i → k ≠ j → H₁'.hdeg k = H₁.hdeg k) ∧
      H₁'.dist H₂ < H₁.dist H₂ ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        H₁'.owner g = H₁.owner g ∨ H₁'.owner g = H₂.owner g) := by
  classical
  let R : Finset (Fin n) := Finset.univ.filter fun v =>
    Relation.ReflTransGen (SymDiffEdge H₁ H₂) i v
  have hiR : i ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩
  have hsum_le : ∑ v ∈ R, H₁.hdeg v ≤ ∑ v ∈ R, H₂.hdeg v := by
    have hcard (K : HeavyAlloc I) :
        ∑ v ∈ R, K.hdeg v = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
          K.owner g ∈ R).card := by
      simp only [HeavyAlloc.hdeg_eq_card]
      rw [← Finset.card_biUnion]
      · congr 1; ext g
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hEq⟩ => hEq ▸ hv, fun hg => ⟨K.owner g, hg, rfl⟩⟩
      · intro a _ b _ hab
        refine Finset.disjoint_left.2 fun g ha hb => hab ?_
        exact ((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2
    rw [hcard H₁, hcard H₂]
    refine Finset.card_le_card fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    by_cases hEq : H₁.owner g = H₂.owner g
    · exact hEq ▸ hg
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hg).2.tail ⟨g, rfl, rfl, hEq⟩⟩
  have hex_j : ∃ j ∈ R, H₁.hdeg j < H₂.hdeg j := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v ∈ R, H₂.hdeg v < ∑ v ∈ R, H₁.hdeg v :=
      Finset.sum_lt_sum (fun v hv => hall v hv) ⟨i, hiR, hi⟩
    omega
  obtain ⟨j, hjR, hj_lt⟩ := hex_j
  have hreach : Relation.ReflTransGen (SymDiffEdge H₁ H₂) i j := (Finset.mem_filter.1 hjR).2
  have hij : i ≠ j := by intro h; subst h; omega
  obtain ⟨p, hnd, hhead, hlast, hchain⟩ := exists_nodup_symDiff_chain H₁ H₂ hreach
  obtain ⟨H₁', h1, h2, h3, hdist, hor, _⟩ :=
    augment_nodup_symDiff_chain p H₁ H₂ i j hnd hhead hlast hchain hij
  exact ⟨j, H₁', hj_lt, h1, h2, h3, hdist, hor⟩

/-- **Alternating-cycle elimination in `H₁ ⊕ H₂`**: if `H₁` and `H₂` agree in heavy degree on every
agent of a subset `S`, every heavy good owned by `S` in `H₁` is also owned by `S` in `H₂`, and
they disagree on at least one heavy good owned by `S` in `H₁`, then there is a heavy allocation
`H₁'` with the EXACT SAME heavy degree at EVERY agent and strictly smaller `dist` to `H₂`. -/
theorem exists_symDiff_cycle_elim (H₁ H₂ : HeavyAlloc I) {S : Finset (Fin n)}
    (hdeg_eq : ∀ v ∈ S, H₁.hdeg v = H₂.hdeg v)
    (hclosed : ∀ g : { g : Fin m // I.IsHeavyGood g }, H₁.owner g ∈ S → H₂.owner g ∈ S)
    (hdiff : ∃ g : { g : Fin m // I.IsHeavyGood g }, H₁.owner g ∈ S ∧ H₁.owner g ≠ H₂.owner g) :
    ∃ H₁' : HeavyAlloc I,
      (∀ v : Fin n, H₁'.hdeg v = H₁.hdeg v) ∧
      H₁'.dist H₂ < H₁.dist H₂ := by
  classical
  -- Every vertex in `S` with an incoming `SymDiffEdge` also has an outgoing `SymDiffEdge`.
  have hstep : ∀ v ∈ S, (∃ g : { g : Fin m // I.IsHeavyGood g }, H₁.owner g ∈ S ∧
      H₂.owner g = v ∧ H₁.owner g ≠ v) →
      ∃ w ∈ S, SymDiffEdge H₁ H₂ v w := by
    intro v hvS ⟨g₀, _, hg₀2, hg₀ne⟩
    -- Since `H₁.hdeg v = H₂.hdeg v`, `v` cannot have all its `H₁`-goods owned by `v` in `H₂`.
    have hnot_sub : ¬ (Finset.univ.filter (fun g => H₁.owner g = v) ⊆
        Finset.univ.filter (fun g => H₂.owner g = v)) := by
      intro hsub
      have hcard_eq : (Finset.univ.filter fun g => H₁.owner g = v).card =
          (Finset.univ.filter fun g => H₂.owner g = v).card := hdeg_eq v hvS
      have heq_set := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hg₀_mem : g₀ ∈ Finset.univ.filter fun g => H₂.owner g = v :=
        Finset.mem_filter.2 ⟨Finset.mem_univ g₀, hg₀2⟩
      rw [← heq_set, Finset.mem_filter] at hg₀_mem
      exact hg₀ne hg₀_mem.2
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨g₁, hg₁1, hg₁2⟩ := hnot_sub
    have h1 : H₁.owner g₁ = v := (Finset.mem_filter.1 hg₁1).2
    have h2 : H₂.owner g₁ ≠ v := by simpa [Finset.mem_filter] using hg₁2
    exact ⟨H₂.owner g₁, hclosed g₁ (h1.symm ▸ hvS), g₁, h1, rfl, h2.symm⟩
  -- Build an infinite walk in `S` starting from `g₀` and find the first repeated vertex.
  obtain ⟨g₀, hg₀S, hg₀ne⟩ := hdiff
  have hnext (v : Fin n) : ∃ w : Fin n,
      (v ∈ S ∧ ∃ g, H₁.owner g ∈ S ∧ H₂.owner g = v ∧ H₁.owner g ≠ v) →
        w ∈ S ∧ SymDiffEdge H₁ H₂ v w := by
    by_cases h : v ∈ S ∧ ∃ g, H₁.owner g ∈ S ∧ H₂.owner g = v ∧ H₁.owner g ≠ v
    · obtain ⟨w, hwS, hwE⟩ := hstep v h.1 h.2
      exact ⟨w, fun _ => ⟨hwS, hwE⟩⟩
    · exact ⟨v, fun hc => absurd hc h⟩
  let stepFn (v : Fin n) : Fin n := Classical.choose (hnext v)
  let seq : ℕ → Fin n := Nat.rec (H₂.owner g₀) fun _ cur => stepFn cur
  have hseq_prop : ∀ t : ℕ, seq t ∈ S ∧
      (∃ g, H₁.owner g ∈ S ∧ H₂.owner g = seq t ∧ H₁.owner g ≠ seq t) ∧
      SymDiffEdge H₁ H₂ (seq t) (seq (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have h0S : seq 0 ∈ S := hclosed g₀ hg₀S
      have h0in : ∃ g, H₁.owner g ∈ S ∧ H₂.owner g = seq 0 ∧ H₁.owner g ≠ seq 0 :=
        ⟨g₀, hg₀S, rfl, hg₀ne⟩
      have h1 := Classical.choose_spec (hnext (seq 0)) ⟨h0S, h0in⟩
      exact ⟨h0S, h0in, h1.2⟩
    | succ t ih =>
      obtain ⟨htS, _, hte⟩ := ih
      obtain ⟨g, hg1, hg2, hgne⟩ := hte
      have hnextS : seq (t + 1) ∈ S := hg2 ▸ hclosed g (hg1.symm ▸ htS)
      have hnextIn : ∃ g', H₁.owner g' ∈ S ∧ H₂.owner g' = seq (t + 1) ∧
          H₁.owner g' ≠ seq (t + 1) :=
        ⟨g, hg1.symm ▸ htS, hg2, hg1.symm ▸ hgne⟩
      have h1 := Classical.choose_spec (hnext (seq (t + 1))) ⟨hnextS, hnextIn⟩
      exact ⟨hnextS, hnextIn, h1.2⟩
  -- By Pigeonhole on `Fin n`, `seq` repeats within `n + 1` steps, yielding a `SymDiffEdge` cycle!
  have hrep : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    have hnotinj : ¬ Function.Injective (fun t : Fin (n + 1) => seq t.val) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab, hne⟩ := hnotinj
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a.val, b.val, hlt, hab⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨b.val, a.val, hgt, hab.symm⟩
  obtain ⟨a, b, hab, hseq_eq⟩ := hrep
  -- From `seq (a + 1)` to `seq b = seq a`, there is a `SymDiffEdge` path!
  have hreach_back : Relation.ReflTransGen (SymDiffEdge H₁ H₂) (seq (a + 1)) (seq a) := by
    rw [hseq_eq]
    have haux : ∀ k : ℕ,
        Relation.ReflTransGen (SymDiffEdge H₁ H₂) (seq (a + 1)) (seq (a + 1 + k)) := by
      intro k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih => exact ih.tail (hseq_prop (a + 1 + k)).2.2
    have hk : a + 1 + (b - (a + 1)) = b := by omega
    simpa [hk] using haux (b - (a + 1))
  obtain ⟨g₁, hg₁a, hg₁b, hab_ne⟩ := (hseq_prop a).2.2
  obtain ⟨p, hnd, hhead, hlast, hchain⟩ := exists_nodup_symDiff_chain H₁ H₂ hreach_back
  have hkeep_last : ∀ (q : List (Fin n)) (K₁ K₂ : HeavyAlloc I) (u v : Fin n),
      q.Nodup → q.head? = some u → q.getLast? = some v →
      IsSymDiffChain K₁ K₂ q → u ≠ v →
      ∃ K₁' : HeavyAlloc I,
        K₁'.hdeg u + 1 = K₁.hdeg u ∧
        K₁'.hdeg v = K₁.hdeg v + 1 ∧
        (∀ k : Fin n, k ≠ u → k ≠ v → K₁'.hdeg k = K₁.hdeg k) ∧
        K₁'.dist K₂ < K₁.dist K₂ ∧
        ∀ g : { g : Fin m // I.IsHeavyGood g }, K₁.owner g = v → K₁'.owner g = v := by
    intro q
    induction q with
    | nil => intro _ _ _ _ _ hh; simp at hh
    | cons x t ih =>
      intro K₁ K₂ u v hnd hh hl hc huv
      cases t with
      | nil =>
        simp only [List.head?_singleton, Option.some.injEq] at hh
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        exact absurd (hh.symm.trans hl) huv
      | cons y r =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨hx_not, hnd_t⟩ := List.nodup_cons.1 hnd
        obtain ⟨⟨g, hgx, hgy, hxy⟩, hc_t⟩ := hc
        have hpos_x : 0 < K₁.hdeg x :=
          Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hgx⟩⟩
        have hdist_step (K : HeavyAlloc I) (hKg : K.owner g = x) :
            (K.reassign g y (hgy ▸ K₂.heavy_mem g)).dist K₂ + 1 = K.dist K₂ := by
          set K' := K.reassign g y (hgy ▸ K₂.heavy_mem g)
          have hg_in : g ∈ Finset.univ.filter fun z => K.owner z ≠ K₂.owner z :=
            Finset.mem_filter.2 ⟨Finset.mem_univ g, by rw [hKg, hgy]; exact hxy⟩
          have hset : Finset.univ.filter (fun z => K'.owner z ≠ K₂.owner z) =
              (Finset.univ.filter fun z => K.owner z ≠ K₂.owner z).erase g := by
            ext z
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [K', HeavyAlloc.reassign_owner]
            split_ifs with hz
            · subst hz; simp [hgy]
            · exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
          rw [HeavyAlloc.dist_eq_card, HeavyAlloc.dist_eq_card,
            hset, Finset.card_erase_of_mem hg_in]
          have := Finset.card_pos.2 ⟨g, hg_in⟩
          omega
        cases r with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          have hspec := K₁.hdeg_reassign_of_ne g y (hgy ▸ K₂.heavy_mem g) (hgx ▸ hxy.symm)
          rw [hgx] at hspec
          have hdist := hdist_step K₁ hgx
          refine ⟨K₁.reassign g y (hgy ▸ K₂.heavy_mem g), by omega, hspec.2.1, hspec.2.2,
            by omega, fun z hz => ?_⟩
          have hzg : z ≠ g := fun h => hxy (hgx.symm.trans (h ▸ hz))
          simp [HeavyAlloc.reassign_owner, hzg, hz]
        | cons z r' =>
          have hl_t : (y :: z :: r').getLast? = some v := by simpa using hl
          have hyv : y ≠ v := fun hyv =>
            (List.nodup_cons.1 hnd_t).1 (hyv ▸ List.mem_of_getLast? (by simpa using hl_t))
          -- Reassign `g` FIRST so `K₁_new = K₁.reassign g y` STILL has the chain `y :: z :: r'`!
          set K₁_step := K₁.reassign g y (hgy ▸ K₂.heavy_mem g)
          have hchain_step : IsSymDiffChain K₁_step K₂ (y :: z :: r') := by
            have hconv : ∀ l : List (Fin n), x ∉ l →
                IsSymDiffChain K₁ K₂ l → IsSymDiffChain K₁_step K₂ l := by
              intro l
              induction l with
              | nil => intro _ _; trivial
              | cons a l' ihl =>
                intro hxl hcl
                cases l' with
                | nil => trivial
                | cons b l'' =>
                  obtain ⟨⟨g', hg'1, hg'2, hg'ne⟩, hcl'⟩ := hcl
                  have hxa : x ≠ a := fun h => hxl (h ▸ List.mem_cons_self)
                  have hg'g : g' ≠ g := fun h => hxa (hgx.symm.trans (h ▸ hg'1))
                  refine ⟨⟨g', ?_, hg'2, hg'ne⟩,
                    ihl (fun hm => hxl (List.mem_cons_of_mem a hm)) hcl'⟩
                  simp [K₁_step, HeavyAlloc.reassign_owner, hg'g, hg'1]
            exact hconv (y :: z :: r') hx_not hc_t
          obtain ⟨K₁', h1, h2, h3, hdist, hkv⟩ :=
            ih K₁_step K₂ y v hnd_t rfl hl_t hchain_step hyv
          have hspec : K₁_step.hdeg x = K₁.hdeg x - 1 ∧
              K₁_step.hdeg y = K₁.hdeg y + 1 ∧
              ∀ k : Fin n, k ≠ x → k ≠ y → K₁_step.hdeg k = K₁.hdeg k := by
            have hs := K₁.hdeg_reassign_of_ne g y (hgy ▸ K₂.heavy_mem g) (hgx ▸ hxy.symm)
            rw [hgx] at hs
            exact hs
          have hdist0 : K₁_step.dist K₂ + 1 = K₁.dist K₂ := hdist_step K₁ hgx
          refine ⟨K₁', ?_, ?_, ?_, by omega, fun w hw => ?_⟩
          · rw [h3 x hxy huv]; omega
          · rw [h2, hspec.2.2 v huv.symm hyv.symm]
          · intro k hkx hkv'
            by_cases hky : k = y
            · subst hky; omega
            · rw [h3 k hky hkv', hspec.2.2 k hkx hky]
          · have hwg : w ≠ g := fun h => huv (hgx.symm.trans (h ▸ hw))
            exact hkv w (by simp [K₁_step, HeavyAlloc.reassign_owner, hwg, hw])
  obtain ⟨K₁, hK1_b, hK1_a, hK1_other, hK1_dist, hK1_last⟩ :=
    hkeep_last p H₁ H₂ (seq (a + 1)) (seq a) hnd hhead hlast hchain hab_ne.symm
  have hg₁_K1 : K₁.owner g₁ = seq a := hK1_last g₁ hg₁a
  have hspec := K₁.hdeg_reassign_of_ne g₁ (seq (a + 1)) (hg₁b ▸ H₂.heavy_mem g₁)
    (hg₁_K1 ▸ hab_ne.symm)
  rw [hg₁_K1] at hspec
  have hdist_final : (K₁.reassign g₁ (seq (a + 1)) (hg₁b ▸ H₂.heavy_mem g₁)).dist H₂ + 1 =
      K₁.dist H₂ := by
    set K' := K₁.reassign g₁ (seq (a + 1)) (hg₁b ▸ H₂.heavy_mem g₁)
    have hg_in : g₁ ∈ Finset.univ.filter fun x => K₁.owner x ≠ H₂.owner x :=
      Finset.mem_filter.2 ⟨Finset.mem_univ g₁, by rw [hg₁_K1, hg₁b]; exact hab_ne⟩
    have hset : Finset.univ.filter (fun x => K'.owner x ≠ H₂.owner x) =
        (Finset.univ.filter fun x => K₁.owner x ≠ H₂.owner x).erase g₁ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [K', HeavyAlloc.reassign_owner]
      split_ifs with hx
      · subst hx; simp [hg₁b]
      · exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [HeavyAlloc.dist_eq_card, HeavyAlloc.dist_eq_card, hset, Finset.card_erase_of_mem hg_in]
    have := Finset.card_pos.2 ⟨g₁, hg_in⟩
    omega
  refine ⟨K₁.reassign g₁ (seq (a + 1)) (hg₁b ▸ H₂.heavy_mem g₁), ?_, by omega⟩
  intro v
  rcases eq_or_ne v (seq a) with rfl | hva
  · omega
  · rcases eq_or_ne v (seq (a + 1)) with rfl | hvb
    · omega
    · rw [hspec.2.2 v hva hvb, hK1_other v hvb hva]

end SymDiffPaths

end Papers.arxiv_2411_06924
