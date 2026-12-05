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

public import Papers.arxiv_2411_06924.MultisetBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Bundle Value Bounds and Heavy-Only `x + 1` Bundles

This module formalizes two key structural lemmas on the small-agent bundles `N_s` from Kurt
Mehlhorn, *"Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the
Half-Integer Case"* (`arXiv:2411.06924`):

* **Lemma `xo` (`main.tex:853–855`)**: `x - 1/2 ≤ x_O ≤ x + 1/2`, and every small bundle in `O`
  has value in `{x - 1/2, x, x + 1/2, x + 1}`.
* **Lemma `heavy-only x+1` (`main.tex:876–879`)**: every heavy-only bundle of value `x + 1` in `A`
  is also heavy-only of value `x + 1` in `O`; consequently, if all bundles in `A_1` are heavy-only,
  then `A` is optimal.

## Main results

* `Papers.arxiv_2411_06924.symDiff_dual_heavyAlloc`: dual symmetric-difference flip exchanging
  heavy ownership between `H₁` and `H₂`.
* `Papers.arxiv_2411_06924.lemma_xo`: Lemma `xo` (`main.tex:853–855`).
* `Papers.arxiv_2411_06924.lemma_heavy_only_x_plus_one`: Lemma `heavy-only x+1`
  (`main.tex:876–879`).
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

section SmallBundleStructure

variable {n m : ℕ} {I : HalfIntInstance n m}

private theorem sum_fin_erase_two {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℕ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj']
  omega

private theorem sum_fin_erase_three {i j u : Fin n} (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u)
    (f : Fin n → ℕ) :
    ∑ k : Fin n, f k = f i + f j + f u + ∑ k ∈ ((Finset.univ.erase i).erase j).erase u, f k := by
  have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hu' : u ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.2 ⟨hju.symm, Finset.mem_erase.2 ⟨hiu.symm, Finset.mem_univ u⟩⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj',
    ← Finset.add_sum_erase ((Finset.univ.erase i).erase j) f hu']
  omega

private theorem sum_eq_of_eq_off_two {i j : Fin n} (hij : i ≠ j) (f g : Fin n → ℕ)
    (hoff : ∀ k, k ≠ i → k ≠ j → f k = g k) (hpair : f i + f j = g i + g j) :
    ∑ k : Fin n, f k = ∑ k : Fin n, g k := by
  rw [sum_fin_erase_two hij f, sum_fin_erase_two hij g, hpair,
    Finset.sum_congr rfl fun k hk =>
      hoff k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]

private theorem sum_eq_of_eq_off_three {i j u : Fin n} (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u)
    (f g : Fin n → ℕ) (hoff : ∀ k, k ≠ i → k ≠ j → k ≠ u → f k = g k)
    (htriple : f i + f j + f u = g i + g j + g u) :
    ∑ k : Fin n, f k = ∑ k : Fin n, g k := by
  rw [sum_fin_erase_three hij hiu hju f, sum_fin_erase_three hij hiu hju g, htriple,
    Finset.sum_congr rfl fun k hk =>
      hoff k (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2).1
        (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]

/-- Given any heavy allocation `H₁'` obtained by reassigning a subset of heavy goods from `H₁`
to their owners in `H₂` (so every good has `H₁'.owner g ∈ {H₁.owner g, H₂.owner g}`), the dual
heavy allocation `H₂'` assigns every flipped good to its `H₁`-owner and leaves all other goods at
their `H₂`-owner. It preserves `H₁'.hdeg v + H₂'.hdeg v = H₁.hdeg v + H₂.hdeg v` and satisfies
`H₂'.dist H₁ = H₁'.dist H₂`. -/
theorem symDiff_dual_heavyAlloc (H₁ H₂ H₁' : HeavyAlloc I)
    (hor : ∀ g : { g : Fin m // I.IsHeavyGood g },
      H₁'.owner g = H₁.owner g ∨ H₁'.owner g = H₂.owner g) :
    ∃ H₂' : HeavyAlloc I,
      (∀ v : Fin n, H₁'.hdeg v + H₂'.hdeg v = H₁.hdeg v + H₂.hdeg v) ∧
      H₂'.dist H₁ = H₁'.dist H₂ ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        H₂'.owner g = H₂.owner g ∨ H₂'.owner g = H₁.owner g) ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        H₁.owner g = H₂.owner g → H₁'.owner g = H₁.owner g ∧ H₂'.owner g = H₂.owner g) := by
  classical
  let H₂' : HeavyAlloc I :=
    { owner := fun g => if H₁'.owner g = H₁.owner g then H₂.owner g else H₁.owner g
      heavy_mem := fun g => by
        split_ifs
        · exact H₂.heavy_mem g
        · exact H₁.heavy_mem g }
  refine ⟨H₂', ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [HeavyAlloc.hdeg_eq_card, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [H₂']
    by_cases h : H₁'.owner g = H₁.owner g
    · simp [h]
    · have h2 : H₁'.owner g = H₂.owner g := (hor g).resolve_left h
      simp only [h, ↓reduceIte]
      rw [h2, add_comm]
  · simp only [HeavyAlloc.dist_eq_card]
    congr 1; ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : H₁'.owner g = H₁.owner g
    · simp [H₂', h, ne_comm]
    · have h2 : H₁'.owner g = H₂.owner g := (hor g).resolve_left h
      simp only [H₂', h, ↓reduceIte]
      rw [h2]; simp
  · intro g
    dsimp only [H₂']
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro g heq
    have h1 : H₁'.owner g = H₁.owner g := (hor g).elim id (fun h => h.trans heq.symm)
    refine ⟨h1, ?_⟩
    dsimp only [H₂']
    simp [h1]

/-- Helper: if `O` is optimal with `doubledProd B > 0`, every agent has positive doubled value in
`O`. -/
private theorem doubledVal_pos_of_isNSWOptimal {B O : BundleAllocation n m} {hn : 0 < n}
    (hB : I.IsHeavyRespecting B) (hO : I.IsNSWOptimal O)
    (htwoX : 0 < I.minDoubledVal B hn) :
    0 < I.doubledProd O ∧ ∀ i : Fin n, 0 < I.doubledVal O i := by
  have hB_pos : 0 < I.doubledProd B := Finset.prod_pos fun k _ =>
    lt_of_lt_of_le htwoX (I.minDoubledVal_le B hn k)
  have hO_prod_pos : 0 < I.doubledProd O := by
    have hle := (I.nsw_le_nsw_iff_doubledProd_le hn hB hO.1).1 (hO.2 B hB)
    omega
  refine ⟨hO_prod_pos, fun i => ?_⟩
  by_contra h0
  have : I.doubledProd O = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by omega)
  omega

/-- Helper: contradicting `IsClosestOptimal A O` from a modified heavy allocation `HO'` strictly
closer to `HA = ofBundle A` and a light-count vector `c` giving `doubledProd O ≤ doubledProd O'`. -/
private theorem contra_closestOptimal_of_recombine {A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsHeavyRespecting A) (hO : I.IsClosestOptimal A O)
    (HO' : HeavyAlloc I) (hdist : HO'.dist (HeavyAlloc.ofBundle A hA) <
      (HeavyAlloc.ofBundle O hO.1.1).dist (HeavyAlloc.ofBundle A hA))
    (c : Fin n → ℕ) (hsum_c : ∑ k : Fin n, c k = I.lightGoods.card)
    (hprod : ∀ O' : BundleAllocation n m,
      (∀ k, I.doubledVal O' k = I.heavyDoubled * HO'.hdeg k + 2 * c k) →
      I.doubledProd O ≤ I.doubledProd O') : False := by
  obtain ⟨O', hO'hr, hO'heavy, _, _, hO'dv⟩ := recombine_heavy_light HO' c hsum_c
  have hO'_opt : I.IsNSWOptimal O' := by
    refine ⟨hO'hr, fun X hX => ?_⟩
    exact le_trans (hO.1.2 X hX)
      ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO'hr).2 (hprod O' hO'dv))
  have hHO'_eq : HeavyAlloc.ofBundle O' hO'hr = HO' := HeavyAlloc.ext <| funext fun g =>
    (HeavyAlloc.ofBundle_owner_eq_iff hO'hr g (HO'.owner g)).2 (hO'heavy g)
  have hdist_lt : I.heavyDist A O' < I.heavyDist A O := by
    rw [← HeavyAlloc.ofBundle_dist hA hO'hr, ← HeavyAlloc.ofBundle_dist hA hO.1.1, hHO'_eq]
    have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
      simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
    rw [hsym (HeavyAlloc.ofBundle A hA) HO',
      hsym (HeavyAlloc.ofBundle A hA) (HeavyAlloc.ofBundle O hO.1.1)]
    exact hdist
  have := hO.2 O' hO'_opt
  omega

/-- Helper: contradicting `IsNSWOptimal O` from a modified heavy allocation `HO'` and a light-count
vector `c` giving `doubledProd O < doubledProd O'`. -/
private theorem contra_optimal_of_recombine {O : BundleAllocation n m} {hn : 0 < n}
    (hO : I.IsNSWOptimal O) (HO' : HeavyAlloc I)
    (c : Fin n → ℕ) (hsum_c : ∑ k : Fin n, c k = I.lightGoods.card)
    (hprod : ∀ O' : BundleAllocation n m,
      (∀ k, I.doubledVal O' k = I.heavyDoubled * HO'.hdeg k + 2 * c k) →
      I.doubledProd O < I.doubledProd O') : False := by
  obtain ⟨O', hO'hr, _, _, _, hO'dv⟩ := recombine_heavy_light HO' c hsum_c
  have hlt := hprod O' hO'dv
  have hle := (I.nsw_le_nsw_iff_doubledProd_le hn hO'hr hO.1).1 (hO.2 O' hO'hr)
  omega

/-- Lower bound `x - 1/2 ≤ x_O` for **Lemma `xo` (`main.tex:853–855`)**. -/
private theorem lemma_xo_lower {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn) :
    I.minDoubledVal B hn - 1 ≤ I.minDoubledVal O hn := by
  have ⟨hH, hB, hAcand, _, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
  have hk0_pred : (k₀ - 1) * I.heavyDoubled ≤ twoX + 2 := I.thresholdK0_pred_mul_le twoX
  obtain ⟨hO_prod_pos, _⟩ := doubledVal_pos_of_isNSWOptimal hB.1 hO.1 htwoX
  have hsmallO_hd : ∀ i ∈ I.smallAgents B hn, I.hdeg O i ≤ k₀ - 1 :=
    (lemma_agree_on_heavy hA hO htwoX).2
  have hagreeL : ∀ i ∈ I.largeAgents B hn, A.bundle i = O.bundle i :=
    (lemma_agree_on_large hA hO htwoX).2
  have hsum_small : ∑ i ∈ I.smallAgents B hn, I.doubledVal A i =
      ∑ i ∈ I.smallAgents B hn, I.doubledVal O i :=
    sum_doubledVal_smallAgents_eq hAcand.1 hO.1.1 hagreeL
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  have hdeg_eq_large (v : Fin n) (hv : v ∈ I.largeAgents B hn) : I.hdeg O v = I.hdeg A v := by
    simp only [HalfIntInstance.hdeg_eq_card, hagreeL v hv]
  by_contra hlt
  have hminO_le : I.minDoubledVal O hn + 2 ≤ twoX := by omega
  obtain ⟨u, hu⟩ := I.exists_eq_minDoubledVal O hn
  have huS : u ∈ I.smallAgents B hn := by
    by_contra hnotS
    have huL : u ∈ I.largeAgents B hn := by
      simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
      omega
    have hdv : I.doubledVal O u = I.doubledVal B u := by
      simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
        HalfIntInstance.ldeg_eq_card,
        ← hagreeL u huL, hAcand.2.1 u huL]
    have hgt := I.mem_largeAgents.1 huL
    omega
  have hgt_ld0 (v : Fin n) (hgt : twoX < I.doubledVal O v) : I.ldeg O v = 0 :=
    ldeg_eq_zero_of_gt_min_add_two hO.1 hO_prod_pos (by omega)
  set y := (k₀ - 1) * I.heavyDoubled
  by_cases hy_le : y ≤ twoX
  · have hall_le (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
        I.doubledVal O v ≤ I.doubledVal A v := by
      have hAv : twoX ≤ I.doubledVal A v := (hAcand.2.2 v hv).1
      by_cases hgt : twoX < I.doubledVal O v
      · have hld0 := hgt_ld0 v hgt
        have hhd := hsmallO_hd v hv
        have hmul : I.heavyDoubled * I.hdeg O v ≤ y := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ hhd
        have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v := by
          rw [HalfIntInstance.doubledVal_eq_mul_add, hld0]; omega
        omega
      · omega
    have hlt_sum : ∑ v ∈ I.smallAgents B hn, I.doubledVal O v <
        ∑ v ∈ I.smallAgents B hn, I.doubledVal A v :=
      Finset.sum_lt_sum hall_le ⟨u, huS, by have := (hAcand.2.2 u huS).1; omega⟩
    omega
  let U := (I.smallAgents B hn).filter fun v => I.doubledVal O v = y
  have hnotU_le (v : Fin n) (hv : v ∈ I.smallAgents B hn) (hvU : v ∉ U) :
      I.doubledVal O v ≤ twoX := by
    by_contra hgt
    have hld0 := hgt_ld0 v (not_le.1 hgt)
    have hhd := hsmallO_hd v hv
    have hdv : I.doubledVal O v = I.heavyDoubled * I.hdeg O v := by
      rw [HalfIntInstance.doubledVal_eq_mul_add, hld0]; omega
    by_cases heq : I.hdeg O v = k₀ - 1
    · apply hvU; refine Finset.mem_filter.2 ⟨hv, ?_⟩
      rw [hdv, heq, mul_comm]
    · have hle2 : I.hdeg O v + 1 ≤ k₀ - 1 := by omega
      have hmul : I.heavyDoubled * (I.hdeg O v + 1) ≤ y := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hle2
      rw [mul_add, mul_one] at hmul
      have h3 := I.three_le_heavyDoubled
      omega
  have hex_i : ∃ i ∈ U, I.doubledVal A i < y := by
    by_contra hall
    push Not at hall
    have hle_all (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
        I.doubledVal O v ≤ I.doubledVal A v := by
      by_cases hvU : v ∈ U
      · have hOv := (Finset.mem_filter.1 hvU).2
        have hAv := hall v hvU
        omega
      · have hOv := hnotU_le v hv hvU
        have hAv := (hAcand.2.2 v hv).1
        omega
    have hlt_sum : ∑ v ∈ I.smallAgents B hn, I.doubledVal O v <
        ∑ v ∈ I.smallAgents B hn, I.doubledVal A v :=
      Finset.sum_lt_sum hle_all ⟨u, huS, by have := (hAcand.2.2 u huS).1; omega⟩
    omega
  obtain ⟨i, hiU, hiA_lt⟩ := hex_i
  have hiS : i ∈ I.smallAgents B hn := (Finset.mem_filter.1 hiU).1
  have hiO_eq : I.doubledVal O i = y := (Finset.mem_filter.1 hiU).2
  have hiO_ld0 : I.ldeg O i = 0 := hgt_ld0 i (by omega)
  have hiO_hd : I.hdeg O i = k₀ - 1 := by
    have hdv : I.heavyDoubled * I.hdeg O i = (k₀ - 1) * I.heavyDoubled := by
      have : I.doubledVal O i = I.heavyDoubled * I.hdeg O i := by
        rw [HalfIntInstance.doubledVal_eq_mul_add, hiO_ld0]; omega
      omega
    rw [mul_comm] at hdv
    exact Nat.eq_of_mul_eq_mul_right (by have := I.three_le_heavyDoubled; omega) hdv
  have hiA_hd : I.hdeg A i < k₀ - 1 := by
    by_contra hge
    have hmul : y ≤ I.heavyDoubled * I.hdeg A i := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (not_lt.1 hge)
    have : I.heavyDoubled * I.hdeg A i ≤ I.doubledVal A i := by
      simp only [HalfIntInstance.doubledVal_eq_mul_add]; omega
    omega
  have hi_gt' : HA.hdeg i < HO.hdeg i := by
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]; omega
  obtain ⟨j, HO', hj_lt', hHO'i, hHO'j, hHO'other, hHO'dist, _⟩ :=
    exists_symDiff_path_of_gt HO HA hi_gt'
  have hj_lt : I.hdeg O j < I.hdeg A j := by
    rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hj_lt'
  have hjS : j ∈ I.smallAgents B hn := by
    by_contra hnotS
    have hjL : j ∈ I.largeAgents B hn := by
      simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
      omega
    have := hdeg_eq_large j hjL; omega
  have hjA_le : I.hdeg A j < k₀ := (candidate_heavy_invariants hH hB hAcand).1 j hjS
  have hjO_lt_i : I.hdeg O j < I.hdeg O i := by omega
  have hj_notU : j ∉ U := by
    intro hjU
    have hjO_eq : I.doubledVal O j = y := (Finset.mem_filter.1 hjU).2
    have hjO_ld0 : I.ldeg O j = 0 := hgt_ld0 j (by omega)
    have hdv : I.heavyDoubled * I.hdeg O j = (k₀ - 1) * I.heavyDoubled := by
      have : I.doubledVal O j = I.heavyDoubled * I.hdeg O j := by
        rw [HalfIntInstance.doubledVal_eq_mul_add, hjO_ld0]; omega
      omega
    rw [mul_comm] at hdv
    have := Nat.eq_of_mul_eq_mul_right (by have := I.three_le_heavyDoubled; omega) hdv
    omega
  have hjO_ne : I.doubledVal O j ≠ I.doubledVal O i := by
    have := hnotU_le j hjS hj_notU; omega
  have hHO'j' : HO'.hdeg j = I.hdeg O j + 1 := by
    rwa [HeavyAlloc.ofBundle_hdeg] at hHO'j
  have hHO'i' : HO'.hdeg i = I.hdeg O i - 1 := by
    rw [HeavyAlloc.ofBundle_hdeg] at hHO'i; omega
  have hHO'other' : ∀ k : Fin n, k ≠ j → k ≠ i → HO'.hdeg k = I.hdeg O k := fun k hkj hki => by
    rw [hHO'other k hki hkj, HeavyAlloc.ofBundle_hdeg]
  obtain ⟨O', hO'hr, hO'heavy, _, hprod_le⟩ :=
    lemma_simple_observation hO.1.1 hjO_lt_i hjO_ne HO' hHO'j' hHO'i' hHO'other'
  have hO'_opt : I.IsNSWOptimal O' :=
    ⟨hO'hr, fun X hX => le_trans (hO.1.2 X hX)
      ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO'hr).2 hprod_le)⟩
  have hHO'_eq : HeavyAlloc.ofBundle O' hO'hr = HO' := HeavyAlloc.ext <| funext fun g =>
    (HeavyAlloc.ofBundle_owner_eq_iff hO'hr g (HO'.owner g)).2 (hO'heavy g)
  have hdist_lt : I.heavyDist A O' < I.heavyDist A O := by
    rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO'hr, ← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1,
      hHO'_eq]
    have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
      simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
    rw [hsym HA HO', hsym HA HO]
    exact hHO'dist
  have := hO.2 O' hO'_opt
  omega

/-- Helper for Case 2 of `lemma_xo` (`main.tex:872`): when `hdeg O₁ i < hdeg A i` and
`doubledVal O₁ i = twoX + 3`, augmenting a symmetric-difference path from `i` contradicts
`IsClosestOptimal A O₁`. -/
private theorem lemma_xo_upper_case2 {H : HeavyAlloc I} {B A O O₁ : BundleAllocation n m}
    {hn : 0 < n} (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn)
    (hAcand : I.IsSmallBundleCandidate B hn A) (hO : I.IsClosestOptimal A O)
    (hO₁hr : I.IsHeavyRespecting O₁) (hO₁_closest : I.IsClosestOptimal A O₁)
    (hHO₁_eq : HeavyAlloc.ofBundle O₁ hO₁hr = HeavyAlloc.ofBundle O hO.1.1)
    (hO₁_hd_eq : ∀ w : Fin n, I.hdeg O₁ w = I.hdeg O w)
    (hdeg_eq_large : ∀ w ∈ I.largeAgents B hn, I.hdeg O w = I.hdeg A w)
    (hO₁_pos : ∀ k : Fin n, 0 < I.doubledVal O₁ k)
    (hO₁_range : ∀ w ∈ I.smallAgents B hn,
      I.minDoubledVal B hn + 1 ≤ I.doubledVal O₁ w ∧
      I.doubledVal O₁ w ≤ I.minDoubledVal B hn + 3)
    {i v : Fin n} (hiv : i ≠ v) (hO₁_i : I.doubledVal O₁ i = I.minDoubledVal B hn + 3)
    (hO₁_v : I.doubledVal O₁ v = I.minDoubledVal B hn + 1)
    (hiS : i ∈ I.smallAgents B hn) (hi_gt : I.hdeg O₁ i < I.hdeg A i) : False := by
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  have hk0_pred : (k₀ - 1) * I.heavyDoubled ≤ twoX + 2 := I.thresholdK0_pred_mul_le twoX
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  have hi_gt' : HO.hdeg i < HA.hdeg i := by
    rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg, ← hO₁_hd_eq]; exact hi_gt
  obtain ⟨j, HA', hj_lt', hHA'i, hHA'j, hHA'other, hHA'dist, hor⟩ :=
    exists_symDiff_path_of_gt HA HO hi_gt'
  obtain ⟨HO', hsum_deg, hHO'dist, _, _⟩ := symDiff_dual_heavyAlloc HA HO HA' hor
  have hj_lt : I.hdeg A j < I.hdeg O₁ j := by
    rw [hO₁_hd_eq]; rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hj_lt'
  have hjS : j ∈ I.smallAgents B hn := by
    by_contra hnotS
    have hjL : j ∈ I.largeAgents B hn := by
      simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
      omega
    have := hdeg_eq_large j hjL; rw [hO₁_hd_eq] at hj_lt; omega
  have hij : i ≠ j := by intro h; subst h; omega
  have hiA_le : I.hdeg A i < k₀ := (candidate_heavy_invariants hH hB hAcand).1 i hiS
  have hiO₁_le : I.hdeg O₁ i + 1 ≤ k₀ - 1 := by omega
  have hi_hmul : I.heavyDoubled * I.hdeg O₁ i + I.heavyDoubled ≤ twoX + 2 := by
    have h1 : I.heavyDoubled * (I.hdeg O₁ i + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hiO₁_le
    rw [mul_add, mul_one] at h1; omega
  have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
  have hi_dv : I.doubledVal O₁ i = I.heavyDoubled * I.hdeg O₁ i + 2 * I.ldeg O₁ i := rfl
  have hi_ld : I.q + 1 ≤ I.ldeg O₁ i := by omega
  have hHO'i' : HO'.hdeg i = I.hdeg O₁ i + 1 := by
    have h1 := hsum_deg i
    rw [HeavyAlloc.ofBundle_hdeg hO.1.1, ← hO₁_hd_eq] at h1; omega
  have hHO'j' : HO'.hdeg j + 1 = I.hdeg O₁ j := by
    have h1 := hsum_deg j
    rw [HeavyAlloc.ofBundle_hdeg hO.1.1, ← hO₁_hd_eq] at h1; omega
  have hHO'other' (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : HO'.hdeg k = I.hdeg O₁ k := by
    have h1 := hsum_deg k
    have h2 := hHA'other k hki hkj
    rw [HeavyAlloc.ofBundle_hdeg hO.1.1, ← hO₁_hd_eq] at h1; omega
  have hj_range := hO₁_range j hjS
  have hj_dv : I.doubledVal O₁ j = I.heavyDoubled * I.hdeg O₁ j + 2 * I.ldeg O₁ j := rfl
  have hdist_O₁ : HO'.dist (HeavyAlloc.ofBundle A hAcand.1) <
      (HeavyAlloc.ofBundle O₁ hO₁hr).dist (HeavyAlloc.ofBundle A hAcand.1) := by
    rw [hHO₁_eq, hHO'dist]
    have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
      simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
    rw [hsym HO HA]; exact hHA'dist
  by_cases hj3 : I.doubledVal O₁ j = twoX + 3
  · have hjv : j ≠ v := by intro h; subst h; omega
    let c2 : Fin n → ℕ := fun k =>
      if k = i then I.ldeg O₁ i - I.q - 1
      else if k = j then I.ldeg O₁ j + I.q
      else if k = v then I.ldeg O₁ v + 1
      else I.ldeg O₁ k
    have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
      rw [← I.sum_ldeg_eq_card_lightGoods hO₁hr.1]
      exact sum_eq_of_eq_off_three hij hiv hjv c2 (I.ldeg O₁)
        (fun k hki hkj hkv => by simp [c2, hki, hkj, hkv])
        (by simp [c2, hij.symm, hiv.symm, hjv.symm]; omega)
    refine contra_optimal_of_recombine (hn := hn) hO₁_closest.1 HO' c2 hsum_c2 fun O' hO'dv => ?_
    have hi' : I.doubledVal O' i = twoX + 2 := by
      rw [hO'dv i]; simp only [c2, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg i = I.heavyDoubled * I.hdeg O₁ i + I.heavyDoubled := by
        rw [hHO'i', mul_add, mul_one]
      omega
    have hj' : I.doubledVal O' j = twoX + 2 := by
      rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg j + I.heavyDoubled = I.heavyDoubled * I.hdeg O₁ j := by
        rw [← hHO'j', mul_add, mul_one]
      omega
    have hv' : I.doubledVal O' v = twoX + 3 := by
      rw [hO'dv v, hHO'other' v hiv.symm hjv.symm]; simp only [c2, hiv.symm, hjv.symm, ↓reduceIte]
      have : I.doubledVal O₁ v = I.heavyDoubled * I.hdeg O₁ v + 2 * I.ldeg O₁ v := rfl; omega
    have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hkv : k ≠ v) :
        I.doubledVal O' k = I.doubledVal O₁ k := by
      rw [hO'dv k, hHO'other' k hki hkj]
      simp only [c2, hki, hkj, hkv, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    refine doubledProd_lt_of_triple hij hiv hjv (fun k _ _ _ => hO₁_pos k) hoth ?_
    rw [hO₁_i, hj3, hO₁_v, hi', hj', hv']
    have hdiff : (twoX + 3) * (twoX + 3) * (twoX + 1) + (twoX + 3) =
        (twoX + 2) * (twoX + 2) * (twoX + 3) := by ring
    omega
  · let c2 : Fin n → ℕ := fun k =>
      if k = i then I.ldeg O₁ i - (I.q + 1)
      else if k = j then I.ldeg O₁ j + (I.q + 1)
      else I.ldeg O₁ k
    have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
      rw [← I.sum_ldeg_eq_card_lightGoods hO₁hr.1]
      exact sum_eq_of_eq_off_two hij c2 (I.ldeg O₁)
        (fun k hki hkj => by simp [c2, hki, hkj]) (by simp [c2, hij.symm]; omega)
    refine contra_closestOptimal_of_recombine (hn := hn) hAcand.1 hO₁_closest HO' hdist_O₁
      c2 hsum_c2 fun O' hO'dv => ?_
    have hi' : I.doubledVal O' i = twoX + 2 := by
      rw [hO'dv i]; simp only [c2, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg i = I.heavyDoubled * I.hdeg O₁ i + I.heavyDoubled := by
        rw [hHO'i', mul_add, mul_one]
      omega
    have hj' : I.doubledVal O' j = I.doubledVal O₁ j + 1 := by
      rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg j + I.heavyDoubled = I.heavyDoubled * I.hdeg O₁ j := by
        rw [← hHO'j', mul_add, mul_one]
      omega
    have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
        I.doubledVal O' k = I.doubledVal O₁ k := by
      rw [hO'dv k, hHO'other' k hki hkj]
      simp only [c2, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    refine doubledProd_le_of_pair hij hoth ?_
    rw [hO₁_i, hi', hj']
    have : I.doubledVal O₁ j = twoX + 1 ∨ I.doubledVal O₁ j = twoX + 2 := by omega
    rcases this with h | h
    · rw [h]
      have hd : (twoX + 3) * (twoX + 1) + 1 = (twoX + 2) * (twoX + 1 + 1) := by ring
      omega
    · rw [h]
      have hd : (twoX + 3) * (twoX + 2) = (twoX + 2) * (twoX + 2 + 1) := by ring
      omega

/-- **Lemma `xo` (`main.tex:853–855`)**: for any Phase 2 output `A` (with `minDoubledVal B hn > 0`)
and any closest optimal allocation `O`:
1. `x - 1/2 ≤ x_O ≤ x + 1/2` (in doubled units, `twoX - 1 ≤ minDoubledVal O hn ≤ twoX + 1`).
2. Every bundle in `N_s` has value in `{x - 1/2, x, x + 1/2, x + 1}` in `O`. -/
theorem lemma_xo {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn) :
    (I.minDoubledVal B hn - 1 ≤ I.minDoubledVal O hn ∧
      I.minDoubledVal O hn ≤ I.minDoubledVal B hn + 1) ∧
    (∀ i ∈ I.smallAgents B hn,
      I.minDoubledVal B hn - 1 ≤ I.doubledVal O i ∧
      I.doubledVal O i ≤ I.minDoubledVal B hn + 2) := by
  have ⟨hH, hB, hAcand, _, _⟩ := hA
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
  have hk0_pred : (k₀ - 1) * I.heavyDoubled ≤ twoX + 2 := I.thresholdK0_pred_mul_le twoX
  obtain ⟨hO_prod_pos, hO_pos⟩ := doubledVal_pos_of_isNSWOptimal hB.1 hO.1 htwoX
  have hx0_upper : I.minDoubledVal O hn ≤ twoX + 1 := ((lemma_x0 (O := O) hH hB).1 hO.1.1).1
  have hsmallO_hd : ∀ i ∈ I.smallAgents B hn, I.hdeg O i ≤ k₀ - 1 :=
    (lemma_agree_on_heavy hA hO htwoX).2
  have hagreeL : ∀ i ∈ I.largeAgents B hn, A.bundle i = O.bundle i :=
    (lemma_agree_on_large hA hO htwoX).2
  have hsum_small : ∑ i ∈ I.smallAgents B hn, I.doubledVal A i =
      ∑ i ∈ I.smallAgents B hn, I.doubledVal O i :=
    sum_doubledVal_smallAgents_eq hAcand.1 hO.1.1 hagreeL
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  have hdeg_eq_large (v : Fin n) (hv : v ∈ I.largeAgents B hn) : I.hdeg O v = I.hdeg A v := by
    simp only [HalfIntInstance.hdeg_eq_card, hagreeL v hv]
  have hx0_lower : twoX - 1 ≤ I.minDoubledVal O hn := lemma_xo_lower hA hO htwoX
  -- Part 2: `∀ i ∈ N_s, doubledVal O i ≤ twoX + 2`.
  refine ⟨⟨hx0_lower, hx0_upper⟩, fun v hv =>
    ⟨le_trans hx0_lower (I.minDoubledVal_le O hn v), ?_⟩⟩
  by_contra hgt
  have hge3 : twoX + 3 ≤ I.doubledVal O v := by omega
  have hv_ld_pos : 0 < I.ldeg O v := by
    have hhd := hsmallO_hd v hv
    have hmul : I.heavyDoubled * I.hdeg O v ≤ (k₀ - 1) * I.heavyDoubled := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hhd
    have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
    omega
  have hv_le_min2 : I.doubledVal O v ≤ I.minDoubledVal O hn + 2 := by
    by_contra hgt'
    exact hv_ld_pos.ne' (ldeg_eq_zero_of_gt_min_add_two hO.1 hO_prod_pos (not_le.1 hgt'))
  have hminO_eq : I.minDoubledVal O hn = twoX + 1 := by omega
  have hv_eq : I.doubledVal O v = twoX + 3 := by omega
  -- Every `w ∈ N_s` has `doubledVal O w ∈ {twoX + 1, twoX + 2, twoX + 3}`.
  have hO_range (w : Fin n) (hw : w ∈ I.smallAgents B hn) :
      twoX + 1 ≤ I.doubledVal O w ∧ I.doubledVal O w ≤ twoX + 3 := by
    refine ⟨hminO_eq ▸ I.minDoubledVal_le O hn w, ?_⟩
    by_contra hgt4
    have hhd := hsmallO_hd w hw
    have hmul : I.heavyDoubled * I.hdeg O w ≤ (k₀ - 1) * I.heavyDoubled := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hhd
    have hw_ld : 0 < I.ldeg O w := by
      have : I.doubledVal O w = I.heavyDoubled * I.hdeg O w + 2 * I.ldeg O w := rfl; omega
    exact hw_ld.ne' (ldeg_eq_zero_of_gt_min_add_two hO.1 hO_prod_pos (by omega))
  -- If `A` is optimal, `O^H = A^H`, so `doubledVal A w ≤ doubledVal O w` for all `w ∈ N_s`
  -- with strict inequality at `v`, contradicting `hsum_small`!
  by_cases hAopt : I.IsNSWOptimal A
  · have hdist0 : I.heavyDist A O = 0 := by
      have h1 := hO.2 A hAopt
      have h2 : I.heavyDist A A = 0 := by
        rw [← HeavyAlloc.ofBundle_dist hAcand.1 hAcand.1]
        simp [HeavyAlloc.dist_eq_card]
      omega
    have hHO_eq_HA : HO = HA := by
      rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1] at hdist0
      rw [HeavyAlloc.dist_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdist0
      exact HeavyAlloc.ext <| funext fun g => by
        by_contra hne
        exact hdist0 (Finset.mem_univ g) (Ne.symm hne)
    have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
    have hpar_eq (w : Fin n) : I.doubledVal A w % 2 = I.doubledVal O w % 2 := by
      have hh : I.hdeg A w = I.hdeg O w := by
        rw [← HeavyAlloc.ofBundle_hdeg hAcand.1, ← HeavyAlloc.ofBundle_hdeg hO.1.1]
        change HA.hdeg w = HO.hdeg w
        rw [hHO_eq_HA]
      have h1 : I.doubledVal A w = I.heavyDoubled * I.hdeg A w + 2 * I.ldeg A w := rfl
      have h2 : I.doubledVal O w = I.heavyDoubled * I.hdeg O w + 2 * I.ldeg O w := rfl
      rw [hh] at h1
      omega
    have hle_all (w : Fin n) (hw : w ∈ I.smallAgents B hn) :
        I.doubledVal A w ≤ I.doubledVal O w := by
      have ⟨hAlo, hAhi⟩ := hAcand.2.2 w hw
      have ⟨hOlo, hOhi⟩ := hO_range w hw
      have hp := hpar_eq w
      omega
    have hlt_sum : ∑ w ∈ I.smallAgents B hn, I.doubledVal A w <
        ∑ w ∈ I.smallAgents B hn, I.doubledVal O w :=
      Finset.sum_lt_sum hle_all ⟨v, hv, by have := (hAcand.2.2 v hv).2; omega⟩
    omega
  -- Otherwise `A` is suboptimal, so by `lemma_less_more`, `halfCount A < halfCount O`.
  have hlm := (lemma_less_more hA hO htwoX hAopt).1
  have hex_i : ∃ i ∈ I.smallAgents B hn, I.doubledVal O i = twoX + 1 ∧
      I.doubledVal A i ≠ twoX + 1 := by
    by_contra hno
    push Not at hno
    have hsub : (I.smallAgents B hn).filter (fun i => I.doubledVal O i = twoX + 1) ⊆
        (I.smallAgents B hn).filter (fun i => I.doubledVal A i = twoX + 1) := fun i hi =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1,
        hno i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2⟩
    have := Finset.card_le_card hsub
    have hlm' : ((I.smallAgents B hn).filter fun i => I.doubledVal A i = twoX + 1).card <
        ((I.smallAgents B hn).filter fun i => I.doubledVal O i = twoX + 1).card := hlm
    omega
  obtain ⟨i, hiS, hiO_half, hiA_ne⟩ := hex_i
  have hiv : i ≠ v := by intro h; subst h; omega
  -- Swap 1 light good from `v` (value `twoX + 3`) to `i` (value `twoX + 1`) to obtain `O₁`
  -- with `O₁^H = O^H`, `doubledVal O₁ i = twoX + 3`, `doubledVal O₁ v = twoX + 1`!
  let c1 : Fin n → ℕ := fun k =>
    if k = i then I.ldeg O i + 1
    else if k = v then I.ldeg O v - 1
    else I.ldeg O k
  have hsum_c1 : ∑ k : Fin n, c1 k = I.lightGoods.card := by
    rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
    exact sum_eq_of_eq_off_two hiv c1 (I.ldeg O)
      (fun k hki hkv => by simp [c1, hki, hkv]) (by simp [c1, hiv.symm]; omega)
  obtain ⟨O₁, hO₁hr, hO₁heavy, hO₁hd, hO₁ld, hO₁dv⟩ := recombine_heavy_light HO c1 hsum_c1
  have hHO₁_eq : HeavyAlloc.ofBundle O₁ hO₁hr = HO := HeavyAlloc.ext <| funext fun g =>
    (HeavyAlloc.ofBundle_owner_eq_iff hO₁hr g (HO.owner g)).2 (hO₁heavy g)
  have hO₁_i : I.doubledVal O₁ i = twoX + 3 := by
    rw [hO₁dv i, HeavyAlloc.ofBundle_hdeg hO.1.1 i]; simp only [c1, ↓reduceIte]
    have : I.doubledVal O i = I.heavyDoubled * I.hdeg O i + 2 * I.ldeg O i := rfl; omega
  have hO₁_v : I.doubledVal O₁ v = twoX + 1 := by
    rw [hO₁dv v, HeavyAlloc.ofBundle_hdeg hO.1.1 v]; simp only [c1, hiv.symm, ↓reduceIte]
    have : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl; omega
  have hO₁_other (k : Fin n) (hki : k ≠ i) (hkv : k ≠ v) :
      I.doubledVal O₁ k = I.doubledVal O k := by
    rw [hO₁dv k, HeavyAlloc.ofBundle_hdeg hO.1.1 k]
    simp only [c1, hki, hkv, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
  have hO₁_prod : I.doubledProd O₁ = I.doubledProd O := by
    have h1 := doubledProd_le_of_pair hiv hO₁_other
      (by rw [hO₁_i, hO₁_v, hiO_half, hv_eq]; ring_nf; exact le_rfl)
    have h2 := doubledProd_le_of_pair hiv (fun k hki hkv => (hO₁_other k hki hkv).symm)
      (by rw [hO₁_i, hO₁_v, hiO_half, hv_eq]; ring_nf; exact le_rfl)
    omega
  have hO₁_closest : I.IsClosestOptimal A O₁ := by
    refine ⟨⟨hO₁hr, fun X hX => le_trans (hO.1.2 X hX)
      ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hO₁hr).2 hO₁_prod.ge)⟩, fun X hX => ?_⟩
    have hdist_eq : I.heavyDist A O₁ = I.heavyDist A O := by
      rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO₁hr, ← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1,
        hHO₁_eq]
    rw [hdist_eq]; exact hO.2 X hX
  have hO₁_pos (k : Fin n) : 0 < I.doubledVal O₁ k := by
    by_cases hki : k = i
    · subst hki; omega
    · by_cases hkv : k = v
      · subst hkv; omega
      · rw [hO₁_other k hki hkv]; exact hO_pos k
  have hO₁_range (w : Fin n) (hw : w ∈ I.smallAgents B hn) :
      twoX + 1 ≤ I.doubledVal O₁ w ∧ I.doubledVal O₁ w ≤ twoX + 3 := by
    by_cases hwi : w = i
    · subst hwi; omega
    · by_cases hwv : w = v
      · subst hwv; omega
      · rw [hO₁_other w hwi hwv]; exact hO_range w hw
  have hO₁_hd_eq (w : Fin n) : I.hdeg O₁ w = I.hdeg O w := by
    rw [hO₁hd w, HeavyAlloc.ofBundle_hdeg hO.1.1 w]
  -- Now `i` has different heavy parity in `A` and `O₁`, so `I.hdeg A i ≠ I.hdeg O₁ i`!
  have hi_hd_ne : I.hdeg A i ≠ I.hdeg O₁ i := by
    intro heq
    have h1 : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
    have h2 : I.doubledVal O₁ i = I.heavyDoubled * I.hdeg O₁ i + 2 * I.ldeg O₁ i := rfl
    rw [heq] at h1
    have ⟨hAlo, hAhi⟩ := hAcand.2.2 i hiS
    omega
  -- Split into `I.hdeg A i < I.hdeg O₁ i` vs `I.hdeg O₁ i < I.hdeg A i`.
  rcases lt_or_gt_of_ne hi_hd_ne with hi_lt | hi_gt
  · -- Case 1: `hdeg A i < hdeg O₁ i` (`main.tex:869–870`).
    have hi_gt' : HA.hdeg i < HO.hdeg i := by
      rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg, ← hO₁_hd_eq]; exact hi_lt
    obtain ⟨j, HO', hj_lt', hHO'i, hHO'j, hHO'other, hHO'dist, _⟩ :=
      exists_symDiff_path_of_gt HO HA hi_gt'
    have hj_lt : I.hdeg O₁ j < I.hdeg A j := by
      rw [hO₁_hd_eq]; rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hj_lt'
    have hjS : j ∈ I.smallAgents B hn := by
      by_contra hnotS
      have hjL : j ∈ I.largeAgents B hn := by
        simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
        omega
      have := hdeg_eq_large j hjL; rw [hO₁_hd_eq] at hj_lt; omega
    have hij : i ≠ j := by intro h; subst h; omega
    have hjA_le : I.hdeg A j < k₀ := (candidate_heavy_invariants hH hB hAcand).1 j hjS
    have hjO₁_le : I.hdeg O₁ j + 1 ≤ k₀ - 1 := by omega
    have hj_hmul : I.heavyDoubled * I.hdeg O₁ j + I.heavyDoubled ≤ twoX + 2 := by
      have h1 : I.heavyDoubled * (I.hdeg O₁ j + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hjO₁_le
      rw [mul_add, mul_one] at h1; omega
    have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
    have hj_dv : I.doubledVal O₁ j = I.heavyDoubled * I.hdeg O₁ j + 2 * I.ldeg O₁ j := rfl
    have hj_range := hO₁_range j hjS
    have hHO'i' : HO'.hdeg i + 1 = I.hdeg O₁ i := by
      rw [hO₁_hd_eq, ← HeavyAlloc.ofBundle_hdeg hO.1.1]; exact hHO'i
    have hHO'j' : HO'.hdeg j = I.hdeg O₁ j + 1 := by
      rw [hO₁_hd_eq, ← HeavyAlloc.ofBundle_hdeg hO.1.1]; exact hHO'j
    have hHO'other' (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : HO'.hdeg k = I.hdeg O₁ k := by
      rw [hO₁_hd_eq, ← HeavyAlloc.ofBundle_hdeg hO.1.1]; exact hHO'other k hki hkj
    -- Subcases on `doubledVal O₁ j ∈ {twoX + 1, twoX + 2, twoX + 3}`.
    by_cases hj3 : I.doubledVal O₁ j = twoX + 3
    · -- Move `I.q` lights `j → i` and `1` light `j → v` (where `doubledVal O₁ v = twoX + 1`)!
      have hjv : j ≠ v := by intro h; subst h; omega
      have hj_ld : I.q + 1 ≤ I.ldeg O₁ j := by omega
      let c2 : Fin n → ℕ := fun k =>
        if k = i then I.ldeg O₁ i + I.q
        else if k = j then I.ldeg O₁ j - I.q - 1
        else if k = v then I.ldeg O₁ v + 1
        else I.ldeg O₁ k
      have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO₁hr.1]
        exact sum_eq_of_eq_off_three hij hiv hjv c2 (I.ldeg O₁)
          (fun k hki hkj hkv => by simp [c2, hki, hkj, hkv])
          (by simp [c2, hij.symm, hiv.symm, hjv.symm]; omega)
      refine contra_optimal_of_recombine (hn := hn) hO₁_closest.1 HO' c2 hsum_c2 fun O' hO'dv => ?_
      have hi' : I.doubledVal O' i = twoX + 2 := by
        rw [hO'dv i]; simp only [c2, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg i + I.heavyDoubled = I.heavyDoubled * I.hdeg O₁ i := by
          rw [← hHO'i', mul_add, mul_one]
        have h2 : I.doubledVal O₁ i = I.heavyDoubled * I.hdeg O₁ i + 2 * I.ldeg O₁ i := rfl
        omega
      have hj' : I.doubledVal O' j = twoX + 2 := by
        rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg j = I.heavyDoubled * I.hdeg O₁ j + I.heavyDoubled := by
          rw [hHO'j', mul_add, mul_one]
        omega
      have hv' : I.doubledVal O' v = twoX + 3 := by
        rw [hO'dv v, hHO'other' v hiv.symm hjv.symm]; simp only [c2, hiv.symm, hjv.symm, ↓reduceIte]
        have : I.doubledVal O₁ v = I.heavyDoubled * I.hdeg O₁ v + 2 * I.ldeg O₁ v := rfl; omega
      have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hkv : k ≠ v) :
          I.doubledVal O' k = I.doubledVal O₁ k := by
        rw [hO'dv k, hHO'other' k hki hkj]
        simp only [c2, hki, hkj, hkv, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      refine doubledProd_lt_of_triple hij hiv hjv (fun k _ _ _ => hO₁_pos k) hoth ?_
      rw [hO₁_i, hj3, hO₁_v, hi', hj', hv']
      have hdiff : (twoX + 3) * (twoX + 3) * (twoX + 1) + (twoX + 3) =
          (twoX + 2) * (twoX + 2) * (twoX + 3) := by ring
      omega
    · -- `doubledVal O₁ j ∈ {twoX + 1, twoX + 2}`: move `I.q` lights `j → i`.
      have hj_ld : I.q ≤ I.ldeg O₁ j := by omega
      let c2 : Fin n → ℕ := fun k =>
        if k = i then I.ldeg O₁ i + I.q
        else if k = j then I.ldeg O₁ j - I.q
        else I.ldeg O₁ k
      have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO₁hr.1]
        exact sum_eq_of_eq_off_two hij c2 (I.ldeg O₁)
          (fun k hki hkj => by simp [c2, hki, hkj]) (by simp [c2, hij.symm]; omega)
      have hdist_O₁ : HO'.dist (HeavyAlloc.ofBundle A hAcand.1) <
          (HeavyAlloc.ofBundle O₁ hO₁hr).dist (HeavyAlloc.ofBundle A hAcand.1) := by
        rw [hHO₁_eq]; exact hHO'dist
      refine contra_closestOptimal_of_recombine (hn := hn) hAcand.1 hO₁_closest HO' hdist_O₁
        c2 hsum_c2 fun O' hO'dv => ?_
      have hi' : I.doubledVal O' i = twoX + 2 := by
        rw [hO'dv i]; simp only [c2, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg i + I.heavyDoubled = I.heavyDoubled * I.hdeg O₁ i := by
          rw [← hHO'i', mul_add, mul_one]
        have h2 : I.doubledVal O₁ i = I.heavyDoubled * I.hdeg O₁ i + 2 * I.ldeg O₁ i := rfl
        omega
      have hj' : I.doubledVal O' j = I.doubledVal O₁ j + 1 := by
        rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg j = I.heavyDoubled * I.hdeg O₁ j + I.heavyDoubled := by
          rw [hHO'j', mul_add, mul_one]
        omega
      have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
          I.doubledVal O' k = I.doubledVal O₁ k := by
        rw [hO'dv k, hHO'other' k hki hkj]
        simp only [c2, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      refine doubledProd_le_of_pair hij hoth ?_
      rw [hO₁_i, hi', hj']
      have : I.doubledVal O₁ j = twoX + 1 ∨ I.doubledVal O₁ j = twoX + 2 := by omega
      rcases this with h | h
      · rw [h]
        have hd : (twoX + 3) * (twoX + 1) + 1 = (twoX + 2) * (twoX + 1 + 1) := by ring
        omega
      · rw [h]
        have hd : (twoX + 3) * (twoX + 2) = (twoX + 2) * (twoX + 2 + 1) := by ring
        omega
  · -- Case 2: `hdeg O₁ i < hdeg A i` (`main.tex:872`).
    exact lemma_xo_upper_case2 hH hB hAcand hO hO₁hr hO₁_closest hHO₁_eq hO₁_hd_eq
      hdeg_eq_large hO₁_pos hO₁_range hiv hO₁_i hO₁_v hiS hi_gt

/-- Subcase 3 core of **Lemma `heavy-only x+1` (`main.tex:889`)**: augmenting the dual heavy
allocation `HO'` onto `O` when `O_j` is heavy-only of value `twoX + 2` and `O_i` has strictly
fewer heavy goods contradicts `IsClosestOptimal A O`. -/
private theorem heavy_only_subcase_O {B A O : BundleAllocation n m} {hn : 0 < n}
    (hAhr : I.IsHeavyRespecting A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn)
    (hO_pos : ∀ k : Fin n, 0 < I.doubledVal O k)
    {i j : Fin n} (hij : i ≠ j)
    (hk0_eq : (I.thresholdK0 (I.minDoubledVal B hn) - 1) * I.heavyDoubled =
      I.minDoubledVal B hn + 2)
    (hiO_hd_lt : I.hdeg O i < I.thresholdK0 (I.minDoubledVal B hn) - 1)
    (hiO_lo : I.minDoubledVal B hn - 1 ≤ I.doubledVal O i)
    (hiO_hi : I.doubledVal O i ≤ I.minDoubledVal B hn + 2)
    (hjO_dv : I.doubledVal O j = I.minDoubledVal B hn + 2)
    (hex_Om1 : ∃ u ∈ I.smallAgents B hn, I.doubledVal O u = I.minDoubledVal B hn - 1)
    (HO' : HeavyAlloc I)
    (hHO'i' : HO'.hdeg i = I.hdeg O i + 1)
    (hHO'j' : HO'.hdeg j + 1 = I.hdeg O j)
    (hHO'other' : ∀ k : Fin n, k ≠ i → k ≠ j → HO'.hdeg k = I.hdeg O k)
    (hdist_O : HO'.dist (HeavyAlloc.ofBundle A hAhr) <
      (HeavyAlloc.ofBundle O hO.1.1).dist (HeavyAlloc.ofBundle A hAhr)) : False := by
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_mul (d : ℕ) : (I.heavyDoubled * d) % 2 = d % 2 := by
    rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
  have hiO_hmul : I.heavyDoubled * I.hdeg O i + I.heavyDoubled ≤ twoX + 2 := by
    have h1 : I.heavyDoubled * (I.hdeg O i + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    rw [mul_add, mul_one] at h1; omega
  have hiO_dv_eq : I.doubledVal O i = I.heavyDoubled * I.hdeg O i + 2 * I.ldeg O i := rfl
  by_cases hiO2 : I.doubledVal O i = twoX + 2
  · have hiO_par : I.hdeg O i % 2 = (k₀ - 1) % 2 := by
      have h1 := hpar_mul (I.hdeg O i); have h2 := hpar_mul (k₀ - 1)
      have h3' : I.heavyDoubled * (k₀ - 1) = twoX + 2 := by rw [mul_comm]; exact hk0_eq
      omega
    have hiO_le3 : I.hdeg O i + 2 ≤ k₀ - 1 := by omega
    have hiO_hmul2 : I.heavyDoubled * I.hdeg O i + 2 * I.heavyDoubled ≤ twoX + 2 := by
      have h1 : I.heavyDoubled * (I.hdeg O i + 2) ≤ (k₀ - 1) * I.heavyDoubled := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hiO_le3
      rw [mul_add] at h1; omega
    have hiO_ld : I.q + 1 ≤ I.ldeg O i := by omega
    obtain ⟨u, _, huO⟩ := hex_Om1
    have hiu : i ≠ u := by intro h; subst h; omega
    have hju : j ≠ u := by intro h; subst h; omega
    let c2 : Fin n → ℕ := fun k =>
      if k = i then I.ldeg O i - I.q - 1
      else if k = j then I.ldeg O j + I.q
      else if k = u then I.ldeg O u + 1
      else I.ldeg O k
    have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
      rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
      exact sum_eq_of_eq_off_three hij hiu hju c2 (I.ldeg O)
        (fun k hki hkj hku => by simp [c2, hki, hkj, hku])
        (by simp [c2, hij.symm, hiu.symm, hju.symm]; omega)
    refine contra_optimal_of_recombine (hn := hn) hO.1 HO' c2 hsum_c2 fun O' hO'dv => ?_
    have hi' : I.doubledVal O' i = twoX + 1 := by
      rw [hO'dv i]; simp only [c2, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg i =
          I.heavyDoubled * I.hdeg O i + I.heavyDoubled := by rw [hHO'i', mul_add, mul_one]
      omega
    have hj' : I.doubledVal O' j = twoX + 1 := by
      rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
      have h1 : I.heavyDoubled * HO'.hdeg j + I.heavyDoubled =
          I.heavyDoubled * I.hdeg O j := by rw [← hHO'j', mul_add, mul_one]
      have h2 : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
      omega
    have hu' : I.doubledVal O' u = twoX + 1 := by
      have h1 := hO'dv u
      rw [hHO'other' u hiu.symm hju.symm] at h1
      simp only [c2, hiu.symm, hju.symm, ↓reduceIte] at h1
      have h2 : I.doubledVal O u = I.heavyDoubled * I.hdeg O u + 2 * I.ldeg O u := rfl
      omega
    have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) (hku : k ≠ u) :
        I.doubledVal O' k = I.doubledVal O k := by
      rw [hO'dv k, hHO'other' k hki hkj]
      simp only [c2, hki, hkj, hku, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
    refine doubledProd_lt_of_triple hij hiu hju (fun k _ _ _ => hO_pos k) hoth ?_
    rw [hiO2, hjO_dv, huO, hi', hj', hu']
    obtain ⟨t, ht⟩ : ∃ t, twoX = t + 1 := ⟨twoX - 1, by omega⟩
    rw [ht, show t + 1 - 1 = t by omega]
    have hdiff : (t + 1 + 2) * (t + 1 + 2) * t + (3 * t + 8) =
        (t + 1 + 1) * (t + 1 + 1) * (t + 1 + 1) := by ring
    omega
  · by_cases hiOm1 : I.doubledVal O i = twoX - 1
    · have hq1 : 1 ≤ I.q := I.hq
      have hiO_ld : I.q - 1 ≤ I.ldeg O i := by omega
      let c2 : Fin n → ℕ := fun k =>
        if k = i then I.ldeg O i - (I.q - 1)
        else if k = j then I.ldeg O j + (I.q - 1)
        else I.ldeg O k
      have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
        exact sum_eq_of_eq_off_two hij c2 (I.ldeg O)
          (fun k hki hkj => by simp [c2, hki, hkj]) (by simp [c2, hij.symm]; omega)
      refine contra_closestOptimal_of_recombine (hn := hn) hAhr hO HO' hdist_O
        c2 hsum_c2 fun O' hO'dv => ?_
      have hi' : I.doubledVal O' i = twoX + 2 := by
        rw [hO'dv i]; simp only [c2, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg i =
            I.heavyDoubled * I.hdeg O i + I.heavyDoubled := by rw [hHO'i', mul_add, mul_one]
        omega
      have hj' : I.doubledVal O' j = twoX - 1 := by
        rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg j + I.heavyDoubled =
            I.heavyDoubled * I.hdeg O j := by rw [← hHO'j', mul_add, mul_one]
        have h2 : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
        omega
      have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
          I.doubledVal O' k = I.doubledVal O k := by
        rw [hO'dv k, hHO'other' k hki hkj]
        simp only [c2, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      refine doubledProd_le_of_pair hij hoth ?_
      rw [hiOm1, hjO_dv, hi', hj', mul_comm]
    · have hiO_ld : I.q ≤ I.ldeg O i := by
        by_cases hiO0 : I.doubledVal O i = twoX
        · have hiO_par : I.hdeg O i % 2 = (k₀ - 1) % 2 := by
            have h1 := hpar_mul (I.hdeg O i); have h2 := hpar_mul (k₀ - 1)
            have h3' : I.heavyDoubled * (k₀ - 1) = twoX + 2 := by rw [mul_comm]; exact hk0_eq
            omega
          have hiO_le3 : I.hdeg O i + 2 ≤ k₀ - 1 := by omega
          have hmul2 : I.heavyDoubled * I.hdeg O i + 2 * I.heavyDoubled ≤ twoX + 2 := by
            have h1 : I.heavyDoubled * (I.hdeg O i + 2) ≤ (k₀ - 1) * I.heavyDoubled := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ hiO_le3
            rw [mul_add] at h1; omega
          omega
        · omega
      let c2 : Fin n → ℕ := fun k =>
        if k = i then I.ldeg O i - I.q
        else if k = j then I.ldeg O j + I.q
        else I.ldeg O k
      have hsum_c2 : ∑ k : Fin n, c2 k = I.lightGoods.card := by
        rw [← I.sum_ldeg_eq_card_lightGoods hO.1.1.1]
        exact sum_eq_of_eq_off_two hij c2 (I.ldeg O)
          (fun k hki hkj => by simp [c2, hki, hkj]) (by simp [c2, hij.symm]; omega)
      refine contra_closestOptimal_of_recombine (hn := hn) hAhr hO HO' hdist_O
        c2 hsum_c2 fun O' hO'dv => ?_
      have hi' : I.doubledVal O' i = I.doubledVal O i + 1 := by
        rw [hO'dv i]; simp only [c2, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg i =
            I.heavyDoubled * I.hdeg O i + I.heavyDoubled := by rw [hHO'i', mul_add, mul_one]
        omega
      have hj' : I.doubledVal O' j = twoX + 1 := by
        rw [hO'dv j]; simp only [c2, hij.symm, ↓reduceIte]
        have h1 : I.heavyDoubled * HO'.hdeg j + I.heavyDoubled =
            I.heavyDoubled * I.hdeg O j := by rw [← hHO'j', mul_add, mul_one]
        have h2 : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
        omega
      have hoth (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
          I.doubledVal O' k = I.doubledVal O k := by
        rw [hO'dv k, hHO'other' k hki hkj]
        simp only [c2, hki, hkj, ↓reduceIte, HalfIntInstance.doubledVal_eq_mul_add]
      refine doubledProd_le_of_pair hij hoth ?_
      rw [hjO_dv, hi', hj']
      have : I.doubledVal O i = twoX ∨ I.doubledVal O i = twoX + 1 := by omega
      rcases this with h | h
      · rw [h]
        have hd : twoX * (twoX + 2) + 1 = (twoX + 1) * (twoX + 1) := by ring
        omega
      · rw [h]
        have hd : (twoX + 1) * (twoX + 2) = (twoX + 1 + 1) * (twoX + 1) := by ring
        omega

/-- **Lemma `heavy-only x+1` (`main.tex:876–879`)**:
1. Every heavy-only bundle of value `x + 1` in `A` is also heavy-only of value `x + 1` in `O`.
2. If all bundles in `A_1` are heavy-only, then `A` is optimal. -/
theorem lemma_heavy_only_x_plus_one {H : HeavyAlloc I} {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsPhase2Output H B hn A) (hO : I.IsClosestOptimal A O)
    (htwoX : 0 < I.minDoubledVal B hn) :
    (∀ i ∈ I.smallAgents B hn,
      I.doubledVal A i = I.minDoubledVal B hn + 2 → I.ldeg A i = 0 →
      I.doubledVal O i = I.minDoubledVal B hn + 2 ∧ I.ldeg O i = 0) ∧
    ((∀ i ∈ I.smallAgents B hn,
      I.doubledVal A i = I.minDoubledVal B hn + 2 → I.ldeg A i = 0) → I.IsNSWOptimal A) := by
  have ⟨hH, hB, hAcand, hAhalf, hAlight⟩ := hA
  set twoX := I.minDoubledVal B hn
  set k₀ := I.thresholdK0 twoX
  have hk0_pos : 1 ≤ k₀ := I.thresholdK0_pos twoX
  have hk0_pred : (k₀ - 1) * I.heavyDoubled ≤ twoX + 2 := I.thresholdK0_pred_mul_le twoX
  have hhd_def : I.heavyDoubled = 2 * I.q + 1 := rfl
  have h3 : 3 ≤ I.heavyDoubled := I.three_le_heavyDoubled
  obtain ⟨_, hO_pos⟩ := doubledVal_pos_of_isNSWOptimal hB.1 hO.1 htwoX
  have hsmallO_hd : ∀ i ∈ I.smallAgents B hn, I.hdeg O i ≤ k₀ - 1 :=
    (lemma_agree_on_heavy hA hO htwoX).2
  have hagreeL : ∀ v ∈ I.largeAgents B hn, A.bundle v = O.bundle v :=
    (lemma_agree_on_large hA hO htwoX).2
  have hxo := (lemma_xo hA hO htwoX).2
  have hsmallA_hd : ∀ i ∈ I.smallAgents B hn, I.hdeg A i < k₀ :=
    (candidate_heavy_invariants hH hB hAcand).1
  set HA := HeavyAlloc.ofBundle A hAcand.1
  set HO := HeavyAlloc.ofBundle O hO.1.1
  -- Part 1:
  have hpart1 : ∀ i ∈ I.smallAgents B hn,
      I.doubledVal A i = twoX + 2 → I.ldeg A i = 0 →
      I.doubledVal O i = twoX + 2 ∧ I.ldeg O i = 0 := by
    intro i hiS hiA_dv hiA_ld0
    -- First deduce `I.hdeg A i = k₀ - 1` and `(k₀ - 1) * I.heavyDoubled = twoX + 2`.
    have hiA_hd_le : I.hdeg A i ≤ k₀ - 1 := by have := hsmallA_hd i hiS; omega
    have hiA_hmul : I.heavyDoubled * I.hdeg A i = twoX + 2 := by
      have : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl; omega
    have hiA_hd_eq : I.hdeg A i = k₀ - 1 := by
      by_contra hne
      have hle2 : I.hdeg A i + 1 ≤ k₀ - 1 := by omega
      have h1 : I.heavyDoubled * (I.hdeg A i + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hle2
      rw [mul_add, mul_one] at h1; omega
    have hk0_eq : (k₀ - 1) * I.heavyDoubled = twoX + 2 := by
      rw [← hiA_hd_eq, mul_comm]; exact hiA_hmul
    -- If `A` is already optimal, `O^H = A^H`, so `hdeg O i = k₀ - 1` forces `O_i` heavy-only.
    by_cases hAopt : I.IsNSWOptimal A
    · have hdist0 : I.heavyDist A O = 0 := by
        have h1 := hO.2 A hAopt
        have h2 : I.heavyDist A A = 0 := by
          rw [← HeavyAlloc.ofBundle_dist hAcand.1 hAcand.1]; simp [HeavyAlloc.dist_eq_card]
        omega
      have hHO_eq_HA : HO = HA := by
        rw [← HeavyAlloc.ofBundle_dist hAcand.1 hO.1.1, HeavyAlloc.dist_eq_card,
          Finset.card_eq_zero,
          Finset.filter_eq_empty_iff] at hdist0
        exact HeavyAlloc.ext <| funext fun g => by
          by_contra hne; exact hdist0 (Finset.mem_univ g) (Ne.symm hne)
      have hiO_hd : I.hdeg O i = k₀ - 1 := by
        rw [← HeavyAlloc.ofBundle_hdeg hO.1.1]
        change HO.hdeg i = k₀ - 1
        rw [hHO_eq_HA, HeavyAlloc.ofBundle_hdeg hAcand.1, hiA_hd_eq]
      have hO_le := (hxo i hiS).2
      have : I.doubledVal O i = I.heavyDoubled * I.hdeg O i + 2 * I.ldeg O i := rfl
      rw [hiO_hd, mul_comm] at this
      omega
    -- Now `A` is suboptimal! Hence:
    -- (a) `O` has a bundle in `N_s` of value `twoX - 1` (else `O` is a Phase 2 candidate,
    -- contradicting `lemma_less_more` + Property (3) of `A`), and
    -- (b) `A` has a bundle in `N_s` of value `twoX` (else `A` is balanced on `N_s`, optimal).
    have hlm := lemma_less_more hA hO htwoX hAopt
    have hex_Om1 : ∃ u ∈ I.smallAgents B hn, I.doubledVal O u = twoX - 1 := by
      by_contra hno
      push Not at hno
      have hOcand : I.IsSmallBundleCandidate B hn O := by
        refine ⟨hO.1.1, fun v hv => (hagreeL v hv).symm.trans (hAcand.2.1 v hv), fun v hv => ?_⟩
        have ⟨hlo, hhi⟩ := hxo v hv
        have hne := hno v hv
        omega
      have := hAhalf O hOcand
      omega
    have hex_A0 : ∃ v₀ ∈ I.smallAgents B hn, I.doubledVal A v₀ = twoX := by
      by_contra hno
      push Not at hno
      have hbal : ∀ a ∈ I.smallAgents B hn, ∀ b ∈ I.smallAgents B hn,
          I.doubledVal A a ≤ I.doubledVal A b + 1 := fun a ha b hb => by
        have ⟨ha1, ha2⟩ := hAcand.2.2 a ha
        have ⟨hb1, hb2⟩ := hAcand.2.2 b hb
        have hna := hno a ha; have hnb := hno b hb; omega
      have hsum_small := sum_doubledVal_smallAgents_eq hAcand.1 hO.1.1 hagreeL
      have hprod_le := prod_le_of_balanced_nat (I.smallAgents B hn)
        (I.doubledVal A) (I.doubledVal O) hsum_small hbal
      have hprod_split (X : BundleAllocation n m) :
          I.doubledProd X = (∏ v ∈ I.smallAgents B hn, I.doubledVal X v) *
            (∏ v ∈ I.largeAgents B hn, I.doubledVal X v) := by
        simp only [HalfIntInstance.doubledProd_eq_prod]
        rw [← Finset.prod_union (I.disjoint_smallAgents_largeAgents B hn),
          I.smallAgents_union_largeAgents B hn]
      have hprodL_eq : ∏ v ∈ I.largeAgents B hn, I.doubledVal A v =
          ∏ v ∈ I.largeAgents B hn, I.doubledVal O v :=
        Finset.prod_congr rfl fun v hv => by
          simp only [HalfIntInstance.doubledVal_eq_mul_add, HalfIntInstance.hdeg_eq_card,
            HalfIntInstance.ldeg_eq_card,
            hagreeL v hv]
      have hfull_le : I.doubledProd O ≤ I.doubledProd A := by
        rw [hprod_split O, hprod_split A, ← hprodL_eq]
        exact Nat.mul_le_mul_right _ hprod_le
      apply hAopt
      exact ⟨hAcand.1, fun X hX => le_trans (hO.1.2 X hX)
        ((I.nsw_le_nsw_iff_doubledProd_le hn hO.1.1 hAcand.1).2 hfull_le)⟩
    -- Assume for contradiction `¬ (doubledVal O i = twoX + 2 ∧ ldeg O i = 0)`.
    by_contra hbad
    have hiO_hd_lt : I.hdeg O i < k₀ - 1 := by
      have hle := hsmallO_hd i hiS
      by_contra hge
      have heq : I.hdeg O i = k₀ - 1 := by omega
      have hO_le := (hxo i hiS).2
      have : I.doubledVal O i = I.heavyDoubled * I.hdeg O i + 2 * I.ldeg O i := rfl
      rw [heq, mul_comm] at this
      exact hbad ⟨by omega, by omega⟩
    have hi_gt' : HO.hdeg i < HA.hdeg i := by
      rw [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg]; omega
    obtain ⟨j, HA', hj_lt', hHA'i, hHA'j, hHA'other, hHA'dist, hor⟩ :=
      exists_symDiff_path_of_gt HA HO hi_gt'
    obtain ⟨HO', hsum_deg, hHO'dist, _, hkeep_eq⟩ := symDiff_dual_heavyAlloc HA HO HA' hor
    have hj_lt : I.hdeg A j < I.hdeg O j := by
      rwa [HeavyAlloc.ofBundle_hdeg, HeavyAlloc.ofBundle_hdeg] at hj_lt'
    have hjS : j ∈ I.smallAgents B hn := by
      by_contra hnotS
      have hjL : j ∈ I.largeAgents B hn := by
        simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
        omega
      have : I.hdeg A j = I.hdeg O j := by simp only [HalfIntInstance.hdeg_eq_card, hagreeL j hjL]
      omega
    have hij : i ≠ j := by intro h; subst h; omega
    have hjO_le : I.hdeg O j ≤ k₀ - 1 := hsmallO_hd j hjS
    have hjA_le2 : I.hdeg A j + 1 ≤ k₀ - 1 := by omega
    -- `HA'` preserves all large-agent heavy goods (since `HA` and `HO` agree on `largeAgents`).
    have hHA'_large (g : { g : Fin m // I.IsHeavyGood g })
        (hg : HA.owner g ∈ I.largeAgents B hn) : HA'.owner g = HA.owner g := by
      have hEq : HA.owner g = HO.owner g := by
        have hmemA : g.1 ∈ A.bundle (HA.owner g) := HeavyAlloc.ofBundle_owner_mem hAcand.1 g
        have hmemO : g.1 ∈ O.bundle (HA.owner g) := (hagreeL _ hg) ▸ hmemA
        exact ((HeavyAlloc.ofBundle_owner_eq_iff hO.1.1 g (HA.owner g)).2 hmemO).symm
      exact (hkeep_eq g hEq).1
    have hHA'_agree_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle A hAcand.1).owner g ∉ I.smallAgents B hn →
        HA'.owner g = (HeavyAlloc.ofBundle A hAcand.1).owner g := by
      intro g hg
      have hg' : HA.owner g ∉ I.smallAgents B hn := hg
      have hgL : HA.owner g ∈ I.largeAgents B hn := by
        simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hg' ⊢; omega
      exact hHA'_large g hgL
    have hHA'_agree_in : ∀ g : { g : Fin m // I.IsHeavyGood g },
        (HeavyAlloc.ofBundle A hAcand.1).owner g ∈ I.smallAgents B hn →
        HA'.owner g ∈ I.smallAgents B hn := by
      intro g hg
      rcases hor g with h1 | h2
      · rw [h1]; exact hg
      · rw [h2]
        by_contra hnotS
        have hOL : HO.owner g ∈ I.largeAgents B hn := by
          simp only [HalfIntInstance.mem_smallAgents, HalfIntInstance.mem_largeAgents] at hnotS ⊢
          omega
        have hmemO : g.1 ∈ O.bundle (HO.owner g) := HeavyAlloc.ofBundle_owner_mem hO.1.1 g
        have hmemA : g.1 ∈ A.bundle (HO.owner g) := (hagreeL _ hOL).symm ▸ hmemO
        have hEq : HA.owner g = HO.owner g :=
          (HeavyAlloc.ofBundle_owner_eq_iff hAcand.1 g (HO.owner g)).2 hmemA
        have : HA.owner g ∈ I.largeAgents B hn := hEq.symm ▸ hOL
        exact Finset.disjoint_left.1 (I.disjoint_smallAgents_largeAgents B hn) hg this
    -- Helper: build a Phase 2 small-bundle candidate `A'` from `HA'` and target doubled values
    -- `t` on `N_s` via `recombine_on_subset`!
    have hbuild_A' (t : Fin n → ℕ)
        (ht_sum : ∑ v ∈ I.smallAgents B hn, t v = ∑ v ∈ I.smallAgents B hn, I.doubledVal A v)
        (ht_range : ∀ v ∈ I.smallAgents B hn, twoX ≤ t v ∧ t v ≤ twoX + 2)
        (ht_feas : ∀ v ∈ I.smallAgents B hn,
          I.heavyDoubled * HA'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0) :
        ∃ A' : BundleAllocation n m,
          I.IsSmallBundleCandidate B hn A' ∧
          (∀ v ∈ I.smallAgents B hn, I.doubledVal A' v = t v) ∧
          (∀ v ∈ I.smallAgents B hn, I.hdeg A' v = HA'.hdeg v) := by
      obtain ⟨A', hA'hr, hA'out, _, hA'hdeg, hA'dv⟩ :=
        recombine_on_subset hAcand.1 HA' hHA'_agree_out hHA'_agree_in t ht_sum ht_feas
      refine ⟨A', ⟨hA'hr, fun v hvL => ?_, fun v hvS => ?_⟩, hA'dv, fun v _ => hA'hdeg v⟩
      · have hvNotS : v ∉ I.smallAgents B hn :=
          Finset.disjoint_right.1 (I.disjoint_smallAgents_largeAgents B hn) hvL
        exact (hA'out v hvNotS).trans (hAcand.2.1 v hvL)
      · rw [hA'dv v hvS]; exact ht_range v hvS
    have hHA'i' : HA'.hdeg i + 1 = I.hdeg A i := by
      rwa [HeavyAlloc.ofBundle_hdeg] at hHA'i
    have hHA'j' : HA'.hdeg j = I.hdeg A j + 1 := by
      rwa [HeavyAlloc.ofBundle_hdeg] at hHA'j
    have hHA'other' (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : HA'.hdeg k = I.hdeg A k := by
      rw [hHA'other k hki hkj, HeavyAlloc.ofBundle_hdeg]
    have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
    have hpar_mul (d : ℕ) : (I.heavyDoubled * d) % 2 = d % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    have hpar_A (k : Fin n) : I.doubledVal A k % 2 = I.hdeg A k % 2 := by
      have : I.doubledVal A k = I.heavyDoubled * I.hdeg A k + 2 * I.ldeg A k := rfl
      have := hpar_mul (I.hdeg A k); omega
    have hHA'i_mul : I.heavyDoubled * HA'.hdeg i + I.heavyDoubled = twoX + 2 := by
      have : I.heavyDoubled * (HA'.hdeg i + 1) = I.heavyDoubled * I.hdeg A i := by rw [hHA'i']
      rw [mul_add, mul_one] at this; omega
    have hHA'j_mul : I.heavyDoubled * HA'.hdeg j ≤ twoX + 2 := by
      have : I.heavyDoubled * HA'.hdeg j ≤ (k₀ - 1) * I.heavyDoubled := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    -- Split on `I.doubledVal A j ∈ {twoX, twoX + 1, twoX + 2}`!
    have ⟨hjA_lo, hjA_hi⟩ := hAcand.2.2 j hjS
    by_cases hjA0 : I.doubledVal A j = twoX
    · -- Subcase 1a (`w_j^A = x`): set `t i = t j = twoX + 1`, increasing `halfCount` by 2!
      let t : Fin n → ℕ := fun v => if v = i ∨ v = j then twoX + 1 else I.doubledVal A v
      have ht_sum : ∑ v ∈ I.smallAgents B hn, t v = ∑ v ∈ I.smallAgents B hn, I.doubledVal A v := by
        have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
            f i + f j + ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, f v := by
          have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
          rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj']; omega
        rw [hexp t, hexp (I.doubledVal A)]
        have hrest : ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, t v =
            ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, I.doubledVal A v :=
          Finset.sum_congr rfl fun v hv => by
            have hvj := (Finset.mem_erase.1 hv).1
            have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
            simp [t, hvi, hvj]
        rw [hrest]; simp [t]; omega
      have ht_feas (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
          I.heavyDoubled * HA'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
        rcases eq_or_ne i v with rfl | hiv
        · simp only [t, true_or, ↓reduceIte]
          have := hpar_mul (HA'.hdeg i); have := hpar_A i; omega
        · rcases eq_or_ne j v with rfl | hjv
          · simp only [t, or_true, ↓reduceIte]
            have hpar_j := hpar_A j; have hpar_i := hpar_A i
            have hle2 : HA'.hdeg j + 1 ≤ k₀ - 1 := by omega
            have hmul : I.heavyDoubled * (HA'.hdeg j + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ hle2
            rw [mul_add, mul_one] at hmul
            have := hpar_mul (HA'.hdeg j); omega
          · simp only [t, hiv.symm, hjv.symm, or_self, ↓reduceIte,
              hHA'other' v hiv.symm hjv.symm]
            have : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl; omega
      obtain ⟨A', hA'cand, hA'dv, _⟩ := hbuild_A' t ht_sum (fun v hv => by
        dsimp only [t]; split_ifs
        · omega
        · exact hAcand.2.2 v hv) ht_feas
      have hssub : (I.smallAgents B hn).filter (fun v => I.doubledVal A v = twoX + 1) ⊂
          (I.smallAgents B hn).filter (fun v => I.doubledVal A' v = twoX + 1) := by
        refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2
          ⟨i, Finset.mem_filter.2 ⟨hiS, by rw [hA'dv i hiS]; simp [t]⟩,
            fun hm => by have := (Finset.mem_filter.1 hm).2; omega⟩
        have hvS := (Finset.mem_filter.1 hv).1
        have hvd := (Finset.mem_filter.1 hv).2
        refine Finset.mem_filter.2 ⟨hvS, ?_⟩
        rw [hA'dv v hvS]; dsimp only [t]
        split_ifs
        · rfl
        · exact hvd
      have hlt_half : I.halfCount B hn A < I.halfCount B hn A' := Finset.card_lt_card hssub
      have := hAhalf A' hA'cand; omega
    · by_cases hjA1 : I.doubledVal A j = twoX + 2
      · -- Subcase 1b (`w_j^A = x + 1`): pick `v₀ ∈ A_0`, set `t i = t j = twoX + 1`.
        obtain ⟨v₀, hv₀S, hv₀A⟩ := hex_A0
        have hiv₀ : i ≠ v₀ := by intro h; subst h; omega
        have hjv₀ : j ≠ v₀ := by intro h; subst h; omega
        let t : Fin n → ℕ := fun v =>
          if v = i ∨ v = j then twoX + 1
          else if v = v₀ then twoX + 2
          else I.doubledVal A v
        have ht_sum : ∑ v ∈ I.smallAgents B hn, t v =
            ∑ v ∈ I.smallAgents B hn, I.doubledVal A v := by
          have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
              f i + f j + f v₀ + ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase v₀, f v := by
            have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
            have hv₀' : v₀ ∈ ((I.smallAgents B hn).erase i).erase j :=
              Finset.mem_erase.2 ⟨hjv₀.symm, Finset.mem_erase.2 ⟨hiv₀.symm, hv₀S⟩⟩
            rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj',
              ← Finset.add_sum_erase _ f hv₀']; omega
          rw [hexp t, hexp (I.doubledVal A)]
          have hrest : ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase v₀, t v =
              ∑ v ∈ (((I.smallAgents B hn).erase i).erase j).erase v₀, I.doubledVal A v :=
            Finset.sum_congr rfl fun v hv => by
              have hvv₀ := (Finset.mem_erase.1 hv).1
              have hvj := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
              have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).2).1
              simp [t, hvi, hvj, hvv₀]
          rw [hrest]; simp [t, hiv₀.symm, hjv₀.symm]; omega
        have ht_feas (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
            I.heavyDoubled * HA'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
          rcases eq_or_ne i v with rfl | hiv
          · simp only [t, true_or, ↓reduceIte]
            have := hpar_mul (HA'.hdeg i); have := hpar_A i; omega
          · rcases eq_or_ne j v with rfl | hjv
            · simp only [t, or_true, ↓reduceIte]
              have hpar_j := hpar_A j; have hpar_i := hpar_A i
              have hle2 : HA'.hdeg j + 1 ≤ k₀ - 1 := by omega
              have hmul : I.heavyDoubled * (HA'.hdeg j + 1) ≤ (k₀ - 1) * I.heavyDoubled := by
                rw [mul_comm]; exact Nat.mul_le_mul_right _ hle2
              rw [mul_add, mul_one] at hmul
              have := hpar_mul (HA'.hdeg j); omega
            · rcases eq_or_ne v₀ v with rfl | hv₀v
              · simp only [t, hiv.symm, hjv.symm, or_self, ↓reduceIte,
                  hHA'other' v₀ hiv.symm hjv.symm]
                have : I.doubledVal A v₀ = I.heavyDoubled * I.hdeg A v₀ + 2 * I.ldeg A v₀ := rfl
                omega
              · simp only [t, hiv.symm, hjv.symm, hv₀v.symm, or_self, ↓reduceIte,
                  hHA'other' v hiv.symm hjv.symm]
                have : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl; omega
        obtain ⟨A', hA'cand, hA'dv, _⟩ := hbuild_A' t ht_sum (fun v hv => by
          dsimp only [t]; split_ifs
          · omega
          · omega
          · exact hAcand.2.2 v hv) ht_feas
        have hssub : (I.smallAgents B hn).filter (fun v => I.doubledVal A v = twoX + 1) ⊂
            (I.smallAgents B hn).filter (fun v => I.doubledVal A' v = twoX + 1) := by
          refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2
            ⟨i, Finset.mem_filter.2 ⟨hiS, by rw [hA'dv i hiS]; simp [t]⟩,
              fun hm => by have := (Finset.mem_filter.1 hm).2; omega⟩
          have hvS := (Finset.mem_filter.1 hv).1
          have hvd := (Finset.mem_filter.1 hv).2
          refine Finset.mem_filter.2 ⟨hvS, ?_⟩
          rw [hA'dv v hvS]; dsimp only [t]
          split_ifs with h1 h2
          · rfl
          · subst h2; omega
          · exact hvd
        have hlt_half : I.halfCount B hn A < I.halfCount B hn A' := Finset.card_lt_card hssub
        have := hAhalf A' hA'cand; omega
      · -- Subcase 2 & 3: `I.doubledVal A j = twoX + 1`.
        have hjA_half : I.doubledVal A j = twoX + 1 := by omega
        by_cases hj_extra_light : I.q + 1 ≤ I.ldeg A j
        · -- Subcase 2 (`main.tex:886`): swap values of `i` and `j` on `HA'` (more light `x+1`).
          let t : Fin n → ℕ := fun v =>
            if v = i then twoX + 1
            else if v = j then twoX + 2
            else I.doubledVal A v
          have ht_sum : ∑ v ∈ I.smallAgents B hn, t v =
              ∑ v ∈ I.smallAgents B hn, I.doubledVal A v := by
            have hexp (f : Fin n → ℕ) : ∑ v ∈ I.smallAgents B hn, f v =
                f i + f j + ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, f v := by
              have hj' : j ∈ (I.smallAgents B hn).erase i := Finset.mem_erase.2 ⟨hij.symm, hjS⟩
              rw [← Finset.add_sum_erase _ f hiS, ← Finset.add_sum_erase _ f hj']; omega
            rw [hexp t, hexp (I.doubledVal A)]
            have hrest : ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, t v =
                ∑ v ∈ ((I.smallAgents B hn).erase i).erase j, I.doubledVal A v :=
              Finset.sum_congr rfl fun v hv => by
                have hvj := (Finset.mem_erase.1 hv).1
                have hvi := (Finset.mem_erase.1 (Finset.mem_erase.1 hv).2).1
                simp [t, hvi, hvj]
            rw [hrest]; simp [t, hij.symm]; omega
          have ht_feas (v : Fin n) (hv : v ∈ I.smallAgents B hn) :
              I.heavyDoubled * HA'.hdeg v ≤ t v ∧ (t v - I.heavyDoubled * HA'.hdeg v) % 2 = 0 := by
            rcases eq_or_ne i v with rfl | hiv
            · simp only [t, ↓reduceIte]
              have := hpar_mul (HA'.hdeg i); have := hpar_A i; omega
            · rcases eq_or_ne j v with rfl | hjv
              · simp only [t, hij.symm, ↓reduceIte]
                have := hpar_mul (HA'.hdeg j); have := hpar_A j; omega
              · simp only [t, hiv.symm, hjv.symm, ↓reduceIte, hHA'other' v hiv.symm hjv.symm]
                have : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl; omega
          obtain ⟨A', hA'cand, hA'dv, hA'hd⟩ := hbuild_A' t ht_sum (fun v hv => by
            dsimp only [t]; split_ifs
            · omega
            · omega
            · exact hAcand.2.2 v hv) ht_feas
          have hhalf_eq : I.halfCount B hn A' = I.halfCount B hn A := by
            simp only [HalfIntInstance.halfCount_eq_card]
            have h1 : (I.smallAgents B hn).filter (fun v => I.doubledVal A' v = twoX + 1) =
                insert i (((I.smallAgents B hn).filter
                  (fun v => I.doubledVal A v = twoX + 1)).erase j) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hvS, hvd⟩
                rw [hA'dv v hvS] at hvd
                rcases eq_or_ne i v with rfl | hiv
                · exact Or.inl rfl
                · rcases eq_or_ne j v with rfl | hjv
                  · simp only [t, hij.symm, ↓reduceIte] at hvd; omega
                  · simp only [t, hiv.symm, hjv.symm, ↓reduceIte] at hvd
                    exact Or.inr ⟨hjv.symm, hvS, hvd⟩
              · rintro (hvi | ⟨hvj, hvS, hvd⟩)
                · rw [hvi]; exact ⟨hiS, by rw [hA'dv i hiS]; simp [t]⟩
                · refine ⟨hvS, ?_⟩
                  rw [hA'dv v hvS]
                  have hvi : v ≠ i := by intro h; subst h; omega
                  simp [t, hvi, hvj, hvd]
            have hi_not : i ∉ ((I.smallAgents B hn).filter
                (fun v => I.doubledVal A v = twoX + 1)).erase j := by
              simp only [Finset.mem_erase, Finset.mem_filter]; omega
            have hj_mem : j ∈ (I.smallAgents B hn).filter
                (fun v => I.doubledVal A v = twoX + 1) :=
              Finset.mem_filter.2 ⟨hjS, hjA_half⟩
            change ((I.smallAgents B hn).filter fun v => I.doubledVal A' v = twoX + 1).card =
              ((I.smallAgents B hn).filter fun v => I.doubledVal A v = twoX + 1).card
            rw [h1, Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hj_mem]
            have : 0 < ((I.smallAgents B hn).filter
                (fun v => I.doubledVal A v = twoX + 1)).card := Finset.card_pos.2 ⟨j, hj_mem⟩
            omega
          have hj_A'_ld : 0 < I.ldeg A' j := by
            have hdvj : I.doubledVal A' j = twoX + 2 := by rw [hA'dv j hjS]; simp [t, hij.symm]
            have hhdj : I.hdeg A' j = I.hdeg A j + 1 := by rw [hA'hd j hjS, hHA'j']
            have h1 : I.doubledVal A' j = I.heavyDoubled * I.hdeg A' j + 2 * I.ldeg A' j := rfl
            have h2 : I.doubledVal A j = I.heavyDoubled * I.hdeg A j + 2 * I.ldeg A j := rfl
            rw [hhdj, mul_add, mul_one] at h1
            omega
          have hssub_light : (I.smallAgents B hn).filter
              (fun v => I.doubledVal A v = twoX + 2 ∧ 0 < I.ldeg A v) ⊂
              (I.smallAgents B hn).filter
              (fun v => I.doubledVal A' v = twoX + 2 ∧ 0 < I.ldeg A' v) := by
            refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2
              ⟨j, Finset.mem_filter.2 ⟨hjS, by rw [hA'dv j hjS]; simp [t, hij.symm], hj_A'_ld⟩,
                fun hm => by have := (Finset.mem_filter.1 hm).2.1; omega⟩
            have hvS := (Finset.mem_filter.1 hv).1
            have ⟨hvd, hvld⟩ := (Finset.mem_filter.1 hv).2
            have hvi : v ≠ i := by intro h; subst h; omega
            have hvj : v ≠ j := by intro h; subst h; omega
            refine Finset.mem_filter.2 ⟨hvS, ?_, ?_⟩
            · rw [hA'dv v hvS]; simp [t, hvi, hvj, hvd]
            · have h1 : I.doubledVal A' v = I.heavyDoubled * I.hdeg A' v + 2 * I.ldeg A' v := rfl
              have h2 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
              have h3' : I.doubledVal A' v = I.doubledVal A v := by
                rw [hA'dv v hvS]; simp [t, hvi, hvj]
              have h4' : I.hdeg A' v = I.hdeg A v := by
                rw [hA'hd v hvS, hHA'other' v hvi hvj]
              rw [h3', h4'] at h1
              omega
          have hlt_light : I.lightTopCount B hn A < I.lightTopCount B hn A' :=
            Finset.card_lt_card hssub_light
          have := hAlight A' hA'cand hhalf_eq
          omega
        · -- Subcase 3 (`main.tex:889`): `ldeg A j ≤ I.q` forces `hdeg A j = k₀ - 2`,
          -- `hdeg O j = k₀ - 1`, and `O_j` is heavy-only of value `twoX + 2`!
          have hjA_hd_eq : I.hdeg A j = k₀ - 2 := by
            have h1 : I.doubledVal A j = I.heavyDoubled * I.hdeg A j + 2 * I.ldeg A j := rfl
            by_contra hne
            have hle3 : I.hdeg A j + 2 ≤ k₀ - 1 := by omega
            have hmul : I.heavyDoubled * (I.hdeg A j + 2) ≤ (k₀ - 1) * I.heavyDoubled := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ hle3
            rw [mul_add] at hmul; omega
          have hjO_hd_eq : I.hdeg O j = k₀ - 1 := by omega
          have hjO_dv : I.doubledVal O j = twoX + 2 := by
            have h1 : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
            have h2 := (hxo j hjS).2
            rw [hjO_hd_eq, mul_comm] at h1; omega
          have hjO_ld0 : I.ldeg O j = 0 := by
            have h1 : I.doubledVal O j = I.heavyDoubled * I.hdeg O j + 2 * I.ldeg O j := rfl
            rw [hjO_hd_eq, mul_comm] at h1; omega
          -- Now augment the dual `HO'` onto `O`!
          have hHO'i' : HO'.hdeg i = I.hdeg O i + 1 := by
            have h1 := hsum_deg i
            rw [HeavyAlloc.ofBundle_hdeg hO.1.1, HeavyAlloc.ofBundle_hdeg hAcand.1] at h1; omega
          have hHO'j' : HO'.hdeg j + 1 = I.hdeg O j := by
            have h1 := hsum_deg j
            rw [HeavyAlloc.ofBundle_hdeg hO.1.1, HeavyAlloc.ofBundle_hdeg hAcand.1] at h1; omega
          have hHO'other' (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : HO'.hdeg k = I.hdeg O k := by
            have h1 := hsum_deg k
            have h2 := hHA'other k hki hkj
            rw [HeavyAlloc.ofBundle_hdeg hO.1.1] at h1
            omega
          have hdist_O : HO'.dist (HeavyAlloc.ofBundle A hAcand.1) <
              (HeavyAlloc.ofBundle O hO.1.1).dist (HeavyAlloc.ofBundle A hAcand.1) := by
            rw [hHO'dist]
            have hsym (K₁ K₂ : HeavyAlloc I) : K₁.dist K₂ = K₂.dist K₁ := by
              simp only [HeavyAlloc.dist_eq_card]; congr 1; ext x; simp [ne_comm]
            rw [hsym HO HA]; exact hHA'dist
          exact heavy_only_subcase_O hAcand.1 hO htwoX hO_pos hij hk0_eq hiO_hd_lt
            (hxo i hiS).1 (hxo i hiS).2 hjO_dv hex_Om1 HO' hHO'i' hHO'j' hHO'other' hdist_O
  -- Part 2: if all bundles in `A_1` are heavy-only, `A_1 ⊆ O_1`, contradicting `lemma_less_more`.
  refine ⟨hpart1, fun hall_ho => ?_⟩
  by_contra hsubopt
  have hlt := (lemma_less_more hA hO htwoX hsubopt).2
  have hsub : (I.smallAgents B hn).filter (fun i => I.doubledVal A i = twoX + 2) ⊆
      (I.smallAgents B hn).filter (fun i => I.doubledVal O i = twoX + 2) := fun i hi => by
    have hiS := (Finset.mem_filter.1 hi).1
    have hiA := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨hiS, (hpart1 i hiS hiA (hall_ho i hiS hiA)).1⟩
  have hle := Finset.card_le_card hsub
  rw [HalfIntInstance.topCount_eq_card, HalfIntInstance.topCount_eq_card] at hlt
  change ((I.smallAgents B hn).filter fun i => I.doubledVal O i = twoX + 2).card <
    ((I.smallAgents B hn).filter fun i => I.doubledVal A i = twoX + 2).card at hlt
  omega

end SmallBundleStructure

end

end Papers.arxiv_2411_06924
