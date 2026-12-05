module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.HypercubeClaims
import Mathlib.Data.List.GetD

/-!
# Backward Direction of Hypercube 1-Switched RRP NP-Completeness (Theorem 12)

Extracts an exact cover of a valid `RXC3Scaled 2 12` instance from any yes-witness of
`hypercubeReduction μ x ∈ RRPHypercube μ`.

## Main results

* `Papers.arxiv_2401_13359.hypercube_backward`: soundness of `hypercubeReduction μ`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

private theorem hc_isValid_append_iff {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {u v : ℕ}
    {p q : List AugmentedStep} :
    FlowPath.IsValid G N u v (p ++ q) ↔
      FlowPath.IsValid G N u (FlowPath.endpoint u p) p ∧
      FlowPath.IsValid G N (FlowPath.endpoint u p) v q := by
  induction p generalizing u with
  | nil => simp
  | cons s rest ih =>
    simp only [List.cons_append, FlowPath.isValid_cons, FlowPath.endpoint_cons, ih, and_assoc]

private theorem hc_backward_assoc_eq {m j v : ℕ} (hm6 : 6 ≤ m) (hj_lt : j < 2 ^ m)
    (hv_lt_2 : v < 2 ^ (8 * m))
    (hall_t : ∀ t < 3, hcHamming m v (hcAssocClause m j t) = 1) :
    v = hcClause m j := by
  have hcl_lt := (hcClause_dist hj_lt).1
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8 * m
  · by_contra hdiff
    by_cases hk3 : 3 ≤ k
    · have hbit_eq : ∀ t < 3, (hcAssocClause m j t).testBit k = (hcClause m j).testBit k := by
        intro t ht; simp only [hcAssocClause_eq]
        rw [Nat.testBit_xor, Nat.testBit_two_pow,
          decide_eq_false (by omega : t ≠ k), Bool.xor_false]
      have h0_eq : v.testBit 0 = (hcAssocClause m j 0).testBit 0 := by
        by_contra h0
        have hsub : ({0, k} : Finset ℕ) ⊆ ((List.range (8 * m)).filter fun r =>
            v.testBit r != (hcAssocClause m j 0).testBit r).toFinset := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          rcases hr with rfl | rfl
          · refine ⟨by omega, ?_⟩
            revert h0
            cases v.testBit 0 <;> cases (hcAssocClause m j 0).testBit 0 <;> simp
          · refine ⟨hk, ?_⟩
            rw [hbit_eq 0 (by omega)]
            revert hdiff
            cases v.testBit r <;> cases (hcClause m j).testBit r <;> simp
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (by omega),
          List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h2
        have := hall_t 0 (by omega); simp only [hcHamming_eq] at this; omega
      have h0_eq' : v.testBit 0 = (hcAssocClause m j 1).testBit 0 := by
        by_contra h0
        have hsub : ({0, k} : Finset ℕ) ⊆ ((List.range (8 * m)).filter fun r =>
            v.testBit r != (hcAssocClause m j 1).testBit r).toFinset := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          rcases hr with rfl | rfl
          · refine ⟨by omega, ?_⟩
            revert h0
            cases v.testBit 0 <;> cases (hcAssocClause m j 1).testBit 0 <;> simp
          · refine ⟨hk, ?_⟩
            rw [hbit_eq 1 (by omega)]
            revert hdiff
            cases v.testBit r <;> cases (hcClause m j).testBit r <;> simp
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (by omega),
          List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h2
        have := hall_t 1 (by omega); simp only [hcHamming_eq] at this; omega
      have h01 : (hcAssocClause m j 0).testBit 0 = (hcAssocClause m j 1).testBit 0 :=
        h0_eq.symm.trans h0_eq'
      simp only [hcAssocClause_eq] at h01; simp at h01; omega
    · have hck : (hcClause m j).testBit k = true := by
        rw [testBit_hcClause hj_lt hk]
        simp only [show k < 2 * m by omega, ↓reduceIte]
      have hvk : v.testBit k = false :=
        Bool.eq_false_iff.mpr fun h => hdiff (h.trans hck.symm)
      have ht_other : ∀ t < 3, t ≠ k → v.testBit t = false := by
        intro t ht htk
        by_contra hvt
        have hvtt : v.testBit t = true := Bool.eq_true_of_not_eq_false hvt
        have hsub : ({k, t} : Finset ℕ) ⊆ ((List.range (8 * m)).filter fun r =>
            v.testBit r != (hcAssocClause m j t).testBit r).toFinset := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          rcases hr with rfl | rfl
          · refine ⟨hk, ?_⟩
            simp only [hcAssocClause_eq]
            rw [Nat.testBit_xor, Nat.testBit_two_pow,
              decide_eq_false htk, Bool.xor_false, hck, hvk]; rfl
          · refine ⟨by omega, ?_⟩
            simp only [hcAssocClause_eq]
            rw [Nat.testBit_xor, Nat.testBit_two_pow,
              decide_eq_true rfl, testBit_hcClause hj_lt (by omega)]
            simp only [show r < 2 * m by omega, ↓reduceIte, hvtt]; rfl
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair htk.symm,
          List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h2
        have := hall_t t ht; simp only [hcHamming_eq] at this; omega
      have hex2 : ∃ t1 < 3, ∃ t2 < 3, t1 ≠ k ∧ t2 ≠ k ∧ t1 ≠ t2 := by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk' with rfl | rfl | rfl
        · exact ⟨1, by omega, 2, by omega, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, 2, by omega, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, 1, by omega, by omega, by omega, by omega⟩
      obtain ⟨t1, ht1, t2, ht2, h1k, h2k, h12⟩ := hex2
      have hv_t2 := ht_other t2 ht2 h2k
      have hsub : ({k, t2} : Finset ℕ) ⊆ ((List.range (8 * m)).filter fun r =>
          v.testBit r != (hcAssocClause m j t1).testBit r).toFinset := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
        rcases hr with rfl | rfl
        · refine ⟨hk, ?_⟩
          simp only [hcAssocClause_eq]
          rw [Nat.testBit_xor, Nat.testBit_two_pow,
            decide_eq_false h1k, Bool.xor_false, hck, hvk]; rfl
        · refine ⟨by omega, ?_⟩
          simp only [hcAssocClause_eq]
          rw [Nat.testBit_xor, Nat.testBit_two_pow,
            decide_eq_false h12, Bool.xor_false, testBit_hcClause hj_lt (by omega)]
          simp only [show r < 2 * m by omega, ↓reduceIte, hv_t2]; rfl
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair h2k.symm,
        List.toFinset_card_of_nodup (List.nodup_range.filter _)] at h2
      have := hall_t t1 ht1; simp only [hcHamming_eq] at this; omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt_2 (Nat.pow_le_pow_right (by omega) (by
      omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hcl_lt (Nat.pow_le_pow_right (by omega) (by
          omega)))]

private theorem hc_backward_step5 {μ : ℚ} {x : RXC3Instance} {n m : ℕ}
    {N : Finset (ℕ × ℕ)} {φ : ℕ → ℕ → List AugmentedStep}
    (hwf : x.IsWellFormed) (hn_eq : n = x.n) (hm6 : 6 ≤ m) (h3n_le : 3 * n ≤ 2 ^ m)
    (hN : (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).IsConfiguration N)
    (h1_ub : ((hcEOne m n).map fun d =>
        d.amount * FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ
          d.u (φ d.u d.v)).sum ≤ 3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ))
    (h1_char : ∀ i < 3 * n,
      (m : ℚ) + 1 + 2 * μ ≤
        FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ
          (hcRoot m) (φ (hcRoot m) (hcElem m i)) ∧
      (FlowPath.weight (singleSwitchHybrid (hypercubeGraph (8 * m)) 1) μ
          (hcRoot m) (φ (hcRoot m) (hcElem m i)) = (m : ℚ) + 1 + 2 * μ →
        ∃ p ∈ hcPortList m n, ∃ v, ∃ j < 3 * n, ∃ t < 3,
          (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasDynamicLink N p v ∧
          hcHamming m v (hcAssocClause m j t) = 1 ∧
          (singleSwitchHybrid (hypercubeGraph (8 * m)) 1).HasDynamicLink N
            (hcAssocClause m j t) (hcElem m i) ∧
          (x.clauses.getD j []).getD t 0 = i)) :
    ∃ D : Finset (List ℕ), x.IsExactCover D := by
  classical
  set G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
  set e1 := hcEOne m n
  have h1_eq_all : ∀ i < 3 * n,
      FlowPath.weight G μ (hcRoot m) (φ (hcRoot m) (hcElem m i)) = (m : ℚ) + 1 + 2 * μ := by
    intro i hi
    by_contra hneq
    have hgt : (m : ℚ) + 1 + 2 * μ <
        FlowPath.weight G μ (hcRoot m) (φ (hcRoot m) (hcElem m i)) :=
      lt_of_le_of_ne (h1_char i hi).1 (Ne.symm hneq)
    have hdm : ⟨hcRoot m, hcElem m i, 1⟩ ∈ e1 :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem hdm
    have hlb1 := sum_ge_length_mul L1 (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      ((m : ℚ) + 1 + 2 * μ) (fun d hd => by
        have hm' := hL ▸ List.mem_append_left _ hd
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hm'
        dsimp only; rw [one_mul]; exact (h1_char i' (List.mem_range.mp hi')).1)
    have hlb2 := sum_ge_length_mul L2 (fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v))
      ((m : ℚ) + 1 + 2 * μ) (fun d hd => by
        have hm' := hL ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hd)
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hm'
        dsimp only; rw [one_mul]; exact (h1_char i' (List.mem_range.mp hi')).1)
    have hlen_l : (L1.length : ℚ) + 1 + (L2.length : ℚ) = 3 * (n : ℚ) := by
      have : L1.length + 1 + L2.length = 3 * n := by
        have he1 : e1.length = 3 * n := by simp [e1, hcEOne_eq]
        rw [← he1, hL, List.length_append, List.length_cons]; omega
      exact_mod_cast this
    have hsum_e : (e1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
        (L1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum +
        1 * FlowPath.weight G μ (hcRoot m) (φ (hcRoot m) (hcElem m i)) +
        (L2.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
      rw [hL, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
    have hlen' : (L1.length : ℚ) + (L2.length : ℚ) = 3 * (n : ℚ) - 1 := by
      linarith only [hlen_l]
    have hL12 : (3 * (n : ℚ) - 1) * ((m : ℚ) + 1 + 2 * μ) ≤
        (L1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum +
        (L2.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum := by
      rw [← hlen']; linarith only [hlb1, hlb2]
    linarith only [h1_ub, hsum_e, hL12, hgt]
  have hex_i : ∀ i < 3 * n, ∃ p ∈ hcPortList m n, ∃ v, ∃ j < 3 * n, ∃ t < 3,
      G.HasDynamicLink N p v ∧ hcHamming m v (hcAssocClause m j t) = 1 ∧
      G.HasDynamicLink N (hcAssocClause m j t) (hcElem m i) ∧
      (x.clauses.getD j []).getD t 0 = i := fun i hi => (h1_char i hi).2 (h1_eq_all i hi)
  choose pOf hpOf vOf jOf hjOf tOf htOf hlink_pv hham_vc hlink_cx hcl_mem using hex_i
  let vf (i : ℕ) : ℕ := if h : i < 3 * n then vOf i h else 0
  let Sv : Finset ℕ := (Finset.range (3 * n)).image vf
  have hSv_le : Sv.card ≤ n := by
    have hex_vp : ∀ v ∈ Sv, ∃ p ∈ (hcPortList m n).toFinset, G.HasDynamicLink N p v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' := Finset.mem_range.mp hi
      simp only [vf, hi', ↓reduceDIte]
      exact ⟨pOf i hi', List.mem_toFinset.mpr (hpOf i hi'), hlink_pv i hi'⟩
    choose pInv hpInv using hex_vp
    have hinj_pInv : Set.InjOn (fun v => if h : v ∈ Sv then pInv v h else 0) ↑Sv := by
      intro v1 hv1 v2 hv2 heq
      have hv1' : v1 ∈ Sv := hv1; have hv2' : v2 ∈ Sv := hv2
      simp only [hv1', hv2', ↓reduceDIte] at heq
      exact hc_dyn_deg1 hN (hpInv v1 hv1').2 (by rw [heq]; exact (hpInv v2 hv2').2)
    calc Sv.card
        = (Sv.image fun v => if h : v ∈ Sv then pInv v h else 0).card :=
          (Finset.card_image_of_injOn hinj_pInv).symm
      _ ≤ (hcPortList m n).toFinset.card := Finset.card_le_card fun p hp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
          simp only [hv, ↓reduceDIte]; exact (hpInv v hv).1
      _ ≤ n := (List.toFinset_card_le _).trans (by simp [hcPortList_eq])
  have hfiber : ∀ v ∈ Sv,
      ((Finset.range (3 * n)).filter fun i => vf i = v).card ≤ 3 ∧
      (((Finset.range (3 * n)).filter fun i => vf i = v).card = 3 →
        ∃ j < 3 * n, v = hcClause m j ∧
          ∀ i, (hi : i < 3 * n) → vf i = v → jOf i hi = j) := by
    intro v hv
    let F := (Finset.range (3 * n)).filter fun i => vf i = v
    have hsame_j : ∀ i1 (h1 : i1 < 3 * n), vf i1 = v → ∀ i2 (h2 : i2 < 3 * n), vf i2 = v →
        jOf i1 h1 = jOf i2 h2 := by
      intro i1 h1 hv1 i2 h2 hv2
      by_contra hne
      have h6 := hcAssocClause_hamming_ge_six (by omega)
        (lt_of_lt_of_le (hjOf i1 h1) h3n_le) (lt_of_lt_of_le (hjOf i2 h2) h3n_le)
        hne (htOf i1 h1) (htOf i2 h2)
      have htri := hcHamming_triangle m (hcAssocClause m (jOf i1 h1) (tOf i1 h1)) v
        (hcAssocClause m (jOf i2 h2) (tOf i2 h2))
      have h1' := hham_vc i1 h1; have h2' := hham_vc i2 h2
      simp only [vf, h1, h2, ↓reduceDIte] at hv1 hv2
      rw [hv1] at h1'; rw [hv2] at h2'; rw [hcHamming_symm] at h1'
      omega
    have hinj_t : Set.InjOn (fun i => if h : i < 3 * n then tOf i h else 0) ↑F := by
      intro i1 h1 i2 h2 heq
      have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hr2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      simp only [hr1, hr2, ↓reduceDIte] at heq
      have hj_eq := hsame_j i1 hr1 hv1 i2 hr2 hv2
      have hcl_eq : hcAssocClause m (jOf i1 hr1) (tOf i1 hr1) =
          hcAssocClause m (jOf i2 hr2) (tOf i2 hr2) := by rw [hj_eq, heq]
      have helem_eq : hcElem m i1 = hcElem m i2 :=
        hc_dyn_deg1 hN (hlink_cx i1 hr1) (hcl_eq ▸ hlink_cx i2 hr2)
      exact hcElem_inj (lt_of_lt_of_le hr1 h3n_le) (lt_of_lt_of_le hr2 h3n_le) helem_eq
    have hF_le : F.card ≤ 3 := by
      calc F.card
          = (F.image fun i => if h : i < 3 * n then tOf i h else 0).card :=
            (Finset.card_image_of_injOn hinj_t).symm
        _ ≤ (Finset.range 3).card := Finset.card_le_card fun t ht => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
            have hr := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            simp only [hr, ↓reduceDIte]; exact Finset.mem_range.mpr (htOf i hr)
        _ = 3 := Finset.card_range 3
    refine ⟨hF_le, fun hF3 => ?_⟩
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by change F.card = 3 at hF3; omega : 0 < F.card)
    have hr0 := Finset.mem_range.mp (Finset.mem_filter.mp hi0).1
    have hv0 := (Finset.mem_filter.mp hi0).2
    set j := jOf i0 hr0
    have hj_lt : j < 3 * n := hjOf i0 hr0
    have hall_t : ∀ t < 3, hcHamming m v (hcAssocClause m j t) = 1 := by
      have him_eq : F.image (fun i => if h : i < 3 * n then tOf i h else 0) = Finset.range 3 :=
        Finset.eq_of_subset_of_card_le
          (fun t ht => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
            have hr := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            simp only [hr, ↓reduceDIte]; exact Finset.mem_range.mpr (htOf i hr))
          (by rw [Finset.card_image_of_injOn hinj_t, hF3, Finset.card_range])
      intro t ht
      have hmem : t ∈ F.image (fun i => if h : i < 3 * n then tOf i h else 0) := by
        rw [him_eq]; exact Finset.mem_range.mpr ht
      obtain ⟨i, hi, hti⟩ := Finset.mem_image.mp hmem
      have hr := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hvi := (Finset.mem_filter.mp hi).2
      simp only [hr, ↓reduceDIte] at hti
      have hjeq := hsame_j i hr hvi i0 hr0 hv0
      have h1 := hham_vc i hr
      simp only [vf, hr, ↓reduceDIte] at hvi
      rw [hvi, hjeq, hti] at h1; exact h1
    have hv_eq_cl : v = hcClause m j := by
      have hv_lt_2 : v < 2 ^ (8 * m) := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' := Finset.mem_range.mp hi
        simp only [vf, hi', ↓reduceDIte]
        obtain ⟨q', hq', hcases⟩ := hlink_pv i hi'
        have hlt := hN.1 q' hq'
        have hsw_len : G.switchLinks.length = 2 ^ (8 * m) := by
          have hsw : G.switchLinks = (List.range (2 ^ (8 * m))).map fun u => (u, 0) := by
            simp only [G, singleSwitchHybrid_eq, hypercubeGraph_eq]
            simp only [List.length_range, List.range_one, List.map_cons, List.map_nil]
            induction (2 ^ (8 * m)) with
            | zero => simp
            | succ k ihk => rw [List.range_succ, List.flatMap_append, ihk]; simp
          simp [hsw]
        rw [hsw_len] at hlt
        rcases hcases with ⟨_, h2⟩ | ⟨h1', _⟩
        · rw [singleSwitch1_getD _ (by simp [hypercubeGraph_eq]; omega)] at h2
          dsimp only at h2; omega
        · rw [singleSwitch1_getD _ (by simp [hypercubeGraph_eq]; omega)] at h1'
          dsimp only at h1'; omega
      exact hc_backward_assoc_eq hm6 (lt_of_lt_of_le hj_lt h3n_le) hv_lt_2 hall_t
    exact ⟨j, hj_lt, hv_eq_cl, fun i hi hvi => hsame_j i hi hvi i0 hr0 hv0⟩
  have hsum_fib : ∑ v ∈ Sv, ((Finset.range (3 * n)).filter fun i => vf i = v).card = 3 * n := by
    rw [← Finset.card_biUnion (fun a _ b _ hab =>
      Finset.disjoint_filter.mpr fun i _ ha hb => hab (ha.symm.trans hb))]
    have hun : Sv.biUnion (fun v => (Finset.range (3 * n)).filter fun i => vf i = v) =
        Finset.range (3 * n) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Sv,
        Finset.mem_image]
      exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨vf i, ⟨i, hi, rfl⟩, hi, rfl⟩⟩
    rw [hun, Finset.card_range]
  have hcard_3 : ∀ v ∈ Sv, ((Finset.range (3 * n)).filter fun i => vf i = v).card = 3 := by
    intro v hv
    by_contra hne3
    have hlt3 : ((Finset.range (3 * n)).filter fun i => vf i = v).card ≤ 2 := by
      have := (hfiber v hv).1; omega
    have hlt_sum : ∑ w ∈ Sv, ((Finset.range (3 * n)).filter fun i => vf i = w).card <
        3 * Sv.card := by
      rw [show 3 * Sv.card = ∑ _ ∈ Sv, 3 by simp [mul_comm]]
      exact Finset.sum_lt_sum (fun w hw => (hfiber w hw).1) ⟨v, hv, by omega⟩
    omega
  let D : Finset (List ℕ) := Sv.biUnion fun v =>
    if h : ∃ j < 3 * n, v = hcClause m j then {x.clauses.getD h.choose []} else ∅
  have hclause_inj : ∀ j1 < 3 * n, ∀ j2 < 3 * n, hcClause m j1 = hcClause m j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    by_contra hne
    have h6 := hcAssocClause_hamming_ge_six (by omega) (lt_of_lt_of_le h1 h3n_le)
      (lt_of_lt_of_le h2 h3n_le) hne (by omega : 0 < 3) (by omega : 0 < 3)
    simp only [hcAssocClause_eq] at h6; rw [heq] at h6; simp [hcHamming_eq] at h6
  refine ⟨D, fun c hc => ?_, fun i hi => ?_⟩
  · simp only [D, Finset.mem_biUnion] at hc
    obtain ⟨v, _, hvc⟩ := hc
    split_ifs at hvc with hex
    · rw [Finset.mem_singleton] at hvc; subst hvc
      exact hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hex.choose_spec.1)
    · simp at hvc
  · rw [← hn_eq] at hi
    have hD_card_le : D.card ≤ n := by
      calc D.card
          ≤ ∑ v ∈ Sv, (if h : ∃ j < 3 * n, v = hcClause m j then
              ({x.clauses.getD h.choose []} : Finset (List ℕ)) else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sv, 1 := Finset.sum_le_sum fun v _ => by split_ifs <;> simp
        _ = Sv.card := by simp
        _ ≤ n := hSv_le
    have hcov_all : ∀ u < 3 * n, 1 ≤ (D.filter (u ∈ ·)).card := by
      intro u hu
      have hvu : vf u ∈ Sv := Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
      obtain ⟨ju, hju, hv_clu, hju_all⟩ := (hfiber (vf u) hvu).2 (hcard_3 (vf u) hvu)
      have hu_in : u ∈ x.clauses.getD ju [] := by
        have hc_len := (hwf.2.2.2.1 (x.clauses.getD ju [])
          (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hju))).1
        have hju_eq := hju_all u hu rfl
        have hmem : (x.clauses.getD (jOf u hu) []).getD (tOf u hu) 0 ∈
            x.clauses.getD (jOf u hu) [] :=
          hc_getD_mem_of_lt (by rw [hju_eq, hc_len]; exact htOf u hu)
        rw [hcl_mem u hu, hju_eq] at hmem
        exact hmem
      have hcu_D : x.clauses.getD ju [] ∈ D := by
        simp only [D, Finset.mem_biUnion]; refine ⟨vf u, hvu, ?_⟩
        have hex : ∃ j' < 3 * n, vf u = hcClause m j' := ⟨ju, hju, hv_clu⟩
        simp only [hex, ↓reduceDIte, Finset.mem_singleton]
        congr 1
        exact (hclause_inj _ hex.choose_spec.1 _ hju (hex.choose_spec.2.symm.trans hv_clu)).symm
      exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hcu_D, hu_in⟩⟩
    have hsum_cov : ∑ u ∈ Finset.range (3 * n), (D.filter (u ∈ ·)).card =
        ∑ c ∈ D, ((Finset.range (3 * n)).filter (· ∈ c)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have hsum_rhs : ∑ c ∈ D, ((Finset.range (3 * n)).filter (· ∈ c)).card = 3 * D.card := by
      rw [show 3 * D.card = ∑ _ ∈ D, 3 by simp [mul_comm]]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcm : c ∈ x.clauses := by
        simp only [D, Finset.mem_biUnion] at hc
        obtain ⟨_, _, hvc⟩ := hc; split_ifs at hvc with hex
        · rw [Finset.mem_singleton] at hvc; subst hvc
          exact hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hex.choose_spec.1)
        · simp at hvc
      have hcl := hwf.2.2.2.1 c hcm
      have heq_f : (Finset.range (3 * n)).filter (· ∈ c) = c.toFinset := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
        exact ⟨fun h => h.2, fun hu => ⟨hn_eq ▸ hcl.2.2 u hu, hu⟩⟩
      rw [heq_f, List.toFinset_card_of_nodup hcl.2.1, hcl.1]
    have hsum_ge : 3 * n ≤ ∑ u ∈ Finset.range (3 * n), (D.filter (u ∈ ·)).card := by
      conv_lhs => rw [show 3 * n = ∑ _ ∈ Finset.range (3 * n), 1 by simp]
      exact Finset.sum_le_sum fun u hu => hcov_all u (Finset.mem_range.mp hu)
    by_contra hne1
    have hge2 : 2 ≤ (D.filter (i ∈ ·)).card := by have := hcov_all i hi; omega
    have hgt_sum : 3 * n < ∑ u ∈ Finset.range (3 * n), (D.filter (u ∈ ·)).card := by
      conv_lhs => rw [show 3 * n = ∑ _ ∈ Finset.range (3 * n), 1 by simp]
      exact Finset.sum_lt_sum (fun u hu => hcov_all u (Finset.mem_range.mp hu))
        ⟨i, Finset.mem_range.mpr hi, by omega⟩
    omega

/-- Backward soundness of `hypercubeReduction μ`: any yes-witness for `hypercubeReduction μ x`
yields an exact cover of `x`. -/
theorem hypercube_backward {μ : ℚ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {x : RXC3Instance}
    (hval : isValidHcRXC3 x = true)
    (hmem : hypercubeReduction μ x ∈ RRPHypercube μ) :
    ∃ D : Finset (List ℕ), x.IsExactCover D := by
  classical
  obtain ⟨hwf, hn_eq, hnev, hn12, hm6, h3n_le, hm_le_3n, hμM, h1μM, hred⟩ :=
    hypercubeReduction_valid_unfold hμ0 hμ1 hval
  set n := x.clauses.length / 3
  set m := (3 * n - 1).bits.length
  set M := μ.den + 1
  set βn := 3 * n * (m + 3) * M
  set αn := M * (15 * n * βn + 9 * n * n + 9 * n + 1)
  set eα := hcEAlpha (2 ^ (8 * m)) m n (αn : ℚ)
  set eβ := hcEBeta x m n (βn : ℚ)
  set e1 := hcEOne m n
  set G := singleSwitchHybrid (hypercubeGraph (8 * m)) 1
  revert hmem
  intro hmem
  obtain ⟨⟨_, N, hN, φ, hφ, hcost⟩, _⟩ := hmem
  obtain ⟨hα_dyn, hα_cost⟩ := claim_allEalpha hμ0 hμ1 hval hN hφ hcost
  obtain ⟨hβ_3n, hβ_6n, hβ_cost⟩ := claim_allEbeta hμ0 hμ1 hval hN hφ hcost
  rw [hred] at hN hφ hcost hα_dyn hα_cost hβ_3n hβ_6n hβ_cost
  change ∀ d ∈ eα, G.HasDynamicLink N d.u d.v at hα_dyn
  change (eα.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
    (eα.length : ℚ) * μ * (αn : ℚ) at hα_cost
  change (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = μ)).length =
    3 * n at hβ_3n
  change (eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ)).length =
    6 * n at hβ_6n
  change (eβ.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum =
    3 * (n : ℚ) * μ * (βn : ℚ) + 6 * (n : ℚ) * (μ + 1) * (βn : ℚ) at hβ_cost
  have hnd_eβ : eβ.Nodup := by
    simp only [eβ, hcEBeta_eq]; rw [List.nodup_flatMap]
    refine ⟨fun j hj => ?_,
      List.nodup_range.pairwise_of_forall_ne fun j1 h1 j2 h2 hne z hz1 hz2 => ?_⟩
    · rw [List.mem_range] at hj
      have hne_u : ∀ t1 < 3, ∀ t2 < 3, t1 ≠ t2 → hcAssocClause m j t1 ≠ hcAssocClause m j t2 :=
        fun t1 ht1 t2 ht2 hne heq => hne (hcAssocClause_inj (by omega) (lt_of_lt_of_le hj h3n_le)
          (lt_of_lt_of_le hj h3n_le) ht1 ht2 heq).2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun h => hne_u 0 (by omega) 1 (by omega) (by omega) (congrArg Demand.u h),
              fun h => hne_u 0 (by omega) 2 (by omega) (by omega) (congrArg Demand.u h)⟩,
             fun h => hne_u 1 (by omega) 2 (by omega) (by omega) (congrArg Demand.u h)⟩
    · rw [List.mem_range] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
        exact hne (hcAssocClause_inj (by omega) (lt_of_lt_of_le h1 h3n_le)
          (lt_of_lt_of_le h2 h3n_le) (by omega) (by omega) (congrArg Demand.u h)).1
  have hβ_basic : ∀ d ∈ eβ, d.u ≠ d.v ∧ ¬ (∃ w, G.HasStaticLink d.u d.v w) ∧
      (∃ i < 3 * n, d.v = hcElem m i) ∧ hcDist m d.u = 3 * m + 1 := by
    intro d hd
    simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨j, hj, hmem⟩ := hd
    have hc := hwf.2.2.2.1 (x.clauses.getD j [])
      (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
    have hci : ∀ t < 3, (x.clauses.getD j []).getD t 0 < 3 * n := fun t ht => by
      rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt (by rw [hc.1]; exact ht))
    rcases hmem with rfl | rfl | rfl
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 0 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 0 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, fun hst => ?_,
        ⟨_, hci 0 (by omega), rfl⟩, hd1⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 0 0))
        (hcAssocClause m j 0)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 1 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 1 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, fun hst => ?_,
        ⟨_, hci 1 (by omega), rfl⟩, hd1⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 1 0))
        (hcAssocClause m j 1)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
    · have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le)
        (show 2 < 3 by omega)).2
      have hd2 := (hcElem_dist (lt_of_lt_of_le (hci 2 (by omega)) h3n_le)).2
      refine ⟨fun h => by dsimp only at h; rw [h] at hd1; omega, fun hst => ?_,
        ⟨_, hci 2 (by omega), rfl⟩, hd1⟩
      obtain ⟨_, _, hham⟩ := (hasStaticLink_hypercube_iff m _ _).mp hst
      have htri := hcDist_le_add_hcHamming m (hcElem m ((x.clauses.getD j []).getD 2 0))
        (hcAssocClause m j 2)
      rw [hcHamming_symm] at htri; dsimp only at hham; omega
  -- Step 1: Identify ALL `α`- and `β`-dynamic links!
  -- Every `z ∈ V_{≤ m+5} \ P` has `HasDynamicLink N z (hcComp m z)`.
  have hαP_dyn : ∀ z < 2 ^ (8 * m), hcDist m z ≤ m + 5 → z ∉ hcPortList m n →
      G.HasDynamicLink N z (hcComp m z) := fun z hz hdz hzP =>
    hα_dyn ⟨z, hcComp m z, (αn : ℚ)⟩
      (List.mem_append_left _ (List.mem_map.mpr
        ⟨z, List.mem_filter.mpr ⟨List.mem_range.mpr hz, by simp [hdz, hzP]⟩, rfl⟩))
  -- Every `v ∈ W \ (X ∪ X^{⊕01} ∪ X^{⊕10})` has a dynamic link to ANOTHER vertex in `W \
  -- (...)`!
  have hαW_dyn : ∀ v < 2 ^ (8 * m), 4 * m - 3 ≤ hcDist m v → hcDist m v ≤ 4 * m + 3 →
      v ∉ hcElemAssocList m n →
      ∃ w, G.HasDynamicLink N v w ∧ w < 2 ^ (8 * m) ∧
        4 * m - 3 ≤ hcDist m w ∧ hcDist m w ≤ 4 * m + 3 ∧ w ∉ hcElemAssocList m n := by
    intro v hv hd1 hd2 hvex
    obtain ⟨p, hp, hvp⟩ := (claim_matching hm6 hnev h3n_le).2.2 v
      (List.mem_filter.mpr ⟨List.mem_range.mpr hv, by simp [hd1, hd2, hvex]⟩)
    have hpm := (claim_matching hm6 hnev h3n_le).1 p hp
    have hdl := hα_dyn ⟨p.1, p.2, (αn : ℚ)⟩
      (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    rcases hvp with rfl | rfl
    · have hm2 := List.mem_filter.mp hpm.2.1
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm2
      exact ⟨p.2, hdl, hm2.1, hm2.2.1.1, hm2.2.1.2, hm2.2.2⟩
    · have hm1 := List.mem_filter.mp hpm.1
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm1
      exact ⟨p.1, hc_dyn_symm hdl, hm1.1, hm1.2.1.1, hm1.2.1.2, hm1.2.2⟩
  -- Every `i < 3n` has a UNIQUE β-demand `(c'(i), x_i)` with `weight = μ` (hence
  -- `HasDynamicLink c'(i) x_i`)!
  -- And every remaining `β`-demand `(c', x_i)` has `weight = 1 + μ` and `c' →_d x' →_s x_i`
  -- with `x' ∈ X^{⊕01} ∪ X^{⊕10}`!
  have hβ_char : ∀ d ∈ eβ,
      (FlowPath.weight G μ d.u (φ d.u d.v) = μ ∧ G.HasDynamicLink N d.u d.v) ∨
      (FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ ∧
        ∃ x' ∈ hcElemAssocList m n, G.HasDynamicLink N d.u x' ∧ hcHamming m x' d.v = 1) := by
    -- First note `eβ` has `3n` demands with `weight = μ`, `6n` with `weight = 1 + μ`, total
    -- `9n`!
    have hmem_case : ∀ d ∈ eβ, FlowPath.weight G μ d.u (φ d.u d.v) = μ ∨
        FlowPath.weight G μ d.u (φ d.u d.v) = 1 + μ := by
      intro d hd
      by_contra hneither; push Not at hneither
      have h1 := hc_length_filter_add_not
        (p := fun z : Demand => decide (FlowPath.weight G μ z.u (φ z.u z.v) = μ)) (l := eβ)
      have hlen_β : eβ.length = 9 * n := by
        simp only [eβ, hcEBeta_eq, List.length_flatMap, List.length_cons, List.length_nil]
        rw [show (List.range (3 * n)).map (fun _ => 3) = List.replicate (3 * n) 3 by
          simp [List.map_const'], List.sum_replicate, smul_eq_mul]; omega
      have hsub : (eβ.filter fun z => decide (FlowPath.weight G μ z.u (φ z.u z.v) =
        1 + μ)).length ≤
          (eβ.filter fun z => !decide (FlowPath.weight G μ z.u (φ z.u z.v) =
            μ)).length - 1 := by
        have hmem_not : d ∈ eβ.filter (fun z => !decide (FlowPath.weight G μ z.u (φ z.u z.v) =
          μ)) :=
          List.mem_filter.mpr ⟨hd, by simp [hneither.1]⟩
        have hle_er : ((eβ.filter fun z => decide (FlowPath.weight G μ z.u (φ z.u z.v) =
          1 + μ)).toFinset).card ≤
            (((eβ.filter fun z => !decide (FlowPath.weight G μ z.u (φ z.u z.v) =
              μ)).toFinset).erase d).card := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨hzm, hzw⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
          rw [decide_eq_true_eq] at hzw
          refine Finset.mem_erase.mpr ⟨fun hzd => hneither.2 (hzd ▸ hzw),
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hzm, by simp; linarith⟩)⟩
        rw [List.toFinset_card_of_nodup (hnd_eβ.filter _),
            Finset.card_erase_of_mem (List.mem_toFinset.mpr hmem_not),
            List.toFinset_card_of_nodup (hnd_eβ.filter _)] at hle_er
        exact hle_er
      omega
    -- Helper: for any `d ∈ eβ`, `d.u ∈ C^{⊕}`, `d.v ∈ X`, and `¬ HasStaticLink d.u d.v`!
    have hβ_elem_cov : ∀ i < 3 * n,
        ∃ d ∈ eβ, d.v = hcElem m i ∧ FlowPath.weight G μ d.u (φ d.u d.v) = μ ∧
          G.HasDynamicLink N d.u d.v := by
      -- Every `d ∈ eβ` with `weight = μ` has `HasDynamicLink N d.u d.v` (since `¬
      -- HasStaticLink`),
      -- so `d ↦ d.v` maps the `3n` demands of weight `μ` INJECTIVELY into `X` (`3n` elements) →
      -- SURJECTIVE!
      let eβμ := eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = μ)
      have hdyn_μ : ∀ d ∈ eβμ, G.HasDynamicLink N d.u d.v := fun d hd => by
        obtain ⟨hdm, hdw⟩ := List.mem_filter.mp hd
        rw [decide_eq_true_eq] at hdw
        by_contra hnod
        have hbp := hβ_basic d hdm
        have hge := ((hc_weight_ge_clean hμ0 hμ1 hN hbp.1
          (hφ d (List.mem_append_left _ (List.mem_append_right _ hdm))).1).2 hbp.2.1).2
          hnod |>.1
        linarith
      have hinj_v : Set.InjOn Demand.v ↑eβμ.toFinset := fun d1 hd1 d2 hd2 hv => by
        have h1 := List.mem_toFinset.mp hd1; have h2 := List.mem_toFinset.mp hd2
        have hu : d1.u = d2.u :=
          hc_dyn_deg1 hN (hc_dyn_symm (hdyn_μ d1 h1)) (hv ▸ hc_dyn_symm (hdyn_μ d2 h2))
        have hm1 := (List.mem_filter.mp h1).1; have hm2 := (List.mem_filter.mp h2).1
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hm1 hm2
        obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := hm1 <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ :=
          hm2 <;>
          obtain ⟨rfl, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj1 h3n_le)
            (lt_of_lt_of_le hj2 h3n_le) (by omega) (by omega) hu <;> first | rfl | omega
      have hsub_X : eβμ.toFinset.image Demand.v ⊆ (Finset.range (3 * n)).image (hcElem m) := by
        intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨i, hi, hdv⟩ := (hβ_basic d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1).2.2.1
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hdv.symm⟩
      have hcard_eq : (eβμ.toFinset.image Demand.v).card =
        ((Finset.range (3 * n)).image (hcElem m)).card := by
        rw [Finset.card_image_of_injOn hinj_v, List.toFinset_card_of_nodup (hnd_eβ.filter _),
          hβ_3n,
            Finset.card_image_of_injOn (fun a ha b hb h => hcElem_inj
              (lt_of_lt_of_le (Finset.mem_range.mp ha) h3n_le)
              (lt_of_lt_of_le (Finset.mem_range.mp hb) h3n_le) h), Finset.card_range]
      have hEq := Finset.eq_of_subset_of_card_le hsub_X (by omega)
      intro i hi
      have hmem : hcElem m i ∈ eβμ.toFinset.image Demand.v := by
        rw [hEq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      obtain ⟨d, hd, hdv⟩ := Finset.mem_image.mp hmem
      have hdf := List.mem_toFinset.mp hd
      exact ⟨d, (List.mem_filter.mp hdf).1, hdv, of_decide_eq_true (List.mem_filter.mp hdf).2,
        hdyn_μ d hdf⟩
    intro d hd
    rcases hmem_case d hd with hw | hw
    · left
      refine ⟨hw, ?_⟩
      by_contra hnod
      have hbp := hβ_basic d hd
      have hge :=
        ((hc_weight_ge_clean hμ0 hμ1 hN hbp.1 (hφ d (List.mem_append_left _ (List.mem_append_right
          _ hd))).1).2 hbp.2.1).2 hnod |>.1
      linarith
    · right
      refine ⟨hw, ?_⟩
      -- `weight = 1 + μ` means `ns = 1, nd = 1`, so `φ d.u d.v` has length 2 (`[s0, s1]`)!
      have hval := (hφ d (List.mem_append_left _ (List.mem_append_right _ hd))).1
      have hcnt := hc_weight_eq_counts (μ := μ) hval
      rw [hw] at hcnt
      set ns := ((φ d.u d.v).filter fun s => !s.isDynamic).length
      set nd := ((φ d.u d.v).filter fun s => s.isDynamic).length
      have hns1 : ns = 1 := by
        by_contra hne1
        by_cases hns0 : ns = 0
        · have h0 : (ns : ℚ) = 0 := by exact_mod_cast hns0
          have hall : ∀ s ∈ φ d.u d.v, s.isDynamic = true := fun s hs => by
            by_contra hf
            have hff : s.isDynamic = false := Bool.eq_false_iff.mpr hf
            have : 0 < ((φ d.u d.v).filter fun s => !s.isDynamic).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hs, by simp [hff]⟩)
            omega
          rcases hc_allDynamic_implies_link hN hval hall with heq | hdl
          · exact (hβ_basic d hd).1 heq
          · obtain ⟨i, hi, hdv⟩ := (hβ_basic d hd).2.2.1
            obtain ⟨d', hd'm, hd'v, hd'w, hd'dl⟩ := hβ_elem_cov i hi
            have hu_eq : d'.u = d.u :=
              hc_dyn_deg1 hN (hc_dyn_symm hd'dl) (hd'v.trans hdv.symm ▸ hc_dyn_symm hdl)
            have hd_eq : d' = d := by
              simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
                List.not_mem_nil, or_false] at hd hd'm
              obtain ⟨j1, hj1, rfl | rfl | rfl⟩ :=
                hd'm <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ := hd <;>
                obtain ⟨rfl, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj1 h3n_le)
                  (lt_of_lt_of_le hj2 h3n_le) (by omega) (by omega) hu_eq <;> first | rfl | omega
            rw [hd_eq, hw] at hd'w; linarith
        · have hns2 : (2 : ℚ) ≤ (ns : ℚ) := by exact_mod_cast (show 2 ≤ ns by omega)
          have hnd0 : (0 : ℚ) ≤ (nd : ℚ) := by positivity
          nlinarith
      have hnd1 : nd = 1 := by
        have h1 : (ns : ℚ) = 1 := by exact_mod_cast hns1
        have h2 : (nd : ℚ) * μ = μ := by linarith
        have h3 : (nd : ℚ) = 1 := by
          have := mul_right_cancel₀ (ne_of_gt hμ0) (by linarith : (nd : ℚ) * μ = 1 * μ)
          exact this
        exact_mod_cast h3
      have hlen2 : (φ d.u d.v).length = 2 := by
        have hsp := hc_length_filter_add_not (p :=
          fun s : AugmentedStep => s.isDynamic) (l := φ d.u d.v)
        omega
      obtain ⟨s0, s1, hlen_eq⟩ := List.length_eq_two.mp hlen2
      rw [hlen_eq] at hval
      -- Either `s0` is static & `s1` is dynamic (`d.u →_s y →_d d.v`), OR `s0` is dynamic &
      -- `s1` is static (`d.u →_d y →_s d.v`)!
      have h12 : (s0.isDynamic = false ∧ s1.isDynamic = true) ∨
          (s0.isDynamic = true ∧ s1.isDynamic = false) := by
        have hns_l : ([s0, s1].filter fun s => !s.isDynamic).length = 1 := hlen_eq ▸ hns1
        cases hs0 : s0.isDynamic <;> cases hs1 : s1.isDynamic <;> simp [hs0, hs1] at hns_l ⊢
      rcases h12 with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
      · -- Impossible: `d.u →_s s0.next →_d d.v` means `s0.next = c'` (another associate clause
        -- node at distance 1 from `d.u`)!
        exfalso
        simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hs0, hs1, Bool.false_eq_true,
          ↓reduceIte] at hval
        obtain ⟨i, hi, hdv⟩ := (hβ_basic d hd).2.2.1
        obtain ⟨d', hd'm, hd'v, _, hd'dl⟩ := hβ_elem_cov i hi
        have hs0_eq : s0.next = d'.u := hc_dyn_deg1 hN (hc_dyn_symm (hval.2.2 ▸ hval.2.1))
          (hd'v.trans hdv.symm ▸ hc_dyn_symm hd'dl)
        have hham1 := ((hasStaticLink_hypercube_iff m d.u s0.next).mp hval.1).2.2
        rw [hs0_eq] at hham1
        -- Distinct associate clause nodes have Hamming distance `≠ 1`!
        have h_assoc_ne1 : ∀ j1 < 3 * n, ∀ t1 < 3, ∀ j2 < 3 * n, ∀ t2 < 3,
            hcHamming m (hcAssocClause m j1 t1) (hcAssocClause m j2 t2) ≠ 1 := by
          intro j1 hj1 t1 ht1 j2 hj2 t2 ht2
          by_cases hjj : j1 = j2
          · subst hjj
            intro h1
            have hpar : ∀ u v, hcHamming m u v = 1 → (hcDist m u + hcDist m v) % 2 = 1 := by
              intro u v hh
              have hds : ∀ z, hcDist m z =
                  ((List.range (8 * m)).map fun k => if !z.testBit k then 1 else 0).sum :=
                fun z => by
                  simp only [hcDist_eq]; induction List.range (8 * m) with
                  | nil => simp
                  | cons a as ih =>
                    simp only [List.filter_cons, List.map_cons, List.sum_cons]
                    cases z.testBit a <;> simp [ih]; omega
              have hhs : hcHamming m u v =
                  ((List.range (8 * m)).map fun k =>
                    if u.testBit k != v.testBit k then 1 else 0).sum := by
                simp only [hcHamming_eq]; induction List.range (8 * m) with
                | nil => simp
                | cons a as ih =>
                  simp only [List.filter_cons, List.map_cons, List.sum_cons]
                  cases u.testBit a <;> cases v.testBit a <;> simp [ih] <;> omega
              have hcb : ∀ (l : List ℕ) (f g : ℕ → ℕ),
                  (l.map f).sum + (l.map g).sum = (l.map fun k => f k + g k).sum :=
                fun l f g => by induction l with | nil => simp | cons a as ih => simp; omega
              have hms : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ k ∈ l, f k % 2 = g k % 2) →
                  (l.map f).sum % 2 = (l.map g).sum % 2 := fun l f g h => by
                induction l with
                | nil => simp
                | cons a as ih =>
                  simp only [List.map_cons, List.sum_cons]
                  have := h a List.mem_cons_self
                  have := ih fun k hk => h k (List.mem_cons_of_mem _ hk); omega
              rw [hds, hds, hcb,
                hms _ _ (fun k => if u.testBit k != v.testBit k then 1 else 0)
                  (fun k _ => by cases u.testBit k <;> cases v.testBit k <;> simp), ← hhs, hh]
            have hd1 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj1 h3n_le) ht1).2
            have hd2 := (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj1 h3n_le) ht2).2
            have := hpar _ _ h1; omega
          · have := hcAssocClause_hamming_ge_six (by omega) (lt_of_lt_of_le hj1 h3n_le)
              (lt_of_lt_of_le hj2 h3n_le) hjj ht1 ht2
            omega
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hd hd'm
        obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := hd <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ := hd'm
        · exact h_assoc_ne1 j1 hj1 0 (by omega) j2 hj2 0 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 0 (by omega) j2 hj2 1 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 0 (by omega) j2 hj2 2 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 1 (by omega) j2 hj2 0 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 1 (by omega) j2 hj2 1 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 1 (by omega) j2 hj2 2 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 2 (by omega) j2 hj2 0 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 2 (by omega) j2 hj2 1 (by omega) hham1
        · exact h_assoc_ne1 j1 hj1 2 (by omega) j2 hj2 2 (by omega) hham1
      · -- `d.u →_d s0.next →_s d.v`: `s0.next` is a static neighbor of `d.v ∈ X` (so `s0.next ∈ W`)
        -- with a dynamic link to `d.u ∉ W`, so `s0.next ∈ hcElemAssocList m n`!
        simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hs0, hs1, Bool.false_eq_true,
          ↓reduceIte] at hval
        have hst := (hasStaticLink_hypercube_iff m s0.next d.v).mp (hval.2.2 ▸ hval.2.1)
        obtain ⟨i, hi, hdv⟩ := (hβ_basic d hd).2.2.1
        have hd_v := (hcElem_dist (lt_of_lt_of_le hi h3n_le)).2
        rw [← hdv] at hd_v
        have hd_s1 := hcDist_le_add_hcHamming m s0.next d.v
        have hd_s2 := hcDist_le_add_hcHamming m d.v s0.next
        rw [hcHamming_symm] at hd_s2
        have hs0_in_ex : s0.next ∈ hcElemAssocList m n := by
          by_contra hnot
          obtain ⟨w, hdw, _, hw1, hw2, _⟩ := hαW_dyn s0.next hst.1 (by omega) (by omega) hnot
          have hw_eq : w = d.u := hc_dyn_deg1 hN hdw (hc_dyn_symm hval.1)
          have hd_u : hcDist m d.u = 3 * m + 1 := (hβ_basic d hd).2.2.2
          rw [hw_eq, hd_u] at hw1; omega
        exact ⟨s0.next, hs0_in_ex, hval.1, hst.2.2⟩
  -- Step 2: Every node of `W` is incident to an `α`- or `β`-dynamic link!
  have hW_all_dyn : ∀ w < 2 ^ (8 * m), 4 * m - 3 ≤ hcDist m w → hcDist m w ≤ 4 * m + 3 →
      ∃ v, G.HasDynamicLink N w v ∧
        (4 * m - 3 ≤ hcDist m v ∧ hcDist m v ≤ 4 * m + 3 ∨ hcDist m v = 3 * m + 1) := by
    intro w hw h1 h2
    by_cases hwex : w ∈ hcElemAssocList m n
    · -- `w ∈ X ∪ X^{⊕01} ∪ X^{⊕10}`: there are `9n` such nodes, and ALL `9n` `β`-dynamic links have
      -- their right endpoint in `hcElemAssocList m n` (with distinct left endpoints in `C^{⊕}`
      -- → bijection!)
      -- Specifically, by `hβ_char` + `hc_dyn_deg1`, the `9n` demands of `eβ` map injectively
      -- via their
      -- dynamic partner into `hcElemAssocList m n` (which has length `9n`), hence surjectively!
      have hβ_len : eβ.length = 9 * n := by
        simp only [eβ, hcEBeta_eq, List.length_flatMap, List.length_cons, List.length_nil]
        rw [show (List.range (3 * n)).map (fun _ => 3) = List.replicate (3 * n) 3 by
          simp [List.map_const'], List.sum_replicate, smul_eq_mul]; omega
      have hex_partner : ∀ d ∈ eβ, ∃ y ∈ hcElemAssocList m n, G.HasDynamicLink N d.u y := by
        intro d hd
        rcases hβ_char d hd with ⟨_, hdl⟩ | ⟨_, y, hy, hdl, _⟩
        · refine ⟨d.v, ?_, hdl⟩
          obtain ⟨i, hi, hdv⟩ := (hβ_basic d hd).2.2.1
          rw [hdv]
          simp only [hcElemAssocList_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false]
          exact ⟨i, hi, Or.inl rfl⟩
        · exact ⟨y, hy, hdl⟩
      choose partner hpartner using hex_partner
      have hinj_p : Set.InjOn (fun d => if h : d ∈ eβ then partner d h else 0) ↑eβ.toFinset := by
        intro d1 hd1 d2 hd2 heq
        have hm1 := List.mem_toFinset.mp hd1; have hm2 := List.mem_toFinset.mp hd2
        simp only [hm1, hm2, ↓reduceDIte] at heq
        have hu : d1.u = d2.u := hc_dyn_deg1 hN (hc_dyn_symm (hpartner d1 hm1).2)
          (heq ▸ hc_dyn_symm (hpartner d2 hm2).2)
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hm1 hm2
        obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := hm1 <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ :=
          hm2 <;>
          obtain ⟨rfl, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj1 h3n_le)
            (lt_of_lt_of_le hj2 h3n_le) (by omega) (by omega) hu <;> first | rfl | omega
      have hsub_ex : (eβ.toFinset.image fun d => if h : d ∈ eβ then partner d h else 0) ⊆
          (hcElemAssocList m n).toFinset := by
        intro y hy; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        have hm' := List.mem_toFinset.mp hd; simp only [hm', ↓reduceDIte]
        exact List.mem_toFinset.mpr (hpartner d hm').1
      have hcard_ex : (hcElemAssocList m n).toFinset.card ≤ 9 * n :=
        (List.toFinset_card_le _).trans (by
          simp only [hcElemAssocList_eq, List.length_flatMap, List.length_cons, List.length_nil]
          rw [show (List.range (3 * n)).map (fun _ => 3) = List.replicate (3 * n) 3 by
            simp [List.map_const'], List.sum_replicate, smul_eq_mul]; omega)
      have hcard_im : (eβ.toFinset.image fun d => if h : d ∈ eβ then partner d h else 0).card =
        9 * n := by
        rw [Finset.card_image_of_injOn hinj_p, List.toFinset_card_of_nodup hnd_eβ, hβ_len]
      have hEq := Finset.eq_of_subset_of_card_le hsub_ex (by omega)
      have hw_im : w ∈ eβ.toFinset.image fun d => if h : d ∈ eβ then partner d h else 0 := by
        rw [hEq]; exact List.mem_toFinset.mpr hwex
      obtain ⟨d, hd, hdw⟩ := Finset.mem_image.mp hw_im
      have hdm := List.mem_toFinset.mp hd; simp only [hdm, ↓reduceDIte] at hdw
      have hdu_dist : hcDist m d.u = 3 * m + 1 := by
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hdm
        obtain ⟨j, hj, rfl | rfl | rfl⟩ := hdm <;>
          exact (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) (by omega)).2
      exact ⟨d.u, hdw ▸ hc_dyn_symm (hpartner d hdm).2, Or.inr hdu_dist⟩
    · obtain ⟨v, hdv, _, hv1, hv2, _⟩ := hαW_dyn w hw h1 h2 hwex
      exact ⟨v, hdv, Or.inl ⟨hv1, hv2⟩⟩
  -- Step 3: For EVERY `i < 3n`, `weight (φ (hcRoot m) (hcElem m i)) ≥ m + 1 + 2μ`,
  -- and equality forces a port node `p ∈ P` with `HasDynamicLink N p v`, `hcHamming m v c' =
  -- 1`,
  -- and `HasDynamicLink N c' (hcElem m i)` for a β-demand `(c', hcElem m i)`!
  have h1_char : ∀ i < 3 * n,
      (m : ℚ) + 1 + 2 * μ ≤ FlowPath.weight G μ (hcRoot m) (φ (hcRoot m) (hcElem m i)) ∧
      (FlowPath.weight G μ (hcRoot m) (φ (hcRoot m) (hcElem m i)) = (m : ℚ) + 1 + 2 * μ →
        ∃ p ∈ hcPortList m n, ∃ v, ∃ j < 3 * n, ∃ t < 3,
          G.HasDynamicLink N p v ∧
          hcHamming m v (hcAssocClause m j t) = 1 ∧
          G.HasDynamicLink N (hcAssocClause m j t) (hcElem m i) ∧
          (x.clauses.getD j []).getD t 0 = i) := by
    intro i hi
    have hdm : ⟨hcRoot m, hcElem m i, 1⟩ ∈ e1 :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    obtain ⟨hval_p, hbd_p⟩ := hφ _ (List.mem_append_right _ hdm)
    have halt_p : FlowPath.alternations (φ (hcRoot m) (hcElem m i)) ≤ 3 := by
      have := hbd_p.1; exact_mod_cast this
    obtain ⟨q, hq_v, hq_a, hq_w, hq_nc⟩ := hc_elim_consec_dyn hμ0 hN _ hval_p
    have hq_alt3 : FlowPath.alternations q ≤ 3 := le_trans hq_a halt_p
    have hroot_lt : hcRoot m < 2 ^ (8 * m) := Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
    have helem_d := hcElem_dist (lt_of_lt_of_le hi h3n_le)
    -- Helper: any node `u` with a dynamic link `(u, v)` that is NOT an `α`- or `β`-link has
    -- `hcDist m u ≥ m`
    -- (and `hcDist m u = m` iff `u ∈ P`!) and `v ∉ W`!
    -- Even cleaner: prove directly for each of the 4 cases of `hc_sigma3_structure`!
    -- Helper: for any `d_step`, `hc_weight_eq_counts` on `s1 ++ [d] ++ s2` etc.
    have hstat_wt : ∀ a b (s : List AugmentedStep),
        FlowPath.IsValid G N a b s → (∀ z ∈ s, z.isDynamic = false) →
        FlowPath.weight G μ a s = (s.length : ℚ) := fun a b s hs hst => by
      rw [hc_weight_eq_counts hs,
          List.filter_eq_self.mpr (fun z hz => by simp [hst z hz]),
          List.filter_eq_nil_iff.mpr (fun z hz => by simp [hst z hz])]
      simp
    -- Helper: if `u` has dynamic link to `v` and `hcDist m u ≤ m + 5` and `u ∉ P`, then `v =
    -- hcComp m u`!
    have hlow_comp : ∀ u v, u < 2 ^ (8 * m) → hcDist m u ≤ m + 5 → u ∉ hcPortList m n →
        G.HasDynamicLink N u v → v = hcComp m u := fun u v hu hdu huP huv =>
      hc_dyn_deg1 hN huv (hαP_dyn u hu hdu huP)
    -- Helper: `hcDist m (hcComp m u) = 8m - hcDist m u` and `v ∈ W` forces `u` to be in `W` or
    -- `V_{3m+1}`!
    have hW_forced : ∀ v u, v < 2 ^ (8 * m) → 4 * m - 3 ≤ hcDist m v → hcDist m v ≤ 4 * m + 3 →
        G.HasDynamicLink N u v →
        (4 * m - 3 ≤ hcDist m u ∧ hcDist m u ≤ 4 * m + 3) ∨ hcDist m u = 3 * m + 1 := by
      intro v u hv h1 h2 huv
      obtain ⟨w, hvw, hw⟩ := hW_all_dyn v hv h1 h2
      rw [hc_dyn_deg1 hN (hc_dyn_symm huv) hvw]; exact hw
    -- Helper: `FlowPath.IsValid` preserves `< 2^(8*m)` at every intermediate node!
    have hvalid_lt : ∀ a b (s : List AugmentedStep), FlowPath.IsValid G N a b s →
        a < 2 ^ (8 * m) → FlowPath.endpoint a s < 2 ^ (8 * m) := by
      intro a b s hs ha
      induction s generalizing a with
      | nil => simpa using ha
      | cons st rs ih =>
        cases hst : st.isDynamic <;> simp only [FlowPath.isValid_cons, hst,
          Bool.false_eq_true,
          ↓reduceIte] at hs
        · exact ih st.next hs.2 ((hasStaticLink_hypercube_iff m a st.next).mp hs.1).2.1
        · obtain ⟨q', hq', hcases⟩ := hs.1
          have hlt := hN.1 q' hq'
          have hsw_len : G.switchLinks.length = 2 ^ (8 * m) := by
            have hsw : G.switchLinks = (List.range (2 ^ (8 * m))).map fun u => (u, 0) := by
              simp only [G, singleSwitchHybrid_eq, hypercubeGraph_eq]
              simp only [List.length_range, List.range_one, List.map_cons, List.map_nil]
              induction (2 ^ (8 * m)) with
              | zero => simp
              | succ k ihk => rw [List.range_succ, List.flatMap_append, ihk]; simp
            simp [hsw]
          have hsn_lt : st.next < 2 ^ (8 * m) := by
            rw [hsw_len] at hlt
            rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [singleSwitch1_getD _ (by simp [hypercubeGraph_eq]; omega)] at h2
              dsimp only at h2; omega
            · rw [singleSwitch1_getD _ (by simp [hypercubeGraph_eq]; omega)] at h1
              dsimp only at h1; omega
          exact ih st.next hs.2 hsn_lt
    have hvalid_end : ∀ a b (s : List AugmentedStep), FlowPath.IsValid G N a b s →
        FlowPath.endpoint a s = b := by
      intro a b s hs; induction s generalizing a with
      | nil => exact hs | cons st rs ih => exact ih st.next hs.2
    -- Now analyze the 4 cases of `hc_sigma3_structure hq_alt3 hq_nc`!
    rcases hc_sigma3_structure hq_alt3 hq_nc with h0 | ⟨s1, d, s2, hq_eq, hd, hs1, hs2⟩ |
      ⟨s1, d1, s2, d2, hq_eq, hd1, hd2, hs2_pos, hs1, hs2⟩ |
      ⟨d1, s2, d2, s3, hq_eq, hd1, hd2, hs2_pos, hs2, hs3⟩
    · -- Case 0: all static → `weight q ≥ 4m > m + 1 + 2μ`!
      have hham := hc_static_walk_ge_hamming hq_v h0
      rw [hcHamming_hcRoot, helem_d.2] at hham
      have hwt_q := hstat_wt _ _ q hq_v h0
      have hm_q : (m : ℚ) ≤ (q.length : ℚ) / 4 := by
        have : (4 * m : ℚ) ≤ (q.length : ℚ) := by exact_mod_cast hham
        linarith
      have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
      refine ⟨by linarith, fun heq => by linarith⟩
    · -- Case 1: `q = s1 ++ [d] ++ s2` (1 dynamic link `u →_d v`)
      rw [hq_eq] at hq_v
      obtain ⟨hv1d, hv2⟩ := hc_isValid_append_iff.mp hq_v
      obtain ⟨hv1, hvd⟩ := hc_isValid_append_iff.mp hv1d
      rw [FlowPath.endpoint_append] at hv2
      set u := FlowPath.endpoint (hcRoot m) s1
      simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd, ↓reduceIte] at hvd
      have hu_lt : u < 2 ^ (8 * m) := hvalid_lt _ _ s1 hv1 hroot_lt
      have hv_lt : d.next < 2 ^ (8 * m) := by
        refine hvalid_lt u d.next [d] ?_ hu_lt
        simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd, ↓reduceIte, and_true]
        exact hvd.1
      have hs1_ge : hcDist m u ≤ s1.length := by
        simpa [hcHamming_hcRoot] using hc_static_walk_ge_hamming hv1 hs1
      have hs2_ge : hcHamming m d.next (hcElem m i) ≤ s2.length :=
        hc_static_walk_ge_hamming (by simpa using hv2) hs2
      have hwt_q : FlowPath.weight G μ (hcRoot m) q =
        (s1.length : ℚ) + μ + (s2.length : ℚ) := by
        rw [hq_eq, FlowPath.weight_append, FlowPath.weight_append, FlowPath.endpoint_append,
            hstat_wt _ _ s1 hv1 hs1,
            hstat_wt _ _ s2 (by simpa using hv2) hs2]
        simp [ hd]
      have hge_strict : (m : ℚ) + 1 + 2 * μ < FlowPath.weight G μ (hcRoot m) q := by
        rw [hwt_q]
        have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
        by_cases hdu : hcDist m u ≤ m + 5
        · by_cases huP : u ∈ hcPortList m n
          · -- `u ∈ P` (`hcDist m u = m`), so `d.next ∉ W` → `s2.length ≥ 4`!
            have hdu_m : hcDist m u = m := by
              obtain ⟨k, hk, hku⟩ := List.mem_map.mp huP
              rw [← hku]
              exact (hcPort_dist (m := m) (lt_of_lt_of_le (List.mem_range.mp hk) (by omega))).2
            have hv_notW : ¬ (4 * m - 3 ≤ hcDist m d.next ∧ hcDist m d.next ≤ 4 * m + 3) := by
              rintro ⟨hw1, hw2⟩
              rcases hW_forced d.next u hv_lt hw1 hw2 hvd.1 with ⟨hu1, _⟩ | hu3
              · omega
              · omega
            have hham4 : 4 ≤ hcHamming m d.next (hcElem m i) := by
              have h1 := hcDist_le_add_hcHamming m d.next (hcElem m i)
              have h2 := hcDist_le_add_hcHamming m (hcElem m i) d.next
              rw [hcHamming_symm] at h2; rw [helem_d.2] at h1 h2; omega
            have h1q : (m : ℚ) ≤ (s1.length : ℚ) := by exact_mod_cast (hdu_m ▸ hs1_ge)
            have h2q : (4 : ℚ) ≤ (s2.length : ℚ) := by exact_mod_cast (le_trans hham4 hs2_ge)
            linarith
          · -- `u ∈ V_{≤ m+5} \ P`, so `d.next = hcComp m u`, hence
            -- `hcDist m d.next = 8m - hcDist m u`!
            have hcomp := hlow_comp u d.next hu_lt hdu huP hvd.1
            have hd_v : hcDist m d.next = 8 * m - hcDist m u := by rw [hcomp, hcDist_hcComp]
            have htri := hcDist_le_add_hcHamming m d.next (hcElem m i)
            rw [helem_d.2, hd_v] at htri
            have hsum : 4 * m ≤ s1.length + s2.length := by omega
            have hsq : (4 * m : ℚ) ≤ (s1.length : ℚ) + (s2.length : ℚ) := by exact_mod_cast hsum
            linarith
        · -- `hcDist m u ≥ m + 6`: already `s1.length ≥ m + 6 > m + 1 + μ`!
          have h1q : (m : ℚ) + 6 ≤ (s1.length : ℚ) := by
            exact_mod_cast (show m + 6 ≤ s1.length by omega)
          have h2q : (0 : ℚ) ≤ (s2.length : ℚ) := by positivity
          linarith
      refine ⟨by linarith, fun heq => by linarith⟩
    · -- Case 2a: `q = s1 ++ [d1] ++ s2 ++ [d2]` (`s2.length ≥ 1`, `d2` ends at `hcElem m i`)
      rw [hq_eq] at hq_v
      obtain ⟨hv12, hvd2⟩ := hc_isValid_append_iff.mp hq_v
      obtain ⟨hv1d1, hv2⟩ := hc_isValid_append_iff.mp hv12
      obtain ⟨hv1, hvd1⟩ := hc_isValid_append_iff.mp hv1d1
      rw [FlowPath.endpoint_append] at hv2 hvd2
      rw [FlowPath.endpoint_append] at hvd2
      set u1 := FlowPath.endpoint (hcRoot m) s1
      set v1 := d1.next
      set u2 := FlowPath.endpoint v1 s2
      simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd1, hd2, ↓reduceIte] at hvd1 hvd2
      have hu1_lt : u1 < 2 ^ (8 * m) := hvalid_lt _ _ s1 hv1 hroot_lt
      have hv1_lt : v1 < 2 ^ (8 * m) := by
        refine hvalid_lt u1 v1 [d1] ?_ hu1_lt
        simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd1, ↓reduceIte]
        exact ⟨hvd1.1, rfl⟩
      have hu2_lt : u2 < 2 ^ (8 * m) :=
        hvalid_lt _ _ s2 (by simpa using hv2) hv1_lt
      have hd2_link : G.HasDynamicLink N u2 (hcElem m i) := by
        simpa [u2, v1] using hvd2.2 ▸ hvd2.1
      -- Since `hcElem m i ∈ X` has a UNIQUE β-dynamic link `(c', hcElem m i)`, `u2` MUST be
      -- `c'`!
      have ⟨j, hj, t, ht, hu2_eq, hcl_i⟩ : ∃ j < 3 * n, ∃ t < 3,
          u2 = hcAssocClause m j t ∧ (x.clauses.getD j []).getD t 0 = i := by
        -- Use `hβ_char` + `hβ_3n`: `hcElem m i` has a dynamic link in `eβ` (from `eβ_dyn`
        -- surjectivity)!
        -- Reuse the exact 1-line dynamic-partner uniqueness on `hcElem m i`:
        let eβμ := eβ.filter fun d => decide (FlowPath.weight G μ d.u (φ d.u d.v) = μ)
        have hmem_eβμ : ∃ d ∈ eβμ, d.v = hcElem m i ∧ G.HasDynamicLink N d.u d.v := by
          -- Same 5-line surjectivity of `Demand.v` on `eβμ`!
          have hdyn_μ : ∀ d ∈ eβμ, G.HasDynamicLink N d.u d.v := fun d hd =>
            (hβ_char d (List.mem_filter.mp hd).1).elim And.right fun h => by
              have := of_decide_eq_true (List.mem_filter.mp hd).2; linarith [h.1]
          have hinj_v : Set.InjOn Demand.v ↑eβμ.toFinset := fun d1 hd1 d2 hd2 hv => by
            have h1 := List.mem_toFinset.mp hd1; have h2 := List.mem_toFinset.mp hd2
            have hu : d1.u = d2.u :=
              hc_dyn_deg1 hN (hc_dyn_symm (hdyn_μ d1 h1)) (hv ▸ hc_dyn_symm (hdyn_μ d2 h2))
            have hm1 := (List.mem_filter.mp h1).1; have hm2 := (List.mem_filter.mp h2).1
            simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hm1 hm2
            obtain ⟨j1, hj1, rfl | rfl | rfl⟩ := hm1 <;> obtain ⟨j2, hj2, rfl | rfl | rfl⟩ :=
              hm2 <;>
              obtain ⟨rfl, ht⟩ := hcAssocClause_inj (by omega) (lt_of_lt_of_le hj1 h3n_le)
                (lt_of_lt_of_le hj2 h3n_le) (by omega) (by omega) hu <;> first | rfl | omega
          have hsub_X : eβμ.toFinset.image Demand.v ⊆ (Finset.range (3 * n)).image (hcElem m) := by
            intro v hv; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨i', hi', hdv⟩ :=
              (hβ_basic d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1).2.2.1
            exact Finset.mem_image.mpr ⟨i', Finset.mem_range.mpr hi', hdv.symm⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub_X (by
            rw [Finset.card_image_of_injOn hinj_v,
              List.toFinset_card_of_nodup (hnd_eβ.filter _), hβ_3n,
                Finset.card_image_of_injOn (fun a ha b hb h =>
                  hcElem_inj (lt_of_lt_of_le (Finset.mem_range.mp ha) h3n_le) (lt_of_lt_of_le
                    (Finset.mem_range.mp hb) h3n_le) h), Finset.card_range])
          have hmem : hcElem m i ∈ eβμ.toFinset.image Demand.v := by
            rw [hEq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
          obtain ⟨d, hd, hdv⟩ := Finset.mem_image.mp hmem
          exact ⟨d, List.mem_toFinset.mp hd, hdv, hdyn_μ d (List.mem_toFinset.mp hd)⟩
        obtain ⟨d, hdm, hdv, hdl⟩ := hmem_eβμ
        have hu2_d : u2 = d.u := hc_dyn_deg1 hN (hc_dyn_symm hd2_link) (hdv ▸ hc_dyn_symm hdl)
        have hd_mem := (List.mem_filter.mp hdm).1
        simp only [eβ, hcEBeta_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hd_mem
        obtain ⟨j, hj, rfl | rfl | rfl⟩ := hd_mem
        · exact ⟨j, hj, 0, by omega, hu2_d, hcElem_inj (by
            have hc := hwf.2.2.2.1 (x.clauses.getD j [])
              (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
            exact lt_of_lt_of_le (by rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt
              (by rw [hc.1]; omega))) h3n_le)
            (lt_of_lt_of_le hi h3n_le) hdv⟩
        · exact ⟨j, hj, 1, by omega, hu2_d, hcElem_inj (by
            have hc := hwf.2.2.2.1 (x.clauses.getD j [])
              (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
            exact lt_of_lt_of_le (by rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt
              (by rw [hc.1]; omega))) h3n_le)
            (lt_of_lt_of_le hi h3n_le) hdv⟩
        · exact ⟨j, hj, 2, by omega, hu2_d, hcElem_inj (by
            have hc := hwf.2.2.2.1 (x.clauses.getD j [])
              (hc_getD_mem_of_lt (by rw [hwf.2.1, ← hn_eq]; exact hj))
            exact lt_of_lt_of_le (by rw [hn_eq]; exact hc.2.2 _ (hc_getD_mem_of_lt
              (by rw [hc.1]; omega))) h3n_le)
            (lt_of_lt_of_le hi h3n_le) hdv⟩
      have hu2_dist : hcDist m u2 = 3 * m + 1 := by
        rw [hu2_eq]; exact (hcAssocClause_dist (by omega) (lt_of_lt_of_le hj h3n_le) ht).2
      have hs1_ge : hcDist m u1 ≤ s1.length := by
        simpa [hcHamming_hcRoot] using hc_static_walk_ge_hamming hv1 hs1
      have hs2_ge : hcHamming m v1 u2 ≤ s2.length :=
        hc_static_walk_ge_hamming
          (by simpa [u2, v1, FlowPath.endpoint_append] using hv2) hs2
      have hwt_q : FlowPath.weight G μ (hcRoot m) q =
          (s1.length : ℚ) + (s2.length : ℚ) + 2 * μ := by
        rw [hq_eq, FlowPath.weight_append, FlowPath.weight_append, FlowPath.weight_append,
            FlowPath.endpoint_append, FlowPath.endpoint_append, FlowPath.endpoint_append,
            hstat_wt _ _ s1 hv1 hs1,
            hstat_wt _ _ s2 (by simpa using hv2) hs2]
        simp [ hd1, hd2]; ring
      have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
      by_cases hdu1 : hcDist m u1 ≤ m + 5
      · by_cases hu1P : u1 ∈ hcPortList m n
        · -- `u1 ∈ P`: `s1.length ≥ m`, `s2.length ≥ 1`, so `weight q ≥ m + 1 + 2μ`!
          have hdu1_m : hcDist m u1 = m := by
            obtain ⟨k, hk, hku⟩ := List.mem_map.mp hu1P
            rw [← hku]
            exact (hcPort_dist (m := m) (lt_of_lt_of_le (List.mem_range.mp hk) (by omega))).2
          have h1q : (m : ℚ) ≤ (s1.length : ℚ) := by exact_mod_cast (hdu1_m ▸ hs1_ge)
          have h2q : (1 : ℚ) ≤ (s2.length : ℚ) := by exact_mod_cast hs2_pos
          refine ⟨by rw [hwt_q] at hq_w; linarith, fun heq => ?_⟩
          have hq_eq_w : FlowPath.weight G μ (hcRoot m) q = (m : ℚ) + 1 + 2 * μ := by linarith
          rw [hwt_q] at hq_eq_w
          have hs2_eq1 : s2.length = 1 := by
            have : (s2.length : ℚ) = 1 := by linarith
            exact_mod_cast this
          have hham1 : hcHamming m v1 u2 = 1 := by
            have hne_vu : v1 ≠ u2 := by
              intro hc
              -- `s2` is a static walk of length 1 from `v1` to `v1`, impossible (loopless)!
              obtain ⟨st, hs2_eq⟩ := List.length_eq_one_iff.mp hs2_eq1
              have hst := hs2 st (by simp [hs2_eq])
              have hv2' : FlowPath.IsValid G N v1 v1 [st] := by
                rw [hs2_eq] at hv2
                simp only [FlowPath.endpoint_nil, FlowPath.endpoint_cons,
                  FlowPath.endpoint_append] at hv2
                have hv2'' : FlowPath.IsValid G N v1 u2 [st] := by
                  simpa [u2, v1, hs2_eq] using hv2
                rwa [← hc] at hv2''
              simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hst, Bool.false_eq_true,
                ↓reduceIte] at hv2'
              have := ((hasStaticLink_hypercube_iff m v1 st.next).mp hv2'.1).2.2
              rw [hv2'.2] at this; simp [hcHamming_eq] at this
            have hpos_h : 1 ≤ hcHamming m v1 u2 := by
              by_contra h0; push Not at h0
              have h0' : hcHamming m v1 u2 = 0 := by omega
              simp only [hcHamming_eq] at h0'; rw [List.length_eq_zero_iff,
                List.filter_eq_nil_iff] at h0'
              apply hne_vu; apply Nat.eq_of_testBit_eq; intro k
              by_cases hk : k < 8 * m
              · have := h0' k (List.mem_range.mpr hk); simpa using this
              · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv1_lt (Nat.pow_le_pow_right (by omega)
                (by omega))),
                    Nat.testBit_lt_two_pow (lt_of_lt_of_le hu2_lt (Nat.pow_le_pow_right (by omega)
                      (by omega)))]
            omega
          exact ⟨u1, hu1P, v1, j, hj, t, ht, hvd1.1, hu2_eq ▸ hham1, hu2_eq ▸ hd2_link, hcl_i⟩
        · -- `u1 ∈ V_{≤ m+5} \ P`: `v1 = hcComp m u1`, so `s1.length + s2.length ≥ 5m - 1 > m + 1`!
          have hcomp := hlow_comp u1 v1 hu1_lt hdu1 hu1P hvd1.1
          have hdv1 : hcDist m v1 = 8 * m - hcDist m u1 := by rw [hcomp, hcDist_hcComp]
          have htri := hcDist_le_add_hcHamming m v1 u2
          rw [hdv1, hu2_dist] at htri
          have hsum : 5 * m - 1 ≤ s1.length + s2.length := by omega
          have hsq : (5 * m - 1 : ℚ) ≤ (s1.length : ℚ) + (s2.length : ℚ) := by
            have : (5 * m - 1 : ℕ) + 1 = 5 * m := by omega
            have hq' : ((5 * m - 1 : ℕ) : ℚ) + 1 = 5 * (m : ℚ) := by exact_mod_cast this
            have hle' := (Nat.cast_le (α := ℚ)).mpr hsum; push_cast at hle'; linarith
          refine ⟨by rw [hwt_q] at hq_w; linarith, fun heq => by rw [hwt_q] at hq_w; linarith⟩
      · -- `hcDist m u1 ≥ m + 6`, `s2.length ≥ 1`: `weight q ≥ m + 7 + 2μ > m + 1 + 2μ`!
        have h1q : (m : ℚ) + 6 ≤ (s1.length : ℚ) := by
          exact_mod_cast (show m + 6 ≤ s1.length by omega)
        have h2q : (1 : ℚ) ≤ (s2.length : ℚ) := by exact_mod_cast hs2_pos
        refine ⟨by rw [hwt_q] at hq_w; linarith, fun heq => by rw [hwt_q] at hq_w; linarith⟩
    · -- Case 2b: `q = [d1] ++ s2 ++ [d2] ++ s3` (`s2.length ≥ 1`, `d1` starts at `r`)
      rw [hq_eq] at hq_v
      obtain ⟨hv12, hv3⟩ := hc_isValid_append_iff.mp hq_v
      obtain ⟨hvd1s2, hvd2⟩ := hc_isValid_append_iff.mp hv12
      obtain ⟨hvd1, hv2⟩ := hc_isValid_append_iff.mp hvd1s2
      rw [FlowPath.endpoint_append] at hv3 hvd2
      rw [FlowPath.endpoint_append] at hv3
      set v1 := d1.next
      set u2 := FlowPath.endpoint v1 s2
      set v2 := d2.next
      simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd1, hd2, ↓reduceIte] at hvd1 hvd2
      -- Since `r ∈ V_0 ⊆ V_{≤ m+5} \ P`, `v1 = hcComp m r = 0` (`hcDist m v1 = 8m`)!
      have hr_notP : hcRoot m ∉ hcPortList m n := fun hc => by
        obtain ⟨k, hk, heq⟩ := List.mem_map.mp hc
        have hd' := (hcPort_dist (m := m) (lt_of_lt_of_le (List.mem_range.mp hk) (by omega))).2
        rw [heq, hcDist_hcRoot] at hd'; omega
      have hv1_eq : v1 = hcComp m (hcRoot m) :=
        hlow_comp (hcRoot m) v1 hroot_lt (by rw [hcDist_hcRoot]; omega) hr_notP hvd1.1
      have hv1_lt : v1 < 2 ^ (8 * m) := hv1_eq ▸ hcComp_lt hroot_lt
      have hu2_lt : u2 < 2 ^ (8 * m) :=
        hvalid_lt _ _ s2 (by simpa using hv2) hv1_lt
      have hv2_lt : v2 < 2 ^ (8 * m) := by
        refine hvalid_lt u2 v2 [d2] ?_ hu2_lt
        simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hd2, ↓reduceIte]
        exact ⟨hvd2.1, rfl⟩
      have hs2_ge : 8 * m - hcDist m u2 ≤ s2.length := by
        have : hcHamming m v1 u2 ≤ s2.length :=
          hc_static_walk_ge_hamming
            (by simpa [u2, v1, FlowPath.endpoint_append] using hv2) hs2
        rwa [hv1_eq, hcHamming_compRoot] at this
      have hs3_ge : hcHamming m v2 (hcElem m i) ≤ s3.length :=
        hc_static_walk_ge_hamming (by simpa using hv3) hs3
      have hwt_q : FlowPath.weight G μ (hcRoot m) q =
          (s2.length : ℚ) + (s3.length : ℚ) + 2 * μ := by
        rw [hq_eq, FlowPath.weight_append, FlowPath.weight_append, FlowPath.weight_append,
            FlowPath.endpoint_append, FlowPath.endpoint_append, FlowPath.endpoint_append,
            hstat_wt _ _ s2 (by simpa using hv2) hs2,
            hstat_wt _ _ s3 (by simpa using hv3) hs3]
        simp [ hd1, hd2]; ring
      have hm6_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
      have hge_strict : (m : ℚ) + 1 + 2 * μ < FlowPath.weight G μ (hcRoot m) q := by
        rw [hwt_q]
        by_cases hs2_big : m + 1 ≤ s2.length
        · by_cases hs3_pos : 1 ≤ s3.length
          · have h1q : (m : ℚ) + 1 ≤ (s2.length : ℚ) := by exact_mod_cast hs2_big
            have h2q : (1 : ℚ) ≤ (s3.length : ℚ) := by exact_mod_cast hs3_pos
            linarith
          · -- `s3 = []` → `v2 = hcElem m i`, so `u2` is the unique β-partner `c' ∈ V_{3m+1}`,
            -- hence `s2.length ≥ 8m - (3m+1) = 5m - 1 > m + 1`!
            have hs3_nil : s3 = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hv2_eq : v2 = hcElem m i := by
              have := hvalid_end _ _ s3 (by simpa using hv3)
              simpa [hs3_nil] using this
            have hu2_d : (4 * m - 3 ≤ hcDist m u2 ∧ hcDist m u2 ≤ 4 * m + 3) ∨
                hcDist m u2 = 3 * m + 1 :=
              hW_forced v2 u2 hv2_lt (by rw [hv2_eq, helem_d.2]; omega)
                (by rw [hv2_eq, helem_d.2]; omega)
                (by simpa [u2, v1, v2] using hvd2.1)
            have hs2_4m : 4 * m - 3 ≤ s2.length := by rcases hu2_d with ⟨_, h⟩ | h <;> omega
            have h1q : (4 * m - 3 : ℚ) ≤ (s2.length : ℚ) := by
              have hle' := (Nat.cast_le (α := ℚ)).mpr hs2_4m
              have hsub : ((4 * m - 3 : ℕ) : ℚ) + 3 = 4 * (m : ℚ) := by
                have : (4 * m - 3) + 3 = 4 * m := by omega
                exact_mod_cast this
              linarith
            have h2q : (0 : ℚ) ≤ (s3.length : ℚ) := by positivity
            linarith
        · -- `s2.length ≤ m`, so `hcDist m u2 ≥ 7m` → `hcDist m (hcComp m u2) ≤ m ≤ m + 5`!
          set z := hcComp m u2
          have hz_lt : z < 2 ^ (8 * m) := hcComp_lt hu2_lt
          have hdz : hcDist m z ≤ m := by rw [hcDist_hcComp]; omega
          by_cases hzP : z ∈ hcPortList m n
          · -- `z ∈ P` (`hcDist m z = m`), so `s2.length ≥ m`, AND `d2` is not `α`/`β`, so
            -- `v2 ∉ W` → `s3.length ≥ 4`!
            have hdz_m : hcDist m z = m := by
              obtain ⟨k, hk, hkz⟩ := List.mem_map.mp hzP
              rw [← hkz]
              exact (hcPort_dist (m := m) (lt_of_lt_of_le (List.mem_range.mp hk) (by omega))).2
            have hdu2 : hcDist m u2 = 7 * m := by
              have := hcDist_hcComp m u2; change hcDist m z = 8 * m - hcDist m u2 at this; omega
            have hv2_notW : ¬ (4 * m - 3 ≤ hcDist m v2 ∧ hcDist m v2 ≤ 4 * m + 3) := by
              rintro ⟨hw1, hw2⟩
              rcases hW_forced v2 u2 hv2_lt hw1 hw2
                (by simpa [u2, v1, v2] using hvd2.1) with ⟨_, hu2⟩ | hu3 <;>
                omega
            have hham4 : 4 ≤ hcHamming m v2 (hcElem m i) := by
              have h1 := hcDist_le_add_hcHamming m v2 (hcElem m i)
              have h2 := hcDist_le_add_hcHamming m (hcElem m i) v2
              rw [hcHamming_symm] at h2; rw [helem_d.2] at h1 h2; omega
            have h1q : (m : ℚ) ≤ (s2.length : ℚ) := by
              exact_mod_cast (show m ≤ s2.length by omega)
            have h2q : (4 : ℚ) ≤ (s3.length : ℚ) := by exact_mod_cast (le_trans hham4 hs3_ge)
            linarith
          · -- `z ∈ V_{≤ m+5} \ P`: `v2 = z`, so
            -- `s2.length + s3.length ≥ hcDist m z + (4m - hcDist m z) = 4m`!
            have hv2_eq : v2 = z := by
              have hcomp := hαP_dyn z hz_lt (by omega) hzP
              rw [hcComp_hcComp] at hcomp
              exact hc_dyn_deg1 hN (by simpa [u2, v1, v2] using hvd2.1)
                (hc_dyn_symm hcomp)
            have htri := hcDist_le_add_hcHamming m (hcElem m i) v2
            rw [hcHamming_symm, helem_d.2] at htri
            rw [hv2_eq] at htri hs3_ge
            have hsum : 4 * m ≤ s2.length + s3.length := by
              have := hcDist_hcComp m u2; change hcDist m z = 8 * m - hcDist m u2 at this; omega
            have hsq : (4 * m : ℚ) ≤ (s2.length : ℚ) + (s3.length : ℚ) := by exact_mod_cast hsum
            linarith
      refine ⟨by linarith, fun heq => by linarith⟩
  -- Step 4: Total `1`-demand cost is `≤ κ_1 = 3n(m+1+2μ)`, so EVERY `i < 3n` achieves EQUALITY!
  have h1_ub : (e1.map fun d => d.amount * FlowPath.weight G μ d.u (φ d.u d.v)).sum ≤
      3 * (n : ℚ) * ((m : ℚ) + 1 + 2 * μ) := by
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
        hα_cost, hβ_cost] at hcost
    linarith
  exact hc_backward_step5 hwf hn_eq hm6 h3n_le hN h1_ub h1_char

end Papers.arxiv_2401_13359
