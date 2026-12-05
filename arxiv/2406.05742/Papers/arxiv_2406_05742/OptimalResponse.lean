module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.OptimalResponseNP
public import Papers.arxiv_2406_05742.OptimalResponseReductionProof
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Optimal Response on (Connected, Equal-Budget) Bipartite Graphs

This module proves **Theorem `thm:or`** and the accompanying **Remark** from Section 3 of
*A Little Aggression Goes a Long Way* (`arXiv:2406.05742`): **Optimal Response** is `NP`-complete
even when restricted to connected bipartite graphs with equal troop budgets `T_L = T_R`.

## Main results

* `Papers.arxiv_2406_05742.bipartiteOptimalResponse_npComplete`: **Theorem `thm:or`** —
  `Optimal Response` is `NP`-complete even on bipartite graphs.
* `Papers.arxiv_2406_05742.optimalResponse_npComplete`: `Optimal Response` is `NP`-complete.
* `Papers.arxiv_2406_05742.connectedEqualBudgetBipartiteOptimalResponse_npComplete`: Section 3
  Remark — `Optimal Response` remains `NP`-complete on connected bipartite graphs with `T_L = T_R`.

## References

* J. Krishnan, N. Misra, S. G. Nanoti, *A Little Aggression Goes a Long Way*, `arXiv:2406.05742`,
  2024.
-/

public section

namespace Papers.arxiv_2406_05742

open Cslib.Complexity

private theorem mainORInstance_mem_iff (x : MultiColoredCliqueInstance)
    (hk : 3 ≤ x.numColors) (hm : (colorPairsLt x.numColors).length ≤ (cleanEdges x).length) :
    mainORInstance x ∈ OptimalResponse ↔ x ∈ MultiColoredClique := by
  set k := x.numColors with ← hk_def
  set n := x.classSize with ← hn_def
  set N := padSize k n with ← hN_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  set zCount := (N - 1) * k - ck2 + 1 with ← hzCount_def
  have hck2_val : ck2 = k * (k - 1) / 2 := length_colorPairsLt k
  have hm3 : 3 ≤ m := by
    have : 3 ≤ k * (k - 1) / 2 := by
      have h1 : 6 ≤ k * (k - 1) := by
        have : 2 ≤ k - 1 := by omega
        nlinarith
      omega
    omega
  have hN : k + 3 ≤ N := padSize_ge_right k n
  have hnN : n ≤ N := padSize_ge_left k n
  have hN_pos : 0 < N := by omega
  have hck2_le : ck2 ≤ (N - 1) * k := by
    have : k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ _
    have : k * (k - 1) ≤ (N - 1) * k := by
      rw [Nat.mul_comm (N - 1) k]; exact Nat.mul_le_mul_left k (by omega)
    omega
  constructor
  · rintro ⟨_, τ, f₁', f₂', heval, hwin⟩
    obtain ⟨A, hA_card, hτ_le, hA_sub, rfl, rfl⟩ := mainORInstance_eval_reverse x hk hm3 heval
    simp only [hk_def, hn_def, hN_def] at hτ_le hA_sub
    obtain ⟨htR, htrR, htL, htrL⟩ := mainORInstance_final_counts x hk hm3 hA_sub
    simp only [hk_def, hn_def, hN_def, hes_def, hm_def, hck2_def, hzCount_def] at htR htrR htL htrL
    set prot := (Finset.range m).filter fun idx =>
      (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A
    have hprot_le : prot.card ≤ A.card * (A.card - 1) / 2 := by
      rw [← card_lt_pairs A]
      refine Finset.card_le_card_of_injOn (fun idx => es.getD idx (0, 0)) ?_ ?_
      · intro idx hidx
        have hidx' := Finset.mem_coe.mp hidx
        simp only [prot, Finset.mem_filter, Finset.mem_range] at hidx'
        have hge : es.getD idx (0, 0) = es[idx] := List.getD_eq_getElem _ _ hidx'.1
        have hb := cleanEdges_bounds (List.getElem_mem hidx'.1)
        simp only [List.get_eq_getElem, ← hge, hk_def, hn_def, hN_def] at hb
        exact Finset.mem_coe.mpr (by
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hidx'.2.1, hidx'.2.2⟩, hb.1⟩)
      · intro a ha b hb heq
        dsimp only at heq
        have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt] at heq
        exact (List.Nodup.getElem_inj_iff (nodup_cleanEdges x)).mp heq
    rw [boardOutcome_eq_lataWin_iff, htR, htL, htrR, htrL] at hwin
    have hAk : A.card = k := by
      by_contra hne
      have hlt : A.card ≤ k - 1 := by omega
      have hle_ck : A.card * (A.card - 1) / 2 ≤ (k - 1) * (k - 2) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hlt (by omega))
      have hdiff : (k - 1) * (k - 2) / 2 + (k - 1) = k * (k - 1) / 2 := by
        have hmul : k * (k - 1) = (k - 1) * (k - 2) + 2 * (k - 1) := by
          cases k with
          | zero => omega
          | succ k' =>
              cases k' with
              | zero => omega
              | succ k'' => simp; ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have htr_lt : prot.card + zCount < k * N - A.card := by
        have : (N - 1) * k = k * N - k := by
          rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rcases hwin with h | ⟨heq, _⟩ <;> omega
    have hprot_eq : prot.card = ck2 := by
      have h1 : prot.card ≤ ck2 := by rw [hck2_val, ← hAk]; exact hprot_le
      have h2 : (N - 1) * k = k * N - k := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
      have h3 : (k * N - k) * (2 * m) = 2 * m * k * N - k * (2 * m) := by
        rw [Nat.mul_sub_right_distrib, show k * N * (2 * m) = 2 * m * k * N by ring]
      have h4 : k * (2 * m + 1) = k * (2 * m) + k := by ring
      have h5 : k * (2 * m) ≤ 2 * m * k * N := by
        have hN1 : 1 ≤ N := by omega
        calc k * (2 * m) = 2 * m * k * 1 := by ring
          _ ≤ 2 * m * k * N := Nat.mul_le_mul_left _ hN1
      rcases hwin with h | ⟨heq, htr⟩
      · omega
      · rw [hAk, h3, h4] at htr; omega
    have himg_eq : prot.image (fun idx => es.getD idx (0, 0)) =
        (A ×ˢ A).filter fun p : ℕ × ℕ => p.1 < p.2 := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
        simp only [prot, Finset.mem_filter, Finset.mem_range] at hidx
        have hge : es.getD idx (0, 0) = es[idx] := List.getD_eq_getElem _ _ hidx.1
        have hb := cleanEdges_bounds (List.getElem_mem hidx.1)
        simp only [List.get_eq_getElem, ← hge, hk_def, hn_def, hN_def] at hb
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hidx.2.1, hidx.2.2⟩, hb.1⟩
      · rw [Finset.card_image_of_injOn, card_lt_pairs, hAk, ← hck2_val, hprot_eq]
        intro a ha b hb heq
        dsimp only at heq
        have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt] at heq
        exact (List.Nodup.getElem_inj_iff (nodup_cleanEdges x)).mp heq
    have hpairs : ∀ u ∈ A, ∀ v ∈ A, u < v → (u, v) ∈ es := by
      intro u hu v hv huv
      have hmem : (u, v) ∈ prot.image (fun idx => es.getD idx (0, 0)) := by
        rw [himg_eq]; simp [hu, hv, huv]
      obtain ⟨idx, hidx, heq⟩ := Finset.mem_image.mp hmem
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      rw [← heq, List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    have hA_props : ∀ u ∈ A, u / N < k ∧ u % N < n := by
      intro u hu
      have hex : ∃ v ∈ A, v ≠ u := by
        by_contra hno
        push Not at hno
        have hsub : A ⊆ {u} := fun v hv => Finset.mem_singleton.mpr (hno v hv)
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      obtain ⟨v, hv, hne⟩ := hex
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hb := cleanEdges_bounds (hpairs v hv u hu hlt)
        simp only [hk_def, hn_def, hN_def] at hb
        exact ⟨hb.2.2.2.1, hb.2.2.2.2.2.1⟩
      · have hb := cleanEdges_bounds (hpairs u hu v hv hlt)
        simp only [hk_def, hn_def, hN_def] at hb
        exact ⟨lt_trans hb.2.2.1 hb.2.2.2.1, hb.2.2.2.2.1⟩
    let colMap : {u // u ∈ A} → Fin k := fun u => ⟨u.1 / N, (hA_props u.1 u.2).1⟩
    have hinj : Function.Injective colMap := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      by_contra hne
      have hnev : u ≠ v := fun h => hne (Subtype.ext h)
      have hcol : u / N = v / N := congrArg Fin.val heq
      rcases lt_or_gt_of_ne hnev with hlt | hlt
      · have hb := cleanEdges_bounds (hpairs u hu v hv hlt)
        simp only [hk_def, hn_def, hN_def] at hb; omega
      · have hb := cleanEdges_bounds (hpairs v hv u hu hlt)
        simp only [hk_def, hn_def, hN_def] at hb; omega
    have hbij : Function.Bijective colMap :=
      (Fintype.bijective_iff_injective_and_card colMap).mpr
        ⟨hinj, by simp [hAk]⟩
    let eCol : Fin k ≃ {u // u ∈ A} := (Equiv.ofBijective colMap hbij).symm
    have hcol_eq : ∀ i : Fin k, (eCol i).1 / N = i.1 := by
      intro i
      exact congrArg Fin.val ((Equiv.ofBijective colMap hbij).apply_symm_apply i)
    refine ⟨fun i => ⟨(eCol i).1 % N, (hA_props (eCol i).1 (eCol i).2).2⟩, fun i j hij => ?_⟩
    have hne : (eCol i).1 ≠ (eCol j).1 := fun h => hij (eCol.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hb := cleanEdges_bounds (hpairs _ (eCol i).2 _ (eCol j).2 hlt)
      have hadj := hb.2.2.2.2.2.2
      simp only [hk_def, hn_def, hN_def, hcol_eq] at hadj
      exact hadj
    · have hb := cleanEdges_bounds (hpairs _ (eCol j).2 _ (eCol i).2 hlt)
      have hadj := hb.2.2.2.2.2.2
      simp only [hk_def, hn_def, hN_def, hcol_eq] at hadj
      exact ⟨hadj.2.1, hadj.1, hadj.2.2.1.symm, hadj.2.2.2.symm⟩
  · rintro ⟨f, hf⟩
    have hvp := mainORInstance_isTroopPlacement x hk hm3
    let τ : List ℕ := (List.range k).map fun c =>
      if hc : c < k then c * N + (f ⟨c, hc⟩).1 else 0
    let A : Finset ℕ := Finset.univ.image fun c : Fin k => c.1 * N + (f c).1
    have heval := mainORInstance_eval_forward x hk hm3 f
    have hA_sub : ∀ u ∈ A, u < k * N := by
      intro u hu
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hu
      have hj := lt_of_lt_of_le (f c).2 hnN
      have hmul : (c.1 + 1) * N ≤ k * N := Nat.mul_le_mul_right N c.2
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hA_card : A.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro c1 c2 h
        have hd := congrArg (· / N) h
        rw [(div_mod_unique (lt_of_lt_of_le (f c1).2 hnN)).1,
          (div_mod_unique (lt_of_lt_of_le (f c2).2 hnN)).1] at hd
        exact Fin.ext hd
    obtain ⟨htR, _, htL, _⟩ := mainORInstance_final_counts x hk hm3 hA_sub
    simp only [hk_def, hn_def, hN_def, hes_def, hm_def, hck2_def, hzCount_def] at htR htL
    set prot := (Finset.range m).filter fun idx =>
      (es.getD idx (0, 0)).1 ∈ A ∧ (es.getD idx (0, 0)).2 ∈ A
    have hprot_ge : ck2 ≤ prot.card := by
      have hcp_le : ((colorPairsLt k).toFinset).card ≤ prot.card := by
        have hmem_es : ∀ p ∈ (colorPairsLt k).toFinset,
            ∃ idx ∈ prot, ∃ h1 : p.1 < k, ∃ h2 : p.2 < k,
              es.getD idx (0, 0) = (p.1 * N + (f ⟨p.1, h1⟩).1, p.2 * N + (f ⟨p.2, h2⟩).1) := by
          intro ⟨c1, c2⟩ hp
          have ⟨h12, hc2⟩ := mem_colorPairsLt_iff.mp (List.mem_toFinset.mp hp)
          have hc1 : c1 < k := lt_trans h12 hc2
          have hadj := hf ⟨c1, hc1⟩ ⟨c2, hc2⟩ (fun h => Nat.ne_of_lt h12 (congrArg Fin.val h))
          have hpair_mem : (c1 * N + (f ⟨c1, hc1⟩).1, c2 * N + (f ⟨c2, hc2⟩).1) ∈ es :=
            mem_cleanEdges_iff.mpr ⟨c1, c2, (f ⟨c1, hc1⟩).1, (f ⟨c2, hc2⟩).1,
              h12, hc2, (f ⟨c1, hc1⟩).2, (f ⟨c2, hc2⟩).2, rfl, rfl, hadj.2.2.2⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpair_mem
          have hgetD : es.getD idx (0, 0) =
              (c1 * N + (f ⟨c1, hc1⟩).1, c2 * N + (f ⟨c2, hc2⟩).1) := by
            rw [List.getD_eq_getElem _ _ hidx]; exact hget
          refine ⟨idx, ?_, hc1, hc2, hgetD⟩
          simp only [prot, Finset.mem_filter, Finset.mem_range, hgetD]
          exact ⟨hidx, Finset.mem_image.mpr ⟨⟨c1, hc1⟩, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨⟨c2, hc2⟩, Finset.mem_univ _, rfl⟩⟩
        refine Finset.card_le_card_of_injOn
          (fun p => if hp : p ∈ (colorPairsLt k).toFinset then (hmem_es p hp).choose else 0)
          (fun p hp => by
            have hp' := Finset.mem_coe.mp hp
            exact Finset.mem_coe.mpr (by
              simp only [hp', ↓reduceDIte]; exact (hmem_es p hp').choose_spec.1))
          (fun p1 hp1 p2 hp2 heq => by
            have hp1' := Finset.mem_coe.mp hp1
            have hp2' := Finset.mem_coe.mp hp2
            simp only [hp1', hp2', ↓reduceDIte] at heq
            obtain ⟨_, _, _, h1⟩ := (hmem_es p1 hp1').choose_spec
            obtain ⟨_, _, _, h2⟩ := (hmem_es p2 hp2').choose_spec
            rw [heq] at h1
            have hpair := h1.symm.trans h2
            rcases Prod.mk.inj hpair with ⟨ha, hb⟩
            have hd1 := congrArg (· / N) ha
            have hd2 := congrArg (· / N) hb
            rw [(div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1,
              (div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1] at hd1
            rw [(div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1,
              (div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1] at hd2
            exact Prod.ext hd1 hd2)
      rwa [List.toFinset_card_of_nodup (nodup_colorPairsLt k)] at hcp_le
    refine ⟨hvp, τ, finalL x A, stateR x A, heval, ?_⟩
    rw [boardOutcome_eq_lataWin_iff, htR, htL, hA_card]
    left
    have hmul : (N - 1) * k = k * N - k := by
      rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
    omega

/-! ### Full equivalence and structural guarantees of `mccToOR` -/

theorem mccToOR_mem_iff (x : MultiColoredCliqueInstance) :
    mccToOR x ∈ ConnectedEqualBudgetBipartiteOptimalResponse ∧
      (mccToOR x ∈ OptimalResponse ↔ x ∈ MultiColoredClique) ∧
      (mccToOR x).graph.induced.Connected ∧
      (mccToOR x).budgetLata = (mccToOR x).budgetRaj ∧
      (mccToOR x).graph.induced.IsBipartite ∨
    (mccToOR x ∉ OptimalResponse ∧ x ∉ MultiColoredClique ∧
      (mccToOR x).graph.induced.Connected ∧
      (mccToOR x).budgetLata = (mccToOR x).budgetRaj ∧
      (mccToOR x).graph.induced.IsBipartite) := by
  set k := x.numColors with ← hk_def
  set n := x.classSize with ← hn_def
  set es := cleanEdges x with ← hes_def
  set m := es.length with ← hm_def
  set ck2 := (colorPairsLt k).length with ← hck2_def
  by_cases htriv : (decide (k = 0) || (decide (k = 1) && decide (0 < n)) ||
      (decide (k = 2) && decide (0 < m))) = true
  · have hmcc : mccToOR x = yesInstance := by
      rw [mccToOR_eq]; simp only [hk_def, hn_def, hes_def, hm_def, htriv, ↓reduceIte]
    rw [hmcc]
    have hx : x ∈ MultiColoredClique := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htriv
      rcases htriv with (hk0 | ⟨hk1, hn0⟩) | ⟨hk2, hm0⟩
      · refine ⟨fun i => (Nat.not_lt_zero i.1 (hk0 ▸ i.2)).elim, fun i =>
          (Nat.not_lt_zero i.1 (hk0 ▸ i.2)).elim⟩
      · refine ⟨fun _ => ⟨0, hn0⟩, fun i j hij => ?_⟩
        exact (hij (Fin.ext (by have := i.2; have := j.2; omega))).elim
      · have hne : es ≠ [] := List.ne_nil_of_length_pos hm0
        obtain ⟨⟨u, v⟩, huv⟩ := List.exists_mem_of_ne_nil es hne
        have hb := cleanEdges_bounds huv
        simp only [hk_def, hn_def] at hb
        have hlt1 := hb.2.2.1
        have hlt2 := hb.2.2.2.1
        have h0 := Nat.zero_le (u / padSize k n)
        have hc1 : u / padSize k n = 0 := by omega
        have hc2 : v / padSize k n = 1 := by omega
        refine ⟨fun i => if i.1 = 0 then ⟨u % padSize k n, hb.2.2.2.2.1⟩
            else ⟨v % padSize k n, hb.2.2.2.2.2.1⟩, fun i j hij => ?_⟩
        have hadj := hb.2.2.2.2.2.2
        rw [hc1, hc2] at hadj
        simp only [zero_mul, one_mul, zero_add] at hadj
        have hi2 : i.1 < 2 := hk2 ▸ i.2
        have hj2 : j.1 < 2 := hk2 ▸ j.2
        have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        interval_cases hi : i.1 <;> interval_cases hj : j.1
        · exact (hne_val rfl).elim
        · simpa [hi, hj, hn_def] using hadj
        · simpa [hi, hj, hn_def] using ⟨hadj.2.1, hadj.1, hadj.2.2.1.symm, hadj.2.2.2.symm⟩
        · exact (hne_val rfl).elim
    obtain ⟨hc, hb, hbip, hor⟩ := yesInstance_mem
    exact Or.inl ⟨yesInstance_mem, ⟨fun _ => hx, fun _ => hor⟩, hc, hb, hbip⟩
  · by_cases hmain : (decide (3 ≤ k) && decide (ck2 ≤ m) && allColorsHitZero x) = true
    · have hmcc : mccToOR x = mainORInstance x := by
        rw [mccToOR_eq]
        simp only [hk_def, hn_def, hes_def, hm_def, hck2_def, htriv, hmain, ↓reduceIte,
          Bool.false_eq_true]
      rw [hmcc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain
      obtain ⟨⟨hk3, hck2m⟩, hconn0⟩ := hmain
      have hc := mainORInstance_connected x hk3 hconn0
      have hbip := mainORInstance_isBipartite x (by omega)
      have hiff := mainORInstance_mem_iff x hk3 hck2m
      by_cases hor : mainORInstance x ∈ OptimalResponse
      · exact Or.inl ⟨⟨hc, rfl, hbip, hor⟩, hiff, hc, rfl, hbip⟩
      · exact Or.inr ⟨hor, mt hiff.mpr hor, hc, rfl, hbip⟩
    · have hmcc : mccToOR x = noInstance := by
        rw [mccToOR_eq]
        simp only [hk_def, hn_def, hes_def, hm_def, hck2_def, htriv, hmain, ↓reduceIte,
          Bool.false_eq_true]
      rw [hmcc]
      have hnot : x ∉ MultiColoredClique := by
        rintro ⟨f, hf⟩
        by_cases hk0 : k = 0
        · exact htriv (by simp [hk0])
        · by_cases hk1 : k = 1
          · have hn0 : 0 < n := Nat.zero_lt_of_lt (f ⟨0, by omega⟩).2
            exact htriv (by simp [hk1, hn0])
          · by_cases hk2 : k = 2
            · have hadj := hf ⟨0, by omega⟩ ⟨1, by omega⟩
                (fun h => by have h' := congrArg Fin.val h; dsimp only at h'; omega)
              have hmem : (0 * padSize k n + (f ⟨0, by omega⟩).1,
                  1 * padSize k n + (f ⟨1, by omega⟩).1) ∈ es :=
                mem_cleanEdges_iff.mpr ⟨0, 1, (f ⟨0, by omega⟩).1, (f ⟨1, by omega⟩).1,
                  by omega, by omega, (f ⟨0, by omega⟩).2, (f ⟨1, by omega⟩).2, rfl, rfl,
                  hadj.2.2.2⟩
              have hm0 : 0 < m := List.length_pos_of_mem hmem
              exact htriv (by simp [hk2, hm0])
            · have hk3 : 3 ≤ k := by omega
              have hck2m : ck2 ≤ m := by
                have hinj : ((colorPairsLt k).toFinset).card ≤ es.toFinset.card := by
                  refine Finset.card_le_card_of_injOn
                    (fun p => if hp : p.1 < k ∧ p.2 < k then
                      (p.1 * padSize k n + (f ⟨p.1, hp.1⟩).1,
                       p.2 * padSize k n + (f ⟨p.2, hp.2⟩).1) else (0, 0))
                    (fun p hp => by
                      have ⟨h12, hc2⟩ :=
                        mem_colorPairsLt_iff.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hp))
                      have hc1 : p.1 < k := lt_trans h12 hc2
                      have hadj := hf ⟨p.1, hc1⟩ ⟨p.2, hc2⟩
                        (fun h => Nat.ne_of_lt h12 (congrArg Fin.val h))
                      exact Finset.mem_coe.mpr (by
                        simp only [hc1, hc2, and_self, ↓reduceDIte, List.mem_toFinset]
                        exact mem_cleanEdges_iff.mpr ⟨p.1, p.2, (f ⟨p.1, hc1⟩).1, (f ⟨p.2, hc2⟩).1,
                          h12, hc2, (f ⟨p.1, hc1⟩).2, (f ⟨p.2, hc2⟩).2, rfl, rfl, hadj.2.2.2⟩))
                    (fun p1 hp1 p2 hp2 heq => by
                      have ⟨h1a, h1b⟩ :=
                        mem_colorPairsLt_iff.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hp1))
                      have ⟨h2a, h2b⟩ :=
                        mem_colorPairsLt_iff.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hp2))
                      have h1c : p1.1 < k := lt_trans h1a h1b
                      have h2c : p2.1 < k := lt_trans h2a h2b
                      simp only [h1c, h1b, h2c, h2b, and_self, ↓reduceDIte] at heq
                      rcases Prod.mk.inj heq with ⟨ha, hb⟩
                      have hnN : n ≤ padSize k n := padSize_ge_left k n
                      have hd1 := congrArg (· / padSize k n) ha
                      have hd2 := congrArg (· / padSize k n) hb
                      rw [(div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1,
                        (div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1] at hd1
                      rw [(div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1,
                        (div_mod_unique (lt_of_lt_of_le (f _).2 hnN)).1] at hd2
                      exact Prod.ext hd1 hd2)
                rw [List.toFinset_card_of_nodup (nodup_colorPairsLt k),
                  List.toFinset_card_of_nodup (nodup_cleanEdges x)] at hinj
                exact hinj
              have hconn0 : allColorsHitZero x = true := by
                simp only [allColorsHitZero_eq, hk_def, hn_def, hes_def, List.all_eq_true,
                  List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                intro c hc_drop
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_drop
                simp only [List.length_drop, List.length_range] at hi
                rw [List.getElem_drop, List.getElem_range]
                set c' := 1 + i
                have hc' : c' < k := by omega
                have hadj := hf ⟨0, by omega⟩ ⟨c', hc'⟩ (fun h => by
                  have h' := congrArg Fin.val h; dsimp only at h'; omega)
                have hnN : n ≤ padSize k n := padSize_ge_left k n
                refine ⟨(0 * padSize k n + (f ⟨0, by omega⟩).1,
                    c' * padSize k n + (f ⟨c', hc'⟩).1),
                  mem_cleanEdges_iff.mpr ⟨0, c', (f ⟨0, by omega⟩).1, (f ⟨c', hc'⟩).1,
                    by omega, hc', (f ⟨0, by omega⟩).2, (f ⟨c', hc'⟩).2, rfl, rfl, hadj.2.2.2⟩,
                  ⟨?_, ?_⟩, ?_⟩
                · have := lt_of_lt_of_le (f ⟨0, by omega⟩).2 hnN; omega
                · omega
                · have hlt := lt_of_lt_of_le (f ⟨c', hc'⟩).2 hnN
                  have hmul : (c' + 1) * padSize k n = c' * padSize k n + padSize k n := by
                    rw [Nat.add_mul, Nat.one_mul]
                  omega
              exact hmain (by simp [hk3, hck2m, hconn0])
      obtain ⟨hc, hb, hbip, hnor⟩ := noInstance_props
      exact Or.inr ⟨hnor, hnot, hc, hb, hbip⟩

/-! ### Headline NP-completeness theorems (`thm:or` and Section 3 Remark) -/

/-- Polynomial-time reduction from `MultiColoredClique` to
`ConnectedEqualBudgetBipartiteOptimalResponse`. -/
theorem polyTimeReducible_MultiColoredClique_ConnectedEqualBudgetBipartiteOptimalResponse :
    PolyTimeReducible encMultiColoredCliqueInstance encOptimalResponseInstance
      MultiColoredClique ConnectedEqualBudgetBipartiteOptimalResponse := by
  refine ⟨mccToOR, computableInPolyTime_mccToOR, fun x => ?_⟩
  rcases mccToOR_mem_iff x with ⟨hmem, hiff, hc, hbud, hbip⟩ | ⟨hnor, hnx, _, _, _⟩
  · exact ⟨fun _ => hmem, fun _ => hiff.mp hmem.2.2.2⟩
  · exact ⟨fun hx => (hnx hx).elim, fun hm => (hnor hm.2.2.2).elim⟩

/-- Polynomial-time reduction from `MultiColoredClique` to `BipartiteOptimalResponse`. -/
theorem polyTimeReducible_MultiColoredClique_BipartiteOptimalResponse :
    PolyTimeReducible encMultiColoredCliqueInstance encOptimalResponseInstance
      MultiColoredClique BipartiteOptimalResponse := by
  refine ⟨mccToOR, computableInPolyTime_mccToOR, fun x => ?_⟩
  rcases mccToOR_mem_iff x with ⟨hmem, hiff, _, _, hbip⟩ | ⟨hnor, hnx, _, _, _⟩
  · exact ⟨fun _ => ⟨hbip, hmem.2.2.2⟩, fun _ => hiff.mp hmem.2.2.2⟩
  · exact ⟨fun hx => (hnx hx).elim, fun hm => (hnor hm.2).elim⟩

/-- Polynomial-time reduction from `MultiColoredClique` to `OptimalResponse`. -/
theorem polyTimeReducible_MultiColoredClique_OptimalResponse :
    PolyTimeReducible encMultiColoredCliqueInstance encOptimalResponseInstance
      MultiColoredClique OptimalResponse := by
  refine ⟨mccToOR, computableInPolyTime_mccToOR, fun x => ?_⟩
  rcases mccToOR_mem_iff x with ⟨_, hiff, _, _, _⟩ | ⟨hnor, hnx, _, _, _⟩
  · exact hiff.symm
  · exact ⟨fun hx => (hnx hx).elim, fun hm => (hnor hm).elim⟩

/-- **Theorem `thm:or`** (`arXiv:2406.05742`, Section 3): **Optimal Response** is `NP`-complete
even on bipartite graphs. -/
theorem bipartiteOptimalResponse_npComplete :
    NPComplete encOptimalResponseInstance BipartiteOptimalResponse :=
  ⟨bipartiteOptimalResponse_mem_NP,
    multiColoredClique_npHard.trans polyTimeReducible_MultiColoredClique_BipartiteOptimalResponse⟩

/-- **Optimal Response** is `NP`-complete (`arXiv:2406.05742`, Section 3). -/
theorem optimalResponse_npComplete :
    NPComplete encOptimalResponseInstance OptimalResponse :=
  ⟨optimalResponse_mem_NP,
    multiColoredClique_npHard.trans polyTimeReducible_MultiColoredClique_OptimalResponse⟩

/-- **Section 3 Remark** (`arXiv:2406.05742`): **Optimal Response** remains `NP`-complete on
connected bipartite graphs with equal troop budgets `T_L = T_R`. -/
theorem connectedEqualBudgetBipartiteOptimalResponse_npComplete :
    NPComplete encOptimalResponseInstance ConnectedEqualBudgetBipartiteOptimalResponse :=
  ⟨connectedEqualBudgetBipartiteOptimalResponse_mem_NP,
    multiColoredClique_npHard.trans
      polyTimeReducible_MultiColoredClique_ConnectedEqualBudgetBipartiteOptimalResponse⟩

end Papers.arxiv_2406_05742
