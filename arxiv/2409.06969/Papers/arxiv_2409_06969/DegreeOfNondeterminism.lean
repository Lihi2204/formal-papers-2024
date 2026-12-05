module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.CombGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Connectedness of the Degree of Non-Determinism (Theorem 1)

This module completes the proof of Theorem 1 (`main.tex:535-600`) of Bordihn and Schulz,
*"Determinism in Multi-Soliton Automata"*: the degree of non-determinism is a connected measure
of descriptional complexity, i.e., for every positive integer `g ≥ 1`, there exists a soliton
automaton `A_B(G)` with `degreeOfNondeterminism G B = g`.

For `g = 1` we use the 5-vertex path automaton from `CombGraph.lean`. For `g = m + 2 ≥ 2`,
we prove that `result (combGraph m) (Burst.single (.ext1, .ext2))` has exact cardinality `m + 2`
and that every resulting graph `combResultGraph m k` deterministically returns to `combGraph m`
under the same burst.

## Main results

- `Papers.arxiv_2409_06969.exists_solitonAutomaton_degreeOfNondeterminism`: Theorem 1
  (`main.tex:535-537`).
-/

public section

namespace Papers.arxiv_2409_06969

/-- Every graph in `result (combGraph m) (Burst.single (.ext1, .ext2))` equals `combResultGraph m k`
for some `k : Fin (m + 2)`. -/
private theorem result_combGraph_subset (m : ℕ) :
    result (combGraph m) (Burst.single (.ext1, .ext2)) ⊆ Set.range (combResultGraph m) := by
  intro H hH
  rcases (mem_result_iff _ _ _).mp hH with ⟨C, htot, _, hlast⟩
  have hC := ((isTotalLegalConfigTrail_iff _ _ _).mp htot).1
  obtain ⟨hlen3, v, hv, hlast_pos, hv0, hvl, _, hadj, hnoback, halt⟩ :=
    singleTrail_extract (combGraph_isSolitonGraph m) htot
  have hv1 : v 1 (by omega) = .chain ⟨0, by omega⟩ := by
    have hmem : v 1 (by omega) ∈ combNeighbors m (v 0 (by omega)) :=
      (mem_combNeighbors_iff m _ _).mpr (hadj 0 (by omega))
    rw [hv0, combNeighbors_ext1, Finset.mem_singleton] at hmem
    exact hmem
  have hex_branch : ∀ r (hr : r < 2 * m + 4) (hrc : r + 2 < C.length),
      (∀ i (hi : i ≤ r), v (i + 1) (by omega) = .chain ⟨i, by omega⟩) →
      ∃ k : Fin (m + 2), ∃ hkC : 2 * k.val + 3 + 1 < C.length,
        (∀ i (hi : i ≤ 2 * k.val + 1), v (i + 1) (by omega) = .chain ⟨i, by omega⟩) ∧
        v (2 * k.val + 3) hkC =
          .spine ⟨rungSpine m k, by have := rungSpine_le m k; omega⟩ := by
    intro r
    induction hrem : (2 * m + 4 - r) using Nat.strong_induction_on generalizing r with
    | _ d ih =>
      intro hr hrc hpref
      have hrc3 : r + 3 < C.length := by
        by_contra hlt
        have heq : r + 1 = C.length - 2 := by omega
        have hch : v (r + 1) (by omega) = .ext2 := by simpa only [heq] using hvl
        rw [hpref r le_rfl] at hch
        cases hch
      have hadj_r : (combGraph m).graph.Adj (.chain ⟨r, hr⟩) (v (r + 2) (by omega)) := by
        rw [← hpref r le_rfl]
        exact hadj (r + 1) (by omega)
      have hnb_r : v (r + 2) (by omega) ≠ v r (by omega) := hnoback r (by omega)
      have hmem : v (r + 2) (by omega) ∈ combNeighbors m (.chain ⟨r, hr⟩) :=
        (mem_combNeighbors_iff m _ _).mpr hadj_r
      by_cases heven : r % 2 = 0
      · have hnext : v (r + 2) (by omega) = .chain ⟨r + 1, by omega⟩ := by
          by_cases hr0 : r = 0
          · subst hr0
            rw [hv0] at hnb_r
            rw [combNeighbors_chain_zero, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact absurd h hnb_r
            · exact h
          · have hprev : v r (by omega) = .chain ⟨r - 1, by omega⟩ := by
              have := hpref (r - 1) (by omega)
              have heq : r - 1 + 1 = r := by omega
              simpa only [heq] using this
            rw [hprev] at hnb_r
            rw [combNeighbors_chain_even m hr hr0 (by omega) heven, Finset.mem_insert,
              Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact absurd h hnb_r
            · exact h
        refine ih (2 * m + 4 - (r + 1)) (by omega) (r + 1) rfl (by omega) (by omega) ?_
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact hnext
        · exact hpref i (by omega)
      · have hprev : v r (by omega) = .chain ⟨r - 1, by omega⟩ := by
          have := hpref (r - 1) (by omega)
          have heq : r - 1 + 1 = r := by omega
          simpa only [heq] using this
        rw [hprev] at hnb_r
        let k : Fin (m + 2) := ⟨r / 2, by omega⟩
        have hk_def : k.val = r / 2 := rfl
        have hr_eq : r = 2 * k.val + 1 := by omega
        by_cases hrlast : r = 2 * m + 3
        · have hrung : rungSpine m k = 2 * m := by
            rw [rungSpine_eq_ite]; split_ifs <;> omega
          have hch_eq : (CombVertex.chain ⟨r, hr⟩ : CombVertex m) =
              .chain ⟨2 * m + 3, by omega⟩ := by congr 1; ext; dsimp; omega
          rw [hch_eq, combNeighbors_chain_last, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exfalso; apply hnb_r; exact h.trans (by congr 1; ext; dsimp; omega)
          · refine ⟨k, by omega, ?_, ?_⟩
            · intro i hi; exact hpref i (by omega)
            · have heq : 2 * k.val + 3 = r + 2 := by omega
              rw [show v (2 * k.val + 3) (by omega) = v (r + 2) (by omega) from by congr 1]
              exact h.trans (by congr 1; ext; dsimp; omega)
        · by_cases hr1 : r = 1
          · have hrung : rungSpine m k = 0 := by
              rw [rungSpine_eq_ite]; split_ifs <;> omega
            have hch_eq : (CombVertex.chain ⟨r, hr⟩ : CombVertex m) =
                .chain ⟨1, by omega⟩ := by congr 1; ext; exact hr1
            rw [hch_eq, combNeighbors_chain_one, Finset.mem_insert, Finset.mem_insert,
              Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exfalso; apply hnb_r; exact h.trans (by congr 1; ext; dsimp; omega)
            · refine ih (2 * m + 4 - (r + 1)) (by omega) (r + 1) rfl (by omega) (by omega) ?_
              intro i hi
              rcases Nat.eq_or_lt_of_le hi with rfl | hlt
              · exact h.trans (by congr 1; ext; dsimp; omega)
              · exact hpref i (by omega)
            · refine ⟨k, by omega, ?_, ?_⟩
              · intro i hi; exact hpref i (by omega)
              · have heq : 2 * k.val + 3 = r + 2 := by omega
                rw [show v (2 * k.val + 3) (by omega) = v (r + 2) (by omega) from by congr 1]
                exact h.trans (by congr 1; ext; dsimp; omega)
          · have hrung : rungSpine m k = r - 3 := by
              rw [rungSpine_eq_ite]; split_ifs <;> omega
            rw [combNeighbors_chain_odd_gt_one m hr hrlast heven hr1, Finset.mem_insert,
              Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact absurd h hnb_r
            · refine ih (2 * m + 4 - (r + 1)) (by omega) (r + 1) rfl (by omega) (by omega) ?_
              intro i hi
              rcases Nat.eq_or_lt_of_le hi with rfl | hlt
              · exact h
              · exact hpref i (by omega)
            · refine ⟨k, by omega, ?_, ?_⟩
              · intro i hi; exact hpref i (by omega)
              · have heq : 2 * k.val + 3 = r + 2 := by omega
                rw [show v (2 * k.val + 3) (by omega) = v (r + 2) (by omega) from by congr 1]
                exact h.trans (by congr 1; ext; dsimp; omega)
  obtain ⟨k, hkC, hpref, hbranch⟩ := hex_branch 0 (by omega) (by omega) (fun i hi ↦ by
    have : i = 0 := Nat.le_zero.mp hi; subst this; exact hv1)
  have hrl := rungSpine_le m k
  have hre := rungSpine_even m k
  have hspine_march : ∀ d (hd : d ≤ 2 * m - rungSpine m k),
      ∃ hC_d : 2 * k.val + 3 + d + 1 < C.length,
        ∀ d' (hd' : d' ≤ d),
          v (2 * k.val + 3 + d') (by omega) = .spine ⟨rungSpine m k + d', by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨hkC, fun d' hd' ↦ ?_⟩
      have : d' = 0 := Nat.le_zero.mp hd'
      subst this
      exact hbranch
    | succ d ih =>
      intro hd
      obtain ⟨hC_d, hsp_d⟩ := ih (by omega)
      have hv_d : v (2 * k.val + 3 + d) hC_d = .spine ⟨rungSpine m k + d, by omega⟩ :=
        hsp_d d le_rfl
      have hC_d1 : 2 * k.val + 3 + (d + 1) + 1 < C.length := by
        by_contra hlt
        have heq : 2 * k.val + 3 + d = C.length - 2 := by omega
        have hsp : v (2 * k.val + 3 + d) hC_d = .ext2 := by simpa only [heq] using hvl
        rw [hv_d] at hsp; cases hsp
      have hnot_spin : ∀ t (ht : t < 2 * k.val + 3 + d),
          v t (by omega) ≠ .spine ⟨rungSpine m k + d, by omega⟩ := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; rw [hv0]; intro h; cases h
        · by_cases htc : t ≤ 2 * k.val + 2
          · have hc := hpref (t - 1) (by omega)
            have heq : t - 1 + 1 = t := by omega
            have hc' : v t (by omega) = .chain ⟨t - 1, by omega⟩ := by simpa only [heq] using hc
            rw [hc']; intro h; cases h
          · have hs := hsp_d (t - (2 * k.val + 3)) (by omega)
            have heq : 2 * k.val + 3 + (t - (2 * k.val + 3)) = t := by omega
            have hs' : v t (by omega) = .spine ⟨rungSpine m k + (t - (2 * k.val + 3)), by omega⟩ :=
              by simpa only [heq] using hs
            rw [hs']
            intro h
            have hval := congrArg Fin.val (CombVertex.spine.inj h)
            dsimp at hval; omega
      have hnext : v (2 * k.val + 3 + (d + 1)) hC_d1 =
          .spine ⟨rungSpine m k + (d + 1), by omega⟩ := by
        by_cases hdeven : d % 2 = 0
        · have halt_d := halt (2 * k.val + 3 + d - 1) (by omega)
          have heq1 : 2 * k.val + 3 + d - 1 + 1 = 2 * k.val + 3 + d := by omega
          have heq2 : 2 * k.val + 3 + d - 1 + 2 = 2 * k.val + 3 + (d + 1) := by omega
          have hw_in_unch :
              (C[2 * k.val + 3 + d - 1]'(by omega)).graph.weight
                (v (2 * k.val + 3 + d - 1) (by omega)) (v (2 * k.val + 3 + d) hC_d) =
              combWeight m (v (2 * k.val + 3 + d - 1) (by omega))
                (v (2 * k.val + 3 + d) hC_d) := by
            rw [← combGraph_weight m]
            apply singleTrail_weight_unchanged hC v hv (by omega)
            intro j hj
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hnot_spin (j + 1) (by omega) (h2.symm.trans hv_d)
            · exact hnot_spin j (by omega) (h2.symm.trans hv_d)
          have hw_out_unch :
              (C[2 * k.val + 3 + d]'(by omega)).graph.weight
                (v (2 * k.val + 3 + d) hC_d) (v (2 * k.val + 3 + (d + 1)) hC_d1) =
              combWeight m (v (2 * k.val + 3 + d) hC_d)
                (v (2 * k.val + 3 + (d + 1)) hC_d1) := by
            rw [← combGraph_weight m]
            apply singleTrail_weight_unchanged hC v hv (by omega)
            intro j hj
            rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
            · exact hnot_spin j (by omega) (h1.symm.trans hv_d)
            · by_cases hjl : j + 1 = 2 * k.val + 3 + d
              · have hjeq : j = 2 * k.val + 3 + d - 1 := by omega
                have hprev_eq : v (2 * k.val + 3 + (d + 1)) hC_d1 =
                    v (2 * k.val + 3 + d - 1) (by omega) := by
                  simpa only [hjeq] using h2
                have hnb := hnoback (2 * k.val + 3 + d - 1) (by omega)
                exact hnb (by simpa only [heq2] using hprev_eq)
              · exact hnot_spin (j + 1) (by omega) (h1.symm.trans hv_d)
          have hw_in_one :
              combWeight m (v (2 * k.val + 3 + d - 1) (by omega))
                (v (2 * k.val + 3 + d) hC_d) = 1 := by
            rw [hv_d]
            by_cases hd0 : d = 0
            · subst hd0
              have hc := hpref (2 * k.val + 1) le_rfl
              have heq_p : 2 * k.val + 3 + 0 - 1 = 2 * k.val + 1 + 1 := by omega
              have hp' : v (2 * k.val + 3 + 0 - 1) (by omega) = .chain ⟨2 * k.val + 1, by omega⟩ :=
                by simpa only [heq_p] using hc
              rw [hp']
              simpa [Nat.add_zero] using combWeight_rung m k
            · have hs := hsp_d (d - 1) (by omega)
              have heq_p : 2 * k.val + 3 + d - 1 = 2 * k.val + 3 + (d - 1) := by omega
              have hp' : v (2 * k.val + 3 + d - 1) (by omega) =
                  .spine ⟨rungSpine m k + (d - 1), by omega⟩ := by
                simpa only [heq_p] using hs
              rw [hp']
              have hsp_eq : (CombVertex.spine ⟨rungSpine m k + d, by omega⟩ : CombVertex m) =
                  .spine ⟨rungSpine m k + (d - 1) + 1, by omega⟩ := by
                congr 1; ext; dsimp; omega
              rw [hsp_eq]
              exact combWeight_spine_succ_odd m (by omega) (by omega)
          have halt' :
              (C[2 * k.val + 3 + d - 1]'(by omega)).graph.weight
                (v (2 * k.val + 3 + d - 1) (by omega)) (v (2 * k.val + 3 + d) hC_d) ≠
              (C[2 * k.val + 3 + d]'(by omega)).graph.weight
                (v (2 * k.val + 3 + d) hC_d) (v (2 * k.val + 3 + (d + 1)) hC_d1) := by
            simpa only [heq1, heq2] using halt_d
          rw [hw_in_unch, hw_out_unch, hw_in_one] at halt'
          have hbin := (combGraph_isSolitonGraph m).isBinaryWeighted
          have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hbin
            (v (2 * k.val + 3 + d) hC_d) (v (2 * k.val + 3 + (d + 1)) hC_d1)
            (hadj (2 * k.val + 3 + d) hC_d1)
          have hw2 : combWeight m (.spine ⟨rungSpine m k + d, by omega⟩)
              (v (2 * k.val + 3 + (d + 1)) hC_d1) = 2 := by
            rw [← hv_d, ← combGraph_weight m]
            rcases h12 with h1 | h2
            · rw [combGraph_weight] at h1; exact absurd h1.symm halt'
            · exact h2
          have huniq := combWeight_eq_two_at_even_spine m (by dsimp; omega) hw2
          have hne : rungSpine m k + d ≠ 2 * m := by omega
          simpa [hne, Nat.add_assoc] using huniq
        · have hadj_d : (combGraph m).graph.Adj (.spine ⟨rungSpine m k + d, by omega⟩)
              (v (2 * k.val + 3 + (d + 1)) hC_d1) := by
            rw [← hv_d]; exact hadj (2 * k.val + 3 + d) hC_d1
          have hmem := (mem_combNeighbors_iff m _ _).mpr hadj_d
          have hnb := hnoback (2 * k.val + 3 + d - 1) (by omega)
          have hs := hsp_d (d - 1) (by omega)
          have heq_p : 2 * k.val + 3 + d - 1 = 2 * k.val + 3 + (d - 1) := by omega
          have heq2 : 2 * k.val + 3 + d - 1 + 2 = 2 * k.val + 3 + (d + 1) := by omega
          have hp' : v (2 * k.val + 3 + d - 1) (by omega) =
              .spine ⟨rungSpine m k + (d - 1), by omega⟩ := by
            simpa only [heq_p] using hs
          have hnb' : v (2 * k.val + 3 + (d + 1)) hC_d1 ≠
              .spine ⟨rungSpine m k + (d - 1), by omega⟩ := by
            rw [← hp']; simpa only [heq2] using hnb
          rw [combNeighbors_spine_odd m (by omega) (by omega), Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exfalso; apply hnb'; exact h.trans (by congr 1; ext; dsimp; omega)
          · exact h
      refine ⟨hC_d1, fun d' hd' ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
      · exact hnext
      · exact hsp_d d' (by omega)
  obtain ⟨hC_end, hsp_end⟩ := hspine_march (2 * m - rungSpine m k) le_rfl
  set sLen := 2 * k.val + 3 + (2 * m - rungSpine m k)
  have hv_end : v sLen hC_end = .spine ⟨2 * m, by omega⟩ := by
    have := hsp_end (2 * m - rungSpine m k) le_rfl
    have hsum : rungSpine m k + (2 * m - rungSpine m k) = 2 * m := by omega
    simpa only [hsum] using this
  have hC_ext2 : sLen + 2 < C.length := by
    by_contra hlt
    have heq : sLen = C.length - 2 := by omega
    have hsp : v sLen hC_end = .ext2 := by simpa only [heq] using hvl
    rw [hv_end] at hsp; cases hsp
  have hnot_end : ∀ t (ht : t < sLen), v t (by omega) ≠ .spine ⟨2 * m, by omega⟩ := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [hv0]; intro h; cases h
    · by_cases htc : t ≤ 2 * k.val + 2
      · have hc := hpref (t - 1) (by omega)
        have heq : t - 1 + 1 = t := by omega
        have hc' : v t (by omega) = .chain ⟨t - 1, by omega⟩ := by simpa only [heq] using hc
        rw [hc']; intro h; cases h
      · have hs := hsp_end (t - (2 * k.val + 3)) (by omega)
        have heq : 2 * k.val + 3 + (t - (2 * k.val + 3)) = t := by omega
        have hs' : v t (by omega) = .spine ⟨rungSpine m k + (t - (2 * k.val + 3)), by omega⟩ :=
          by simpa only [heq] using hs
        rw [hs']
        intro h
        have hval := congrArg Fin.val (CombVertex.spine.inj h)
        dsimp at hval; omega
  have hv_ext2 : v (sLen + 1) hC_ext2 = .ext2 := by
    have halt_e := halt (sLen - 1) (by omega)
    have heq1 : sLen - 1 + 1 = sLen := by omega
    have heq2 : sLen - 1 + 2 = sLen + 1 := by omega
    have hw_in_unch :
        (C[sLen - 1]'(by omega)).graph.weight (v (sLen - 1) (by omega)) (v sLen hC_end) =
        combWeight m (v (sLen - 1) (by omega)) (v sLen hC_end) := by
      rw [← combGraph_weight m]
      apply singleTrail_weight_unchanged hC v hv (by omega)
      intro j hj
      rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact hnot_end (j + 1) (by omega) (h2.symm.trans hv_end)
      · exact hnot_end j (by omega) (h2.symm.trans hv_end)
    have hw_out_unch :
        (C[sLen]'(by omega)).graph.weight (v sLen hC_end) (v (sLen + 1) hC_ext2) =
        combWeight m (v sLen hC_end) (v (sLen + 1) hC_ext2) := by
      rw [← combGraph_weight m]
      apply singleTrail_weight_unchanged hC v hv (by omega)
      intro j hj
      rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact hnot_end j (by omega) (h1.symm.trans hv_end)
      · by_cases hjl : j + 1 = sLen
        · have hjeq : j = sLen - 1 := by omega
          have hprev_eq : v (sLen + 1) hC_ext2 = v (sLen - 1) (by omega) := by
            simpa only [hjeq] using h2
          have hnb := hnoback (sLen - 1) (by omega)
          exact hnb (by simpa only [heq2] using hprev_eq)
        · exact hnot_end (j + 1) (by omega) (h1.symm.trans hv_end)
    have hw_in_one : combWeight m (v (sLen - 1) (by omega)) (v sLen hC_end) = 1 := by
      rw [hv_end]
      by_cases hm0 : 2 * m = rungSpine m k
      · have hc := hpref (2 * k.val + 1) le_rfl
        have heq_p : sLen - 1 = 2 * k.val + 1 + 1 := by omega
        have hp' : v (sLen - 1) (by omega) = .chain ⟨2 * k.val + 1, by omega⟩ := by
          simpa only [heq_p] using hc
        rw [hp']
        have hsp_eq : (CombVertex.spine ⟨2 * m, by omega⟩ : CombVertex m) =
            .spine ⟨rungSpine m k, by omega⟩ := by congr 1; ext; dsimp; omega
        rw [hsp_eq]
        exact combWeight_rung m k
      · have hs := hsp_end (2 * m - rungSpine m k - 1) (by omega)
        have heq_p : sLen - 1 = 2 * k.val + 3 + (2 * m - rungSpine m k - 1) := by omega
        have hp' : v (sLen - 1) (by omega) =
            .spine ⟨rungSpine m k + (2 * m - rungSpine m k - 1), by omega⟩ := by
          simpa only [heq_p] using hs
        rw [hp']
        have hsp_eq : (CombVertex.spine ⟨2 * m, by omega⟩ : CombVertex m) =
            .spine ⟨rungSpine m k + (2 * m - rungSpine m k - 1) + 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        rw [hsp_eq]
        exact combWeight_spine_succ_odd m (by omega) (by omega)
    have halt' :
        (C[sLen - 1]'(by omega)).graph.weight (v (sLen - 1) (by omega)) (v sLen hC_end) ≠
        (C[sLen]'(by omega)).graph.weight (v sLen hC_end) (v (sLen + 1) hC_ext2) := by
      simpa only [heq1, heq2] using halt_e
    rw [hw_in_unch, hw_out_unch, hw_in_one] at halt'
    have hbin := (combGraph_isSolitonGraph m).isBinaryWeighted
    have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hbin
      (v sLen hC_end) (v (sLen + 1) hC_ext2) (hadj sLen hC_ext2)
    have hw2 : combWeight m (.spine ⟨2 * m, by omega⟩) (v (sLen + 1) hC_ext2) = 2 := by
      rw [← hv_end, ← combGraph_weight m]
      rcases h12 with h1 | h2
      · rw [combGraph_weight] at h1; exact absurd h1.symm halt'
      · exact h2
    have huniq := combWeight_eq_two_at_even_spine m (by dsimp; omega) hw2
    simpa using huniq
  have hClen : C.length = (combPath m k).length + 1 := by
    have hplen := combPath_length m k
    by_contra hne_len
    have hgt : sLen + 3 < C.length := by omega
    have hnb := hnoback sLen hgt
    have ha := hadj (sLen + 1) hgt
    rw [hv_ext2] at ha
    have hmem := (mem_combNeighbors_iff m _ _).mpr ha
    rw [combNeighbors_ext2, Finset.mem_singleton] at hmem
    exact hnb (hmem.trans hv_end.symm)
  refine ⟨k, ?_⟩
  rw [← hlast, combResultGraph_eq_walkGraphAt]
  symm
  apply last_graph_eq_walkGraphAt (combGraph_isSolitonGraph m).isBinaryWeighted hC (combPath m k)
    hClen
  · intro j hj
    have hplen := combPath_length m k
    rw [hv j (by omega)]
    congr 1
    by_cases hj0 : j = 0
    · subst hj0; rw [hv0, combPath_getElem_zero]
    · by_cases hjc : j ≤ 2 * k.val + 2
      · rw [combPath_getElem_chain m k (by omega) hjc]
        have := hpref (j - 1) (by omega)
        have heq : j - 1 + 1 = j := by omega
        simpa only [heq] using this
      · by_cases hjs : j ≤ sLen
        · have hs := hsp_end (j - (2 * k.val + 3)) (by omega)
          have hsp := combPath_getElem_spine m k (d := j - (2 * k.val + 3)) (by omega)
          have heq : 2 * k.val + 3 + (j - (2 * k.val + 3)) = j := by omega
          rw [show (combPath m k)[j]'hj =
              .spine ⟨rungSpine m k + (j - (2 * k.val + 3)), by omega⟩ from
              by simpa only [heq] using hsp]
          simpa only [heq] using hs
        · have hj_eq : j = sLen + 1 := by omega
          have hlast_p : j = (combPath m k).length - 1 := by omega
          rw [show (combPath m k)[j]'hj = .ext2 from
            by simpa only [hlast_p] using combPath_getElem_last m k]
          simpa only [hj_eq] using hv_ext2
  · have hidx : C.length - 1 = (combPath m k).length := by omega
    simpa only [hidx] using hlast_pos

/-- Exact cardinality: `(result (combGraph m) (Burst.single (.ext1, .ext2))).ncard = m + 2`. -/
private theorem ncard_result_combGraph (m : ℕ) :
    (result (combGraph m) (Burst.single (.ext1, .ext2))).ncard = m + 2 := by
  have heq : result (combGraph m) (Burst.single (.ext1, .ext2)) =
      Set.range (combResultGraph m) := by
    apply Set.Subset.antisymm (result_combGraph_subset m)
    rintro _ ⟨k, rfl⟩
    exact (combResultGraph_spec m k).1
  rw [heq, Set.ncard_range_of_injective (combResultGraph_injective m), Nat.card_fin]

/-- In `combResultGraph m k`, every total legal trail for `(.ext1, .ext2)⊥` ends at
`combGraph m`. -/
private theorem result_combResultGraph_eq (m : ℕ) (k : Fin (m + 2)) :
    result (combResultGraph m k) (Burst.single (.ext1, .ext2)) = {combGraph m} := by
  have hspec := combResultGraph_spec m k
  have hG_sol := combGraph_isSolitonGraph m
  have hb_for : IsBurstFor (combGraph m) (Burst.single (.ext1, .ext2)) := by
    rw [isBurstFor_iff]; intro i; rw [Burst.single_symbol]
    exact ⟨combGraph_isExterior_ext1 m, combGraph_isExterior_ext2 m⟩
  have hGk_sol : (combResultGraph m k).IsSolitonGraph :=
    isSolitonGraph_of_mem_result hG_sol hb_for hspec.1
  have hGk_gr : (combResultGraph m k).graph = (combGraph m).graph := hspec.2.1
  have hrl := rungSpine_le m k
  have hre := rungSpine_even m k
  have hplen := combPath_length m k
  apply Set.Subset.antisymm
  · intro H hH
    rw [Set.mem_singleton_iff]
    rcases (mem_result_iff _ _ _).mp hH with ⟨C, htot, _, hlast⟩
    have hC := ((isTotalLegalConfigTrail_iff _ _ _).mp htot).1
    obtain ⟨hlen3, v, hv, hlast_pos, hv0, hvl, hint_ext, hadj_k, hnoback, halt⟩ :=
      singleTrail_extract hGk_sol htot
    have hadj : ∀ j (hj : j + 2 < C.length),
        (combGraph m).graph.Adj (v j (by omega)) (v (j + 1) hj) := fun j hj ↦
      hGk_gr ▸ hadj_k j hj
    have hv1 : v 1 (by omega) = .chain ⟨0, by omega⟩ := by
      have hmem := (mem_combNeighbors_iff m _ _).mpr (hadj 0 (by omega))
      rw [hv0, combNeighbors_ext1, Finset.mem_singleton] at hmem
      exact hmem
    have hpref : ∀ r (hr : r ≤ 2 * k.val + 1),
        ∃ hCr : r + 2 < C.length,
          ∀ i (hi : i ≤ r), v (i + 1) (by omega) = .chain ⟨i, by omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨by omega, fun i hi ↦ ?_⟩
        have : i = 0 := Nat.le_zero.mp hi; subst this; exact hv1
      | succ r ih =>
        intro hr
        obtain ⟨hCr, hpi⟩ := ih (by omega)
        have hv_r : v (r + 1) (by omega) = .chain ⟨r, by omega⟩ := hpi r le_rfl
        have hCr1 : r + 3 < C.length := by
          by_contra hlt
          have heq : r + 1 = C.length - 2 := by omega
          have hch : v (r + 1) (by omega) = .ext2 := by simpa only [heq] using hvl
          rw [hv_r] at hch; cases hch
        have hnext : v (r + 2) (by omega) = .chain ⟨r + 1, by omega⟩ := by
          have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_r ▸ hadj (r + 1) (by omega))
          have hnb := hnoback r (by omega)
          by_cases hreven : r % 2 = 0
          · by_cases hr0 : r = 0
            · subst hr0
              rw [hv0] at hnb
              rw [combNeighbors_chain_zero, Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h
              · exact absurd h hnb
              · exact h
            · have hprev : v r (by omega) = .chain ⟨r - 1, by omega⟩ := by
                have := hpi (r - 1) (by omega)
                have heq : r - 1 + 1 = r := by omega
                simpa only [heq] using this
              rw [hprev] at hnb
              rw [combNeighbors_chain_even m (by omega) hr0 (by omega) hreven, Finset.mem_insert,
                Finset.mem_singleton] at hmem
              rcases hmem with h | h
              · exact absurd h hnb
              · exact h
          · have hnot_r : ∀ t (ht : t < r + 1), v t (by omega) ≠ .chain ⟨r, by omega⟩ := by
              intro t ht
              by_cases ht0 : t = 0
              · subst ht0; rw [hv0]; intro h; cases h
              · have hc := hpi (t - 1) (by omega)
                have heq : t - 1 + 1 = t := by omega
                have hc' : v t (by omega) = .chain ⟨t - 1, by omega⟩ := by
                  simpa only [heq] using hc
                rw [hc']
                intro h
                have hval := congrArg Fin.val (CombVertex.chain.inj h)
                dsimp at hval; omega
            have halt_r := halt r (by omega)
            have hw_in_u :
                (C[r]'(by omega)).graph.weight (v r (by omega)) (v (r + 1) (by omega)) =
                (combResultGraph m k).weight (v r (by omega)) (v (r + 1) (by omega)) := by
              apply singleTrail_weight_unchanged hC v hv (by omega)
              intro j hj
              rintro (⟨_, h2⟩ | ⟨_, h2⟩)
              · exact hnot_r (j + 1) (by omega) (h2.symm.trans hv_r)
              · exact hnot_r j (by omega) (h2.symm.trans hv_r)
            have hw_out_u :
                (C[r + 1]'(by omega)).graph.weight (v (r + 1) (by omega)) (v (r + 2) (by omega)) =
                (combResultGraph m k).weight (v (r + 1) (by omega)) (v (r + 2) (by omega)) := by
              apply singleTrail_weight_unchanged hC v hv (by omega)
              intro j hj
              rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
              · exact hnot_r j (by omega) (h1.symm.trans hv_r)
              · by_cases hjl : j + 1 = r + 1
                · have hjeq : j = r := by omega
                  exact hnb (by simpa only [hjeq] using h2)
                · exact hnot_r (j + 1) (by omega) (h1.symm.trans hv_r)
            have hprev : v r (by omega) = .chain ⟨r - 1, by omega⟩ := by
              have := hpi (r - 1) (by omega)
              have heq : r - 1 + 1 = r := by omega
              simpa only [heq] using this
            have hw_in_1 : (combResultGraph m k).weight (.chain ⟨r - 1, by omega⟩)
                (.chain ⟨r, by omega⟩) = 1 := by
              have h1 := combPath_getElem_chain m k (j := r) (by omega) (by omega)
              have h2 := combPath_getElem_chain m k (j := r + 1) (by omega) (by omega)
              have h2' : (combPath m k)[r + 1]'(by omega) = .chain ⟨r, by omega⟩ := by
                simpa [Nat.add_sub_cancel] using h2
              rw [← h1, ← h2', hspec.2.2.1 r (by omega)]
              simp [hreven]
            rw [hw_in_u, hw_out_u, hprev, hv_r, hw_in_1] at halt_r
            have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hGk_sol.isBinaryWeighted
              (.chain ⟨r, by omega⟩) (v (r + 2) (by omega))
              (hGk_gr.symm ▸ (hv_r ▸ hadj (r + 1) (by omega)))
            have hw2 : (combResultGraph m k).weight (.chain ⟨r, by omega⟩)
                (v (r + 2) (by omega)) = 2 := by
              rcases h12 with h1 | h2
              · exact absurd h1.symm halt_r
              · exact h2
            have hw2_target : (combResultGraph m k).weight (.chain ⟨r, by omega⟩)
                (.chain ⟨r + 1, by omega⟩) = 2 := by
              have h1 := combPath_getElem_chain m k (j := r + 1) (by omega) (by omega)
              have h2 := combPath_getElem_chain m k (j := r + 2) (by omega) (by omega)
              have h1' : (combPath m k)[r + 1]'(by omega) = .chain ⟨r, by omega⟩ := by
                simpa [Nat.add_sub_cancel] using h1
              have h2' : (combPath m k)[r + 1 + 1]'(by omega) = .chain ⟨r + 1, by omega⟩ := by
                simpa [Nat.add_sub_cancel] using h2
              rw [← h1', ← h2', hspec.2.2.1 (r + 1) (by omega)]
              have : (r + 1) % 2 = 0 := by omega
              simp [this]
            have hint_r : (combResultGraph m k).IsInterior (.chain ⟨r, by omega⟩) := by
              rw [WeightedGraph.isInterior_of_graph_eq hGk_gr]
              exact combGraph_isInterior_chain m ⟨r, by omega⟩
            have huniq2 := (hGk_sol.existsUnique_weight_two hint_r).1
            have hadj_t : (combResultGraph m k).graph.Adj (.chain ⟨r, by omega⟩)
                (.chain ⟨r + 1, by omega⟩) := by
              rw [hGk_gr]
              exact combGraph_adj_chain_succ m (by omega)
            exact huniq2.unique ⟨hGk_gr.symm ▸ (hv_r ▸ hadj (r + 1) (by omega)), hw2⟩
              ⟨hadj_t, hw2_target⟩
        refine ⟨hCr1, fun i hi ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact hnext
        · exact hpi i (by omega)
    obtain ⟨hCk, hpref_k⟩ := hpref (2 * k.val + 1) le_rfl
    have hCk3 : 2 * k.val + 3 + 1 < C.length := by
      by_contra hlt
      have heq : 2 * k.val + 2 = C.length - 2 := by omega
      have hch : v (2 * k.val + 2) (by omega) = .ext2 := by simpa only [heq] using hvl
      rw [hpref_k (2 * k.val + 1) le_rfl] at hch; cases hch
    have hbranch : v (2 * k.val + 3) hCk3 =
        .spine ⟨rungSpine m k, by omega⟩ := by
      have hv_k : v (2 * k.val + 2) (by omega) = .chain ⟨2 * k.val + 1, by omega⟩ :=
        hpref_k (2 * k.val + 1) le_rfl
      have hprev : v (2 * k.val + 1) (by omega) = .chain ⟨2 * k.val, by omega⟩ :=
        hpref_k (2 * k.val) (by omega)
      have hnot_k : ∀ t (ht : t < 2 * k.val + 2),
          v t (by omega) ≠ .chain ⟨2 * k.val + 1, by omega⟩ := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; rw [hv0]; intro h; cases h
        · have hc := hpref_k (t - 1) (by omega)
          have heq : t - 1 + 1 = t := by omega
          have hc' : v t (by omega) = .chain ⟨t - 1, by omega⟩ := by simpa only [heq] using hc
          rw [hc']
          intro h
          have hval := congrArg Fin.val (CombVertex.chain.inj h)
          dsimp at hval; omega
      have halt_k := halt (2 * k.val + 1) (by omega)
      have hw_in_u :
          (C[2 * k.val + 1]'(by omega)).graph.weight
            (v (2 * k.val + 1) (by omega)) (v (2 * k.val + 2) (by omega)) =
          (combResultGraph m k).weight
            (v (2 * k.val + 1) (by omega)) (v (2 * k.val + 2) (by omega)) := by
        apply singleTrail_weight_unchanged hC v hv (by omega)
        intro j hj
        rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact hnot_k (j + 1) (by omega) (h2.symm.trans hv_k)
        · exact hnot_k j (by omega) (h2.symm.trans hv_k)
      have hw_out_u :
          (C[2 * k.val + 2]'(by omega)).graph.weight
            (v (2 * k.val + 2) (by omega)) (v (2 * k.val + 3) hCk3) =
          (combResultGraph m k).weight
            (v (2 * k.val + 2) (by omega)) (v (2 * k.val + 3) hCk3) := by
        apply singleTrail_weight_unchanged hC v hv (by omega)
        intro j hj
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact hnot_k j (by omega) (h1.symm.trans hv_k)
        · by_cases hjl : j + 1 = 2 * k.val + 2
          · have hjeq : j = 2 * k.val + 1 := by omega
            exact hnoback (2 * k.val + 1) (by omega) (by simpa only [hjeq] using h2)
          · exact hnot_k (j + 1) (by omega) (h1.symm.trans hv_k)
      have hw_in_1 : (combResultGraph m k).weight (.chain ⟨2 * k.val, by omega⟩)
          (.chain ⟨2 * k.val + 1, by omega⟩) = 1 := by
        have h1 := combPath_getElem_chain m k (j := 2 * k.val + 1) (by omega) (by omega)
        have h2 := combPath_getElem_chain m k (j := 2 * k.val + 2) (by omega) (by omega)
        have h1' : (combPath m k)[2 * k.val + 1]'(by omega) = .chain ⟨2 * k.val, by omega⟩ := by
          simpa [Nat.add_sub_cancel] using h1
        have h2' : (combPath m k)[2 * k.val + 1 + 1]'(by omega) =
            .chain ⟨2 * k.val + 1, by omega⟩ := by
          simpa [Nat.add_sub_cancel] using h2
        rw [← h1', ← h2', hspec.2.2.1 (2 * k.val + 1) (by omega)]
        simp
      rw [hw_in_u, hw_out_u, hprev, hv_k, hw_in_1] at halt_k
      have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hGk_sol.isBinaryWeighted
        (.chain ⟨2 * k.val + 1, by omega⟩) (v (2 * k.val + 3) hCk3)
        (hGk_gr.symm ▸ (hv_k ▸ hadj (2 * k.val + 2) hCk3))
      have hw2 : (combResultGraph m k).weight (.chain ⟨2 * k.val + 1, by omega⟩)
          (v (2 * k.val + 3) hCk3) = 2 := by
        rcases h12 with h1 | h2
        · exact absurd h1.symm halt_k
        · exact h2
      have hw2_rung : (combResultGraph m k).weight (.chain ⟨2 * k.val + 1, by omega⟩)
          (.spine ⟨rungSpine m k, by omega⟩) = 2 := by
        rw [combResultGraph_weight_rung m k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hint_k : (combResultGraph m k).IsInterior (.chain ⟨2 * k.val + 1, by omega⟩) := by
        rw [WeightedGraph.isInterior_of_graph_eq hGk_gr]
        exact combGraph_isInterior_chain m ⟨2 * k.val + 1, by omega⟩
      have hadj_r : (combResultGraph m k).graph.Adj (.chain ⟨2 * k.val + 1, by omega⟩)
          (.spine ⟨rungSpine m k, by omega⟩) := by
        rw [hGk_gr, combGraph_adj_iff, combWeight_rung]; omega
      exact (hGk_sol.existsUnique_weight_two hint_k).1.unique
        ⟨hGk_gr.symm ▸ (hv_k ▸ hadj (2 * k.val + 2) hCk3), hw2⟩ ⟨hadj_r, hw2_rung⟩
    have hwt_t0_chain : ∀ u w : CombVertex m,
        (∃ i, u = .chain i) ∨ (∃ i, w = .chain i) →
        (C[2 * k.val + 3]'(by omega)).graph.weight u w = combWeight m u w := by
      have hC_eq_w : ∀ j (hj : j ≤ 2 * k.val + 3),
          (C[j]'(by omega)).graph =
            (walkGraphAt (combResultGraph m k) hGk_sol.isBinaryWeighted (combPath m k) j).1 := by
        intro j
        induction j with
        | zero => intro _; rw [hC.init, walkGraphAt_zero]
        | succ j ih =>
          intro hj
          have hupd := hC.weightUpdate_step (j := j + 1) (by omega) (Nat.succ_pos j)
          simp only [Nat.add_sub_cancel] at hupd
          have hvp1 : (C[j]'(by omega)).pos = fun _ ↦ .node ((combPath m k)[j]'(by omega)) := by
            funext i; have : i = 0 := Fin.eq_zero i; subst this
            rw [hv j (by omega)]
            congr 1
            by_cases hj0 : j = 0
            · subst hj0; rw [hv0, combPath_getElem_zero]
            · rw [combPath_getElem_chain m k (by omega) (by omega)]
              have := hpref_k (j - 1) (by omega)
              have heq : j - 1 + 1 = j := by omega
              simpa only [heq] using this
          have hvp2 : (C[j + 1]'(by omega)).pos =
              fun _ ↦ .node ((combPath m k)[j + 1]'(by omega)) := by
            funext i; have : i = 0 := Fin.eq_zero i; subst this
            rw [hv (j + 1) (by omega)]
            congr 1
            by_cases hjl : j + 1 ≤ 2 * k.val + 2
            · rw [combPath_getElem_chain m k (by omega) hjl]
              simpa [Nat.add_sub_cancel] using hpref_k j (by omega)
            · have hjeq : j + 1 = 2 * k.val + 3 := by omega
              have hsp := combPath_getElem_spine m k (d := 0) (by omega)
              simp only [Nat.add_zero] at hsp
              rw [show (combPath m k)[j + 1]'(by omega) = .spine ⟨rungSpine m k, by omega⟩ from
                by simpa only [hjeq] using hsp]
              simpa only [hjeq] using hbranch
          rw [ih (by omega), hvp1, hvp2] at hupd
          rw [walkGraphAt_succ _ _ _ (by omega)]
          exact hupd.unique (isWeightUpdate_flipEdge_single _ _ _ _)
      intro u w hch
      rw [hC_eq_w (2 * k.val + 3) le_rfl]
      by_cases hused : ∃ (r : ℕ) (hr : r < 2 * k.val + 3),
          (u = (combPath m k)[r]'(by omega) ∧ w = (combPath m k)[r + 1]'(by omega)) ∨
          (u = (combPath m k)[r + 1]'(by omega) ∧ w = (combPath m k)[r]'(by omega))
      · rcases hused with ⟨r, hr, hmatch⟩
        have hadj_r : (combResultGraph m k).graph.Adj u w := by
          rw [hGk_gr]
          have ha := (combPath_isAltSimplePath m k).adj r (by omega)
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha
          · exact ha.symm
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [walkGraphAt_weight_of_used_once (combResultGraph m k) hGk_sol.isBinaryWeighted
            (combPath m k) (2 * k.val + 3) r (by omega) hr hadj_r (Or.inl ⟨rfl, rfl⟩)
            (fun j hj _ hjr ↦ nodup_step_edges_disjoint (combPath_isAltSimplePath m k).nodup hj
              (by omega) hjr)]
          rw [hspec.2.2.1 r (by omega), combPath_step_weight m k r (by omega)]
          split_ifs <;> omega
        · rw [walkGraphAt_weight_of_used_once (combResultGraph m k) hGk_sol.isBinaryWeighted
            (combPath m k) (2 * k.val + 3) r (by omega) hr hadj_r (Or.inr ⟨rfl, rfl⟩)
            (fun j hj _ hjr h ↦ nodup_step_edges_disjoint (combPath_isAltSimplePath m k).nodup hj
              (by omega) hjr (Or.elim h (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩)
                (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)))]
          rw [(combResultGraph m k).weight_symm, hspec.2.2.1 r (by omega),
            combWeight_symm, combPath_step_weight m k r (by omega)]
          split_ifs <;> omega
      · have hnot : ∀ r (hr : r < 2 * k.val + 3),
            ¬ ((u = (combPath m k)[r]'(by omega) ∧ w = (combPath m k)[r + 1]'(by omega)) ∨
               (u = (combPath m k)[r + 1]'(by omega) ∧ w = (combPath m k)[r]'(by omega))) :=
          fun r hr h ↦ hused ⟨r, hr, h⟩
        rw [walkGraphAt_weight_of_not_used (combResultGraph m k) hGk_sol.isBinaryWeighted
          (combPath m k) (2 * k.val + 3) (fun j _ hj ↦ hnot j hj)]
        apply hspec.2.2.2
        intro j hj
        by_cases hjl : j < 2 * k.val + 3
        · exact hnot j hjl
        · have h1_not_ch : ∀ i, (combPath m k)[j]'(Nat.lt_of_succ_lt hj) ≠ .chain i := by
            have := combPath_getElem_spine m k (d := j - (2 * k.val + 3)) (by omega)
            have heq : 2 * k.val + 3 + (j - (2 * k.val + 3)) = j := by omega
            rw [show (combPath m k)[j]'(Nat.lt_of_succ_lt hj) =
                .spine ⟨rungSpine m k + (j - (2 * k.val + 3)), by omega⟩ from
                by simpa only [heq] using this]
            intro i h; cases h
          have h2_not_ch : ∀ i, (combPath m k)[j + 1]'hj ≠ .chain i := by
            by_cases hjlast : j + 1 = (combPath m k).length - 1
            · rw [show (combPath m k)[j + 1]'hj = .ext2 from
                by simpa only [hjlast] using combPath_getElem_last m k]
              intro i h; cases h
            · have := combPath_getElem_spine m k (d := j + 1 - (2 * k.val + 3)) (by omega)
              have heq : 2 * k.val + 3 + (j + 1 - (2 * k.val + 3)) = j + 1 := by omega
              rw [show (combPath m k)[j + 1]'hj =
                  .spine ⟨rungSpine m k + (j + 1 - (2 * k.val + 3)), by omega⟩ from
                  by simpa only [heq] using this]
              intro i h; cases h
          rcases hch with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h1_not_ch i h1.symm
            · exact h2_not_ch i h1.symm
          · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact h2_not_ch i h2.symm
            · exact h1_not_ch i h2.symm
    have hno_chain_after : ∀ t (ht : t + 1 < C.length), 2 * k.val + 3 < t →
        ∀ i, v t ht ≠ .chain i := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih_t =>
        intro ht hgt i hvt
        have hprev_no_ch : ∀ s (hs : s + 1 < C.length), 2 * k.val + 3 < s → s < t →
            ∀ j, v s hs ≠ .chain j := fun s hs h1 h2 j ↦ ih_t s h2 hs h1 j
        have hv_tm1_not_ch : ∀ j, v (t - 1) (by omega) ≠ .chain j := by
          by_cases heq : t - 1 = 2 * k.val + 3
          · intro j
            have : v (t - 1) (by omega) = .spine ⟨rungSpine m k, by omega⟩ := by
              simpa only [heq] using hbranch
            rw [this]; intro h; cases h
          · exact hprev_no_ch (t - 1) (by omega) (by omega) (by omega)
        have hv_tm1_spine : ∃ s : Fin (2 * m + 1), v (t - 1) (by omega) = .spine s := by
          have ha := hadj (t - 1) (by omega)
          have heq : t - 1 + 1 = t := by omega
          have ha' : (combGraph m).graph.Adj (v (t - 1) (by omega)) (.chain i) := by
            rw [← hvt]; simpa only [heq] using ha
          cases hprev : v (t - 1) (by omega) with
          | ext1 =>
            exfalso
            have hint1 : (combResultGraph m k).IsInterior (v (t - 1) (by omega)) :=
              hint_ext (t - 1) (by omega) (by omega) (by omega)
            rw [hprev, WeightedGraph.isInterior_of_graph_eq hGk_gr, WeightedGraph.isInterior_iff,
              combGraph_nodeDegree, combNeighbors_ext1, Finset.card_singleton] at hint1
            omega
          | ext2 =>
            rw [hprev] at ha'
            exact absurd ha' (not_combGraph_adj_ext2_chain m i)
          | chain j => exact absurd hprev (hv_tm1_not_ch j)
          | spine s => exact ⟨s, rfl⟩
        rcases hv_tm1_spine with ⟨s, hs⟩
        have hsc_adj : (combGraph m).graph.Adj (.spine s) (.chain i) := by
          have ha := hadj (t - 1) (by omega)
          have heq : t - 1 + 1 = t := by omega
          rw [← hs, ← hvt]; simpa only [heq] using ha
        have ⟨hi_odd, hsc_wt1⟩ := combWeight_spine_chain_of_adj m s i hsc_adj
        have hmarch_left : ∀ d (hd : d ≤ i.val),
            ∃ htd : t + d + 1 < C.length,
              ∀ d' (hd' : d' ≤ d),
                v (t + d') (by omega) = .chain ⟨i.val - d', by omega⟩ := by
          intro d
          induction d with
          | zero =>
            intro _
            refine ⟨ht, fun d' hd' ↦ ?_⟩
            have : d' = 0 := Nat.le_zero.mp hd'; subst this; exact hvt
          | succ d ih_d =>
            intro hd
            obtain ⟨htd, hleft⟩ := ih_d (by omega)
            have hv_td : v (t + d) htd = .chain ⟨i.val - d, by omega⟩ := hleft d le_rfl
            have htd1 : t + (d + 1) + 1 < C.length := by
              by_contra hlt
              have heq : t + d = C.length - 2 := by omega
              have hch : v (t + d) htd = .ext2 := by simpa only [heq] using hvl
              rw [hv_td] at hch; cases hch
            have hnext : v (t + (d + 1)) htd1 = .chain ⟨i.val - (d + 1), by omega⟩ := by
              have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_td ▸ hadj (t + d) htd1)
              have hnb := hnoback (t + d - 1) (by omega)
              have heq2 : t + d - 1 + 2 = t + (d + 1) := by omega
              by_cases hdeven : d % 2 = 0
              · have hnot_id : ∀ j (hj : 2 * k.val + 3 ≤ j ∧ j < t + d),
                    v j (by omega) ≠ .chain ⟨i.val - d, by omega⟩ := by
                  intro j hj
                  by_cases hj1 : j = 2 * k.val + 3
                  · subst hj1; rw [hbranch]; intro h; cases h
                  · by_cases hj2 : j < t
                    · exact hprev_no_ch j (by omega) (by omega) hj2 _
                    · have := hleft (j - t) (by omega)
                      have heqj : t + (j - t) = j := by omega
                      have h' : v j (by omega) = .chain ⟨i.val - (j - t), by omega⟩ := by
                        simpa only [heqj] using this
                      rw [h']
                      intro h
                      have hval := congrArg Fin.val (CombVertex.chain.inj h)
                      dsimp at hval; omega
                have hw_in_u :
                    (C[t + d - 1]'(by omega)).graph.weight
                      (v (t + d - 1) (by omega)) (v (t + d) htd) =
                    combWeight m (v (t + d - 1) (by omega)) (v (t + d) htd) := by
                  rw [singleTrail_weight_between hC v hv (t₁ := 2 * k.val + 3) (by omega)
                    (by omega), hwt_t0_chain _ _ (Or.inr ⟨⟨i.val - d, by omega⟩, hv_td⟩)]
                  intro j hj
                  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
                  · exact hnot_id (j + 1) ⟨by omega, by omega⟩ (h2.symm.trans hv_td)
                  · exact hnot_id j ⟨by omega, by omega⟩ (h2.symm.trans hv_td)
                have hw_out_u :
                    (C[t + d]'(by omega)).graph.weight
                      (v (t + d) htd) (v (t + (d + 1)) htd1) =
                    combWeight m (v (t + d) htd) (v (t + (d + 1)) htd1) := by
                  rw [singleTrail_weight_between hC v hv (t₁ := 2 * k.val + 3) htd (by omega),
                    hwt_t0_chain _ _ (Or.inl ⟨⟨i.val - d, by omega⟩, hv_td⟩)]
                  intro j hj
                  rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
                  · exact hnot_id j ⟨by omega, by omega⟩ (h1.symm.trans hv_td)
                  · by_cases hjl : j + 1 = t + d
                    · have hjeq : j = t + d - 1 := by omega
                      exact hnb (by simpa only [heq2, hjeq] using h2)
                    · exact hnot_id (j + 1) ⟨by omega, by omega⟩ (h1.symm.trans hv_td)
                have hw_in_1 : combWeight m (v (t + d - 1) (by omega)) (v (t + d) htd) = 1 := by
                  rw [hv_td]
                  by_cases hd0 : d = 0
                  · subst hd0
                    simp only [Nat.add_zero, Nat.sub_zero]
                    rw [hs]
                    exact hsc_wt1
                  · have hp := hleft (d - 1) (by omega)
                    have heqp : t + d - 1 = t + (d - 1) := by omega
                    have hp' : v (t + d - 1) (by omega) =
                        .chain ⟨i.val - (d - 1), by omega⟩ := by simpa only [heqp] using hp
                    rw [hp']
                    have hch_eq : (CombVertex.chain ⟨i.val - (d - 1), by omega⟩ : CombVertex m) =
                        .chain ⟨i.val - d + 1, by omega⟩ := by congr 1; ext; dsimp; omega
                    rw [hch_eq]
                    exact combWeight_chain_succ_odd m (by omega) (by omega)
                have halt_d := halt (t + d - 1) (by omega)
                have heq1 : t + d - 1 + 1 = t + d := by omega
                have halt' :
                    (C[t + d - 1]'(by omega)).graph.weight
                      (v (t + d - 1) (by omega)) (v (t + d) htd) ≠
                    (C[t + d]'(by omega)).graph.weight
                      (v (t + d) htd) (v (t + (d + 1)) htd1) := by
                  simpa only [heq1, heq2] using halt_d
                rw [hw_in_u, hw_out_u, hw_in_1] at halt'
                have h12 := (WeightedGraph.isBinaryWeighted_iff _).mp hG_sol.isBinaryWeighted
                  (v (t + d) htd) (v (t + (d + 1)) htd1) (hadj (t + d) htd1)
                have hw2 : combWeight m (.chain ⟨i.val - d, by omega⟩)
                    (v (t + (d + 1)) htd1) = 2 := by
                  rw [← hv_td, ← combGraph_weight m]
                  rcases h12 with h1 | h2
                  · rw [combGraph_weight] at h1; exact absurd h1.symm halt'
                  · exact h2
                have huniq := combWeight_eq_two_at_odd_chain m (by dsimp; omega) hw2
                exact huniq
              · have hp := hleft (d - 1) (by omega)
                have heqp : t + d - 1 = t + (d - 1) := by omega
                have hp' : v (t + d - 1) (by omega) =
                    .chain ⟨i.val - (d - 1), by omega⟩ := by simpa only [heqp] using hp
                have hnb' : v (t + (d + 1)) htd1 ≠ .chain ⟨i.val - (d - 1), by omega⟩ := by
                  rw [← hp']; simpa only [heq2] using hnb
                rw [combNeighbors_chain_even m (by omega) (by omega) (by omega) (by omega),
                  Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h | h
                · exact h
                · exfalso; apply hnb'; exact h.trans (by congr 1; ext; dsimp; omega)
            refine ⟨htd1, fun d' hd' ↦ ?_⟩
            rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
            · exact hnext
            · exact hleft d' (by omega)
        obtain ⟨hti, hleft_i⟩ := hmarch_left i.val le_rfl
        have hv_ch0 : v (t + i.val) hti = .chain ⟨0, by omega⟩ := by
          simpa [Nat.sub_self] using hleft_i i.val le_rfl
        have hv_ch1 : v (t + i.val - 1) (by omega) = .chain ⟨1, by omega⟩ := by
          have := hleft_i (i.val - 1) (by omega)
          have heq1 : t + i.val - 1 = t + (i.val - 1) := by omega
          have heq2 : i.val - (i.val - 1) = 1 := by omega
          simpa only [heq1, heq2] using this
        have hti1 : t + i.val + 2 < C.length := by
          by_contra hlt
          have heq : t + i.val = C.length - 2 := by omega
          have hch : v (t + i.val) hti = .ext2 := by simpa only [heq] using hvl
          rw [hv_ch0] at hch; cases hch
        have hv_ext1 : v (t + i.val + 1) hti1 = .ext1 := by
          have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_ch0 ▸ hadj (t + i.val) hti1)
          have hnb := hnoback (t + i.val - 1) (by omega)
          have heq2 : t + i.val - 1 + 2 = t + i.val + 1 := by omega
          have hnb' : v (t + i.val + 1) hti1 ≠ .chain ⟨1, by omega⟩ := by
            rw [← hv_ch1]; simpa only [heq2] using hnb
          rw [combNeighbors_chain_zero, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd h hnb'
        by_cases hlast_eq : t + i.val + 1 = C.length - 2
        · have he2 : v (t + i.val + 1) hti1 = .ext2 := by simpa only [hlast_eq] using hvl
          rw [hv_ext1] at he2; cases he2
        · have hint1 : (combResultGraph m k).IsInterior (v (t + i.val + 1) hti1) :=
            hint_ext (t + i.val + 1) hti1 (by omega) (by omega)
          rw [hv_ext1, WeightedGraph.isInterior_of_graph_eq hGk_gr, WeightedGraph.isInterior_iff,
            combGraph_nodeDegree, combNeighbors_ext1, Finset.card_singleton] at hint1
          omega
    have hno_spine_up : ∀ (s : ℕ) (hs : s < 2 * m) (t : ℕ) (ht : t + 2 < C.length),
        2 * k.val + 3 ≤ t →
        v t (by omega) = .spine ⟨s + 1, by omega⟩ →
        v (t + 1) ht = .spine ⟨s, by omega⟩ → False := by
      intro s
      induction s with
      | zero =>
        intro hs t ht hge hv_t hv_t1
        have ht2 : t + 3 < C.length := by
          by_contra hlt
          have heq : t + 1 = C.length - 2 := by omega
          have hsp : v (t + 1) ht = .ext2 := by simpa only [heq] using hvl
          rw [hv_t1] at hsp; cases hsp
        have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_t1 ▸ hadj (t + 1) ht2)
        have hnb := hnoback t ht2
        rw [hv_t] at hnb
        rw [combNeighbors_spine_zero_of_pos (by omega), Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact hno_chain_after (t + 2) ht2 (by omega) _ h
        · exact hno_chain_after (t + 2) ht2 (by omega) _ h
        · exact hnb h
      | succ s ih_s =>
        intro hs t ht hge hv_t hv_t1
        have ht2 : t + 3 < C.length := by
          by_contra hlt
          have heq : t + 1 = C.length - 2 := by omega
          have hsp : v (t + 1) ht = .ext2 := by simpa only [heq] using hvl
          rw [hv_t1] at hsp; cases hsp
        have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_t1 ▸ hadj (t + 1) ht2)
        have hnb := hnoback t ht2
        rw [hv_t] at hnb
        have hnext_s : v (t + 2) ht2 = .spine ⟨s, by omega⟩ := by
          by_cases hsev : (s + 1) % 2 = 0
          · rw [combNeighbors_spine_even_mid m (by omega) hsev (by omega) (by omega),
              Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · simpa [Nat.add_sub_cancel] using h
            · exact absurd h (hno_chain_after (t + 2) ht2 (by omega) _)
            · exact absurd h hnb
          · rw [combNeighbors_spine_odd m (by omega) hsev, Finset.mem_insert,
              Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · simpa [Nat.add_sub_cancel] using h
            · exact absurd h hnb
        exact ih_s (by omega) (t + 1) ht2 (by omega) hv_t1 hnext_s
    have hspine_down : ∀ d (hd : d ≤ 2 * m - rungSpine m k),
        ∃ hCd : 2 * k.val + 3 + d + 1 < C.length,
          ∀ d' (hd' : d' ≤ d),
            v (2 * k.val + 3 + d') (by omega) = .spine ⟨rungSpine m k + d', by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨hCk3, fun d' hd' ↦ ?_⟩
        have : d' = 0 := Nat.le_zero.mp hd'; subst this; exact hbranch
      | succ d ih_d =>
        intro hd
        obtain ⟨hCd, hsp_d⟩ := ih_d (by omega)
        have hv_d := hsp_d d le_rfl
        have hCd1 : 2 * k.val + 3 + (d + 1) + 1 < C.length := by
          by_contra hlt
          have heq : 2 * k.val + 3 + d = C.length - 2 := by omega
          have hsp : v (2 * k.val + 3 + d) hCd = .ext2 := by simpa only [heq] using hvl
          rw [hv_d] at hsp; cases hsp
        have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_d ▸ hadj (2 * k.val + 3 + d) hCd1)
        have hnext : v (2 * k.val + 3 + (d + 1)) hCd1 =
            .spine ⟨rungSpine m k + (d + 1), by omega⟩ := by
          by_cases hdeven : d % 2 = 0
          · have hsev : (rungSpine m k + d) % 2 = 0 := by omega
            have hne_end : rungSpine m k + d ≠ 2 * m := by omega
            by_cases hs0 : rungSpine m k + d = 0
            · have hsp_eq : (CombVertex.spine ⟨rungSpine m k + d, by omega⟩ : CombVertex m) =
                  .spine ⟨0, by omega⟩ := by congr 1; ext; dsimp; omega
              rw [hsp_eq, combNeighbors_spine_zero_of_pos (by omega), Finset.mem_insert,
                Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact absurd h (hno_chain_after _ hCd1 (by omega) _)
              · exact absurd h (hno_chain_after _ hCd1 (by omega) _)
              · convert h using 2; ext; dsimp; omega
            · rw [combNeighbors_spine_even_mid m (by omega) hsev hs0 hne_end, Finset.mem_insert,
                Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h
              · exfalso
                exact hno_spine_up (rungSpine m k + d - 1) (by omega)
                  (2 * k.val + 3 + d) hCd1 (by omega)
                  (by convert hv_d using 2; ext; dsimp; omega) h
              · exact absurd h (hno_chain_after _ hCd1 (by omega) _)
              · exact h
          · have hnb := hnoback (2 * k.val + 3 + d - 1) (by omega)
            have hp := hsp_d (d - 1) (by omega)
            have heqp : 2 * k.val + 3 + d - 1 = 2 * k.val + 3 + (d - 1) := by omega
            have heq2 : 2 * k.val + 3 + d - 1 + 2 = 2 * k.val + 3 + (d + 1) := by omega
            have hp' : v (2 * k.val + 3 + d - 1) (by omega) =
                .spine ⟨rungSpine m k + (d - 1), by omega⟩ := by simpa only [heqp] using hp
            have hnb' : v (2 * k.val + 3 + (d + 1)) hCd1 ≠
                .spine ⟨rungSpine m k + (d - 1), by omega⟩ := by
              rw [← hp']; simpa only [heq2] using hnb
            rw [combNeighbors_spine_odd m (by omega) (by omega), Finset.mem_insert,
              Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exfalso; apply hnb'; exact h.trans (by congr 1; ext; dsimp; omega)
            · exact h
        refine ⟨hCd1, fun d' hd' ↦ ?_⟩
        rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
        · exact hnext
        · exact hsp_d d' (by omega)
    obtain ⟨hC_end, hsp_end⟩ := hspine_down (2 * m - rungSpine m k) le_rfl
    set sLen := 2 * k.val + 3 + (2 * m - rungSpine m k)
    have hv_end : v sLen hC_end = .spine ⟨2 * m, by omega⟩ := by
      have := hsp_end (2 * m - rungSpine m k) le_rfl
      have hsum : rungSpine m k + (2 * m - rungSpine m k) = 2 * m := by omega
      simpa only [hsum] using this
    have hC_ext2 : sLen + 2 < C.length := by
      by_contra hlt
      have heq : sLen = C.length - 2 := by omega
      have hsp : v sLen hC_end = .ext2 := by simpa only [heq] using hvl
      rw [hv_end] at hsp; cases hsp
    have hv_ext2 : v (sLen + 1) hC_ext2 = .ext2 := by
      have hmem := (mem_combNeighbors_iff m _ _).mpr (hv_end ▸ hadj sLen hC_ext2)
      by_cases hm0 : m = 0
      · subst hm0
        rw [combNeighbors_spine_zero_of_eq_zero, Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd h (hno_chain_after _ hC_ext2 (by omega) _)
        · exact absurd h (hno_chain_after _ hC_ext2 (by omega) _)
        · exact h
      · rw [combNeighbors_spine_last_of_pos (by omega), Finset.mem_insert, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exfalso
          exact hno_spine_up (2 * m - 1) (by omega) sLen hC_ext2 (by omega)
            (by convert hv_end using 2; ext; dsimp; omega) h
        · exact absurd h (hno_chain_after _ hC_ext2 (by omega) _)
        · exact h
    have hClen : C.length = (combPath m k).length + 1 := by
      by_contra hne_len
      have hgt : sLen + 3 < C.length := by omega
      have hnb := hnoback sLen hgt
      have ha := hadj (sLen + 1) hgt
      rw [hv_ext2] at ha
      have hmem := (mem_combNeighbors_iff m _ _).mpr ha
      rw [combNeighbors_ext2, Finset.mem_singleton] at hmem
      exact hnb (hmem.trans hv_end.symm)
    have hH_eq : H = (walkGraphAt (combResultGraph m k) hGk_sol.isBinaryWeighted
        (combPath m k) ((combPath m k).length - 1)).1 := by
      rw [← hlast]
      apply last_graph_eq_walkGraphAt hGk_sol.isBinaryWeighted hC (combPath m k) hClen
      · intro j hj
        rw [hv j (by omega)]
        congr 1
        by_cases hj0 : j = 0
        · subst hj0; rw [hv0, combPath_getElem_zero]
        · by_cases hjc : j ≤ 2 * k.val + 2
          · rw [combPath_getElem_chain m k (by omega) hjc]
            have := hpref_k (j - 1) (by omega)
            have heq : j - 1 + 1 = j := by omega
            simpa only [heq] using this
          · by_cases hjs : j ≤ sLen
            · have hs := hsp_end (j - (2 * k.val + 3)) (by omega)
              have hsp := combPath_getElem_spine m k (d := j - (2 * k.val + 3)) (by omega)
              have heq : 2 * k.val + 3 + (j - (2 * k.val + 3)) = j := by omega
              rw [show (combPath m k)[j]'hj =
                  .spine ⟨rungSpine m k + (j - (2 * k.val + 3)), by omega⟩ from
                  by simpa only [heq] using hsp]
              simpa only [heq] using hs
            · have hj_eq : j = sLen + 1 := by omega
              have hlast_p : j = (combPath m k).length - 1 := by omega
              rw [show (combPath m k)[j]'hj = .ext2 from
                by simpa only [hlast_p] using combPath_getElem_last m k]
              simpa only [hj_eq] using hv_ext2
      · have hidx : C.length - 1 = (combPath m k).length := by omega
        simpa only [hidx] using hlast_pos
    rw [hH_eq]
    apply WeightedGraph.ext
    · rw [walkGraphAt_graph, hGk_gr]
    · funext u w
      rw [combGraph_weight]
      by_cases hused : ∃ (r : ℕ) (hr : r + 1 < (combPath m k).length),
          (u = (combPath m k)[r]'(Nat.lt_of_succ_lt hr) ∧ w = (combPath m k)[r + 1]'hr) ∨
          (u = (combPath m k)[r + 1]'hr ∧ w = (combPath m k)[r]'(Nat.lt_of_succ_lt hr))
      · rcases hused with ⟨r, hr, hmatch⟩
        have hadj_r : (combResultGraph m k).graph.Adj u w := by
          rw [hGk_gr]
          have ha := (combPath_isAltSimplePath m k).adj r hr
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha
          · exact ha.symm
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [walkGraphAt_weight_of_used_once (combResultGraph m k) hGk_sol.isBinaryWeighted
            (combPath m k) ((combPath m k).length - 1) r hr (by omega) hadj_r (Or.inl ⟨rfl, rfl⟩)
            (fun j hj _ hjr ↦ nodup_step_edges_disjoint (combPath_isAltSimplePath m k).nodup hj hr
              hjr)]
          rw [hspec.2.2.1 r hr, combPath_step_weight m k r hr]; split_ifs <;> omega
        · rw [walkGraphAt_weight_of_used_once (combResultGraph m k) hGk_sol.isBinaryWeighted
            (combPath m k) ((combPath m k).length - 1) r hr (by omega) hadj_r (Or.inr ⟨rfl, rfl⟩)
            (fun j hj _ hjr h ↦ nodup_step_edges_disjoint (combPath_isAltSimplePath m k).nodup hj
              hr hjr (Or.elim h (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩)
                (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩)))]
          rw [(combResultGraph m k).weight_symm, hspec.2.2.1 r hr,
            combWeight_symm, combPath_step_weight m k r hr]; split_ifs <;> omega
      · have hnot : ∀ r (hr : r + 1 < (combPath m k).length),
            ¬ ((u = (combPath m k)[r]'(Nat.lt_of_succ_lt hr) ∧ w = (combPath m k)[r + 1]'hr) ∨
               (u = (combPath m k)[r + 1]'hr ∧ w = (combPath m k)[r]'(Nat.lt_of_succ_lt hr))) :=
          fun r hr h ↦ hused ⟨r, hr, h⟩
        rw [walkGraphAt_weight_of_not_used (combResultGraph m k) hGk_sol.isBinaryWeighted
          (combPath m k) ((combPath m k).length - 1) (fun j hj _ ↦ hnot j hj)]
        exact hspec.2.2.2 u w hnot
  · rw [Set.singleton_subset_iff]
    have hpath_k : IsAltSimplePath (combResultGraph m k) (combPath m k) := {
      length_ge_two := (combPath_isAltSimplePath m k).length_ge_two
      nodup := (combPath_isAltSimplePath m k).nodup
      first_exterior := by
        rw [WeightedGraph.isExterior_of_graph_eq hGk_gr]
        exact (combPath_isAltSimplePath m k).first_exterior
      adj := fun j hj ↦ hGk_gr.symm ▸ (combPath_isAltSimplePath m k).adj j hj
      alt := fun j hj ↦ by
        rw [hspec.2.2.1 j (by omega), hspec.2.2.1 (j + 1) hj]
        split_ifs <;> omega
    }
    have hres := result_of_isAltSimplePath hGk_sol hpath_k
    rw [combPath_getElem_zero, combPath_getElem_last] at hres
    have heq_G : (walkGraphAt (combResultGraph m k) hGk_sol.isBinaryWeighted
        (combPath m k) ((combPath m k).length - 1)).1 = combGraph m := by
      apply WeightedGraph.ext (hres.2.1.trans hGk_gr)
      funext u w
      rw [combGraph_weight]
      by_cases hused : ∃ (r : ℕ) (hr : r + 1 < (combPath m k).length),
          (u = (combPath m k)[r]'(Nat.lt_of_succ_lt hr) ∧ w = (combPath m k)[r + 1]'hr) ∨
          (u = (combPath m k)[r + 1]'hr ∧ w = (combPath m k)[r]'(Nat.lt_of_succ_lt hr))
      · rcases hused with ⟨r, hr, hmatch⟩
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hres.2.2.1 r hr, hspec.2.2.1 r hr, combPath_step_weight m k r hr]
          split_ifs <;> omega
        · rw [(walkGraphAt _ _ _ _).1.weight_symm, hres.2.2.1 r hr, hspec.2.2.1 r hr,
            combWeight_symm, combPath_step_weight m k r hr]
          split_ifs <;> omega
      · have hnot : ∀ r (hr : r + 1 < (combPath m k).length),
            ¬ ((u = (combPath m k)[r]'(Nat.lt_of_succ_lt hr) ∧ w = (combPath m k)[r + 1]'hr) ∨
               (u = (combPath m k)[r + 1]'hr ∧ w = (combPath m k)[r]'(Nat.lt_of_succ_lt hr))) :=
          fun r hr h ↦ hused ⟨r, hr, h⟩
        rw [hres.2.2.2 u w hnot]
        exact hspec.2.2.2 u w hnot
    exact heq_G ▸ hres.1

/-- Theorem 1 (`main.tex:535-537`): The degree of non-determinism is a connected measure of
descriptional complexity — for every positive integer `g ≥ 1`, there exists a soliton automaton
`A_B(G)` whose degree of non-determinism is `g`. -/
public theorem exists_solitonAutomaton_degreeOfNondeterminism (g : ℕ) (hg : 1 ≤ g) :
    ∃ (N : Type) (G : WeightedGraph N) (B : Set (Burst (N × N))),
      G.IsSolitonGraph ∧ IsBurstSetFor G B ∧ B.Finite ∧ B.Nonempty ∧
      degreeOfNondeterminism G B = g := by
  rcases Nat.eq_or_lt_of_le hg with rfl | hgt
  · exact degreeOfNondeterminism_one
  · obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
    let b : Burst (CombVertex m × CombVertex m) := Burst.single (.ext1, .ext2)
    let B : Set (Burst (CombVertex m × CombVertex m)) := {b}
    have hG := combGraph_isSolitonGraph m
    have hB : IsBurstSetFor (combGraph m) B := by
      rw [isBurstSetFor_iff]
      rintro b' rfl
      rw [isBurstFor_iff]; intro i; rw [Burst.single_symbol]
      exact ⟨combGraph_isExterior_ext1 m, combGraph_isExterior_ext2 m⟩
    refine ⟨CombVertex m, combGraph m, B, hG, hB, Set.finite_singleton b,
      Set.singleton_nonempty b, ?_⟩
    rw [degreeOfNondeterminism_eq_iff hG hB (by omega)]
    have hstates_sub : ∀ G' ∈ states (combGraph m) B,
        G' = combGraph m ∨ ∃ k : Fin (m + 2), G' = combResultGraph m k := by
      intro G' hG'
      refine states_induction (P := fun H ↦ H = combGraph m ∨ ∃ k, H = combResultGraph m k)
        (Or.inl rfl) ?_ hG'
      rintro G₀ (rfl | ⟨k, rfl⟩) b' hb' G₁ hmem
      · rw [Set.mem_singleton_iff] at hb'; subst hb'
        right
        obtain ⟨k, hk⟩ := result_combGraph_subset m hmem
        exact ⟨k, hk.symm⟩
      · rw [Set.mem_singleton_iff] at hb'; subst hb'
        left
        rw [result_combResultGraph_eq m k, Set.mem_singleton_iff] at hmem
        exact hmem
    constructor
    · intro G' hG' b' hb'
      rw [Set.mem_singleton_iff] at hb'; subst hb'
      rcases hstates_sub G' hG' with rfl | ⟨k, rfl⟩
      · rw [ncard_result_combGraph m]
      · rw [result_combResultGraph_eq m k, Set.ncard_singleton]
        omega
    · intro g' _ hbound
      have h0 := hbound (combGraph m) (self_mem_states _ _) b (Set.mem_singleton b)
      rw [ncard_result_combGraph m] at h0
      exact h0

end Papers.arxiv_2409_06969

end
