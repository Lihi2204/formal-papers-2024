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

public import Papers.arxiv_2401_13359.ThreeSwitchedDefs
import Mathlib.Data.List.GetD

/-!
# Backward Soundness of 3-Switched RRP Reduction (Theorem 10)

Extracts an exact cover of a valid `RXC3Scaled 1 1024` instance from any yes-witness of
`threeSwitchedReduction H x ∈ RRP3Switched H σ Cμ`.

## Main results

* `Papers.arxiv_2401_13359.threeSwitched_backward`: soundness of `threeSwitchedReduction H`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- Structural length, endpoint-range, and 1-Lipschitz potential bounds on `tsEdgesDoublePrime`. -/
theorem tsEdgesDoublePrime_props {x : RXC3Instance} (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n) :
    let n := x.n
    let d := (n - 1).bits.length
    let E'' := tsEdgesDoublePrime x d
    E''.length = 9 * 2 ^ d + 40 * n + 6 ∧
    (∀ e ∈ E'', e.1 < tsNodeCount d n ∧ e.2 < tsNodeCount d n ∧ e.1 ≠ e.2) ∧
    (∀ e ∈ E'',
      tsPotential d n e.2 ≤ tsPotential d n e.1 + 1 ∧
      tsPotential d n e.1 ≤ tsPotential d n e.2 + 1) := by
  dsimp only
  set n := x.n
  set d := (n - 1).bits.length
  set reqN := tsNodeCount d n
  set E'' := tsEdgesDoublePrime x d
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hd10 : 10 ≤ d := by
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hE''_len : E''.length = 9 * 2 ^ d + 40 * n + 6 := by
    simp only [E'', tsEdgesDoublePrime_eq, List.length_append, List.length_flatMap,
      List.length_cons, List.length_nil]
    have hrep : ∀ m c : ℕ, ((List.range m).map fun _ => c).sum = m * c := fun m c => by
      rw [show (List.range m).map (fun _ => c) = List.replicate m c by simp [List.map_const'],
        List.sum_replicate, smul_eq_mul]
    rw [hrep, hrep, hrep, hrep, hrep]
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hE''_lt : ∀ e ∈ E'', e.1 < reqN ∧ e.2 < reqN ∧ e.1 ≠ e.2 := by
    intro e he
    simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, show x.n = n from rfl] at he
    rcases he with (((⟨k, hk, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl⟩) |
        ⟨g, hg, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩) |
        ⟨w, hw, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    all_goals
      simp only [reqN, tsNodeCount_eq, tsTreeNode_eq, tsLeafNode_eq, tsElemNode_eq,
        tsClauseNode_eq, tsGreyTarget_eq, tsGreyGad_eq, tsWhiteGad_eq]
      first
      | omega
      | (have hc := hWF.2.2.2.1 (x.clauses.getD j [])
          (ths_getD_mem_of_lt (by rw [hWF.2.1]; omega));
         have hlen_c := hc.1
         have h0 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 0 < (x.clauses.getD j []).length));
         have h1 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 1 < (x.clauses.getD j []).length));
         have h2 := hc.2.2 _
           (ths_getD_mem_of_lt (d := 0) (by omega : 2 < (x.clauses.getD j []).length));
         omega)
      | (split_ifs <;> omega)
  have hE''_pot : ∀ e ∈ E'',
      tsPotential d n e.2 ≤ tsPotential d n e.1 + 1 ∧
      tsPotential d n e.1 ≤ tsPotential d n e.2 + 1 := by
    intro e he
    simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, show x.n = n from rfl] at he
    rcases he with (((⟨k, hk, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩) | ⟨j, hj, rfl | rfl | rfl⟩) |
        ⟨g, hg, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩) |
        ⟨w, hw, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · dsimp only
      rw [tsPotential_tree d n (k + 1) (by omega) (by omega),
        tsPotential_tree d n (2 * (k + 1)) (by omega) (by omega),
        Nat.size_eq_bits_len, Nat.size_eq_bits_len,
        ths_size_eq_log2 (by omega), ths_size_eq_log2 (by omega),
        Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      have hlog : Nat.log 2 (2 * (k + 1)) = Nat.log 2 (k + 1) + 1 := by
        rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
      omega
    · dsimp only
      rw [tsPotential_tree d n (k + 1) (by omega) (by omega),
        tsPotential_tree d n (2 * (k + 1) + 1) (by omega) (by omega),
        Nat.size_eq_bits_len, Nat.size_eq_bits_len,
        ths_size_eq_log2 (by omega), ths_size_eq_log2 (by omega),
        Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      have hlog : Nat.log 2 (2 * (k + 1) + 1) = Nat.log 2 (k + 1) + 1 := by
        have hle1 : 2 ^ (Nat.log 2 (k + 1) + 1) ≤ 2 * (k + 1) + 1 := by
          rw [Nat.pow_succ, mul_comm]; have := Nat.pow_log_le_self 2 (by omega : k + 1 ≠ 0); omega
        have hlt1 : 2 * (k + 1) + 1 < 2 ^ (Nat.log 2 (k + 1) + 2) := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k + 1); rw [Nat.pow_succ]; omega
        exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt1))
          (Nat.le_log_of_pow_le (by omega) hle1)
      omega
    · dsimp only
      rw [tsPotential_clause d n j 0 hj (by omega), tsPotential_clause d n j 1 hj (by omega)]
      simp
    · dsimp only
      rw [tsPotential_clause d n j 1 hj (by omega), tsPotential_clause d n j 2 hj (by omega)]
      simp
    · dsimp only
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; omega))
      have h0 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 0 < (x.clauses.getD j []).length))
      rw [tsPotential_elem d n _ h0, tsPotential_clause d n j 0 hj (by omega)]; simp
    · dsimp only
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; omega))
      have h1 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 1 < (x.clauses.getD j []).length))
      rw [tsPotential_elem d n _ h1, tsPotential_clause d n j 2 hj (by omega)]; simp
    · dsimp only
      have hc := hWF.2.2.2.1 (x.clauses.getD j [])
        (ths_getD_mem_of_lt (by rw [hWF.2.1]; omega))
      have h2 := hc.2.2 _
        (ths_getD_mem_of_lt (d := 0) (by have := hc.1; omega : 2 < (x.clauses.getD j []).length))
      rw [tsPotential_elem d n _ h2, tsPotential_clause d n j 2 hj (by omega)]; simp
    · dsimp only
      rw [tsPotential_greyGad d n g 0 hg (by omega), tsGreyTarget_eq]
      by_cases hg0 : g = 0
      · subst hg0; simp [tsPotential_root d n (by omega)]
      · by_cases hgn : g ≤ n
        · simp [hg0, hgn, tsPotential_leaf d n (g - 1) (by omega) (by omega)]
        · simp [hg0, hgn, tsPotential_clause d n (g - n - 1) 0 (by omega) (by omega)]
    all_goals
      dsimp only
      first
      | (rw [tsPotential_greyGad d n g _ hg (by omega),
          tsPotential_greyGad d n g _ hg (by omega)]; exact ⟨by omega, by omega⟩)
      | (try rw [tsPotential_leaf d n (n + w) (by omega) (by omega)];
         rw [tsPotential_whiteGad d n w _ hpow_bds.1 hw (by omega)];
         try rw [tsPotential_whiteGad d n w _ hpow_bds.1 hw (by omega)];
         exact ⟨by omega, by omega⟩)
  exact ⟨hE''_len, hE''_lt, hE''_pot⟩

/-- Potential-step bound and `d → d + 1` leaf-classification for `threeSwitchedReduction H x`. -/
private theorem ts_pot_step {H : PolyGraphFamily} {x : RXC3Instance}
    (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n) {N : Finset (ℕ × ℕ)}
    (hN : (singleSwitchHybrid (H.firstGraphGe (tsNodeCount (x.n - 1).bits.length x.n))
      3).IsConfiguration N)
    (hE''_dyn : ∀ e ∈ tsEdgesDoublePrime x (x.n - 1).bits.length,
      (singleSwitchHybrid (H.firstGraphGe (tsNodeCount (x.n - 1).bits.length x.n))
        3).HasDynamicLink N e.1 e.2) :
    let n := x.n
    let d := (n - 1).bits.length
    let G := singleSwitchHybrid (H.firstGraphGe (tsNodeCount d n)) 3
    ∀ a b, G.HasDynamicLink N a b →
      tsPotential d n b ≤ tsPotential d n a + 1 ∧
      (tsPotential d n a = d → tsPotential d n b = d + 1 → ∃ k < n, a = tsLeafNode d k) := by
  intro n d G
  set reqN := tsNodeCount d n
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set E'' := tsEdgesDoublePrime x d
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hd10 : 10 ≤ d := by
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnH_ge : 6 * 2 ^ d + 28 * n + 4 ≤
      (H.firstGraphGe (tsNodeCount d n)).vertices.length := by
    have h := (H.firstIndexGe_spec reqN).1
    simp only [PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    simpa [reqN, tsNodeCount_eq] using h
  obtain ⟨_, hE''_lt, hE''_pot⟩ := tsEdgesDoublePrime_props hWF hn1024
  obtain ⟨hdeg3, hsat_elem, _⟩ := ts_deg3_and_sat hWF hn1024 hN hE''_dyn
  intro a b hab
  have hsymm : ∀ u v, G.HasDynamicLink N u v → G.HasDynamicLink N v u := fun u v h => by
    obtain ⟨q, hq, h1 | h2⟩ := h
    · exact ⟨q, hq, Or.inr h1⟩
    · exact ⟨q, hq, Or.inl h2⟩
  -- First check: if `tsPotential d n a < d`, then `a` is an interior tree node or
  -- root-gadget,
  -- ALL of whose 3 dynamic neighbors are in `E''`, so `tsPotential d n b ≤ tsPotential d n
  -- a + 1`!
  -- And if `tsPotential d n a = d` and `a` is NOT `tsLeafNode d k` (`k < n`), then `a` is a
  -- white leaf or leaf-gadget,
  -- ALL of whose 3 dynamic neighbors are in `E''` with `tsPotential ≤ d`!
  -- And if `tsPotential d n a ≥ d + 1`, then `tsPotential d n b ≤ d + 3` ALWAYS? Wait: what
  -- if `a` has `ρ = d + 1` and `b` has `ρ = d + 3`?
  -- IMPOSSIBLE by `hsat_elem`! Because every `x_i` (`ρ = d + 3`) ONLY links to `u_j`/`w_j`
  -- (`ρ = d + 2`)!
  have hmax_pot : ∀ v, tsPotential d n v ≤ d + 3 := fun v => by
    simp only [tsPotential_eq]
    by_cases h1 : v < 2 * 2 ^ d - 1
    · simp only [h1, ↓reduceIte]
      rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega), Nat.log2_eq_log_two]
      have := Nat.log_lt_of_lt_pow (by omega : v + 1 ≠
        0) (by rw [Nat.pow_succ]; omega : v + 1 < 2 ^ (d + 1))
      omega
    · by_cases h2 : v < 2 * 2 ^ d - 1 + 3 * n
      · simp only [h1, h2, ↓reduceIte]; omega
      · by_cases h3 : v < 2 * 2 ^ d - 1 + 12 * n
        · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
        · by_cases h4 : v < 2 * 2 ^ d - 1 + 32 * n + 5
          · simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> omega
          · by_cases h5 : v < tsNodeCount d n <;> simp [h1, h2, h3, h4, h5]
  by_cases hpa_ge : d + 2 ≤ tsPotential d n a
  · exact ⟨by have := hmax_pot b; omega, fun h _ => by omega⟩
  · by_cases hpa_d1 : tsPotential d n a = d + 1
    · -- Only need `tsPotential d n b ≠ d + 3`!
      refine ⟨?_, fun h _ => by omega⟩
      by_contra hgt
      have hpb3 : tsPotential d n b = d + 3 := by have := hmax_pot b; omega
      -- So `b = tsElemNode d i` for some `i < 3 * n`, contradicting `hsat_elem`!
      have hb_elem : ∃ i < 3 * n, b = tsElemNode d i := by
        simp only [tsPotential_eq] at hpb3
        by_cases h1 : b < 2 * 2 ^ d - 1
        · simp only [h1, ↓reduceIte] at hpb3
          rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
            Nat.log2_eq_log_two] at hpb3
          have := Nat.log_lt_of_lt_pow (by omega : b + 1 ≠
            0) (by rw [Nat.pow_succ]; omega : b + 1 < 2 ^ (d + 1))
          omega
        · by_cases h2 : b < 2 * 2 ^ d - 1 + 3 * n
          · exact ⟨b - (2 * 2 ^ d - 1), by omega, by simp only [tsElemNode_eq]; omega⟩
          · by_cases h3 : b < 2 * 2 ^ d - 1 + 12 * n
            · simp only [h1, h2, h3, ↓reduceIte] at hpb3; split_ifs at hpb3 <;> omega
            · by_cases h4 : b < 2 * 2 ^ d - 1 + 32 * n + 5
              · simp only [h1, h2, h3, h4, ↓reduceIte] at hpb3; split_ifs at hpb3 <;> omega
              · by_cases h5 : b < tsNodeCount d n <;> simp [h1, h2, h3, h4, h5] at hpb3
      obtain ⟨i, hi, rfl⟩ := hb_elem
      obtain ⟨j, hj, _, ha_uw | ha_uw⟩ := hsat_elem i hi a (hsymm _ _ hab)
      · rw [ha_uw] at hpa_d1
        rw [tsPotential_clause d n j 0 hj (by omega)] at hpa_d1; simp at hpa_d1
      · rw [ha_uw] at hpa_d1
        rw [tsPotential_clause d n j 2 hj (by omega)] at hpa_d1; simp at hpa_d1
    · -- `tsPotential d n a ≤ d`!
      -- Check whether `a = tsLeafNode d k` (`k < n`): if so, `tsPotential d n b ≤ d + 1`
      -- (since `b` cannot have `ρ ≥ d + 2` by `hstep_d1_d2`/`hsat_elem`? Wait: `b` cannot
      -- be `ρ = d + 2` because all `ρ = d + 2` vertices ONLY link to `E''` neighbors, and
      -- `b` cannot be `ρ = d + 3` by `hsat_elem`!).
      -- If `a ≠ tsLeafNode d k` (`k < n`), then `a` is saturated in `E''`, so `b` is an
      -- `E''`-neighbor of `a`, hence `tsPotential d n b ≤ tsPotential d n a + 1` AND if
      -- `tsPotential d n a = d`, `tsPotential d n b ≤ d`!
      by_cases hleaf : ∃ k < n, a = tsLeafNode d k
      · obtain ⟨k, hk, rfl⟩ := hleaf
        have hpa_d := tsPotential_leaf d n k (by omega) (by omega)
        refine ⟨?_, fun _ _ => ⟨k, hk, rfl⟩⟩
        rw [hpa_d]
        by_contra hgt
        have hpb_cases : tsPotential d n b = d + 2 ∨ tsPotential d n b = d + 3 := by
          have := hmax_pot b; omega
        rcases hpb_cases with hpb2 | hpb3
        · -- `b` has `ρ = d + 2` →
          -- ALL 3 neighbors in `E''` have `ρ ≥ d + 1` (no `E''`-edge connects `l_k`
          -- to `ρ = d + 2`!)
          -- Actually, reuse `hstep_d1_d2`? No, `hpa = d`, not `d + 1` — even simpler: just
          -- note `b` is `u_j`/`w_j`/grey-gad,
          -- whose 3 `E''`-neighbors are in `{v_j, x_i, grey-gad}`, NONE of which equals
          -- `tsLeafNode d k`!
          have hb_cases : (∃ j < 3 * n, b = tsClauseNode d n j 0) ∨
              (∃ j < 3 * n, b = tsClauseNode d n j 2) ∨
              (∃ g, n < g ∧ g < 4 * n + 1 ∧ ∃ t < 5, b = tsGreyGad d n g t) := by
            simp only [tsPotential_eq] at hpb2
            by_cases h1 : b < 2 * 2 ^ d - 1
            · simp only [h1, ↓reduceIte] at hpb2
              rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
                Nat.log2_eq_log_two] at hpb2
              have := Nat.log_lt_of_lt_pow (by omega : b + 1 ≠
                0) (by rw [Nat.pow_succ]; omega : b + 1 < 2 ^ (d + 1)); omega
            · by_cases h2 : b < 2 * 2 ^ d - 1 + 3 * n
              · simp [h1, h2] at hpb2
              · by_cases h3 : b < 2 * 2 ^ d - 1 + 12 * n
                · simp only [h1, h2, h3, ↓reduceIte] at hpb2
                  set off := b - (2 * 2 ^ d - 1 + 3 * n)
                  have hne1 : off % 3 ≠ 1 := fun hc => by simp [hc] at hpb2
                  by_cases h0 : off % 3 = 0
                  · left; exact ⟨off / 3, by omega, by simp only [tsClauseNode_eq]; omega⟩
                  · right; left; exact ⟨off / 3, by omega, by simp only [tsClauseNode_eq]; omega⟩
                · by_cases h4 : b < 2 * 2 ^ d - 1 + 32 * n + 5
                  · simp only [h1, h2, h3, h4, ↓reduceIte] at hpb2
                    set g := (b - (2 * 2 ^ d - 1 + 12 * n)) / 5
                    have hg_gt : n < g := by
                      by_contra hle; push Not at hle; by_cases hg0 : g =
                        0 <;> simp [hg0, hle] at hpb2
                    right; right; exact ⟨g, hg_gt, by omega, (b - (2 * 2 ^ d - 1 +
                      12 * n)) % 5, by omega, by simp only [tsGreyGad_eq]; omega⟩
                  · by_cases h5 : b < tsNodeCount d n <;> simp [h1, h2, h3, h4, h5] at hpb2
          rcases hb_cases with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨g, hgn, hglt, t, ht, rfl⟩
          · have hd1 : G.HasDynamicLink N (tsClauseNode d n j 0) (tsClauseNode d n j 1) :=
            hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; left; left; right; exact ⟨j, hj, Or.inl rfl⟩)
            have hd2 : G.HasDynamicLink N (tsClauseNode d n j 0)
              (tsElemNode d ((x.clauses.getD j []).getD 0 0)) := hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; left; right; exact ⟨j, hj, Or.inl rfl⟩)
            have hd3 : G.HasDynamicLink N (tsClauseNode d n j 0) (tsGreyGad d n (n + 1 +
              j) 0) := hE''_dyn (tsClauseNode d n j 0, tsGreyGad d n (n + 1 + j) 0) (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; right; exact ⟨n + 1 + j, by omega, Or.inl (Prod.ext (by
                dsimp only [n]; simp only [tsGreyTarget_eq]; simp [show ¬ (x.n + 1 + j ≤
                  x.n) by omega,
                  show x.n + 1 + j - x.n - 1 = j by omega]) rfl)⟩)
            have hc := hWF.2.2.2.1 (x.clauses.getD j [])
              (ths_getD_mem_of_lt (by rw [hWF.2.1]; exact hj))
            have h0 := hc.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by have := hc.1; omega : 0 < (x.clauses.getD j []).length))
            exact hdeg3 (tsClauseNode d n j 0)
              (by simp only [tsClauseNode_eq]; dsimp only [n, d] at hnH_ge ⊢; omega) _ _ _ _
              (by simp only [tsClauseNode_eq, tsElemNode_eq]; omega)
              (by simp only [tsClauseNode_eq, tsGreyGad_eq]; omega)
              (by simp only [tsClauseNode_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
              (by simp only [tsElemNode_eq, tsGreyGad_eq]; omega)
              (by simp only [tsElemNode_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
              (by simp only [tsGreyGad_eq, tsLeafNode_eq,
                tsTreeNode_eq]; omega) hd1 hd2 hd3 (hsymm _ _ hab)
          · have hd1 : G.HasDynamicLink N (tsClauseNode d n j 2) (tsClauseNode d n j 1) :=
            hsymm _ _ (hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; left; left; right; exact ⟨j, hj, Or.inr rfl⟩))
            have hd2 : G.HasDynamicLink N (tsClauseNode d n j 2)
              (tsElemNode d ((x.clauses.getD j []).getD 1 0)) := hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; left; right; exact ⟨j, hj, Or.inr (Or.inl rfl)⟩)
            have hd3 : G.HasDynamicLink N (tsClauseNode d n j 2)
              (tsElemNode d ((x.clauses.getD j []).getD 2 0)) := hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
              left; left; right; exact ⟨j, hj, Or.inr (Or.inr rfl)⟩)
            have hc := hWF.2.2.2.1 (x.clauses.getD j [])
              (ths_getD_mem_of_lt (by rw [hWF.2.1]; exact hj))
            have h12ne : (x.clauses.getD j []).getD 1 0 ≠
              (x.clauses.getD j []).getD 2 0 := by
              have hlen_c := hc.1
              have h1' : 1 < (x.clauses.getD j []).length := by omega
              have h2' : 2 < (x.clauses.getD j []).length := by omega
              intro heq
              rw [List.getD_eq_getElem _ _ h1', List.getD_eq_getElem _ _ h2'] at heq
              have h12 : (1 : ℕ) = 2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp
                hc.2.1) (a₁ := ⟨1, h1'⟩) (a₂ := ⟨2, h2'⟩) heq)
              omega
            have h1 := hc.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by have := hc.1; omega : 1 < (x.clauses.getD j []).length))
            have h2 := hc.2.2 _ (ths_getD_mem_of_lt (d := 0)
              (by have := hc.1; omega : 2 < (x.clauses.getD j []).length))
            exact hdeg3 (tsClauseNode d n j 2)
              (by simp only [tsClauseNode_eq]; dsimp only [n, d] at hnH_ge ⊢; omega) _ _ _ _
              (by simp only [tsClauseNode_eq, tsElemNode_eq]; omega)
              (by simp only [tsClauseNode_eq, tsElemNode_eq]; omega)
              (by simp only [tsClauseNode_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
              (by simp only [tsElemNode_eq]; omega)
              (by simp only [tsElemNode_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
              (by simp only [tsElemNode_eq, tsLeafNode_eq,
                tsTreeNode_eq]; omega) hd1 hd2 hd3 (hsymm _ _ hab)
          · -- `b = tsGreyGad d n g t` (`n < g`): its 3 neighbors are all `> 2*2^d - 1`,
            -- none is `tsLeafNode d k`!
            have hge : ∀ a' b', (a', b') ∈ ([(tsGreyTarget d n g, tsGreyGad d n g 0),
                (tsGreyGad d n g 0, tsGreyGad d n g 1), (tsGreyGad d n g 0,
                  tsGreyGad d n g 4),
                (tsGreyGad d n g 1, tsGreyGad d n g 2), (tsGreyGad d n g 1,
                  tsGreyGad d n g 3),
                (tsGreyGad d n g 4, tsGreyGad d n g 2), (tsGreyGad d n g 4,
                  tsGreyGad d n g 3),
                (tsGreyGad d n g 2, tsGreyGad d n g 3)] : List (ℕ × ℕ)) →
                G.HasDynamicLink N a' b' := fun a' b' hmem => hE''_dyn _ (by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range]
              left; right; exact ⟨g, hglt, hmem⟩)
            rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
              t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · exact hdeg3 (tsGreyGad d n g 0)
                (by simp only [tsGreyGad_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
                (tsGreyTarget d n g) (tsGreyGad d n g 1) (tsGreyGad d n g 4) _
                (by simp only [tsGreyTarget_eq, tsGreyGad_eq, tsClauseNode_eq]; simp [show g ≠
                  0 by omega, show ¬ (g ≤ n) by omega]; omega)
                (by simp only [tsGreyTarget_eq, tsGreyGad_eq, tsClauseNode_eq]; simp [show g ≠
                  0 by omega, show ¬ (g ≤ n) by omega]; omega)
                (by simp only [tsGreyTarget_eq, tsLeafNode_eq, tsTreeNode_eq,
                  tsClauseNode_eq]; simp [show g ≠
                  0 by omega, show ¬ (g ≤ n) by omega]; omega)
                (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                    (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (hsymm _ _ (hge _ _ (by simp))) (hge _ _ (by simp)) (hge _ _ (by simp))
                  (hsymm _ _ hab)
            · exact hdeg3 (tsGreyGad d n g 1)
                (by simp only [tsGreyGad_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
                (tsGreyGad d n g 0) (tsGreyGad d n g 2) (tsGreyGad d n g 3) _
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                    (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (hsymm _ _ (hge _ _ (by simp))) (hge _ _ (by simp)) (hge _ _ (by simp))
                  (hsymm _ _ hab)
            · exact hdeg3 (tsGreyGad d n g 2)
                (by simp only [tsGreyGad_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
                (tsGreyGad d n g 1) (tsGreyGad d n g 4) (tsGreyGad d n g 3) _
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                    (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (hsymm _ _ (hge _ _ (by simp))) (hsymm _ _ (hge _ _ (by simp)))
                  (hge _ _ (by simp)) (hsymm _ _ hab)
            · exact hdeg3 (tsGreyGad d n g 3)
                (by simp only [tsGreyGad_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
                (tsGreyGad d n g 1) (tsGreyGad d n g 4) (tsGreyGad d n g 2) _
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                    (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (hsymm _ _ (hge _ _ (by simp))) (hsymm _ _ (hge _ _ (by simp)))
                  (hsymm _ _ (hge _ _ (by simp))) (hsymm _ _ hab)
            · exact hdeg3 (tsGreyGad d n g 4)
                (by simp only [tsGreyGad_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
                (tsGreyGad d n g 0) (tsGreyGad d n g 2) (tsGreyGad d n g 3) _
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                    (by simp only [tsGreyGad_eq, tsLeafNode_eq, tsTreeNode_eq]; omega)
                (hsymm _ _ (hge _ _ (by simp))) (hge _ _ (by simp)) (hge _ _ (by simp))
                  (hsymm _ _ hab)
        · -- `b` has `ρ = d + 3`, contradicting `hsat_elem`!
          have hb_elem : ∃ i < 3 * n, b = tsElemNode d i := by
            simp only [tsPotential_eq] at hpb3
            by_cases h1 : b < 2 * 2 ^ d - 1
            · simp only [h1, ↓reduceIte] at hpb3
              rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
                Nat.log2_eq_log_two] at hpb3
              have := Nat.log_lt_of_lt_pow (by omega : b + 1 ≠
                0) (by rw [Nat.pow_succ]; omega : b + 1 < 2 ^ (d + 1)); omega
            · by_cases h2 : b < 2 * 2 ^ d - 1 + 3 * n
              · exact ⟨b - (2 * 2 ^ d - 1), by omega, by simp only [tsElemNode_eq]; omega⟩
              · by_cases h3 : b < 2 * 2 ^ d - 1 + 12 * n
                · simp only [h1, h2, h3, ↓reduceIte] at hpb3; split_ifs at hpb3 <;> omega
                · by_cases h4 : b < 2 * 2 ^ d - 1 + 32 * n + 5
                  · simp only [h1, h2, h3, h4, ↓reduceIte] at hpb3; split_ifs at hpb3 <;> omega
                  · by_cases h5 : b < tsNodeCount d n <;> simp [h1, h2, h3, h4, h5] at hpb3
          obtain ⟨i, hi, rfl⟩ := hb_elem
          obtain ⟨j, _, _, ha_uw | ha_uw⟩ := hsat_elem i hi _ (hsymm _ _ hab) <;>
            simp only [tsLeafNode_eq, tsTreeNode_eq, tsClauseNode_eq] at ha_uw <;> omega
      · -- `a` has `ρ ≤ d` and `a ≠ tsLeafNode d k` (`k < n`) →
        -- `a` is saturated in `E''`, so `(a, b)` is in `E''` (or reverse)!
        -- Every `E''`-neighbor of such an `a` has `ρ ≤ ρ(a) + 1`, and if `ρ(a) = d` then `ρ
        -- ≤ d`!
        have ha_in_E'' : ∃ e ∈ E'', (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
          -- Classify `a` (tree node `1 ≤ t < 2^d`, white leaf `n ≤ i < 2^d`, grey gadget `g
          -- ≤ n`, white gadget `w < 2^d - n`)
          -- and exhibit its 3 distinct `E''`-neighbors!
          have ha_cases :
              (a = 0) ∨
              (∃ t, 2 ≤ t ∧ t < 2 ^ d ∧ a = tsTreeNode t) ∨
              (∃ w < 2 ^ d - n, a = tsLeafNode d (n + w)) ∨
              (∃ g ≤ n, ∃ t < 5, a = tsGreyGad d n g t) ∨
              (∃ w < 2 ^ d - n, ∃ t < 4, a = tsWhiteGad d n w t) := by
            simp only [tsPotential_eq] at hpa_ge hpa_d1
            by_cases h1 : a < 2 * 2 ^ d - 1
            · by_cases ha0 : a = 0
              · left; exact ha0
              · by_cases ha_int : a < 2 ^ d - 1
                · right; left; exact ⟨a +
                  1, by omega, by omega, by simp only [tsTreeNode_eq]; omega⟩
                · right; right; left
                  have ha_ge_n : a - (2 ^ d - 1) ≥ n := by
                    by_contra hlt; push Not at hlt
                    exact hleaf ⟨a - (2 ^ d -
                      1), hlt, by simp only [tsLeafNode_eq, tsTreeNode_eq]; omega⟩
                  exact ⟨a - (2 ^ d - 1) -
                    n, by omega, by simp only [tsLeafNode_eq, tsTreeNode_eq]; omega⟩
            · by_cases h2 : a < 2 * 2 ^ d - 1 + 3 * n
              · simp [h1, h2] at hpa_ge
              · by_cases h3 : a < 2 * 2 ^ d - 1 + 12 * n
                · simp only [h1, h2, h3,
                    ↓reduceIte] at hpa_ge hpa_d1; split_ifs at hpa_ge hpa_d1 <;> omega
                · by_cases h4 : a < 2 * 2 ^ d - 1 + 32 * n + 5
                  · simp only [h1, h2, h3, h4, ↓reduceIte] at hpa_ge hpa_d1
                    set g := (a - (2 * 2 ^ d - 1 + 12 * n)) / 5
                    have hgle : g ≤ n := by
                      by_contra hgt; push Not at hgt; simp [show g ≠ 0 by omega, show ¬ g ≤
                        n by omega] at hpa_ge
                    right; right; right; left; exact ⟨g, hgle, (a - (2 * 2 ^ d - 1 +
                      12 * n)) % 5, by omega, by simp only [tsGreyGad_eq]; omega⟩
                  · by_cases h5 : a < tsNodeCount d n
                    · right; right; right; right
                      exact ⟨(a - (2 * 2 ^ d - 1 + 32 * n +
                        5)) / 4, by simp only [tsNodeCount_eq] at h5; omega,
                        (a - (2 * 2 ^ d - 1 + 32 * n +
                          5)) % 4, by omega, by simp only [tsWhiteGad_eq]; omega⟩
                    · simp [h1, h2, h3, h4, h5] at hpa_d1
          have hfrom3 : ∀ n1 n2 n3, n1 ≠ n2 → n1 ≠ n3 → n2 ≠ n3 →
              (∃ e ∈ E'', (e.1 = a ∧ e.2 = n1) ∨ (e.1 = n1 ∧ e.2 = a)) →
              (∃ e ∈ E'', (e.1 = a ∧ e.2 = n2) ∨ (e.1 = n2 ∧ e.2 = a)) →
              (∃ e ∈ E'', (e.1 = a ∧ e.2 = n3) ∨ (e.1 = n3 ∧ e.2 = a)) →
              ∃ e ∈ E'', (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a) := by
            intro n1 n2 n3 h12 h13 h23 he1 he2 he3
            by_cases hb1 : b = n1
            · exact hb1 ▸ he1
            · by_cases hb2 : b = n2
              · exact hb2 ▸ he2
              · by_cases hb3 : b = n3
                · exact hb3 ▸ he3
                · exfalso
                  have hda : ∀ z, (∃ e ∈ E'', (e.1 = a ∧ e.2 = z) ∨ (e.1 = z ∧ e.2 = a)) →
                      G.HasDynamicLink N a z := by
                    rintro z ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                    · exact hE''_dyn e he
                    · exact hsymm _ _ (hE''_dyn e he)
                  have halt : a < (H.firstGraphGe (tsNodeCount d n)).vertices.length := by
                    have := hE''_lt he1.choose he1.choose_spec.1
                    rcases he1.choose_spec.2 with ⟨h1, _⟩ | ⟨_, h2⟩
                    · rw [← h1]; simp only [tsNodeCount_eq] at this; dsimp only [n,
                      d] at hnH_ge ⊢; omega
                    · rw [← h2]; simp only [tsNodeCount_eq] at this; dsimp only [n,
                      d] at hnH_ge ⊢; omega
                  exact hdeg3 a halt n1 n2 n3 b h12 h13 (Ne.symm hb1) h23 (Ne.symm hb2)
                    (Ne.symm hb3) (hda _ he1) (hda _ he2) (hda _ he3) hab
          rcases ha_cases with rfl | ⟨t, ht2, htd, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨g, hg, t, ht,
            rfl⟩ | ⟨w, hw, t, ht, rfl⟩
          · -- `a = 0`: neighbors `1, 2, tsGreyGad 0 0`
            refine hfrom3 1 2 (tsGreyGad d n 0 0) (by omega) (by simp only [tsGreyGad_eq]; omega)
              (by simp only [tsGreyGad_eq]; omega)
              ⟨(0, 1), by simp only [E'', tsEdgesDoublePrime_eq, List.mem_append,
                List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                  or_false]; left; left; left; left; exact ⟨0, by omega,
                    Or.inl (by simp [tsTreeNode_eq])⟩, Or.inl ⟨rfl, rfl⟩⟩
              ⟨(0, 2), by simp only [E'', tsEdgesDoublePrime_eq, List.mem_append,
                List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
                  or_false]; left; left; left; left; exact ⟨0, by omega,
                    Or.inr (by simp [tsTreeNode_eq])⟩, Or.inl ⟨rfl, rfl⟩⟩
              ⟨(0, tsGreyGad d n 0 0), by simp only [E'', tsEdgesDoublePrime_eq,
                List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
                  List.not_mem_nil, or_false]; left; right; exact ⟨0, by omega,
                    Or.inl (Prod.ext (by simp [tsGreyTarget_eq]) rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
          · -- `a = tsTreeNode t` (`2 ≤ t < 2^d`): neighbors `tsTreeNode (t/2)`,
            -- `tsTreeNode (2*t)`, `tsTreeNode (2*t+1)`
            refine hfrom3 (tsTreeNode (t / 2)) (tsTreeNode (2 * t)) (tsTreeNode (2 * t + 1))
              (by simp only [tsTreeNode_eq]; omega) (by simp only [tsTreeNode_eq]; omega)
                (by simp only [tsTreeNode_eq]; omega)
              ⟨(tsTreeNode (t / 2), tsTreeNode t), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; left; refine ⟨t / 2 - 1, by omega, ?_⟩
                by_cases hp : t % 2 = 0
                · left; simp [show t / 2 - 1 + 1 = t / 2 by omega, show 2 * (t / 2) =
                  t by omega]
                · right; simp [show t / 2 - 1 + 1 = t / 2 by omega, show 2 * (t / 2) + 1 =
                  t by omega], Or.inr ⟨rfl, rfl⟩⟩
              ⟨(tsTreeNode t, tsTreeNode (2 * t)), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; left; exact ⟨t - 1, by omega, Or.inl (by simp [show t -
                  1 + 1 = t by omega])⟩, Or.inl ⟨rfl, rfl⟩⟩
              ⟨(tsTreeNode t, tsTreeNode (2 * t + 1)), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; left; exact ⟨t - 1, by omega, Or.inr (by simp [show t -
                  1 + 1 = t by omega])⟩, Or.inl ⟨rfl, rfl⟩⟩
          · -- `a = tsLeafNode d (n + w)`: neighbors `tsTreeNode ((2^d + n + w) / 2)`,
            -- `tsWhiteGad w 0`, `tsWhiteGad w 3`
            refine hfrom3 (tsTreeNode ((2 ^ d + (n +
              w)) / 2)) (tsWhiteGad d n w 0) (tsWhiteGad d n w 3)
              (by simp only [tsTreeNode_eq, tsWhiteGad_eq]; omega)
                (by simp only [tsTreeNode_eq,
                  tsWhiteGad_eq]; omega) (by simp only [tsWhiteGad_eq]; omega)
              ⟨(tsTreeNode ((2 ^ d + (n + w)) / 2), tsLeafNode d (n + w)), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                left; left; left; left; refine ⟨(2 ^ d + (n + w)) / 2 - 1, by omega, ?_⟩
                simp only [tsLeafNode_eq]
                by_cases hp : (2 ^ d + (n + w)) % 2 = 0
                · left; simp [show (2 ^ d + (n + w)) / 2 - 1 + 1 =
                  (2 ^ d + (n + w)) / 2 by omega, show 2 * ((2 ^ d + (n + w)) / 2) =
                    2 ^ d + (n + w) by omega]
                · right; simp [show (2 ^ d + (n + w)) / 2 - 1 + 1 =
                  (2 ^ d + (n + w)) / 2 by omega, show 2 * ((2 ^ d + (n + w)) / 2) + 1 =
                    2 ^ d + (n + w) by omega], Or.inr ⟨rfl, rfl⟩⟩
              ⟨(tsLeafNode d (n + w), tsWhiteGad d n w 0), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                right; exact ⟨w, hw, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
              ⟨(tsLeafNode d (n + w), tsWhiteGad d n w 3), by
                simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                  List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
                right; exact ⟨w, hw, Or.inr (Or.inl rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
          · -- `a = tsGreyGad d n g t` (`g ≤ n`): 3 gadget neighbors!
            have hge : ∀ a' b', (a', b') ∈ ([(tsGreyTarget d n g, tsGreyGad d n g 0),
                (tsGreyGad d n g 0, tsGreyGad d n g 1), (tsGreyGad d n g 0,
                  tsGreyGad d n g 4),
                (tsGreyGad d n g 1, tsGreyGad d n g 2), (tsGreyGad d n g 1,
                  tsGreyGad d n g 3),
                (tsGreyGad d n g 4, tsGreyGad d n g 2), (tsGreyGad d n g 4,
                  tsGreyGad d n g 3),
                (tsGreyGad d n g 2, tsGreyGad d n g 3)] : List (ℕ × ℕ)) →
                (a', b') ∈ E'' := fun a' b' hmem => by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range]
              left; right; exact ⟨g, by omega, hmem⟩
            rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
              t = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · refine hfrom3 (tsGreyTarget d n g) (tsGreyGad d n g 1) (tsGreyGad d n g 4)
                (by simp only [tsGreyTarget_eq, tsGreyGad_eq, tsLeafNode_eq,
                  tsTreeNode_eq]; split_ifs <;> omega)
                (by simp only [tsGreyTarget_eq, tsGreyGad_eq, tsLeafNode_eq,
                  tsTreeNode_eq]; split_ifs <;> omega)
                (by simp only [tsGreyGad_eq]; omega)
                ⟨_, hge (tsGreyTarget d n g) (tsGreyGad d n g 0) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 0) (tsGreyGad d n g 1) (by simp), Or.inl ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 0) (tsGreyGad d n g 4) (by simp), Or.inl ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsGreyGad d n g 0) (tsGreyGad d n g 2) (tsGreyGad d n g 3)
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq]; omega)
                ⟨_, hge (tsGreyGad d n g 0) (tsGreyGad d n g 1) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 1) (tsGreyGad d n g 2) (by simp), Or.inl ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 1) (tsGreyGad d n g 3) (by simp), Or.inl ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsGreyGad d n g 1) (tsGreyGad d n g 4) (tsGreyGad d n g 3)
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq]; omega)
                ⟨_, hge (tsGreyGad d n g 1) (tsGreyGad d n g 2) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 4) (tsGreyGad d n g 2) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 2) (tsGreyGad d n g 3) (by simp), Or.inl ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsGreyGad d n g 1) (tsGreyGad d n g 4) (tsGreyGad d n g 2)
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq]; omega)
                ⟨_, hge (tsGreyGad d n g 1) (tsGreyGad d n g 3) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 4) (tsGreyGad d n g 3) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 2) (tsGreyGad d n g 3) (by simp), Or.inr ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsGreyGad d n g 0) (tsGreyGad d n g 2) (tsGreyGad d n g 3)
                (by simp only [tsGreyGad_eq]; omega) (by simp only [tsGreyGad_eq]; omega)
                  (by simp only [tsGreyGad_eq]; omega)
                ⟨_, hge (tsGreyGad d n g 0) (tsGreyGad d n g 4) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 4) (tsGreyGad d n g 2) (by simp), Or.inl ⟨rfl, rfl⟩⟩
                ⟨_, hge (tsGreyGad d n g 4) (tsGreyGad d n g 3) (by simp), Or.inl ⟨rfl, rfl⟩⟩
          · -- `a = tsWhiteGad d n w t`: 3 gadget neighbors!
            have hwe : ∀ a' b', (a', b') ∈ ([(tsLeafNode d (n + w), tsWhiteGad d n w 0),
                (tsLeafNode d (n + w), tsWhiteGad d n w 3),
                (tsWhiteGad d n w 0, tsWhiteGad d n w 1), (tsWhiteGad d n w 0,
                  tsWhiteGad d n w 2),
                (tsWhiteGad d n w 3, tsWhiteGad d n w 1), (tsWhiteGad d n w 3,
                  tsWhiteGad d n w 2),
                (tsWhiteGad d n w 1, tsWhiteGad d n w 2)] : List (ℕ × ℕ)) →
                  (a', b') ∈ E'' := fun a' b' hmem => by
              simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
                List.mem_range]
              right; exact ⟨w, hw, hmem⟩
            rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
            · refine hfrom3 (tsLeafNode d (n + w)) (tsWhiteGad d n w 1) (tsWhiteGad d n w 2)
                (by simp only [tsLeafNode_eq, tsTreeNode_eq, tsWhiteGad_eq]; omega)
                  (by simp only [tsLeafNode_eq, tsTreeNode_eq, tsWhiteGad_eq]; omega)
                    (by simp only [tsWhiteGad_eq]; omega)
                ⟨_, hwe (tsLeafNode d (n + w)) (tsWhiteGad d n w 0) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 0) (tsWhiteGad d n w 1) (by simp), Or.inl ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 0) (tsWhiteGad d n w 2) (by simp), Or.inl ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsWhiteGad d n w 0) (tsWhiteGad d n w 3) (tsWhiteGad d n w 2)
                (by simp only [tsWhiteGad_eq]; omega) (by simp only [tsWhiteGad_eq]; omega)
                  (by simp only [tsWhiteGad_eq]; omega)
                ⟨_, hwe (tsWhiteGad d n w 0) (tsWhiteGad d n w 1) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 3) (tsWhiteGad d n w 1) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 1) (tsWhiteGad d n w 2) (by simp), Or.inl ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsWhiteGad d n w 0) (tsWhiteGad d n w 3) (tsWhiteGad d n w 1)
                (by simp only [tsWhiteGad_eq]; omega) (by simp only [tsWhiteGad_eq]; omega)
                  (by simp only [tsWhiteGad_eq]; omega)
                ⟨_, hwe (tsWhiteGad d n w 0) (tsWhiteGad d n w 2) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 3) (tsWhiteGad d n w 2) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 1) (tsWhiteGad d n w 2) (by simp), Or.inr ⟨rfl, rfl⟩⟩
            · refine hfrom3 (tsLeafNode d (n + w)) (tsWhiteGad d n w 1) (tsWhiteGad d n w 2)
                (by simp only [tsLeafNode_eq, tsTreeNode_eq, tsWhiteGad_eq]; omega)
                  (by simp only [tsLeafNode_eq, tsTreeNode_eq, tsWhiteGad_eq]; omega)
                    (by simp only [tsWhiteGad_eq]; omega)
                ⟨_, hwe (tsLeafNode d (n + w)) (tsWhiteGad d n w 3) (by simp), Or.inr ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 3) (tsWhiteGad d n w 1) (by simp), Or.inl ⟨rfl, rfl⟩⟩
                ⟨_, hwe (tsWhiteGad d n w 3) (tsWhiteGad d n w 2) (by simp), Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨⟨e1, e2⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha_in_E''
        · refine ⟨(hE''_pot (e1, e2) he).1, fun hpd hpd1 => ?_⟩
          -- Wait: `e ∈ E''` and `ρ(e.1) = d` implies `ρ(e.2) ≤ d` (no `E''`-edge goes `d →
          -- d + 1`!)
          exfalso
          -- Only `E''`-edges touching `ρ = d + 1` are `(u_j, v_j)` and `(v_j, w_j)` (both
          -- endpoints `≥ d + 1`!)
          simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
            List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (((⟨k', hk, heq | heq⟩ | ⟨j, hj, heq | heq⟩) | ⟨j, hj,
            heq | heq | heq⟩) |
              ⟨g, hg, heq | heq | heq | heq | heq | heq | heq | heq⟩) |
              ⟨w, hw, heq | heq | heq | heq | heq | heq | heq⟩ <;>
            obtain ⟨he1, he2⟩ := Prod.mk.inj heq <;> rw [he1] at hpd <;> rw [he2] at hpd1
          -- Tree edges have `ρ(e.2) ≤ d`!
          · have hlt2 : tsTreeNode (2 * (k' + 1)) < 2 * 2 ^ d - 1 := by
              simp only [tsTreeNode_eq]; omega
            simp only [tsPotential_eq, hlt2, ↓reduceIte] at hpd1
            simp only [tsTreeNode_eq] at hpd1
            rw [Nat.sub_add_cancel (by omega)] at hpd1
            rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
              Nat.log2_eq_log_two] at hpd1
            have := Nat.log_lt_of_lt_pow (by omega : 2 * (k' + 1) ≠
              0) (by rw [Nat.pow_succ]; omega : 2 * (k' + 1) < 2 ^ (d + 1)); omega
          · have hlt2 : tsTreeNode (2 * (k' + 1) + 1) < 2 * 2 ^ d - 1 := by
              simp only [tsTreeNode_eq]; omega
            simp only [tsPotential_eq, hlt2, ↓reduceIte] at hpd1
            simp only [tsTreeNode_eq] at hpd1
            rw [Nat.sub_add_cancel (by omega)] at hpd1
            rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
              Nat.log2_eq_log_two] at hpd1
            have := Nat.log_lt_of_lt_pow (by omega : 2 * (k' + 1) + 1 ≠
              0) (by rw [Nat.pow_succ]; omega : 2 * (k' + 1) + 1 < 2 ^ (d + 1)); omega
          -- Clause edges & elem-clause edges have `ρ(e.1) ≥ d + 1`!
          all_goals
            dsimp only [n] at hpd hpd1
            first
            | (rw [tsPotential_clause d x.n j _ hj (by omega)] at hpd; split_ifs at hpd <;> omega)
            | (rw [tsPotential_greyGad d x.n g _ hg (by omega)] at hpd1;
               split_ifs at hpd1 <;> omega)
            | (rw [tsPotential_whiteGad d x.n w _ hpow_bds.1 hw (by omega)] at hpd1; omega)
        · refine ⟨(hE''_pot (e1, e2) he).2, fun hpd hpd1 => ?_⟩
          exfalso
          -- Symmetric: no `E''`-edge has `ρ(e.2) = d` and `ρ(e.1) = d + 1`!
          simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap,
            List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with (((⟨k', hk, heq | heq⟩ | ⟨j, hj, heq | heq⟩) | ⟨j, hj,
            heq | heq | heq⟩) |
              ⟨g, hg, heq | heq | heq | heq | heq | heq | heq | heq⟩) |
              ⟨w, hw, heq | heq | heq | heq | heq | heq | heq⟩ <;>
            obtain ⟨he1, he2⟩ := Prod.mk.inj heq <;> rw [he1] at hpd1 <;> rw [he2] at hpd
          · have hlt1 : tsTreeNode (k' + 1) < 2 * 2 ^ d - 1 := by simp only [tsTreeNode_eq]; omega
            simp only [tsPotential_eq, hlt1, ↓reduceIte] at hpd1
            simp only [tsTreeNode_eq] at hpd1
            rw [Nat.sub_add_cancel (by omega)] at hpd1
            rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
              Nat.log2_eq_log_two] at hpd1
            have := Nat.log_lt_of_lt_pow (by omega : k' + 1 ≠
              0) (by rw [Nat.pow_succ]; omega : k' + 1 < 2 ^ (d + 1)); omega
          · have hlt1 : tsTreeNode (k' + 1) < 2 * 2 ^ d - 1 := by simp only [tsTreeNode_eq]; omega
            simp only [tsPotential_eq, hlt1, ↓reduceIte] at hpd1
            simp only [tsTreeNode_eq] at hpd1
            rw [Nat.sub_add_cancel (by omega)] at hpd1
            rw [Nat.size_eq_bits_len, ths_size_eq_log2 (by omega),
              Nat.log2_eq_log_two] at hpd1
            have := Nat.log_lt_of_lt_pow (by omega : k' + 1 ≠
              0) (by rw [Nat.pow_succ]; omega : k' + 1 < 2 ^ (d + 1)); omega
          all_goals
            dsimp only [n] at hpd hpd1 hpow_bds
            first
            | (rw [tsPotential_clause d x.n j _ hj (by omega)] at hpd1;
               try rw [tsPotential_clause d x.n j _ hj (by omega)] at hpd;
               split_ifs at hpd1 hpd <;> omega)
            | (rw [tsPotential_greyGad d x.n g _ hg (by omega)] at hpd1;
               split_ifs at hpd1 <;> omega)
            | (simp only [tsGreyTarget_eq] at hpd1;
               by_cases hg0 : g = 0
               · simp [hg0, tsPotential_root d x.n (by omega)] at hpd1
               · by_cases hgn : g ≤ x.n
                 · simp [hg0, hgn, tsPotential_leaf d x.n (g - 1) (by omega) (by omega)] at hpd1
                 · simp [hg0, hgn, tsPotential_clause d x.n (g - x.n - 1) 0 (by omega)
                     (by omega)] at hpd1)
            | (try rw [tsPotential_leaf d x.n (x.n + w) (by omega) (by omega)] at hpd1;
               try rw [tsPotential_whiteGad d x.n w _ hpow_bds.1 hw (by omega)] at hpd1;
               omega)

/-- Backward soundness of `threeSwitchedReduction H`. -/
theorem threeSwitched_backward {H : PolyGraphFamily} {σ : WithTop ℕ} {Cμ : ℕ}
    {x : RXC3Instance} (hWF : x.IsWellFormed) (hn1024 : 1024 ≤ x.n)
    (hmem : threeSwitchedReduction H x ∈ RRP3Switched H σ Cμ) :
    x ∈ RXC3Scaled 1 1024 := by
  have hbool : (RXC3.wellFormedBool x && decide (1024 ≤ x.n)) = true := by
    simp [(RXC3.wellFormedBool_eq_true_iff x).mpr hWF, hn1024]
  set n := x.n
  set d := (n - 1).bits.length
  set reqN := tsNodeCount d n
  set GH := H.firstGraphGe reqN
  set nH := GH.vertices.length
  set E'' := tsEdgesDoublePrime x d
  set α : ℚ := (4 * n * d : ℚ)
  set μ : ℚ := 1 / (2 * (d : ℚ))
  set G := singleSwitchHybrid GH 3
  set κ : ℚ := μ * α * (E''.length : ℚ) + 3 * μ * (n : ℚ) * ((d : ℚ) + 3)
  have hred_eq : threeSwitchedReduction H x =
      ⟨G, μ, E''.map (fun e => ⟨e.1, e.2, α⟩) ++ (List.range (3 * n)).map (fun i => ⟨0,
        tsElemNode d i, 1⟩), κ⟩ := by
    simp only [threeSwitchedReduction_eq]
    rw [hbool]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, n, d, reqN, GH, E'', α, μ, G, κ]
  have hpow_bds : n ≤ 2 ^ d ∧ 2 ^ d < 2 * n := two_pow_clog2_bounds (by omega : 2 ≤ n)
  have hd10 : 10 ≤ d := by
    by_contra hlt; push Not at hlt
    have : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnH_ge : 6 * 2 ^ d + 28 * n + 4 ≤
      (H.firstGraphGe (tsNodeCount d n)).vertices.length := by
    have h := (H.firstIndexGe_spec reqN).1
    simp only [PolyGraphFamily.firstGraphGe_eq, H.vertices_eq, List.length_range]
    simpa [reqN, tsNodeCount_eq] using h
  obtain ⟨hE''_len, hE''_lt, hE''_pot⟩ := tsEdgesDoublePrime_props hWF hn1024
  revert hmem
  intro hmem
  rw [hred_eq] at hmem
  obtain ⟨⟨_, N, hN, φ, hφ, hcost⟩, _⟩ := hmem
  have hE''_dyn : ∀ e ∈ E'', G.HasDynamicLink N e.1 e.2 := by
    have := claim_3switched1 hWF hn1024 (hred_eq.symm ▸ hN) (hred_eq.symm ▸ hφ)
      (hred_eq.symm ▸ hcost)
    rw [hred_eq] at this
    exact this
  obtain ⟨hdeg3, hsat_elem, hstep_d1_d2⟩ := ts_deg3_and_sat hWF hn1024 hN hE''_dyn
  have hpot_step : ∀ a b, G.HasDynamicLink N a b →
      tsPotential d n b ≤ tsPotential d n a + 1 ∧
      (tsPotential d n a = d → tsPotential d n b = d + 1 → ∃ k < n, a = tsLeafNode d k) :=
    ts_pot_step hWF hn1024 hN hE''_dyn
  have hstat1_w : ∀ e ∈ G.staticLinks, e.weight = 1 := fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (ths_mem_of_mem_eraseDupsBy he); rfl
  have hsw1 : ∀ u v, (∃ w, G.HasStaticLink u v w) → (G.staticLinkWeight? u v).getD 0 = 1 := by
    rintro u v ⟨_, e, he, hab, rfl⟩
    simp only [HybridNetwork.staticLinkWeight?_eq]
    have hsome : (G.staticLinks.find? fun e =>
        (e.u == u && e.v == v) || (e.u == v && e.v == u)).isSome = true :=
      List.find?_isSome.mpr ⟨e, he, by rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv]⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
    rw [he', Option.map_some, hstat1_w e' (List.mem_of_find?_eq_some he')]; rfl
  have hpath_nn : ∀ cur b' q, FlowPath.IsValid G N cur b' q →
      0 ≤ FlowPath.weight G μ cur q := by
    intro cur b' q hq
    induction q generalizing cur with
    | nil => simp
    | cons y ys ih =>
      cases hy : y.isDynamic <;> simp only [FlowPath.isValid_cons,
        FlowPath.weight_cons, hy,
        Bool.false_eq_true, ↓reduceIte] at hq ⊢
      · rw [hsw1 cur y.next hq.1]; exact add_nonneg zero_le_one (ih y.next hq.2)
      · exact add_nonneg (by positivity) (ih y.next hq.2)
  -- Now deduce: EVERY root-demand `(0, tsElemNode d i)` is served by a purely dynamic walk of
  -- length `d + 3`!
  have hwalk_lb : ∀ cur v p, FlowPath.IsValid G N cur v p →
      (∀ s ∈ p, s.isDynamic = true) → tsPotential d n v ≤ tsPotential d n cur + p.length := by
    intro cur v p
    induction p generalizing cur with
    | nil => intro hw _; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
    | cons s rs ih =>
      intro hw hall
      have hs := hall s List.mem_cons_self
      simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
      have h1 := (hpot_step cur s.next hw.1).1
      have h2 := ih s.next hw.2 (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      simp only [List.length_cons]; omega
  -- Every root-demand has weight `≥ μ * (d + 3)` (and `≥ 1` if it uses a static link)!
  have hroot_lb : ∀ i < 3 * n,
      μ * ((d : ℚ) + 3) ≤ FlowPath.weight G μ 0 (φ 0 (tsElemNode d i)) ∧
      ((∃ s ∈ φ 0 (tsElemNode d i), s.isDynamic = false) →
        1 ≤ FlowPath.weight G μ 0 (φ 0 (tsElemNode d i))) := by
    intro i hi
    have hmem : (⟨0, tsElemNode d i, 1⟩ : Demand) ∈
        E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => ⟨0, tsElemNode d i, 1⟩) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hval := (hφ _ hmem).1
    have hstat1 : ∀ cur q, FlowPath.IsValid G N cur (tsElemNode d i) q →
        (∀ s ∈ q, s.isDynamic = true) ∨ 1 ≤ FlowPath.weight G μ cur q := by
      intro cur q hq
      induction q generalizing cur with
      | nil => left; intro _ h; cases h
      | cons s rs ih =>
        cases hs : s.isDynamic <;> simp only [FlowPath.isValid_cons,
          FlowPath.weight_cons, hs,
          Bool.false_eq_true, ↓reduceIte] at hq ⊢
        · right
          rw [hsw1 cur s.next hq.1]
          have hnn := hpath_nn s.next (tsElemNode d i) rs hq.2
          linarith
        · rcases ih s.next hq.2 with hall | hge
          · left; intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hs
            · exact hall z hz'
          · right
            have : (0 : ℚ) < μ := by positivity
            linarith
    have h1gt : μ * ((d : ℚ) + 3) < 1 := by
      dsimp [μ]
      have : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
      have : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd10
      rw [show 1 / (2 * (d : ℚ)) * ((d : ℚ) + 3) = ((d : ℚ) + 3) / (2 * (d : ℚ)) by ring,
        div_lt_one (by positivity)]
      linarith
    refine ⟨?_, fun ⟨s, hs, hsf⟩ => ?_⟩
    · rcases hstat1 _ _ hval with hall | hge
      · have hlen := hwalk_lb 0 (tsElemNode d i) _ hval hall
        rw [tsPotential_root d n (by omega), tsPotential_elem d n i hi, zero_add] at hlen
        have hwt : FlowPath.weight G μ 0 (φ 0 (tsElemNode d i)) =
          ((φ 0 (tsElemNode d i)).length : ℚ) * μ := by
          clear hval hlen
          generalize φ 0 (tsElemNode d i) = p at hall ⊢
          generalize (0 : ℕ) = cur
          induction p generalizing cur with
          | nil => simp
          | cons y ys ih =>
            have hy := hall y List.mem_cons_self
            simp only [FlowPath.weight_cons, hy, ↓reduceIte, List.length_cons,
              Nat.cast_add,
              Nat.cast_one]
            rw [ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y.next]; ring
        rw [hwt]
        have hlen_q : ((d : ℚ) + 3) ≤ ((φ 0 (tsElemNode d i)).length : ℚ) := by
          exact_mod_cast hlen
        have hμ_nn : (0 : ℚ) ≤ μ := by positivity
        calc μ * ((d : ℚ) + 3) = ((d : ℚ) + 3) * μ := mul_comm _ _
          _ ≤ ((φ 0 (tsElemNode d i)).length : ℚ) * μ := mul_le_mul_of_nonneg_right hlen_q hμ_nn
      · linarith
    · rcases hstat1 _ _ hval with hall | hge
      · exact absurd (hall s hs) (by rw [hsf]; decide)
      · exact hge
  -- Since `totalWorkloadCost ≤ κ = μ * α * |E''| + 3 * μ * n * (d + 3)` and `E''` cost `≥ μ *
  -- α * |E''|`,
  -- EVERY root-demand MUST have weight EXACTLY `μ * (d + 3)` (purely dynamic of length `d +
  -- 3`)!
  have hE''_lb : μ * α * (E''.length : ℚ) ≤
      ((E''.map fun e => (⟨e.1, e.2, α⟩ : Demand)).map fun dm =>
        dm.amount * FlowPath.weight G μ dm.u (φ dm.u dm.v)).sum := by
    have hsum_const : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℚ) (c : ℚ), (∀ e ∈ L, c ≤ f e) →
        (L.length : ℚ) * c ≤ (L.map f).sum := by
      intro L f c h
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := h a List.mem_cons_self; have :=
          ih fun e he => h e (List.mem_cons_of_mem _ he); linarith
    rw [List.map_map]
    have := hsum_const E'' (fun e => α * FlowPath.weight G μ e.1 (φ e.1 e.2))
      (μ * α) fun e he => by
      have hdm : (⟨e.1, e.2, α⟩ : Demand) ∈
          E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
            (List.range (3 * n)).map (fun i => ⟨0, tsElemNode d i, 1⟩) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hval := (hφ _ hdm).1
      have hne := (hE''_lt e he).2.2
      have hge : μ ≤ FlowPath.weight G μ e.1 (φ e.1 e.2) := by
        cases hp : φ e.1 e.2 with
        | nil => rw [hp] at hval; exact absurd hval hne
        | cons s0 rs =>
          rw [hp] at hval
          cases hs0 : s0.isDynamic <;> simp only [FlowPath.isValid_cons,
            FlowPath.weight_cons, hs0,
            Bool.false_eq_true, ↓reduceIte] at hval ⊢
          · rw [hsw1 e.1 s0.next hval.1]; have := hpath_nn s0.next e.2 rs hval.2
            have hμ1 : μ < 1 := by
              dsimp [μ]; have : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd10
              rw [div_lt_one (by positivity)]; linarith
            linarith
          · have := hpath_nn s0.next e.2 rs hval.2; linarith
      have hα_nn : (0 : ℚ) ≤ α := by positivity
      calc μ * α = α * μ := mul_comm _ _
        _ ≤ α * FlowPath.weight G μ e.1 (φ e.1 e.2) := mul_le_mul_of_nonneg_left hge hα_nn
    dsimp only [Function.comp_def] at *; linarith
  have hroot_exact : ∀ i < 3 * n,
      (∀ s ∈ φ 0 (tsElemNode d i), s.isDynamic = true) ∧
      (φ 0 (tsElemNode d i)).length = d + 3 := by
    intro i hi
    have hall_d : ∀ s ∈ φ 0 (tsElemNode d i), s.isDynamic = true := by
      intro s hs
      by_contra hne
      have hsd : s.isDynamic = false := Bool.eq_false_iff.mpr hne
      obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem (List.mem_range.mpr hi)
      have hsum_const : ∀ (L : List ℕ) (f : ℕ → ℚ) (c : ℚ), (∀ j ∈ L, c ≤ f j) →
          (L.length : ℚ) * c ≤ (L.map f).sum := by
        intro L f c h; induction L with | nil => simp | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
            Nat.cast_one]
          have := h a List.mem_cons_self; have :=
            ih fun j hj => h j (List.mem_cons_of_mem _ hj); linarith
      have hroot_sum : (3 * n - 1 : ℚ) * (μ * ((d : ℚ) + 3)) + 1 ≤
          (((List.range (3 * n)).map fun j => (⟨0, tsElemNode d j, 1⟩ : Demand)).map fun dm =>
            dm.amount * FlowPath.weight G μ dm.u (φ dm.u dm.v)).sum := by
        rw [List.map_map, hL_eq, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        dsimp only [Function.comp_def]; simp only [one_mul]
        have h1 :=
          hsum_const L1 (fun j => FlowPath.weight G μ 0 (φ 0 (tsElemNode d j))) _ fun j hj =>
          (hroot_lb j (List.mem_range.mp (hL_eq ▸ List.mem_append_left _ hj))).1
        have h2 :=
          hsum_const L2 (fun j => FlowPath.weight G μ 0 (φ 0 (tsElemNode d j))) _ fun j hj =>
          (hroot_lb j (List.mem_range.mp (hL_eq ▸
            List.mem_append_right _ (List.mem_cons_of_mem _ hj)))).1
        have h0 := (hroot_lb i hi).2 ⟨s, hs, hsd⟩
        have hlen : L1.length + L2.length + 1 = 3 * n := by
          have := congrArg List.length hL_eq; simp only [List.length_append, List.length_cons,
            List.length_range] at this; omega
        have hcast : (L1.length : ℚ) + (L2.length : ℚ) = 3 * (n : ℚ) - 1 := by
          have : (L1.length : ℚ) + (L2.length : ℚ) + 1 = 3 * (n : ℚ) := by exact_mod_cast hlen
          linarith
        have hmul : (L1.length : ℚ) * (μ * ((d : ℚ) + 3)) +
            (L2.length : ℚ) * (μ * ((d : ℚ) + 3)) =
            (3 * (n : ℚ) - 1) * (μ * ((d : ℚ) + 3)) := by
          rw [← add_mul, hcast]
        linarith only [h1, h2, h0, hmul]
      simp only [totalWorkloadCost_eq] at hcost
      rw [List.map_append, List.sum_append] at hcost
      have h1gt : μ * ((d : ℚ) + 3) < 1 := by
        dsimp [μ]; have : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd10
        rw [show 1 / (2 * (d : ℚ)) * ((d : ℚ) + 3) = ((d : ℚ) + 3) / (2 * (d : ℚ)) by ring,
          div_lt_one (by positivity)]; linarith
      have hκ_eq : κ = μ * α * (E''.length : ℚ) +
          ((3 * (n : ℚ) - 1) * (μ * ((d : ℚ) + 3)) + μ * ((d : ℚ) + 3)) := by
        dsimp [κ]; ring
      linarith only [hcost, hE''_lb, hroot_sum, h1gt, hκ_eq]
    refine ⟨hall_d, ?_⟩
    have hmem : (⟨0, tsElemNode d i, 1⟩ : Demand) ∈
        E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => ⟨0, tsElemNode d i, 1⟩) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hlen_ge := hwalk_lb 0 (tsElemNode d i) _ (hφ _ hmem).1 hall_d
    dsimp only at hlen_ge
    rw [tsPotential_root d n (by omega), tsPotential_elem d n i hi, zero_add] at hlen_ge
    by_contra hne_len
    have hlen_gt : d + 4 ≤ (φ 0 (tsElemNode d i)).length := by omega
    -- Same contradiction: extra `+ μ` exceeds `κ`!
    obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem (List.mem_range.mpr hi)
    have hsum_const : ∀ (L : List ℕ) (f : ℕ → ℚ) (c : ℚ), (∀ j ∈ L, c ≤ f j) →
        (L.length : ℚ) * c ≤ (L.map f).sum := by
      intro L f c h; induction L with | nil => simp | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := h a List.mem_cons_self; have :=
          ih fun j hj => h j (List.mem_cons_of_mem _ hj); linarith
    have h0 : μ * ((d : ℚ) + 4) ≤ FlowPath.weight G μ 0 (φ 0 (tsElemNode d i)) := by
      have hwt : FlowPath.weight G μ 0 (φ 0 (tsElemNode d i)) =
        ((φ 0 (tsElemNode d i)).length : ℚ) * μ := by
        clear hlen_ge hlen_gt
        generalize φ 0 (tsElemNode d i) = p at hall_d ⊢
        generalize (0 : ℕ) = cur
        induction p generalizing cur with
        | nil => simp
        | cons y ys ih =>
          have hy := hall_d y List.mem_cons_self
          simp only [FlowPath.weight_cons, hy, ↓reduceIte, List.length_cons,
            Nat.cast_add,
            Nat.cast_one]
          rw [ih (fun z hz => hall_d z (List.mem_cons_of_mem _ hz)) y.next]; ring
      rw [hwt]
      have hq : ((d : ℚ) + 4) ≤ ((φ 0 (tsElemNode d i)).length : ℚ) := by
        exact_mod_cast hlen_gt
      have hμ_nn : (0 : ℚ) ≤ μ := by positivity
      have hmul0 : μ * ((d : ℚ) + 4) ≤ ((φ 0 (tsElemNode d i)).length : ℚ) * μ := by
        rw [mul_comm μ]; exact mul_le_mul_of_nonneg_right hq hμ_nn
      linarith only [hmul0]
    have hroot_sum : (3 * (n : ℚ)) * (μ * ((d : ℚ) + 3)) + μ ≤
        (((List.range (3 * n)).map fun j => (⟨0, tsElemNode d j, 1⟩ : Demand)).map fun dm =>
          dm.amount * FlowPath.weight G μ dm.u (φ dm.u dm.v)).sum := by
      rw [List.map_map, hL_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      dsimp only [Function.comp_def]; simp only [one_mul]
      have h1 := hsum_const L1 (fun j => FlowPath.weight G μ 0 (φ 0 (tsElemNode d j))) _ fun j hj =>
        (hroot_lb j (List.mem_range.mp (hL_eq ▸ List.mem_append_left _ hj))).1
      have h2 := hsum_const L2 (fun j => FlowPath.weight G μ 0 (φ 0 (tsElemNode d j))) _ fun j hj =>
        (hroot_lb j (List.mem_range.mp (hL_eq ▸
          List.mem_append_right _ (List.mem_cons_of_mem _ hj)))).1
      have hlen : L1.length + L2.length + 1 = 3 * n := by
        have := congrArg List.length hL_eq; simp only [List.length_append, List.length_cons,
          List.length_range] at this; omega
      have hcast : (L1.length : ℚ) + (L2.length : ℚ) + 1 = 3 * (n : ℚ) := by
        exact_mod_cast hlen
      have hmul : (L1.length : ℚ) * (μ * ((d : ℚ) + 3)) +
          (L2.length : ℚ) * (μ * ((d : ℚ) + 3)) + μ * ((d : ℚ) + 4) =
          3 * (n : ℚ) * (μ * ((d : ℚ) + 3)) + μ := by
        have h12 : (L1.length : ℚ) + (L2.length : ℚ) = 3 * (n : ℚ) - 1 := by linarith only [hcast]
        calc (L1.length : ℚ) * (μ * ((d : ℚ) + 3)) + (L2.length : ℚ) * (μ * ((d : ℚ) + 3)) +
              μ * ((d : ℚ) + 4)
            = ((L1.length : ℚ) + (L2.length : ℚ)) * (μ * ((d : ℚ) + 3)) + μ * ((d : ℚ) + 4) := by
                ring
          _ = (3 * (n : ℚ) - 1) * (μ * ((d : ℚ) + 3)) + μ * ((d : ℚ) + 4) := by rw [h12]
          _ = 3 * (n : ℚ) * (μ * ((d : ℚ) + 3)) + μ := by ring
      linarith only [h1, h2, h0, hmul]
    simp only [totalWorkloadCost_eq] at hcost
    rw [List.map_append, List.sum_append] at hcost
    have hμ_pos : (0 : ℚ) < μ := by positivity
    have hκ_eq : κ = μ * α * (E''.length : ℚ) + 3 * (n : ℚ) * (μ * ((d : ℚ) + 3)) := by
      dsimp [κ]; ring
    linarith only [hcost, hE''_lb, hroot_sum, hμ_pos, hκ_eq]
  -- Extract the exact cover from the `d + 3`-step dynamic walks!
  have hex_cover_j : ∀ i < 3 * n, ∃ k < n, ∃ j < 3 * n,
      G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j 1) ∧
        i ∈ x.clauses.getD j [] := by
    intro i hi
    obtain ⟨hall_d, hlen_eq⟩ := hroot_exact i hi
    have hmem : (⟨0, tsElemNode d i, 1⟩ : Demand) ∈
        E''.map (fun e => (⟨e.1, e.2, α⟩ : Demand)) ++
          (List.range (3 * n)).map (fun i => ⟨0, tsElemNode d i, 1⟩) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    have hval := (hφ _ hmem).1
    -- Extract step `d`, `d + 1`, `d + 2` from the length-`(d + 3)` walk!
    set p := φ 0 (tsElemNode d i)
    have hstep_at : ∀ m, m < p.length →
        let prev := if m == 0 then 0 else (p.getD (m - 1) ⟨0, false⟩).next
        let cur := (p.getD m ⟨0, false⟩).next
        G.HasDynamicLink N prev cur := by
      clear hlen_eq
      have haux : ∀ (cur : ℕ) (w : List AugmentedStep),
          FlowPath.IsValid G N cur (tsElemNode d i) w → (∀ s ∈ w, s.isDynamic = true) →
          ∀ m < w.length, G.HasDynamicLink N (if m == 0 then cur else (w.getD (m -
            1) ⟨0, false⟩).next)
            (w.getD m ⟨0, false⟩).next := by
        intro cur w
        induction w generalizing cur with
        | nil => intro _ _ m hm; simp at hm
        | cons s rs ih =>
          intro hw hw_d m hm
          have hs := hw_d s List.mem_cons_self
          simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
          cases m with
          | zero => simpa using hw.1
          | succ m' =>
            have := ih s.next hw.2 (fun z hz =>
              hw_d z (List.mem_cons_of_mem _ hz)) m' (by simp at hm; omega)
            cases m' <;> simpa using this
      exact haux 0 p hval hall_d
    have hpot_at : ∀ m, m ≤ p.length →
        tsPotential d n (if m == 0 then 0 else (p.getD (m - 1) ⟨0, false⟩).next) = m := by
      intro m hm
      have hle1 : tsPotential d n (if m == 0 then 0 else (p.getD (m - 1) ⟨0, false⟩).next) ≤
        m := by
        have haux : ∀ (cur : ℕ) (w : List AugmentedStep),
            FlowPath.IsValid G N cur (tsElemNode d i) w → (∀ s ∈ w, s.isDynamic = true) →
            ∀ m ≤ w.length, tsPotential d n (if m == 0 then cur else (w.getD (m -
              1) ⟨0, false⟩).next) ≤
              tsPotential d n cur + m := by
          intro cur w
          induction w generalizing cur with
          | nil => intro _ _ m hm; simp only [List.length_nil,
            Nat.le_zero] at hm; subst hm; simp
          | cons s rs ih =>
            intro hw hw_d m hm
            have hs := hw_d s List.mem_cons_self
            simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
            cases m with
            | zero => simp
            | succ m' =>
              have h1 := (hpot_step cur s.next hw.1).1
              have h2 :=
                ih s.next hw.2 (fun z hz =>
                  hw_d z (List.mem_cons_of_mem _ hz)) m' (by simp at hm; omega)
              cases m' <;> simp at h2 ⊢ <;> omega
        have := haux 0 p hval hall_d m hm
        rw [tsPotential_root d n (by omega)] at this; omega
      have hle2 : tsPotential d n (tsElemNode d i) ≤
          tsPotential d n (if m == 0 then 0 else (p.getD (m - 1) ⟨0, false⟩).next) +
            (p.length - m) := by
        have haux : ∀ (cur : ℕ) (w : List AugmentedStep),
            FlowPath.IsValid G N cur (tsElemNode d i) w → (∀ s ∈ w, s.isDynamic = true) →
            ∀ m ≤ w.length, tsPotential d n (tsElemNode d i) ≤
              tsPotential d n (if m == 0 then cur else (w.getD (m - 1) ⟨0, false⟩).next) +
                (w.length - m) := by
          intro cur w
          induction w generalizing cur with
          | nil => intro hw _ m hm; simp only [List.length_nil,
            Nat.le_zero] at hm; subst hm; simp only [FlowPath.isValid_nil] at hw; subst hw; simp
          | cons s rs ih =>
            intro hw hw_d m hm
            have hs := hw_d s List.mem_cons_self
            simp only [FlowPath.isValid_cons, hs, ↓reduceIte] at hw
            cases m with
            | zero =>
              have := hwalk_lb cur _ (s :: rs) ⟨by simp [hs, hw.1], hw.2⟩ hw_d
              simpa using this
            | succ m' =>
              have := ih s.next hw.2 (fun z hz =>
                hw_d z (List.mem_cons_of_mem _ hz)) m' (by simp at hm; omega)
              cases m' <;> simp at this ⊢ <;> omega
        exact haux 0 p hval hall_d m hm
      rw [tsPotential_elem d n i hi, hlen_eq] at hle2; omega
    have hlast_eq : (p.getD (d + 2) ⟨0, false⟩).next = tsElemNode d i := by
      have haux : ∀ (cur : ℕ) (w : List AugmentedStep),
          FlowPath.IsValid G N cur (tsElemNode d i) w → w ≠ [] →
          (w.getD (w.length - 1) ⟨0, false⟩).next = tsElemNode d i := by
        intro cur w
        induction w generalizing cur with
        | nil => intro _ hne; exact absurd rfl hne
        | cons s rs ih =>
          intro hw _
          cases rs with
          | nil =>
            simp only [List.length_cons, List.length_nil, zero_add, tsub_self,
              List.getD_eq_getElem?_getD, Order.lt_one_iff, getElem?_pos,
              List.getElem_cons_zero, Option.getD_some]
            exact hw.2
          | cons s2 rs' =>
            have := ih s.next hw.2 (List.cons_ne_nil _ _)
            simpa using this
      have := haux 0 p hval (by intro hc; rw [hc] at hlen_eq; simp at hlen_eq)
      simpa [hlen_eq] using this
    set ad := (p.getD (d - 1) ⟨0, false⟩).next
    set ad1 := (p.getD d ⟨0, false⟩).next
    set ad2 := (p.getD (d + 1) ⟨0, false⟩).next
    have hpd : tsPotential d n ad = d := by
      simpa [ad, show (d == 0) = false by simp; omega] using hpot_at d (by omega)
    have hpd1 : tsPotential d n ad1 = d + 1 := by simpa [ad1] using hpot_at (d + 1) (by omega)
    have hpd2 : tsPotential d n ad2 = d + 2 := by simpa [ad2] using hpot_at (d + 2) (by omega)
    have hsd : G.HasDynamicLink N ad ad1 := by
      simpa [ad, ad1, show (d == 0) = false by simp; omega] using hstep_at d (by omega)
    have hsd1 : G.HasDynamicLink N ad1 ad2 := by
      simpa [ad1, ad2] using hstep_at (d + 1) (by omega)
    have hsd2 : G.HasDynamicLink N ad2 (tsElemNode d i) := by
      rw [← hlast_eq]; simpa [ad2] using hstep_at (d + 2) (by omega)
    obtain ⟨k, hk, had_eq⟩ := (hpot_step ad ad1 hsd).2 hpd hpd1
    obtain ⟨j, hj, had1_eq, had2_eq⟩ := hstep_d1_d2 ad1 ad2 hpd1 hpd2 hsd1
    obtain ⟨j', hj', hij', had2_eq'⟩ := hsat_elem i hi ad2 (by
      rcases hsd2 with ⟨q, hq, h1 | h2⟩
      · exact ⟨q, hq, Or.inr h1⟩
      · exact ⟨q, hq, Or.inl h2⟩)
    have hjj' : j = j' := by
      rcases had2_eq with h1 | h1 <;> rcases had2_eq' with h2 | h2 <;>
        rw [h1] at h2 <;> simp only [tsClauseNode_eq] at h2 <;> omega
    subst hjj'
    exact ⟨k, hk, j, hj, had_eq ▸ had1_eq ▸ hsd, hij'⟩
  -- Build exact cover `D` from the clauses `j` linked to some `l_k` (`k < n`)!
  classical
  let J : Finset ℕ := (Finset.range (3 * n)).filter fun j =>
    ∃ k < n, G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j 1)
  -- Each `k < n` links to AT MOST ONE `v_j` (since `l_k` already has 2 links in `E''` and
  -- `Δ_S = 3`!)
  have hJ_card_le : J.card ≤ n := by
    have hex_k : ∀ j ∈ J, ∃ k < n,
      G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j 1) :=
      fun j hj => (Finset.mem_filter.mp hj).2
    choose kOf hkOf using hex_k
    refine (Finset.card_le_card_of_injOn (t := Finset.range n)
      (fun j => if h : j ∈ J then kOf j h else 0)
      (fun j hj => by
        have hj' : j ∈ J := Finset.mem_coe.mp hj
        simp only [hj', ↓reduceDIte]
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hkOf j hj').1))
      (fun j1 hj1 j2 hj2 hkeq => ?_)).trans_eq (Finset.card_range n)
    have hj1' : j1 ∈ J := Finset.mem_coe.mp hj1
    have hj2' : j2 ∈ J := Finset.mem_coe.mp hj2
    simp only [hj1', hj2', ↓reduceDIte] at hkeq
    by_contra hne
    set k := kOf j1 hj1
    have hklt : k < n := (hkOf j1 hj1).1
    have hdl1 : G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j1 1) := (hkOf j1 hj1).2
    have hdl2 : G.HasDynamicLink N (tsLeafNode d k) (tsClauseNode d n j2 1) :=
      hkeq ▸ (hkOf j2 hj2).2
    have hpar : G.HasDynamicLink N (tsLeafNode d k) (tsTreeNode ((2 ^ d + k) / 2)) := by
      have := hE''_dyn (tsTreeNode ((2 ^ d + k) / 2), tsLeafNode d k) (by
        simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; left; left; left; refine ⟨(2 ^ d + k) / 2 - 1, by omega, ?_⟩
        simp only [tsLeafNode_eq]
        by_cases hp : (2 ^ d + k) % 2 = 0
        · left; simp [show (2 ^ d + k) / 2 - 1 + 1 =
          (2 ^ d + k) / 2 by omega, show 2 * ((2 ^ d + k) / 2) = 2 ^ d + k by omega]
        · right; simp [show (2 ^ d + k) / 2 - 1 + 1 =
          (2 ^ d + k) / 2 by omega, show 2 * ((2 ^ d + k) / 2) + 1 = 2 ^ d + k by omega])
      obtain ⟨q, hq, h1 | h2⟩ := this
      · exact ⟨q, hq, Or.inr h1⟩
      · exact ⟨q, hq, Or.inl h2⟩
    have hgad : G.HasDynamicLink N (tsLeafNode d k) (tsGreyGad d n (k + 1) 0) :=
      hE''_dyn (tsLeafNode d k, tsGreyGad d n (k + 1) 0) (by
        simp only [E'', tsEdgesDoublePrime_eq, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false]
        left; right; exact ⟨k + 1, by omega, Or.inl (Prod.ext (by
          dsimp only [n]; simp only [tsGreyTarget_eq]; simp [show k + 1 ≤ x.n by omega]) rfl)⟩)
    have hj1_lt : j1 < 3 * n := Finset.mem_range.mp (Finset.mem_filter.mp hj1').1
    have hj2_lt : j2 < 3 * n := Finset.mem_range.mp (Finset.mem_filter.mp hj2').1
    exact hdeg3 (tsLeafNode d k)
      (by simp only [tsLeafNode_eq, tsTreeNode_eq]; dsimp only [n, d] at hnH_ge hpow_bds ⊢; omega)
      (tsTreeNode ((2 ^ d + k) / 2)) (tsGreyGad d n (k + 1) 0)
      (tsClauseNode d n j1 1) (tsClauseNode d n j2 1)
      (by simp only [tsTreeNode_eq, tsGreyGad_eq]; omega)
      (by simp only [tsTreeNode_eq, tsClauseNode_eq]; omega)
      (by simp only [tsTreeNode_eq, tsClauseNode_eq]; omega)
      (by simp only [tsGreyGad_eq, tsClauseNode_eq]; omega)
      (by simp only [tsGreyGad_eq, tsClauseNode_eq]; omega)
      (by simp only [tsClauseNode_eq]; omega) hpar hgad hdl1 hdl2
  let D : Finset (List ℕ) := J.image fun j => x.clauses.getD j []
  have hD_card_le : D.card ≤ n := (Finset.card_image_le).trans hJ_card_le
  -- Every `i < 3 * n` belongs to at least one clause of `D`!
  have hD_covers : ∀ i < 3 * n, 1 ≤ (D.filter (i ∈ ·)).card := fun i hi => by
    obtain ⟨k, hk, j, hj, hdl, hij⟩ := hex_cover_j i hi
    refine Finset.card_pos.mpr ⟨x.clauses.getD j [], Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, k, hk,
        hdl⟩), hij⟩⟩
  -- Double counting: `3 * n ≤ ∑ i < 3n, |(D.filter (i ∈ ·))| = 3 * D.card ≤ 3 * n`!
  have hD_exact : ∀ i < 3 * n, (D.filter (i ∈ ·)).card = 1 := by
    have hsum_ge : 3 * n ≤ ∑ i ∈ Finset.range (3 * n), (D.filter (i ∈ ·)).card :=
      calc 3 * n = ∑ _ ∈ Finset.range (3 * n), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => hD_covers i (Finset.mem_range.mp hi)
    have hsum_eq : ∑ i ∈ Finset.range (3 * n), (D.filter (i ∈ ·)).card = 3 * D.card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have h1 : ∀ c ∈ D, ∑ i ∈ Finset.range (3 * n), (if i ∈ c then 1 else 0) = 3 := by
        intro c hc
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hcl := hWF.2.2.2.1 (x.clauses.getD j [])
          (ths_getD_mem_of_lt (d := []) (by rw [hWF.2.1]; exact hjlt))
        rw [← Finset.card_filter]
        have hset : (Finset.range (3 * n)).filter (· ∈ x.clauses.getD j []) =
          (x.clauses.getD j []).toFinset := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
          exact ⟨fun h => h.2, fun h => ⟨hcl.2.2 u h, h⟩⟩
        rw [hset, List.toFinset_card_of_nodup hcl.2.1, hcl.1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
    intro i hi
    by_contra hne
    have hge2 : 2 ≤ (D.filter (i ∈ ·)).card := by have := hD_covers i hi; omega
    have hrest : 3 * n - 1 ≤ ∑ j ∈ (Finset.range (3 * n)).erase i, (D.filter (j ∈ ·)).card :=
      calc 3 * n - 1 = ∑ _ ∈ (Finset.range (3 * n)).erase i, 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hi),
              Finset.card_range, smul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun j hj =>
            hD_covers j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)] at hsum_eq
    omega
  refine ⟨⟨hWF, D, fun c hc => ?_, hD_exact⟩, one_dvd _, hn1024⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  exact ths_getD_mem_of_lt (by rw [hWF.2.1]; exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

end Papers.arxiv_2401_13359
