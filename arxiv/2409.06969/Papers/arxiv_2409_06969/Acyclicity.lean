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

public import Papers.arxiv_2409_06969.CycleAccess

/-!
# Acyclicity of Connected Strongly Deterministic Soliton Graphs

This module proves that every connected strongly deterministic soliton graph is a tree
(`isTree_of_connected_stronglyDeterministic`), which is the hard direction of Theorem 5 and also
immediately yields Proposition 2 (`main.tex:656-681, 734-741`).

The proof minimizes the number of cycle corners over all simple cycles across single-soliton
reachable states `states G B₁`: `k = 0` and `k = 1` yield an alternating lasso directly, while
`k ≥ 2` admits a single-soliton burst flipping the alternating arc between two consecutive corners
and strictly decreasing the corner count.

## Main results

- `Papers.arxiv_2409_06969.isTree_of_connected_stronglyDeterministic`: every connected strongly
  deterministic soliton graph has a tree as its underlying graph.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Shortcut Cycle Lemma and Corner Minimization -/

/-- Forward-arc shortcut cycle: given a cycle `C` with corner `0`, an index `0 < q < C.verts.length`
that is either a corner or has `weight C[q - 1] C[q] = 2`, and a simple alternating path `P` ending
at `C[0]` via a weight-`2` edge whose last earlier intersection with `C` is `P[m] = C[q]`, there is
a simple cycle `C'` in `H` with strictly fewer corners than `C`. -/
private theorem exists_shortcutCycle {N : Type*} {H : WeightedGraph N}
    (C : SimpleCycle H) (h0 : C.isCorner 0 (by have := C.length_ge_three; omega))
    {q : ℕ} (hq0 : 0 < q) (hqL : q < C.verts.length)
    (hq_ok : C.isCorner q hqL ∨
      H.weight (C.verts[q - 1]'(by omega)) (C.verts[q]'hqL) = 2)
    {P : List N} (hP : IsAltSimplePath H P)
    (hPend : P[P.length - 1]'(by have := hP.length_ge_two; omega) =
      C.verts[0]'(by have := C.length_ge_three; omega))
    (hPw2 : H.weight (P[P.length - 2]'(by have := hP.length_ge_two; omega))
        (C.verts[0]'(by have := C.length_ge_three; omega)) = 2)
    {m : ℕ} (hm : m < P.length - 1)
    (hPm : P[m]'(by omega) = C.verts[q]'hqL)
    (hmax : ∀ i (hi : i < P.length - 1), m < i → P[i]'(by omega) ∉ C.verts) :
    ∃ C' : SimpleCycle H, C'.cornerCount < C.cornerCount := by
  have hL := C.length_ge_three
  have hPlen := hP.length_ge_two
  set s := P.length - 1 - m -- `≥ 1`; `S = P.drop m` has length `s + 1`
  have hs1 : 1 ≤ s := by omega
  -- If `s = 1` (chord case), `C[q] = P[P.length - 2]` has weight 2 to `C[0]`, so `q ≥ 2`.
  have hqs_ge3 : 3 ≤ q + s := by
    by_cases hs2 : 2 ≤ s
    · omega
    · have hs_eq : s = 1 := by omega
      have hm_eq : m = P.length - 2 := by omega
      have hq_ne1 : q ≠ 1 := by
        intro hq1
        have hw1 : H.weight (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) = 1 := by
          have := ((SimpleCycle.isCorner_iff C _).mp h0).2
          simp only [SimpleCycle.nextIdx_eq, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < C.verts.length)] at this
          exact this
        have hw2 : H.weight (C.verts[1]'(by omega)) (C.verts[0]'(by omega)) = 2 := by
          have heq : P[P.length - 2]'(by omega) = C.verts[1]'(by omega) := by
            simpa only [hm_eq, hq1] using hPm
          rw [← heq]; exact hPw2
        rw [H.weight_symm] at hw2; omega
      omega
  let aPart : List N := (List.finRange q).map fun i ↦ C.verts[i.val]'(by omega)
  let sPart : List N := (List.finRange s).map fun i ↦ P[m + i.val]'(by omega)
  have haLen : aPart.length = q := by simp [aPart]
  have hsLen : sPart.length = s := by simp [sPart]
  have haGet : ∀ t (ht : t < q), aPart[t]'(by rw [haLen]; exact ht) = C.verts[t]'(by omega) := by
    intro t ht; simp [aPart]
  have hsGet : ∀ t (ht : t < s), sPart[t]'(by rw [hsLen]; exact ht) = P[m + t]'(by omega) := by
    intro t ht; simp [sPart]
  let vs := aPart ++ sPart
  have hvsLen : vs.length = q + s := by simp [vs, haLen, hsLen]
  have hvsGet_lt : ∀ t (ht : t < q),
      vs[t]'(by rw [hvsLen]; omega) = C.verts[t]'(by omega) := by
    intro t ht
    rw [List.getElem_append_left (by rw [haLen]; exact ht), haGet t ht]
  have hvsGet_ge : ∀ t (ht1 : q ≤ t) (ht2 : t < q + s),
      vs[t]'(by rw [hvsLen]; exact ht2) = P[m + (t - q)]'(by omega) := by
    intro t ht1 ht2
    rw [List.getElem_append_right (by rw [haLen]; exact ht1)]
    have hidx : t - aPart.length = t - q := by rw [haLen]
    simp only [hidx, hsGet (t - q) (by omega)]
  have hvsNodup : vs.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on (List.nodup_finRange q)]
      intro a _ b _ hab; ext; exact C.inj (by omega) (by omega) hab
    · rw [List.nodup_map_iff_inj_on (List.nodup_finRange s)]
      intro a _ b _ hab
      have := (List.Nodup.getElem_inj_iff hP.nodup).mp hab
      ext; omega
    · intro x hx y hy hxy
      rw [List.mem_iff_getElem] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      rw [haLen] at ha; rw [hsLen] at hb
      rw [haGet a ha, hsGet b hb] at hxy
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Nat.add_zero] at hxy
        rw [hPm] at hxy
        have := C.inj (by omega) hqL hxy
        omega
      · exact hmax (m + b) (by omega) (by omega) (hxy ▸ List.getElem_mem (by omega))
  let C' : SimpleCycle H := {
    verts := vs
    length_ge_three := by rw [hvsLen]; exact hqs_ge3
    nodup := hvsNodup
    adj := fun t ht ↦ by
      simp only [hvsLen] at ht ⊢
      by_cases h1 : t + 1 < q
      · have hmod : (t + 1) % (q + s) = t + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hvsGet_lt t (by omega), hmod, hvsGet_lt (t + 1) h1]
        have h := C.adj t (by omega)
        simpa [Nat.mod_eq_of_lt (by omega : t + 1 < C.verts.length)] using h
      · by_cases h2 : t + 1 = q
        · have hmod : (t + 1) % (q + s) = q := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hvsGet_lt t (by omega), hmod, hvsGet_ge q le_rfl (by omega), Nat.sub_self,
            Nat.add_zero, hPm]
          have h := C.adj t (by omega)
          simpa [h2, Nat.mod_eq_of_lt hqL] using h
        · by_cases h3 : t + 1 < q + s
          · have hmod : (t + 1) % (q + s) = t + 1 := Nat.mod_eq_of_lt h3
            simp only [hvsGet_ge t (by omega) ht, hmod, hvsGet_ge (t + 1) (by omega) h3]
            have hidx : m + (t + 1 - q) = m + (t - q) + 1 := by omega
            simp only [hidx]
            exact hP.adj (m + (t - q)) (by omega)
          · have ht_last : t = q + s - 1 := by omega
            have hmod : (t + 1) % (q + s) = 0 := by
              rw [show t + 1 = q + s by omega, Nat.mod_self]
            simp only [hvsGet_ge t (by omega) ht, hmod, hvsGet_lt 0 hq0]
            have hidx : m + (t - q) = P.length - 2 := by omega
            have h := hP.adj (P.length - 2) (by omega)
            simp only [hidx, ← hPend]
            simpa only [show P.length - 2 + 1 = P.length - 1 by omega] using h
  }
  refine ⟨C', ?_⟩
  have hC'len : C'.verts.length = q + s := hvsLen
  have hnot0 : ¬ C'.isCorner 0 (by rw [hC'len]; omega) := by
    intro hc0
    have hp0 := ((SimpleCycle.isCorner_iff C' _).mp hc0).1
    have hprev0 : C'.prevIdx 0 = q + s - 1 := by
      rw [C'.prevIdx_zero, hC'len]
    simp only [hprev0] at hp0
    change H.weight (vs[q + s - 1]'(by rw [hvsLen]; omega))
      (vs[0]'(by rw [hvsLen]; omega)) = 1 at hp0
    rw [hvsGet_ge (q + s - 1) (by omega) (by omega), hvsGet_lt 0 hq0] at hp0
    have hidx : m + (q + s - 1 - q) = P.length - 2 := by omega
    simp only [hidx] at hp0
    omega
  have hcorner_sub : ∀ (t : Fin C'.verts.length), t ∈ C'.corners →
      ∃ htq : t.val ≤ q, 0 < t.val ∧ C.isCorner t.val (by omega) := by
    intro ⟨t, ht⟩ hmem
    rw [SimpleCycle.mem_corners_iff] at hmem
    have ht' : t < q + s := hC'len ▸ ht
    by_cases ht0 : t = 0
    · subst ht0; exact absurd hmem hnot0
    · by_cases htq : t < q
      · refine ⟨le_of_lt htq, Nat.pos_of_ne_zero ht0, ?_⟩
        have hp_eq : C'.prevIdx t = t - 1 := C'.prevIdx_eq_sub_one (by omega) ht
        have hn_eq : C'.nextIdx t = t + 1 := by
          rw [SimpleCycle.nextIdx_eq, hC'len]; exact Nat.mod_eq_of_lt (by omega)
        have hCp : C.prevIdx t = t - 1 := C.prevIdx_eq_sub_one (by omega) (by omega)
        have hCn : C.nextIdx t = t + 1 := by
          rw [SimpleCycle.nextIdx_eq]; exact Nat.mod_eq_of_lt (by omega)
        rcases (SimpleCycle.isCorner_iff C' ht).mp hmem with ⟨hw1, hw2⟩
        simp only [hp_eq, hn_eq] at hw1 hw2
        change H.weight (vs[t - 1]'(by rw [hvsLen]; omega))
          (vs[t]'(by rw [hvsLen]; omega)) = 1 at hw1
        change H.weight (vs[t]'(by rw [hvsLen]; omega))
          (vs[t + 1]'(by rw [hvsLen]; omega)) = 1 at hw2
        rw [hvsGet_lt (t - 1) (by omega), hvsGet_lt t htq] at hw1
        rw [hvsGet_lt t htq] at hw2
        have hnxt_v : vs[t + 1]'(by rw [hvsLen]; omega) = C.verts[t + 1]'(by omega) := by
          by_cases ht1q : t + 1 < q
          · exact hvsGet_lt (t + 1) ht1q
          · have ht1eq : t + 1 = q := by omega
            rw [hvsGet_ge (t + 1) (by omega) (by omega)]
            simp only [ht1eq, Nat.sub_self, Nat.add_zero, hPm]
        rw [hnxt_v] at hw2
        rw [SimpleCycle.isCorner_iff]
        simp only [hCp, hCn]
        exact ⟨hw1, hw2⟩
      · by_cases hteq : t = q
        · subst t
          refine ⟨le_rfl, hq0, ?_⟩
          rcases hq_ok with hqC | hqw2
          · exact hqC
          · exfalso
            have hp_eq : C'.prevIdx q = q - 1 := C'.prevIdx_eq_sub_one hq0 ht
            have hw1 := ((SimpleCycle.isCorner_iff C' ht).mp hmem).1
            simp only [hp_eq] at hw1
            change H.weight (vs[q - 1]'(by rw [hvsLen]; omega))
              (vs[q]'(by rw [hvsLen]; omega)) = 1 at hw1
            rw [hvsGet_lt (q - 1) (by omega), hvsGet_ge q le_rfl (by omega)] at hw1
            simp only [Nat.sub_self, Nat.add_zero, hPm] at hw1
            omega
        · exfalso
          -- `q < t < q + s`: internal vertex of `S = P.drop m`, where `P` alternates!
          have hp_eq : C'.prevIdx t = t - 1 := C'.prevIdx_eq_sub_one (by omega) ht
          rcases (SimpleCycle.isCorner_iff C' ht).mp hmem with ⟨hw1, hw2⟩
          simp only [hp_eq] at hw1
          change H.weight (vs[t - 1]'(by rw [hvsLen]; omega))
            (vs[t]'(by rw [hvsLen]; omega)) = 1 at hw1
          rw [hvsGet_ge (t - 1) (by omega) (by omega), hvsGet_ge t (by omega) ht'] at hw1
          set idx := m + (t - 1 - q)
          have hidx_t : m + (t - q) = idx + 1 := by omega
          simp only [hidx_t] at hw1
          have hnxt_w : H.weight (P[idx + 1]'(by omega)) (P[idx + 2]'(by omega)) = 1 := by
            by_cases hlast : t + 1 = q + s
            · have hn0 : C'.nextIdx t = 0 := by
                rw [SimpleCycle.nextIdx_eq]; rw [hC'len, hlast, Nat.mod_self]
              simp only [hn0] at hw2
              change H.weight (vs[t]'(by rw [hvsLen]; omega))
                (vs[0]'(by rw [hvsLen]; omega)) = 1 at hw2
              rw [hvsGet_ge t (by omega) ht', hvsGet_lt 0 hq0, ← hPend] at hw2
              have hidx2 : idx + 2 = P.length - 1 := by omega
              simpa only [hidx_t, hidx2] using hw2
            · have hn1 : C'.nextIdx t = t + 1 := by
                rw [SimpleCycle.nextIdx_eq]; rw [hC'len]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hn1] at hw2
              change H.weight (vs[t]'(by rw [hvsLen]; omega))
                (vs[t + 1]'(by rw [hvsLen]; omega)) = 1 at hw2
              rw [hvsGet_ge t (by omega) ht', hvsGet_ge (t + 1) (by omega) (by omega)] at hw2
              have hidx2 : m + (t + 1 - q) = idx + 2 := by omega
              simpa only [hidx_t, hidx2] using hw2
          have hidx_lt : idx + 2 < P.length := by dsimp only [idx, s]; omega
          have halt := hP.alt idx hidx_lt
          exact halt (hw1.trans hnxt_w.symm)
  -- Map `C'.corners` injectively into `C.corners.erase ⟨0, _⟩`.
  have hle_erase : C'.corners.card ≤ (C.corners.erase ⟨0, by omega⟩).card := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ if h : t.val < C.verts.length then ⟨t.val, h⟩ else ⟨0, by omega⟩)
      (fun t ht ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · obtain ⟨htq, ht0, htc⟩ := hcorner_sub t ht
      have hlt : t.val < C.verts.length := by omega
      simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase, SimpleCycle.mem_corners_iff]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, htc⟩
    · obtain ⟨haq, _, _⟩ := hcorner_sub a ha
      obtain ⟨hbq, _, _⟩ := hcorner_sub b hb
      have hlt_a : a.val < C.verts.length := by omega
      have hlt_b : b.val < C.verts.length := by omega
      simp only [hlt_a, hlt_b, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (fun x : Fin C.verts.length ↦ x.val) hab)
  have h0_mem : (⟨0, by omega⟩ : Fin C.verts.length) ∈ C.corners := by
    rw [SimpleCycle.mem_corners_iff]; exact h0
  have hcard_erase := Finset.card_erase_of_mem h0_mem
  have hpos_card : 0 < C.corners.card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, h0_mem⟩
  rw [SimpleCycle.cornerCount_eq, SimpleCycle.cornerCount_eq]
  omega

/-- Unified Shortcut Lemma: if `C` minimizes `cornerCount` among all simple cycles in `H`, and
`P` is a simple alternating path ending at a corner `C.verts[j₀]` via its weight-`2` edge, then
`P` meets `C.verts` only at its last vertex `C.verts[j₀]`. -/
private theorem path_avoids_cycle_of_min_corners {N : Type*} {H : WeightedGraph N}
    (hH : H.IsSolitonGraph) (C : SimpleCycle H)
    (hmin : ∀ C' : SimpleCycle H, C.cornerCount ≤ C'.cornerCount)
    {j₀ : ℕ} (hj₀ : j₀ < C.verts.length) (hcor : C.isCorner j₀ hj₀)
    {P : List N} (hP : IsAltSimplePath H P)
    (hPend : P[P.length - 1]'(by have := hP.length_ge_two; omega) = C.verts[j₀]'hj₀)
    (hPw2 : H.weight (P[P.length - 2]'(by have := hP.length_ge_two; omega))
        (C.verts[j₀]'hj₀) = 2) :
    ∀ i (hi : i < P.length - 1), P[i]'(by omega) ∉ C.verts := by
  have hL := C.length_ge_three
  have hPlen := hP.length_ge_two
  by_contra hnot
  push Not at hnot
  -- Rotate `C` so that `j₀` becomes index `0`.
  let C₁ := C.rotate j₀
  have hC₁len : C₁.verts.length = C.verts.length := C.rotate_length j₀
  have hC₁0 : C₁.verts[0]'(by rw [hC₁len]; omega) = C.verts[j₀]'hj₀ := by
    rw [C.rotate_getElem]; exact C.getElem_eq _ _ (by rw [Nat.add_zero, Nat.mod_eq_of_lt hj₀])
  have hC₁cor0 : C₁.isCorner 0 (by rw [hC₁len]; omega) := by
    rw [C.rotate_isCorner_iff]
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hj₀] using hcor
  have hC₁cnt : C₁.cornerCount = C.cornerCount := C.rotate_cornerCount j₀
  -- Pick the LARGEST `m < P.length - 1` with `P[m] ∈ C₁.verts`.
  have hex : ∃ m, ∃ _ : m < P.length - 1, P[m]'(by omega) ∈ C₁.verts := by
    rcases hnot with ⟨i, hi, hmem⟩
    exact ⟨i, hi, (C.mem_rotate_verts_iff j₀ _).mpr hmem⟩
  -- Find maximum `m` via `Finset.max'`.
  classical
  let S := (Finset.range (P.length - 1)).filter fun i ↦
    if h : i < P.length then P[i]'h ∈ C₁.verts else False
  have hSne : S.Nonempty := by
    rcases hex with ⟨i, hi, hmem⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩⟩
    simp [show i < P.length by omega, hmem]
  set m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hm_lt : m < P.length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_in : P[m]'(by omega) ∈ C₁.verts := by
    have h := (Finset.mem_filter.mp hm_mem).2
    simpa [show m < P.length by omega] using h
  have hmax : ∀ i (hi : i < P.length - 1), m < i → P[i]'(by omega) ∉ C₁.verts := by
    intro i hi hmi hmem
    have hiS : i ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi, by simp [show i < P.length by omega, hmem]⟩
    have := Finset.le_max' S i hiS
    omega
  rw [List.mem_iff_getElem] at hm_in
  rcases hm_in with ⟨q, hqL, hPm⟩
  have hq0 : 0 < q := by
    by_contra h0
    have hq_eq : q = 0 := by omega
    subst hq_eq
    have heq : P[m]'(by omega) = P[P.length - 1]'(by omega) := by
      rw [← hPm, hC₁0, hPend]
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp heq
    omega
  -- Choose orientation `C₁` or `C₁.reverse` so that `q` is either a corner or its preceding cycle
  -- edge has weight `2`.
  by_cases hq_ok : C₁.isCorner q hqL ∨
      H.weight (C₁.verts[q - 1]'(by omega)) (C₁.verts[q]'hqL) = 2
  · obtain ⟨C', hlt⟩ := exists_shortcutCycle C₁ hC₁cor0 hq0 hqL hq_ok hP
      (hPend.trans hC₁0.symm) (hC₁0.symm ▸ hPw2) hm_lt hPm.symm hmax
    have := hmin C'
    omega
  · push Not at hq_ok
    -- Since `q` is not a corner and `(C₁[q-1], C₁[q])` has weight `≠ 2`, `(C₁[q], C₁[(q+1)%L])`
    -- has weight `2`!
    have hne := C₁.weight_ne_of_not_isCorner hH hqL hq_ok.1
    simp only [C₁.prevIdx_eq_sub_one hq0 hqL] at hne
    have hbin1 : H.weight (C₁.verts[q - 1]'(by omega)) (C₁.verts[q]'hqL) = 1 ∨
        H.weight (C₁.verts[q - 1]'(by omega)) (C₁.verts[q]'hqL) = 2 := by
      have hadj : H.graph.Adj (C₁.verts[q - 1]'(by omega)) (C₁.verts[q]'hqL) := by
        have h := C₁.adj (q - 1) (by omega)
        have hmod : (q - 1 + 1) % C₁.verts.length = q := by
          rw [show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt hqL]
        simpa only [hmod] using h
      exact (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _ hadj
    have hbin2 : H.weight (C₁.verts[q]'hqL) (C₁.verts[C₁.nextIdx q]'(C₁.nextIdx_lt q)) = 1 ∨
        H.weight (C₁.verts[q]'hqL) (C₁.verts[C₁.nextIdx q]'(C₁.nextIdx_lt q)) = 2 := by
      have h := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _ (C₁.adj q hqL)
      simpa only [SimpleCycle.nextIdx_eq] using h
    have hnxt_w2 : H.weight (C₁.verts[q]'hqL) (C₁.verts[C₁.nextIdx q]'(C₁.nextIdx_lt q)) = 2 := by
      rcases hbin1 with ha | hb <;> rcases hbin2 with hc | hd <;> omega
    let C₂ := C₁.reverse
    have hC₂len : C₂.verts.length = C₁.verts.length := C₁.reverse_length
    have hC₂0 : C₂.verts[0]'(by rw [hC₂len]; omega) = C₁.verts[0]'(by omega) :=
      C₁.reverse_getElem_zero
    have hC₂cor0 : C₂.isCorner 0 (by rw [hC₂len]; omega) := by
      rw [C₁.reverse_isCorner_iff]; simpa using hC₁cor0
    let q' := C₁.verts.length - q
    have hq'0 : 0 < q' := by omega
    have hq'L : q' < C₂.verts.length := by rw [hC₂len]; omega
    have hC₂q' : C₂.verts[q']'hq'L = C₁.verts[q]'hqL := by
      rw [C₁.reverse_getElem_pos hq'0 hq'L]
      exact C₁.getElem_eq _ _ (by omega)
    have hC₂q'prev : C₂.verts[q' - 1]'(by omega) = C₁.verts[C₁.nextIdx q]'(C₁.nextIdx_lt q) := by
      rw [C₁.reverse_getElem]
      apply C₁.getElem_eq
      rw [SimpleCycle.nextIdx_eq]
      have hsub : C₁.verts.length - (q' - 1) = q + 1 := by omega
      rw [hsub]
    have hq'_w2 : H.weight (C₂.verts[q' - 1]'(by omega)) (C₂.verts[q']'hq'L) = 2 := by
      rw [hC₂q'prev, hC₂q', H.weight_symm]; exact hnxt_w2
    have hmax₂ : ∀ i (hi : i < P.length - 1), m < i → P[i]'(by omega) ∉ C₂.verts := by
      intro i hi hmi hmem
      exact hmax i hi hmi ((C₁.mem_reverse_verts_iff _).mp hmem)
    obtain ⟨C', hlt⟩ := exists_shortcutCycle C₂ hC₂cor0 hq'0 hq'L (Or.inr hq'_w2) hP
      (hPend.trans (hC₁0.symm.trans hC₂0.symm))
      ((hC₁0.symm.trans hC₂0.symm) ▸ hPw2) hm_lt (hPm.symm.trans hC₂q'.symm) hmax₂
    have hC₂cnt : C₂.cornerCount = C.cornerCount := C₁.reverse_cornerCount.trans hC₁cnt
    have := hmin C'
    omega

/-- Helper: build an `AlternatingLasso H` from a cycle `C` and a disjoint tail `P` whose last
vertex is `C.verts[0]` with `H.weight P[len-2] C.verts[0] ≠ H.weight C.verts[0] C.verts[1]` and no
non-zero corners on `C`. -/
private theorem hasAlternatingLasso_of_tail_and_cycle {N : Type*} {H : WeightedGraph N}
    (hH : H.IsSolitonGraph) (C : SimpleCycle H) {P : List N} (hP : IsAltSimplePath H P)
    (hPend : P[P.length - 1]'(by have := hP.length_ge_two; omega) =
      C.verts[0]'(by have := C.length_ge_three; omega))
    (hdisj : ∀ i (hi : i < P.length - 1), P[i]'(by omega) ∉ C.verts)
    (hattach_alt :
      H.weight (P[P.length - 2]'(by have := hP.length_ge_two; omega))
        (C.verts[0]'(by have := C.length_ge_three; omega)) ≠
      H.weight (C.verts[0]'(by have := C.length_ge_three; omega))
        (C.verts[1]'(by have := C.length_ge_three; omega)))
    (hnc : ∀ j, 1 ≤ j → ∀ (hj2 : j < C.verts.length), ¬ C.isCorner j hj2) :
    HasAlternatingLasso H := by
  have hL := C.length_ge_three
  have hPlen := hP.length_ge_two
  rw [hasAlternatingLasso_iff]
  refine ⟨{
    tail := P.dropLast
    cyc := C.verts
    tail_pos := by rw [List.length_dropLast]; omega
    cyc_ge_three := hL
    nodup := by
      rw [List.nodup_append]
      refine ⟨hP.nodup.sublist (List.dropLast_sublist P), C.nodup, fun x hx y hy hxy ↦ ?_⟩
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast] at hxy
      exact hdisj i hi (hxy ▸ hy)
    first_exterior := by
      have : P.dropLast[0]'(by rw [List.length_dropLast]; omega) = P[0]'(by omega) :=
        List.getElem_dropLast (by rw [List.length_dropLast]; omega)
      rw [this]; exact hP.first_exterior
    tail_adj := fun i hi ↦ by
      rw [List.length_dropLast] at hi
      simp only [List.getElem_dropLast]
      exact hP.adj i (by omega)
    attach_adj := by
      have hdl : P.dropLast.length = P.length - 1 := List.length_dropLast
      simp only [hdl, List.getElem_dropLast, ← hPend]
      have h := hP.adj (P.length - 2) (by omega)
      simpa only [show P.length - 1 - 1 = P.length - 2 by omega,
        show P.length - 2 + 1 = P.length - 1 by omega] using h
    cyc_adj := C.adj
    tail_alt := fun i hi ↦ by
      rw [List.length_dropLast] at hi
      simp only [List.getElem_dropLast]
      exact hP.alt i (by omega)
    tail_attach_alt := fun hp ↦ by
      have hdl : P.dropLast.length = P.length - 1 := List.length_dropLast
      rw [hdl] at hp
      simp only [hdl, List.getElem_dropLast, ← hPend]
      have h := hP.alt (P.length - 3) (by omega)
      simpa only [show P.length - 1 - 2 = P.length - 3 by omega,
        show P.length - 1 - 1 = P.length - 2 by omega,
        show P.length - 3 + 1 = P.length - 2 by omega,
        show P.length - 3 + 2 = P.length - 1 by omega] using h
    attach_cyc_alt := by
      have hdl : P.dropLast.length = P.length - 1 := List.length_dropLast
      simp only [hdl, List.getElem_dropLast]
      simpa only [show P.length - 1 - 1 = P.length - 2 by omega] using hattach_alt
    cyc_alt := fun j hj1 hj2 ↦ by
      have h := C.weight_ne_of_not_isCorner hH hj2 (hnc j hj1 hj2)
      simp only [C.prevIdx_eq_sub_one hj1 hj2, SimpleCycle.nextIdx_eq] at h
      exact h
  }⟩

/-- Corner-reduction step (`k ≥ 2`): if a corner-minimal cycle `C₁` in a lasso-free soliton graph
`H` has corner `0` and at least `2` corners, and `P₁` is a cycle-avoiding simple alternating path
entering `C₁[0]` via its weight-`2` edge, then some single-soliton burst leads to a state `H'`
admitting a cycle `C'` with strictly fewer corners. -/
private theorem exists_fewer_corners_of_two_corners {N : Type*} {H : WeightedGraph N}
    (hH : H.IsSolitonGraph) (hH_noL : ¬ HasAlternatingLasso H) (C₁ : SimpleCycle H)
    (hmin₁ : ∀ C' : SimpleCycle H, C₁.cornerCount ≤ C'.cornerCount)
    (hC₁cor0 : C₁.isCorner 0 (by have := C₁.length_ge_three; omega))
    (hge2 : 2 ≤ C₁.cornerCount) {P₁ : List N} (hP₁ : IsAltSimplePath H P₁)
    (hP₁0 : P₁[P₁.length - 1]'(by have := hP₁.length_ge_two; omega) =
      C₁.verts[0]'(by have := C₁.length_ge_three; omega))
    (hP₁w2 : H.weight (P₁[P₁.length - 2]'(by have := hP₁.length_ge_two; omega))
      (C₁.verts[0]'(by have := C₁.length_ge_three; omega)) = 2)
    (hP₁disj : ∀ i (hi : i < P₁.length - 1), P₁[i]'(by omega) ∉ C₁.verts) :
    ∃ (bQ : Burst (N × N)) (H' : WeightedGraph N) (C' : SimpleCycle H'),
      bQ.length = 1 ∧ IsBurstFor H bQ ∧ H' ∈ result H bQ ∧ C'.cornerCount < C₁.cornerCount := by
  have hL := C₁.length_ge_three
  have hP₁len := hP₁.length_ge_two
  classical
  have hex_r : ∃ r, 0 < r ∧ ∃ hr : r < C₁.verts.length, C₁.isCorner r hr := by
    have hcard_er : 0 < (C₁.corners.erase ⟨0, by omega⟩).card := by
      have h0_in : (⟨0, by omega⟩ : Fin C₁.verts.length) ∈ C₁.corners :=
        (SimpleCycle.mem_corners_iff C₁).mpr hC₁cor0
      rw [Finset.card_erase_of_mem h0_in]
      rw [C₁.cornerCount_eq] at hge2; omega
    obtain ⟨⟨r, hr⟩, hrmem⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase, SimpleCycle.mem_corners_iff] at hrmem
    have hr0 : r ≠ 0 := fun h ↦ hrmem.1 (Fin.ext h)
    exact ⟨r, by omega, hr, hrmem.2⟩
  set r := Nat.find hex_r
  obtain ⟨hr0, hrL, hr_cor⟩ := Nat.find_spec hex_r
  have hr_min : ∀ j, 1 ≤ j → ∀ (hj2 : j < r), ¬ C₁.isCorner j (by omega) := fun j hj1 hj2 hc ↦
    Nat.find_min hex_r hj2 ⟨by omega, by omega, hc⟩
  let A₀ : List N := (List.finRange (r + 1)).map fun j ↦ C₁.verts[j.val]'(by omega)
  have hA₀len : A₀.length = r + 1 := by simp [A₀]
  have hA₀get : ∀ j (hj : j ≤ r), A₀[j]'(by rw [hA₀len]; omega) = C₁.verts[j]'(by omega) := by
    intro j hj; simp [A₀]
  let Q₀ : List N := P₁.dropLast ++ A₀
  have hdl : P₁.dropLast.length = P₁.length - 1 := List.length_dropLast
  have hQ₀len : Q₀.length = (P₁.length - 1) + (r + 1) := by simp [Q₀, hdl, hA₀len]
  have hQ₀get_lt : ∀ i (hi : i < P₁.length - 1),
      Q₀[i]'(by rw [hQ₀len]; omega) = P₁[i]'(by omega) := by
    intro i hi
    rw [List.getElem_append_left (by rw [hdl]; exact hi), List.getElem_dropLast]
  have hQ₀get_ge : ∀ i (hi1 : P₁.length - 1 ≤ i) (hi2 : i < Q₀.length),
      Q₀[i]'hi2 = C₁.verts[i - (P₁.length - 1)]'(by rw [hQ₀len] at hi2; omega) := by
    intro i hi1 hi2
    rw [List.getElem_append_right (by rw [hdl]; exact hi1)]
    have hsub : i - P₁.dropLast.length = i - (P₁.length - 1) := by rw [hdl]
    simp only [hsub]
    exact hA₀get _ (by rw [hQ₀len] at hi2; omega)
  have hw01 : H.weight (C₁.verts[0]'(by omega)) (C₁.verts[1]'(by omega)) = 1 := by
    have := ((SimpleCycle.isCorner_iff C₁ _).mp hC₁cor0).2
    simp only [SimpleCycle.nextIdx_eq, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < C₁.verts.length)] at this
    exact this
  have hQ₀ : IsAltSimplePath H Q₀ := {
    length_ge_two := by rw [hQ₀len]; omega
    nodup := by
      rw [List.nodup_append]
      refine ⟨hP₁.nodup.sublist (List.dropLast_sublist P₁), ?_, fun a ha b hb hab ↦ ?_⟩
      · rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
        intro a _ b _ heq; ext; exact C₁.inj (by omega) (by omega) heq
      · rw [List.mem_iff_getElem] at ha hb
        rcases ha with ⟨i, hi, rfl⟩
        rcases hb with ⟨j, hj, rfl⟩
        rw [hdl] at hi; rw [hA₀len] at hj
        rw [List.getElem_dropLast, hA₀get j (by omega)] at hab
        exact hP₁disj i hi (hab ▸ List.getElem_mem _)
    first_exterior := by
      rw [hQ₀get_lt 0 (by omega)]; exact hP₁.first_exterior
    adj := fun i hi ↦ by
      rw [hQ₀len] at hi
      by_cases h1 : i + 1 < P₁.length - 1
      · rw [hQ₀get_lt i (by omega), hQ₀get_lt (i + 1) h1]
        exact hP₁.adj i (by omega)
      · by_cases h2 : i + 1 = P₁.length - 1
        · rw [hQ₀get_lt i (by omega), hQ₀get_ge (i + 1) (by omega) (by rw [hQ₀len]; omega)]
          simp only [h2, Nat.sub_self, ← hP₁0]
          have h := hP₁.adj (P₁.length - 2) (by omega)
          simpa [show i = P₁.length - 2 by omega,
            show P₁.length - 2 + 1 = P₁.length - 1 by omega] using h
        · rw [hQ₀get_ge i (by omega) (by rw [hQ₀len]; omega),
            hQ₀get_ge (i + 1) (by omega) (by rw [hQ₀len]; omega)]
          set j := i - (P₁.length - 1)
          have hj1 : i + 1 - (P₁.length - 1) = j + 1 := by dsimp only [j]; omega
          simp only [hj1]
          have h := C₁.adj j (by dsimp only [j]; omega)
          simpa [Nat.mod_eq_of_lt (by dsimp only [j]; omega : j + 1 < C₁.verts.length)] using h
    alt := fun i hi ↦ by
      rw [hQ₀len] at hi
      by_cases h1 : i + 2 < P₁.length - 1
      · rw [hQ₀get_lt i (by omega), hQ₀get_lt (i + 1) (by omega), hQ₀get_lt (i + 2) h1]
        exact hP₁.alt i (by omega)
      · by_cases h2 : i + 2 = P₁.length - 1
        · rw [hQ₀get_lt i (by omega), hQ₀get_lt (i + 1) (by omega),
            hQ₀get_ge (i + 2) (by omega) (by rw [hQ₀len]; omega)]
          simp only [h2, Nat.sub_self, ← hP₁0]
          have h := hP₁.alt (P₁.length - 3) (by omega)
          simpa [show i = P₁.length - 3 by omega,
            show i + 1 = P₁.length - 2 by omega,
            show P₁.length - 3 + 1 = P₁.length - 2 by omega,
            show P₁.length - 3 + 2 = P₁.length - 1 by omega] using h
        · by_cases h3 : i + 1 = P₁.length - 1
          · rw [hQ₀get_lt i (by omega),
              hQ₀get_ge (i + 1) (by omega) (by rw [hQ₀len]; omega),
              hQ₀get_ge (i + 2) (by omega) (by rw [hQ₀len]; omega)]
            have hi_eq : i = P₁.length - 2 := by omega
            have hs0 : i + 1 - (P₁.length - 1) = 0 := by omega
            have hs1 : i + 2 - (P₁.length - 1) = 1 := by omega
            simp only [hs0, hs1]
            simp only [hi_eq]
            rw [hP₁w2, hw01]; omega
          · rw [hQ₀get_ge i (by omega) (by rw [hQ₀len]; omega),
              hQ₀get_ge (i + 1) (by omega) (by rw [hQ₀len]; omega),
              hQ₀get_ge (i + 2) (by omega) (by rw [hQ₀len]; omega)]
            set j := i + 1 - (P₁.length - 1)
            have hj1 : 1 ≤ j := by dsimp only [j]; omega
            have hjr : j < r := by dsimp only [j]; omega
            have hjL : j < C₁.verts.length := by omega
            have hjp : i - (P₁.length - 1) = j - 1 := by dsimp only [j]; omega
            have hjn : i + 2 - (P₁.length - 1) = j + 1 := by dsimp only [j]; omega
            simp only [hjp, hjn]
            have h := C₁.weight_ne_of_not_isCorner hH hjL (hr_min j hj1 hjr)
            have hprev : C₁.prevIdx j = j - 1 := C₁.prevIdx_eq_sub_one hj1 hjL
            have hnext : C₁.nextIdx j = j + 1 := by
              rw [SimpleCycle.nextIdx_eq]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hprev, hnext] at h
            exact h
  }
  obtain ⟨⟨y, ⟨hyadj, hyw2⟩, _⟩, _⟩ := hH.existsUnique_weight_two (C₁.isInterior hH hrL)
  have hwr : H.weight (C₁.verts[r - 1]'(by omega)) (C₁.verts[r]'hrL) = 1 := by
    have := ((SimpleCycle.isCorner_iff C₁ hrL).mp hr_cor).1
    simp only [C₁.prevIdx_eq_sub_one hr0 hrL] at this
    exact this
  have hQ₀_last : Q₀[Q₀.length - 1]'(by rw [hQ₀len]; omega) = C₁.verts[r]'hrL := by
    rw [hQ₀get_ge (Q₀.length - 1) (by rw [hQ₀len]; omega) (by rw [hQ₀len]; omega)]
    exact C₁.getElem_eq _ _ (by rw [hQ₀len]; omega)
  have hQ₀_pen : Q₀[Q₀.length - 2]'(by rw [hQ₀len]; omega) = C₁.verts[r - 1]'(by omega) := by
    rw [hQ₀get_ge (Q₀.length - 2) (by rw [hQ₀len]; omega) (by rw [hQ₀len]; omega)]
    exact C₁.getElem_eq _ _ (by rw [hQ₀len]; omega)
  have hy_adj' : H.graph.Adj (Q₀[Q₀.length - 1]'(by rw [hQ₀len]; omega)) y := hQ₀_last ▸ hyadj
  have hy_alt' : H.weight (Q₀[Q₀.length - 2]'(by rw [hQ₀len]; omega))
      (Q₀[Q₀.length - 1]'(by rw [hQ₀len]; omega)) ≠
      H.weight (Q₀[Q₀.length - 1]'(by rw [hQ₀len]; omega)) y := by
    rw [hQ₀_pen, hQ₀_last, hwr, hyw2]; omega
  have hy_not := alt_extend_no_revisit hH hH_noL hQ₀ hy_adj' hy_alt'
  have hQ₁ := isAltSimplePath_append_singleton hQ₀ hy_not hy_adj' hy_alt'
  obtain ⟨Q, hQ, hQpre, hQext⟩ := extend_altSimplePath_to_exterior hH hH_noL hQ₁
  have hQlen_ge : Q₀.length + 1 ≤ Q.length := by
    have := hQpre.length_le; simpa using this
  have hQrev := isAltSimplePath_reverse hQ hQext
  let m₂ := Q.length - Q₀.length + 1
  have hP₂ := isAltSimplePath_take hQrev (k := m₂) (by omega) (by rw [List.length_reverse]; omega)
  have hP₂len : (Q.reverse.take m₂).length = m₂ := by
    rw [List.length_take, List.length_reverse]; omega
  have hpre0 : Q₀ <+: Q := (List.prefix_append Q₀ [y]).trans hQpre
  have hP₂end : (Q.reverse.take m₂)[(Q.reverse.take m₂).length - 1]'
      (by rw [hP₂len]; omega) = C₁.verts[r]'hrL := by
    simp only [hP₂len, List.getElem_take, List.getElem_reverse]
    have hidx : Q.length - 1 - (m₂ - 1) = Q₀.length - 1 := by omega
    simp only [hidx]
    rw [← hpre0.getElem (i := Q₀.length - 1) (by rw [hQ₀len]; omega), hQ₀_last]
  have hP₂pen : (Q.reverse.take m₂)[(Q.reverse.take m₂).length - 2]'
      (by rw [hP₂len]; omega) = y := by
    simp only [hP₂len, List.getElem_take, List.getElem_reverse]
    have hidx : Q.length - 1 - (m₂ - 2) = Q₀.length := by omega
    simp only [hidx]
    have hget := hQpre.getElem (i := Q₀.length) (by simp)
    rw [List.getElem_append_right le_rfl] at hget
    simpa using hget.symm
  have hP₂disj := path_avoids_cycle_of_min_corners hH C₁ hmin₁ hrL hr_cor hP₂ hP₂end
    (by rw [hP₂pen, H.weight_symm]; exact hyw2)
  have hS₂_disj : ∀ t (ht1 : Q₀.length ≤ t) (ht2 : t < Q.length), Q[t]'ht2 ∉ C₁.verts := by
    intro t ht1 ht2
    have hlt : Q.length - 1 - t < (Q.reverse.take m₂).length - 1 := by rw [hP₂len]; omega
    have h := hP₂disj (Q.length - 1 - t) hlt
    simp only [List.getElem_take, List.getElem_reverse,
      show Q.length - 1 - (Q.length - 1 - t) = t by omega] at h
    exact h
  have hQres := result_of_isAltSimplePath hH hQ
  let H' := (walkGraphAt H hH.isBinaryWeighted Q (Q.length - 1)).1
  let bQ := Burst.single (Q[0]'(by have := hQ.length_ge_two; omega),
    Q[Q.length - 1]'(by have := hQ.length_ge_two; omega))
  have hbQ_for : IsBurstFor H bQ := by
    rw [isBurstFor_iff]
    intro i; rw [Burst.single_symbol]; exact ⟨hQ.first_exterior, hQext⟩
  have hH'_g : H'.graph = H.graph := hQres.2.1
  let C' : SimpleCycle H' := C₁.transfer hH'_g
  have hC'len : C'.verts.length = C₁.verts.length := by rw [SimpleCycle.transfer_verts]
  have hflip_arc : ∀ j (hj : j < r),
      H'.weight (C₁.verts[j]'(by omega)) (C₁.verts[j + 1]'(by omega)) =
        3 - H.weight (C₁.verts[j]'(by omega)) (C₁.verts[j + 1]'(by omega)) := by
    intro j hj
    have hidx1 : (P₁.length - 1) + j + 1 < Q.length := by rw [hQ₀len] at hQlen_ge; omega
    have h1 : Q[(P₁.length - 1) + j]'(by omega) = C₁.verts[j]'(by omega) := by
      rw [← hpre0.getElem (i := (P₁.length - 1) + j) (by rw [hQ₀len]; omega),
        hQ₀get_ge _ (by omega) (by rw [hQ₀len]; omega)]
      exact C₁.getElem_eq _ _ (by omega)
    have h2 : Q[(P₁.length - 1) + j + 1]'hidx1 = C₁.verts[j + 1]'(by omega) := by
      rw [← hpre0.getElem (i := (P₁.length - 1) + j + 1) (by rw [hQ₀len]; omega),
        hQ₀get_ge _ (by omega) (by rw [hQ₀len]; omega)]
      exact C₁.getElem_eq _ _ (by omega)
    rw [← h1, ← h2]
    exact hQres.2.2.1 ((P₁.length - 1) + j) hidx1
  have hkeep_rest : ∀ j (hj1 : r ≤ j) (hj2 : j < C₁.verts.length),
      H'.weight (C₁.verts[j]'hj2)
        (C₁.verts[(j + 1) % C₁.verts.length]'(Nat.mod_lt _ (by omega))) =
        H.weight (C₁.verts[j]'hj2)
          (C₁.verts[(j + 1) % C₁.verts.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hj1 hj2
    apply hQres.2.2.2
    intro t ht
    have hQ_out : ∀ s (hs : s < Q.length), Q[s]'hs ∈ C₁.verts →
        P₁.length - 1 ≤ s ∧ s < Q₀.length := by
      intro s hs hmem
      by_contra hnot
      by_cases hs1 : s < P₁.length - 1
      · rw [← hpre0.getElem (i := s) (by rw [hQ₀len]; omega), hQ₀get_lt s hs1] at hmem
        exact hP₁disj s hs1 hmem
      · exact hS₂_disj s (by omega) hs hmem
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · have ht1 := hQ_out t (by omega) (ha ▸ List.getElem_mem hj2)
      have ht2 := hQ_out (t + 1) ht (hb ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
      rw [← hpre0.getElem (i := t) ht1.2, hQ₀get_ge t ht1.1 ht1.2] at ha
      rw [← hpre0.getElem (i := t + 1) ht2.2, hQ₀get_ge (t + 1) ht2.1 ht2.2] at hb
      have hia := C₁.inj hj2 (by omega) ha
      have hib := C₁.inj (Nat.mod_lt _ (by omega)) (by omega) hb
      rw [hQ₀len] at ht2
      by_cases hlast : j + 1 = C₁.verts.length
      · rw [hlast, Nat.mod_self] at hib; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hib; omega
    · have ht1 := hQ_out t (by omega) (hb ▸ List.getElem_mem (Nat.mod_lt _ (by omega)))
      have ht2 := hQ_out (t + 1) ht (ha ▸ List.getElem_mem hj2)
      rw [← hpre0.getElem (i := t) ht1.2, hQ₀get_ge t ht1.1 ht1.2] at hb
      rw [← hpre0.getElem (i := t + 1) ht2.2, hQ₀get_ge (t + 1) ht2.1 ht2.2] at ha
      have hia := C₁.inj hj2 (by omega) ha
      have hib := C₁.inj (Nat.mod_lt _ (by omega)) (by omega) hb
      rw [hQ₀len] at ht2
      by_cases hlast : j + 1 = C₁.verts.length
      · rw [hlast, Nat.mod_self] at hib; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hib; omega
  have hC'_corners : ∀ t : Fin C'.verts.length, t ∈ C'.corners →
      t.val ≠ 0 ∧ Fin.cast hC'len t ∈ C₁.corners := by
    intro ⟨t, ht⟩ hmem
    have ht₁ : t < C₁.verts.length := hC'len ▸ ht
    rw [SimpleCycle.mem_corners_iff] at hmem ⊢
    rcases (SimpleCycle.isCorner_iff C' ht).mp hmem with ⟨hw1, hw2⟩
    simp only [C', SimpleCycle.transfer_verts] at hw1 hw2
    by_cases ht0 : t = 0
    · subst ht0
      have hnxt : C'.nextIdx 0 = 1 := by
        rw [SimpleCycle.nextIdx_eq, hC'len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [C'] at hnxt
      simp only [hnxt] at hw2
      rw [hflip_arc 0 hr0, hw01] at hw2; omega
    · by_cases htr : t < r
      · exfalso
        have hp : C'.prevIdx t = t - 1 := C'.prevIdx_eq_sub_one (by omega) ht
        have hn : C'.nextIdx t = t + 1 := by
          rw [SimpleCycle.nextIdx_eq, hC'len]; exact Nat.mod_eq_of_lt (by omega)
        simp only [C'] at hp hn
        simp only [hp, hn] at hw1 hw2
        have hf1 := hflip_arc (t - 1) (by omega)
        simp only [show t - 1 + 1 = t by omega] at hf1
        rw [hf1] at hw1
        rw [hflip_arc t htr] at hw2
        have hne := C₁.weight_ne_of_not_isCorner hH ht₁ (hr_min t (by omega) htr)
        simp only [C₁.prevIdx_eq_sub_one (by omega) ht₁, SimpleCycle.nextIdx_eq,
          Nat.mod_eq_of_lt (by omega : t + 1 < C₁.verts.length)] at hne
        have hadj1 : H.graph.Adj (C₁.verts[t - 1]'(by omega)) (C₁.verts[t]'ht₁) := by
          have h := C₁.adj (t - 1) (by omega)
          have hm : (t - 1 + 1) % C₁.verts.length = t := by
            rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht₁]
          simpa only [hm] using h
        have hadj2 : H.graph.Adj (C₁.verts[t]'ht₁) (C₁.verts[t + 1]'(by omega)) := by
          have h := C₁.adj t ht₁
          simpa [Nat.mod_eq_of_lt (by omega : t + 1 < C₁.verts.length)] using h
        have hbin1 := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _ hadj1
        have hbin2 := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _ hadj2
        rcases hbin1 with a | b <;> rcases hbin2 with c | d <;> omega
      · by_cases hteq : t = r
        · subst t
          exfalso
          have hp : C'.prevIdx r = r - 1 := C'.prevIdx_eq_sub_one hr0 ht
          simp only [C'] at hp
          simp only [hp] at hw1
          have hf1 := hflip_arc (r - 1) (by omega)
          simp only [show r - 1 + 1 = r by omega] at hf1
          rw [hf1, hwr] at hw1; omega
        · refine ⟨ht0, ?_⟩
          have hp : C'.prevIdx t = t - 1 := C'.prevIdx_eq_sub_one (by omega) ht
          have hCp : C₁.prevIdx t = t - 1 := C₁.prevIdx_eq_sub_one (by omega) ht₁
          have hkp1 := hkeep_rest (t - 1) (by omega) (by omega)
          have hmod1 : (t - 1 + 1) % C₁.verts.length = t := by
            rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht₁]
          simp only [hmod1] at hkp1
          have hkp2 := hkeep_rest t (by omega) ht₁
          simp only [C'] at hp
          simp only [hp, SimpleCycle.nextIdx_eq, SimpleCycle.transfer_verts] at hw1 hw2
          rw [SimpleCycle.isCorner_iff]
          simp only [Fin.val_cast, hCp, SimpleCycle.nextIdx_eq]
          rw [← hkp1, ← hkp2]
          exact ⟨hw1, hw2⟩
  have hle_erase : C'.corners.card ≤ (C₁.corners.erase ⟨0, by omega⟩).card := by
    refine Finset.card_le_card_of_injOn (Fin.cast hC'len) (fun t ht ↦ ?_)
      (fun a _ b _ hab ↦ Fin.ext (congrArg (fun x : Fin C₁.verts.length ↦ x.val) hab))
    rcases hC'_corners t ht with ⟨ht0, ht1⟩
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ ht0 (congrArg Fin.val h), ht1⟩)
  refine ⟨bQ, H', C', rfl, hbQ_for, hQres.1, ?_⟩
  rw [C'.cornerCount_eq, C₁.cornerCount_eq]
  have h0_in : (⟨0, by omega⟩ : Fin C₁.verts.length) ∈ C₁.corners :=
    (SimpleCycle.mem_corners_iff C₁).mpr hC₁cor0
  rw [Finset.card_erase_of_mem h0_in] at hle_erase
  rw [C₁.cornerCount_eq] at hge2
  omega

/-- **Main Acyclicity Theorem**: Every connected strongly deterministic soliton graph is a tree. -/
public theorem isTree_of_connected_stronglyDeterministic {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hConn : G.graph.Connected) (hDet : G.IsStronglyDeterministic) :
    G.graph.IsTree := by
  refine ⟨hConn, ?_⟩
  by_contra hnotAcyc
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnotAcyc
  rcases hnotAcyc with ⟨v₀, c₀, hc₀⟩
  let B₁ : Set (Burst (N × N)) := {b | b.length = 1 ∧ IsBurstFor G b}
  have hB₁_for : IsBurstSetFor G B₁ := (isBurstSetFor_iff G B₁).mpr fun _ hb ↦ hb.2
  have hex : ∃ k, ∃ H ∈ states G B₁, ∃ C : SimpleCycle H, C.cornerCount = k :=
    ⟨(simpleCycle_of_walk_isCycle hc₀).cornerCount, G, self_mem_states G B₁,
      simpleCycle_of_walk_isCycle hc₀, rfl⟩
  classical
  set k := Nat.find hex
  obtain ⟨H, hH_st, C, hC_cnt⟩ := Nat.find_spec hex
  have hH : H.IsSolitonGraph := isSolitonGraph_of_mem_states hG hB₁_for hH_st
  have hH_g : H.graph = G.graph := graph_eq_of_mem_states hG hB₁_for hH_st
  have hH_conn : H.graph.Connected := hH_g.symm ▸ hConn
  have hH_det : H.IsStronglyDeterministic := hDet.of_mem_states hB₁_for hH_st hH_g
  have hH_noL : ¬ HasAlternatingLasso H := fun hL ↦
    not_stronglyDeterministic_of_hasAlternatingLasso hH hL hH_det
  have hH_acc := accessible_all_edges_of_noLasso hH hH_conn hH_noL
  have hmin_H : ∀ C' : SimpleCycle H, C.cornerCount ≤ C'.cornerCount := by
    intro C'
    rw [hC_cnt]
    by_contra hlt
    exact Nat.find_min hex (by omega : C'.cornerCount < k) ⟨H, hH_st, C', rfl⟩
  have hL := C.length_ge_three
  -- Case split on `k = 0`, `k = 1`, or `k ≥ 2`.
  by_cases hk0 : k = 0
  · -- `k = 0`: no vertex on `C` is a corner. Take any accessible path reaching `C` and stop at
    -- its first intersection with `C`.
    obtain ⟨P, hP, _, hPend⟩ :=
      (accessibleEdge_iff H _ _).mp (hH_acc _ _ (C.adj_prev (j := 0) (by omega)))
    have hPlen := hP.length_ge_two
    have hex_hit : ∃ m, ∃ _ : m < P.length, P[m]'(by omega) ∈ C.verts :=
      ⟨P.length - 1, by omega, by rw [hPend]; exact List.getElem_mem (by omega)⟩
    set m := Nat.find hex_hit
    obtain ⟨hm_lt, hm_in⟩ := Nat.find_spec hex_hit
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hm_in' : P[m]'hm_lt ∈ C.verts := hm_in
      simp only [hm0] at hm_in'
      rw [List.mem_iff_getElem] at hm_in'
      rcases hm_in' with ⟨j, hj, hjeq⟩
      have hint := C.isInterior hH hj
      rw [hjeq] at hint
      have hex := (WeightedGraph.isExterior_iff H _).mp hP.first_exterior
      have hin := (WeightedGraph.isInterior_iff H _).mp hint
      omega
    have hdisj : ∀ i (hi : i < m), P[i]'(by omega) ∉ C.verts := fun i hi hmem ↦
      Nat.find_min hex_hit hi ⟨by omega, hmem⟩
    rw [List.mem_iff_getElem] at hm_in
    rcases hm_in with ⟨j, hj, hjeq⟩
    -- Rotate `C` so `C[j]` becomes `0`, then orient so `(C[0], C[1])` has weight `2`.
    let C₁ := C.rotate j
    have hC₁len : C₁.verts.length = C.verts.length := C.rotate_length j
    have hC₁cnt : C₁.cornerCount = 0 := by
      have hCk : C.cornerCount = k := hC_cnt
      rw [C.rotate_cornerCount, hCk, hk0]
    have hC₁nc : ∀ r (hr : r < C₁.verts.length), ¬ C₁.isCorner r hr := by
      intro r hr hcr
      have hpos : 0 < C₁.cornerCount := by
        rw [SimpleCycle.cornerCount_eq]
        exact Finset.card_pos.mpr ⟨⟨r, hr⟩, (SimpleCycle.mem_corners_iff C₁).mpr hcr⟩
      omega
    have hC₁0 : C₁.verts[0]'(by rw [hC₁len]; omega) = P[m]'hm_lt := by
      rw [C.rotate_getElem, C.getElem_eq _ hj (by rw [Nat.add_zero, Nat.mod_eq_of_lt hj])]
      exact hjeq
    have h0ne := C₁.weight_ne_of_not_isCorner hH (j := 0) (by rw [hC₁len]; omega)
      (hC₁nc 0 (by rw [hC₁len]; omega))
    have hnext0 : C₁.nextIdx 0 = 1 := by
      rw [SimpleCycle.nextIdx_eq, hC₁len]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hnext0] at h0ne
    have hPtake := isAltSimplePath_take hP (k := m + 1) (by omega) (by omega)
    have hPt_len : (P.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
    -- Incoming edge `(P[m-1], P[m])` is off-cycle, so since `P[m]` already has a cycle edge of
    -- weight `2`, `(P[m-1], P[m])` MUST have weight `1`!
    have hPm1_not : P[m - 1]'(by omega) ∉ C₁.verts := fun hmem ↦
      hdisj (m - 1) (by omega) ((C.mem_rotate_verts_iff j _).mp hmem)
    have hbin_in := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _
      (by have h := hP.adj (m - 1) (by omega); simpa [show m - 1 + 1 = m by omega] using h)
    have hbin_c1 : H.weight (C₁.verts[0]'(by rw [hC₁len]; omega))
        (C₁.verts[1]'(by rw [hC₁len]; omega)) = 1 ∨
        H.weight (C₁.verts[0]'(by rw [hC₁len]; omega))
        (C₁.verts[1]'(by rw [hC₁len]; omega)) = 2 := by
      have h := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _
        (C₁.adj 0 (by rw [hC₁len]; omega))
      simpa only [Nat.zero_add, hC₁len, Nat.mod_eq_of_lt (by omega : 1 < C.verts.length)] using h
    have hbin_cp := (WeightedGraph.isBinaryWeighted_iff H).mp hH.isBinaryWeighted _ _
      (C₁.adj_prev (j := 0) (by rw [hC₁len]; omega))
    have hin_w1 : H.weight (P[m - 1]'(by omega)) (P[m]'hm_lt) = 1 := by
      have hint0 := C₁.isInterior hH (j := 0) (by rw [hC₁len]; omega)
      rcases hH.existsUnique_weight_two hint0 with ⟨⟨v₂, _, hv₂uniq⟩, _⟩
      rcases hbin_in with h1 | h2
      · exact h1
      · exfalso
        have h1 : P[m - 1]'(by omega) = v₂ := hv₂uniq _ ⟨by
          have h := (hP.adj (m - 1) (by omega)).symm
          rw [hC₁0]; simpa [show m - 1 + 1 = m by omega] using h,
          by rw [hC₁0, H.weight_symm]; exact h2⟩
        rcases hbin_c1 with hc1a | hc1b
        · rcases hbin_cp with hcpa | hcpb
          · omega
          · have h2' : C₁.verts[C₁.prevIdx 0]'(C₁.prevIdx_lt 0) = v₂ :=
              hv₂uniq _ ⟨(C₁.adj_prev (j := 0) (by rw [hC₁len]; omega)).symm, by
                rw [H.weight_symm]; exact hcpb⟩
            exact hPm1_not ((h1.trans h2'.symm) ▸ List.getElem_mem _)
        · have hadj01 : H.graph.Adj (C₁.verts[0]'(by rw [hC₁len]; omega))
              (C₁.verts[1]'(by rw [hC₁len]; omega)) := by
            have h := C₁.adj 0 (by rw [hC₁len]; omega)
            simpa only [Nat.zero_add, hC₁len,
              Nat.mod_eq_of_lt (by omega : 1 < C.verts.length)] using h
          have h2' : C₁.verts[1]'(by rw [hC₁len]; omega) = v₂ :=
            hv₂uniq _ ⟨hadj01, hc1b⟩
          exact hPm1_not ((h1.trans h2'.symm) ▸ List.getElem_mem _)
    by_cases hw12 : H.weight (C₁.verts[0]'(by rw [hC₁len]; omega))
        (C₁.verts[1]'(by rw [hC₁len]; omega)) = 2
    · apply hH_noL
      refine hasAlternatingLasso_of_tail_and_cycle hH C₁ hPtake ?_ ?_ ?_ (fun r _ hr ↦ hC₁nc r hr)
      · simp only [hPt_len, Nat.add_sub_cancel, List.getElem_take, hC₁0]
      · intro i hi hmem
        rw [hPt_len, Nat.add_sub_cancel] at hi
        rw [List.getElem_take] at hmem
        exact hdisj i hi ((C.mem_rotate_verts_iff j _).mp hmem)
      · simp only [hPt_len, show m + 1 - 2 = m - 1 by omega, List.getElem_take]
        rw [hC₁0] at hw12 ⊢; omega
    · -- Otherwise `(C₁[L-1], C₁[0])` has weight `2`, so in `C₂ := C₁.reverse`, `(C₂[0], C₂[1])`
      -- has weight `2`.
      let C₂ := C₁.reverse
      have hC₂len : C₂.verts.length = C.verts.length := C₁.reverse_length.trans hC₁len
      have hC₂0 : C₂.verts[0]'(by rw [hC₂len]; omega) = P[m]'hm_lt :=
        C₁.reverse_getElem_zero.trans hC₁0
      have hC₂1 : C₂.verts[1]'(by rw [hC₂len]; omega) =
          C₁.verts[C₁.prevIdx 0]'(C₁.prevIdx_lt 0) := by
        rw [C₁.reverse_getElem_pos le_rfl (by rw [hC₂len]; omega)]
        exact C₁.getElem_eq _ _ C₁.prevIdx_zero.symm
      have hC₂w2 : H.weight (C₂.verts[0]'(by rw [hC₂len]; omega))
          (C₂.verts[1]'(by rw [hC₂len]; omega)) = 2 := by
        rw [C₁.reverse_getElem_zero, hC₂1, H.weight_symm]
        rcases hbin_c1 with ha | hb <;> rcases hbin_cp with hc | hd <;> omega
      have hC₂nc : ∀ r (hr : r < C₂.verts.length), ¬ C₂.isCorner r hr := by
        intro r hr hcr
        have hpos : 0 < C₂.cornerCount := by
          rw [SimpleCycle.cornerCount_eq]
          exact Finset.card_pos.mpr ⟨⟨r, hr⟩, (SimpleCycle.mem_corners_iff C₂).mpr hcr⟩
        rw [C₁.reverse_cornerCount, hC₁cnt] at hpos; omega
      apply hH_noL
      refine hasAlternatingLasso_of_tail_and_cycle hH C₂ hPtake ?_ ?_ ?_ (fun r _ hr ↦ hC₂nc r hr)
      · simp only [hPt_len, Nat.add_sub_cancel, List.getElem_take, hC₂0]
      · intro i hi hmem
        rw [hPt_len, Nat.add_sub_cancel] at hi
        rw [List.getElem_take] at hmem
        exact hdisj i hi ((C.mem_rotate_verts_iff j _).mp ((C₁.mem_reverse_verts_iff _).mp hmem))
      · simp only [hPt_len, show m + 1 - 2 = m - 1 by omega, List.getElem_take]
        rw [hC₂0] at hC₂w2 ⊢; omega
  · -- `k ≥ 1`: pick a corner `j₀` and rotate `C` so `0` is a corner.
    have hk_pos : 0 < C.corners.card := by rw [SimpleCycle.cornerCount_eq] at hC_cnt; omega
    obtain ⟨⟨j₀, hj₀⟩, hj₀_mem⟩ := Finset.card_pos.mp hk_pos
    have hj₀_cor : C.isCorner j₀ hj₀ := (SimpleCycle.mem_corners_iff C).mp hj₀_mem
    let C₁ := C.rotate j₀
    have hC₁len : C₁.verts.length = C.verts.length := C.rotate_length j₀
    have hC₁cnt : C₁.cornerCount = k := (C.rotate_cornerCount j₀).trans hC_cnt
    have hC₁cor0 : C₁.isCorner 0 (by rw [hC₁len]; omega) := by
      rw [C.rotate_isCorner_iff]; simpa [Nat.mod_eq_of_lt hj₀] using hj₀_cor
    have hmin₁ : ∀ C' : SimpleCycle H, C₁.cornerCount ≤ C'.cornerCount := fun C' ↦ by
      have hCk : C.cornerCount = k := hC_cnt
      rw [hC₁cnt, ← hCk]; exact hmin_H C'
    -- Find unique weight-2 neighbor `x` of `C₁[0]` and accessible path `P₁` ending `x → C₁[0]`.
    obtain ⟨⟨x, ⟨hxadj, hxw2⟩, _⟩, _⟩ :=
      hH.existsUnique_weight_two (C₁.isInterior hH (j := 0) (by rw [hC₁len]; omega))
    obtain ⟨P₁, hP₁, hP₁x, hP₁0⟩ :=
      (accessibleEdge_iff H _ _).mp (hH_acc x (C₁.verts[0]'(by rw [hC₁len]; omega)) hxadj.symm)
    have hP₁len := hP₁.length_ge_two
    have hP₁w2 : H.weight (P₁[P₁.length - 2]'(by omega))
        (C₁.verts[0]'(by rw [hC₁len]; omega)) = 2 := by
      rw [hP₁x, H.weight_symm]; exact hxw2
    have hP₁disj := path_avoids_cycle_of_min_corners hH C₁ hmin₁ (j₀ := 0) (by rw [hC₁len]; omega)
      hC₁cor0 hP₁ hP₁0 hP₁w2
    by_cases hk1 : k = 1
    · -- `k = 1`: `0` is the ONLY corner of `C₁`, so `P₁.dropLast ++ C₁.verts` is an alternating
      -- lasso!
      have hnc : ∀ j (hj1 : 1 ≤ j) (hj2 : j < C₁.verts.length), ¬ C₁.isCorner j hj2 := by
        intro j hj1 hj2 hcj
        have h0_in : (⟨0, by rw [hC₁len]; omega⟩ : Fin C₁.verts.length) ∈ C₁.corners :=
          (SimpleCycle.mem_corners_iff C₁).mpr hC₁cor0
        have hj_in : (⟨j, hj2⟩ : Fin C₁.verts.length) ∈ C₁.corners :=
          (SimpleCycle.mem_corners_iff C₁).mpr hcj
        have hpair : ({⟨0, by rw [hC₁len]; omega⟩, ⟨j, hj2⟩} : Finset (Fin C₁.verts.length)) ⊆
            C₁.corners := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact h0_in
          · exact Finset.mem_singleton.mp ha' ▸ hj_in
        have h2le := Finset.card_le_card hpair
        rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at h2le
        rw [C₁.cornerCount_eq] at hC₁cnt; omega
      have hw01 : H.weight (C₁.verts[0]'(by rw [hC₁len]; omega))
          (C₁.verts[1]'(by rw [hC₁len]; omega)) = 1 := by
        have := ((SimpleCycle.isCorner_iff C₁ _).mp hC₁cor0).2
        simp only [SimpleCycle.nextIdx_eq, Nat.zero_add, hC₁len,
          Nat.mod_eq_of_lt (by omega : 1 < C.verts.length)] at this
        exact this
      apply hH_noL
      exact hasAlternatingLasso_of_tail_and_cycle hH C₁ hP₁ hP₁0 hP₁disj
        (by rw [hP₁w2, hw01]; omega) hnc
    · -- `k ≥ 2`: reduce `cornerCount` via a single-soliton burst along the first corner-to-corner
      -- arc, contradicting minimality of `k`.
      obtain ⟨bQ, H', C', hbQlen, hbQfor, hH'res, hlt⟩ :=
        exists_fewer_corners_of_two_corners hH hH_noL C₁ hmin₁ hC₁cor0 (by omega)
          hP₁ hP₁0 hP₁w2 hP₁disj
      have hbQ_mem : bQ ∈ B₁ := ⟨hbQlen, (isBurstFor_of_graph_eq hH_g).mp hbQfor⟩
      have hH'_st : H' ∈ states G B₁ := mem_states_of_mem_result hH_st hbQ_mem hH'res
      exact Nat.find_min hex (by omega : C'.cornerCount < k) ⟨H', hH'_st, C', rfl⟩

end Papers.arxiv_2409_06969

end
