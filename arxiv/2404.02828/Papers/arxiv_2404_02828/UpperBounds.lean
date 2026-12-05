module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02828.ReturnCheckpoints

/-!
# Section 2: Upper Bounds for Generalized Camels (Theorems 2.1 and 2.2)

This module formalizes Theorems 2.1 and 2.2 of Michiel de Bondt,
*"A camel with a less strict diet"*, Section 2:

* **Theorem 2.1** (`one_way_upper_bound`): In the one-way trip variant with back capacity $B \ge 1$
  and $N \ge B + 1$ bananas, the camel cannot penetrate farther than
  $p_B^{-1}\!\left(\frac{2N - 2 - B}{B}\right) + B + 1$ miles into the desert.
* **Theorem 2.2** (`round_trip_upper_bound` and `theorem_2_2_misprint_counterexample`): In the
  round-trip variant with $N \ge B$, the camel cannot penetrate farther than
  $p_B^{-1}(N/B) + B/2$ miles into the desert, together with an explicit counterexample at
  $B = 2, N = 4$ showing that the $p_1^{-1}(N/B) + B/2$ formula displayed in Theorem 2.2 is a
  typographical misprint for $p_B^{-1}(N/B) + B/2$.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### One-way trip upper bound -/

private lemma CamelTrace.eatenCount_append {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (t₁ : CamelTrace B s₁ s₂) (t₂ : CamelTrace B s₂ s₃) :
    (t₁.append t₂).eatenCount = t₁.eatenCount + t₂.eatenCount := by
  induction t₁ with
  | nil _ => simp [CamelTrace.append_nil, CamelTrace.eatenCount_nil]
  | cons h t₁ ih => simp [CamelTrace.append_cons, CamelTrace.eatenCount_cons, ih, add_assoc]

private lemma CamelTrace.eatenCount_eq_zero_of_split {B : ℕ} {a b c : CamelState}
    (t₁ : CamelTrace B a b) (t₂ : CamelTrace B b c)
    (he : (t₁.append t₂).eatenCount = 0) :
    t₁.eatenCount = 0 ∧ t₂.eatenCount = 0 := by
  rw [CamelTrace.eatenCount_append] at he
  omega

private lemma exists_split_eaten_tail_unit {B : ℕ} {a b : CamelState}
    (hv : a.Valid B) (t : CamelTrace B a b) (m : ℕ) (hm1 : 1 ≤ m)
    (hm2 : m + 1 ≤ t.eatenCount) (hb_st : b.stomach = 0) :
    ∃ (sp : CamelState) (_t_head : CamelTrace B a sp) (t_tail : CamelTrace B sp b),
      sp.stomach = 1 ∧ t_tail.eatenCount = m ∧ t_tail.walkDist = (m : ℝ) + 1 := by
  rcases exists_split_eaten_tail (t := t) (m + 1) (by omega) hm2 with
    ⟨sa, sb, t₁, heat, t₂, h_eat, hsb_st, he2, _⟩
  have he2_m : t₂.eatenCount = m := by omega
  have hv_sa := t₁.valid hv
  have hv_sb := heat.valid hv_sa
  have hsb_le2 : sb.stomach ≤ 2 := hv_sb.2.2.1
  have hsb_ge1 : 1 ≤ sb.stomach := by linarith [hv_sa.2.1]
  have hwd2 : t₂.walkDist = sb.stomach + (m : ℝ) := by
    have hf := t₂.totalFuel_eq
    have hb := t₂.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def, hb_st, zero_add] at hf
    have : (b.totalBananas : ℝ) + (m : ℝ) = (sb.totalBananas : ℝ) := by
      rw [← he2_m]; exact_mod_cast hb
    linarith
  have hd_le : sb.stomach - 1 ≤ t₂.walkDist := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  rcases exists_split_walkDist_le_first_eat hv_sb t₂ (sub_nonneg.mpr hsb_ge1) hd_le le_rfl with
    ⟨sp, t₂a, t₂b, hd2a, hd2b, hsp_st⟩
  have hsp1 : sp.stomach = 1 := by linarith
  have he2a : t₂a.eatenCount = 0 := by
    by_contra hne
    have he1 : 1 ≤ t₂a.eatenCount := Nat.pos_of_ne_zero hne
    rcases exists_eat_split_of_eatenCount_pos hv_sb.2.1 t₂a he1 with
      ⟨sx, _, trx, hex, _, hex0, he_hex, _, hwd_x, hst_next⟩
    have hf := trx.totalFuel_eq
    have hb := trx.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def] at hf
    have : sx.totalBananas = sb.totalBananas := by omega
    have hst_sx : sx.stomach = sb.stomach - trx.walkDist := by
      have : (sx.totalBananas : ℝ) = (sb.totalBananas : ℝ) := by exact_mod_cast this
      linarith
    have hsx_le1 : sx.stomach ≤ 1 := by
      cases hex with
      | eatFromBack hst _ => exact hst
      | eatFromStock hst _ => exact hst
      | drop _ _ => simp at he_hex
      | pickUp _ _ _ => simp at he_hex
      | walk _ _ _ => simp at he_hex
    have htr_le : sb.stomach - 1 ≤ trx.walkDist := by linarith
    have hf_x := t₂a.totalFuel_eq
    have hb_x := t₂a.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def, hsp1, hd2a] at hf_x
    have hsp_ban : (sp.totalBananas : ℝ) + (t₂a.eatenCount : ℝ) = (sb.totalBananas : ℝ) := by
      exact_mod_cast hb_x
    have : (t₂a.eatenCount : ℝ) = 0 := by linarith
    have : t₂a.eatenCount = 0 := by exact_mod_cast this
    omega
  have he2b : t₂b.eatenCount = m := by
    have hf2b := t₂b.totalFuel_eq
    have hb2b := t₂b.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def, hsp1, hb_st, zero_add] at hf2b
    have hf_2 := t₂.totalFuel_eq
    have hb_2 := t₂.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def, hb_st, zero_add] at hf_2
    have hf2a := t₂a.totalFuel_eq
    have hb2a := t₂a.totalBananas_sub_eatenCount
    simp only [CamelState.totalFuel_def, hsp1, hd2a] at hf2a
    have h1 : (sp.totalBananas : ℝ) = (sb.totalBananas : ℝ) := by
      have : (sp.totalBananas : ℝ) + (t₂a.eatenCount : ℝ) = (sb.totalBananas : ℝ) := by
        exact_mod_cast hb2a
      rw [he2a] at this; linarith
    have h2 : (b.totalBananas : ℝ) + (t₂b.eatenCount : ℝ) = (sp.totalBananas : ℝ) := by
      exact_mod_cast hb2b
    have : (t₂b.eatenCount : ℝ) = (m : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨sp, (t₁.append (.cons heat (.nil sb))).append t₂a, t₂b, hsp1, he2b, ?_⟩
  linarith

private noncomputable def zeroStomachTail {B : ℕ} (s : CamelState) (hv : s.Valid B) :
    Σ s' : CamelState, CamelTrace B s s' ×' (s'.pos = s.pos ∧ s'.stomach = 0) :=
  let δ := s.stomach
  let hpos : 0 ≤ s.pos := hv.1
  let hδ0 : 0 ≤ δ := hv.2.1
  let hmid_pos : 0 ≤ s.pos + δ / 2 := by linarith
  let hd1 : |(s.pos + δ / 2) - s.pos| ≤ s.stomach := by
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  let sm : CamelState :=
    { s with pos := s.pos + δ / 2, stomach := s.stomach - |(s.pos + δ / 2) - s.pos| }
  let hd2 : |s.pos - sm.pos| ≤ sm.stomach := by
    have h2 : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [h2, abs_neg, abs_of_nonneg (by linarith)]
    dsimp [sm]
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  let s' : CamelState := { sm with pos := s.pos, stomach := sm.stomach - |s.pos - sm.pos| }
  have hs'p : s'.pos = s.pos := rfl
  have hs'st : s'.stomach = 0 := by
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    have h2 : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    simp only [s', sm, h1, h2, abs_neg, abs_of_nonneg (by linarith : 0 ≤ δ / 2)]
    ring
  ⟨s', ⟨.cons (.walk s (s.pos + δ / 2) hmid_pos hd1) (.cons (.walk sm s.pos hpos hd2) (.nil s')),
    ⟨hs'p, hs'st⟩⟩⟩

/-- In the one-way trip variant with back capacity $B \ge 1$ and $N \ge B + 1$ bananas,
the camel cannot penetrate farther than $p_B^{-1}\!\left(\frac{2N - 2 - B}{B}\right) + B + 1$
miles into the desert. -/
theorem one_way_upper_bound {B : ℕ} (hB : 0 < B) {N : ℝ} (hN : (B : ℝ) + 1 ≤ N)
    {c : ℝ} (hc : CanReach B N c) :
    c ≤ invPotential B ((2 * N - 2 - (B : ℝ)) / (B : ℝ)) + (B : ℝ) + 1 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let M : ℝ := invPotential B ((2 * N - 2 - (B : ℝ)) / (B : ℝ)) + (B : ℝ) + 1
  have hM_ge : (B : ℝ) + 1 ≤ M := by
    have h1 : 1 ≤ (2 * N - 2 - (B : ℝ)) / (B : ℝ) := by
      rw [le_div_iff₀ hB_pos]
      linarith
    have hinv : 0 ≤ invPotential B ((2 * N - 2 - (B : ℝ)) / (B : ℝ)) := by
      rw [← invPotential_one hB_pos]
      exact invPotential_mono hB_pos (by norm_num) h1
    simp only [M]; linarith
  rcases hc with ⟨s, t, hc_le⟩
  by_cases hshort : t.maxPos ≤ (B : ℝ) + 1
  · exact le_trans hc_le (le_trans hshort hM_ge)
  push Not at hshort
  have hv0 : (initialState N).Valid B := initialState_valid B (by linarith)
  rcases t.exists_split_maxPos with ⟨sc, t_out, _, hsc, _⟩
  have hv_sc := t_out.valid hv0
  let ⟨sc_end, t_burn, hsc_pos, hsc_st⟩ := zeroStomachTail sc hv_sc
  let t_full : CamelTrace B (initialState N) sc_end := t_out.append t_burn
  have hfull_pos : sc_end.pos = t.maxPos := hsc_pos.trans hsc
  have hfull_wd : t.maxPos ≤ t_full.walkDist := by
    have h1 := t_full.end_sub_start_le_walkDist
    have h0 : (initialState N).pos = 0 := rfl
    rw [hfull_pos, h0, sub_zero] at h1
    exact le_trans (le_abs_self _) h1
  have he_ge : B + 1 ≤ t_full.eatenCount := by
    have hf := t_full.totalFuel_eq
    have hb := t_full.totalBananas_sub_eatenCount
    rw [initialState_totalFuel] at hf
    simp only [CamelState.totalFuel_def, hsc_st, zero_add] at hf
    have hb0 : (initialState N).totalBananas = ⌊N⌋₊ := by
      simp [CamelState.totalBananas_def, CamelState.totalStocks_def, Finsupp.sum_single_index]
    rw [hb0] at hb
    have hlt1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    have hcast : (sc_end.totalBananas : ℝ) + (t_full.eatenCount : ℝ) = (⌊N⌋₊ : ℝ) := by
      exact_mod_cast hb
    have he_real : (B : ℝ) < (t_full.eatenCount : ℝ) := by linarith
    have : B < t_full.eatenCount := by exact_mod_cast he_real
    omega
  rcases exists_split_eaten_tail_unit hv0 t_full B hB he_ge hsc_st with
    ⟨sp, t_head, t_tail, hsp1, he_tail, hwd_tail⟩
  have hv_sp : sp.Valid B := t_head.valid hv0
  rcases exists_eaten_min_pos t_tail (by omega : 1 ≤ t_tail.eatenCount) with
    ⟨y, h_all, sy, t_ta, t_tb, hsy, hwd_tab, _, _⟩
  have hy_nonneg : 0 ≤ y := hsy ▸ (t_ta.valid hv_sp).1
  let u : ℝ := min sp.pos y
  have hu_nonneg : 0 ≤ u := le_min hv_sp.1 hy_nonneg
  have htr_init : truncateState u (initialState N) = initialState N :=
    truncateState_initialState hu_nonneg
  have htr_trace : CamelTrace B (initialState N) (truncateState u sp) :=
    htr_init ▸ truncateTrace hu_nonneg hv0 t_head
  have hpot_head := statePotential_le_at_unit_stomach hB (by linarith) htr_trace hsp1
  have hpot_tr := statePotential_truncate_ge_of_eaten hB t_tail h_all
    (min_le_right _ _) (min_le_left _ _)
  rw [he_tail] at hpot_tr
  have hpot_u : ((B : ℝ) / 2) * potential B u ≤ N - 1 - (B : ℝ) / 2 := by nlinarith
  have hu_le_inv : u ≤ invPotential B ((2 * N - 2 - (B : ℝ)) / (B : ℝ)) := by
    rw [le_invPotential_iff hB_pos u (div_pos (by linarith) hB_pos), le_div_iff₀ hB_pos]
    linarith
  have hmax_le_u : t.maxPos ≤ u + (B : ℝ) + 1 := by
    rcases le_or_gt sp.pos y with hxy | hyx
    · have hu_eq : u = sp.pos := min_eq_left hxy
      have h1 := t_tail.end_sub_start_le_walkDist
      rw [hfull_pos] at h1
      have h2 : t.maxPos - sp.pos ≤ t_tail.walkDist := le_trans (le_abs_self _) h1
      linarith
    · have hu_eq : u = y := min_eq_right (le_of_lt hyx)
      have h1 := t_tb.end_sub_start_le_walkDist
      rw [hfull_pos, hsy] at h1
      have h2 : t.maxPos - y ≤ t_tb.walkDist := le_trans (le_abs_self _) h1
      linarith [t_ta.walkDist_nonneg]
  simp only [M] at *
  linarith

/-! ### Theorem 2.2: Round-trip upper bound and misprint counterexample -/

/-- In the round-trip variant with back capacity $B \ge 1$ and $N \ge B$ bananas, the camel cannot
penetrate farther than $p_B^{-1}(N/B) + B/2$ miles into the desert (correcting the typographical
misprint $p_1^{-1}$ in the displayed statement of Theorem 2.2 of the source paper). -/
theorem round_trip_upper_bound {B : ℕ} (hB : 0 < B) {N : ℝ} (hN : (B : ℝ) ≤ N)
    {c : ℝ} (hc : CanRoundTrip B N c) :
    c ≤ invPotential B (N / (B : ℝ)) + (B : ℝ) / 2 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  let M : ℝ := invPotential B (N / (B : ℝ)) + (B : ℝ) / 2
  rcases hc with ⟨s, t, hs_pos, hc_le⟩
  have hv0 : (initialState N).Valid B := initialState_valid B (by linarith)
  have hv_s : s.Valid B := t.valid hv0
  by_cases hN2 : N ≤ (B : ℝ) + 2
  · have hlin : invPotential B (N / (B : ℝ)) = ((B : ℝ) / 2) * (N / (B : ℝ) - 1) := by
      refine invPotential_linear_base hB_pos ((le_div_iff₀ hB_pos).mpr (by linarith)) ?_
      rw [div_le_iff₀ hB_pos]
      have : (1 + 2 / (B : ℝ)) * (B : ℝ) = (B : ℝ) + 2 := by
        field_simp [ne_of_gt hB_pos]
      linarith
    have hM_eq : M = N / 2 := by
      simp only [M, hlin]
      field_simp [ne_of_gt hB_pos]
      ring
    rcases t.exists_split_maxPos with ⟨sc, t_out, t_ret, hsc, hwd_sp⟩
    have h1 := t_out.end_sub_start_le_walkDist
    have h0 : (initialState N).pos = 0 := rfl
    rw [hsc, h0, sub_zero] at h1
    have hout_ge : t.maxPos ≤ t_out.walkDist := le_trans (le_abs_self _) h1
    have h2 := t_ret.end_sub_start_le_walkDist
    rw [hs_pos, hsc, zero_sub, abs_neg] at h2
    have hret_ge : t.maxPos ≤ t_ret.walkDist := le_trans (le_abs_self _) h2
    have hfuel := t.totalFuel_eq
    rw [initialState_totalFuel] at hfuel
    have hs_fuel : 0 ≤ s.totalFuel := by
      rw [CamelState.totalFuel_def]
      exact add_nonneg hv_s.2.1 (Nat.cast_nonneg _)
    change c ≤ M
    linarith
  push Not at hN2
  have hM_ge : (B : ℝ) / 2 + 1 ≤ M := by
    have h1 : 1 + 2 / (B : ℝ) ≤ N / (B : ℝ) := by
      rw [le_div_iff₀ hB_pos]
      have : (1 + 2 / (B : ℝ)) * (B : ℝ) = (B : ℝ) + 2 := by
        field_simp [ne_of_gt hB_pos]
      linarith
    have hinv : 1 ≤ invPotential B (N / (B : ℝ)) := by
      have h1_eq : (1 : ℝ) = invPotential B (potential B 1) :=
        (invPotential_potential hB_pos 1).symm
      rw [h1_eq, potential_one (B : ℝ)]
      exact invPotential_mono hB_pos (by positivity) h1
    simp only [M]; linarith
  by_cases hshort : t.maxPos ≤ (B : ℝ) / 2 + 1
  · exact le_trans hc_le (le_trans hshort hM_ge)
  push Not at hshort
  let T : ℝ := t.maxPos
  rcases exists_split_maxPos_ret t with ⟨sc, t_out, t_ret, hsc, _, hret_max⟩
  have hv_sc : sc.Valid B := t_out.valid hv0
  have hsc_pos : sc.pos = T := hsc
  rcases exists_return_checkpoint_near_half hB hv_sc t_ret hs_pos (by linarith)
      (by linarith) with
    ⟨sz, t_cz, t_zs, hsz1, hsz_ge, hsz_le, hcz_ge, hcz_sum⟩
  let d₀ : ℝ :=
    if t_cz.walkDist + (T - sz.pos) < (B : ℝ) then (T - sz.pos) + 1
    else min ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos))
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hd0_ge1 : 1 ≤ d₀ := by
    simp only [d₀]
    split_ifs
    · linarith
    · exact le_min (by linarith) (by linarith)
  have hcz_ge_dist : T - sz.pos ≤ t_cz.walkDist := by
    have h1 := t_cz.end_sub_start_le_walkDist
    rw [hsc_pos] at h1
    have : T - sz.pos ≤ |sz.pos - T| := by rw [abs_sub_comm]; exact le_abs_self _
    exact le_trans this h1
  have hd0_lt_T : d₀ < T := by
    simp only [d₀]
    split_ifs with hlt
    · linarith
    · have hmin : min ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos)) ≤ (B : ℝ) / 2 + 1 := by
        linarith [min_le_left ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos)),
          min_le_right ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos))]
      linarith
  have hTout_wd : T ≤ t_out.walkDist := by
    have h1 := t_out.end_sub_start_le_walkDist
    have h0 : (initialState N).pos = 0 := rfl
    rw [hsc_pos, h0, sub_zero] at h1
    exact le_trans (le_abs_self _) h1
  have hst0 : (initialState N).stomach ≤ 1 := by
    simp only [initialState_stomach]
    linarith [Nat.lt_floor_add_one N]
  rcases exists_unit_stomach_window_of_walkDist hv0 t_out hst0 hd0_ge1
      (le_trans (le_of_lt hd0_lt_T) hTout_wd) with
    ⟨sx, t_0x, t_xc, hsx1, hxc_gt, hxc_le⟩
  have hv_sx : sx.Valid B := t_0x.valid hv0
  have hv_sz : sz.Valid B := (t_xc.append t_cz).valid hv_sx
  let t_xz : CamelTrace B sx sz := t_xc.append t_cz
  have hxz_wd : t_xz.walkDist = t_xc.walkDist + t_cz.walkDist := CamelTrace.walkDist_append _ _
  have hxz_fuel := t_xz.totalFuel_eq
  simp only [CamelState.totalFuel_def, hsx1, hsz1, hxz_wd] at hxz_fuel
  have hban_xz := t_xz.totalBananas_sub_eatenCount
  have hwd_eq_eaten : t_xz.walkDist = (t_xz.eatenCount : ℝ) := by
    have : (sz.totalBananas : ℝ) + (t_xz.eatenCount : ℝ) = (sx.totalBananas : ℝ) := by
      exact_mod_cast hban_xz
    linarith
  have hk_ge_B : B ≤ t_xz.eatenCount := by
    have hk_gt : (B : ℝ) - 1 < (t_xz.eatenCount : ℝ) := by
      simp only [d₀] at hxc_gt
      split_ifs at hxc_gt with hlt
      · linarith
      · rcases min_cases ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hxc_gt; linarith
        · rw [hm] at hxc_gt; linarith
    have hk_nat : B - 1 < t_xz.eatenCount := by
      have : ((B - 1 : ℕ) : ℝ) < (t_xz.eatenCount : ℝ) := by
        rw [Nat.cast_sub hB, Nat.cast_one]
        exact hk_gt
      exact Nat.cast_lt.mp this
    omega
  have hd0_le_1 : d₀ ≤ (T - sz.pos) + 1 := by
    simp only [d₀]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hd0_le_B1 : d₀ ≤ (B : ℝ) + 1 - (T - sz.pos) := by
    simp only [d₀]
    split_ifs with hlt
    · linarith
    · exact min_le_right _ _
  have htrace_ge : TraceAll (fun q ↦ sz.pos - 1 ≤ q.pos) t_xz := by
    refine TraceAll.append ?_ hcz_ge
    exact t_xc.traceAll_of_end_walkDist_le (by rw [hsc_pos]; linarith)
  have htrace_sum : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ (B : ℝ) + 1) t_xz := by
    refine TraceAll.append ?_ ?_
    · apply t_xc.traceAll_of_splits
      intro q ta tb hwd_ab
      have h1 := tb.end_sub_start_le_walkDist
      rw [hsc_pos] at h1
      have hTq : T - q.pos ≤ tb.walkDist := by
        have : T - q.pos ≤ |T - q.pos| := le_abs_self _
        exact le_trans this h1
      linarith [ta.walkDist_nonneg]
    · exact TraceAll.mono (fun q hq ↦ by linarith) hcz_sum
  rcases t_xz.allBananas_mapDomain_of_traceAll (sz.pos - 1) htrace_ge with
    ⟨e0, he0_le, he0_sum, he0_sup, hmap_xz⟩
  have he0_ne : e0.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    subst hemp
    simp at he0_sum
    omega
  let y : ℝ := e0.support.min' he0_ne
  rcases he0_sup y (Finset.min'_mem e0.support he0_ne) with ⟨sy, t_x1, hsy, hpfx_x1⟩
  have hy_nonneg : 0 ≤ y := hsy ▸ (t_x1.valid hv_sx).1
  have hy_ge_sz1 : sz.pos - 1 ≤ y := hsy ▸ htrace_ge.of_isTracePrefix hpfx_x1
  have hy_sum_le : (T - y) + (T - sz.pos) ≤ (B : ℝ) + 1 :=
    hsy ▸ htrace_sum.of_isTracePrefix hpfx_x1
  have hsx_ge_sz1 : sz.pos - 1 ≤ sx.pos := htrace_ge.start
  have hsx_sum_le : (T - sx.pos) + (T - sz.pos) ≤ (B : ℝ) + 1 := htrace_sum.start
  let u : ℝ := min sx.pos (min y sz.pos)
  have hu_nonneg : 0 ≤ u := le_min hv_sx.1 (le_min hy_nonneg hv_sz.1)
  have hu_le_x : u ≤ sx.pos := min_le_left _ _
  have hu_le_y : u ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_le_z : u ≤ sz.pos := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsz_sub_u : sz.pos - 1 ≤ u := le_min hsx_ge_sz1 (le_min hy_ge_sz1 (by linarith))
  have htr_init : truncateState u (initialState N) = initialState N :=
    truncateState_initialState hu_nonneg
  have htr_sx : CamelTrace B (initialState N) (truncateState u sx) :=
    htr_init ▸ truncateTrace hu_nonneg hv0 t_0x
  have hpot_u_upper := statePotential_le_at_unit_stomach hB (by linarith) htr_sx hsx1
  have h_e0_single : Finsupp.single u t_xz.eatenCount ≤ (truncateState u sx).allBananas := by
    have hmap_le : e0.mapDomain (fun v ↦ min v u) ≤ (truncateState u sx).allBananas := by
      rw [CamelState.allBananas_truncateState]
      have hsp : sx.allBananas = e0 + (sx.allBananas - e0) := (add_tsub_cancel_of_le he0_le).symm
      conv_rhs => rw [hsp, Finsupp.mapDomain_add]
      exact le_self_add
    have hmap_eq : e0.mapDomain (fun v ↦ min v u) = Finsupp.single u t_xz.eatenCount := by
      have hconst : e0.mapDomain (fun v ↦ min v u) = e0.mapDomain (fun _ ↦ u) := by
        apply Finsupp.mapDomain_congr
        intro q hq
        exact min_eq_right (le_trans hu_le_y (Finset.min'_le e0.support q hq))
      rw [hconst]
      ext w
      rw [Finsupp.mapDomain_apply]
      by_cases hw : w = u
      · subst hw
        simp only [Finsupp.single_eq_same, ← he0_sum, Finsupp.sum]
      · simp [hw]
    rwa [hmap_eq] at hmap_le
  have hpot_u_lower :
      ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u ≤
      statePotential B (truncateState u sx) := by
    have h1 := CamelState.statePotential_ge_of_sub_allBananas hB h_e0_single
    rw [Finsupp.sum_single_index (by simp), truncateState_pos, min_eq_right hu_le_x] at h1
    linarith
  have hpot_u_le : ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u ≤ N - 1 - (B : ℝ) / 2 :=
    le_trans hpot_u_lower hpot_u_upper
  have hpot_sum : ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u +
      ((B : ℝ) / 2) * potential B sz.pos ≤ N := by
    by_cases hsz_le1 : sz.pos ≤ 1
    · have hp1 : potential B sz.pos ≤ 1 + 2 / (B : ℝ) := by
        have h1 : potential B sz.pos ≤ potential B 1 := potential_mono hB_pos hsz_le1
        rw [potential_one (B : ℝ)] at h1
        exact h1
      have hsimp : ((B : ℝ) / 2) * (1 + 2 / (B : ℝ)) = 1 + (B : ℝ) / 2 := by
        field_simp [ne_of_gt hB_pos]; ring
      have hmul : ((B : ℝ) / 2) * potential B sz.pos ≤ 1 + (B : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ (B : ℝ) / 2)
        linarith
      linarith
    · push Not at hsz_le1
      have hlevel_chain := round_trip_level_sum hB hv_sz hs_pos t_zs hsz1 hsz_le1
      have htrunc_ge_both :
          ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u +
          (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) ≤
          statePotential B (truncateState u sx) := by
        have hsplit_sx :
            (sx.allBananas.sum fun x k ↦ (k : ℝ) * potential B (min x u)) ≥
            (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) +
            (t_xz.eatenCount : ℝ) * potential B u := by
          have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) :=
            (add_tsub_cancel_of_le he0_le).symm
          have hrem_map :
              (sx.allBananas - e0).mapDomain (fun v ↦ min v (sz.pos - 1)) =
              sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1)) := by
            have h1 := hmap_xz
            conv_lhs at h1 => rw [Finsupp.mapDomain_add, add_comm]
            conv_rhs at h1 => rw [hsub_sx, Finsupp.mapDomain_add]
            exact (add_left_cancel h1).symm
          have hrem_sum :
              ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) =
              sz.allBananas.sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1)) := by
            have h1 := congrArg
              (fun f : ℝ →₀ ℕ ↦ f.sum fun z k ↦ (k : ℝ) * potential B z) hrem_map
            rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
              Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
                (fun _ _ _ ↦ by push_cast; ring)] at h1
            exact h1
          conv_lhs => rw [hsub_sx]
          rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
          have he1 :
              (t_xz.eatenCount : ℝ) * potential B u ≤
              e0.sum fun x k ↦ (k : ℝ) * potential B (min x u) := by
            have h1 :
                e0.sum (fun _ k ↦ (k : ℝ) * potential B u) ≤
                e0.sum (fun x k ↦ (k : ℝ) * potential B (min x u)) := by
              apply Finsupp.sum_le_sum
              intro x hx
              have hle : u ≤ min x u := le_min (le_trans hu_le_y (Finset.min'_le _ _ hx)) le_rfl
              exact mul_le_mul_of_nonneg_left (potential_mono hB_pos hle) (Nat.cast_nonneg _)
            rw [← Finsupp.sum_mul, ← Nat.cast_finsupp_sum, he0_sum] at h1
            exact h1
          have hrem1 :
              ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential B (min x (sz.pos - 1))) ≤
              (sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential B (min x u) := by
            apply Finsupp.sum_le_sum
            intro x _
            have hle : min x (sz.pos - 1) ≤ min x u := min_le_min_left x hsz_sub_u
            exact mul_le_mul_of_nonneg_left (potential_mono hB_pos hle) (Nat.cast_nonneg _)
          linarith
        rw [CamelState.statePotential_eq_allBananas, CamelState.allBananas_truncateState,
          Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
          truncateState_pos, min_eq_right hu_le_x]
        linarith
      linarith [hpot_u_upper, htrunc_ge_both, hlevel_chain]
  have hB_pot : (B : ℝ) * potential B (T - (B : ℝ) / 2) ≤ N := by
    rcases eq_or_lt_of_le hk_ge_B with hkB_eq | hkB_gt
    · have hkB : t_xz.eatenCount = B := hkB_eq.symm
      have hk_cast : (t_xz.eatenCount : ℝ) = (B : ℝ) := by exact_mod_cast hkB
      have hif_lt : t_cz.walkDist + (T - sz.pos) < (B : ℝ) := by
        by_contra hge
        push Not at hge
        have hd0_eq : d₀ = min ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos)) := by
          simp only [d₀, ite_eq_right_iff]
          intro hlt
          linarith
        rw [hd0_eq] at hxc_gt
        rcases min_cases ((T - sz.pos) + 1) ((B : ℝ) + 1 - (T - sz.pos)) with
          ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hxc_gt; linarith
        · rw [hm] at hxc_gt; linarith
      have htrace_B : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ (B : ℝ)) t_xz := by
        refine TraceAll.append ?_ ?_
        · apply t_xc.traceAll_of_splits
          intro q ta tb hwd_ab
          have h1 := tb.end_sub_start_le_walkDist
          rw [hsc_pos] at h1
          have hTq : T - q.pos ≤ tb.walkDist := by
            have : T - q.pos ≤ |T - q.pos| := le_abs_self _
            exact le_trans this h1
          linarith [ta.walkDist_nonneg]
        · apply t_cz.traceAll_of_splits
          intro q ta tb hwd_ab
          have h1 := ta.end_sub_start_le_walkDist
          rw [hsc_pos] at h1
          have hTq : T - q.pos ≤ ta.walkDist := by
            have : T - q.pos ≤ |q.pos - T| := by rw [abs_sub_comm]; exact le_abs_self _
            exact le_trans this h1
          linarith [tb.walkDist_nonneg]
      have hsx_B : (T - sx.pos) + (T - sz.pos) ≤ (B : ℝ) := htrace_B.start
      have hy_B : (T - y) + (T - sz.pos) ≤ (B : ℝ) := hsy ▸ htrace_B.of_isTracePrefix hpfx_x1
      have hsz_B : (T - sz.pos) + (T - sz.pos) ≤ (B : ℝ) := by linarith
      have hu_B : (T - u) + (T - sz.pos) ≤ (B : ℝ) := by
        simp only [u, min_def]
        split_ifs <;> linarith
      have h1 : T - (B : ℝ) / 2 ≤ (u + sz.pos) / 2 := by linarith
      have hjen := potential_jensen_two hB_pos u sz.pos
      have hmono := potential_mono hB_pos h1
      calc (B : ℝ) * potential B (T - (B : ℝ) / 2)
          ≤ (B : ℝ) * potential B ((u + sz.pos) / 2) :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt hB_pos)
        _ ≤ (B : ℝ) * ((potential B u + potential B sz.pos) / 2) :=
            mul_le_mul_of_nonneg_left hjen (le_of_lt hB_pos)
        _ = ((B : ℝ) - (B : ℝ) / 2) * potential B u + ((B : ℝ) / 2) * potential B sz.pos := by
            ring
        _ ≤ N := by rwa [hk_cast] at hpot_sum
    · have hk_ge1 : (B : ℝ) + 1 ≤ (t_xz.eatenCount : ℝ) := by
        exact_mod_cast (show B + 1 ≤ t_xz.eatenCount by omega)
      have hsz_sum_le : (T - sz.pos) + (T - sz.pos) ≤ (B : ℝ) + 1 := by linarith
      have hu_sum_le : (T - u) + (T - sz.pos) ≤ (B : ℝ) + 1 := by
        simp only [u, min_def]
        split_ifs <;> linarith
      have hadd1 := potential_add_one hB_pos u
      have hstep_eq : ((B : ℝ) + 1 - (B : ℝ) / 2) * potential B u =
          ((B : ℝ) / 2) * potential B (u + 1) := by
        rw [hadd1]; field_simp [ne_of_gt hB_pos]; ring
      have hpot_le_k :
          ((B : ℝ) + 1 - (B : ℝ) / 2) * potential B u ≤
          ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u :=
        mul_le_mul_of_nonneg_right (by linarith) (potential_nonneg hB_pos u)
      have h1 : T - (B : ℝ) / 2 ≤ (u + 1 + sz.pos) / 2 := by linarith
      have hjen := potential_jensen_two hB_pos (u + 1) sz.pos
      have hmono := potential_mono hB_pos h1
      calc (B : ℝ) * potential B (T - (B : ℝ) / 2)
          ≤ (B : ℝ) * potential B ((u + 1 + sz.pos) / 2) :=
            mul_le_mul_of_nonneg_left hmono (le_of_lt hB_pos)
        _ ≤ (B : ℝ) * ((potential B (u + 1) + potential B sz.pos) / 2) :=
            mul_le_mul_of_nonneg_left hjen (le_of_lt hB_pos)
        _ = ((B : ℝ) / 2) * potential B (u + 1) + ((B : ℝ) / 2) * potential B sz.pos := by
            ring
        _ = ((B : ℝ) + 1 - (B : ℝ) / 2) * potential B u +
              ((B : ℝ) / 2) * potential B sz.pos := by
            linarith [hstep_eq]
        _ ≤ ((t_xz.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u +
              ((B : ℝ) / 2) * potential B sz.pos := by
            linarith [hpot_le_k]
        _ ≤ N := hpot_sum
  have hc_le_M : T ≤ M := by
    have hposN : (0 : ℝ) < N / (B : ℝ) := div_pos (by linarith) hB_pos
    have h1 : T - (B : ℝ) / 2 ≤ invPotential B (N / (B : ℝ)) := by
      rw [le_invPotential_iff hB_pos _ hposN, le_div_iff₀ hB_pos]
      linarith [hB_pot]
    simp only [M]; linarith
  exact le_trans hc_le hc_le_M


/-- Explicit counterexample at $B = 2$ and $N = 4$ showing that the formula $p_1^{-1}(N/B) + B/2$
yields $3/2$, whereas round-trip penetration $c = 2$ is achievable ($2 > 3/2$). -/
theorem theorem_2_2_misprint_counterexample :
    CanRoundTrip 2 4 2 ∧
    invPotential 1 ((4 : ℝ) / 2) + (2 : ℝ) / 2 < 2 := by
  refine ⟨?_, ?_⟩
  · let s₀ : CamelState := initialState 4
    have hs₀_st : s₀.stomach = 0 := by simp [s₀]
    have hs₀_stocks : s₀.stocks = Finsupp.single 0 4 := by simp [s₀]
    have hs₀_0 : 1 ≤ s₀.stocks 0 := by simp [hs₀_stocks]
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single 0 1 }
    let step1 : CamelStep 2 s₀ s₁ :=
      CamelStep.eatFromStock s₀ (by linarith) hs₀_0
    have hs₁_st : s₁.stomach = 1 := by simp [s₁, hs₀_st]
    have hs₁_0 : 1 ≤ s₁.stocks 0 := by
      simp only [s₁, hs₀_stocks, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single 0 1 }
    let step2 : CamelStep 2 s₁ s₂ :=
      CamelStep.eatFromStock s₁ (by linarith) hs₁_0
    have hs₂_st : s₂.stomach = 2 := by simp [s₂, hs₁_st]; norm_num
    have hs₂_0 : 2 ≤ s₂.stocks 0 := by
      simp only [s₂, s₁, hs₀_stocks, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    let s₃ : CamelState :=
      { s₂ with back := s₂.back + 2, stocks := s₂.stocks - Finsupp.single 0 2 }
    let step3 : CamelStep 2 s₂ s₃ :=
      CamelStep.pickUp s₂ 2 (by simp [s₂, s₁, s₀]) hs₂_0
    have hs₃_pos : s₃.pos = 0 := by simp [s₃, s₂, s₁, s₀]
    have hs₃_st : s₃.stomach = 2 := hs₂_st
    have hs₃_back : s₃.back = 2 := by simp [s₃, s₂, s₁, s₀]
    let s₄ : CamelState :=
      { s₃ with pos := 1, stomach := s₃.stomach - |(1 : ℝ) - s₃.pos| }
    let step4 : CamelStep 2 s₃ s₄ :=
      CamelStep.walk s₃ 1 zero_le_one (by simp [hs₃_pos, hs₃_st])
    have hs₄_pos : s₄.pos = 1 := rfl
    have hs₄_st : s₄.stomach = 1 := by simp [s₄, hs₃_pos, hs₃_st]; norm_num
    have hs₄_back : s₄.back = 2 := hs₃_back
    let s₅ : CamelState :=
      { s₄ with back := s₄.back - 1, stocks := s₄.stocks + Finsupp.single 1 1 }
    let step5 : CamelStep 2 s₄ s₅ :=
      CamelStep.drop s₄ 1 (by omega)
    have hs₅_pos : s₅.pos = 1 := rfl
    have hs₅_st : s₅.stomach = 1 := hs₄_st
    have hs₅_back : s₅.back = 1 := by simp [s₅, hs₄_back]
    let s₆ : CamelState :=
      { s₅ with stomach := s₅.stomach + 1, back := s₅.back - 1 }
    let step6 : CamelStep 2 s₅ s₆ :=
      CamelStep.eatFromBack s₅ (by linarith) (by omega)
    have hs₆_pos : s₆.pos = 1 := rfl
    have hs₆_st : s₆.stomach = 2 := by simp [s₆, hs₅_st]; norm_num
    let s₇ : CamelState :=
      { s₆ with pos := 2, stomach := s₆.stomach - |(2 : ℝ) - s₆.pos| }
    let step7 : CamelStep 2 s₆ s₇ :=
      CamelStep.walk s₆ 2 (by norm_num) (by
        rw [hs₆_pos, hs₆_st, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1)]
        norm_num)
    have hs₇_pos : s₇.pos = 2 := rfl
    have hs₇_st : s₇.stomach = 1 := by
      simp only [s₇]
      rw [hs₆_pos, hs₆_st, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 - 1)]
      norm_num
    let s₈ : CamelState :=
      { s₇ with pos := 1, stomach := s₇.stomach - |(1 : ℝ) - s₇.pos| }
    let step8 : CamelStep 2 s₇ s₈ :=
      CamelStep.walk s₇ 1 zero_le_one (by
        rw [hs₇_pos, hs₇_st, abs_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0)]
        norm_num)
    have hs₈_pos : s₈.pos = 1 := rfl
    have hs₈_st : s₈.stomach = 0 := by
      simp only [s₈]
      rw [hs₇_pos, hs₇_st, abs_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0)]
      norm_num
    have hs₈_1 : 1 ≤ s₈.stocks 1 := by
      simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hs₀_stocks]
    let s₉ : CamelState :=
      { s₈ with stomach := s₈.stomach + 1, stocks := s₈.stocks - Finsupp.single 1 1 }
    let step9 : CamelStep 2 s₈ s₉ :=
      CamelStep.eatFromStock s₈ (by linarith) hs₈_1
    have hs₉_pos : s₉.pos = 1 := rfl
    have hs₉_st : s₉.stomach = 1 := by simp [s₉, hs₈_st]
    let s₁₀ : CamelState :=
      { s₉ with pos := 0, stomach := s₉.stomach - |(0 : ℝ) - s₉.pos| }
    let step10 : CamelStep 2 s₉ s₁₀ :=
      CamelStep.walk s₉ 0 le_rfl (by simp [hs₉_pos, hs₉_st])
    let tr : CamelTrace 2 s₀ s₁₀ :=
      .cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5
        (.cons step6 (.cons step7 (.cons step8 (.cons step9 (.cons step10 (.nil s₁₀))))))))))
    refine ⟨s₁₀, tr, rfl, ?_⟩
    simp only [tr, CamelTrace.maxPos_cons, CamelTrace.maxPos_nil, hs₇_pos]
    norm_num
  · have h2 : (4 : ℝ) / 2 = 2 := by norm_num
    rw [h2, invPotential_linear_base zero_lt_one (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2404_02828
