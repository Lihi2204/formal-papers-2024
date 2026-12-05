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

public import Papers.arxiv_2404_02828.UpperBounds
public import Papers.arxiv_2404_02828.LowerBoundsB1Core

/-!
# Section 3 (`B = 1`): Lower Bounds for One-Way and Round-Trip Strategies

This module formalizes the $B = 1$ lower bounds in Section 3 of Michiel de Bondt,
*"A camel with a less strict diet"*, `arXiv:2404.02828v1`:

* **Lemma 3.1** (`b1_step_reach`, `b1_step_deliver_round_trip`, `b1_frac_step_reach`, and
  `lemma_3_1_lower_range_counterexample`): Stepping and fractional stepping lower bounds for
  $B = 1$, together with a counterexample at $n = 2, N = 2$ to the printed $n \le N \le 3n$ range
  (which requires $n + 1 \le N \le 3n$).
* **Theorem 3.2** (`b1_one_way_lower_bound`, `b1_one_way_exact`): Exact optimal one-way distance
  $p_1^{-1}(2N - 3) + 2$ for $N \ge 2$.
* **Theorem 3.3** (`b1_round_trip_lower_bound`, `b1_round_trip_exact`): Exact optimal round-trip
  distance $p_1^{-1}(N) + \frac{1}{2}$ for $1 \le N \le 6$ or $N \in \mathbb{N}$ ($N \ge 1$).
  (See `LowerBoundsB1Errata` for the counterexample at $N = 13/2$.)
-/

public section

namespace Papers.arxiv_2404_02828

private lemma mapDomain_sub_single_bd {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ) (hk : k ≤ f x) :
    k ≤ (f.mapDomain g) (g x) ∧
    (f - Finsupp.single x k).mapDomain g = f.mapDomain g - Finsupp.single (g x) k := by
  have hsplit : f = (f - Finsupp.single x k) + Finsupp.single x k := by
    ext y; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hy : y = x <;> simp [hy, Nat.sub_add_cancel, hk]
  have hmap := congrArg (Finsupp.mapDomain g) hsplit
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hmap
  refine ⟨?_, ?_⟩
  · have hgx := DFunLike.congr_fun hmap (g x)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hgx; omega
  · ext y; have hy := DFunLike.congr_fun hmap y
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hy ⊢; omega

private lemma abs_min_sub_min_le_bd (a b u : ℝ) : |min a u - min b u| ≤ |a - b| := by
  rcases le_total a u with ha | ha <;> rcases le_total b u with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma maxPos_cast_end {B : ℕ} {a b c : CamelState} (h : b = c)
    (t : CamelTrace B a b) : (h ▸ t).maxPos = t.maxPos := by
  subst h; rfl

private noncomputable def burnStomachHalf {B : ℕ} (u : ℝ) (hu : 1 ≤ u) (s : CamelState)
    (hpos0 : 0 ≤ s.pos) (hposu : s.pos ≤ u) {ε : ℝ} (hε0 : 0 ≤ ε) (hεs : ε ≤ s.stomach)
    (hε1 : ε ≤ 1) :
    Σ' tr : CamelTrace B s { s with stomach := s.stomach - ε }, tr.maxPos ≤ u :=
  let xm : ℝ := if s.pos ≤ u / 2 then s.pos + ε / 2 else s.pos - ε / 2
  have hxm_def : xm = if s.pos ≤ u / 2 then s.pos + ε / 2 else s.pos - ε / 2 := rfl
  have hxm0 : 0 ≤ xm := by rw [hxm_def]; split_ifs <;> linarith
  have hxmu : xm ≤ u := by rw [hxm_def]; split_ifs <;> linarith
  have habs_xm : |xm - s.pos| = ε / 2 := by
    rw [hxm_def]; split_ifs
    · rw [show s.pos + ε / 2 - s.pos = ε / 2 by ring, abs_of_nonneg (by linarith)]
    · rw [show s.pos - ε / 2 - s.pos = -(ε / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hd1 : |xm - s.pos| ≤ s.stomach := by rw [habs_xm]; linarith
  let sm : CamelState := { s with pos := xm, stomach := s.stomach - |xm - s.pos| }
  have habs_sm : |s.pos - sm.pos| = ε / 2 := by
    change |s.pos - xm| = ε / 2; rw [abs_sub_comm, habs_xm]
  have hd2 : |s.pos - sm.pos| ≤ sm.stomach := by
    rw [habs_sm]; dsimp [sm]; rw [habs_xm]; linarith
  have hfin : { sm with pos := s.pos, stomach := sm.stomach - |s.pos - sm.pos| } =
      { s with stomach := s.stomach - ε } := by
    ext <;> simp [sm, habs_xm, habs_sm]; ring
  let tr : CamelTrace B s { s with stomach := s.stomach - ε } :=
    .cons (.walk s xm hxm0 hd1) (.cons (hfin ▸ .walk sm s.pos hpos0 hd2) (.nil _))
  ⟨tr, by
    rw [show tr.maxPos = max s.pos (max xm s.pos) from rfl]
    exact max_le hposu (max_le hxmu hposu)⟩

private noncomputable def burnStomachInBounds {B : ℕ} (u : ℝ) (hu : 1 ≤ u) (s : CamelState)
    (hpos0 : 0 ≤ s.pos) (hposu : s.pos ≤ u) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδs : δ ≤ s.stomach)
    (hδ2 : δ ≤ 2) :
    Σ' tr : CamelTrace B s { s with stomach := s.stomach - δ }, tr.maxPos ≤ u :=
  let s1 := { s with stomach := s.stomach - δ / 2 }
  let ⟨tr1, h1⟩ := burnStomachHalf u hu s hpos0 hposu (by linarith) (by linarith) (by linarith)
  let ⟨tr2, h2⟩ := burnStomachHalf u hu s1 hpos0 hposu (by linarith)
    (by dsimp [s1]; linarith) (by linarith)
  have hfin : { s1 with stomach := s1.stomach - δ / 2 } = { s with stomach := s.stomach - δ } := by
    ext <;> simp [s1]; ring
  ⟨tr1.append (hfin ▸ tr2), by
    rw [CamelTrace.maxPos_append, maxPos_cast_end hfin]
    exact max_le h1 h2⟩

private noncomputable def truncateTraceBounded {B : ℕ} {u : ℝ} (hu : 1 ≤ u)
    {s₁ s₂ : CamelState} (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    Σ' tr : CamelTrace B (truncateState u s₁) (truncateState u s₂), tr.maxPos ≤ u :=
  match t with
  | .nil a => ⟨.nil (truncateState u a), by simp [truncateState_pos]⟩
  | .cons h tr => by
    have hv2 := h.valid hv
    let ⟨ih', hmax_ih⟩ := truncateTraceBounded hu hv2 tr
    cases h with
    | drop k hk =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - k,
            stocks := (truncateState u s₁).stocks +
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact ⟨.cons (hfin ▸ .drop (truncateState u s₁) k hk) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | pickUp k hk hs =>
      let hpair := mapDomain_sub_single_bd (g := fun v ↦ min v u) s₁.stocks s₁.pos k hs
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back + k,
            stocks := (truncateState u s₁).stocks -
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, hpair.2]
      exact ⟨.cons (hfin ▸ .pickUp (truncateState u s₁) k hk hpair.1) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | eatFromBack hst hb =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks]
      exact ⟨.cons (hfin ▸ .eatFromBack (truncateState u s₁) hst hb) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | eatFromStock hst hs =>
      let hpair := mapDomain_sub_single_bd (g := fun v ↦ min v u) s₁.stocks s₁.pos 1 hs
      have hfin :
          { truncateState u s₁ with
            stocks := (truncateState u s₁).stocks - Finsupp.single (truncateState u s₁).pos 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u (CamelState.mk s₁.pos (s₁.stomach + 1) s₁.back
            (s₁.stocks - Finsupp.single s₁.pos 1)) := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, hpair.2]
      exact ⟨.cons (hfin ▸ .eatFromStock (truncateState u s₁) hst hpair.1) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | walk x' hx' hd =>
      have hx'_min : 0 ≤ min x' u := le_min hx' (by linarith)
      have hd_min : |min x' u - (truncateState u s₁).pos| ≤ (truncateState u s₁).stomach :=
        le_trans (abs_min_sub_min_le_bd x' s₁.pos u) hd
      let smid : CamelState :=
        { truncateState u s₁ with
          pos := min x' u,
          stomach := (truncateState u s₁).stomach - |min x' u - (truncateState u s₁).pos| }
      let δ : ℝ := |x' - s₁.pos| - |min x' u - min s₁.pos u|
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr (abs_min_sub_min_le_bd x' s₁.pos u)
      have hδs : δ ≤ smid.stomach := by
        dsimp [smid, truncateState_pos, truncateState_stomach, δ]; linarith
      have hδ2 : δ ≤ 2 := by
        have hst2 : s₁.stomach ≤ 2 := hv.2.2.1
        dsimp [δ]; linarith [abs_nonneg (min x' u - min s₁.pos u)]
      have hfin : { smid with stomach := smid.stomach - δ } =
          truncateState u { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [smid, truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, δ]
      let ⟨tb, htb⟩ :=
        burnStomachInBounds (B := B) u hu smid hx'_min (min_le_right _ _) hδ0 hδs hδ2
      exact ⟨.cons (.walk (truncateState u s₁) (min x' u) hx'_min hd_min)
          ((hfin ▸ tb).append ih'),
        by
          rw [CamelTrace.maxPos_cons, CamelTrace.maxPos_append, maxPos_cast_end hfin]
          exact max_le (by simp [truncateState_pos]) (max_le htb hmax_ih)⟩


private lemma trace_from_shifted_unit_stomach {n : ℕ} (hn : 1 ≤ n) {x₀ c : ℝ} (hx₀ : 0 ≤ x₀)
    (hc : CanReach 1 ((n : ℝ) + 1) c) :
    ∃ (s' : CamelState) (t' : CamelTrace 1
      { pos := x₀, stomach := 1, back := 0, stocks := Finsupp.single x₀ n } s'),
      c + x₀ ≤ t'.maxPos := by
  let s_start : CamelState :=
    { pos := x₀, stomach := 1, back := 0, stocks := Finsupp.single x₀ n }
  rcases hc with ⟨s, t, hmax⟩
  by_cases hc0 : c ≤ 0
  · exact ⟨s_start, .nil s_start, by simp [s_start]; linarith⟩
  push Not at hc0
  have hN : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hst0 : (initialState ((n : ℝ) + 1)).stomach = 0 :=
    hN ▸ initialState_nat_stomach (n + 1)
  have he1 : 1 ≤ t.eatenCount := by
    by_contra h0
    push Not at h0
    have he0 : t.eatenCount = 0 := by omega
    have hwd : t.walkDist = 0 := by
      have h1 := (t.eatenCount_eq_zero_dist_le_stomach (le_of_eq hst0.symm) he0).1
      have h2 := t.walkDist_nonneg
      linarith
    have hmp := (trace_zero_dist_zero_eaten hst0 t hwd he0).2.2.2
    rw [initialState_pos] at hmp
    linarith
  rcases first_eat_from_nat hN t he1 with
    ⟨sb, tr2, hsb_pos, hsb_st, hsb_back, hsb_all, hmax2⟩
  have hc_tr2 : c ≤ tr2.maxPos := by
    rcases le_max_iff.mp (le_trans hmax hmax2) with hle0 | hle2
    · linarith
    · exact hle2
  have hsb_back01 : sb.back = 0 ∨ sb.back = 1 := by omega
  rcases hsb_back01 with hb0 | hb1
  · have hsb_stk : sb.stocks = Finsupp.single 0 n := by
      ext y
      have hy := DFunLike.congr_fun hsb_all y
      simp only [CamelState.allBananas_def, hb0, Finsupp.single_zero, Finsupp.coe_add,
        Pi.add_apply] at hy ⊢
      simpa [hb0] using hy
    have hsh_eq : shiftState x₀ sb =
        { pos := x₀, stomach := 1, back := 0, stocks := Finsupp.single x₀ n } := by
      ext y
      · simp [shiftState_pos, hsb_pos]
      · simp [shiftState_stomach, hsb_st]
      · simp [shiftState_back, hb0]
      · simp [shiftState_stocks, hsb_stk, Finsupp.mapDomain_single]
    refine ⟨shiftState x₀ s, hsh_eq ▸ shiftTrace hx₀ tr2, ?_⟩
    rw [maxPos_cast_start hsh_eq, shiftTrace_maxPos hx₀ tr2]
    linarith
  · have hsb_stk : sb.stocks = Finsupp.single 0 (n - 1) := by
      ext y
      have hy := DFunLike.congr_fun hsb_all y
      simp only [CamelState.allBananas_def, hsb_pos, hb1, Finsupp.coe_add, Pi.add_apply] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simp at hy ⊢; omega
      · simp [hy0] at hy ⊢; omega
    have hfin :
        { s_start with
          back := s_start.back + 1,
          stocks := s_start.stocks - Finsupp.single s_start.pos 1 } =
        shiftState x₀ sb := by
      ext y
      · simp [shiftState_pos, hsb_pos, s_start]
      · simp [shiftState_stomach, hsb_st, s_start]
      · simp [shiftState_back, hb1, s_start]
      · simp only [s_start, shiftState_stocks, hsb_stk, Finsupp.mapDomain_single, zero_add]
        simp only [Finsupp.coe_tsub, Pi.sub_apply]
        by_cases hyx : y = x₀
        · subst hyx; simp
        · simp [hyx]
    have hs_pick : 1 ≤ s_start.stocks s_start.pos := by
      simp [s_start, hn]
    let tr_fin : CamelTrace 1 s_start (shiftState x₀ s) :=
      CamelTrace.cons (hfin ▸ CamelStep.pickUp s_start 1 (by simp [s_start]) hs_pick)
        (shiftTrace hx₀ tr2)
    refine ⟨shiftState x₀ s, tr_fin, ?_⟩
    dsimp only [tr_fin]
    rw [CamelTrace.maxPos_cons, shiftTrace_maxPos hx₀ tr2]
    exact le_trans (by linarith) (le_max_right _ _)

/-! ### Lemma 3.1: `B = 1` stepping and fractional stepping lower bounds -/

/-- Lemma 3.1 (fractional step): for $n \ge 1$ and $n + 1 \le N \le 3n$, if $n + 1$ bananas suffice
to reach distance $c$, then $N$ bananas suffice to reach $c + (N - n - 1)/(2n - 1)$. -/
theorem b1_frac_step_reach {n : ℕ} (hn : 1 ≤ n) {N : ℝ}
    (hN1 : (n : ℝ) + 1 ≤ N) (hN2 : N ≤ 3 * (n : ℝ)) {c : ℝ}
    (hc : CanReach 1 ((n : ℝ) + 1) c) :
    CanReach 1 N (c + (N - (n : ℝ) - 1) / (2 * (n : ℝ) - 1)) := by
  let x : ℝ := (N - (n : ℝ) - 1) / (2 * (n : ℝ) - 1)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  rcases b1_prep_to_pos hn hN1 hN2 with ⟨tr_prep⟩
  rcases trace_from_shifted_unit_stomach hn hx0 hc with ⟨s', tr_tail, hmax⟩
  refine ⟨s', tr_prep.append tr_tail, ?_⟩
  rw [CamelTrace.maxPos_append]
  exact le_trans hmax (le_max_right _ _)

/-- Lemma 3.1 (one-way integer step): for $n \ge 1$, if $n + 1$ bananas suffice to reach $c$,
then $3n$ bananas suffice to reach $c + 1$. -/
theorem b1_step_reach {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : CanReach 1 ((n : ℝ) + 1) c) :
    CanReach 1 (3 * (n : ℝ)) (c + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hfrac := b1_frac_step_reach hn (by linarith : (n : ℝ) + 1 ≤ 3 * (n : ℝ)) le_rfl hc
  have hx : (3 * (n : ℝ) - (n : ℝ) - 1) / (2 * (n : ℝ) - 1) = 1 :=
    (div_eq_one_iff_eq (by linarith : 2 * (n : ℝ) - 1 ≠ 0)).mpr (by ring)
  rwa [hx] at hfrac

private lemma trace_mid_to_shift_eat {m : ℕ} (hm : 1 ≤ m) {sb : CamelState}
    (hsb_pos : sb.pos = 0) (hsb_st : sb.stomach = 1) (hsb_back : sb.back ≤ 1)
    (hsb_all : sb.allBananas = Finsupp.single 0 (m - 1)) :
    Nonempty (CamelTrace 1
      { pos := 1, stomach := 1, back := 0, stocks := Finsupp.single 1 m }
      { shiftState 1 sb with stocks := (shiftState 1 sb).stocks + Finsupp.single 1 1 }) := by
  let s_mid : CamelState :=
    { pos := 1, stomach := 1, back := 0, stocks := Finsupp.single 1 m }
  rcases (by omega : sb.back = 0 ∨ sb.back = 1) with hb0 | hb1
  · have hsb_stk : sb.stocks = Finsupp.single 0 (m - 1) := by
      ext y
      have hy := DFunLike.congr_fun hsb_all y
      simp only [CamelState.allBananas_def, hb0, Finsupp.single_zero, Finsupp.coe_add,
        Pi.add_apply] at hy ⊢
      simpa [hb0] using hy
    have heq : s_mid =
        { shiftState 1 sb with stocks := (shiftState 1 sb).stocks + Finsupp.single 1 1 } := by
      ext y
      · simp [s_mid, shiftState_pos, hsb_pos]
      · simp [s_mid, shiftState_stomach, hsb_st]
      · simp [s_mid, shiftState_back, hb0]
      · simp only [s_mid, shiftState_stocks, hsb_stk, Finsupp.mapDomain_single, zero_add,
          Finsupp.coe_add, Pi.add_apply]
        by_cases hy1 : y = 1
        · subst hy1; simp; omega
        · simp [hy1]
    exact ⟨heq ▸ .nil _⟩
  · have hsb_stk : sb.stocks = Finsupp.single 0 (m - 2) := by
      ext y
      have hy := DFunLike.congr_fun hsb_all y
      simp only [CamelState.allBananas_def, hsb_pos, hb1, Finsupp.coe_add, Pi.add_apply] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simp at hy ⊢; omega
      · simp [hy0] at hy ⊢; omega
    have hfin :
        { s_mid with
          back := s_mid.back + 1,
          stocks := s_mid.stocks - Finsupp.single s_mid.pos 1 } =
        { shiftState 1 sb with stocks := (shiftState 1 sb).stocks + Finsupp.single 1 1 } := by
      ext y
      · simp [s_mid, shiftState_pos, hsb_pos]
      · simp [s_mid, shiftState_stomach, hsb_st]
      · simp [s_mid, shiftState_back, hb1]
      · simp only [s_mid, shiftState_stocks, hsb_stk, Finsupp.mapDomain_single, zero_add,
          Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hy1 : y = 1
        · subst hy1
          have hm2 : 2 ≤ m := by
            have hy0 := DFunLike.congr_fun hsb_all 0
            simp only [CamelState.allBananas_def, hsb_pos, hb1, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_eq_same] at hy0
            omega
          simp only [Finsupp.single_eq_same]
          omega
        · simp [hy1]
    exact ⟨.cons (hfin ▸ CamelStep.pickUp s_mid 1 (by simp [s_mid]) (by simp [s_mid, hm]))
      (.nil _)⟩

/-- Lemma 3.1 (round-trip delivery step): for $n \ge 1$, if $n$ bananas suffice to deliver $1$
banana to position $c$ and return to $0$, then $3n$ bananas suffice to deliver $1$ banana to
$c + 1$ and return to $0$. -/
theorem b1_step_deliver_round_trip {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : CanDeliverRoundTrip 1 (n : ℝ) c) :
    CanDeliverRoundTrip 1 (3 * (n : ℝ)) (c + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rcases b1_prep_to_pos hn (by linarith : (n : ℝ) + 1 ≤ 3 * (n : ℝ)) le_rfl with ⟨tr_prep⟩
  have hx1 : (3 * (n : ℝ) - (n : ℝ) - 1) / (2 * (n : ℝ) - 1) = 1 :=
    (div_eq_one_iff_eq (by linarith : 2 * (n : ℝ) - 1 ≠ 0)).mpr (by ring)
  rw [hx1] at tr_prep
  let s_mid : CamelState :=
    { pos := 1, stomach := 1, back := 0, stocks := Finsupp.single 1 n }
  change CamelTrace 1 (initialState (3 * (n : ℝ))) s_mid at tr_prep
  rcases hc with ⟨s, t, hs_pos, hs_stk⟩
  by_cases he0 : t.eatenCount = 0
  · have hwd : t.walkDist = 0 := by
      have h1 := (t.eatenCount_eq_zero_dist_le_stomach
        (le_of_eq (initialState_nat_stomach n).symm) he0).1
      rw [initialState_nat_stomach] at h1
      linarith [t.walkDist_nonneg]
    have hall := (trace_zero_dist_zero_eaten (initialState_nat_stomach n) t hwd he0).2.2.1
    have hc0 : c = 0 := by
      by_contra hne
      have hle : s.stocks c ≤ s.allBananas c := by simp [CamelState.allBananas_def]
      rw [hall, initialState_nat_allBananas n] at hle
      simp [hne] at hle
      omega
    let s_end : CamelState :=
      { s_mid with pos := 0, stomach := s_mid.stomach - |0 - s_mid.pos| }
    refine ⟨s_end, tr_prep.append (.cons (.walk s_mid 0 le_rfl (by simp [s_mid])) (.nil _)),
      rfl, ?_⟩
    simp [s_end, s_mid, hc0, hn]
  · have he1 : 1 ≤ t.eatenCount := Nat.pos_of_ne_zero he0
    have hv0 : (initialState (n : ℝ)).Valid 1 := initialState_valid 1 (Nat.cast_nonneg n)
    have hv_s : s.Valid 1 := t.valid hv0
    rcases first_eat_from_nat rfl t he1 with
      ⟨sb, tr2, hsb_pos, hsb_st, hsb_back, hsb_all, _⟩
    rcases trace_mid_to_shift_eat hn hsb_pos hsb_st hsb_back hsb_all with ⟨tr_to_sb⟩
    let tr_sh := addStocksTrace (Finsupp.single 1 1) (shiftTrace zero_le_one tr2)
    let s_ret : CamelState :=
      { shiftState 1 s with stocks := (shiftState 1 s).stocks + Finsupp.single 1 1 }
    have hs_ret_pos : s_ret.pos = 1 := by simp [s_ret, shiftState_pos, hs_pos]
    have hs_ret_st : s_ret.stomach = s.stomach := rfl
    have hs_map : (shiftState 1 s).stocks (c + 1) = s.stocks c := by
      rw [shiftState_stocks]
      exact Finsupp.mapDomain_apply_of_injective (add_left_injective 1) s.stocks c
    by_cases hst1 : 1 ≤ s.stomach
    · let s_fin : CamelState :=
        { s_ret with pos := 0, stomach := s_ret.stomach - |0 - s_ret.pos| }
      have hwalk_ok : |0 - s_ret.pos| ≤ s_ret.stomach := by
        rw [hs_ret_pos, hs_ret_st, zero_sub, abs_neg, abs_one]
        exact hst1
      have hfin_stk : 1 ≤ s_fin.stocks (c + 1) := by
        change 1 ≤ s_ret.stocks (c + 1)
        simp only [s_ret, Finsupp.coe_add, Pi.add_apply, hs_map]
        omega
      exact ⟨s_fin, tr_prep.append (tr_to_sb.append (tr_sh.append
        (.cons (.walk s_ret 0 le_rfl hwalk_ok) (.nil _)))), rfl, hfin_stk⟩
    · push Not at hst1
      have hs_ret_1 : 1 ≤ s_ret.stocks s_ret.pos := by rw [hs_ret_pos]; simp [s_ret]
      let s_eat : CamelState :=
        { s_ret with
          stocks := s_ret.stocks - Finsupp.single s_ret.pos 1,
          stomach := s_ret.stomach + 1 }
      let s_fin : CamelState :=
        { s_eat with pos := 0, stomach := s_eat.stomach - |0 - s_eat.pos| }
      have hwalk_ok : |0 - s_eat.pos| ≤ s_eat.stomach := by
        have hs0 : 0 ≤ s.stomach := hv_s.2.1
        change |0 - s_ret.pos| ≤ s_ret.stomach + 1
        rw [hs_ret_pos, hs_ret_st, zero_sub, abs_neg, abs_one]
        linarith
      have hfin_stk : 1 ≤ s_fin.stocks (c + 1) := by
        change 1 ≤ s_eat.stocks (c + 1)
        simp only [s_eat, s_ret, shiftState_pos, hs_pos, zero_add, Finsupp.coe_add,
          Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, hs_map]
        omega
      exact ⟨s_fin, tr_prep.append (tr_to_sb.append (tr_sh.append
        (.cons (.eatFromStock s_ret (by rw [hs_ret_st]; exact le_of_lt hst1) hs_ret_1)
          (.cons (.walk s_eat 0 le_rfl hwalk_ok) (.nil _))))), rfl, hfin_stk⟩

private lemma initThreeTrace :
    ∃ (_t : CamelTrace 1 (initialState 3) { pos := 0, stomach := 2, back := 1, stocks := 0 }),
      True := by
  let s₀ : CamelState := initialState 3
  let s₁ : CamelState := { pos := 0, stomach := 1, back := 0, stocks := Finsupp.single 0 2 }
  let s₂ : CamelState := { pos := 0, stomach := 2, back := 0, stocks := Finsupp.single 0 1 }
  let s₃ : CamelState := { pos := 0, stomach := 2, back := 1, stocks := 0 }
  have h1 : { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 } =
      s₁ := by
    ext y
    · rfl
    · simp [s₀, s₁, initialState_stomach]
    · rfl
    · simp only [s₀, s₁, initialState_pos, initialState_stocks, Nat.floor_ofNat,
        Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hy : y = 0 <;> simp [hy]
  have h2 : { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 } =
      s₂ := by
    ext y
    · rfl
    · simp [s₁, s₂]; norm_num
    · rfl
    · simp only [s₁, s₂, Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hy : y = 0 <;> simp [hy]
  have h3 : { s₂ with back := s₂.back + 1, stocks := s₂.stocks - Finsupp.single s₂.pos 1 } =
      s₃ := by
    ext y
    · rfl
    · rfl
    · simp [s₂, s₃]
    · simp only [s₂, s₃, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hy : y = 0 <;> simp [hy]
  exact ⟨.cons (h1 ▸ CamelStep.eatFromStock s₀ (by simp [s₀]) (by simp [s₀]))
    (.cons (h2 ▸ CamelStep.eatFromStock s₁ (by simp [s₁]) (by simp [s₁]))
      (.cons (h3 ▸ CamelStep.pickUp s₂ 1 (by simp [s₂]) (by simp [s₂])) (.nil s₃))),
    trivial⟩

private lemma b1_walk_one_eat_back :
    ∃ (_t : CamelTrace 1 { pos := 0, stomach := 2, back := 1, stocks := 0 }
      { pos := 1, stomach := 2, back := 0, stocks := 0 }), True := by
  let s₃ : CamelState := { pos := 0, stomach := 2, back := 1, stocks := 0 }
  let s₄ : CamelState := { pos := 1, stomach := 1, back := 1, stocks := 0 }
  have h4 : { s₃ with pos := 1, stomach := s₃.stomach - |(1 : ℝ) - s₃.pos| } = s₄ := by
    ext <;> simp [s₃, s₄]; norm_num
  have h5 : { s₄ with back := s₄.back - 1, stomach := s₄.stomach + 1 } =
      { pos := 1, stomach := 2, back := 0, stocks := 0 } := by
    ext <;> simp [s₄]; norm_num
  exact ⟨.cons (h4 ▸ CamelStep.walk s₃ 1 zero_le_one (by simp [s₃]))
    (.cons (h5 ▸ CamelStep.eatFromBack s₄ (by simp [s₄]) (by simp [s₄])) (.nil _)), trivial⟩

/-- Erratum counterexample for Lemma 3.1: the printed hypothesis $n \le N \le 3n$ is false at
$n = 2$, $N = 2$, $c = 3$, since $3$ bananas reach $3$ miles and $2 \le 2 \le 6$, yet with $2$
bananas the camel cannot reach $3 + (2 - 2 - 1)/(2 \cdot 2 - 1) = 8/3 > 2$. -/
theorem lemma_3_1_lower_range_counterexample :
    CanReach 1 3 3 ∧ (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 * 2 ∧
    ¬ CanReach 1 2 (3 + ((2 : ℝ) - 2 - 1) / (2 * 2 - 1)) := by
  refine ⟨?_, le_rfl, by norm_num, ?_⟩
  · rcases initThreeTrace with ⟨tr0, _⟩
    rcases b1_walk_one_eat_back with ⟨tr1, _⟩
    let s₅ : CamelState := { pos := 1, stomach := 2, back := 0, stocks := 0 }
    let s₆ : CamelState := { s₅ with pos := 3, stomach := s₅.stomach - |(3 : ℝ) - s₅.pos| }
    let tr := tr0.append (tr1.append (.cons (.walk s₅ 3 (by norm_num) (by
      change |(3 : ℝ) - 1| ≤ 2; norm_num)) (.nil s₆)))
    exact ⟨s₆, tr, le_trans (by norm_num : (3 : ℝ) ≤ s₆.pos) tr.right_le_maxPos⟩
  · intro hc
    have hub := one_way_upper_bound (B := 1) one_pos (by norm_num : ((1 : ℕ) : ℝ) + 1 ≤ 2) hc
    have hinv : invPotential 1 ((2 * 2 - 2 - ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ)) = 0 := by
      have heq : (2 * (2 : ℝ) - 2 - ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [heq, invPotential_one zero_lt_one]
    linarith

/-! ### Theorem 3.2: Exact optimal one-way distance for `B = 1` -/

private lemma exists_pow_three_interval {y : ℝ} (hy : 1 ≤ y) :
    ∃ k : ℕ, (3 : ℝ) ^ k ≤ y ∧ y ≤ (3 : ℝ) ^ (k + 1) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv0 : 0 ≤ Real.log y / Real.log 3 := div_nonneg (Real.log_nonneg hy) (le_of_lt hlog3)
  let k : ℕ := ⌊Real.log y / Real.log 3⌋₊
  have hk_le : (k : ℝ) ≤ Real.log y / Real.log 3 := Nat.floor_le hdiv0
  have hk_lt : Real.log y / Real.log 3 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_mul : (k : ℝ) * Real.log 3 ≤ Real.log y := (le_div_iff₀ hlog3).mp hk_le
  have hk1_mul : Real.log y < ((k : ℝ) + 1) * Real.log 3 := (div_lt_iff₀ hlog3).mp hk_lt
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hpow1_pos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have hy_pos : 0 < y := by linarith
  have h1 : (3 : ℝ) ^ k ≤ y := by
    rw [← Real.log_le_log_iff hpow_pos hy_pos, Real.log_pow]
    exact hk_mul
  have h2 : y ≤ (3 : ℝ) ^ (k + 1) := le_of_lt (by
    rw [← Real.log_lt_log_iff hy_pos hpow1_pos, Real.log_pow]
    push_cast
    exact hk1_mul)
  exact ⟨k, h1, h2⟩

private lemma pow_three_odd (k : ℕ) : ∃ m : ℕ, 3 ^ k = 2 * m + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    exact ⟨3 * m + 1, by rw [pow_succ, hm]; omega⟩

private lemma b1_one_way_grid_reach (k : ℕ) :
    CanReach 1 ((((3 ^ k + 1) / 2 : ℕ) : ℝ) + 1) ((k : ℝ) + 2) := by
  induction k with
  | zero =>
    have h2 : ((((3 ^ 0 + 1) / 2 : ℕ) : ℝ) + 1) = 2 := by norm_num
    rw [h2]
    let s₀ : CamelState := initialState 2
    let s₁ : CamelState := { pos := 0, stomach := 1, back := 0, stocks := Finsupp.single 0 1 }
    let s₂ : CamelState := { pos := 0, stomach := 2, back := 0, stocks := 0 }
    have h1 : { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 } =
        s₁ := by
      ext y
      · rfl
      · simp [s₀, s₁, initialState_stomach]
      · rfl
      · simp only [s₀, s₁, initialState_pos, initialState_stocks, Nat.floor_ofNat,
          Finsupp.coe_tsub, Pi.sub_apply]
        by_cases hy : y = 0 <;> simp [hy]
    have h2' :
        { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 } =
        s₂ := by
      ext y
      · rfl
      · simp [s₁, s₂]; norm_num
      · rfl
      · simp only [s₁, s₂, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hy : y = 0 <;> simp [hy]
    let s₃ : CamelState := { s₂ with pos := 2, stomach := s₂.stomach - |(2 : ℝ) - s₂.pos| }
    let tr : CamelTrace 1 s₀ s₃ :=
      .cons (h1 ▸ CamelStep.eatFromStock s₀ (by simp [s₀]) (by simp [s₀]))
        (.cons (h2' ▸ CamelStep.eatFromStock s₁ (by simp [s₁]) (by simp [s₁]))
          (.cons (.walk s₂ 2 (by norm_num) (by simp [s₂])) (.nil s₃)))
    exact ⟨s₃, tr, by
      simpa using le_trans (by norm_num : ((0 : ℕ) : ℝ) + 2 ≤ s₃.pos) tr.right_le_maxPos⟩
  | succ k ih =>
    let n : ℕ := (3 ^ k + 1) / 2
    rcases pow_three_odd k with ⟨m, hm⟩
    have hn_eq : n = m + 1 := by dsimp [n]; omega
    have hn1 : 1 ≤ n := by omega
    have hstep := b1_step_reach hn1 ih
    have hcast_n : 3 * (n : ℝ) = ((((3 ^ (k + 1) + 1) / 2 : ℕ) : ℝ) + 1) := by
      have hnat : 3 * n = (3 ^ (k + 1) + 1) / 2 + 1 := by
        rw [pow_succ', hn_eq, show 3 ^ k = 2 * m + 1 from hm]
        omega
      exact_mod_cast hnat
    have hcast_c : (k : ℝ) + 2 + 1 = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hcast_n, hcast_c] at hstep
    exact hstep

/-- Theorem 3.2 (lower bound): in the one-way trip variant with $B = 1$ and $N \ge 2$ bananas,
the camel can reach $p_1^{-1}(2N - 3) + 2$ miles into the desert. -/
theorem b1_one_way_lower_bound {N : ℝ} (hN : 2 ≤ N) :
    CanReach 1 N (invPotential 1 (2 * N - 3) + 2) := by
  rcases exists_pow_three_interval (by linarith : (1 : ℝ) ≤ 2 * N - 3) with ⟨k, hk1, hk2⟩
  let n : ℕ := (3 ^ k + 1) / 2
  rcases pow_three_odd k with ⟨m, hm⟩
  have hn_eq : n = m + 1 := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  have hn_real : (n : ℝ) = ((3 : ℝ) ^ k + 1) / 2 := by
    have h2 : 2 * n = 3 ^ k + 1 := by omega
    have h2r : 2 * (n : ℝ) = (3 : ℝ) ^ k + 1 := by exact_mod_cast h2
    linarith
  have hN1 : (n : ℝ) + 1 ≤ N := by linarith
  have hN2 : N ≤ 3 * (n : ℝ) := by
    rw [pow_succ'] at hk2
    linarith
  have hreach := b1_frac_step_reach hn1 hN1 hN2 (b1_one_way_grid_reach k)
  have hlin : invPotential 1 (2 * N - 3) =
      (k : ℝ) + (1 / 2 : ℝ) * ((2 * N - 3) / (3 : ℝ) ^ k - 1) := by
    have hbase : (1 + 2 / (1 : ℝ)) = 3 := by norm_num
    have hcell := invPotential_linear_cell (B := 1) (y := 2 * N - 3) zero_lt_one k
      (by rw [hbase]; exact hk1) (by rw [hbase]; exact hk2)
    rw [hbase] at hcell
    exact hcell
  have hpow_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  have heq : (k : ℝ) + 2 + (N - (n : ℝ) - 1) / (2 * (n : ℝ) - 1) =
      invPotential 1 (2 * N - 3) + 2 := by
    rw [hlin, hn_real]
    have hden : 2 * (((3 : ℝ) ^ k + 1) / 2) - 1 = (3 : ℝ) ^ k := by ring
    rw [hden]
    field_simp [hpow_ne]
    ring
  rwa [heq] at hreach

/-- Theorem 3.2 (exact value): for $B = 1$ and $N \ge 2$, the camel can reach exactly
$p_1^{-1}(2N - 3) + 2$ miles in the one-way trip variant. -/
theorem b1_one_way_exact {N : ℝ} (hN : 2 ≤ N) :
    CanReach 1 N (invPotential 1 (2 * N - 3) + 2) ∧
    ∀ c, CanReach 1 N c → c ≤ invPotential 1 (2 * N - 3) + 2 := by
  refine ⟨b1_one_way_lower_bound hN, fun c hc ↦ ?_⟩
  have hub := one_way_upper_bound (B := 1) one_pos (by norm_num; linarith) hc
  simp only [Nat.cast_one] at hub
  have harg : (2 * N - 2 - (1 : ℝ)) / (1 : ℝ) = 2 * N - 3 := by ring
  rw [harg] at hub
  linarith

/-! ### Theorem 3.3: Round-trip lower bounds for `B = 1` -/

private lemma b1_round_trip_le_three {N : ℝ} (hN1 : 1 ≤ N) (hN3 : N ≤ 3) :
    CanRoundTrip 1 N (invPotential 1 N + 1 / 2) := by
  have hlin : invPotential 1 N = (1 / 2 : ℝ) * (N - 1) := by
    have h1 : (1 : ℝ) * (1 + 2 / (1 : ℝ)) = 3 := by norm_num
    simpa [Nat.cast_one] using invPotential_linear_base zero_lt_one hN1 (by linarith)
  have htarget : invPotential 1 N + 1 / 2 = N / 2 := by rw [hlin]; ring
  rw [htarget]
  rcases eq_or_lt_of_le hN3 with rfl | hN_lt3
  · rcases initThreeTrace with ⟨tr0, _⟩
    rcases b1_walk_one_eat_back with ⟨tr1, _⟩
    let s₅ : CamelState := { pos := 1, stomach := 2, back := 0, stocks := 0 }
    let s₆ : CamelState :=
      { s₅ with pos := 3 / 2, stomach := s₅.stomach - |(3 / 2 : ℝ) - s₅.pos| }
    have h6 : s₆ = { pos := 3 / 2, stomach := 3 / 2, back := 0, stocks := 0 } := by
      ext <;> simp [s₆, s₅]; norm_num
    let s₇ : CamelState := { s₆ with pos := 0, stomach := s₆.stomach - |(0 : ℝ) - s₆.pos| }
    let tr := tr0.append (tr1.append (.cons (.walk s₅ (3 / 2) (by norm_num) (by
        change |(3 / 2 : ℝ) - 1| ≤ 2; norm_num))
      (.cons (.walk s₆ 0 le_rfl (by rw [h6]; norm_num)) (.nil s₇))))
    exact ⟨s₇, tr, rfl, by
      simp only [tr, CamelTrace.maxPos_append, CamelTrace.maxPos_cons]
      norm_num [s₆]⟩
  · by_cases hN2 : N < 2
    · have hfl : ⌊N⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hN1, by norm_num; linarith⟩
      let s₀ : CamelState := initialState N
      have hs₀_st : s₀.stomach = N - 1 := by simp [s₀, hfl]
      have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl]
      let s₁ : CamelState :=
        { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs₁_pos : s₁.pos = 0 := rfl
      have hs₁_st : s₁.stomach = N := by simp [s₁, hs₀_st]
      let s₂ : CamelState :=
        { s₁ with pos := N / 2, stomach := s₁.stomach - |N / 2 - s₁.pos| }
      have hs₂_pos : s₂.pos = N / 2 := rfl
      have hs₂_st : s₂.stomach = N / 2 := by
        simp only [s₂, hs₁_pos, hs₁_st, sub_zero, abs_of_nonneg (by linarith : 0 ≤ N / 2)]
        ring
      let s₃ : CamelState := { s₂ with pos := 0, stomach := s₂.stomach - |0 - s₂.pos| }
      let tr : CamelTrace 1 s₀ s₃ :=
        .cons (.eatFromStock s₀ (by linarith) hs₀_0)
          (.cons (.walk s₁ (N / 2) (by linarith) (by
            rw [hs₁_pos, hs₁_st, sub_zero, abs_of_nonneg (by linarith)]; linarith))
            (.cons (.walk s₂ 0 le_rfl (by
              rw [hs₂_pos, hs₂_st, zero_sub, abs_neg, abs_of_nonneg (by linarith)])) (.nil s₃)))
      exact ⟨s₃, tr, rfl, by simp [tr, CamelTrace.maxPos_cons]⟩
    · push Not at hN2
      have hfl : ⌊N⌋₊ = 2 :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by exact_mod_cast hN2, by norm_num; linarith⟩
      let s₀ : CamelState := initialState N
      have hs₀_st : s₀.stomach = N - 2 := by simp [s₀, hfl]
      have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl]
      let s₁ : CamelState :=
        { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs₁_st : s₁.stomach = N - 1 := by simp [s₁, hs₀_st]; ring
      have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by simp [s₁, s₀, hfl, Finsupp.coe_tsub, Pi.sub_apply]
      let s₂ : CamelState :=
        { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
      have hs₂_pos : s₂.pos = 0 := rfl
      have hs₂_st : s₂.stomach = N - 1 := hs₁_st
      let s₃ : CamelState :=
        { s₂ with pos := N - 2, stomach := s₂.stomach - |(N - 2) - s₂.pos| }
      have hs₃_pos : s₃.pos = N - 2 := rfl
      have hs₃_st : s₃.stomach = 1 := by
        simp only [s₃, hs₂_pos, hs₂_st, sub_zero, abs_of_nonneg (by linarith : 0 ≤ N - 2)]
        ring
      have hs₃_back : 1 ≤ s₃.back := by simp [s₃, s₂, s₁, s₀]
      let s₄ : CamelState := { s₃ with back := s₃.back - 1, stomach := s₃.stomach + 1 }
      have hs₄_pos : s₄.pos = N - 2 := rfl
      have hs₄_st : s₄.stomach = 2 := by simp [s₄, hs₃_st]; norm_num
      let s₅ : CamelState :=
        { s₄ with pos := N / 2, stomach := s₄.stomach - |N / 2 - s₄.pos| }
      have hs₅_pos : s₅.pos = N / 2 := rfl
      have hs₅_st : s₅.stomach = N / 2 := by
        simp only [s₅, hs₄_pos, hs₄_st]
        rw [abs_of_nonneg (by linarith : 0 ≤ N / 2 - (N - 2))]
        ring
      let s₆ : CamelState := { s₅ with pos := 0, stomach := s₅.stomach - |0 - s₅.pos| }
      let tr : CamelTrace 1 s₀ s₆ :=
        .cons (.eatFromStock s₀ (by linarith) hs₀_0)
          (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_0)
            (.cons (.walk s₂ (N - 2) (by linarith) (by
              rw [hs₂_pos, hs₂_st, sub_zero, abs_of_nonneg (by linarith)]; linarith))
              (.cons (.eatFromBack s₃ (by linarith) hs₃_back)
                (.cons (.walk s₄ (N / 2) (by linarith) (by
                  rw [hs₄_pos, hs₄_st, abs_of_nonneg (by linarith : 0 ≤ N / 2 - (N - 2))]
                  linarith))
                  (.cons (.walk s₅ 0 le_rfl (by
                    rw [hs₅_pos, hs₅_st, zero_sub, abs_neg, abs_of_nonneg (by linarith)]))
                    (.nil s₆))))))
      refine ⟨s₆, tr, rfl, ?_⟩
      simp only [tr, CamelTrace.maxPos_cons]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))

/-- Theorem 3.3 (lower bound for $1 \le N \le 6$): in the round-trip variant with $B = 1$ and
$1 \le N \le 6$, the camel can penetrate $p_1^{-1}(N) + 1/2$ miles into the desert and return
to the border $0$. -/
theorem b1_round_trip_lower_bound_le_six {N : ℝ} (hN1 : 1 ≤ N) (hN6 : N ≤ 6) :
    CanRoundTrip 1 N (invPotential 1 N + 1 / 2) := by
  by_cases hN3 : N ≤ 3
  · exact b1_round_trip_le_three hN1 hN3
  · push Not at hN3
    let T : ℝ := invPotential 1 N + 1 / 2
    have hinvN : invPotential 1 N = 1 + (1 / 2 : ℝ) * (N / 3 - 1) := by
      have hbase : 1 + 2 / (1 : ℝ) = 3 := by norm_num
      have hc := invPotential_linear_cell (B := 1) (y := N) zero_lt_one 1
        (by rw [hbase]; norm_num; linarith) (by rw [hbase]; norm_num; linarith)
      rw [hbase] at hc
      simpa using hc
    have hinv2N : invPotential 1 (2 * N - 3) = 1 + (1 / 2 : ℝ) * ((2 * N - 3) / 3 - 1) := by
      have hbase : 1 + 2 / (1 : ℝ) = 3 := by norm_num
      have hc := invPotential_linear_cell (B := 1) (y := 2 * N - 3) zero_lt_one 1
        (by rw [hbase]; norm_num; linarith) (by rw [hbase]; norm_num; linarith)
      rw [hbase] at hc
      simpa using hc
    have h2T : invPotential 1 (2 * N - 3) + 2 = 2 * T := by
      change _ = 2 * (invPotential 1 N + 1 / 2)
      rw [hinv2N, hinvN]
      ring
    have hT0 : 0 ≤ T := by
      change 0 ≤ invPotential 1 N + 1 / 2
      rw [hinvN]
      linarith
    rcases b1_one_way_lower_bound (by linarith : 2 ≤ N) with ⟨s, t, ht_max⟩
    rw [h2T] at ht_max
    have hv0 : (initialState N).Valid 1 := initialState_valid 1 (by linarith)
    rcases exists_trace_reach_exact hv0 (by simp [hT0]) t ht_max with
      ⟨sc, t_ex, hsc_pos, hmax_ex⟩
    have hfold_init : foldState T (initialState N) = initialState N := by
      ext y <;> simp [foldState_pos, foldState_stomach, foldState_back, foldState_stocks,
        foldPos_def, hT0, Finsupp.mapDomain_single]
    have hfold_end : (foldState T sc).pos = 0 := by
      simp [foldState_pos, foldPos_def, hsc_pos]
      linarith
    have hfold_max : T ≤ (hfold_init ▸ foldTrace T hT0 t_ex (by linarith)).maxPos := by
      rw [maxPos_cast_start hfold_init]
      exact foldTrace_maxPos_ge hT0 t_ex (by simp [hT0]) (by linarith) (by linarith)
    exact ⟨foldState T sc, hfold_init ▸ foldTrace T hT0 t_ex (by linarith), hfold_end, hfold_max⟩

/-- Theorem 3.3 (exact value for $1 \le N \le 6$): in the round-trip variant with $B = 1$ and
$1 \le N \le 6$, the optimal round-trip penetration is $p_1^{-1}(N) + 1/2$. -/
theorem b1_round_trip_exact_le_six {N : ℝ} (hN1 : 1 ≤ N) (hN6 : N ≤ 6) :
    CanRoundTrip 1 N (invPotential 1 N + 1 / 2) ∧
    ∀ c, CanRoundTrip 1 N c → c ≤ invPotential 1 N + 1 / 2 := by
  refine ⟨b1_round_trip_lower_bound_le_six hN1 hN6, fun c hc ↦ ?_⟩
  have hub := round_trip_upper_bound (B := 1) one_pos (by norm_num; linarith) hc
  simpa using hub

private lemma b1_deliver_pow3_clean (j : ℕ) :
    ∃ (s : CamelState) (_t : CamelTrace 1 (initialState ((3 ^ j : ℕ) : ℝ)) s),
      s.pos = 0 ∧ s.stomach = 0 ∧ s.back = 0 ∧ 1 ≤ s.stocks (j : ℝ) := by
  induction j with
  | zero =>
    refine ⟨initialState 1, ?_, rfl, ?_, rfl, ?_⟩
    · have h30 : ((3 ^ 0 : ℕ) : ℝ) = 1 := by norm_num
      rw [h30]
      exact .nil _
    · simp [initialState_stomach]
    · simp [initialState_stocks]
  | succ j ih =>
    rcases ih with ⟨s, t, hs_pos, hs_st, hs_back, hs_stk⟩
    have hpow_cast : ((3 ^ (j + 1) : ℕ) : ℝ) = 3 * ((3 ^ j : ℕ) : ℝ) := by
      push_cast; rw [pow_succ']
    by_cases hj0 : j = 0
    · subst hj0
      rw [hpow_cast]
      have h31 : 3 * ((3 ^ 0 : ℕ) : ℝ) = 3 := by norm_num
      rw [h31]
      rcases initThreeTrace with ⟨tr0, _⟩
      let s₃ : CamelState := { pos := 0, stomach := 2, back := 1, stocks := 0 }
      let s₄ : CamelState := { s₃ with pos := 1, stomach := 1 }
      have h4 : { s₃ with pos := 1, stomach := s₃.stomach - |(1 : ℝ) - s₃.pos| } = s₄ := by
        ext <;> simp [s₃, s₄]; norm_num
      let s₅ : CamelState :=
        { s₄ with back := s₄.back - 1, stocks := s₄.stocks + Finsupp.single s₄.pos 1 }
      let s₆ : CamelState := { s₅ with pos := 0, stomach := s₅.stomach - |(0 : ℝ) - s₅.pos| }
      let tr := tr0.append (.cons (h4 ▸ .walk s₃ 1 zero_le_one (by simp [s₃]))
        (.cons (.drop s₄ 1 (by simp [s₄, s₃]))
          (.cons (.walk s₅ 0 le_rfl (by simp [s₅, s₄])) (.nil s₆))))
      exact ⟨s₆, tr, rfl, by simp [s₆, s₅, s₄], by simp [s₆, s₅, s₄, s₃],
        by simp [s₆, s₅, s₄]⟩
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hn : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      have he1 : 1 ≤ t.eatenCount := by
        by_contra h0
        push Not at h0
        have he0 : t.eatenCount = 0 := by omega
        have hwd : t.walkDist = 0 := by
          have h1 := (t.eatenCount_eq_zero_dist_le_stomach
            (le_of_eq (initialState_nat_stomach (3 ^ j)).symm) he0).1
          rw [initialState_nat_stomach] at h1
          linarith [t.walkDist_nonneg]
        have hall := (trace_zero_dist_zero_eaten (initialState_nat_stomach (3 ^ j)) t hwd he0).2.2.1
        have hle : s.stocks (j : ℝ) ≤ s.allBananas (j : ℝ) := by simp [CamelState.allBananas_def]
        rw [hall, initialState_nat_allBananas] at hle
        have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
        simp [hjne] at hle
        omega
      rcases b1_prep_to_pos hn
          (by
            have h1 : (1 : ℝ) ≤ (3 ^ j : ℕ) := by exact_mod_cast hn
            linarith : ((3 ^ j : ℕ) : ℝ) + 1 ≤ 3 * ((3 ^ j : ℕ) : ℝ))
          le_rfl with
        ⟨tr_prep⟩
      have hx1 : (3 * ((3 ^ j : ℕ) : ℝ) - ((3 ^ j : ℕ) : ℝ) - 1) /
          (2 * ((3 ^ j : ℕ) : ℝ) - 1) = 1 :=
        (div_eq_one_iff_eq (by
          have h1 : (1 : ℝ) ≤ (3 ^ j : ℕ) := by exact_mod_cast hn
          linarith)).mpr (by ring)
      rw [hx1] at tr_prep
      let s_mid : CamelState :=
        { pos := 1, stomach := 1, back := 0, stocks := Finsupp.single 1 (3 ^ j) }
      change CamelTrace 1 (initialState (3 * ((3 ^ j : ℕ) : ℝ))) s_mid at tr_prep
      rcases first_eat_from_nat rfl t he1 with
        ⟨sb, tr2, hsb_pos, hsb_st, hsb_back, hsb_all, _⟩
      rcases trace_mid_to_shift_eat hn hsb_pos hsb_st hsb_back hsb_all with ⟨tr_sb⟩
      let tr_sh := addStocksTrace (Finsupp.single 1 1) (shiftTrace zero_le_one tr2)
      let s_ret : CamelState :=
        { shiftState 1 s with stocks := (shiftState 1 s).stocks + Finsupp.single 1 1 }
      have hs_ret_pos : s_ret.pos = 1 := by simp [s_ret, shiftState_pos, hs_pos]
      have hs_ret_st : s_ret.stomach = 0 := hs_st
      have hs_ret_back : s_ret.back = 0 := hs_back
      have hjp : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      have hs_map : (shiftState 1 s).stocks ((j + 1 : ℕ) : ℝ) = s.stocks (j : ℝ) := by
        rw [hjp, shiftState_stocks]
        exact Finsupp.mapDomain_apply_of_injective (add_left_injective 1) s.stocks (j : ℝ)
      have hs_ret_1 : 1 ≤ s_ret.stocks s_ret.pos := by
        rw [hs_ret_pos]
        simp [s_ret]
      let s_eat : CamelState :=
        { s_ret with
          stocks := s_ret.stocks - Finsupp.single s_ret.pos 1,
          stomach := s_ret.stomach + 1 }
      let s_fin : CamelState :=
        { s_eat with pos := 0, stomach := s_eat.stomach - |0 - s_eat.pos| }
      have hwalk_ok : |0 - s_eat.pos| ≤ s_eat.stomach := by
        change |0 - s_ret.pos| ≤ s_ret.stomach + 1
        rw [hs_ret_pos, hs_ret_st, zero_add, zero_sub, abs_neg, abs_one]
      have hs_fin_st : s_fin.stomach = 0 := by
        change s_ret.stomach + 1 - |0 - s_ret.pos| = 0
        rw [hs_ret_pos, hs_ret_st, zero_add, zero_sub, abs_neg, abs_one, sub_self]
      have hfin_stk : 1 ≤ s_fin.stocks ((j + 1 : ℕ) : ℝ) := by
        change 1 ≤ s_eat.stocks ((j + 1 : ℕ) : ℝ)
        simp only [s_eat, s_ret, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        rw [hs_map, hs_ret_pos]
        have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 1 := by
          intro heq
          have : j + 1 = 1 := by exact_mod_cast heq
          omega
        have hs0 : Finsupp.single (1 : ℝ) 1 ((j + 1 : ℕ) : ℝ) = 0 :=
          Finsupp.single_eq_of_ne hne1
        rw [hs0]
        omega
      rw [hpow_cast]
      exact ⟨s_fin, tr_prep.append (tr_sb.append (tr_sh.append
        (.cons (.eatFromStock s_ret (by rw [hs_ret_st]; norm_num) hs_ret_1)
          (.cons (.walk s_eat 0 le_rfl hwalk_ok) (.nil _))))),
        rfl, hs_fin_st, hs_ret_back, hfin_stk⟩

private lemma b1_deliver_prefix_nat (k : ℕ) :
    ∃ (E : ℝ →₀ ℕ) (_t : CamelTrace 1 (initialState (((3 ^ (k + 1) - 3) / 2 : ℕ) : ℝ))
      { pos := 0, stomach := 0, back := 0, stocks := E }),
      ∀ j, 1 ≤ j → j ≤ k → 1 ≤ E (j : ℝ) := by
  induction k with
  | zero =>
    refine ⟨0, ?_, fun j hj1 hj0 ↦ by omega⟩
    have hinit : initialState (((3 ^ (0 + 1) - 3) / 2 : ℕ) : ℝ) =
        { pos := 0, stomach := 0, back := 0, stocks := 0 } := by
      ext <;> simp [initialState_pos, initialState_stomach, initialState_back,
        initialState_stocks]
    exact hinit ▸ .nil _
  | succ k ih =>
    rcases ih with ⟨E, tE, hE⟩
    rcases b1_deliver_pow3_clean (k + 1) with ⟨s1, t1, hs1_pos, hs1_st, hs1_back, hs1_stk⟩
    have hsum_nat : (3 ^ (k + 1 + 1) - 3) / 2 = (3 ^ (k + 1) - 3) / 2 + 3 ^ (k + 1) := by
      have hpow : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
      have hge3 : 3 ≤ 3 ^ (k + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have hinit_split :
        initialState (((3 ^ (k + 1 + 1) - 3) / 2 : ℕ) : ℝ) =
        { initialState (((3 ^ (k + 1) - 3) / 2 : ℕ) : ℝ) with
          stocks := (initialState (((3 ^ (k + 1) - 3) / 2 : ℕ) : ℝ)).stocks +
            (initialState ((3 ^ (k + 1) : ℕ) : ℝ)).stocks } := by
      ext y
      · simp [initialState_pos]
      · simp [initialState_stomach]
      · simp [initialState_back]
      · simp only [initialState_stocks, Nat.floor_natCast, hsum_nat, ← Finsupp.single_add]
    have h1_add := addStocksTrace (initialState ((3 ^ (k + 1) : ℕ) : ℝ)).stocks tE
    have h1_end :
        { ({ pos := 0, stomach := 0, back := 0, stocks := E } : CamelState) with
          stocks := E + (initialState ((3 ^ (k + 1) : ℕ) : ℝ)).stocks } =
        { initialState ((3 ^ (k + 1) : ℕ) : ℝ) with
          stocks := (initialState ((3 ^ (k + 1) : ℕ) : ℝ)).stocks + E } := by
      ext y
      · simp [initialState_pos]
      · exact (initialState_nat_stomach (3 ^ (k + 1))).symm
      · simp [initialState_back]
      · simp [add_comm]
    have h2_add := addStocksTrace E t1
    have hfin_eq :
        { s1 with stocks := s1.stocks + E } =
        { pos := 0, stomach := 0, back := 0, stocks := s1.stocks + E } := by
      ext y <;> simp [hs1_pos, hs1_st, hs1_back]
    refine ⟨s1.stocks + E, ?_, fun j hj1 hj2 ↦ ?_⟩
    · exact (hinit_split ▸ h1_add).append (h1_end ▸ (hfin_eq ▸ h2_add))
    · simp only [Finsupp.coe_add, Pi.add_apply]
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · omega
      · have := hE j hj1 (by omega)
        omega

private lemma b1_walk_down_to_zero (k : ℕ) :
    ∀ (s : CamelState), s.pos = (k : ℝ) → 0 ≤ s.stomach →
      (∀ j, 1 ≤ j → j ≤ k → 1 ≤ s.stocks (j : ℝ)) →
      ∃ (s' : CamelState) (_t : CamelTrace 1 s s'), s'.pos = 0 := by
  induction k with
  | zero =>
    intro s hs _ _
    exact ⟨s, .nil s, by simpa using hs⟩
  | succ k ih =>
    intro s hs_pos hst_nonneg hstk
    have hstk_k1 : 1 ≤ s.stocks ((k + 1 : ℕ) : ℝ) := hstk (k + 1) (by omega) le_rfl
    by_cases hst1 : 1 ≤ s.stomach
    · let s₁ : CamelState :=
        { s with pos := (k : ℝ), stomach := s.stomach - |(k : ℝ) - s.pos| }
      have hwalk : |(k : ℝ) - s.pos| ≤ s.stomach := by
        rw [hs_pos]
        have hdiff : (k : ℝ) - ((k + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [hdiff, abs_neg, abs_one]
        exact hst1
      have hs₁_st : 0 ≤ s₁.stomach := sub_nonneg.mpr hwalk
      have hs₁_stk : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ s₁.stocks (j : ℝ) := fun j hj1 hjk ↦
        hstk j hj1 (by omega)
      rcases ih s₁ rfl hs₁_st hs₁_stk with ⟨s', tr', hs'⟩
      exact ⟨s', .cons (.walk s (k : ℝ) (Nat.cast_nonneg k) hwalk) tr', hs'⟩
    · push Not at hst1
      have hs_pos_k1 : 1 ≤ s.stocks s.pos := by rwa [hs_pos]
      let s_eat : CamelState :=
        { s with
          stocks := s.stocks - Finsupp.single s.pos 1,
          stomach := s.stomach + 1 }
      let s₁ : CamelState :=
        { s_eat with pos := (k : ℝ), stomach := s_eat.stomach - |(k : ℝ) - s_eat.pos| }
      have hwalk : |(k : ℝ) - s_eat.pos| ≤ s_eat.stomach := by
        change |(k : ℝ) - s.pos| ≤ s.stomach + 1
        rw [hs_pos]
        have hdiff : (k : ℝ) - ((k + 1 : ℕ) : ℝ) = -1 := by push_cast; ring
        rw [hdiff, abs_neg, abs_one]
        linarith
      have hs₁_st : 0 ≤ s₁.stomach := sub_nonneg.mpr hwalk
      have hs₁_stk : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ s₁.stocks (j : ℝ) := by
        intro j hj1 hjk
        dsimp only [s₁, s_eat]
        rw [hs_pos]
        simp only [Finsupp.coe_tsub, Pi.sub_apply]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ (j : ℝ) := by
          intro heq
          have : k + 1 = j := by exact_mod_cast heq
          omega
        rw [Finsupp.single_eq_of_ne hne.symm]
        have hjk' := hstk j hj1 (by omega)
        omega
      rcases ih s₁ rfl hs₁_st hs₁_stk with ⟨s', tr', hs'⟩
      exact ⟨s', .cons (.eatFromStock s (le_of_lt hst1) hs_pos_k1)
        (.cons (.walk s_eat (k : ℝ) (Nat.cast_nonneg k) hwalk) tr'), hs'⟩

/-- Theorem 3.3 (lower bound for integer $N \ge 1$): in the round-trip variant with $B = 1$
and any integer $N \ge 1$, the camel can penetrate $p_1^{-1}(N) + 1/2$ miles into the desert
and return to the border $0$. -/
theorem b1_round_trip_lower_bound_nat {N : ℕ} (hN : 1 ≤ N) :
    CanRoundTrip 1 (N : ℝ) (invPotential 1 (N : ℝ) + 1 / 2) := by
  by_cases hN6 : N ≤ 6
  · exact b1_round_trip_lower_bound_le_six (by exact_mod_cast hN) (by exact_mod_cast hN6)
  · push Not at hN6
    rcases exists_pow_three_interval (by
      have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
      linarith : (1 : ℝ) ≤ (N : ℝ) / 2) with ⟨k, hk1, hk2⟩
    let n : ℕ := (3 ^ (k + 1) - 3) / 2
    have hpow_le : 2 * 3 ^ k ≤ N := by
      have h1 : (2 * 3 ^ k : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h1
    have hpow_le2 : N ≤ 2 * 3 ^ (k + 1) := by
      have h1 : (N : ℝ) ≤ 2 * (3 : ℝ) ^ (k + 1) := by linarith
      exact_mod_cast h1
    have h2n_eq : 2 * n = 3 ^ (k + 1) - 3 := by
      have hdiv : 2 ∣ 3 ^ (k + 1) - 3 := by
        have hp := pow_three_odd (k + 1)
        rcases hp with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          have : 3 ≤ 3 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ k + 1)
            omega
          omega
        exact ⟨m - 1, by omega⟩
      exact Nat.mul_div_cancel' hdiv
    have h3_ge : 3 ≤ 3 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ k + 1)
      omega
    have hn_le_N : n + 2 ≤ N := by
      have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    let M : ℕ := N - n
    have hM2 : 2 ≤ M := by omega
    have hM_real : (M : ℝ) = (N : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    let T : ℝ := invPotential 1 (N : ℝ) + 1 / 2
    have hT_ge : (k : ℝ) + 1 ≤ T := by
      have hk_eq : (k : ℝ) + 1 / 2 = invPotential 1 (2 * (3 : ℝ) ^ k) := by
        have hbase : 1 + 2 / (1 : ℝ) = 3 := by norm_num
        have hc := invPotential_linear_cell (B := 1) (y := 2 * (3 : ℝ) ^ k) zero_lt_one k
          (by rw [hbase]; nlinarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity])
          (by rw [hbase, pow_succ']; nlinarith [show (0 : ℝ) < (3 : ℝ) ^ k by positivity])
        rw [hbase] at hc
        have hpow_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
        rw [hc]
        field_simp [hpow_ne]
        ring
      have hmono : invPotential 1 (2 * (3 : ℝ) ^ k) ≤ invPotential 1 (N : ℝ) :=
        invPotential_mono zero_lt_one (by positivity) (by linarith)
      change (k : ℝ) + 1 ≤ invPotential 1 (N : ℝ) + 1 / 2
      linarith
    have hT0 : 0 ≤ T := by
      have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      linarith
    have h2Tk_eq : invPotential 1 (2 * (M : ℝ) - 3) + 2 = 2 * T - (k : ℝ) := by
      have h2M3 : 2 * (M : ℝ) - 3 = 2 * (N : ℝ) - (3 : ℝ) ^ (k + 1) := by
        have h2n_r : 2 * (n : ℝ) = (3 : ℝ) ^ (k + 1) - 3 := by
          have : 2 * n + 3 = 3 ^ (k + 1) := by omega
          have h1 : (2 * (n : ℝ)) + 3 = (3 : ℝ) ^ (k + 1) := by exact_mod_cast this
          linarith
        rw [hM_real]
        linarith
      have hbase : 1 + 2 / (1 : ℝ) = 3 := by norm_num
      have hpow_ne : (3 : ℝ) ^ k ≠ 0 := by positivity
      have hpow1_ne : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hpow_succ : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
      have hpow_succ2 : (3 : ℝ) ^ (k + 1 + 1) = 3 * (3 : ℝ) ^ (k + 1) := by ring
      rcases le_or_gt (N : ℝ) ((3 : ℝ) ^ (k + 1)) with hN_le | hN_gt
      · have hinvN : invPotential 1 (N : ℝ) =
            (k : ℝ) + (1 / 2 : ℝ) * ((N : ℝ) / (3 : ℝ) ^ k - 1) := by
          have hc := invPotential_linear_cell (B := 1) (y := (N : ℝ)) zero_lt_one k
            (by rw [hbase]; linarith) (by rw [hbase]; exact hN_le)
          rw [hbase] at hc; simpa using hc
        have hinvM : invPotential 1 (2 * (M : ℝ) - 3) =
            (k : ℝ) + (1 / 2 : ℝ) * ((2 * (M : ℝ) - 3) / (3 : ℝ) ^ k - 1) := by
          have hc := invPotential_linear_cell (B := 1) (y := 2 * (M : ℝ) - 3) zero_lt_one k
            (by rw [hbase, h2M3]; linarith)
            (by rw [hbase, h2M3]; linarith)
          rw [hbase] at hc; simpa using hc
        change invPotential 1 (2 * (M : ℝ) - 3) + 2 = 2 * (invPotential 1 (N : ℝ) + 1 / 2) - (k : ℝ)
        rw [hinvM, hinvN, h2M3, pow_succ']
        field_simp [hpow_ne]
        ring
      · have hinvN : invPotential 1 (N : ℝ) =
            ((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((N : ℝ) / (3 : ℝ) ^ (k + 1) - 1) := by
          have hc := invPotential_linear_cell (B := 1) (y := (N : ℝ)) zero_lt_one (k + 1)
            (by rw [hbase]; exact le_of_lt hN_gt)
            (by rw [hbase]; linarith)
          rw [hbase] at hc; simpa using hc
        have hinvM : invPotential 1 (2 * (M : ℝ) - 3) =
            ((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((2 * (M : ℝ) - 3) / (3 : ℝ) ^ (k + 1) - 1) := by
          have hc := invPotential_linear_cell (B := 1) (y := 2 * (M : ℝ) - 3) zero_lt_one (k + 1)
            (by rw [hbase, h2M3]; linarith)
            (by rw [hbase, h2M3]; linarith)
          rw [hbase] at hc; simpa using hc
        change invPotential 1 (2 * (M : ℝ) - 3) + 2 = 2 * (invPotential 1 (N : ℝ) + 1 / 2) - (k : ℝ)
        rw [hinvM, hinvN, h2M3]
        push_cast
        field_simp [hpow1_ne]
        ring
    rcases b1_deliver_prefix_nat k with ⟨E, t_deliv, hE⟩
    rcases b1_one_way_lower_bound (by exact_mod_cast hM2 : (2 : ℝ) ≤ (M : ℝ)) with
      ⟨s_ow, t_ow, ht_ow⟩
    rw [h2Tk_eq] at ht_ow
    have hvM : (initialState (M : ℝ)).Valid 1 := initialState_valid 1 (by positivity)
    rcases exists_trace_reach_exact hvM (by simp; linarith) t_ow ht_ow with
      ⟨sc, t_ex, hsc_pos, hmax_ex⟩
    have hfold_init : foldState T (initialState (M : ℝ)) = initialState (M : ℝ) := by
      ext y <;> simp [foldState_pos, foldState_stomach, foldState_back, foldState_stocks,
        foldPos_def, hT0, Finsupp.mapDomain_single]
    have hfold_end_pos : (foldState T sc).pos = (k : ℝ) := by
      simp [foldState_pos, foldPos_def, hsc_pos]
      linarith
    have ht_fold_max : T ≤ (hfold_init ▸ foldTrace T hT0 t_ex (by linarith)).maxPos := by
      rw [maxPos_cast_start hfold_init]
      exact foldTrace_maxPos_ge hT0 t_ex (by simp [hT0]) (by linarith) (by linarith)
    let tr_fold := hfold_init ▸ foldTrace T hT0 t_ex (by linarith)
    let tr_deliv_lifted := addStocksTrace (initialState (M : ℝ)).stocks t_deliv
    have hinit_N :
        initialState (N : ℝ) =
        { initialState (n : ℝ) with
          stocks := (initialState (n : ℝ)).stocks + (initialState (M : ℝ)).stocks } := by
      have hfln : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast _
      have hflM : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast _
      have hflN : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast _
      have hsumNM : n + M = N := by omega
      ext y
      · simp [initialState_pos]
      · simp [initialState_stomach]
      · simp [initialState_back]
      · simp only [initialState_stocks, hfln, hflM, hflN, ← Finsupp.single_add, hsumNM]
    have hmid_N :
        { initialState (M : ℝ) with stocks := (initialState (M : ℝ)).stocks + E } =
        { ({ pos := 0, stomach := 0, back := 0, stocks := E } : CamelState) with
          stocks := E + (initialState (M : ℝ)).stocks } := by
      ext y
      · simp [initialState_pos]
      · simp [initialState_stomach]
      · simp [initialState_back]
      · simp [add_comm]
    let tr_fold_E := addStocksTrace E tr_fold
    have hv_end : (foldState T sc).Valid 1 :=
      (tr_fold.valid hvM)
    have hst_end : 0 ≤ ({ foldState T sc with stocks := (foldState T sc).stocks + E }).stomach :=
      hv_end.2.1
    have hstk_end : ∀ j, 1 ≤ j → j ≤ k →
        1 ≤ ({ foldState T sc with stocks := (foldState T sc).stocks + E }).stocks (j : ℝ) := by
      intro j hj1 hjk
      simp only [Finsupp.coe_add, Pi.add_apply]
      have := hE j hj1 hjk
      omega
    rcases b1_walk_down_to_zero k { foldState T sc with stocks := (foldState T sc).stocks + E }
        hfold_end_pos hst_end hstk_end with
      ⟨s_fin, tr_down, hs_fin_pos⟩
    let tr_tail : CamelTrace 1
        { ({ pos := 0, stomach := 0, back := 0, stocks := E } : CamelState) with
          stocks := E + (initialState (M : ℝ)).stocks } s_fin :=
      hmid_N ▸ (tr_fold_E.append tr_down)
    let tr_full : CamelTrace 1 (initialState (N : ℝ)) s_fin :=
      (hinit_N ▸ tr_deliv_lifted).append tr_tail
    refine ⟨s_fin, tr_full, hs_fin_pos, ?_⟩
    have htail_max : tr_tail.maxPos = (tr_fold_E.append tr_down).maxPos :=
      maxPos_cast_start hmid_N _
    have hle1 : T ≤ tr_fold_E.maxPos := by
      dsimp only [tr_fold_E]
      rw [addStocksTrace_maxPos]
      exact ht_fold_max
    dsimp only [tr_full]
    rw [CamelTrace.maxPos_append, htail_max, CamelTrace.maxPos_append]
    exact le_trans hle1 (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Theorem 3.3 (exact value for integer $N \ge 1$): in the round-trip variant with $B = 1$
and any integer $N \ge 1$, the optimal round-trip penetration is $p_1^{-1}(N) + 1/2$. -/
theorem b1_round_trip_exact_nat {N : ℕ} (hN : 1 ≤ N) :
    CanRoundTrip 1 (N : ℝ) (invPotential 1 (N : ℝ) + 1 / 2) ∧
    ∀ c, CanRoundTrip 1 (N : ℝ) c → c ≤ invPotential 1 (N : ℝ) + 1 / 2 := by
  refine ⟨b1_round_trip_lower_bound_nat hN, fun c hc ↦ ?_⟩
  have hub := round_trip_upper_bound (B := 1) one_pos (by exact_mod_cast hN) hc
  simpa using hub

/-- Theorem 3.3 (lower bound, valid domain): for $B = 1$, $p_1^{-1}(N) + 1/2$ round-trip
penetration is achievable whenever $1 \le N \le 6$ or $N \in \mathbb{N}$ ($N \ge 1$). -/
theorem b1_round_trip_lower_bound {N : ℝ} (hN : 1 ≤ N)
    (hdom : N ≤ 6 ∨ N = (⌊N⌋₊ : ℝ)) :
    CanRoundTrip 1 N (invPotential 1 N + 1 / 2) := by
  rcases hdom with hle6 | hnat
  · exact b1_round_trip_lower_bound_le_six hN hle6
  · have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
    rw [hnat]
    exact b1_round_trip_lower_bound_nat hfl1

/-- Theorem 3.3 (exact value, valid domain): for $B = 1$ and $N \ge 1$ with $N \le 6$ or
$N \in \mathbb{N}$, the optimal round-trip penetration is $p_1^{-1}(N) + 1/2$. -/
theorem b1_round_trip_exact {N : ℝ} (hN : 1 ≤ N)
    (hdom : N ≤ 6 ∨ N = (⌊N⌋₊ : ℝ)) :
    CanRoundTrip 1 N (invPotential 1 N + 1 / 2) ∧
    ∀ c, CanRoundTrip 1 N c → c ≤ invPotential 1 N + 1 / 2 := by
  refine ⟨b1_round_trip_lower_bound hN hdom, fun c hc ↦ ?_⟩
  have hub := round_trip_upper_bound (B := 1) one_pos (by norm_num; linarith) hc
  simpa using hub

end Papers.arxiv_2404_02828
