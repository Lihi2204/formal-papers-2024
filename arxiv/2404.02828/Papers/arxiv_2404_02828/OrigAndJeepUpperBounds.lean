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

/-!
# Section 2: Jeep Round-Trip Bounds and Original Camel Upper Bounds (Theorems 2.3–2.4, Cor. 2.5)

This module formalizes the remaining upper bounds of Section 2 of Michiel de Bondt,
*"A camel with a less strict diet"*, `arXiv:2404.02828v1`:

* **Theorem 2.3** (`round_trip_b2_jeep_upper_bound_le6`, `round_trip_b2_jeep_upper_bound_ge6`):
  In the round-trip variant with back capacity $B = 2$, the camel can penetrate at most
  $(N - 4)/6 + 2$ miles when $4 \le N \le 6$, and at most $(N - 5)/3 + 2$ miles when
  $6 \le N \le 8$.
* **Theorem 2.4** (`orig_one_way_upper_bound`): In David Klarner's original camel-banana problem
  ($B_{\mathrm{orig}} = 1$, stomach capacity $1$) with $N \ge 3$ bananas, the camel cannot
  penetrate farther than $\frac{1}{2} p_2^{-1}\!\left(\frac{2}{3}(N - 1)\right) + 2\frac{1}{6}$
  miles into the desert.
* **Corollary 2.5** (`orig_one_way_upper_bound_pow_two`): For $k \ge 1$ and $0 \le f \le 2$, with
  $2^k + f$ bananas in the original camel-banana problem, the camel cannot penetrate farther than
  $\frac{1}{2} k + 1\frac{5}{6} + \frac{f - 1}{3 \cdot 2^{k - 1}}$ miles into the desert.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Trace splitting, `minPos`, and `fuelRight` helpers -/

private lemma CamelTrace.maxPos_le_right_add_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    t.maxPos ≤ s₂.pos + t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.maxPos_nil, CamelTrace.walkDist_nil]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos_cons, CamelTrace.walkDist_cons]
    have hstep : s₁'.pos - s₂'.pos ≤ h.dist := by
      cases h with
      | walk x' _ _ =>
        simp only [CamelStep.dist_walk]
        have : s₁'.pos - x' = -(x' - s₁'.pos) := by ring
        rw [this]
        exact neg_le_abs _
      | _ => simp
    have htr : s₂'.pos - s₃'.pos ≤ tr.walkDist := by
      have h1 := tr.end_sub_start_le_walkDist
      rw [abs_sub_comm] at h1
      exact le_trans (le_abs_self _) h1
    have hd0 : 0 ≤ h.dist := by cases h <;> simp
    exact max_le (by linarith) (by linarith)

private lemma CamelTrace.exists_split_maxPos_append {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos = t.maxPos ∧ t₁.append t₂ = t := by
  induction t with
  | nil a => exact ⟨a, .nil a, .nil a, rfl, rfl⟩
  | @cons s₁' s₂' s₃' h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, happ⟩
    simp only [CamelTrace.maxPos_cons]
    rcases le_total tr.maxPos s₁'.pos with hle | hge
    · rw [max_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl, rfl⟩
    · rw [max_eq_right hge]
      exact ⟨sm, .cons h t₁, t₂, hsm, congrArg (CamelTrace.cons h) happ⟩

private noncomputable def CamelTrace.minPos {B : ℕ} {s₁ s₂ : CamelState} :
    CamelTrace B s₁ s₂ → ℝ
  | .nil s => s.pos
  | .cons (s₁ := s₁) _ t => min s₁.pos t.minPos

private lemma CamelTrace.left_ge_minPos {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.minPos ≤ s₁.pos := by
  cases t with
  | nil _ => exact le_rfl
  | cons _ _ => exact min_le_left _ _

private lemma CamelTrace.minPos_append {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (t₁ : CamelTrace B s₁ s₂) (t₂ : CamelTrace B s₂ s₃) :
    (t₁.append t₂).minPos = min t₁.minPos t₂.minPos := by
  induction t₁ with
  | nil _ =>
    simp [CamelTrace.append_nil, CamelTrace.minPos, t₂.left_ge_minPos]
  | cons _ t₁ ih =>
    simp [CamelTrace.append_cons, CamelTrace.minPos, ih, min_assoc]

private lemma CamelTrace.exists_split_minPos_append {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos = t.minPos ∧ t₁.append t₂ = t := by
  induction t with
  | nil a => exact ⟨a, .nil a, .nil a, rfl, rfl⟩
  | @cons s₁' s₂' s₃' h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, happ⟩
    simp only [CamelTrace.minPos]
    rcases le_total s₁'.pos tr.minPos with hle | hge
    · rw [min_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl, rfl⟩
    · rw [min_eq_right hge]
      exact ⟨sm, .cons h t₁, t₂, hsm, congrArg (CamelTrace.cons h) happ⟩

private lemma CamelTrace.distIn_ge_of_minPos_cross {B : ℕ} {y z : ℝ} (hyz : y ≤ z)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) (hmin : t.minPos ≤ y) (hs₂ : z ≤ s₂.pos) :
    z - y ≤ t.distIn y z := by
  rcases t.exists_split_minPos_append with ⟨sm, t₁, t₂, hsm, happ⟩
  have h1 := t₂.distIn_ge_of_cross_right hyz (by linarith) hs₂
  rw [← happ, CamelTrace.distIn_append]
  linarith [t₁.distIn_nonneg y z]

private lemma fuelRight_def_local (a : ℝ) (s : CamelState) :
    fuelRight a s = (if a ≤ s.pos then s.stomach + (s.back : ℝ) else 0) +
      s.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) :=
  rfl

private lemma fuelRight_initialState_of_pos {N a : ℝ} (ha : 0 < a) :
    fuelRight a (initialState N) = 0 := by
  rw [fuelRight_def_local, initialState_pos, initialState_stocks,
    Finsupp.sum_single_index (by simp)]
  simp [not_le_of_gt ha]

private lemma fuelRight_le_totalFuel {B : ℕ} (a : ℝ) {s : CamelState} (hv : s.Valid B) :
    fuelRight a s ≤ s.totalFuel := by
  simp only [CamelState.valid_iff] at hv
  rcases hv with ⟨_, hst0, _, _, _⟩
  rw [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def,
    fuelRight_def_local]
  have h1 : (if a ≤ s.pos then s.stomach + (s.back : ℝ) else 0) ≤ s.stomach + (s.back : ℝ) := by
    split_ifs
    · exact le_rfl
    · exact add_nonneg hst0 (Nat.cast_nonneg _)
  have h2 : s.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) ≤
      s.stocks.sum (fun _ n ↦ (n : ℝ)) :=
    Finsupp.sum_le_sum (fun _ _ ↦ by split_ifs <;> simp)
  push_cast
  linarith

private lemma fuelRight_ge_of_le_pos {a : ℝ} {s : CamelState} (ha : a ≤ s.pos) :
    s.stomach + (s.back : ℝ) + (s.stocks s.pos : ℝ) ≤ fuelRight a s := by
  rw [fuelRight_def_local, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ha))]
  have hle : (s.stocks s.pos : ℝ) ≤ s.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) := by
    by_cases hmem : s.pos ∈ s.stocks.support
    · have hsingle := Finset.single_le_sum
        (f := fun x ↦ if a ≤ x then (s.stocks x : ℝ) else 0)
        (fun x _ ↦ by split_ifs <;> positivity) hmem
      rwa [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ha))] at hsingle
    · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero]
      exact Finsupp.sum_nonneg (fun _ _ ↦ by split_ifs <;> positivity)
  linarith

private lemma exists_split_last_eat_step {B : ℕ} {a b : CamelState} (t : CamelTrace B a b)
    (he : 1 ≤ t.eatenCount) :
    ∃ (sa sb : CamelState) (t₁ : CamelTrace B a sa) (h : CamelStep B sa sb)
      (t₂ : CamelTrace B sb b),
      h.eaten = 1 ∧ sb.stomach = sa.stomach + 1 ∧ t₂.eatenCount = 0 ∧
      t₁.append (.cons h t₂) = t := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons s₁ s₂ s₃ h tr ih =>
    by_cases htr : 1 ≤ tr.eatenCount
    · rcases ih htr with ⟨sa, sb, t₁, heat, t₂, hee, hsb, he2, happ⟩
      exact ⟨sa, sb, .cons h t₁, heat, t₂, hee, hsb, he2, congrArg (CamelTrace.cons h) happ⟩
    · have he0 : tr.eatenCount = 0 := by omega
      simp only [CamelTrace.eatenCount_cons, he0, add_zero] at he
      cases h with
      | drop _ _ => simp at he
      | pickUp _ _ _ => simp at he
      | walk _ _ _ => simp at he
      | eatFromBack hst hb =>
        exact ⟨s₁, _, .nil s₁, .eatFromBack s₁ hst hb, tr, rfl, rfl, he0, rfl⟩
      | eatFromStock hst hs =>
        exact ⟨s₁, _, .nil s₁, .eatFromStock s₁ hst hs, tr, rfl, rfl, he0, rfl⟩

/-! ### Theorem 2.3: Jeep-reasoning round-trip upper bound for $B = 2$ and $4 \le N \le 8$ -/

private lemma jeep_b2_pre_walk_lower {N T z w δ : ℝ} {sa sc : CamelState}
    (hv0 : (initialState N).Valid 2) (t_pre1 : CamelTrace 2 (initialState N) sc)
    (t_pre2 : CamelTrace 2 sc sa) (hsc_pos : sc.pos = T) (hsa_pos : sa.pos = z)
    (hwz : w ≤ z) (hzT : z ≤ T) (hδ_pos : 0 < δ) (hδ_w : δ ≤ w / 4)
    (hdef : (4 : ℝ) < fuelRight (w - δ) sa + (2 * T - (w - δ) - z)) :
    3 * (w - 2 * δ) + (2 * T - (w - δ) - z) ≤ (t_pre1.append t_pre2).walkDist := by
  let v : ℝ := w - δ
  have hεv : δ ≤ v := by simp only [v]; linarith
  have hv_z : v ≤ z := by simp only [v]; linarith
  have hv_T : v ≤ T := le_trans hv_z hzT
  have hd1 : T - v ≤ t_pre1.distIn v T :=
    t_pre1.distIn_ge_of_cross_right hv_T (by simp only [initialState_pos, v]; linarith)
      (by rw [hsc_pos])
  have hd2 : T - z ≤ t_pre2.distIn z T :=
    t_pre2.distIn_ge_of_cross_left hzT (by rw [hsc_pos]) (by rw [hsa_pos])
  have hsp2 := t_pre2.distIn_split hv_z hzT
  have hpre_vT : 2 * T - v - z ≤ (t_pre1.append t_pre2).distIn v T := by
    rw [CamelTrace.distIn_append]; linarith [t_pre2.distIn_nonneg v z]
  have h3pass : 3 * (v - δ) ≤ (t_pre1.append t_pre2).distIn δ v :=
    jeep_three_pass_bound_of_end_fuel hεv hv_T hv0 (by simp only [initialState_pos]; linarith)
      (fuelRight_initialState_of_pos hδ_pos) (t_pre1.append t_pre2) (by push_cast; linarith)
  have htot := (t_pre1.append t_pre2).distIn_le_walkDist (le_trans hεv hv_T)
  have hsp_tot := (t_pre1.append t_pre2).distIn_split hεv hv_T
  simp only [v] at h3pass ⊢
  linarith

private lemma round_trip_b2_jeep_upper_bound_max {N c : ℝ} (hN4 : 4 ≤ N) (hN8 : N ≤ 8)
    (hc : CanRoundTrip 2 N c) :
    c ≤ max ((N - 4) / 6 + 2) ((N - 5) / 3 + 2) := by
  let M : ℝ := max ((N - 4) / 6 + 2) ((N - 5) / 3 + 2)
  have hM2 : 2 ≤ M := le_trans (by linarith) (le_max_left _ _)
  rcases hc with ⟨s, t, hs_pos, hc_le⟩
  let T : ℝ := t.maxPos
  by_cases hT2 : T ≤ 2
  · exact le_trans hc_le (le_trans hT2 hM2)
  push Not at hT2
  have hv0 : (initialState N).Valid 2 := initialState_valid 2 (by linarith)
  have he_pos : 1 ≤ t.eatenCount := by
    by_contra h0
    push Not at h0
    have he0 : t.eatenCount = 0 := by omega
    have hwd_le := (t.eatenCount_eq_zero_dist_le_stomach hv0.2.1 he0).1
    rcases t.exists_split_maxPos with ⟨sc, t_out, t_ret, hsc, hwd_sp⟩
    have h1 := t_out.end_sub_start_le_walkDist
    have h0' : (initialState N).pos = 0 := rfl
    rw [hsc, h0', sub_zero] at h1
    have hout : T ≤ t_out.walkDist := le_trans (le_abs_self _) h1
    have hst1 : (initialState N).stomach < 1 := by
      rw [initialState_stomach]
      linarith [Nat.lt_floor_add_one N]
    linarith [t_ret.walkDist_nonneg]
  rcases exists_split_last_eat_step t he_pos with
    ⟨sa, sb, t_pre, heat, t_post, h_eat, hsb_st, he_post, happ⟩
  have hv_sa : sa.Valid 2 := t_pre.valid hv0
  have hv_sb : sb.Valid 2 := heat.valid hv_sa
  let z : ℝ := sa.pos
  have hsb_pos : sb.pos = z := by
    cases heat <;> first | rfl | simp at h_eat
  have hsa_ban : 1 ≤ (sa.back : ℝ) + (sa.stocks z : ℝ) := by
    cases heat with
    | eatFromBack _ hb =>
      have : (1 : ℝ) ≤ (sa.back : ℝ) := Nat.one_le_cast.mpr hb
      linarith [show (0 : ℝ) ≤ (sa.stocks z : ℝ) by positivity]
    | eatFromStock _ hs =>
      have : (1 : ℝ) ≤ (sa.stocks z : ℝ) := Nat.one_le_cast.mpr hs
      linarith [show (0 : ℝ) ≤ (sa.back : ℝ) by positivity]
    | _ => simp at h_eat
  have hpost_le : t_post.walkDist ≤ sb.stomach :=
    (t_post.eatenCount_eq_zero_dist_le_stomach hv_sb.2.1 he_post).1
  have hz_le_post : z ≤ t_post.walkDist := by
    have h1 := t_post.end_sub_start_le_walkDist
    rw [hs_pos, hsb_pos, zero_sub, abs_neg] at h1
    exact le_trans (le_abs_self _) h1
  have hz_le2 : z ≤ 2 := by
    have : sa.stomach ≤ 1 := by
      cases heat <;> first | assumption | simp at h_eat
    linarith [hv_sb.2.2.1]
  have hpost_max : t_post.maxPos ≤ 2 := by
    have h1 := t_post.maxPos_le_right_add_walkDist
    rw [hs_pos, zero_add] at h1
    have : sa.stomach ≤ 1 := by
      cases heat <;> first | assumption | simp at h_eat
    linarith [hv_sb.2.2.1]
  have hpre_max_eq : t_pre.maxPos = T := by
    have ht_max : T = max t_pre.maxPos (max z t_post.maxPos) := by
      change t.maxPos = _
      rw [← happ, CamelTrace.maxPos_append, CamelTrace.maxPos_cons]
    rcases max_cases t_pre.maxPos (max z t_post.maxPos) with ⟨hm, _⟩ | ⟨hm, _⟩
    · linarith
    · exfalso; linarith [max_le hz_le2 hpost_max]
  rcases t_pre.exists_split_maxPos_append with ⟨sc, t_pre1, t_pre2, hsc_pos, happ_pre⟩
  rw [hpre_max_eq] at hsc_pos
  have hpre_fuel : t_pre.walkDist + sa.totalFuel = N := by
    have h1 := t_pre.totalFuel_eq
    rw [initialState_totalFuel] at h1
    linarith
  have hsa_fuel1 : 1 ≤ sa.totalFuel := by
    rw [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def]
    push_cast
    have hst : (sa.stocks z : ℝ) ≤ sa.stocks.sum (fun _ n ↦ (n : ℝ)) := by
      by_cases hmem : z ∈ sa.stocks.support
      · exact Finset.single_le_sum (fun x _ ↦ Nat.cast_nonneg _) hmem
      · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero]
        exact Finsupp.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
    linarith [hv_sa.2.1]
  have hpre_wd_le : t_pre.walkDist ≤ N - 1 := by linarith
  suffices hT_le : T ≤ M from le_trans hc_le hT_le
  by_contra hM_lt
  push Not at hM_lt
  rcases le_or_gt z (T - 2) with hz1 | hz1
  · have hT3 : N - 1 < 3 * T - 2 := by
      have : (N - 5) / 3 + 2 < T := lt_of_le_of_lt (le_max_right _ _) hM_lt
      linarith
    let δ : ℝ := min ((T - 2) / 4) ((3 * T - 2 - (N - 1)) / 6)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_1 : δ ≤ (T - 2) / 4 := min_le_left _ _
    have hδ_2 : δ ≤ (3 * T - 2 - (N - 1)) / 6 := min_le_right _ _
    let v : ℝ := T - 2 - δ
    have hεv : δ ≤ v := by simp only [v]; linarith
    have hv_T2 : v ≤ T - 2 := by simp only [v]; linarith
    have hT2_T : T - 2 ≤ T := by linarith
    have hd1 := t_pre1.distIn_ge_of_cross_right hv_T2 (by simp [v]; linarith)
      (by rw [hsc_pos]; linarith)
    have hd2 := t_pre1.distIn_ge_of_cross_right hT2_T (by simp; linarith) (by rw [hsc_pos])
    have hd3 := t_pre2.distIn_ge_of_cross_left hT2_T (by rw [hsc_pos]) hz1
    have hsp1 := t_pre1.distIn_split hv_T2 hT2_T
    have hsp2 := t_pre2.distIn_split hv_T2 hT2_T
    have hpre_vT : 4 + δ ≤ t_pre.distIn v T := by
      rw [← happ_pre, CamelTrace.distIn_append]
      linarith [t_pre2.distIn_nonneg v (T - 2)]
    have h3pass : 3 * (v - δ) ≤ t_pre.distIn δ v :=
      jeep_three_pass_bound hεv (le_trans hv_T2 hT2_T) hv0 (by simp; linarith)
        (fuelRight_initialState_of_pos hδ_pos) t_pre (by push_cast; linarith)
    have htot := t_pre.distIn_le_walkDist (le_trans hεv (le_trans hv_T2 hT2_T))
    have hsp_tot := t_pre.distIn_split hεv (le_trans hv_T2 hT2_T)
    simp only [v] at h3pass hpre_vT
    linarith
  · rcases le_or_gt z (T - 3 / 2) with hz2 | hz2
    · have hT3 : N - 1 < 3 * T - 2 := by
        have : (N - 5) / 3 + 2 < T := lt_of_le_of_lt (le_max_right _ _) hM_lt
        linarith
      let δ : ℝ := min (z / 4) ((3 * T - 2 - (N - 1)) / 6)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_1 : δ ≤ z / 4 := min_le_left _ _
      have hδ_2 : δ ≤ (3 * T - 2 - (N - 1)) / 6 := min_le_right _ _
      have hfr : 1 ≤ fuelRight (z - δ) sa := by
        have h1 := fuelRight_ge_of_le_pos (s := sa) (by linarith : z - δ ≤ sa.pos)
        linarith [hv_sa.2.1]
      have hwd := jeep_b2_pre_walk_lower hv0 t_pre1 t_pre2 hsc_pos rfl le_rfl
        (by linarith) hδ_pos hδ_1 (by linarith)
      rw [happ_pre] at hwd
      linarith
    · rcases le_or_gt z 1 with hz_le1 | hz_gt1
      · have hT6 : N - 1 < 6 * T - 9 := by
          have : (N - 4) / 6 + 2 < T := lt_of_le_of_lt (le_max_left _ _) hM_lt
          linarith
        let w : ℝ := 2 * T - z - 3
        let δ : ℝ := min (w / 4) ((6 * T - 9 - (N - 1)) / 6)
        have hδ_pos : 0 < δ := lt_min (by simp only [w]; linarith) (by linarith)
        have hδ_1 : δ ≤ w / 4 := min_le_left _ _
        have hδ_2 : δ ≤ (6 * T - 9 - (N - 1)) / 6 := min_le_right _ _
        have hfr : 1 ≤ fuelRight (w - δ) sa := by
          have h1 := fuelRight_ge_of_le_pos (s := sa) (by simp only [w]; linarith : w - δ ≤ sa.pos)
          linarith [hv_sa.2.1]
        have hwd := jeep_b2_pre_walk_lower hv0 t_pre1 t_pre2 hsc_pos rfl
          (by simp only [w]; linarith) (by linarith) hδ_pos hδ_1 (by linarith)
        rw [happ_pre] at hwd
        simp only [w] at hwd
        linarith
      · have hz_T : z ≤ T := by linarith
        rcases le_or_gt (2 * T - 4) z with hTz | hTz
        · have hT6 : N < 6 * T - 8 := by
            have : (N - 4) / 6 + 2 < T := lt_of_le_of_lt (le_max_left _ _) hM_lt
            linarith
          let w : ℝ := 2 * T - 4
          let δ : ℝ := min (w / 4) ((6 * T - 8 - N) / 6)
          have hδ_pos : 0 < δ := lt_min (by simp only [w]; linarith) (by linarith)
          have hδ_1 : δ ≤ w / 4 := min_le_left _ _
          have hδ_2 : δ ≤ (6 * T - 8 - N) / 6 := min_le_right _ _
          have hfr : z ≤ fuelRight (w - δ) sa := by
            have h1 := fuelRight_ge_of_le_pos (s := sa)
              (by simp only [w]; linarith : w - δ ≤ sa.pos)
            linarith
          have hfr_le := fuelRight_le_totalFuel (w - δ) hv_sa
          have hwd := jeep_b2_pre_walk_lower hv0 t_pre1 t_pre2 hsc_pos rfl hTz hz_T
            hδ_pos hδ_1 (by linarith)
          rw [happ_pre] at hwd
          simp only [w] at hfr hfr_le
          linarith
        · have hM_mid : (N - 2) / 2 ≤ M := by
            rcases le_or_gt N 6 with hN6 | hN6
            · exact le_trans (by linarith) (le_max_left _ _)
            · exact le_trans (by linarith) (le_max_right _ _)
          have hT_mid : N < 2 * T + 2 * z := by linarith
          let δ : ℝ := min (z / 4) ((2 * T + 2 * z - N) / 6)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          have hδ_1 : δ ≤ z / 4 := min_le_left _ _
          have hδ_2 : δ ≤ (2 * T + 2 * z - N) / 6 := min_le_right _ _
          have hfr : z ≤ fuelRight (z - δ) sa := by
            have h1 := fuelRight_ge_of_le_pos (s := sa) (by linarith : z - δ ≤ sa.pos)
            linarith
          have hfr_le := fuelRight_le_totalFuel (z - δ) hv_sa
          have hwd := jeep_b2_pre_walk_lower hv0 t_pre1 t_pre2 hsc_pos rfl le_rfl
            hz_T hδ_pos hδ_1 (by linarith)
          rw [happ_pre] at hwd
          linarith

/-- Theorem 2.3, first branch: in the round-trip variant with back capacity
$B = 2$ and $4 \le N \le 6$ bananas, the camel cannot penetrate farther than $(N - 4)/6 + 2$ miles
into the desert. -/
theorem round_trip_b2_jeep_upper_bound_le6 {N c : ℝ} (hN4 : 4 ≤ N) (hN6 : N ≤ 6)
    (hc : CanRoundTrip 2 N c) :
    c ≤ (N - 4) / 6 + 2 := by
  have hmax := round_trip_b2_jeep_upper_bound_max hN4 (by linarith) hc
  have hle : (N - 5) / 3 + 2 ≤ (N - 4) / 6 + 2 := by linarith
  rwa [max_eq_left hle] at hmax

/-- Theorem 2.3, second branch: in the round-trip variant with back capacity
$B = 2$ and $6 \le N \le 8$ bananas, the camel cannot penetrate farther than $(N - 5)/3 + 2$ miles
into the desert. -/
theorem round_trip_b2_jeep_upper_bound_ge6 {N c : ℝ} (hN6 : 6 ≤ N) (hN8 : N ≤ 8)
    (hc : CanRoundTrip 2 N c) :
    c ≤ (N - 5) / 3 + 2 := by
  have hmax := round_trip_b2_jeep_upper_bound_max (by linarith) hN8 hc
  have hle : (N - 4) / 6 + 2 ≤ (N - 5) / 3 + 2 := by linarith
  rwa [max_eq_right hle] at hmax

/-! ### Original camel helpers, uneaten-banana stripping, and factor-$2$ scaling -/

private lemma origInitialState_valid {N : ℝ} (hN : 0 ≤ N) : (origInitialState N).Valid := by
  refine ⟨le_rfl, sub_nonneg.mpr (Nat.floor_le hN), ?_, Nat.zero_le 1, ?_⟩
  · have hlt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    simp only [origInitialState_stomach]
    linarith
  · intro x hx
    simp only [origInitialState_stocks] at hx
    have hmem := Finsupp.support_single_subset hx
    simp only [Finset.mem_singleton] at hmem
    subst hmem
    exact le_rfl

private lemma OrigCamelStep.valid {s₁ s₂ : OrigCamelState} (hv : s₁.Valid)
    (h : OrigCamelStep s₁ s₂) : s₂.Valid := by
  rcases hv with ⟨hpos, hst0, hst1, hb, hsup⟩
  cases h with
  | drop k hk =>
    refine ⟨hpos, hst0, hst1, Nat.sub_le_of_le_add (by omega), ?_⟩
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · exact hsup x hx1
    · have := Finsupp.support_single_subset hx2
      simp only [Finset.mem_singleton] at this
      rwa [this]
  | pickUp k hk hs =>
    refine ⟨hpos, hst0, hst1, hk, ?_⟩
    intro x hx
    exact hsup x (Finsupp.support_tsub hx)
  | eatFromBack hst hb1 =>
    refine ⟨hpos, by linarith, by linarith, ?_, hsup⟩
    dsimp; omega
  | eatFromStock hst hs1 =>
    refine ⟨hpos, by linarith, by linarith, hb, ?_⟩
    intro x hx
    exact hsup x (Finsupp.support_tsub hx)
  | walk x' hx' hd =>
    exact ⟨hx', sub_nonneg.mpr hd, by linarith [abs_nonneg (x' - s₁.pos)], hb, hsup⟩

private lemma OrigCamelTrace.valid {s₁ s₂ : OrigCamelState} (hv : s₁.Valid)
    (t : OrigCamelTrace s₁ s₂) : s₂.Valid := by
  induction t with
  | nil _ => exact hv
  | cons h _ ih => exact ih (h.valid hv)

private def OrigCamelStep.eaten {s₁ s₂ : OrigCamelState} (h : OrigCamelStep s₁ s₂) : ℕ :=
  OrigCamelStep.casesOn (motive := fun _ _ ↦ ℕ) h
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ 0)

@[simp] private lemma OrigCamelStep.eaten_drop (s : OrigCamelState) (k : ℕ) (hk : k ≤ s.back) :
    (OrigCamelStep.drop s k hk).eaten = 0 := rfl
@[simp] private lemma OrigCamelStep.eaten_pickUp (s : OrigCamelState) (k : ℕ)
    (hk : s.back + k ≤ 1) (hs : k ≤ s.stocks s.pos) :
    (OrigCamelStep.pickUp s k hk hs).eaten = 0 := rfl
@[simp] private lemma OrigCamelStep.eaten_eatFromBack (s : OrigCamelState) (hst : s.stomach = 0)
    (hb : 1 ≤ s.back) : (OrigCamelStep.eatFromBack s hst hb).eaten = 1 := rfl
@[simp] private lemma OrigCamelStep.eaten_eatFromStock (s : OrigCamelState) (hst : s.stomach = 0)
    (hs : 1 ≤ s.stocks s.pos) : (OrigCamelStep.eatFromStock s hst hs).eaten = 1 := rfl
@[simp] private lemma OrigCamelStep.eaten_walk (s : OrigCamelState) (x' : ℝ) (hx' : 0 ≤ x')
    (hd : |x' - s.pos| ≤ s.stomach) : (OrigCamelStep.walk s x' hx' hd).eaten = 0 := rfl

private def OrigCamelTrace.eatenCount {s₁ s₂ : OrigCamelState} : OrigCamelTrace s₁ s₂ → ℕ
  | .nil _ => 0
  | .cons h t => h.eaten + t.eatenCount

@[simp] private lemma OrigCamelTrace.eatenCount_nil (s : OrigCamelState) :
    (OrigCamelTrace.nil s).eatenCount = 0 := rfl

@[simp] private lemma OrigCamelTrace.eatenCount_cons {s₁ s₂ s₃ : OrigCamelState}
    (h : OrigCamelStep s₁ s₂) (t : OrigCamelTrace s₂ s₃) :
    (OrigCamelTrace.cons h t).eatenCount = h.eaten + t.eatenCount := rfl

private noncomputable def OrigCamelTrace.minPos {s₁ s₂ : OrigCamelState} :
    OrigCamelTrace s₁ s₂ → ℝ
  | .nil s => s.pos
  | .cons (s₁ := s₁) _ t => min s₁.pos t.minPos

private lemma OrigCamelTrace.exists_split_maxPos_append {s₁ s₂ : OrigCamelState}
    (t : OrigCamelTrace s₁ s₂) :
    ∃ (sm : OrigCamelState) (t₁ : OrigCamelTrace s₁ sm) (t₂ : OrigCamelTrace sm s₂),
      sm.pos = t.maxPos ∧ t₁.append t₂ = t := by
  induction t with
  | nil a => exact ⟨a, .nil a, .nil a, rfl, rfl⟩
  | @cons s₁' _ _ h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, happ⟩
    simp only [OrigCamelTrace.maxPos_cons]
    rcases le_total tr.maxPos s₁'.pos with hle | hge
    · rw [max_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl, rfl⟩
    · rw [max_eq_right hge]
      exact ⟨sm, .cons h t₁, t₂, hsm, congrArg (OrigCamelTrace.cons h) happ⟩

private noncomputable def origZeroStomachTail (s : OrigCamelState) (hv : s.Valid) :
    Σ s' : OrigCamelState, OrigCamelTrace s s' ×' (s'.pos = s.pos ∧ s'.stomach = 0) :=
  let δ := s.stomach
  let hpos : 0 ≤ s.pos := hv.1
  let hδ0 : 0 ≤ δ := hv.2.1
  let hmid_pos : 0 ≤ s.pos + δ / 2 := by linarith
  let hd1 : |(s.pos + δ / 2) - s.pos| ≤ s.stomach := by
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  let sm : OrigCamelState :=
    { s with pos := s.pos + δ / 2, stomach := s.stomach - |(s.pos + δ / 2) - s.pos| }
  let hd2 : |s.pos - sm.pos| ≤ sm.stomach := by
    have h2 : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [h2, abs_neg, abs_of_nonneg (by linarith)]
    dsimp [sm]
    rw [h1, abs_of_nonneg (by linarith)]
    linarith
  let s' : OrigCamelState := { sm with pos := s.pos, stomach := sm.stomach - |s.pos - sm.pos| }
  have hs'p : s'.pos = s.pos := rfl
  have hs'st : s'.stomach = 0 := by
    have h1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    have h2 : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    simp only [s', sm, h1, h2, abs_neg, abs_of_nonneg (by linarith : 0 ≤ δ / 2)]
    ring
  ⟨s', ⟨.cons (.walk s (s.pos + δ / 2) hmid_pos hd1) (.cons (.walk sm s.pos hpos hd2) (.nil s')),
    ⟨hs'p, hs'st⟩⟩⟩

private lemma exists_split_orig_eaten_tail {a b : OrigCamelState} (t : OrigCamelTrace a b)
    (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ t.eatenCount) :
    ∃ (sa sb : OrigCamelState) (t₁ : OrigCamelTrace a sa) (h : OrigCamelStep sa sb)
      (t₂ : OrigCamelTrace sb b),
      h.eaten = 1 ∧ sa.stomach = 0 ∧ sb.stomach = 1 ∧
      t₂.eatenCount = m - 1 ∧ t₁.append (.cons h t₂) = t := by
  induction t generalizing m with
  | nil _ => simp only [OrigCamelTrace.eatenCount_nil] at hm2; omega
  | @cons s₁ s₂ s₃ h tr ih =>
    simp only [OrigCamelTrace.eatenCount_cons] at hm2
    cases h with
    | drop k hk =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4, happ⟩
      exact ⟨sa, sb, .cons (.drop s₁ k hk) t₁, he, t₂, h1, h2, h3, h4,
        congrArg (OrigCamelTrace.cons _) happ⟩
    | pickUp k hk hs =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4, happ⟩
      exact ⟨sa, sb, .cons (.pickUp s₁ k hk hs) t₁, he, t₂, h1, h2, h3, h4,
        congrArg (OrigCamelTrace.cons _) happ⟩
    | walk x' hx' hd =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4, happ⟩
      exact ⟨sa, sb, .cons (.walk s₁ x' hx' hd) t₁, he, t₂, h1, h2, h3, h4,
        congrArg (OrigCamelTrace.cons _) happ⟩
    | eatFromBack hst hb =>
      rcases eq_or_lt_of_le (by simpa using hm2 : m ≤ 1 + tr.eatenCount) with heq | hlt
      · exact ⟨s₁, _, .nil s₁, .eatFromBack s₁ hst hb, tr, rfl, hst,
          by dsimp; linarith, by omega, rfl⟩
      · rcases ih m hm1 (by omega) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4, happ⟩
        exact ⟨sa, sb, .cons (.eatFromBack s₁ hst hb) t₁, he, t₂, h1, h2, h3, h4,
          congrArg (OrigCamelTrace.cons _) happ⟩
    | eatFromStock hst hs =>
      rcases eq_or_lt_of_le (by simpa using hm2 : m ≤ 1 + tr.eatenCount) with heq | hlt
      · exact ⟨s₁, _, .nil s₁, .eatFromStock s₁ hst hs, tr, rfl, hst,
          by dsimp; linarith, by omega, rfl⟩
      · rcases ih m hm1 (by omega) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4, happ⟩
        exact ⟨sa, sb, .cons (.eatFromStock s₁ hst hs) t₁, he, t₂, h1, h2, h3, h4,
          congrArg (OrigCamelTrace.cons _) happ⟩

private lemma OrigCamelTrace.allBananas_sum_sub_eatenCount {s₁ s₂ : OrigCamelState}
    (t : OrigCamelTrace s₁ s₂) :
    (Finsupp.single s₂.pos s₂.back + s₂.stocks).sum (fun _ k ↦ k) + t.eatenCount =
      (Finsupp.single s₁.pos s₁.back + s₁.stocks).sum (fun _ k ↦ k) := by
  have hsum_single : ∀ (s : OrigCamelState),
      (Finsupp.single s.pos s.back + s.stocks).sum (fun _ k ↦ k) =
      s.back + s.stocks.sum (fun _ k ↦ k) := fun s ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  induction t with
  | nil s => simp
  | @cons s₁' _ _ h tr ih =>
    simp only [OrigCamelTrace.eatenCount_cons]
    cases h with
    | drop k hk =>
      have h1 : (s₁'.stocks + Finsupp.single s₁'.pos k).sum (fun _ n ↦ n) =
          s₁'.stocks.sum (fun _ n ↦ n) + k := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [hsum_single, hsum_single] at ih ⊢; dsimp at ih ⊢; rw [h1] at ih
      simp at ih ⊢; omega
    | pickUp k hk hs' =>
      have hsplit : s₁'.stocks =
          (s₁'.stocks - Finsupp.single s₁'.pos k) + Finsupp.single s₁'.pos k := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁'.pos <;> simp [hx, Nat.sub_add_cancel hs']
      have h1 : s₁'.stocks.sum (fun _ n ↦ n) =
          (s₁'.stocks - Finsupp.single s₁'.pos k).sum (fun _ n ↦ n) + k := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [hsum_single, hsum_single] at ih ⊢; dsimp at ih ⊢; rw [h1]
      simp at ih ⊢; omega
    | eatFromBack _ hb =>
      rw [hsum_single, hsum_single] at ih ⊢; simp at ih ⊢; omega
    | eatFromStock _ hs' =>
      have hsplit : s₁'.stocks =
          (s₁'.stocks - Finsupp.single s₁'.pos 1) + Finsupp.single s₁'.pos 1 := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁'.pos <;> simp [hx, Nat.sub_add_cancel hs']
      have h1 : s₁'.stocks.sum (fun _ n ↦ n) =
          (s₁'.stocks - Finsupp.single s₁'.pos 1).sum (fun _ n ↦ n) + 1 := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      rw [hsum_single, hsum_single] at ih ⊢; dsimp at ih ⊢; rw [h1]; omega
    | walk _ _ _ =>
      rw [hsum_single, hsum_single] at ih ⊢; simp at ih ⊢; omega

private lemma OrigCamelStep.eaten_eq_rec {X A₁ A₂ : OrigCamelState} (he : A₁ = A₂)
    (s : OrigCamelStep X A₁) : (he ▸ s).eaten = s.eaten := by
  subst he; rfl

private lemma stripUneatenOrig {s₁ s₂ : OrigCamelState} (hv : s₁.Valid)
    (t : OrigCamelTrace s₁ s₂) :
    ∃ (s₁' s₂' : OrigCamelState) (t' : OrigCamelTrace s₁' s₂'),
      s₁'.pos = s₁.pos ∧ s₁'.stomach = s₁.stomach ∧ s₁'.back ≤ s₁.back ∧
      (∀ x, s₁'.stocks x ≤ s₁.stocks x) ∧
      s₂'.pos = s₂.pos ∧ s₂'.stomach = s₂.stomach ∧ s₂'.back = 0 ∧ s₂'.stocks = 0 ∧
      t'.eatenCount = t.eatenCount ∧
      (∀ q ∈ (Finsupp.single s₁'.pos s₁'.back + s₁'.stocks).support, t'.minPos ≤ q) := by
  induction t with
  | nil a =>
    let a' : OrigCamelState := { a with back := 0, stocks := 0 }
    exact ⟨a', a', .nil a', rfl, rfl, Nat.zero_le _, fun _ ↦ Nat.zero_le _,
      rfl, rfl, rfl, rfl, rfl, fun q hq ↦ by simp [a'] at hq⟩
  | @cons s₁ s₂' s₃ h tr ih =>
    rcases ih (h.valid hv) with
      ⟨s₂'', s₃', tr', hp2, hst2, hb2, hsk2, hp3, hst3, hb3, hsk3, he_tr, hvis⟩
    cases h with
    | drop k hk =>
      let k' : ℕ := min k (s₂''.stocks s₁.pos)
      let s₁' : OrigCamelState :=
        { pos := s₁.pos, stomach := s₁.stomach,
          back := s₂''.back + k', stocks := s₂''.stocks - Finsupp.single s₁.pos k' }
      have hfin :
          { s₁' with
            back := s₁'.back - k',
            stocks := s₁'.stocks + Finsupp.single s₁'.pos k' } = s₂'' := by
        rw [OrigCamelState.ext_iff]; dsimp [s₁', k']
        refine ⟨hp2.symm, hst2.symm, by omega, ?_⟩
        apply Finsupp.ext; intro x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁.pos <;> simp [hx]
      let step : OrigCamelStep s₁' s₂'' := hfin ▸ .drop s₁' k' (by dsimp [s₁']; omega)
      refine ⟨s₁', s₃', .cons step tr', rfl, rfl,
        by dsimp only at hb2; dsimp [s₁', k'] at hb2 ⊢; omega,
        fun x ↦ ?_, hp3, hst3, hb3, hsk3, by simp [step, OrigCamelStep.eaten_eq_rec, he_tr],
        fun q hq ↦ ?_⟩
      · have hx := hsk2 x; dsimp [s₁', k'] at hx ⊢
        by_cases hxeq : x = s₁.pos <;> simp [hxeq] at hx ⊢ <;> omega
      · refine le_trans (min_le_right _ _) (hvis q ?_)
        simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, s₁', k'] at hq ⊢
        rw [hp2]; by_cases hx : q = s₁.pos <;> simp [hx] at hq ⊢ <;> omega
    | pickUp k hk hs =>
      let k' : ℕ := min k s₂''.back
      let s₁' : OrigCamelState :=
        { pos := s₁.pos, stomach := s₁.stomach,
          back := s₂''.back - k', stocks := s₂''.stocks + Finsupp.single s₁.pos k' }
      have hk1 : s₁'.back + k' ≤ 1 := by dsimp only at hb2; dsimp [s₁', k']; omega
      have hfin :
          { s₁' with
            back := s₁'.back + k',
            stocks := s₁'.stocks - Finsupp.single s₁'.pos k' } = s₂'' := by
        rw [OrigCamelState.ext_iff]; dsimp [s₁', k']
        refine ⟨hp2.symm, hst2.symm, by omega, ?_⟩
        apply Finsupp.ext; intro x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁.pos <;> simp [hx]
      let step : OrigCamelStep s₁' s₂'' := hfin ▸ .pickUp s₁' k' hk1 (by simp [s₁', k'])
      refine ⟨s₁', s₃', .cons step tr', rfl, rfl,
        by dsimp only at hb2; dsimp [s₁', k'] at hb2 ⊢; omega,
        fun x ↦ ?_, hp3, hst3, hb3, hsk3, by simp [step, OrigCamelStep.eaten_eq_rec, he_tr],
        fun q hq ↦ ?_⟩
      · have hx := hsk2 x; dsimp [s₁', k'] at hx ⊢
        by_cases hxeq : x = s₁.pos <;> simp [hxeq] at hx ⊢ <;> omega
      · refine le_trans (min_le_right _ _) (hvis q ?_)
        simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, s₁', k'] at hq ⊢
        rw [hp2]; by_cases hx : q = s₁.pos <;> simp [hx] at hq ⊢ <;> omega
    | eatFromBack hst hb =>
      let s₁' : OrigCamelState :=
        { pos := s₁.pos, stomach := s₁.stomach, back := s₂''.back + 1, stocks := s₂''.stocks }
      have hfin : { s₁' with back := s₁'.back - 1, stomach := s₁'.stomach + 1 } = s₂'' := by
        rw [OrigCamelState.ext_iff]; dsimp [s₁'] at hst2 ⊢
        exact ⟨hp2.symm, hst2.symm, by omega, rfl⟩
      let step : OrigCamelStep s₁' s₂'' := hfin ▸ .eatFromBack s₁' hst (by dsimp [s₁']; omega)
      refine ⟨s₁', s₃', .cons step tr', rfl, rfl,
        by dsimp only at hb2; dsimp [s₁'] at hb2 ⊢; omega,
        hsk2, hp3, hst3, hb3, hsk3, by simp [step, OrigCamelStep.eaten_eq_rec, he_tr],
        fun q hq ↦ ?_⟩
      by_cases hqp : q = s₁.pos
      · exact hqp ▸ min_le_left _ _
      · refine le_trans (min_le_right _ _) (hvis q ?_)
        simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, s₁'] at hq ⊢
        dsimp only at hp2
        rw [Finsupp.single_eq_of_ne hqp, zero_add] at hq
        rw [hp2, Finsupp.single_eq_of_ne hqp, zero_add]
        exact hq
    | eatFromStock hst hs =>
      let s₁' : OrigCamelState :=
        { pos := s₁.pos, stomach := s₁.stomach,
          back := s₂''.back, stocks := s₂''.stocks + Finsupp.single s₁.pos 1 }
      have hfin :
          { s₁' with
            stocks := s₁'.stocks - Finsupp.single s₁'.pos 1,
            stomach := s₁'.stomach + 1 } = s₂'' := by
        rw [OrigCamelState.ext_iff]; dsimp [s₁'] at hst2 ⊢
        refine ⟨hp2.symm, hst2.symm, rfl, ?_⟩
        apply Finsupp.ext; intro x; simp
      let step : OrigCamelStep s₁' s₂'' := hfin ▸ .eatFromStock s₁' hst (by simp [s₁'])
      refine ⟨s₁', s₃', .cons step tr', rfl, rfl, hb2, fun x ↦ ?_, hp3, hst3, hb3, hsk3,
        by simp [step, OrigCamelStep.eaten_eq_rec, he_tr], fun q hq ↦ ?_⟩
      · have hx := hsk2 x; dsimp [s₁'] at hx ⊢
        by_cases hxeq : x = s₁.pos <;> simp [hxeq] at hx ⊢ <;> omega
      · by_cases hqp : q = s₁.pos
        · exact hqp ▸ min_le_left _ _
        · refine le_trans (min_le_right _ _) (hvis q ?_)
          simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, s₁'] at hq ⊢
          dsimp only at hp2
          simp only [Finsupp.single_eq_of_ne hqp, zero_add, add_zero] at hq
          rw [hp2, Finsupp.single_eq_of_ne hqp, zero_add]
          exact hq
    | walk x' hx' hd =>
      let s₁' : OrigCamelState :=
        { pos := s₁.pos, stomach := s₁.stomach, back := s₂''.back, stocks := s₂''.stocks }
      have hfin : { s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| } = s₂'' := by
        rw [OrigCamelState.ext_iff]; dsimp [s₁'] at hp2 hst2 ⊢
        exact ⟨hp2.symm, hst2.symm, rfl, rfl⟩
      let step : OrigCamelStep s₁' s₂'' := hfin ▸ .walk s₁' x' hx' hd
      refine ⟨s₁', s₃', .cons step tr', rfl, rfl, hb2, hsk2, hp3, hst3, hb3, hsk3,
        by simp [step, OrigCamelStep.eaten_eq_rec, he_tr], fun q hq ↦ ?_⟩
      by_cases hqp : q = s₁.pos
      · exact hqp ▸ min_le_left _ _
      · refine le_trans (min_le_right _ _) (hvis q ?_)
        simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, s₁'] at hq ⊢
        simp only [Finsupp.single_eq_of_ne hqp, zero_add] at hq
        omega

private lemma finsupp_sum_eq_two {f : ℝ →₀ ℕ} (hf : f.sum (fun _ k ↦ k) = 2) :
    ∃ y z : ℝ, y ≤ z ∧ f = Finsupp.single y 1 + Finsupp.single z 1 ∧
      y ∈ f.support ∧ z ∈ f.support := by
  have hne : f.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    subst hemp; simp at hf
  let y : ℝ := f.support.min' hne
  let z : ℝ := f.support.max' hne
  have hy_mem : y ∈ f.support := Finset.min'_mem f.support hne
  have hz_mem : z ∈ f.support := Finset.max'_mem f.support hne
  have hyz : y ≤ z := Finset.min'_le f.support z hz_mem
  refine ⟨y, z, hyz, ?_, hy_mem, hz_mem⟩
  rcases eq_or_lt_of_le hyz with heq | hlt
  · have hsub : f.support = {y} := by
      ext w
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have h1 := Finset.min'_le f.support w hw
        have h2 := Finset.le_max' f.support w hw
        simp only [Finset.mem_singleton]; linarith
      · simp only [Finset.mem_singleton] at hw; rwa [hw]
    have hfy : f y = 2 := by rw [Finsupp.sum, hsub, Finset.sum_singleton] at hf; exact hf
    ext w
    by_cases hw : w = y
    · subst hw; simp [← heq, hfy]
    · rw [Finsupp.notMem_support_iff.mp (by rw [hsub]; simp [hw])]
      simp [hw, ← heq]
  · have hne_yz : y ≠ z := ne_of_lt hlt
    have hy1 : 1 ≤ f y := Finsupp.mem_support_iff.mp hy_mem |>.bot_lt
    have hz1 : 1 ≤ f z := Finsupp.mem_support_iff.mp hz_mem |>.bot_lt
    have hsub : ({y, z} : Finset ℝ) ⊆ f.support := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hsum_ge : f y + f z ≤ 2 := by
      calc f y + f z = ∑ w ∈ ({y, z} : Finset ℝ), f w := (Finset.sum_pair hne_yz).symm
        _ ≤ ∑ w ∈ f.support, f w := Finset.sum_le_sum_of_subset hsub
        _ = 2 := hf
    have hfy : f y = 1 := by omega
    have hfz : f z = 1 := by omega
    ext w
    by_cases hwy : w = y
    · subst hwy; simp [hne_yz, hfy]
    · by_cases hwz : w = z
      · subst hwz; simp [Ne.symm hne_yz, hfz]
      · have hw_not : w ∉ f.support := fun hw_mem ↦ by
          have hsub3 : insert w ({y, z} : Finset ℝ) ⊆ f.support :=
            Finset.insert_subset_iff.mpr ⟨hw_mem, hsub⟩
          have hw1 : 1 ≤ f w := Finsupp.mem_support_iff.mp hw_mem |>.bot_lt
          have h3 : f w + (f y + f z) ≤ 2 := by
            calc f w + (f y + f z) = ∑ u ∈ insert w ({y, z} : Finset ℝ), f u := by
                  rw [Finset.sum_insert (by simp [hwy, hwz]), Finset.sum_pair hne_yz]
              _ ≤ ∑ u ∈ f.support, f u := Finset.sum_le_sum_of_subset hsub3
              _ = 2 := hf
          omega
        rw [Finsupp.notMem_support_iff.mp hw_not]; simp [hwy, hwz]

private noncomputable def scale2Stocks (f : ℝ →₀ ℕ) : ℝ →₀ ℕ :=
  (f.mapDomain (2 * ·)).mapRange (2 * ·) (Nat.mul_zero 2)

private lemma scale2Stocks_apply (f : ℝ →₀ ℕ) (y : ℝ) : scale2Stocks f y = 2 * f (y / 2) := by
  have hinj : Function.Injective (fun x : ℝ ↦ 2 * x) := mul_right_injective₀ (by norm_num)
  have hmd : (f.mapDomain (2 * ·)) y = f (y / 2) := by
    simpa [show 2 * (y / 2) = y by ring] using
      Finsupp.mapDomain_apply_of_injective hinj f (y / 2)
  rw [scale2Stocks, Finsupp.mapRange_apply, hmd]

private lemma scale2Stocks_add_single (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ) :
    scale2Stocks (f + Finsupp.single x k) = scale2Stocks f + Finsupp.single (2 * x) (2 * k) := by
  ext y
  simp only [Finsupp.coe_add, Pi.add_apply, scale2Stocks_apply]
  by_cases hy : y = 2 * x
  · subst hy; simp [show (2 * x) / 2 = x by ring, Nat.mul_add]
  · simp [hy, show y / 2 ≠ x from fun h ↦ hy (by linarith)]

private lemma scale2Stocks_sub_single (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ) :
    scale2Stocks (f - Finsupp.single x k) = scale2Stocks f - Finsupp.single (2 * x) (2 * k) := by
  ext y
  simp only [Finsupp.coe_tsub, Pi.sub_apply, scale2Stocks_apply]
  by_cases hy : y = 2 * x
  · subst hy; simp [show (2 * x) / 2 = x by ring, Nat.mul_sub]
  · simp [hy, show y / 2 ≠ x from fun h ↦ hy (by linarith)]

private noncomputable def scale2 (s : OrigCamelState) : CamelState where
  pos := 2 * s.pos
  stomach := 2 * s.stomach
  back := 2 * s.back
  stocks := scale2Stocks s.stocks

private lemma scale2_valid {s : OrigCamelState} (hv : s.Valid) : (scale2 s).Valid 2 := by
  rcases hv with ⟨hpos, hst0, hst1, hb, hsup⟩
  refine ⟨by dsimp [scale2]; linarith, by dsimp [scale2]; linarith,
    by dsimp [scale2]; linarith, by dsimp [scale2]; omega, ?_⟩
  intro y hy
  have hy0 : 0 < (scale2 s).stocks y := Finsupp.mem_support_iff.mp hy |>.bot_lt
  dsimp [scale2] at hy0
  rw [scale2Stocks_apply] at hy0
  linarith [hsup (y / 2) (Finsupp.mem_support_iff.mpr (by omega))]

private noncomputable def liftOrigStep :
    ∀ {s₁ s₂ : OrigCamelState}, OrigCamelStep s₁ s₂ → CamelTrace 2 (scale2 s₁) (scale2 s₂)
  | _, _, .drop s k hk =>
    let sc := scale2 s
    have hfin :
        { sc with
          back := sc.back - 2 * k,
          stocks := sc.stocks + Finsupp.single sc.pos (2 * k) } =
        scale2 { s with back := s.back - k, stocks := s.stocks + Finsupp.single s.pos k } := by
      rw [CamelState.ext_iff]; dsimp [sc, scale2]
      refine ⟨rfl, rfl, by omega, ?_⟩
      simp [scale2Stocks_add_single]
    .cons (hfin ▸ .drop sc (2 * k) (by dsimp [sc, scale2]; omega)) (.nil _)
  | _, _, .pickUp s k hk hs =>
    let sc := scale2 s
    have hs' : 2 * k ≤ sc.stocks sc.pos := by
      dsimp [sc, scale2]; rw [scale2Stocks_apply, show (2 * s.pos) / 2 = s.pos by ring]; omega
    have hfin :
        { sc with
          back := sc.back + 2 * k,
          stocks := sc.stocks - Finsupp.single sc.pos (2 * k) } =
        scale2 { s with back := s.back + k, stocks := s.stocks - Finsupp.single s.pos k } := by
      rw [CamelState.ext_iff]; dsimp [sc, scale2]
      refine ⟨rfl, rfl, by omega, ?_⟩
      simp [scale2Stocks_sub_single]
    .cons (hfin ▸ .pickUp sc (2 * k) (by dsimp [sc, scale2]; omega) hs') (.nil _)
  | _, _, .eatFromBack s hst hb =>
    let sc := scale2 s
    let sm : CamelState := { sc with back := sc.back - 1, stomach := sc.stomach + 1 }
    have hst1 : sc.stomach ≤ 1 := by dsimp [sc, scale2]; linarith
    have hb1 : 1 ≤ sc.back := by dsimp [sc, scale2]; omega
    have hfin :
        { sm with
          back := sm.back - 1,
          stomach := sm.stomach + 1 } =
        scale2 { s with back := s.back - 1, stomach := s.stomach + 1 } := by
      rw [CamelState.ext_iff]; dsimp [sm, sc, scale2]
      refine ⟨rfl, by linarith, by omega, rfl⟩
    .cons (.eatFromBack sc hst1 hb1)
      (.cons (hfin ▸ .eatFromBack sm (by dsimp [sm, sc, scale2]; linarith)
        (by dsimp [sm, sc, scale2]; omega)) (.nil _))
  | _, _, .eatFromStock s hst hs =>
    let sc := scale2 s
    let sm : CamelState :=
      { sc with stocks := sc.stocks - Finsupp.single sc.pos 1, stomach := sc.stomach + 1 }
    have hs1 : 1 ≤ sc.stocks sc.pos := by
      dsimp [sc, scale2]; rw [scale2Stocks_apply, show (2 * s.pos) / 2 = s.pos by ring]; omega
    have hs2 : 1 ≤ sm.stocks sm.pos := by
      dsimp [sm, sc, scale2]
      simp only [Finsupp.single_eq_same, scale2Stocks_apply]
      rw [show (2 * s.pos) / 2 = s.pos by ring]; omega
    have hfin :
        { sm with
          stocks := sm.stocks - Finsupp.single sm.pos 1,
          stomach := sm.stomach + 1 } =
        scale2
          { s with stocks := s.stocks - Finsupp.single s.pos 1, stomach := s.stomach + 1 } := by
      rw [CamelState.ext_iff]; dsimp [sm, sc, scale2]
      refine ⟨rfl, by linarith, rfl, ?_⟩
      rw [scale2Stocks_sub_single]
      apply Finsupp.ext; intro y
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hy : y = 2 * s.pos <;> simp [hy]; omega
    .cons (.eatFromStock sc (by dsimp [sc, scale2]; linarith) hs1)
      (.cons (hfin ▸ .eatFromStock sm (by dsimp [sm, sc, scale2]; linarith) hs2) (.nil _))
  | _, _, .walk s x' hx' hd =>
    let sc := scale2 s
    have habs : |2 * x' - 2 * s.pos| = 2 * |x' - s.pos| := by
      rw [show 2 * x' - 2 * s.pos = 2 * (x' - s.pos) by ring, abs_mul, abs_of_pos (by norm_num)]
    have hfin :
        { sc with
          pos := 2 * x',
          stomach := sc.stomach - |2 * x' - sc.pos| } =
        scale2 { s with pos := x', stomach := s.stomach - |x' - s.pos| } := by
      rw [CamelState.ext_iff]; dsimp [sc, scale2]
      refine ⟨rfl, by rw [habs]; ring, rfl, rfl⟩
    .cons (hfin ▸ .walk sc (2 * x') (by linarith) (by dsimp [sc, scale2]; linarith)) (.nil _)

private noncomputable def liftOrigTrace {s₁ s₂ : OrigCamelState} :
    OrigCamelTrace s₁ s₂ → CamelTrace 2 (scale2 s₁) (scale2 s₂)
  | .nil s => .nil (scale2 s)
  | .cons h t => (liftOrigStep h).append (liftOrigTrace t)

private lemma liftOrigStep_minPos {s₁ s₂ : OrigCamelState} (h : OrigCamelStep s₁ s₂) :
    (liftOrigStep h).minPos = min (2 * s₁.pos) (2 * s₂.pos) := by
  cases h <;> simp [liftOrigStep, CamelTrace.minPos, scale2]

private lemma liftOrigTrace_minPos {s₁ s₂ : OrigCamelState} (t : OrigCamelTrace s₁ s₂) :
    (liftOrigTrace t).minPos = 2 * t.minPos := by
  induction t with
  | nil _ => simp [liftOrigTrace, CamelTrace.minPos, OrigCamelTrace.minPos, scale2]
  | @cons s₁' s₂' _ h tr ih =>
    simp only [liftOrigTrace, CamelTrace.minPos_append, liftOrigStep_minPos, ih,
      OrigCamelTrace.minPos]
    have h2 : (liftOrigTrace tr).minPos ≤ 2 * s₂'.pos := by
      simpa [scale2] using (liftOrigTrace tr).left_ge_minPos
    rw [ih] at h2
    rw [min_assoc, min_eq_right h2, mul_min_of_nonneg _ _ (by norm_num)]

private noncomputable def liftInitialToOrig (N : ℝ) (hN : 0 ≤ N) :
    CamelTrace 2 (initialState (2 * N)) (scale2 (origInitialState N)) := by
  by_cases hhalf : N - (⌊N⌋₊ : ℝ) < 1 / 2
  · have hfl : ⌊2 * N⌋₊ = 2 * ⌊N⌋₊ := by
      rw [Nat.floor_eq_iff (by linarith)]
      have h0 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN
      push_cast; exact ⟨by linarith, by linarith⟩
    have heq : initialState (2 * N) = scale2 (origInitialState N) := by
      ext y
      · simp [scale2]
      · simp [scale2, hfl]; ring
      · simp [scale2]
      · simp only [initialState_stocks, scale2, origInitialState_stocks, scale2Stocks_apply, hfl]
        by_cases hy : y = 0 <;>
          simp [hy, show y / 2 = 0 ↔ y = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact heq ▸ .nil _
  · push Not at hhalf
    have hlt1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    have hfl : ⌊2 * N⌋₊ = 2 * ⌊N⌋₊ + 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      push_cast; exact ⟨by linarith, by linarith⟩
    let sc := initialState (2 * N)
    have hst1 : sc.stomach ≤ 1 := by simp only [sc, initialState_stomach, hfl]; push_cast; linarith
    have hs1 : 1 ≤ sc.stocks sc.pos := by simp [sc, initialState_pos, initialState_stocks, hfl]
    have hfin :
        { sc with
          stocks := sc.stocks - Finsupp.single sc.pos 1,
          stomach := sc.stomach + 1 } = scale2 (origInitialState N) := by
      ext y
      · simp [sc, scale2]
      · simp [sc, scale2, hfl]; ring
      · simp [sc, scale2]
      · simp only [sc, initialState_stocks, initialState_pos, scale2, origInitialState_stocks,
          scale2Stocks_apply, hfl, Finsupp.coe_tsub, Pi.sub_apply]
        by_cases hy : y = 0 <;>
          simp [hy, show y / 2 = 0 ↔ y = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact .cons (hfin ▸ .eatFromStock sc hst1 hs1) (.nil _)

private lemma exists_first_hit_le {B : ℕ} {z : ℝ} (hz0 : 0 ≤ z) {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (hz : z < s₁.pos) (t : CamelTrace B s₁ s₂) (hmin : t.minPos ≤ z) :
    ∃ (sz : CamelState) (t₁ : CamelTrace B s₁ sz) (t₂ : CamelTrace B sz s₂),
      sz.pos = z ∧ t₁.walkDist + t₂.walkDist = t.walkDist ∧
      z ≤ t₁.minPos ∧ (t.minPos < z → t₂.minPos ≤ t.minPos) ∧
      (s₁.back = 0 → (∀ u ∈ s₁.stocks.support, u ≤ z) →
        sz.back = 0 ∧ (∀ u ∈ sz.stocks.support, u ≤ z)) := by
  induction t with
  | nil a => simp only [CamelTrace.minPos] at hmin; linarith
  | @cons s₁' s₂' s₃' h tr ih =>
    rcases le_or_gt s₂'.pos z with hs2 | hs2
    · cases h with
      | drop _ _ => dsimp at hs2; linarith
      | pickUp _ _ _ => dsimp at hs2; linarith
      | eatFromBack _ _ => dsimp at hs2; linarith
      | eatFromStock _ _ => dsimp at hs2; linarith
      | walk x' hx' hd =>
        dsimp at hs2
        have ha1 : |z - s₁'.pos| = s₁'.pos - z := by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hz))]; ring
        have ha2 : |x' - z| = z - x' := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs2)]; ring
        have ha3 : |x' - s₁'.pos| = s₁'.pos - x' := by
          rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hs2 (le_of_lt hz)))]; ring
        let sm : CamelState := { s₁' with pos := z, stomach := s₁'.stomach - |z - s₁'.pos| }
        have hfin : { sm with pos := x', stomach := sm.stomach - |x' - sm.pos| } =
            { s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| } := by
          rw [CamelState.ext_iff]; dsimp [sm]
          exact ⟨rfl, by linarith [ha1, ha2, ha3], rfl, rfl⟩
        refine ⟨sm, .cons (.walk s₁' z hz0 (by linarith [ha1, ha3, hd])) (.nil sm),
          .cons (hfin ▸ .walk sm x' hx' (by dsimp [sm]; linarith [ha1, ha2, ha3, hd])) tr,
          rfl, ?_, ?_, ?_, ?_⟩
        · have hwalk_eq : (hfin ▸ CamelStep.walk (B := B) sm x' hx'
              (by dsimp [sm]; linarith [ha1, ha2, ha3, hd])).dist = |x' - sm.pos| := by
            have hd_eq : ∀ {A₁ A₂ : CamelState} (he : A₁ = A₂) (s : CamelStep B sm A₁),
                (he ▸ s).dist = s.dist := by intro A₁ A₂ he s; subst he; rfl
            exact hd_eq hfin (.walk sm x' hx' _)
          simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk, hwalk_eq]
          dsimp [sm]; linarith [ha1, ha2, ha3]
        · simp only [CamelTrace.minPos, sm]; exact le_min (le_of_lt hz) le_rfl
        · intro _
          have htr_le : tr.minPos ≤ z := le_trans tr.left_ge_minPos hs2
          have ht_eq :
              (CamelTrace.cons (CamelStep.walk s₁' x' hx' hd) tr).minPos = tr.minPos := by
            simp only [CamelTrace.minPos]
            exact min_eq_right (le_trans htr_le (le_of_lt hz))
          rw [ht_eq]; simp only [CamelTrace.minPos, sm]; exact min_le_of_right_le le_rfl
        · intro hb hsk; exact ⟨hb, hsk⟩
    · have htr_min : tr.minPos ≤ z := by
        simp only [CamelTrace.minPos] at hmin
        rcases min_cases s₁'.pos tr.minPos with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      rcases ih (h.valid hv) hs2 htr_min with ⟨sz, t₁, t₂, hsz, hwd, ht1, ht2, hinv⟩
      refine ⟨sz, .cons h t₁, t₂, hsz, ?_, ?_, ?_, ?_⟩
      · simp only [CamelTrace.walkDist_cons]; linarith
      · simp only [CamelTrace.minPos]; exact le_min (le_of_lt hz) ht1
      · intro hlt
        have ht_eq : (CamelTrace.cons h tr).minPos = tr.minPos := by
          simp only [CamelTrace.minPos]; exact min_eq_right (le_trans htr_min (le_of_lt hz))
        rw [ht_eq] at hlt ⊢; exact ht2 hlt
      · intro hb hsk
        have hs1_sk0 : s₁'.stocks s₁'.pos = 0 := by
          by_contra hne
          linarith [hsk s₁'.pos (Finsupp.mem_support_iff.mpr hne)]
        have hs2_inv : s₂'.back = 0 ∧ (∀ u ∈ s₂'.stocks.support, u ≤ z) := by
          cases h with
          | drop k hk =>
            have hk0 : k = 0 := by omega
            subst hk0; simpa using And.intro hb hsk
          | pickUp k hk hs =>
            have hk0 : k = 0 := by omega
            subst hk0; simpa using And.intro hb hsk
          | eatFromBack _ hb1 => omega
          | eatFromStock _ hs1 => omega
          | walk _ _ _ => exact ⟨hb, hsk⟩
        exact hinv hs2_inv.1 hs2_inv.2

/-! ### Theorem 2.4 and Corollary 2.5: Original camel upper bounds -/

private lemma scale2Stocks_sum (f : ℝ →₀ ℕ) :
    (scale2Stocks f).sum (fun _ n ↦ n) = 2 * f.sum (fun _ n ↦ n) := by
  rw [scale2Stocks, Finsupp.sum_mapRange_index (fun _ ↦ rfl),
    Finsupp.sum_mapDomain_index (fun _ ↦ Nat.mul_zero 2) (fun _ m₁ m₂ ↦ Nat.mul_add 2 m₁ m₂)]
  simp only [Finsupp.sum, Finset.mul_sum]

private lemma scale2_totalFuel (s : OrigCamelState) :
    (scale2 s).totalFuel =
      2 * (s.stomach + ((s.back : ℝ) + (s.stocks.sum (fun _ n ↦ n) : ℝ))) := by
  simp only [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def,
    scale2, scale2Stocks_sum]
  push_cast
  ring

private lemma scale2_allBananas_apply (s : OrigCamelState) (u : ℝ) :
    (scale2 s).allBananas u = 2 * (Finsupp.single s.pos s.back + s.stocks) (u / 2) := by
  rw [CamelState.allBananas_def]
  simp only [scale2, Finsupp.coe_add, Pi.add_apply, scale2Stocks_apply]
  by_cases hu : u = 2 * s.pos
  · subst hu; simp [show (2 * s.pos) / 2 = s.pos by ring, Nat.mul_add]
  · simp [hu, show u / 2 ≠ s.pos from fun h ↦ hu (by linarith)]

private lemma fuelRight_eq_zero_of_lt {v : ℝ} {s : CamelState}
    (hpos : s.pos < v) (hsk : ∀ u ∈ s.stocks.support, u < v) :
    fuelRight v s = 0 := by
  rw [fuelRight_def_local, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hpos h)),
    zero_add, Finsupp.sum]
  exact Finset.sum_eq_zero (fun u hu ↦
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt (hsk u hu) h)))

private lemma exists_scaled_half_eat {sa sb : OrigCamelState} (h : OrigCamelStep sa sb)
    (he : h.eaten = 1) (hst : sa.stomach = 0) :
    sb.pos = sa.pos ∧ ∃ (sm : CamelState) (_ : CamelStep 2 (scale2 sa) sm),
      sm.pos = 2 * sa.pos ∧ sm.stomach = 1 ∧
      sm.allBananas = (scale2 sb).allBananas + Finsupp.single (2 * sa.pos) 1 := by
  cases h with
  | eatFromBack _ hb =>
    let sm : CamelState :=
      { scale2 sa with back := (scale2 sa).back - 1, stomach := (scale2 sa).stomach + 1 }
    refine ⟨rfl, sm,
      .eatFromBack (scale2 sa) (by simp [scale2, hst]) (by simp [scale2]; omega), rfl,
      by simp [sm, scale2, hst], ?_⟩
    ext u
    rw [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply, CamelState.allBananas_def]
    simp only [sm, scale2, Finsupp.coe_add, Pi.add_apply]
    by_cases hu : u = 2 * sa.pos
    · subst hu; simp only [Finsupp.single_eq_same]; omega
    · simp only [Finsupp.single_eq_of_ne hu, zero_add, add_zero]
  | eatFromStock _ hs =>
    have hs1 : 1 ≤ (scale2 sa).stocks (scale2 sa).pos := by
      simp only [scale2, scale2Stocks_apply, show (2 * sa.pos) / 2 = sa.pos by ring]
      omega
    let sm : CamelState :=
      { scale2 sa with
        stocks := (scale2 sa).stocks - Finsupp.single (scale2 sa).pos 1,
        stomach := (scale2 sa).stomach + 1 }
    refine ⟨rfl, sm, .eatFromStock (scale2 sa) (by simp [scale2, hst]) hs1, rfl,
      by simp [sm, scale2, hst], ?_⟩
    ext u
    rw [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply, CamelState.allBananas_def]
    simp only [sm, scale2, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      scale2Stocks_sub_single]
    by_cases hu : u = 2 * sa.pos
    · subst hu
      simp only [Finsupp.single_eq_same, scale2Stocks_apply,
        show (2 * sa.pos) / 2 = sa.pos by ring]
      omega
    · simp only [Finsupp.single_eq_of_ne hu, zero_add, add_zero, tsub_zero]
  | drop _ _ => simp [OrigCamelStep.eaten] at he
  | pickUp _ _ _ => simp [OrigCamelStep.eaten] at he
  | walk _ _ _ => simp [OrigCamelStep.eaten] at he

private lemma jeep_b2_zero_start_bound {W T : ℝ} {s₀ s₂ : CamelState}
    (hv0 : s₀.Valid 2) (hs₀ : s₀.pos = 0) (hsup : ∀ u ∈ s₀.stocks.support, u = 0)
    (t : CamelTrace 2 s₀ s₂) (hs₂ : s₂.pos = T) (hwd : t.walkDist ≤ W) (hT4 : 4 < T) :
    3 * T - 8 ≤ W := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := min ((T - 4) / 4) ((3 * T - 8 - W) / 6)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (T - 4) / 4 := min_le_left _ _
  have hδ2 : δ ≤ (3 * T - 8 - W) / 6 := min_le_right _ _
  let a : ℝ := T - 4 - δ
  have hδa : δ ≤ a := by simp only [a]; linarith
  have haT : a ≤ T := by simp only [a]; linarith
  have hfuel0 : fuelRight δ s₀ = 0 :=
    fuelRight_eq_zero_of_lt (by linarith) (fun u hu ↦ by rw [hsup u hu]; exact hδ_pos)
  have hcross : T - a ≤ t.distIn a T :=
    t.distIn_ge_of_cross_right haT (by linarith) (le_of_eq hs₂.symm)
  have h3pass : 3 * (a - δ) ≤ t.distIn δ a :=
    jeep_three_pass_bound hδa haT hv0 (by linarith) hfuel0 t
      (by push_cast; simp only [a] at hcross ⊢; linarith)
  have hsp := t.distIn_split hδa haT
  have htot := t.distIn_le_walkDist (le_trans hδa haT)
  simp only [a] at h3pass hcross
  linarith

private lemma jeep_b2_tail_bound {y z T : ℝ} (hyz : y ≤ z) (hz_lt : z + 4 < T)
    {s₁ s₂ : CamelState} (hv : s₁.Valid 2) (hs₁ : s₁.pos ≤ z)
    (hfuel : ∀ v, z < v → fuelRight v s₁ = 0)
    (t : CamelTrace 2 s₁ s₂) (hwd : t.walkDist ≤ 6) (hmin : t.minPos ≤ y) (hs₂ : s₂.pos = T) :
    T ≤ (1 / 3 : ℝ) * y + (2 / 3 : ℝ) * z + (4 + 2 / 3 : ℝ) := by
  by_contra hgt
  push Not at hgt
  let δ : ℝ := min ((T - 4 - z) / 4) ((3 * T - 2 * z - y - 14) / 6)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (T - 4 - z) / 4 := min_le_left _ _
  have hδ2 : δ ≤ (3 * T - 2 * z - y - 14) / 6 := min_le_right _ _
  let v : ℝ := z + δ
  let a : ℝ := T - 4 - δ
  have hzv : z < v := by simp only [v]; linarith
  have hva : v ≤ a := by simp only [v, a]; linarith
  have haT : a ≤ T := by simp only [a]; linarith
  have hcross_aT : T - a ≤ t.distIn a T :=
    t.distIn_ge_of_cross_right haT (le_trans hs₁ (le_of_lt (lt_of_lt_of_le hzv hva)))
      (le_of_eq hs₂.symm)
  have h3pass : 3 * (a - v) ≤ t.distIn v a :=
    jeep_three_pass_bound hva haT hv (le_trans hs₁ (le_of_lt hzv)) (hfuel v hzv) t
      (by push_cast; simp only [a] at hcross_aT ⊢; linarith)
  have hyz_dist : z - y ≤ t.distIn y z := t.distIn_ge_of_minPos_cross hyz hmin (by linarith)
  have hsp1 := t.distIn_split hyz (le_trans (le_of_lt hzv) (le_trans hva haT))
  have hsp2 := t.distIn_split (le_of_lt hzv) (le_trans hva haT)
  have hsp3 := t.distIn_split hva haT
  have htot := t.distIn_le_walkDist (le_trans hyz (le_trans (le_of_lt hzv) (le_trans hva haT)))
  have hzv_nn := t.distIn_nonneg z v
  simp only [v, a] at h3pass hcross_aT
  linarith

/-- Theorem 2.4 (`main.tex`, Section 2): in David Klarner's original camel-banana problem
($B_{\mathrm{orig}} = 1$, stomach capacity $1$) with $N \ge 3$ bananas, the camel cannot
penetrate farther than $\frac{1}{2} p_2^{-1}\!\left(\frac{2}{3}(N - 1)\right) + 2\frac{1}{6}$
miles into the desert. -/
theorem orig_one_way_upper_bound {N c : ℝ} (hN : 3 ≤ N) (hc : OrigCanReach N c) :
    c ≤ (1 / 2 : ℝ) * invPotential 2 ((2 / 3 : ℝ) * (N - 1)) + (2 + 1 / 6 : ℝ) := by
  rcases hc with ⟨s_orig, t_orig, hc_le⟩
  have hv0 : (origInitialState N).Valid := origInitialState_valid (by linarith)
  rcases t_orig.exists_split_maxPos_append with ⟨sc0, t_out, _, hsc0_pos, _⟩
  let ⟨sc_end, t_burn, hsc_end_pos, hsc_end_st⟩ := origZeroStomachTail sc0 (t_out.valid hv0)
  let t_full : OrigCamelTrace (origInitialState N) sc_end := t_out.append t_burn
  let T : ℝ := 2 * t_orig.maxPos
  have hfull_pos : sc_end.pos = t_orig.maxPos := hsc_end_pos.trans hsc0_pos
  suffices hT_pot : 3 * potential 2 (T - (4 + 1 / 3 : ℝ)) ≤ 2 * N - 2 by
    have hinv : T - (4 + 1 / 3 : ℝ) ≤ invPotential 2 ((2 / 3 : ℝ) * (N - 1)) :=
      (le_invPotential_iff (by norm_num) _ (by linarith)).mpr (by linarith)
    change c ≤ _
    linarith [show c ≤ T / 2 by linarith]
  by_cases h3 : t_full.eatenCount ≤ 2
  · rcases stripUneatenOrig hv0 t_full with
      ⟨s0', s2', t_str, hs0_pos, hs0_st, hs0_back, hs0_sk, hs2_pos, hs2_st, hs2_back,
        hs2_sk, he_str, _⟩
    have hv_s0' : s0'.Valid := by
      refine ⟨by linarith [hv0.1], by linarith [hv0.2.1], by linarith [hv0.2.2.1],
        le_trans hs0_back hv0.2.2.2.1, fun u hu ↦ ?_⟩
      have hu0 : 0 < s0'.stocks u := Finsupp.mem_support_iff.mp hu |>.bot_lt
      exact hv0.2.2.2.2 u (Finsupp.mem_support_iff.mpr (by have := hs0_sk u; omega))
    have hsum_s0' : s0'.back + s0'.stocks.sum (fun _ k ↦ k) ≤ 2 := by
      have hban := t_str.allBananas_sum_sub_eatenCount
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
        hs2_back, hs2_sk] at hban
      simp only [Finsupp.sum_zero_index, zero_add] at hban
      omega
    let t_sc := liftOrigTrace t_str
    have hwd_lt : t_sc.walkDist < 6 := by
      have htf := t_sc.totalFuel_eq
      have h0 : (scale2 s2').totalFuel = 0 := by
        rw [scale2_totalFuel, hs2_st, hsc_end_st, hs2_back, hs2_sk]; simp
      rw [h0, zero_add, scale2_totalFuel, hs0_st, origInitialState_stomach] at htf
      have hlt1 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      have hsumR : (s0'.back : ℝ) + (s0'.stocks.sum (fun _ k ↦ k) : ℝ) ≤ 2 := by
        exact_mod_cast hsum_s0'
      linarith
    have hT14 : T ≤ 14 / 3 := by
      by_contra hT_gt
      push Not at hT_gt
      have hsup : ∀ u ∈ (scale2 s0').stocks.support, u = 0 := fun u hu ↦ by
        have hu0 : 0 < (scale2 s0').stocks u := Finsupp.mem_support_iff.mp hu |>.bot_lt
        simp only [scale2, scale2Stocks_apply] at hu0
        have hsup0 : u / 2 ∈ (origInitialState N).stocks.support :=
          Finsupp.mem_support_iff.mpr (by have := hs0_sk (u / 2); omega)
        have hu2 : u / 2 = 0 := by
          simpa [origInitialState_stocks] using Finsupp.support_single_subset hsup0
        linarith
      have hjb := jeep_b2_zero_start_bound (W := t_sc.walkDist) (scale2_valid hv_s0')
        (by simp [scale2, hs0_pos]) hsup t_sc
        (by simp [scale2, hs2_pos, hfull_pos]; rfl) le_rfl (by linarith)
      linarith
    have hmono := potential_mono (by norm_num : (0 : ℝ) < 2)
      (show T - (4 + 1 / 3 : ℝ) ≤ 1 / 3 by linarith)
    have h13 : potential 2 (1 / 3 : ℝ) = 4 / 3 := by
      rw [potential_def, Int.floor_eq_iff.mpr (by norm_num : ((0 : ℤ) : ℝ) ≤ 1 / 3 ∧ _)]
      norm_num
    linarith
  · push Not at h3
    rcases exists_split_orig_eaten_tail t_full 3 (by norm_num) (by omega) with
      ⟨sa, sb, t_o1, heat, t_o2, h_eat, hsa_st, hsb_st, he_o2, _⟩
    have hv_sa : sa.Valid := t_o1.valid hv0
    have hv_sb : sb.Valid := heat.valid hv_sa
    rcases exists_scaled_half_eat heat h_eat hsa_st with
      ⟨hsb_pos_eq, sm, step_sm, hsm_pos, hsm_st, hsm_all⟩
    rcases stripUneatenOrig hv_sb t_o2 with
      ⟨sb', sc_end', t_o2', hsb'_pos, hsb'_st, hsb'_back, hsb'_sk, hsc'_pos, hsc'_st,
        hsc'_back, hsc'_sk, he_o2', hvis⟩
    have hv_sb' : sb'.Valid := by
      refine ⟨by linarith [hv_sb.1], by linarith [hv_sb.2.1], by linarith [hv_sb.2.2.1],
        le_trans hsb'_back hv_sb.2.2.2.1, fun u hu ↦ ?_⟩
      have hu0 : 0 < sb'.stocks u := Finsupp.mem_support_iff.mp hu |>.bot_lt
      exact hv_sb.2.2.2.2 u (Finsupp.mem_support_iff.mpr (by have := hsb'_sk u; omega))
    have hsum_sb' : (Finsupp.single sb'.pos sb'.back + sb'.stocks).sum (fun _ k ↦ k) = 2 := by
      have hban := t_o2'.allBananas_sum_sub_eatenCount
      have hsum_end : (Finsupp.single sc_end'.pos sc_end'.back + sc_end'.stocks).sum
          (fun _ k ↦ k) = 0 := by rw [hsc'_back, hsc'_sk]; simp
      rw [hsum_end, zero_add] at hban
      omega
    rcases finsupp_sum_eq_two hsum_sb' with ⟨q₁, q₂, hq12, hsum_eq, hq1_mem, _⟩
    have hq1_min : t_o2'.minPos ≤ q₁ := hvis q₁ hq1_mem
    let x : ℝ := 2 * sa.pos
    let y : ℝ := 2 * q₁
    let z : ℝ := 2 * q₂
    have hy0 : 0 ≤ y := by
      dsimp [y]
      rcases Finset.mem_union.mp (Finsupp.support_add hq1_mem) with h1 | h2
      · have hq := Finsupp.support_single_subset h1
        simp only [Finset.mem_singleton] at hq
        linarith [hq ▸ hv_sb'.1]
      · linarith [hv_sb'.2.2.2.2 q₁ h2]
    have hyz : y ≤ z := by dsimp [y, z]; linarith
    have hz0 : 0 ≤ z := le_trans hy0 hyz
    have hsb'_all : (scale2 sb').allBananas = Finsupp.single y 2 + Finsupp.single z 2 := by
      ext u
      rw [scale2_allBananas_apply, hsum_eq]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, y, z]
      have h1 : q₁ = u / 2 ↔ 2 * q₁ = u := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have h2 : q₂ = u / 2 ↔ 2 * q₂ = u := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp only [h1, h2]
      split_ifs <;> omega
    have hsb'_le_sb : (scale2 sb').allBananas ≤ (scale2 sb).allBananas := fun u ↦ by
      rw [scale2_allBananas_apply, scale2_allBananas_apply, hsb'_pos]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have h1 : Finsupp.single sb.pos sb'.back (u / 2) ≤ Finsupp.single sb.pos sb.back (u / 2) := by
        by_cases hu : u / 2 = sb.pos <;> simp [hu, hsb'_back]
      have h2 := hsb'_sk (u / 2)
      omega
    let t_to_sm : CamelTrace 2 (initialState (2 * N)) sm :=
      ((liftInitialToOrig N (by linarith)).append (liftOrigTrace t_o1)).append
        (.cons step_sm (.nil sm))
    have hpot_sm := statePotential_le_at_unit_stomach (by norm_num) (by linarith) t_to_sm hsm_st
    let e : ℝ →₀ ℕ := Finsupp.single y 2 + Finsupp.single z 2 + Finsupp.single x 1
    have hpot_ge := sm.statePotential_ge_of_sub_allBananas (B := 2) (by norm_num)
      (show e ≤ sm.allBananas by
        dsimp only [e]; rw [hsm_all, ← hsb'_all]; exact add_le_add_left hsb'_le_sb _)
    have he_sum : e.sum (fun u k ↦ (k : ℝ) * potential 2 u) =
        2 * potential 2 y + 2 * potential 2 z + potential 2 x := by
      simp only [e]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      push_cast; ring
    push_cast at hpot_ge
    rw [he_sum, hsm_pos] at hpot_ge
    have hpot_yz : 2 * potential 2 y + 2 * potential 2 z ≤ 2 * N - 2 := by
      change _ ≤ (2 : ℝ) * N - 1 - ((2 : ℕ) : ℝ) / 2 at hpot_sm
      linarith
    let t_sub : CamelTrace 2 (scale2 sb') (scale2 sc_end') := liftOrigTrace t_o2'
    have hsub_end_pos : (scale2 sc_end').pos = T := by
      simp only [scale2, hsc'_pos, hfull_pos, T]
    have hsub_wd : t_sub.walkDist = 6 := by
      have htf := t_sub.totalFuel_eq
      have h0 : (scale2 sc_end').totalFuel = 0 := by
        rw [scale2_totalFuel, hsc'_st, hsc_end_st, hsc'_back, hsc'_sk]; simp
      have hsum2 : sb'.back + sb'.stocks.sum (fun _ k ↦ k) = 2 := by
        rw [← hsum_sb', Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl]
      rw [h0, zero_add, scale2_totalFuel, hsb'_st, hsb_st] at htf
      have hsum2R : (sb'.back : ℝ) + (sb'.stocks.sum (fun _ k ↦ k) : ℝ) = 2 := by
        exact_mod_cast hsum2
      linarith
    have hsub_min : t_sub.minPos ≤ y := by
      dsimp [t_sub, y]; rw [liftOrigTrace_minPos]; linarith
    have hsb'_sk_le : ∀ u ∈ (scale2 sb').stocks.support, u ≤ z := fun u hu ↦ by
      have hu0 : 0 < (scale2 sb').stocks u := Finsupp.mem_support_iff.mp hu |>.bot_lt
      have hall : 0 < (scale2 sb').allBananas u := by
        rw [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply]; omega
      rw [hsb'_all] at hall
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hall
      split_ifs at hall with h1 h2 <;> linarith
    have hT_bound : T ≤ (1 / 3 : ℝ) * y + (2 / 3 : ℝ) * z + (4 + 2 / 3 : ℝ) := by
      by_cases hyz2 : y + 2 ≤ z
      · rcases t_sub.exists_split_minPos_append with ⟨sm_m, t_m1, t_m2, hsm_m, happ_m⟩
        have h1 := t_m2.end_sub_start_le_walkDist
        rw [hsub_end_pos, hsm_m] at h1
        have hwd_m : t_m1.walkDist + t_m2.walkDist = 6 := by
          rw [← hsub_wd, ← happ_m, CamelTrace.walkDist_append]
        have hT_y6 : T ≤ y + 6 := by
          linarith [le_abs_self (T - t_sub.minPos), t_m1.walkDist_nonneg]
        linarith
      · push Not at hyz2
        by_cases hTz4 : T ≤ z + 4
        · linarith
        push Not at hTz4
        rcases le_or_gt x z with hxz | hzx
        · have hfuel_sb' : ∀ v, z < v → fuelRight v (scale2 sb') = 0 := fun v hv ↦
            fuelRight_eq_zero_of_lt (by simp only [scale2, hsb'_pos, hsb_pos_eq]; linarith)
              (fun u hu ↦ lt_of_le_of_lt (hsb'_sk_le u hu) hv)
          exact jeep_b2_tail_bound hyz hTz4 (scale2_valid hv_sb')
            (by simp only [scale2, hsb'_pos, hsb_pos_eq]; linarith) hfuel_sb' t_sub
            (le_of_eq hsub_wd) hsub_min hsub_end_pos
        · have hsb'_back0 : (scale2 sb').back = 0 := by
            have hx_all : (scale2 sb').allBananas x = 0 := by
              rw [hsb'_all]
              simp [Finsupp.single_eq_of_ne (ne_of_gt (lt_of_le_of_lt hyz hzx)),
                Finsupp.single_eq_of_ne (ne_of_gt hzx)]
            have hle : (scale2 sb').back ≤ (scale2 sb').allBananas x := by
              rw [CamelState.allBananas_def]
              simp [scale2, hsb'_pos, hsb_pos_eq, x]
            omega
          have hz_lt_pos : z < (scale2 sb').pos := by
            simpa [scale2, hsb'_pos, hsb_pos_eq, x] using hzx
          rcases exists_first_hit_le hz0 (scale2_valid hv_sb') hz_lt_pos t_sub
              (le_trans hsub_min hyz) with
            ⟨sz, t_pz, t_qz, hsz_pos, hwd_z, _, ht2_min, hinv⟩
          rcases hinv hsb'_back0 hsb'_sk_le with ⟨_, hsz_sk⟩
          have hfuel_sz : ∀ v, z < v → fuelRight v sz = 0 := fun v hv ↦
            fuelRight_eq_zero_of_lt (by linarith) (fun u hu ↦ lt_of_le_of_lt (hsz_sk u hu) hv)
          have hmin_qz : t_qz.minPos ≤ y := by
            by_cases hlt : t_sub.minPos < z
            · exact le_trans (ht2_min hlt) hsub_min
            · have hy_eq_z : y = z := by linarith
              rw [hy_eq_z, ← hsz_pos]; exact t_qz.left_ge_minPos
          exact jeep_b2_tail_bound hyz hTz4 (t_pz.valid (scale2_valid hv_sb')) (le_of_eq hsz_pos)
            hfuel_sz t_qz (by linarith [t_pz.walkDist_nonneg]) hmin_qz hsub_end_pos
    have hmono := potential_mono (by norm_num : (0 : ℝ) < 2)
      (show T - (4 + 1 / 3 : ℝ) ≤ ((y + 1) + 2 * z) / 3 by linarith)
    have hjen := potential_jensen_three (by norm_num : (0 : ℝ) < 2) (y + 1) z
    have hadd1 := potential_add_one (by norm_num : (0 : ℝ) < 2) y
    have h12 : (1 + 2 / (2 : ℝ)) = 2 := by norm_num
    rw [h12] at hadd1
    linarith

/-- Corollary 2.5 (, `main.tex`, Section 2): for $k \ge 1$ and $0 \le f \le 2$,
with $2^k + f$ bananas in the original camel-banana problem, the camel cannot penetrate farther
than $\frac{1}{2} k + 1\frac{5}{6} + \frac{f - 1}{3 \cdot 2^{k - 1}}$ miles into the desert. -/
theorem orig_one_way_upper_bound_pow_two {k : ℕ} (hk : 1 ≤ k) {f c : ℝ}
    (hf0 : 0 ≤ f) (hf2 : f ≤ 2) (hc : OrigCanReach ((2 : ℝ) ^ k + f) c) :
    c ≤ (k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (k - 1)) := by
  by_cases hk1 : k = 1
  · subst hk1
    rcases hc with ⟨s_orig, t_orig, hc_le⟩
    let N : ℝ := (2 : ℝ) ^ 1 + f
    have hN2 : 2 ≤ N := by dsimp [N]; linarith
    rcases t_orig.exists_split_maxPos_append with ⟨sc, t_out, _, hsc_pos, _⟩
    let t_sc : CamelTrace 2 (initialState (2 * N)) (scale2 sc) :=
      (liftInitialToOrig N (by linarith)).append (liftOrigTrace t_out)
    let T : ℝ := 2 * t_orig.maxPos
    have hsc_end_pos : (scale2 sc).pos = T := by simp [scale2, hsc_pos, T]
    have hv0_sc : (initialState (2 * N)).Valid 2 := initialState_valid 2 (by linarith)
    have hwd_le : t_sc.walkDist ≤ 2 * N := by
      have htf := t_sc.totalFuel_eq
      rw [initialState_totalFuel] at htf
      have hsc_tf : 0 ≤ (scale2 sc).totalFuel := by
        rw [CamelState.totalFuel_def]
        exact add_nonneg (t_sc.valid hv0_sc).2.1 (Nat.cast_nonneg _)
      linarith
    have hT_le : T ≤ (2 * N + 8) / 3 := by
      by_cases hT4 : T ≤ 4
      · linarith
      push Not at hT4
      have hsup : ∀ u ∈ (initialState (2 * N)).stocks.support, u = 0 := fun u hu ↦ by
        rw [initialState_stocks] at hu
        simpa using Finsupp.support_single_subset hu
      have hjb := jeep_b2_zero_start_bound hv0_sc (initialState_pos (2 * N)) hsup t_sc
        hsc_end_pos hwd_le hT4
      linarith
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    have hN_eq : N = 2 + f := by simp [N]
    linarith
  · have hk2 : 2 ≤ k := by omega
    let N : ℝ := (2 : ℝ) ^ k + f
    have hk_pow4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk2 : (2 : ℕ) ^ 2 ≤ 2 ^ k)
    have hbound := orig_one_way_upper_bound (by dsimp [N]; linarith : 3 ≤ N) hc
    let m : ℕ := k - 1
    have hmk : m + 1 = k := by omega
    have hm_pow2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ m) : (2 : ℕ) ^ 1 ≤ 2 ^ m)
    have hpow_k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ m := by rw [← hmk, pow_succ']
    have hy1 : (1 + 2 / (2 : ℝ)) ^ m ≤ (2 / 3 : ℝ) * (N - 1) := by
      rw [show (1 + 2 / (2 : ℝ)) = 2 by norm_num]
      dsimp [N]; rw [hpow_k]; linarith
    have hy2 : (2 / 3 : ℝ) * (N - 1) ≤ (1 + 2 / (2 : ℝ)) ^ (m + 1) := by
      rw [show (1 + 2 / (2 : ℝ)) = 2 by norm_num, pow_succ']
      dsimp [N]; rw [hpow_k]; linarith
    have hcell := invPotential_linear_cell (by norm_num : (0 : ℝ) < 2) m hy1 hy2
    rw [show (1 + 2 / (2 : ℝ)) = 2 by norm_num] at hcell
    have hp_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; push_cast; ring
    have hcalc : (1 / 2 : ℝ) * invPotential 2 ((2 / 3 : ℝ) * (N - 1)) + (2 + 1 / 6 : ℝ) =
        (k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ m) := by
      rw [hcell, hm_cast]; dsimp [N]; rw [hpow_k]; field_simp [hp_ne]; ring
    linarith [hbound]

end Papers.arxiv_2404_02828
