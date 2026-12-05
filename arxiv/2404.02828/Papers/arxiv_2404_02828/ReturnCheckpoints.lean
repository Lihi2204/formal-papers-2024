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

public import Papers.arxiv_2404_02828.ReturnTraceTools

/-!
# Unit-Stomach Checkpoint Selection Along Round Trips

This module selects unit-stomach checkpoints on the outbound and return halves of a round trip,
keeping return traces bounded by the global maximum position and establishing the half-capacity
window bounds needed for Theorem 2.2 in Michiel de Bondt, *"A camel with a less strict diet"*.
-/

public section

namespace Papers.arxiv_2404_02828

/-- Split a trace at a maximum-position state while preserving `t₂.maxPos ≤ t.maxPos` on the
return tail. -/
lemma exists_split_maxPos_ret {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos = t.maxPos ∧ t.walkDist = t₁.walkDist + t₂.walkDist ∧ t₂.maxPos ≤ t.maxPos := by
  induction t with
  | nil a =>
    exact ⟨a, .nil a, .nil a, (CamelTrace.maxPos_nil a).symm,
      by simp [CamelTrace.walkDist_nil], le_rfl⟩
  | @cons s₁' _ _ h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, hwd, hmax2⟩
    simp only [CamelTrace.maxPos_cons, CamelTrace.walkDist_cons]
    rcases le_total tr.maxPos s₁'.pos with hle | hge
    · rw [max_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl,
        by simp [CamelTrace.walkDist_nil, CamelTrace.walkDist_cons],
        by simp [CamelTrace.maxPos_cons, hle]⟩
    · rw [max_eq_right hge]
      refine ⟨sm, .cons h t₁, t₂, hsm, ?_, hmax2⟩
      simp only [CamelTrace.walkDist_cons, hwd]
      ring

private lemma exists_split_walkDist_le_first_eat_bounded {B : ℕ} {M : ℝ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) (ht_max : t.maxPos ≤ M)
    {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t.walkDist) (hds : d ≤ s₁.stomach - 1) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist = d ∧ t₂.walkDist = t.walkDist - d ∧ sm.stomach = s₁.stomach - d ∧
      t₁.maxPos ≤ M ∧ t₂.maxPos ≤ M ∧ t₂.eatenCount = t.eatenCount := by
  induction t generalizing d with
  | nil a =>
    simp only [CamelTrace.walkDist_nil] at hdt
    have hd : d = 0 := le_antisymm hdt hd0
    subst hd
    exact ⟨a, .nil a, .nil a, rfl, by simp [CamelTrace.walkDist_nil], by ring,
      ht_max, ht_max, rfl⟩
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.maxPos_cons] at ht_max
    have hs1_M : s₁'.pos ≤ M := le_trans (le_max_left _ _) ht_max
    have htr_M : tr.maxPos ≤ M := le_trans (le_max_right _ _) ht_max
    by_cases hd0_eq : d = 0
    · subst hd0_eq
      refine ⟨s₁', .nil s₁', .cons h tr, rfl, by simp [CamelTrace.walkDist_cons], by ring,
        hs1_M, ?_, rfl⟩
      simp only [CamelTrace.maxPos_cons]
      exact max_le hs1_M htr_M
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0_eq)
      simp only [CamelTrace.walkDist_cons] at hdt ⊢
      cases h with
      | drop k hk =>
        rcases ih (CamelStep.drop s₁' k hk |>.valid hv) htr_M hd0 (by simpa using hdt) hds with
          ⟨sm, t₁, t₂, hd1, hd2, hsm, hm1, hm2, he2⟩
        refine ⟨sm, .cons (.drop s₁' k hk) t₁, t₂, by simp [hd1], by simpa using hd2, hsm,
          ?_, hm2, by simpa using he2⟩
        simp only [CamelTrace.maxPos_cons]
        exact max_le hs1_M hm1
      | pickUp k hk hs =>
        rcases ih (CamelStep.pickUp s₁' k hk hs |>.valid hv) htr_M hd0
            (by simpa using hdt) hds with
          ⟨sm, t₁, t₂, hd1, hd2, hsm, hm1, hm2, he2⟩
        refine ⟨sm, .cons (.pickUp s₁' k hk hs) t₁, t₂, by simp [hd1], by simpa using hd2, hsm,
          ?_, hm2, by simpa using he2⟩
        simp only [CamelTrace.maxPos_cons]
        exact max_le hs1_M hm1
      | eatFromBack hst _ => linarith
      | eatFromStock hst _ => linarith
      | walk x' hx' hd_step =>
        simp only [CamelStep.dist_walk] at hdt ⊢
        rcases le_or_gt d |x' - s₁'.pos| with hle | hgt
        · let L : ℝ := |x' - s₁'.pos|
          have hL_pos : 0 < L := lt_of_lt_of_le hd_pos hle
          have hL : L ≠ 0 := ne_of_gt hL_pos
          let θ : ℝ := d / L
          have hθ0 : 0 ≤ θ := div_nonneg hd0 (le_of_lt hL_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hL_pos).mpr hle
          let xm : ℝ := s₁'.pos + θ * (x' - s₁'.pos)
          have hxm_eq : xm = (1 - θ) * s₁'.pos + θ * x' := by simp only [xm]; ring
          have hxm_nonneg : 0 ≤ xm := by
            rw [hxm_eq]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hv.1) (mul_nonneg hθ0 hx')
          have hx'_M : x' ≤ M := le_trans tr.left_le_maxPos htr_M
          have hxm_M : xm ≤ M := by
            rw [hxm_eq]
            have h1 := mul_le_mul_of_nonneg_left hs1_M (sub_nonneg.mpr hθ1)
            have h2 := mul_le_mul_of_nonneg_left hx'_M hθ0
            linarith
          have hdiff1 : xm - s₁'.pos = θ * (x' - s₁'.pos) := by simp only [xm]; ring
          have habs1 : |xm - s₁'.pos| = d := by
            rw [hdiff1, abs_mul, abs_of_nonneg hθ0]
            change (d / L) * L = d
            exact div_mul_cancel₀ d hL
          have hd1 : |xm - s₁'.pos| ≤ s₁'.stomach := by linarith
          let sm : CamelState :=
            { s₁' with pos := xm, stomach := s₁'.stomach - |xm - s₁'.pos| }
          have hdiff2 : x' - xm = (1 - θ) * (x' - s₁'.pos) := by simp only [xm]; ring
          have habs2 : |x' - xm| = L - d := by
            rw [hdiff2, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1)]
            change (1 - d / L) * L = L - d
            have : (1 - d / L) * L = L - (d / L) * L := by ring
            rw [this, div_mul_cancel₀ d hL]
          have hd2 : |x' - xm| ≤ sm.stomach := by dsimp [sm]; linarith
          have hfin :
              { sm with pos := x', stomach := sm.stomach - |x' - xm| } =
              { s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| } := by
            ext <;> simp [sm]
            linarith
          have hwalk_eq :
              (hfin ▸ CamelStep.walk (B := B) sm x' hx' hd2).dist = |x' - xm| := by
            have hd_eq : ∀ {A₁ A₂ : CamelState} (h : A₁ = A₂) (s : CamelStep B sm A₁),
                (h ▸ s).dist = s.dist := by intro A₁ A₂ h s; subst h; rfl
            exact hd_eq hfin (.walk sm x' hx' hd2)
          refine ⟨sm, .cons (.walk s₁' xm hxm_nonneg hd1) (.nil sm),
            .cons (hfin ▸ .walk sm x' hx' hd2) tr, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil, CamelStep.dist_walk,
              habs1, add_zero]
          · rw [CamelTrace.walkDist_cons]
            linear_combination hwalk_eq + habs2
          · dsimp [sm]; linarith
          · simp only [CamelTrace.maxPos_cons]
            exact max_le hs1_M hxm_M
          · simp only [CamelTrace.maxPos_cons]
            exact max_le hxm_M htr_M
          · simp only [CamelTrace.eatenCount_cons, CamelStep.eaten_walk]
            have he_eq_zero : (hfin ▸ CamelStep.walk (B := B) sm x' hx' hd2).eaten = 0 := by
              have he_eq : ∀ {A₁ A₂ : CamelState} (h : A₁ = A₂) (s : CamelStep B sm A₁),
                  (h ▸ s).eaten = s.eaten := by intro A₁ A₂ h s; subst h; rfl
              exact (he_eq hfin (.walk sm x' hx' hd2)).trans rfl
            omega
        · have hv2 := (CamelStep.walk s₁' x' hx' hd_step).valid hv
          rcases ih hv2 htr_M (sub_nonneg.mpr (le_of_lt hgt)) (by linarith)
              (by dsimp; linarith) with
            ⟨sm, t₁, t₂, hd1, hd2, hsm, hm1, hm2, he2⟩
          refine ⟨sm, .cons (.walk s₁' x' hx' hd_step) t₁, t₂, ?_, ?_, ?_, ?_, hm2, ?_⟩
          · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk]; linarith
          · linarith
          · dsimp at hsm; linarith
          · simp only [CamelTrace.maxPos_cons]
            exact max_le hs1_M hm1
          · simpa [CamelTrace.eatenCount_cons] using he2

private lemma exists_split_first_eat_bounded {B : ℕ} {M : ℝ} {a b : CamelState}
    (hs_nonneg : 0 ≤ a.stomach) (t0 : CamelTrace B a b) (ht_max : t0.maxPos ≤ M)
    (he : 1 ≤ t0.eatenCount) :
    ∃ (sa sb : CamelState) (tr1 : CamelTrace B a sa)
      (heat : CamelStep B sa sb) (tr2 : CamelTrace B sb b),
      tr1.eatenCount = 0 ∧ heat.eaten = 1 ∧ sb.pos = sa.pos ∧
      sa.stomach = a.stomach - tr1.walkDist ∧ sb.stomach = sa.stomach + 1 ∧
      t0.walkDist = tr1.walkDist + tr2.walkDist ∧ tr2.maxPos ≤ M ∧
      tr2.eatenCount + 1 = t0.eatenCount := by
  induction t0 with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons s₁ s₂ s₃ h tr ih =>
    simp only [CamelTrace.maxPos_cons] at ht_max
    have htr_M : tr.maxPos ≤ M := le_trans (le_max_right _ _) ht_max
    cases h with
    | drop k hk =>
      rcases ih hs_nonneg htr_M (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, he1, hee, hpos, hsa, hsb, hwd, hm2, he2⟩
      refine ⟨sa, sb, .cons (.drop s₁ k hk) tr1, heat, tr2, ?_, hee, hpos, ?_, hsb, ?_, hm2, ?_⟩
      · simp [CamelTrace.eatenCount_cons, he1]
      · simpa [CamelTrace.walkDist_cons] using hsa
      · simp [CamelTrace.walkDist_cons, hwd]
      · simpa [CamelTrace.eatenCount_cons] using he2
    | pickUp k hk hs =>
      rcases ih hs_nonneg htr_M (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, he1, hee, hpos, hsa, hsb, hwd, hm2, he2⟩
      refine ⟨sa, sb, .cons (.pickUp s₁ k hk hs) tr1, heat, tr2,
        ?_, hee, hpos, ?_, hsb, ?_, hm2, ?_⟩
      · simp [CamelTrace.eatenCount_cons, he1]
      · simpa [CamelTrace.walkDist_cons] using hsa
      · simp [CamelTrace.walkDist_cons, hwd]
      · simpa [CamelTrace.eatenCount_cons] using he2
    | eatFromBack hst hb =>
      refine ⟨s₁, _, .nil s₁, .eatFromBack s₁ hst hb, tr,
        CamelTrace.eatenCount_nil s₁, rfl, rfl,
        by simp [CamelTrace.walkDist_nil], rfl,
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil], htr_M, ?_⟩
      simp [CamelTrace.eatenCount_cons]; omega
    | eatFromStock hst hs =>
      refine ⟨s₁, _, .nil s₁, .eatFromStock s₁ hst hs, tr,
        CamelTrace.eatenCount_nil s₁, rfl, rfl,
        by simp [CamelTrace.walkDist_nil], rfl,
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil], htr_M, ?_⟩
      simp [CamelTrace.eatenCount_cons]; omega
    | walk x' hx' hd =>
      have hs2_nonneg : 0 ≤ s₁.stomach - |x' - s₁.pos| := sub_nonneg.mpr hd
      rcases ih hs2_nonneg htr_M (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, he1, hee, hpos, hsa, hsb, hwd, hm2, he2⟩
      refine ⟨sa, sb, .cons (.walk s₁ x' hx' hd) tr1, heat, tr2,
        ?_, hee, hpos, ?_, hsb, ?_, hm2, ?_⟩
      · simp [CamelTrace.eatenCount_cons, he1]
      · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk]
        dsimp at hsa
        linarith
      · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk, hwd]; ring
      · simpa [CamelTrace.eatenCount_cons] using he2

/-- Split a trace at the $m$-th eaten banana from the end ($1 \le m \le t.\mathrm{eatenCount}$). -/
lemma exists_split_eaten_tail {B : ℕ} {a b : CamelState} {t : CamelTrace B a b}
    (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ t.eatenCount) :
    ∃ (sa sb : CamelState) (t₁ : CamelTrace B a sa) (h : CamelStep B sa sb)
      (t₂ : CamelTrace B sb b),
      h.eaten = 1 ∧ sb.stomach = sa.stomach + 1 ∧ t₂.eatenCount = m - 1 ∧
      t.walkDist = t₁.walkDist + t₂.walkDist := by
  induction t generalizing m with
  | nil _ => simp [CamelTrace.eatenCount_nil] at hm2; omega
  | @cons s₁ s₂ s₃ h tr ih =>
    simp only [CamelTrace.eatenCount_cons] at hm2
    cases h with
    | drop k hk =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4⟩
      exact ⟨sa, sb, .cons (.drop s₁ k hk) t₁, he, t₂, h1, h2, h3,
        by simp [CamelTrace.walkDist_cons, h4]⟩
    | pickUp k hk hs =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4⟩
      exact ⟨sa, sb, .cons (.pickUp s₁ k hk hs) t₁, he, t₂, h1, h2, h3,
        by simp [CamelTrace.walkDist_cons, h4]⟩
    | walk x' hx' hd =>
      rcases ih m hm1 (by simpa using hm2) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4⟩
      exact ⟨sa, sb, .cons (.walk s₁ x' hx' hd) t₁, he, t₂, h1, h2, h3,
        by simp only [CamelTrace.walkDist_cons, h4, add_assoc]⟩
    | eatFromBack hst hb =>
      rcases eq_or_lt_of_le (by simpa using hm2 : m ≤ 1 + tr.eatenCount) with heq | hlt
      · refine ⟨s₁, _, .nil s₁, .eatFromBack s₁ hst hb, tr, rfl, rfl, by omega,
          by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil]⟩
      · rcases ih m hm1 (by omega) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4⟩
        exact ⟨sa, sb, .cons (.eatFromBack s₁ hst hb) t₁, he, t₂, h1, h2, h3,
          by simp [CamelTrace.walkDist_cons, h4]⟩
    | eatFromStock hst hs =>
      rcases eq_or_lt_of_le (by simpa using hm2 : m ≤ 1 + tr.eatenCount) with heq | hlt
      · refine ⟨s₁, _, .nil s₁, .eatFromStock s₁ hst hs, tr, rfl, rfl, by omega,
          by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil]⟩
      · rcases ih m hm1 (by omega) with ⟨sa, sb, t₁, he, t₂, h1, h2, h3, h4⟩
        exact ⟨sa, sb, .cons (.eatFromStock s₁ hst hs) t₁, he, t₂, h1, h2, h3,
          by simp [CamelTrace.walkDist_cons, h4]⟩

/-- Given an outbound trace starting with stomach `≤ 1` and a target tail distance `d₀ ∈ [1, wd]`,
locate a unit-stomach state `sx` whose tail walk distance lies in `(d₀ - 1, d₀]`. -/
lemma exists_unit_stomach_window_of_walkDist {B : ℕ} {a b : CamelState}
    (hv : a.Valid B) (t : CamelTrace B a b) (ha : a.stomach ≤ 1)
    {d₀ : ℝ} (hd1 : 1 ≤ d₀) (hd2 : d₀ ≤ t.walkDist) :
    ∃ (sx : CamelState) (_t₁ : CamelTrace B a sx) (t₂ : CamelTrace B sx b),
      sx.stomach = 1 ∧ d₀ - 1 < t₂.walkDist ∧ t₂.walkDist ≤ d₀ := by
  rcases exists_split_walkDist hv t (sub_nonneg.mpr hd2) (sub_le_self _ (by linarith)) with
    ⟨sm, t_a, t_b, hwd_a, hwd_b⟩
  have hv_sm : sm.Valid B := t_a.valid hv
  have hwd_b_eq : t_b.walkDist = d₀ := by linarith
  rcases lt_trichotomy sm.stomach 1 with hlt1 | heq1 | hgt1
  · have he_b : 1 ≤ t_b.eatenCount := by
      by_contra h0
      push Not at h0
      have he0 : t_b.eatenCount = 0 := by omega
      have hwd_le := (t_b.eatenCount_eq_zero_dist_le_stomach hv_sm.2.1 he0).1
      linarith
    rcases exists_split_first_eat_of_stomach_lt_one hv_sm t_b hlt1 he_b (by linarith) with
      ⟨sx, t_b1, t_b2, htb1_wd, hsx1, hwd_b12, _⟩
    refine ⟨sx, t_a.append t_b1, t_b2, hsx1, ?_, ?_⟩
    · linarith
    · linarith [t_b1.walkDist_nonneg]
  · exact ⟨sm, t_a, t_b, heq1, by linarith, by linarith⟩
  · have hsm_le2 : sm.stomach ≤ 2 := hv_sm.2.2.1
    rcases lt_or_eq_of_le hsm_le2 with hlt2 | heq2
    · rcases exists_split_walkDist_le_first_eat hv_sm t_b (sub_nonneg.mpr (le_of_lt hgt1))
          (by linarith) le_rfl with ⟨sx, t_b1, t_b2, _, htb2_wd, hsx1⟩
      exact ⟨sx, t_a.append t_b1, t_b2, by linarith, by linarith, by linarith⟩
    · have he_a : 1 ≤ t_a.eatenCount := by
        by_contra h0
        push Not at h0
        have he0 : t_a.eatenCount = 0 := by omega
        have hst_le := (t_a.eatenCount_eq_zero_dist_le_stomach hv.2.1 he0).2
        linarith [t_a.walkDist_nonneg]
      rcases exists_split_eaten_tail (t := t_a) 1 le_rfl he_a with
        ⟨sa, sb, t_a1, h_eat, t_a2, h_eaten, hsb_st, he2, _⟩
      have hv_sb : sb.Valid B := h_eat.valid (t_a1.valid hv)
      have hsm_st : sm.stomach = sb.stomach - t_a2.walkDist :=
        (t_a2.eatenCount_eq_zero_dist_le_stomach hv_sb.2.1 he2).2
      have hta2_wd : t_a2.walkDist = 0 := by
        have hsb_le2 : sb.stomach ≤ 2 := hv_sb.2.2.1
        linarith [t_a2.walkDist_nonneg]
      have hsa_st : sa.stomach = 1 := by
        have hsb_le2 : sb.stomach ≤ 2 := hv_sb.2.2.1
        linarith
      have hheat_dist : h_eat.dist = 0 := by cases h_eat <;> simp at h_eaten ⊢
      refine ⟨sa, t_a1, (CamelTrace.cons h_eat t_a2).append t_b, hsa_st, ?_, ?_⟩
      · rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_dist, hta2_wd]
        linarith
      · rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_dist, hta2_wd]
        linarith

private lemma exists_first_unit_stomach_ret {B : ℕ} {M : ℝ} {a b : CamelState}
    (hv : a.Valid B) (t : CamelTrace B a b) (ht_max : t.maxPos ≤ M) (ht_wd : 1 < t.walkDist) :
    ∃ (sz₀ : CamelState) (t₁ : CamelTrace B a sz₀) (t₂ : CamelTrace B sz₀ b),
      sz₀.stomach = 1 ∧ t₁.walkDist ≤ 1 ∧ t₂.maxPos ≤ M ∧
      t.walkDist = t₁.walkDist + t₂.walkDist := by
  by_cases ha1 : 1 ≤ a.stomach
  · have ha_le2 : a.stomach ≤ 2 := hv.2.2.1
    rcases exists_split_walkDist_le_first_eat_bounded hv t ht_max (sub_nonneg.mpr ha1)
        (by linarith) le_rfl with
      ⟨sz₀, t₁, t₂, hwd1, hwd2, hst, _, hmax2, _⟩
    exact ⟨sz₀, t₁, t₂, by linarith, by linarith, hmax2, by linarith⟩
  · push Not at ha1
    have he : 1 ≤ t.eatenCount := by
      by_contra h0
      push Not at h0
      have he0 : t.eatenCount = 0 := by omega
      have hwd_le := (t.eatenCount_eq_zero_dist_le_stomach hv.2.1 he0).1
      linarith
    rcases exists_split_first_eat_bounded hv.2.1 t ht_max he with
      ⟨sa, sb, tr1, heat, tr2, he1, hee, _, hsa, hsb, hwd_sp, hmax_tr2, _⟩
    have hv_sb : sb.Valid B := heat.valid (tr1.valid hv)
    have htr1_le : tr1.walkDist ≤ a.stomach :=
      (tr1.eatenCount_eq_zero_dist_le_stomach hv.2.1 he1).1
    have hheat_d : heat.dist = 0 := by cases heat <;> simp at hee ⊢
    rcases exists_split_walkDist_le_first_eat_bounded hv_sb tr2 hmax_tr2 (by linarith)
        (by linarith) le_rfl with
      ⟨sz₀, t₂a, t₂b, hwd2a, hwd2b, hst_z0, _, hmax2b, _⟩
    refine ⟨sz₀, tr1.append (.cons heat t₂a), t₂b, by linarith, ?_, hmax2b, ?_⟩
    · rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_d, zero_add, hwd2a]
      linarith
    · rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_d, zero_add, hwd2a, hwd2b]
      linarith

private lemma exists_next_unit_stomach_mile {B : ℕ} {M : ℝ} {a b : CamelState}
    (hv : a.Valid B) (t : CamelTrace B a b) (ht_max : t.maxPos ≤ M)
    (ha1 : a.stomach = 1) (ht_wd : 1 < t.walkDist) :
    ∃ (a' : CamelState) (t₁ : CamelTrace B a a') (t₂ : CamelTrace B a' b),
      a'.stomach = 1 ∧ t₁.walkDist = 1 ∧ t₂.maxPos ≤ M ∧
      t₂.eatenCount < t.eatenCount := by
  have he : 1 ≤ t.eatenCount := by
    by_contra h0
    push Not at h0
    have he0 : t.eatenCount = 0 := by omega
    have hwd_le := (t.eatenCount_eq_zero_dist_le_stomach hv.2.1 he0).1
    linarith
  rcases exists_split_first_eat_bounded hv.2.1 t ht_max he with
    ⟨sa, sb, tr1, heat, tr2, he1, hee, _, hsa, hsb, hwd_sp, hmax_tr2, he_tr2⟩
  have hv_sb : sb.Valid B := heat.valid (tr1.valid hv)
  have htr1_le : tr1.walkDist ≤ a.stomach :=
    (tr1.eatenCount_eq_zero_dist_le_stomach hv.2.1 he1).1
  have hheat_d : heat.dist = 0 := by cases heat <;> simp at hee ⊢
  rcases exists_split_walkDist_le_first_eat_bounded hv_sb tr2 hmax_tr2 (by linarith)
      (by linarith) le_rfl with
    ⟨a', t₂a, t₂b, hwd2a, _, hst_a', _, hmax2b, he2b⟩
  refine ⟨a', tr1.append (.cons heat t₂a), t₂b, by linarith, ?_, hmax2b, by omega⟩
  rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_d, zero_add, hwd2a]
  linarith

/-- Along a return trace from a global maximum `sc.pos > B / 2 + 1` to `0`, locate a
unit-stomach checkpoint `sz` with `sc.pos - sz.pos ∈ [B / 2 - 1 / 2, B / 2 + 1 / 2]` such that
every state along `t_cz : sc → sz` remains at position `≥ sz.pos - 1` and satisfies
`(sc.pos - q.pos) + (sc.pos - sz.pos) ≤ B + 1`. -/
lemma exists_return_checkpoint_near_half {B : ℕ} (hB : 0 < B) {sc s : CamelState}
    (hv_sc : sc.Valid B) (t_ret : CamelTrace B sc s) (hs_pos : s.pos = 0)
    (hT_gt : (B : ℝ) / 2 + 1 < sc.pos) (ht_max : t_ret.maxPos ≤ sc.pos) :
    ∃ (sz : CamelState) (t_cz : CamelTrace B sc sz) (_t_zs : CamelTrace B sz s),
      sz.stomach = 1 ∧
      sc.pos - ((B : ℝ) / 2 + 1 / 2) ≤ sz.pos ∧
      sz.pos ≤ sc.pos - ((B : ℝ) / 2 - 1 / 2) ∧
      TraceAll (fun q ↦ sz.pos - 1 ≤ q.pos) t_cz ∧
      TraceAll (fun q ↦ (sc.pos - q.pos) + (sc.pos - sz.pos) ≤ (B : ℝ) + 1) t_cz := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  let S : ℝ := sc.pos - ((B : ℝ) / 2 - 1 / 2)
  have hS_gt1 : 1 < S := by simp only [S]; linarith
  have hS_le_T : S ≤ sc.pos := by simp only [S]; linarith
  have hret_wd : 1 < t_ret.walkDist := by
    have h1 := t_ret.end_sub_start_le_walkDist
    rw [hs_pos, zero_sub, abs_neg] at h1
    have h2 : sc.pos ≤ t_ret.walkDist := le_trans (le_abs_self _) h1
    linarith
  rcases exists_first_unit_stomach_ret hv_sc t_ret ht_max hret_wd with
    ⟨sz₀, t_c0, t_0s, hsz0_st, hc0_wd, h0s_max, _⟩
  have hstep : ∀ (k : ℕ) (a : CamelState) (t_ca : CamelTrace B sc a) (t_as : CamelTrace B a s),
      t_as.eatenCount ≤ k → a.stomach = 1 → t_as.maxPos ≤ sc.pos →
      (a.pos ≤ S → sc.pos - ((B : ℝ) / 2 + 1 / 2) ≤ a.pos ∧
        TraceAll (fun q ↦ a.pos - 1 ≤ q.pos) t_ca ∧
        TraceAll (fun q ↦ (sc.pos - q.pos) + (sc.pos - a.pos) ≤ (B : ℝ) + 1) t_ca) →
      (S < a.pos → TraceAll (fun q ↦ S - 1 / 2 < q.pos) t_ca) →
      ∃ (sz : CamelState) (t_cz : CamelTrace B sc sz) (_t_zs : CamelTrace B sz s),
        sz.stomach = 1 ∧
        sc.pos - ((B : ℝ) / 2 + 1 / 2) ≤ sz.pos ∧ sz.pos ≤ S ∧
        TraceAll (fun q ↦ sz.pos - 1 ≤ q.pos) t_cz ∧
        TraceAll (fun q ↦ (sc.pos - q.pos) + (sc.pos - sz.pos) ≤ (B : ℝ) + 1) t_cz := by
    intro k
    induction k with
    | zero =>
      intro a t_ca t_as he0 ha1 has_max hle_br _
      have ha_le : a.pos ≤ S := by
        by_contra hgt
        push Not at hgt
        have he_eq : t_as.eatenCount = 0 := Nat.eq_zero_of_le_zero he0
        have hv_a := t_ca.valid hv_sc
        have hwd_le := (t_as.eatenCount_eq_zero_dist_le_stomach hv_a.2.1 he_eq).1
        have h1 := t_as.end_sub_start_le_walkDist
        rw [hs_pos, zero_sub, abs_neg] at h1
        have : a.pos ≤ t_as.walkDist := le_trans (le_abs_self _) h1
        linarith
      rcases hle_br ha_le with ⟨hlow, hall1, hall2⟩
      exact ⟨a, t_ca, t_as, ha1, hlow, ha_le, hall1, hall2⟩
    | succ k ih =>
      intro a t_ca t_as he_le ha1 has_max hle_br hgt_br
      by_cases ha_le : a.pos ≤ S
      · rcases hle_br ha_le with ⟨hlow, hall1, hall2⟩
        exact ⟨a, t_ca, t_as, ha1, hlow, ha_le, hall1, hall2⟩
      · push Not at ha_le
        have hmid : TraceAll (fun q ↦ S - 1 / 2 < q.pos) t_ca := hgt_br ha_le
        have has_wd : 1 < t_as.walkDist := by
          have h1 := t_as.end_sub_start_le_walkDist
          rw [hs_pos, zero_sub, abs_neg] at h1
          have : a.pos ≤ t_as.walkDist := le_trans (le_abs_self _) h1
          linarith
        have hv_a := t_ca.valid hv_sc
        rcases exists_next_unit_stomach_mile hv_a t_as has_max ha1 has_wd with
          ⟨a', t_1, t_2, ha'1, ht1_wd, ht2_max, he_lt⟩
        have ha'_low : sc.pos - ((B : ℝ) / 2 + 1 / 2) ≤ a'.pos := by
          have h1 := t_1.end_sub_start_le_walkDist
          have h2 : a.pos - a'.pos ≤ t_1.walkDist := by
            have : a.pos - a'.pos ≤ |a'.pos - a.pos| := by
              rw [abs_sub_comm]; exact le_abs_self _
            exact le_trans this h1
          simp only [S] at ha_le
          linarith
        apply ih a' (t_ca.append t_1) t_2 (by omega) ha'1 ht2_max
        · intro ha'_le
          refine ⟨ha'_low, ?_, ?_⟩
          · refine TraceAll.append ?_ ?_
            · exact TraceAll.mono (fun q hq ↦ by linarith) hmid
            · exact t_1.traceAll_of_end_walkDist_le (by linarith)
          · refine TraceAll.append ?_ ?_
            · refine TraceAll.mono (fun q hq ↦ ?_) hmid
              simp only [S] at hq
              linarith
            · apply t_1.traceAll_of_splits
              intro q ta tb hwd_ab
              have hda := ta.end_sub_start_le_walkDist
              have hqa : a.pos - q.pos ≤ ta.walkDist := by
                have : a.pos - q.pos ≤ |q.pos - a.pos| := by
                  rw [abs_sub_comm]; exact le_abs_self _
                exact le_trans this hda
              have hqb : ta.walkDist ≤ 1 := by linarith [tb.walkDist_nonneg]
              simp only [S] at ha_le
              linarith
        · intro ha'_gt
          exact TraceAll.append hmid
            (t_1.traceAll_midpoint_gt (le_of_lt ha_le) ha'_gt (le_of_eq ht1_wd))
  apply hstep t_0s.eatenCount sz₀ t_c0 t_0s le_rfl hsz0_st h0s_max
  · intro hsz0_le
    have hsz0_T : sz₀.pos ≤ sc.pos := le_trans t_0s.left_le_maxPos h0s_max
    refine ⟨?_, ?_, ?_⟩
    · have h1 := t_c0.end_sub_start_le_walkDist
      have h2 : sc.pos - sz₀.pos ≤ t_c0.walkDist := by
        have : sc.pos - sz₀.pos ≤ |sz₀.pos - sc.pos| := by
          rw [abs_sub_comm]; exact le_abs_self _
        exact le_trans this h1
      linarith
    · apply t_c0.traceAll_of_splits
      intro q ta tb hwd_ab
      have hda := ta.end_sub_start_le_walkDist
      have hqa : sc.pos - q.pos ≤ ta.walkDist := by
        have : sc.pos - q.pos ≤ |q.pos - sc.pos| := by
          rw [abs_sub_comm]; exact le_abs_self _
        exact le_trans this hda
      linarith [tb.walkDist_nonneg]
    · apply t_c0.traceAll_of_splits
      intro q ta tb hwd_ab
      have hda := ta.end_sub_start_le_walkDist
      have hqa : sc.pos - q.pos ≤ ta.walkDist := by
        have : sc.pos - q.pos ≤ |q.pos - sc.pos| := by
          rw [abs_sub_comm]; exact le_abs_self _
        exact le_trans this hda
      have h1 := t_c0.end_sub_start_le_walkDist
      have h2 : sc.pos - sz₀.pos ≤ t_c0.walkDist := by
        have : sc.pos - sz₀.pos ≤ |sz₀.pos - sc.pos| := by
          rw [abs_sub_comm]; exact le_abs_self _
        exact le_trans this h1
      linarith [tb.walkDist_nonneg]
  · intro hsz0_gt
    exact t_c0.traceAll_midpoint_gt hS_le_T hsz0_gt hc0_wd

end Papers.arxiv_2404_02828
