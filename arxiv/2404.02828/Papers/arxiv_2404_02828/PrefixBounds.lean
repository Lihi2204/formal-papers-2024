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

public import Papers.arxiv_2404_02828.TraceBounds

/-!
# Trace-Prefix, Truncation, and Banana-Counting Infrastructure

This module develops trace-splitting, trace-prefix dichotomy, spatial truncation, and
return-trip banana-counting lemmas for `CamelTrace`, supporting the upper bound proofs in
Section 2 of Michiel de Bondt, *"A camel with a less strict diet"*.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Multiset of all bananas carried or stocked -/

/-- The multiset of positions of all bananas currently on the camel's back or in desert stocks. -/
@[expose] noncomputable def CamelState.allBananas (s : CamelState) : ℝ →₀ ℕ :=
  Finsupp.single s.pos s.back + s.stocks

lemma CamelState.allBananas_def (s : CamelState) :
    s.allBananas = Finsupp.single s.pos s.back + s.stocks :=
  rfl

lemma CamelState.statePotential_eq_allBananas (B : ℕ) (s : CamelState) :
    statePotential B s =
      s.allBananas.sum (fun x k ↦ (k : ℝ) * potential B x) -
        ((B : ℝ) / 2) * potential B s.pos := by
  simp only [statePotential_def, CamelState.allBananas]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  ring

lemma CamelState.statePotential_ge_of_sub_allBananas {B : ℕ} (hB : 0 < B)
    {s : CamelState} {e : ℝ →₀ ℕ} (he : e ≤ s.allBananas) :
    e.sum (fun x k ↦ (k : ℝ) * potential B x) - ((B : ℝ) / 2) * potential B s.pos ≤
      statePotential B s := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [CamelState.statePotential_eq_allBananas]
  have hsplit : s.allBananas = e + (s.allBananas - e) := (add_tsub_cancel_of_le he).symm
  rw [hsplit, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
  have hnonneg : 0 ≤ (s.allBananas - e).sum (fun x k ↦ (k : ℝ) * potential B x) := by
    apply Finsupp.sum_nonneg
    intro x _
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (potential_pos hB_pos x))
  linarith

lemma CamelState.allBananas_truncateState (u : ℝ) (s : CamelState) :
    (truncateState u s).allBananas = s.allBananas.mapDomain (fun v ↦ min v u) := by
  simp only [CamelState.allBananas, truncateState_back, truncateState_pos, truncateState_stocks,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-! ### Distance, splitting, and checkpoint lemmas along a trace -/

lemma CamelTrace.maxPos_sub_start_le_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    t.maxPos - s₁.pos ≤ t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.maxPos_nil, CamelTrace.walkDist_nil]
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.maxPos_cons, CamelTrace.walkDist_cons]
    cases h with
    | walk x' _ _ =>
      simp only [CamelStep.dist_walk]
      have h1 : s₁'.pos - s₁'.pos ≤ |x' - s₁'.pos| + tr.walkDist := by
        linarith [tr.walkDist_nonneg, abs_nonneg (x' - s₁'.pos)]
      have h2 : tr.maxPos - s₁'.pos ≤ |x' - s₁'.pos| + tr.walkDist := by
        have hstep : x' - s₁'.pos ≤ |x' - s₁'.pos| := le_abs_self _
        linarith
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    | _ =>
      have h1 : s₁'.pos - s₁'.pos ≤ 0 + tr.walkDist := by linarith [tr.walkDist_nonneg]
      have h2 : tr.maxPos - s₁'.pos ≤ 0 + tr.walkDist := by simpa using ih
      simp only [CamelStep.dist_drop, CamelStep.dist_pickUp, CamelStep.dist_eatFromBack,
        CamelStep.dist_eatFromStock]
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

lemma CamelTrace.end_sub_start_le_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    |s₂.pos - s₁.pos| ≤ t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.walkDist_nil]
  | @cons s₁' _ s₃' h tr ih =>
    simp only [CamelTrace.walkDist_cons]
    cases h with
    | walk x' _ _ =>
      simp only [CamelStep.dist_walk]
      dsimp at ih
      calc |s₃'.pos - s₁'.pos| = |(s₃'.pos - x') + (x' - s₁'.pos)| := by ring_nf
        _ ≤ |s₃'.pos - x'| + |x' - s₁'.pos| := abs_add_le _ _
        _ ≤ tr.walkDist + |x' - s₁'.pos| := add_le_add ih le_rfl
        _ = |x' - s₁'.pos| + tr.walkDist := add_comm _ _
    | _ => simpa using ih

lemma CamelTrace.exists_split_maxPos {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos = t.maxPos ∧ t.walkDist = t₁.walkDist + t₂.walkDist := by
  induction t with
  | nil a =>
    exact ⟨a, .nil a, .nil a, (CamelTrace.maxPos_nil a).symm,
      by simp [CamelTrace.walkDist_nil]⟩
  | @cons s₁' _ _ h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, hwd⟩
    simp only [CamelTrace.maxPos_cons, CamelTrace.walkDist_cons]
    rcases le_total tr.maxPos s₁'.pos with hle | hge
    · rw [max_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl,
        by simp [CamelTrace.walkDist_nil, CamelTrace.walkDist_cons]⟩
    · rw [max_eq_right hge]
      refine ⟨sm, .cons h t₁, t₂, hsm, ?_⟩
      simp only [CamelTrace.walkDist_cons, hwd]
      ring

lemma CamelTrace.exists_split_last_eat {B : ℕ} {s₁ s₂ : CamelState}
    (hs₁ : 0 ≤ s₁.stomach) (t : CamelTrace B s₁ s₂) (he : 1 ≤ t.eatenCount) :
    ∃ (sp : CamelState) (t₁ : CamelTrace B s₁ sp) (t₂ : CamelTrace B sp s₂),
      1 ≤ sp.stomach ∧ t₂.eatenCount = 0 ∧ t.walkDist = t₁.walkDist + t₂.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons s₁' _ _ h tr ih =>
    cases h with
    | drop k hk =>
      rcases ih hs₁ (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sp, t₁, t₂, hsp, he2, hwd⟩
      refine ⟨sp, .cons (.drop s₁' k hk) t₁, t₂, hsp, he2, ?_⟩
      simp only [CamelTrace.walkDist_cons, CamelStep.dist_drop, zero_add, hwd]
    | pickUp k hk hs =>
      rcases ih hs₁ (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sp, t₁, t₂, hsp, he2, hwd⟩
      refine ⟨sp, .cons (.pickUp s₁' k hk hs) t₁, t₂, hsp, he2, ?_⟩
      simp only [CamelTrace.walkDist_cons, CamelStep.dist_pickUp, zero_add, hwd]
    | eatFromBack hst hb =>
      by_cases htr : 1 ≤ tr.eatenCount
      · rcases ih (by dsimp; linarith) htr with ⟨sp, t₁, t₂, hsp, he2, hwd⟩
        refine ⟨sp, .cons (.eatFromBack s₁' hst hb) t₁, t₂, hsp, he2, ?_⟩
        simp only [CamelTrace.walkDist_cons, CamelStep.dist_eatFromBack, zero_add, hwd]
      · have he_tr : tr.eatenCount = 0 := by omega
        exact ⟨_, .cons (.eatFromBack s₁' hst hb) (.nil _), tr, by dsimp; linarith, he_tr,
          by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil]⟩
    | eatFromStock hst hs =>
      by_cases htr : 1 ≤ tr.eatenCount
      · rcases ih (by dsimp; linarith) htr with ⟨sp, t₁, t₂, hsp, he2, hwd⟩
        refine ⟨sp, .cons (.eatFromStock s₁' hst hs) t₁, t₂, hsp, he2, ?_⟩
        simp only [CamelTrace.walkDist_cons, CamelStep.dist_eatFromStock, zero_add, hwd]
      · have he_tr : tr.eatenCount = 0 := by omega
        exact ⟨_, .cons (.eatFromStock s₁' hst hs) (.nil _), tr, by dsimp; linarith, he_tr,
          by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil]⟩
    | walk x' hx' hd =>
      rcases ih (by dsimp; exact sub_nonneg.mpr hd)
          (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sp, t₁, t₂, hsp, he2, hwd⟩
      refine ⟨sp, .cons (.walk s₁' x' hx' hd) t₁, t₂, hsp, he2, ?_⟩
      simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk, hwd]; ring

lemma CamelTrace.eatenCount_eq_zero_dist_le_stomach {B : ℕ} {s₁ s₂ : CamelState}
    (hs₁ : 0 ≤ s₁.stomach) (t : CamelTrace B s₁ s₂) (he : t.eatenCount = 0) :
    t.walkDist ≤ s₁.stomach ∧ s₂.stomach = s₁.stomach - t.walkDist := by
  induction t with
  | nil _ => exact ⟨by simp [CamelTrace.walkDist_nil, hs₁], by simp [CamelTrace.walkDist_nil]⟩
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.eatenCount_cons, Nat.add_eq_zero_iff] at he
    simp only [CamelTrace.walkDist_cons]
    cases h with
    | drop _ _ =>
      rcases ih hs₁ he.2 with ⟨hd, hst⟩
      exact ⟨by simpa using hd, by simpa using hst⟩
    | pickUp _ _ _ =>
      rcases ih hs₁ he.2 with ⟨hd, hst⟩
      exact ⟨by simpa using hd, by simpa using hst⟩
    | eatFromBack _ _ => simp at he
    | eatFromStock _ _ => simp at he
    | walk x' _ hd_step =>
      rcases ih (by dsimp; exact sub_nonneg.mpr hd_step) he.2 with ⟨hd, hst⟩
      simp only [CamelStep.dist_walk] at hd hst ⊢
      exact ⟨by linarith, by linarith⟩

lemma CamelTrace.totalBananas_sub_eatenCount {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    s₂.totalBananas + t.eatenCount = s₁.totalBananas := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount_nil]
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.eatenCount_cons]
    cases h with
    | drop k hk =>
      have hsum : (s₁'.stocks + Finsupp.single s₁'.pos k).sum (fun _ n ↦ n) =
          s₁'.stocks.sum (fun _ n ↦ n) + k := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def, hsum] at ih
      simp only [CamelStep.eaten_drop, CamelState.totalBananas_def, CamelState.totalStocks_def]
      omega
    | pickUp k hk hs' =>
      have hsplit : s₁'.stocks =
          (s₁'.stocks - Finsupp.single s₁'.pos k) + Finsupp.single s₁'.pos k := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁'.pos
        · subst hx; simp [Nat.sub_add_cancel hs']
        · simp [hx]
      have hsum : s₁'.stocks.sum (fun _ n ↦ n) =
          (s₁'.stocks - Finsupp.single s₁'.pos k).sum (fun _ n ↦ n) + k := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def] at ih ⊢
      simp only [CamelStep.eaten_pickUp]
      omega
    | eatFromBack _ _ =>
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def] at ih ⊢
      simp only [CamelStep.eaten_eatFromBack]
      omega
    | eatFromStock _ hs' =>
      have hsplit : s₁'.stocks =
          (s₁'.stocks - Finsupp.single s₁'.pos 1) + Finsupp.single s₁'.pos 1 := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁'.pos
        · subst hx; simp [Nat.sub_add_cancel hs']
        · simp [hx]
      have hsum : s₁'.stocks.sum (fun _ n ↦ n) =
          (s₁'.stocks - Finsupp.single s₁'.pos 1).sum (fun _ n ↦ n) + 1 := by
        conv_lhs => rw [hsplit]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def] at ih ⊢
      simp only [CamelStep.eaten_eatFromStock]
      omega
    | walk _ _ _ =>
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def] at ih ⊢
      simp only [CamelStep.eaten_walk]
      omega

lemma exists_split_walkDist_maxPos {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B)
    (t : CamelTrace B s₁ s₂) {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t.walkDist) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist = d ∧ t₂.walkDist = t.walkDist - d ∧ t.maxPos ≤ max t₁.maxPos t₂.maxPos := by
  induction t generalizing d with
  | nil a =>
    simp only [CamelTrace.walkDist_nil] at hdt
    have hd : d = 0 := le_antisymm hdt hd0
    subst hd
    exact ⟨a, .nil a, .nil a, rfl, by simp [CamelTrace.walkDist_nil],
      by simp [CamelTrace.maxPos_nil]⟩
  | @cons s₁' _ _ h tr ih =>
    by_cases hd0_eq : d = 0
    · subst hd0_eq
      refine ⟨s₁', .nil s₁', .cons h tr, rfl, by simp [CamelTrace.walkDist_cons], ?_⟩
      simp only [CamelTrace.maxPos_nil, CamelTrace.maxPos_cons]
      exact le_max_right _ _
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0_eq)
      simp only [CamelTrace.walkDist_cons] at hdt ⊢
      rcases le_or_gt d h.dist with hle | hgt
      · cases h with
        | drop k hk => simp only [CamelStep.dist_drop] at hle; linarith
        | pickUp k hk hs => simp only [CamelStep.dist_pickUp] at hle; linarith
        | eatFromBack hst hb => simp only [CamelStep.dist_eatFromBack] at hle; linarith
        | eatFromStock hst hs => simp only [CamelStep.dist_eatFromStock] at hle; linarith
        | walk x' hx' hd_step =>
          simp only [CamelStep.dist_walk] at hle
          let L : ℝ := |x' - s₁'.pos|
          have hL_pos : 0 < L := lt_of_lt_of_le hd_pos hle
          have hL : L ≠ 0 := ne_of_gt hL_pos
          let θ : ℝ := d / L
          have hθ0 : 0 ≤ θ := div_nonneg hd0 (le_of_lt hL_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hL_pos).mpr hle
          let xm : ℝ := s₁'.pos + θ * (x' - s₁'.pos)
          have hxm_nonneg : 0 ≤ xm := by
            have h1 : xm = (1 - θ) * s₁'.pos + θ * x' := by simp only [xm]; ring
            rw [h1]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hv.1) (mul_nonneg hθ0 hx')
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
            .cons (hfin ▸ .walk sm x' hx' hd2) tr, ?_, ?_, ?_⟩
          · rw [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil, CamelStep.dist_walk,
              habs1, add_zero]
          · rw [CamelTrace.walkDist_cons, hwalk_eq]
            simp only [CamelStep.dist_walk]
            dsimp only [L] at habs2
            linarith
          · simp only [CamelTrace.maxPos_cons]
            have h1 : s₁'.pos ≤ max (max s₁'.pos xm) (max xm tr.maxPos) :=
              le_trans (le_max_left _ _) (le_max_left _ _)
            have h2 : tr.maxPos ≤ max (max s₁'.pos xm) (max xm tr.maxPos) :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            exact max_le h1 h2
      · have hv2 := h.valid hv
        rcases ih hv2 (sub_nonneg.mpr (le_of_lt hgt)) (by linarith) with
          ⟨sm, t₁, t₂, hd1, hd2, hm⟩
        refine ⟨sm, .cons h t₁, t₂, ?_, ?_, ?_⟩
        · simp only [CamelTrace.walkDist_cons]; linarith
        · linarith
        · simp only [CamelTrace.maxPos_cons]
          have h1 : s₁'.pos ≤ max (max s₁'.pos t₁.maxPos) t₂.maxPos :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have h2 : tr.maxPos ≤ max (max s₁'.pos t₁.maxPos) t₂.maxPos :=
            le_trans hm (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
          exact max_le h1 h2

private lemma exists_split_walkDist_le_first_eat_maxPos {B : ℕ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t.walkDist)
    (hds : d ≤ s₁.stomach - 1) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist = d ∧ t₂.walkDist = t.walkDist - d ∧ sm.stomach = s₁.stomach - d ∧
      t.maxPos ≤ max t₁.maxPos t₂.maxPos := by
  induction t generalizing d with
  | nil a =>
    simp only [CamelTrace.walkDist_nil] at hdt
    have hd : d = 0 := le_antisymm hdt hd0
    subst hd
    exact ⟨a, .nil a, .nil a, rfl, by simp [CamelTrace.walkDist_nil], by ring,
      by simp [CamelTrace.maxPos_nil]⟩
  | @cons s₁' _ _ h tr ih =>
    by_cases hd0_eq : d = 0
    · subst hd0_eq
      refine ⟨s₁', .nil s₁', .cons h tr, rfl, by simp [CamelTrace.walkDist_cons], by ring, ?_⟩
      simp only [CamelTrace.maxPos_nil, CamelTrace.maxPos_cons]
      exact le_max_right _ _
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0_eq)
      simp only [CamelTrace.walkDist_cons] at hdt ⊢
      cases h with
      | drop k hk =>
        rcases ih (CamelStep.drop s₁' k hk |>.valid hv) hd0 (by simpa using hdt) hds with
          ⟨sm, t₁, t₂, hd1, hd2, hsm, hm⟩
        refine ⟨sm, .cons (.drop s₁' k hk) t₁, t₂, by simp [hd1], by simpa using hd2, hsm, ?_⟩
        simp only [CamelTrace.maxPos_cons]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hm (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
      | pickUp k hk hs =>
        rcases ih (CamelStep.pickUp s₁' k hk hs |>.valid hv) hd0 (by simpa using hdt) hds with
          ⟨sm, t₁, t₂, hd1, hd2, hsm, hm⟩
        refine ⟨sm, .cons (.pickUp s₁' k hk hs) t₁, t₂, by simp [hd1], by simpa using hd2, hsm, ?_⟩
        simp only [CamelTrace.maxPos_cons]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hm (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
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
          have hxm_nonneg : 0 ≤ xm := by
            have h1 : xm = (1 - θ) * s₁'.pos + θ * x' := by simp only [xm]; ring
            rw [h1]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hv.1) (mul_nonneg hθ0 hx')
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
            .cons (hfin ▸ .walk sm x' hx' hd2) tr, ?_, ?_, ?_, ?_⟩
          · rw [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil, CamelStep.dist_walk,
              habs1, add_zero]
          · rw [CamelTrace.walkDist_cons]
            linear_combination hwalk_eq + habs2
          · dsimp [sm]; linarith
          · simp only [CamelTrace.maxPos_cons]
            have h1 : s₁'.pos ≤ max (max s₁'.pos xm) (max xm tr.maxPos) :=
              le_trans (le_max_left _ _) (le_max_left _ _)
            have h2 : tr.maxPos ≤ max (max s₁'.pos xm) (max xm tr.maxPos) :=
              le_trans (le_max_right _ _) (le_max_right _ _)
            exact max_le h1 h2
        · have hv2 := (CamelStep.walk s₁' x' hx' hd_step).valid hv
          rcases ih hv2 (sub_nonneg.mpr (le_of_lt hgt)) (by linarith) (by dsimp; linarith) with
            ⟨sm, t₁, t₂, hd1, hd2, hsm, hm⟩
          refine ⟨sm, .cons (.walk s₁' x' hx' hd_step) t₁, t₂, ?_, ?_, ?_, ?_⟩
          · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk]; linarith
          · linarith
          · dsimp at hsm; linarith
          · simp only [CamelTrace.maxPos_cons]
            exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans hm (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                (le_max_right _ _)))

lemma exists_split_walkDist_le_first_eat {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B)
    (t : CamelTrace B s₁ s₂) {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t.walkDist)
    (hds : d ≤ s₁.stomach - 1) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist = d ∧ t₂.walkDist = t.walkDist - d ∧ sm.stomach = s₁.stomach - d :=
  let ⟨sm, t₁, t₂, h1, h2, h3, _⟩ := exists_split_walkDist_le_first_eat_maxPos hv t hd0 hdt hds
  ⟨sm, t₁, t₂, h1, h2, h3⟩

private lemma exists_split_first_eat_full {B : ℕ} {a b : CamelState}
    (hs_nonneg : 0 ≤ a.stomach) (t0 : CamelTrace B a b) (he : 1 ≤ t0.eatenCount) :
    ∃ (sa sb : CamelState) (tr1 : CamelTrace B a sa)
      (heat : CamelStep B sa sb) (tr2 : CamelTrace B sb b),
      tr1.eatenCount = 0 ∧ heat.eaten = 1 ∧ sb.pos = sa.pos ∧
      sa.stomach = a.stomach - tr1.walkDist ∧ sb.stomach = sa.stomach + 1 ∧
      tr1.walkDist ≤ a.stomach ∧ t0.walkDist = tr1.walkDist + tr2.walkDist ∧
      t0.maxPos ≤ max tr1.maxPos tr2.maxPos := by
  induction t0 with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons a' b' c' hs tr' ihr =>
    cases hs with
    | drop j hj =>
      rcases ihr hs_nonneg (by simpa using he) with
        ⟨sa, sb, tr1, heat, tr2, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨sa, sb, .cons (.drop a' j hj) tr1, heat, tr2,
        by simpa using h1, h2, h3, by simpa using h4, h5, by simpa using h6,
        by simpa using h7, ?_⟩
      simp only [CamelTrace.maxPos_cons]
      exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans h8 (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    | pickUp j hj hs' =>
      rcases ihr hs_nonneg (by simpa using he) with
        ⟨sa, sb, tr1, heat, tr2, h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨sa, sb, .cons (.pickUp a' j hj hs') tr1, heat, tr2,
        by simpa using h1, h2, h3, by simpa using h4, h5, by simpa using h6,
        by simpa using h7, ?_⟩
      simp only [CamelTrace.maxPos_cons]
      exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans h8 (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    | eatFromBack hst hb =>
      refine ⟨a', _, .nil a', .eatFromBack a' hst hb, tr', rfl, rfl, rfl,
        by simp [CamelTrace.walkDist_nil], rfl,
        by simp [CamelTrace.walkDist_nil, hs_nonneg],
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil], ?_⟩
      simp only [CamelTrace.maxPos_cons, CamelTrace.maxPos_nil]
      exact le_rfl
    | eatFromStock hst hs' =>
      refine ⟨a', _, .nil a', .eatFromStock a' hst hs', tr', rfl, rfl, rfl,
        by simp [CamelTrace.walkDist_nil], rfl,
        by simp [CamelTrace.walkDist_nil, hs_nonneg],
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil], ?_⟩
      simp only [CamelTrace.maxPos_cons, CamelTrace.maxPos_nil]
      exact le_rfl
    | walk x' hx' hd =>
      rcases ihr (by dsimp; exact sub_nonneg.mpr hd) (by simpa using he) with
        ⟨sa, sb, tr1, heat, tr2, h1, h2, h3, h4, h5, h6, h7, h8⟩
      dsimp at h4 h6
      refine ⟨sa, sb, .cons (.walk a' x' hx' hd) tr1, heat, tr2,
        by simpa using h1, h2, h3, ?_, h5, ?_, ?_, ?_⟩
      · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk]; linarith
      · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk]; linarith
      · simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk, h7]; ring
      · simp only [CamelTrace.maxPos_cons]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans h8 (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))

lemma exists_split_first_eat_of_stomach_lt_one {B : ℕ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) (_hst : s₁.stomach < 1) (he : 1 ≤ t.eatenCount)
    (hle : s₁.stomach ≤ t.walkDist) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist ≤ s₁.stomach ∧ sm.stomach = 1 ∧
      t.walkDist = t₁.walkDist + t₂.walkDist ∧ t.maxPos ≤ max t₁.maxPos t₂.maxPos := by
  rcases exists_split_first_eat_full hv.2.1 t he with
    ⟨sa, sb, tr1, heat, tr2, _, h_eat, hsb_pos, hsa_st, hsb_st, htr1_wd, hwd, hmax⟩
  have hv_sa := tr1.valid hv
  have hv_sb := heat.valid hv_sa
  let d : ℝ := sb.stomach - 1
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hdt : d ≤ tr2.walkDist := by simp only [d]; linarith
  rcases exists_split_walkDist_le_first_eat_maxPos hv_sb tr2 hd0 hdt le_rfl with
    ⟨sm, t2a, t2b, ht2a_wd, ht2b_wd, hsm_st, hmax2⟩
  refine ⟨sm, tr1.append (.cons heat t2a), t2b, ?_, ?_, ?_, ?_⟩
  · have hheat_d : heat.dist = 0 := by cases heat <;> simp at h_eat ⊢
    rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_d, zero_add, ht2a_wd]
    simp only [d]; linarith
  · simp only [d] at hsm_st; linarith
  · have hheat_d : heat.dist = 0 := by cases heat <;> simp at h_eat ⊢
    rw [CamelTrace.walkDist_append, CamelTrace.walkDist_cons, hheat_d, zero_add, ht2a_wd, ht2b_wd]
    linarith
  · rw [CamelTrace.maxPos_append, CamelTrace.maxPos_cons]
    have hsa_le : sa.pos ≤ t2a.maxPos := hsb_pos ▸ t2a.left_le_maxPos
    rw [max_eq_right hsa_le]
    exact le_trans hmax (max_le (le_max_of_le_left (le_max_left _ _))
      (le_trans hmax2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))))

/-! ### Trace prefixes, eaten-banana positions, and truncation potential bounds -/

/-- `IsTracePrefix t₁ t` asserts that `t₁` is an initial step-by-step prefix of `t`. -/
inductive IsTracePrefix {B : ℕ} : {a b c : CamelState} →
    CamelTrace B a b → CamelTrace B a c → Prop where
  | nil {a c : CamelState} (t : CamelTrace B a c) : IsTracePrefix (.nil a) t
  | cons {a b c d : CamelState} (h : CamelStep B a b) {t₁ : CamelTrace B b c}
      {t₂ : CamelTrace B b d} : IsTracePrefix t₁ t₂ → IsTracePrefix (.cons h t₁) (.cons h t₂)

lemma IsTracePrefix.append_left {B : ℕ} {a b c : CamelState}
    (t₁ : CamelTrace B a b) (t₂ : CamelTrace B b c) :
    IsTracePrefix t₁ (t₁.append t₂) := by
  induction t₁ with
  | nil _ => simp only [CamelTrace.append_nil]; exact .nil t₂
  | cons h t₁ ih => simp only [CamelTrace.append_cons]; exact .cons h (ih t₂)

lemma IsTracePrefix.dichotomy {B : ℕ} {a b₁ b₂ c : CamelState}
    {t₁ : CamelTrace B a b₁} {t₂ : CamelTrace B a b₂} {t : CamelTrace B a c}
    (h₁ : IsTracePrefix t₁ t) (h₂ : IsTracePrefix t₂ t) :
    (∃ (t₁₂ : CamelTrace B b₁ b₂), t₂.walkDist = t₁.walkDist + t₁₂.walkDist) ∨
    (∃ (t₂₁ : CamelTrace B b₂ b₁), t₁.walkDist = t₂.walkDist + t₂₁.walkDist) := by
  induction h₁ generalizing b₂ with
  | nil _ => exact Or.inl ⟨t₂, by simp [CamelTrace.walkDist_nil]⟩
  | @cons _ b' c' d' h t₁' _ h₁ ih =>
    cases h₂ with
    | nil _ => exact Or.inr ⟨.cons h t₁', by simp [CamelTrace.walkDist_nil]⟩
    | cons _ h₂ =>
      rcases ih h₂ with ⟨t₁₂, hwd⟩ | ⟨t₂₁, hwd⟩
      · exact Or.inl ⟨t₁₂, by simp only [CamelTrace.walkDist_cons, hwd]; ring⟩
      · exact Or.inr ⟨t₂₁, by simp only [CamelTrace.walkDist_cons, hwd]; ring⟩

lemma CamelTrace.exists_eaten_sub_allBananas {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (e : ℝ →₀ ℕ),
      e ≤ s₁.allBananas ∧
      e.sum (fun _ k ↦ k) = t.eatenCount ∧
      ∀ q ∈ e.support, ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
        sm.pos = q ∧ t.walkDist = t₁.walkDist + t₂.walkDist ∧
        t.maxPos ≤ max t₁.maxPos t₂.maxPos ∧ IsTracePrefix t₁ t := by
  induction t with
  | nil a =>
    exact ⟨0, bot_le, by simp [CamelTrace.eatenCount_nil], fun _ h ↦ by simp at h⟩
  | @cons s₁' _ s₃' h tr ih =>
    rcases ih with ⟨e', he'_le, hsum', hvis⟩
    cases h with
    | drop k hk =>
      have hall :
          CamelState.allBananas
            { s₁' with
              back := s₁'.back - k,
              stocks := s₁'.stocks + Finsupp.single s₁'.pos k } = s₁'.allBananas := by
        ext x
        simp only [CamelState.allBananas, Finsupp.coe_add, Pi.add_apply]
        by_cases hx : x = s₁'.pos
        · subst hx; simp; omega
        · simp [hx]
      refine ⟨e', hall ▸ he'_le, by simpa using hsum', fun q hq ↦ ?_⟩
      rcases hvis q hq with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
      refine ⟨sm, .cons (.drop s₁' k hk) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
      · simp only [CamelTrace.walkDist_cons, hwd]; ring
      · simp only [CamelTrace.maxPos_cons]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    | pickUp k hk hs =>
      have hall :
          CamelState.allBananas
            { s₁' with
              back := s₁'.back + k,
              stocks := s₁'.stocks - Finsupp.single s₁'.pos k } = s₁'.allBananas := by
        ext x
        simp only [CamelState.allBananas, Finsupp.coe_add, Finsupp.coe_tsub,
          Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁'.pos
        · subst hx; simp; omega
        · simp [hx]
      refine ⟨e', hall ▸ he'_le, by simpa using hsum', fun q hq ↦ ?_⟩
      rcases hvis q hq with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
      refine ⟨sm, .cons (.pickUp s₁' k hk hs) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
      · simp only [CamelTrace.walkDist_cons, hwd]; ring
      · simp only [CamelTrace.maxPos_cons]
        exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
    | eatFromBack hst hb =>
      refine ⟨Finsupp.single s₁'.pos 1 + e', ?_, ?_, ?_⟩
      · intro x
        have hle := he'_le x
        simp only [CamelState.allBananas, Finsupp.coe_add, Pi.add_apply] at hle ⊢
        by_cases hx : x = s₁'.pos
        · subst hx; simp at hle ⊢; omega
        · simp [hx] at hle ⊢; omega
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          hsum', CamelTrace.eatenCount_cons, CamelStep.eaten_eatFromBack]
      · intro q hq
        rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
        · have hq_eq : q = s₁'.pos := Finset.mem_singleton.mp (Finsupp.support_single_subset hq1)
          refine ⟨s₁', .nil s₁', .cons (.eatFromBack s₁' hst hb) tr, hq_eq.symm,
            by simp [CamelTrace.walkDist_nil], ?_, .nil _⟩
          simp only [CamelTrace.maxPos_nil, CamelTrace.maxPos_cons]
          exact le_max_right _ _
        · rcases hvis q hq2 with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
          refine ⟨sm, .cons (.eatFromBack s₁' hst hb) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
          · simp only [CamelTrace.walkDist_cons, hwd]; ring
          · simp only [CamelTrace.maxPos_cons]
            exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                (le_max_right _ _)))
    | eatFromStock hst hs =>
      refine ⟨Finsupp.single s₁'.pos 1 + e', ?_, ?_, ?_⟩
      · intro x
        have hle := he'_le x
        simp only [CamelState.allBananas, Finsupp.coe_add, Finsupp.coe_tsub,
          Pi.add_apply, Pi.sub_apply] at hle ⊢
        by_cases hx : x = s₁'.pos
        · subst hx; simp at hle ⊢; omega
        · simp [hx] at hle ⊢; omega
      · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          hsum', CamelTrace.eatenCount_cons, CamelStep.eaten_eatFromStock]
      · intro q hq
        rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
        · have hq_eq : q = s₁'.pos := Finset.mem_singleton.mp (Finsupp.support_single_subset hq1)
          refine ⟨s₁', .nil s₁', .cons (.eatFromStock s₁' hst hs) tr, hq_eq.symm,
            by simp [CamelTrace.walkDist_nil], ?_, .nil _⟩
          simp only [CamelTrace.maxPos_nil, CamelTrace.maxPos_cons]
          exact le_max_right _ _
        · rcases hvis q hq2 with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
          refine ⟨sm, .cons (.eatFromStock s₁' hst hs) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
          · simp only [CamelTrace.walkDist_cons, hwd]; ring
          · simp only [CamelTrace.maxPos_cons]
            exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
              (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                (le_max_right _ _)))
    | walk x' hx' hd =>
      by_cases hx_eq : x' = s₁'.pos
      · have hall :
            { s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| }.allBananas =
            s₁'.allBananas := by simp [CamelState.allBananas, hx_eq]
        refine ⟨e', hall ▸ he'_le, by simpa using hsum', fun q hq ↦ ?_⟩
        rcases hvis q hq with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
        refine ⟨sm, .cons (.walk s₁' x' hx' hd) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
        · simp only [CamelTrace.walkDist_cons, hwd]; ring
        · simp only [CamelTrace.maxPos_cons]
          exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
              (le_max_right _ _)))
      · let m : ℕ := e' x' - s₁'.stocks x'
        have hm_le_e : m ≤ e' x' := Nat.sub_le _ _
        have he'_x' : e' x' ≤ s₁'.back + s₁'.stocks x' := by
          have := he'_le x'
          simpa [CamelState.allBananas] using this
        have hm_le_back : m ≤ s₁'.back := by omega
        let e : ℝ →₀ ℕ := (e' - Finsupp.single x' m) + Finsupp.single s₁'.pos m
        refine ⟨e, ?_, ?_, ?_⟩
        · intro q
          have hq_le := he'_le q
          simp only [e, CamelState.allBananas, Finsupp.coe_add, Finsupp.coe_tsub,
            Pi.add_apply, Pi.sub_apply] at hq_le ⊢
          by_cases hq1 : q = s₁'.pos
          · subst hq1
            simp [Ne.symm hx_eq] at hq_le ⊢
            omega
          · by_cases hq2 : q = x'
            · subst hq2
              simp [hq1] at hq_le ⊢
              omega
            · simp [hq1, hq2] at hq_le ⊢
              omega
        · have hsplit_e' : e' = (e' - Finsupp.single x' m) + Finsupp.single x' m := by
            ext q
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            by_cases hq : q = x'
            · subst hq; simp [Nat.sub_add_cancel hm_le_e]
            · simp [hq]
          have hs1 : e'.sum (fun _ k ↦ k) =
              (e' - Finsupp.single x' m).sum (fun _ k ↦ k) + m := by
            conv_lhs => rw [hsplit_e']
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl]
          simp only [e, CamelTrace.eatenCount_cons, CamelStep.eaten_walk]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
          omega
        · intro q hq
          rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
          · have hq_sub : q ∈ e'.support := Finsupp.support_tsub hq1
            rcases hvis q hq_sub with ⟨sm, t₁, t₂, hsm, hwd, hmp, hpfx⟩
            refine ⟨sm, .cons (.walk s₁' x' hx' hd) t₁, t₂, hsm, ?_, ?_, .cons _ hpfx⟩
            · simp only [CamelTrace.walkDist_cons, hwd]; ring
            · simp only [CamelTrace.maxPos_cons]
              exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_trans hmp (max_le (le_trans (le_max_right _ _) (le_max_left _ _))
                  (le_max_right _ _)))
          · have hq_eq : q = s₁'.pos := Finset.mem_singleton.mp (Finsupp.support_single_subset hq2)
            refine ⟨s₁', .nil s₁', .cons (.walk s₁' x' hx' hd) tr, hq_eq.symm,
              by simp [CamelTrace.walkDist_nil], ?_, .nil _⟩
            simp only [CamelTrace.maxPos_nil, CamelTrace.maxPos_cons]
            exact le_max_right _ _

lemma exists_eaten_min_pos {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (he : 1 ≤ t.eatenCount) :
    ∃ (y : ℝ),
      (∀ (u : ℝ), u ≤ y →
        Finsupp.single u t.eatenCount ≤ (truncateState u s₁).allBananas) ∧
      ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
        sm.pos = y ∧ t.walkDist = t₁.walkDist + t₂.walkDist ∧
        t.maxPos ≤ max t₁.maxPos t₂.maxPos ∧ IsTracePrefix t₁ t := by
  rcases t.exists_eaten_sub_allBananas with ⟨e, he_le, hsum, hvis⟩
  have hne : e.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    subst hemp
    simp at hsum
    omega
  let y : ℝ := e.support.min' hne
  refine ⟨y, fun u huy ↦ ?_, hvis y (Finset.min'_mem e.support hne)⟩
  have hmap_le : e.mapDomain (fun v ↦ min v u) ≤ (truncateState u s₁).allBananas := by
    rw [CamelState.allBananas_truncateState]
    have hsp : s₁.allBananas = e + (s₁.allBananas - e) := (add_tsub_cancel_of_le he_le).symm
    conv_rhs => rw [hsp, Finsupp.mapDomain_add]
    exact le_self_add
  have hmap_eq : e.mapDomain (fun v ↦ min v u) = Finsupp.single u t.eatenCount := by
    have hconst : e.mapDomain (fun v ↦ min v u) = e.mapDomain (fun _ ↦ u) := by
      apply Finsupp.mapDomain_congr
      intro q hq
      exact min_eq_right (le_trans huy (Finset.min'_le e.support q hq))
    rw [hconst]
    ext w
    rw [Finsupp.mapDomain_apply]
    by_cases hw : w = u
    · subst hw
      simp only [Finsupp.single_eq_same, ← hsum, Finsupp.sum]
    · simp [hw]
  rwa [hmap_eq] at hmap_le

lemma statePotential_truncate_ge_of_eaten {B : ℕ} (hB : 0 < B) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) {y u : ℝ}
    (h_all : ∀ (w : ℝ), w ≤ y → Finsupp.single w t.eatenCount ≤ (truncateState w s₁).allBananas)
    (huy : u ≤ y) (hux : u ≤ s₁.pos) :
    ((t.eatenCount : ℝ) - (B : ℝ) / 2) * potential B u ≤
      statePotential B (truncateState u s₁) := by
  have h1 := CamelState.statePotential_ge_of_sub_allBananas hB (h_all u huy)
  rw [Finsupp.sum_single_index (by simp), truncateState_pos, min_eq_right hux] at h1
  linarith

/-! ### Return-trip banana level-set counting -/

/-- Number of bananas in `e` located at positions `≥ r`. -/
@[expose] noncomputable def countGe (r : ℝ) (e : ℝ →₀ ℕ) : ℕ :=
  e.sum (fun x m ↦ if r ≤ x then m else 0)

lemma countGe_def (r : ℝ) (e : ℝ →₀ ℕ) :
    countGe r e = e.sum (fun x m ↦ if r ≤ x then m else 0) :=
  rfl

lemma exists_eat_split_of_eatenCount_pos {B : ℕ} {a b : CamelState}
    (ha : 0 ≤ a.stomach) (t0 : CamelTrace B a b) (he : 1 ≤ t0.eatenCount) :
    ∃ (sa sb : CamelState) (tr1 : CamelTrace B a sa)
      (heat : CamelStep B sa sb) (_tr2 : CamelTrace B sb b),
      tr1.eatenCount = 0 ∧ heat.eaten = 1 ∧ sb.pos = sa.pos ∧
      tr1.walkDist ≤ a.stomach ∧ sb.stomach ≤ a.stomach + 1 - tr1.walkDist := by
  rcases exists_split_first_eat_full ha t0 he with
    ⟨sa, sb, tr1, heat, tr2, h1, h2, h3, h4, h5, h6, _, _⟩
  exact ⟨sa, sb, tr1, heat, tr2, h1, h2, h3, h6, by linarith⟩

lemma countGe_monotone_of_eatenCount_eq_zero {B : ℕ} (r : ℝ) {u1 u2 : CamelState}
    (t0 : CamelTrace B u1 u2) (he0 : t0.eatenCount = 0) (hu1 : r + t0.walkDist ≤ u1.pos) :
    countGe r u2.allBananas ≤ countGe r u1.allBananas := by
  induction t0 with
  | nil _ => exact le_rfl
  | @cons v1' s₂' _ hs2 trl ihrl =>
    simp only [CamelTrace.eatenCount_cons, Nat.add_eq_zero_iff] at he0
    simp only [CamelTrace.walkDist_cons] at hu1
    have hstep_pos : r + trl.walkDist ≤ s₂'.pos := by
      cases hs2 with
      | walk x'' _ _ =>
        simp only [CamelStep.dist_walk] at hu1
        have := neg_le_abs (x'' - v1'.pos)
        dsimp; linarith
      | _ =>
        simp only [CamelStep.dist_drop, CamelStep.dist_pickUp, CamelStep.dist_eatFromBack,
          CamelStep.dist_eatFromStock, zero_add] at hu1
        exact hu1
    cases hs2 with
    | drop j hj =>
      have hrec := ihrl he0.2 hstep_pos
      have h1 :
          countGe r (CamelState.allBananas
            { v1' with
              back := v1'.back - j,
              stocks := v1'.stocks + Finsupp.single v1'.pos j }) ≤
          countGe r v1'.allBananas := by
        simp only [countGe, CamelState.allBananas]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        split_ifs <;> omega
      exact le_trans hrec h1
    | pickUp j hj hs'' =>
      have hrec := ihrl he0.2 hstep_pos
      have h1 :
          countGe r (CamelState.allBananas
            { v1' with
              back := v1'.back + j,
              stocks := v1'.stocks - Finsupp.single v1'.pos j }) ≤
          countGe r v1'.allBananas := by
        have hsp : v1'.stocks =
            (v1'.stocks - Finsupp.single v1'.pos j) + Finsupp.single v1'.pos j := by
          ext z; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
          by_cases hz : z = v1'.pos
          · subst hz; simp [Nat.sub_add_cancel hs'']
          · simp [hz]
        simp only [countGe, CamelState.allBananas]
        conv_rhs => rw [hsp]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        split_ifs <;> omega
      exact le_trans hrec h1
    | eatFromBack _ _ => simp at he0
    | eatFromStock _ _ => simp at he0
    | walk x'' _ _ =>
      have hv1_ge : r ≤ v1'.pos := by
        simp only [CamelStep.dist_walk] at hu1
        linarith [abs_nonneg (x'' - v1'.pos), trl.walkDist_nonneg]
      have hx_ge : r ≤ x'' := by linarith [trl.walkDist_nonneg, hstep_pos]
      have hrec := ihrl he0.2 hstep_pos
      have h1 :
          countGe r (CamelState.allBananas
            { v1' with
              pos := x'',
              stomach := v1'.stomach - |x'' - v1'.pos| }) =
          countGe r v1'.allBananas := by
        simp only [countGe, CamelState.allBananas]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp [hv1_ge, hx_ge]
      linarith

lemma countGe_bound_of_reach_zero {B : ℕ} {s : CamelState} (hs_pos : s.pos = 0)
    (i : ℕ) {sq : CamelState} (tr : CamelTrace B sq s)
    (hv_sq : sq.Valid B) (hsq2 : sq.stomach ≤ 2)
    (hpos_gt : (i : ℝ) + max 0 (sq.stomach - 1) < sq.pos) :
    i ≤ countGe (sq.pos - (i : ℝ) - max 0 (sq.stomach - 1)) sq.allBananas := by
  induction i generalizing sq with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let α := max 0 (sq.stomach - 1)
    have hα0 : 0 ≤ α := le_max_left _ _
    have hsq_gt1 : 1 < sq.pos := by
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i)
      linarith
    have he_pos : 1 ≤ tr.eatenCount := by
      by_contra h0
      push Not at h0
      have he0 : tr.eatenCount = 0 := by omega
      have hwd := (tr.eatenCount_eq_zero_dist_le_stomach hv_sq.2.1 he0).1
      have hend := tr.end_sub_start_le_walkDist
      rw [hs_pos, zero_sub, abs_neg] at hend
      have : sq.pos ≤ sq.stomach := le_trans (le_abs_self _) (by linarith)
      have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i)
      have : sq.stomach - 1 ≤ α := le_max_right _ _
      linarith
    rcases exists_eat_split_of_eatenCount_pos hv_sq.2.1 tr he_pos with
      ⟨sa, sb, tr1, heat, tr2, he_tr1, he_heat, hsb_sa, hwd1, hsb_st⟩
    let β := max 0 (sb.stomach - 1)
    have hβ_bound : sq.pos - 1 - α ≤ sb.pos - β := by
      have hd1 := tr1.end_sub_start_le_walkDist
      have hsq_sa : sq.pos - sa.pos ≤ tr1.walkDist := by
        have : sq.pos - sa.pos ≤ |sa.pos - sq.pos| := by rw [abs_sub_comm]; exact le_abs_self _
        exact le_trans this hd1
      rcases le_total sq.stomach 1 with hsq1 | hsq1'
      · have hα_eq : α = 0 := max_eq_left (sub_nonpos.mpr hsq1)
        have hβ_le : β ≤ 1 - tr1.walkDist := max_le (by linarith) (by linarith)
        linarith
      · have hα_eq : α = sq.stomach - 1 := max_eq_right (sub_nonneg.mpr hsq1')
        rcases le_total tr1.walkDist α with hwd_le | hwd_gt
        · have hsb_le2 : sb.stomach ≤ 2 := (heat.valid (tr1.valid hv_sq)).2.2.1
          have hβ_le : β ≤ 1 := max_le zero_le_one (by linarith)
          linarith
        · have hβ_le : β ≤ sq.stomach - tr1.walkDist := max_le (by linarith) (by linarith)
          linarith
    let r := sq.pos - ((i + 1 : ℕ) : ℝ) - α
    have hr_le_sb : r ≤ sb.pos - (i : ℝ) - β := by
      simp only [r, Nat.cast_add, Nat.cast_one]; linarith
    have hr_le_w : r ≤ sa.pos := by
      have hβ0 : 0 ≤ β := le_max_left _ _
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hih := ih tr2 (heat.valid (tr1.valid hv_sq)) (heat.valid (tr1.valid hv_sq)).2.2.1
      (by simp only [Nat.cast_add, Nat.cast_one] at hpos_gt; linarith)
    have hmono_r : countGe (sb.pos - (i : ℝ) - max 0 (sb.stomach - 1)) sb.allBananas ≤
        countGe r sb.allBananas := by
      simp only [countGe]
      apply Finsupp.sum_le_sum
      intro x _
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; exact h2 (le_trans hr_le_sb h1)
      · exact Nat.zero_le _
      · exact le_rfl
    have hheat_r : countGe r sb.allBananas + 1 ≤ countGe r sa.allBananas := by
      have hstep_heat : sb.allBananas + Finsupp.single sa.pos 1 ≤ sa.allBananas := by
        cases heat with
        | eatFromBack _ hb =>
          intro y; simp only [CamelState.allBananas, Finsupp.coe_add, Pi.add_apply]
          by_cases hy : y = sa.pos
          · subst hy; simp; omega
          · simp [hy]
        | eatFromStock _ hs' =>
          intro y; simp only [CamelState.allBananas, Finsupp.coe_add, Finsupp.coe_tsub,
            Pi.add_apply, Pi.sub_apply]
          by_cases hy : y = sa.pos
          · subst hy; simp; omega
          · simp [hy]
        | drop _ _ => simp only [CamelStep.eaten_drop] at he_heat; omega
        | pickUp _ _ _ => simp only [CamelStep.eaten_pickUp] at he_heat; omega
        | walk _ _ _ => simp only [CamelStep.eaten_walk] at he_heat; omega
      have hsum_le :
          countGe r (sb.allBananas + Finsupp.single sa.pos 1) ≤ countGe r sa.allBananas := by
        simp only [countGe, Finsupp.sum]
        rw [Finset.sum_subset (Finsupp.support_mono hstep_heat)]
        · exact Finset.sum_le_sum (fun x _ ↦ by
            split_ifs
            · exact hstep_heat x
            · exact le_rfl)
        · intro x _ hx
          rw [Finsupp.notMem_support_iff.mp hx]
          simp
      have hsum_add :
          countGe r (sb.allBananas + Finsupp.single sa.pos 1) = countGe r sb.allBananas + 1 := by
        simp only [countGe]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp)]
        simp [hr_le_w]
      omega
    have hst_le : sq.stomach ≤ 1 + α := by
      rcases le_total sq.stomach 1 with hle1 | hge1
      · linarith [hα0]
      · have : α = sq.stomach - 1 := max_eq_right (sub_nonneg.mpr hge1)
        linarith
    have hr_tr1 : r + tr1.walkDist ≤ sq.pos := by
      simp only [r, Nat.cast_add, Nat.cast_one]
      linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    have h1 := countGe_monotone_of_eatenCount_eq_zero r tr1 he_tr1 hr_tr1
    change i + 1 ≤ countGe r sq.allBananas
    omega

end Papers.arxiv_2404_02828
