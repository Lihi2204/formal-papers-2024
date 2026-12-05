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

public import Papers.arxiv_2404_02828.CamelModel

/-!
# Trace Decomposition, Multi-Mile Potential Bound, Truncation, and Jeep Crossings

This module develops the trajectory-level tools used in Sections 2 and 3 of Michiel de Bondt,
*"A camel with a less strict diet"*, `arXiv:2404.02828v1`:

* Continuous walk-distance splitting (`exists_split_walkDist`) and the multi-mile unit-stomach
  potential invariant (`statePotential_le_at_unit_stomach`).
* Position truncation `v ↦ min v u` (`truncateState`, `truncateTrace`), formalizing the
  refusal-to-pass-threshold argument in the proofs of Theorems 2.1 and 2.2.
* Interval walk-distance accounting (`CamelTrace.distIn`) and the $(B + 2)$-capacity jeep
  three-pass crossing bound (`jeep_three_pass_bound`) used in Theorems 2.3, 2.4, and
  Corollary 2.5.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Continuous walk-distance splitting and multi-mile potential bound -/

private lemma CamelStep.dist_eq_rec {B : ℕ} {X A₁ A₂ : CamelState} (h : A₁ = A₂)
    (s : CamelStep B X A₁) : (h ▸ s).dist = s.dist := by
  subst h; rfl

/-- Any valid trace can be split at any intermediate walk distance
$d \in [0, t.\mathrm{walkDist}]$. -/
lemma exists_split_walkDist {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B)
    (t : CamelTrace B s₁ s₂) {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ t.walkDist) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      t₁.walkDist = d ∧ t₂.walkDist = t.walkDist - d := by
  induction t generalizing d with
  | nil a =>
    simp only [CamelTrace.walkDist_nil] at hdt
    have hd : d = 0 := le_antisymm hdt hd0
    subst hd
    exact ⟨a, .nil a, .nil a, rfl, by simp only [CamelTrace.walkDist_nil, sub_zero]⟩
  | @cons s₁' _ _ h tr ih =>
    by_cases hd0_eq : d = 0
    · subst hd0_eq
      exact ⟨s₁', .nil s₁', .cons h tr, rfl,
        by simp only [CamelTrace.walkDist_cons, sub_zero]⟩
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd0_eq)
      simp only [CamelTrace.walkDist_cons] at hdt ⊢
      rcases le_or_gt d h.dist with hle | hgt
      · cases h with
        | drop k hk =>
          simp only [CamelStep.dist_drop] at hle
          linarith
        | pickUp k hk hs =>
          simp only [CamelStep.dist_pickUp] at hle
          linarith
        | eatFromBack hst hb =>
          simp only [CamelStep.dist_eatFromBack] at hle
          linarith
        | eatFromStock hst hs =>
          simp only [CamelStep.dist_eatFromStock] at hle
          linarith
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
          have hd2 : |x' - xm| ≤ sm.stomach := by
            dsimp [sm]
            linarith
          have hfin :
              { sm with pos := x', stomach := sm.stomach - |x' - xm| } =
              { s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| } := by
            ext <;> simp [sm]
            linarith
          refine ⟨sm, .cons (.walk s₁' xm hxm_nonneg hd1) (.nil sm),
            .cons (hfin ▸ .walk sm x' hx' hd2) tr, ?_, ?_⟩
          · rw [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil,
              CamelStep.dist_walk, habs1, add_zero]
          · have hwalk_eq :
                (hfin ▸ CamelStep.walk (B := B) sm x' hx' hd2).dist = |x' - xm| :=
              CamelStep.dist_eq_rec hfin (.walk sm x' hx' hd2)
            rw [CamelTrace.walkDist_cons, CamelStep.dist_walk, hwalk_eq]
            linear_combination habs2
      · have hv2 := h.valid hv
        rcases ih hv2 (sub_nonneg.mpr (le_of_lt hgt)) (by linarith) with
          ⟨sm, t₁, t₂, hd1, hd2⟩
        refine ⟨sm, .cons h t₁, t₂, ?_, ?_⟩
        · simp only [CamelTrace.walkDist_cons]; linarith
        · linarith

private def CamelTrace.len {B : ℕ} {s₁ s₂ : CamelState} : CamelTrace B s₁ s₂ → ℕ
  | .nil _ => 0
  | .cons _ t => t.len + 1

private lemma CamelTrace.split_last {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    (∃ (_h : s₁ = s₂), t.walkDist = 0 ∧ t.len = 0) ∨
    ∃ (sp : CamelState) (t' : CamelTrace B s₁ sp) (h : CamelStep B sp s₂),
      t'.walkDist + h.dist = t.walkDist ∧ t'.len + 1 = t.len := by
  induction t with
  | nil a => exact Or.inl ⟨rfl, rfl, rfl⟩
  | cons h tr ih =>
    rcases ih with ⟨heq, hd0, hl0⟩ | ⟨sp, t', hlast, hdist, hlen⟩
    · subst heq
      exact Or.inr ⟨_, .nil _, h,
        by simp only [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil, hd0, zero_add, add_zero],
        by simp only [CamelTrace.len, hl0, zero_add]⟩
    · refine Or.inr ⟨sp, .cons h t', hlast, ?_, ?_⟩
      · simp only [CamelTrace.walkDist_cons]; linarith
      · simp only [CamelTrace.len]; omega

/-- If an intermediate split state `sm` has `sm.stomach = 2` (while `s₁.stomach ≤ 1`), peel off
trailing zero-distance steps from `t₁` until reaching a state `sp` with `sp.stomach = 1`. -/
private lemma strip_trailing_zero_walkDist_to_stomach_one {B : ℕ} {s₁ sm s₂ : CamelState}
    (hv₁ : s₁.Valid B) (hst₁ : s₁.stomach ≤ 1) (hsm : sm.stomach = 2)
    (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂) :
    ∃ (sp : CamelState) (t₁' : CamelTrace B s₁ sp) (t₂' : CamelTrace B sp s₂),
      sp.stomach = 1 ∧ t₁'.walkDist = t₁.walkDist ∧ t₂'.walkDist = t₂.walkDist := by
  suffices hgen : ∀ (n : ℕ) {sm : CamelState} (t₁ : CamelTrace B s₁ sm)
      (t₂ : CamelTrace B sm s₂), sm.stomach = 2 → t₁.len ≤ n →
      ∃ (sp : CamelState) (t₁' : CamelTrace B s₁ sp) (t₂' : CamelTrace B sp s₂),
        sp.stomach = 1 ∧ t₁'.walkDist = t₁.walkDist ∧ t₂'.walkDist = t₂.walkDist from
    hgen t₁.len t₁ t₂ hsm le_rfl
  intro n
  induction n with
  | zero =>
    intro sm t₁ t₂ hsm hl0
    cases t₁ with
    | nil _ => linarith
    | cons _ _ => simp only [CamelTrace.len] at hl0; omega
  | succ n ih =>
    intro sm t₁ t₂ hsm hlen
    rcases t₁.split_last with ⟨heq, _, _⟩ | ⟨sp, t', hlast, hdist, hl⟩
    · subst heq; linarith
    · have hv_sp := t'.valid hv₁
      simp only [CamelState.valid_iff] at hv_sp
      rcases hv_sp with ⟨_, _, hsp_le2, _, _⟩
      have hlen' : t'.len ≤ n := by omega
      cases hlast with
      | drop k hk =>
        simp only [CamelStep.dist_drop, add_zero] at hdist
        rcases ih t' (.cons (.drop sp k hk) t₂) hsm hlen' with
          ⟨sq, ta, tb, hsq, hda, hdb⟩
        refine ⟨sq, ta, tb, hsq, by linarith, ?_⟩
        simp only [CamelTrace.walkDist_cons, CamelStep.dist_drop, zero_add] at hdb
        exact hdb
      | pickUp k hk hs =>
        simp only [CamelStep.dist_pickUp, add_zero] at hdist
        rcases ih t' (.cons (.pickUp sp k hk hs) t₂) hsm hlen' with
          ⟨sq, ta, tb, hsq, hda, hdb⟩
        refine ⟨sq, ta, tb, hsq, by linarith, ?_⟩
        simp only [CamelTrace.walkDist_cons, CamelStep.dist_pickUp, zero_add] at hdb
        exact hdb
      | eatFromBack hst hb =>
        simp only [CamelStep.dist_eatFromBack, add_zero] at hdist
        dsimp at hsm
        exact ⟨sp, t', .cons (.eatFromBack sp hst hb) t₂, by linarith, hdist, by simp⟩
      | eatFromStock hst hs =>
        simp only [CamelStep.dist_eatFromStock, add_zero] at hdist
        dsimp at hsm
        exact ⟨sp, t', .cons (.eatFromStock sp hst hs) t₂, by linarith, hdist, by simp⟩
      | walk x' hx' hd =>
        simp only [CamelStep.dist_walk] at hdist
        dsimp at hsm
        have habs0 : |x' - sp.pos| = 0 := by linarith [hsp_le2, abs_nonneg (x' - sp.pos)]
        have hsp2 : sp.stomach = 2 := by linarith
        rcases ih t' (.cons (.walk sp x' hx' hd) t₂) hsp2 hlen' with
          ⟨sq, ta, tb, hsq, hda, hdb⟩
        refine ⟨sq, ta, tb, hsq, by linarith, ?_⟩
        simp only [CamelTrace.walkDist_cons, CamelStep.dist_walk, habs0, zero_add] at hdb
        exact hdb

private lemma walkDist_eq_zero_of_stomach_zero_and_eaten_zero {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hst : s₁.stomach = 0) (he : t.eatenCount = 0) :
    t.walkDist = 0 ∧ s₂.stomach = 0 := by
  induction t with
  | nil _ => exact ⟨CamelTrace.walkDist_nil _, hst⟩
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.eatenCount_cons, Nat.add_eq_zero_iff] at he
    simp only [CamelTrace.walkDist_cons]
    cases h with
    | drop _ _ =>
      rcases ih hst he.2 with ⟨hd, hs⟩
      exact ⟨by simp [hd], hs⟩
    | pickUp _ _ _ =>
      rcases ih hst he.2 with ⟨hd, hs⟩
      exact ⟨by simp [hd], hs⟩
    | eatFromBack _ _ => simp at he
    | eatFromStock _ _ => simp at he
    | walk x' _ hd_step =>
      simp only [CamelStep.dist_walk]
      have habs0 : |x' - s₁'.pos| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      have hst2 :
          ({ s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| }).stomach = 0 := by
        dsimp; linarith
      rcases ih hst2 he.2 with ⟨hd, hs⟩
      exact ⟨by linarith, hs⟩

private lemma exists_split_first_eat_of_stomach_zero {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hst : s₁.stomach = 0) (he : 1 ≤ t.eatenCount) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (_t₂ : CamelTrace B sm s₂),
      t₁.walkDist = 0 ∧ sm.stomach = 1 := by
  induction t with
  | nil _ => simp at he
  | @cons s₁' _ _ h tr ih =>
    cases h with
    | drop k hk =>
      rcases ih hst (by simpa using he) with ⟨sm, t₁, t₂, hd, hsm⟩
      exact ⟨sm, .cons (.drop s₁' k hk) t₁, t₂, by simp [hd], hsm⟩
    | pickUp k hk hs =>
      rcases ih hst (by simpa using he) with ⟨sm, t₁, t₂, hd, hsm⟩
      exact ⟨sm, .cons (.pickUp s₁' k hk hs) t₁, t₂, by simp [hd], hsm⟩
    | eatFromBack hst1 hb =>
      exact ⟨_, .cons (.eatFromBack s₁' hst1 hb) (.nil _), tr, by simp, by dsimp; linarith⟩
    | eatFromStock hst1 hs =>
      exact ⟨_, .cons (.eatFromStock s₁' hst1 hs) (.nil _), tr, by simp, by dsimp; linarith⟩
    | walk x' hx' hd_step =>
      have habs0 : |x' - s₁'.pos| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      have hst2 :
          ({ s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| }).stomach = 0 := by
        dsimp; linarith
      rcases ih hst2 (by simpa using he) with ⟨sm, t₁, t₂, hd, hsm⟩
      exact ⟨sm, .cons (.walk s₁' x' hx' hd_step) t₁, t₂, by simp [habs0, hd], hsm⟩

private lemma statePotential_le_of_zero_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hst₁ : s₁.stomach = 1) (hst₂ : s₂.stomach = 1)
    (hdist : t.walkDist = 0) :
    statePotential B s₂ ≤ statePotential B s₁ := by
  have hfuel := t.totalFuel_eq
  rw [hdist] at hfuel
  have hban : s₂.totalBananas = s₁.totalBananas := by
    simp only [CamelState.totalFuel_def] at hfuel
    have : (s₂.totalBananas : ℝ) = (s₁.totalBananas : ℝ) := by linarith
    exact Nat.cast_injective this
  have hstep_eq : ∀ {a b : CamelState} (tr : CamelTrace B a b),
      tr.walkDist = 0 → b.totalBananas = a.totalBananas →
      statePotential B b = statePotential B a := by
    intro a b tr
    induction tr with
    | nil _ => intro _ _; rfl
    | @cons s₁' s₂' s₃' h tr ih =>
      intro hd hb
      simp only [CamelTrace.walkDist_cons] at hd
      have hd0 : 0 ≤ h.dist := by cases h <;> simp [abs_nonneg]
      have hd_step : h.dist = 0 := by linarith [tr.walkDist_nonneg]
      have hd_rest : tr.walkDist = 0 := by linarith
      have hb_le : ∀ {x y : CamelState} (t0 : CamelTrace B x y),
          y.totalBananas ≤ x.totalBananas := by
        intro x y t0
        induction t0 with
        | nil _ => exact le_rfl
        | @cons x' y' _ hs _ ihs =>
          have h1 := hs.totalFuel_eq
          have h3 : (y'.totalBananas : ℝ) + hs.eaten = (x'.totalBananas : ℝ) := by
            cases hs with
            | drop _ _ =>
              simp only [CamelState.totalFuel_def, CamelStep.dist_drop] at h1
              simp only [CamelState.totalBananas_def, CamelState.totalStocks_def,
                Nat.cast_add, Nat.cast_finsupp_sum, CamelStep.eaten_drop,
                CharP.cast_eq_zero, add_zero] at h1 ⊢
              exact add_left_cancel h1
            | pickUp _ _ _ =>
              simp only [CamelState.totalFuel_def, CamelStep.dist_pickUp] at h1
              simp only [CamelState.totalBananas_def, CamelState.totalStocks_def,
                Nat.cast_add, Nat.cast_finsupp_sum, CamelStep.eaten_pickUp,
                CharP.cast_eq_zero, add_zero] at h1 ⊢
              exact add_left_cancel h1
            | eatFromBack _ _ => simp only [CamelState.totalFuel_def] at h1; simp at h1 ⊢; linarith
            | eatFromStock _ _ =>
              simp only [CamelState.totalFuel_def] at h1; simp at h1 ⊢; linarith
            | walk _ _ _ =>
              simp only [CamelState.totalFuel_def] at h1; simp at h1 ⊢
          have : y'.totalBananas + hs.eaten = x'.totalBananas := by exact_mod_cast h3
          omega
      have hb_step : s₂'.totalBananas + h.eaten = s₁'.totalBananas := by
        have h1 := h.totalFuel_eq
        rw [hd_step] at h1
        have h2 : s₂'.stomach + (s₂'.totalBananas : ℝ) =
            s₁'.stomach + (s₁'.totalBananas : ℝ) := by
          simp only [CamelState.totalFuel_def] at h1; linarith
        cases h with
        | drop _ _ =>
          simp only [CamelStep.eaten_drop, add_zero,
            CamelState.totalBananas_def, CamelState.totalStocks_def]
          dsimp at h2
          exact Nat.cast_injective (add_left_cancel h2)
        | pickUp _ _ _ =>
          simp only [CamelStep.eaten_pickUp, add_zero,
            CamelState.totalBananas_def, CamelState.totalStocks_def]
          dsimp at h2
          exact Nat.cast_injective (add_left_cancel h2)
        | eatFromBack _ _ =>
          simp only [CamelStep.eaten_eatFromBack,
            CamelState.totalBananas_def, CamelState.totalStocks_def]
          dsimp at h2
          rw [add_assoc] at h2
          have h2' := add_left_cancel h2
          rw [add_comm] at h2'
          exact_mod_cast h2'
        | eatFromStock _ _ =>
          simp only [CamelStep.eaten_eatFromStock,
            CamelState.totalBananas_def, CamelState.totalStocks_def]
          dsimp at h2
          rw [add_assoc] at h2
          have h2' := add_left_cancel h2
          rw [add_comm] at h2'
          exact_mod_cast h2'
        | walk x' _ _ =>
          simp only [CamelStep.eaten_walk, add_zero,
            CamelState.totalBananas_def, CamelState.totalStocks_def]
      have he0 : h.eaten = 0 := by have := hb_le tr; omega
      have hb_rest : s₃'.totalBananas = s₂'.totalBananas := by omega
      have hpot_step : statePotential B s₂' = statePotential B s₁' := by
        cases h with
        | drop _ hk => exact statePotential_drop s₁' hk
        | pickUp _ _ hs => exact statePotential_pickUp s₁' hs
        | eatFromBack _ _ => simp at he0
        | eatFromStock _ _ => simp at he0
        | walk x' _ _ =>
          simp only [CamelStep.dist_walk] at hd_step
          have hx_eq : x' = s₁'.pos := sub_eq_zero.mp (abs_eq_zero.mp hd_step)
          subst hx_eq
          rfl
      rw [ih hd_rest hb_rest, hpot_step]
  exact le_of_eq (hstep_eq t hdist hban)

lemma statePotential_le_of_nat_walkDist {B : ℕ} (hB : 0 < B) (m : ℕ)
    {s₁ s₂ : CamelState} (hv₁ : s₁.Valid B) (t : CamelTrace B s₁ s₂)
    (hst₁ : s₁.stomach = 1) (hst₂ : s₂.stomach = 1) (hdist : t.walkDist = (m : ℝ)) :
    statePotential B s₂ ≤ statePotential B s₁ := by
  induction m generalizing s₁ s₂ with
  | zero =>
    simp only [Nat.cast_zero] at hdist
    exact statePotential_le_of_zero_walkDist t hst₁ hst₂ hdist
  | succ m ih =>
    have h1_le : (1 : ℝ) ≤ t.walkDist := by
      rw [hdist]
      push_cast
      linarith [show (0 : ℝ) ≤ m by positivity]
    rcases exists_split_walkDist hv₁ t zero_le_one h1_le with ⟨sm, t₁, t₂, hd1, hd2⟩
    have hv_sm := t₁.valid hv₁
    simp only [CamelState.valid_iff] at hv_sm
    rcases hv_sm with ⟨_, hsm0, hsm2_le, _, _⟩
    have hfuel1 := t₁.totalFuel_eq
    rw [hd1] at hfuel1
    have hban1 : sm.stomach + (sm.totalBananas : ℝ) = (s₁.totalBananas : ℝ) := by
      simp only [CamelState.totalFuel_def, hst₁] at hfuel1
      linear_combination hfuel1
    have hsm_int : sm.stomach = 0 ∨ sm.stomach = 1 ∨ sm.stomach = 2 := by
      have hdiff : sm.stomach = ((s₁.totalBananas : ℝ) - (sm.totalBananas : ℝ)) := by
        linear_combination hban1
      have hle_b : sm.totalBananas ≤ s₁.totalBananas := by
        have : (sm.totalBananas : ℝ) ≤ (s₁.totalBananas : ℝ) := by linarith
        exact Nat.cast_le.mp this
      have hcast : ((s₁.totalBananas - sm.totalBananas : ℕ) : ℝ) = sm.stomach := by
        rw [Nat.cast_sub hle_b, hdiff]
      rcases Nat.eq_zero_or_pos (s₁.totalBananas - sm.totalBananas) with h0 | hpos
      · rw [h0, Nat.cast_zero] at hcast; exact Or.inl (by linarith)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
        · rw [← h1, Nat.cast_one] at hcast; exact Or.inr (Or.inl (by linarith))
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with h2 | hgt2
          · have h2' : s₁.totalBananas - sm.totalBananas = 2 := by omega
            rw [h2', Nat.cast_ofNat] at hcast; exact Or.inr (Or.inr (by linarith))
          · have : (3 : ℝ) ≤ ((s₁.totalBananas - sm.totalBananas : ℕ) : ℝ) := by exact_mod_cast hgt2
            linarith
    rcases hsm_int with hsm0_eq | hsm1 | hsm2
    · have he2_pos : 1 ≤ t₂.eatenCount := by
        by_contra h0
        push Not at h0
        have he0 : t₂.eatenCount = 0 := by omega
        have hs0 := (walkDist_eq_zero_of_stomach_zero_and_eaten_zero t₂ hsm0_eq he0).2
        linarith
      rcases exists_split_first_eat_of_stomach_zero t₂ hsm0_eq he2_pos with
        ⟨sp, t₂a, t₂b, hd2a, hsp1⟩
      have hpot1 := statePotential_le_of_mile hB hv₁ (t₁.append t₂a) hst₁ hsp1
        (by rw [CamelTrace.walkDist_append, hd1, hd2a, add_zero])
      have hd2b : t₂b.walkDist = (m : ℝ) := by
        have hf2a := t₂a.totalFuel_eq
        rw [hd2a, add_zero] at hf2a
        rw [← hf2a] at hfuel1
        have hf2b := t₂b.totalFuel_eq
        have hfuel := t.totalFuel_eq
        push_cast at hdist
        linear_combination -hfuel + hfuel1 + hf2b + hdist
      have hpot2 := ih ((t₁.append t₂a).valid hv₁) t₂b hsp1 hst₂ hd2b
      linarith
    · have hpot1 := statePotential_le_of_mile hB hv₁ t₁ hst₁ hsm1 hd1
      have hd2' : t₂.walkDist = (m : ℝ) := by rw [hd2, hdist]; push_cast; ring
      have hpot2 := ih (t₁.valid hv₁) t₂ hsm1 hst₂ hd2'
      linarith
    · rcases strip_trailing_zero_walkDist_to_stomach_one hv₁ (le_of_eq hst₁) hsm2 t₁ t₂ with
        ⟨sp, t₁', t₂', hsp1, hd1', hd2'⟩
      have hpot1 := statePotential_le_of_mile hB hv₁ t₁' hst₁ hsp1 (hd1'.trans hd1)
      have hd2'' : t₂'.walkDist = (m : ℝ) := by rw [hd2', hd2, hdist]; push_cast; ring
      have hpot2 := ih (t₁'.valid hv₁) t₂' hsp1 hst₂ hd2''
      linarith

/-- Multi-mile unit-stomach invariant: starting from `initialState N` ($N \ge 1$), at any state $s$
along a valid itinerary where $s.\mathrm{stomach} = 1$, we have $P_B(s) \le N - 1 - B/2$. -/
theorem statePotential_le_at_unit_stomach {B : ℕ} (hB : 0 < B) {N : ℝ} (hN : 1 ≤ N)
    {s : CamelState} (t : CamelTrace B (initialState N) s) (hst : s.stomach = 1) :
    statePotential B s ≤ N - 1 - (B : ℝ) / 2 := by
  have hv0 := initialState_valid B (N := N) (by linarith)
  have hfuel := t.totalFuel_eq
  rw [initialState_totalFuel] at hfuel
  simp only [CamelState.totalFuel_def, hst] at hfuel
  have hfl1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
  have hban_lt : (s.totalBananas : ℝ) < (⌊N⌋₊ : ℝ) := by
    have : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    linarith [t.walkDist_nonneg]
  have hban_le : s.totalBananas ≤ ⌊N⌋₊ - 1 := by
    have : s.totalBananas < ⌊N⌋₊ := Nat.cast_lt.mp hban_lt
    omega
  set m : ℕ := ⌊N⌋₊ - 1 - s.totalBananas
  set d₀ : ℝ := N - (⌊N⌋₊ : ℝ)
  have hd₀0 : 0 ≤ d₀ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hd₀1 : d₀ < 1 := by
    have : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    simp only [d₀]; linarith
  have hdist_eq : t.walkDist = d₀ + (m : ℝ) := by
    have hm_cast : (m : ℝ) = (⌊N⌋₊ : ℝ) - 1 - (s.totalBananas : ℝ) := by
      simp only [m]
      rw [Nat.cast_sub hban_le, Nat.cast_sub hfl1, Nat.cast_one]
    linarith
  have hd₀_le : d₀ ≤ t.walkDist := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  by_cases hd₀_zero : d₀ = 0
  · have hst0 : (initialState N).stomach = 0 := by rw [initialState_stomach]; exact hd₀_zero
    have he_pos : 1 ≤ t.eatenCount := by
      by_contra h0
      push Not at h0
      have he0 : t.eatenCount = 0 := by omega
      have hs0 := (walkDist_eq_zero_of_stomach_zero_and_eaten_zero t hst0 he0).2
      linarith
    rcases exists_split_first_eat_of_stomach_zero t hst0 he_pos with ⟨sm, t₁, t₂, hd1, hsm1⟩
    have hpot0 := first_checkpoint_potential_le hB hN t₁ hsm1 (hd1.trans hd₀_zero.symm)
    have hd2 : t₂.walkDist = (m : ℝ) := by
      have hf1 := t₁.totalFuel_eq
      have hf2 := t₂.totalFuel_eq
      rw [initialState_totalFuel, hd1, add_zero] at hf1
      simp only [CamelState.totalFuel_def] at hf1
      simp only [CamelState.totalFuel_def, hst] at hf2
      linear_combination -hfuel + hf1 + hf2 + hdist_eq + hd₀_zero
    have hpot2 := statePotential_le_of_nat_walkDist hB m (t₁.valid hv0) t₂ hsm1 hst hd2
    linarith
  · rcases exists_split_walkDist hv0 t hd₀0 hd₀_le with ⟨sm, t₁, t₂, hd1, hd2⟩
    have hv_sm := t₁.valid hv0
    simp only [CamelState.valid_iff] at hv_sm
    rcases hv_sm with ⟨_, hsm0, hsm2_le, _, _⟩
    have hfuel1 := t₁.totalFuel_eq
    rw [initialState_totalFuel, hd1] at hfuel1
    have hban1 : sm.stomach + (sm.totalBananas : ℝ) = (⌊N⌋₊ : ℝ) := by
      simp only [CamelState.totalFuel_def] at hfuel1
      simp only [d₀] at hd1
      linarith
    have hsm_int : sm.stomach = 0 ∨ sm.stomach = 1 ∨ sm.stomach = 2 := by
      have hle_b : sm.totalBananas ≤ ⌊N⌋₊ := by
        have : (sm.totalBananas : ℝ) ≤ (⌊N⌋₊ : ℝ) := by linarith
        exact Nat.cast_le.mp this
      have hcast : ((⌊N⌋₊ - sm.totalBananas : ℕ) : ℝ) = sm.stomach := by
        rw [Nat.cast_sub hle_b]; linarith
      rcases Nat.eq_zero_or_pos (⌊N⌋₊ - sm.totalBananas) with h0 | hpos
      · rw [h0, Nat.cast_zero] at hcast; exact Or.inl (by linarith)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
        · rw [← h1, Nat.cast_one] at hcast; exact Or.inr (Or.inl (by linarith))
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with h2 | hgt2
          · have h2' : ⌊N⌋₊ - sm.totalBananas = 2 := by omega
            rw [h2', Nat.cast_ofNat] at hcast; exact Or.inr (Or.inr (by linarith))
          · have : (3 : ℝ) ≤ ((⌊N⌋₊ - sm.totalBananas : ℕ) : ℝ) := by exact_mod_cast hgt2
            linarith
    rcases hsm_int with hsm0_eq | hsm1 | hsm2
    · have he2_pos : 1 ≤ t₂.eatenCount := by
        by_contra h0
        push Not at h0
        have he0 : t₂.eatenCount = 0 := by omega
        have hs0 := (walkDist_eq_zero_of_stomach_zero_and_eaten_zero t₂ hsm0_eq he0).2
        linarith
      rcases exists_split_first_eat_of_stomach_zero t₂ hsm0_eq he2_pos with
        ⟨sp, t₂a, t₂b, hd2a, hsp1⟩
      have hpot0 := first_checkpoint_potential_le hB hN (t₁.append t₂a) hsp1
        (by rw [CamelTrace.walkDist_append, hd1, hd2a, add_zero])
      have hd2b : t₂b.walkDist = (m : ℝ) := by
        have hf2a := t₂a.totalFuel_eq
        rw [hd2a, add_zero] at hf2a
        rw [← hf2a] at hfuel1
        have hf2b := t₂b.totalFuel_eq
        simp only [CamelState.totalFuel_def] at hfuel1
        simp only [CamelState.totalFuel_def, hst] at hf2b
        linear_combination -hfuel + hfuel1 + hf2b + hdist_eq
      have hpot2 := statePotential_le_of_nat_walkDist hB m
        ((t₁.append t₂a).valid hv0) t₂b hsp1 hst hd2b
      linarith
    · have hpot0 := first_checkpoint_potential_le hB hN t₁ hsm1 hd1
      have hd2' : t₂.walkDist = (m : ℝ) := by rw [hd2, hdist_eq]; ring
      have hpot2 := statePotential_le_of_nat_walkDist hB m (t₁.valid hv0) t₂ hsm1 hst hd2'
      linarith
    · have hst0_le : (initialState N).stomach ≤ 1 := by
        rw [initialState_stomach]; linarith
      rcases strip_trailing_zero_walkDist_to_stomach_one hv0 hst0_le hsm2 t₁ t₂ with
        ⟨sp, t₁', t₂', hsp1, hd1', hd2'⟩
      have hpot0 := first_checkpoint_potential_le hB hN t₁' hsp1 (hd1'.trans hd1)
      have hd2'' : t₂'.walkDist = (m : ℝ) := by rw [hd2', hd2, hdist_eq]; ring
      have hpot2 := statePotential_le_of_nat_walkDist hB m (t₁'.valid hv0) t₂' hsp1 hst hd2''
      linarith

/-! ### Position truncation $v \mapsto \min\{v, u\}$ (Theorems 2.1 and 2.2) -/

/-- Truncate a state at threshold $u \ge 0$ by mapping every position $v \mapsto \min\{v, u\}$. -/
@[expose] noncomputable def truncateState (u : ℝ) (s : CamelState) : CamelState where
  pos := min s.pos u
  stomach := s.stomach
  back := s.back
  stocks := s.stocks.mapDomain (fun v ↦ min v u)

@[simp] lemma truncateState_pos (u : ℝ) (s : CamelState) :
    (truncateState u s).pos = min s.pos u := rfl
@[simp] lemma truncateState_stomach (u : ℝ) (s : CamelState) :
    (truncateState u s).stomach = s.stomach := rfl
@[simp] lemma truncateState_back (u : ℝ) (s : CamelState) : (truncateState u s).back = s.back := rfl
@[simp] lemma truncateState_stocks (u : ℝ) (s : CamelState) :
    (truncateState u s).stocks = s.stocks.mapDomain (fun v ↦ min v u) := rfl

lemma truncateState_initialState {N u : ℝ} (hu : 0 ≤ u) :
    truncateState u (initialState N) = initialState N := by
  ext <;> simp [min_eq_left hu, Finsupp.mapDomain_single]

/-- Burn $\delta \in [0, s.\mathrm{stomach}]$ units of stomach fuel in place at
$s.\mathrm{pos} \ge 0$ by walking $\delta / 2$ miles forward and back. -/
private noncomputable def burnStomach {B : ℕ} (s : CamelState) (hpos : 0 ≤ s.pos) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδs : δ ≤ s.stomach) :
    CamelTrace B s { s with stomach := s.stomach - δ } :=
  have hmid_pos : 0 ≤ s.pos + δ / 2 := by linarith
  have hd1 : |(s.pos + δ / 2) - s.pos| ≤ s.stomach := by
    have : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [this, abs_of_nonneg (by linarith)]
    linarith
  let sm : CamelState :=
    { s with pos := s.pos + δ / 2, stomach := s.stomach - |(s.pos + δ / 2) - s.pos| }
  have hd2 : |s.pos - sm.pos| ≤ sm.stomach := by
    have hdiff : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    have hdiff1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    dsimp [sm]
    rw [hdiff1, abs_of_nonneg (by linarith)]
    linarith
  have hfin :
      { sm with pos := s.pos, stomach := sm.stomach - |s.pos - sm.pos| } =
      { s with stomach := s.stomach - δ } := by
    have hdiff1 : (s.pos + δ / 2) - s.pos = δ / 2 := by ring
    have hdiff2 : s.pos - sm.pos = -(δ / 2) := by dsimp [sm]; ring
    ext <;> simp [sm, hdiff1, hdiff2, abs_of_nonneg (by linarith : 0 ≤ δ / 2)]
    ring
  .cons (.walk s (s.pos + δ / 2) hmid_pos hd1)
    (.cons (hfin ▸ .walk sm s.pos hpos hd2) (.nil _))

private lemma mapDomain_sub_single {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ) (hk : k ≤ f x) :
    k ≤ (f.mapDomain g) (g x) ∧
    (f - Finsupp.single x k).mapDomain g = f.mapDomain g - Finsupp.single (g x) k := by
  have hsplit : f = (f - Finsupp.single x k) + Finsupp.single x k := by
    ext y
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hy : y = x
    · subst hy; simp [Nat.sub_add_cancel hk]
    · simp [hy]
  have hmap := congrArg (Finsupp.mapDomain g) hsplit
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hmap
  refine ⟨?_, ?_⟩
  · have hgx := DFunLike.congr_fun hmap (g x)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hgx
    omega
  · ext y
    have hy := DFunLike.congr_fun hmap y
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hy ⊢
    omega

private lemma abs_min_sub_min_le (a b u : ℝ) : |min a u - min b u| ≤ |a - b| := by
  rcases le_total a u with ha | ha <;> rcases le_total b u with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- Any valid itinerary `t` maps under position truncation `v ↦ min v u` ($u \ge 0$) to a valid
itinerary between `truncateState u s₁` and `truncateState u s₂`. -/
noncomputable def truncateTrace {B : ℕ} {u : ℝ} (hu : 0 ≤ u) {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    CamelTrace B (truncateState u s₁) (truncateState u s₂) :=
  match t with
  | .nil a => .nil (truncateState u a)
  | .cons h tr => by
    have hv2 := h.valid hv
    have ih' := truncateTrace hu hv2 tr
    cases h with
    | drop k hk =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - k,
            stocks := (truncateState u s₁).stocks +
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact .cons (hfin ▸ .drop (truncateState u s₁) k hk) ih'
    | pickUp k hk hs =>
      let hpair := mapDomain_sub_single (g := fun v ↦ min v u) s₁.stocks s₁.pos k hs
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back + k,
            stocks := (truncateState u s₁).stocks -
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState, hpair.2]
      exact .cons (hfin ▸ .pickUp (truncateState u s₁) k hk hpair.1) ih'
    | eatFromBack hst hb =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
        ext <;> simp [truncateState]
      exact .cons (hfin ▸ .eatFromBack (truncateState u s₁) hst hb) ih'
    | eatFromStock hst hs =>
      let hpair := mapDomain_sub_single (g := fun v ↦ min v u) s₁.stocks s₁.pos 1 hs
      have hfin :
          { truncateState u s₁ with
            stocks := (truncateState u s₁).stocks -
              Finsupp.single (truncateState u s₁).pos 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u
            (CamelState.mk s₁.pos (s₁.stomach + 1) s₁.back
              (s₁.stocks - Finsupp.single s₁.pos 1)) := by
        ext <;> simp [truncateState, hpair.2]
      exact .cons (hfin ▸ .eatFromStock (truncateState u s₁) hst hpair.1) ih'
    | walk x' hx' hd =>
      have hx'_min : 0 ≤ min x' u := le_min hx' hu
      have hd_min : |min x' u - (truncateState u s₁).pos| ≤ (truncateState u s₁).stomach :=
        le_trans (abs_min_sub_min_le x' s₁.pos u) hd
      let smid : CamelState :=
        { truncateState u s₁ with
          pos := min x' u,
          stomach := (truncateState u s₁).stomach - |min x' u - (truncateState u s₁).pos| }
      let δ : ℝ := |x' - s₁.pos| - |min x' u - min s₁.pos u|
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr (abs_min_sub_min_le x' s₁.pos u)
      have hδs : δ ≤ smid.stomach := by
        dsimp [smid, truncateState, δ]
        linarith
      have hfin :
          { smid with stomach := smid.stomach - δ } =
          truncateState u { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [smid, truncateState, δ]
      exact .cons (.walk (truncateState u s₁) (min x' u) hx'_min hd_min)
        ((hfin ▸ burnStomach smid hx'_min hδ0 hδs).append ih')

/-! ### Interval walk-distance accounting and $(B + 2)$-capacity jeep crossing bound -/

/-- Distance walked inside $[a, b]$ during a single step. -/
@[expose] noncomputable def CamelStep.distIn {B : ℕ} (a b : ℝ) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) : ℝ :=
  CamelStep.casesOn (motive := fun _ _ ↦ ℝ) h
    (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun x' _ _ ↦ max 0 (min (max s₁.pos x') b - max (min s₁.pos x') a))

/-- Total distance walked inside $[a, b]$ along a camel trace. -/
@[expose] noncomputable def CamelTrace.distIn {B : ℕ} (a b : ℝ) {s₁ s₂ : CamelState} :
    CamelTrace B s₁ s₂ → ℝ
  | .nil _ => 0
  | .cons h t => h.distIn a b + t.distIn a b

lemma CamelTrace.distIn_nonneg {B : ℕ} (a b : ℝ) {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    0 ≤ t.distIn a b := by
  induction t with
  | nil _ => exact le_rfl
  | cons h _ ih =>
    have h0 : 0 ≤ h.distIn a b := by cases h <;> simp [CamelStep.distIn]
    exact add_nonneg h0 ih

lemma CamelTrace.distIn_append {B : ℕ} (a b : ℝ) {s₁ s₂ s₃ : CamelState}
    (t₁ : CamelTrace B s₁ s₂) (t₂ : CamelTrace B s₂ s₃) :
    (t₁.append t₂).distIn a b = t₁.distIn a b + t₂.distIn a b := by
  induction t₁ with
  | nil _ => simp [CamelTrace.append_nil, CamelTrace.distIn]
  | cons h t₁ ih =>
    simp only [CamelTrace.append_cons, CamelTrace.distIn, ih]
    ring

lemma CamelTrace.distIn_le_walkDist {B : ℕ} {a b : ℝ} (_hab : a ≤ b) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    t.distIn a b ≤ t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.distIn, CamelTrace.walkDist_nil]
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.distIn, CamelTrace.walkDist_cons]
    have hstep : h.distIn a b ≤ h.dist := by
      cases h with
      | walk x' _ _ =>
        simp only [CamelStep.distIn, CamelStep.dist_walk]
        apply max_le (abs_nonneg _)
        rcases le_total s₁'.pos x' with hle | hge
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [min_le_left x' b, le_max_left s₁'.pos a]
        · rw [max_eq_left hge, min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [min_le_left s₁'.pos b, le_max_left x' a]
      | _ => simp [CamelStep.distIn]
    linarith

private lemma seg_split {u v a m b : ℝ} (huv : u ≤ v) (ham : a ≤ m) (hmb : m ≤ b) :
    max 0 (min v b - max u a) = max 0 (min v m - max u a) + max 0 (min v b - max u m) := by
  rcases le_total v a with hva | hav
  · have h1 : max 0 (min v b - max u a) = 0 :=
      max_eq_left (by linarith [min_le_left v b, le_max_right u a])
    have h2 : max 0 (min v m - max u a) = 0 :=
      max_eq_left (by linarith [min_le_left v m, le_max_right u a])
    have h3 : max 0 (min v b - max u m) = 0 :=
      max_eq_left (by linarith [min_le_left v b, le_max_right u m])
    linarith
  · rcases le_total b u with hbu | hub
    · have h1 : max 0 (min v b - max u a) = 0 :=
        max_eq_left (by linarith [min_le_right v b, le_max_left u a])
      have h2 : max 0 (min v m - max u a) = 0 :=
        max_eq_left (by linarith [min_le_right v m, le_max_left u a])
      have h3 : max 0 (min v b - max u m) = 0 :=
        max_eq_left (by linarith [min_le_right v b, le_max_left u m])
      linarith
    · rcases le_total v m with hvm | hmv
      · have h3 : max 0 (min v b - max u m) = 0 :=
          max_eq_left (by linarith [min_le_left v b, le_max_right u m])
        rw [h3, min_eq_left (le_trans hvm hmb), min_eq_left hvm, add_zero]
      · rcases le_total m u with hmu | hum
        · have h2 : max 0 (min v m - max u a) = 0 :=
            max_eq_left (by linarith [min_le_right v m, le_max_left u a])
          rw [h2, max_eq_left (le_trans ham hmu), max_eq_left hmu, zero_add]
        · rw [min_eq_right hmv, max_eq_right hum]
          rcases le_total u a with hua | hau <;> rcases le_total v b with hvb | hbv
          · rw [min_eq_left hvb, max_eq_right hua,
              max_eq_right (sub_nonneg.mpr (le_trans ham hmv)),
              max_eq_right (sub_nonneg.mpr hmv), max_eq_right (sub_nonneg.mpr ham)]
            ring
          · rw [min_eq_right hbv, max_eq_right hua,
              max_eq_right (sub_nonneg.mpr (le_trans ham hmb)),
              max_eq_right (sub_nonneg.mpr hmb), max_eq_right (sub_nonneg.mpr ham)]
            ring
          · rw [min_eq_left hvb, max_eq_left hau,
              max_eq_right (sub_nonneg.mpr huv),
              max_eq_right (sub_nonneg.mpr hmv), max_eq_right (sub_nonneg.mpr hum)]
            ring
          · rw [min_eq_right hbv, max_eq_left hau,
              max_eq_right (sub_nonneg.mpr hub),
              max_eq_right (sub_nonneg.mpr hmb), max_eq_right (sub_nonneg.mpr hum)]
            ring

private lemma CamelStep.distIn_split {B : ℕ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) :
    h.distIn a b = h.distIn a m + h.distIn m b := by
  cases h with
  | walk x' _ _ =>
    simp only [CamelStep.distIn]
    exact seg_split min_le_max ham hmb
  | _ => simp [CamelStep.distIn]

lemma CamelTrace.distIn_split {B : ℕ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.distIn a b = t.distIn a m + t.distIn m b := by
  induction t with
  | nil _ => simp [CamelTrace.distIn]
  | cons h _ ih =>
    simp only [CamelTrace.distIn]
    linarith [h.distIn_split ham hmb]

lemma CamelTrace.distIn_ge_of_cross_right {B : ℕ} {a b : ℝ} (hab : a ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) (hs₁ : s₁.pos ≤ a) (hs₂ : b ≤ s₂.pos) :
    b - a ≤ t.distIn a b := by
  induction t generalizing a b with
  | nil _ =>
    simp only [CamelTrace.distIn]
    linarith
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.distIn]
    rcases le_or_gt s₂'.pos a with ha2 | ha2
    · have h0 : 0 ≤ h.distIn a b := by cases h <;> simp [CamelStep.distIn]
      linarith [ih hab ha2 hs₂]
    · rcases le_or_gt b s₂'.pos with hb2 | hb2
      · have hstep : b - a ≤ h.distIn a b := by
          cases h with
          | walk x' _ _ =>
            simp only [CamelStep.distIn]
            have hle : s₁'.pos ≤ x' := le_trans hs₁ (le_trans hab hb2)
            rw [max_eq_right hle, min_eq_left hle, min_eq_right hb2, max_eq_right hs₁]
            exact le_max_right _ _
          | _ => dsimp at ha2; linarith
        linarith [tr.distIn_nonneg a b]
      · have hstep1 : s₂'.pos - a ≤ h.distIn a s₂'.pos := by
          cases h with
          | walk x' _ _ =>
            simp only [CamelStep.distIn]
            have hle : s₁'.pos ≤ x' := le_of_lt (lt_of_le_of_lt hs₁ ha2)
            rw [max_eq_right hle, min_eq_left hle, min_eq_right le_rfl, max_eq_right hs₁]
            exact le_max_right _ _
          | _ => dsimp at ha2; linarith
        have hstep2 : 0 ≤ h.distIn s₂'.pos b := by cases h <;> simp [CamelStep.distIn]
        have hrest1 : 0 ≤ tr.distIn a s₂'.pos := tr.distIn_nonneg a s₂'.pos
        have hrest2 := ih (le_of_lt hb2) le_rfl hs₂
        have hsp := h.distIn_split (le_of_lt ha2) (le_of_lt hb2)
        have hsp_tr := tr.distIn_split (le_of_lt ha2) (le_of_lt hb2)
        linarith

lemma CamelTrace.distIn_ge_of_cross_left {B : ℕ} {a b : ℝ} (hab : a ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) (hs₁ : b ≤ s₁.pos) (hs₂ : s₂.pos ≤ a) :
    b - a ≤ t.distIn a b := by
  induction t generalizing a b with
  | nil _ =>
    simp only [CamelTrace.distIn]
    linarith
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.distIn]
    rcases le_or_gt b s₂'.pos with hb2 | hb2
    · have h0 : 0 ≤ h.distIn a b := by cases h <;> simp [CamelStep.distIn]
      linarith [ih hab hb2 hs₂]
    · rcases le_or_gt s₂'.pos a with ha2 | ha2
      · have hstep : b - a ≤ h.distIn a b := by
          cases h with
          | walk x' _ _ =>
            simp only [CamelStep.distIn]
            have hge : x' ≤ s₁'.pos := le_trans ha2 (le_trans hab hs₁)
            have hx'a : x' ≤ a := ha2
            rw [max_eq_left hge, min_eq_right hge, min_eq_right hs₁, max_eq_right hx'a]
            exact le_max_right _ _
          | _ => dsimp at hb2; linarith
        linarith [tr.distIn_nonneg a b]
      · have hstep1 : b - s₂'.pos ≤ h.distIn s₂'.pos b := by
          cases h with
          | walk x' _ _ =>
            simp only [CamelStep.distIn]
            have hge : x' ≤ s₁'.pos := le_of_lt (lt_of_lt_of_le hb2 hs₁)
            rw [max_eq_left hge, min_eq_right hge, min_eq_right hs₁, max_eq_left le_rfl]
            exact le_max_right _ _
          | _ => dsimp at hb2; linarith
        have hstep2 : 0 ≤ h.distIn a s₂'.pos := by cases h <;> simp [CamelStep.distIn]
        have hrest1 : 0 ≤ tr.distIn s₂'.pos b := tr.distIn_nonneg s₂'.pos b
        have hrest2 := ih (le_of_lt ha2) le_rfl hs₂
        have hsp := h.distIn_split (le_of_lt ha2) (le_of_lt hb2)
        have hsp_tr := tr.distIn_split (le_of_lt ha2) (le_of_lt hb2)
        linarith

/-- Total fuel (stomach + back + stocks) currently located at positions $\ge a$. -/
@[expose] noncomputable def fuelRight (a : ℝ) (s : CamelState) : ℝ :=
  (if a ≤ s.pos then s.stomach + (s.back : ℝ) else 0) +
    s.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0)

lemma fuelRight_nonneg {B : ℕ} (a : ℝ) {s : CamelState} (hv : s.Valid B) :
    0 ≤ fuelRight a s := by
  simp only [CamelState.valid_iff] at hv
  rcases hv with ⟨_, hst0, _, _, _⟩
  unfold fuelRight
  apply add_nonneg
  · split_ifs
    · linarith [show (0 : ℝ) ≤ s.back by positivity]
    · exact le_rfl
  · exact Finsupp.sum_nonneg (fun _ _ ↦ by split_ifs <;> positivity)

private noncomputable def CamelStep.rightCross {B : ℕ} (a : ℝ) {s₁ s₂ : CamelState}
    (_h : CamelStep B s₁ s₂) : ℕ :=
  if s₁.pos < a ∧ a ≤ s₂.pos then 1 else 0

private noncomputable def CamelTrace.rightCross {B : ℕ} (a : ℝ) {s₁ s₂ : CamelState} :
    CamelTrace B s₁ s₂ → ℕ
  | .nil _ => 0
  | .cons h t => h.rightCross a + t.rightCross a

private lemma fuelRight_step_bound {B : ℕ} {a b : ℝ} (_hab : a ≤ b) {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (h : CamelStep B s₁ s₂) :
    fuelRight a s₂ - fuelRight a s₁ + h.distIn a b ≤
      ((B : ℝ) + 2) * (h.rightCross a : ℝ) := by
  simp only [CamelState.valid_iff] at hv
  rcases hv with ⟨_, hst0, hst2, hb, _⟩
  have hbR : (s₁.back : ℝ) ≤ B := Nat.cast_le.mpr hb
  have hb0 : (0 : ℝ) ≤ s₁.back := Nat.cast_nonneg _
  cases h with
  | drop k hk =>
    unfold fuelRight CamelStep.distIn CamelStep.rightCross
    have hrc : (if s₁.pos < a ∧ a ≤ s₁.pos then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr
        (fun (hp : s₁.pos < a ∧ a ≤ s₁.pos) ↦ False.elim (by linarith [hp.1, hp.2]))
    rw [hrc]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ _ _ ↦ by split_ifs <;> push_cast <;> ring),
      Finsupp.sum_single_index (by simp)]
    split_ifs <;> push_cast [Nat.cast_sub hk] <;> linarith
  | pickUp k hk hs =>
    unfold fuelRight CamelStep.distIn CamelStep.rightCross
    have hrc : (if s₁.pos < a ∧ a ≤ s₁.pos then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr
        (fun (hp : s₁.pos < a ∧ a ≤ s₁.pos) ↦ False.elim (by linarith [hp.1, hp.2]))
    rw [hrc]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs]
      · simp [hx]
    have hsum :
        s₁.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) =
          (s₁.stocks - Finsupp.single s₁.pos k).sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) +
            if a ≤ s₁.pos then (k : ℝ) else 0 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by split_ifs <;> push_cast <;> ring),
        Finsupp.sum_single_index (by simp)]
    rw [hsum]
    split_ifs <;> push_cast <;> linarith
  | eatFromBack hst hb1 =>
    unfold fuelRight CamelStep.distIn CamelStep.rightCross
    have hrc : (if s₁.pos < a ∧ a ≤ s₁.pos then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr
        (fun (hp : s₁.pos < a ∧ a ≤ s₁.pos) ↦ False.elim (by linarith [hp.1, hp.2]))
    rw [hrc]
    split_ifs <;> push_cast [Nat.cast_sub hb1] <;> linarith
  | eatFromStock hst hs1 =>
    unfold fuelRight CamelStep.distIn CamelStep.rightCross
    have hrc : (if s₁.pos < a ∧ a ≤ s₁.pos then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr
        (fun (hp : s₁.pos < a ∧ a ≤ s₁.pos) ↦ False.elim (by linarith [hp.1, hp.2]))
    rw [hrc]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos 1) + Finsupp.single s₁.pos 1 := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs1]
      · simp [hx]
    have hsum :
        s₁.stocks.sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) =
          (s₁.stocks - Finsupp.single s₁.pos 1).sum (fun x n ↦ if a ≤ x then (n : ℝ) else 0) +
            if a ≤ s₁.pos then (1 : ℝ) else 0 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by split_ifs <;> push_cast <;> ring),
        Finsupp.sum_single_index (by simp)]
      simp only [Nat.cast_one]
    rw [hsum]
    split_ifs <;> push_cast <;> linarith
  | walk x' hx' hd =>
    unfold fuelRight CamelStep.distIn CamelStep.rightCross
    dsimp only
    by_cases hs1 : a ≤ s₁.pos <;> by_cases hx1 : a ≤ x'
    · have hnot : ¬(s₁.pos < a ∧ a ≤ x') := fun h ↦ not_lt_of_ge hs1 h.1
      have hrc : (if s₁.pos < a ∧ a ≤ x' then (1 : ℕ) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun (hp : s₁.pos < a ∧ a ≤ x') ↦ False.elim (hnot hp))
      rw [hrc]
      simp only [hs1, hx1, ↓reduceIte, Nat.cast_zero, mul_zero]
      have hdist_le : max 0 (min (max s₁.pos x') b - max (min s₁.pos x') a) ≤ |x' - s₁.pos| := by
        apply max_le (abs_nonneg _)
        rcases le_total s₁.pos x' with hle | hge
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [min_le_left x' b, le_max_left s₁.pos a]
        · rw [max_eq_left hge, min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [min_le_left s₁.pos b, le_max_left x' a]
      linarith
    · have hnot : ¬(s₁.pos < a ∧ a ≤ x') := fun h ↦ hx1 h.2
      have hrc : (if s₁.pos < a ∧ a ≤ x' then (1 : ℕ) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun (hp : s₁.pos < a ∧ a ≤ x') ↦ False.elim (hnot hp))
      rw [hrc]
      simp only [hs1, hx1, ↓reduceIte, Nat.cast_zero, mul_zero]
      have hx'a : x' ≤ a := le_of_lt (not_le.mp hx1)
      have hge : x' ≤ s₁.pos := le_trans hx'a hs1
      have habs : |x' - s₁.pos| = -(x' - s₁.pos) := abs_of_nonpos (sub_nonpos.mpr hge)
      have hdist_le : max 0 (min (max s₁.pos x') b - max (min s₁.pos x') a) ≤ s₁.pos - a := by
        apply max_le (sub_nonneg.mpr hs1)
        rw [max_eq_left hge, min_eq_right hge, max_eq_right hx'a]
        linarith [min_le_left s₁.pos b]
      linarith
    · have hcross : s₁.pos < a ∧ a ≤ x' := ⟨not_le.mp hs1, hx1⟩
      have hrc : (if s₁.pos < a ∧ a ≤ x' then (1 : ℕ) else 0) = 1 :=
        ite_eq_left_iff.mpr (fun (hn : ¬(s₁.pos < a ∧ a ≤ x')) ↦ False.elim (hn hcross))
      rw [hrc]
      simp only [hs1, hx1, ↓reduceIte, Nat.cast_one, mul_one]
      have hle : s₁.pos ≤ x' := le_of_lt (lt_of_lt_of_le (not_le.mp hs1) hx1)
      have habs : |x' - s₁.pos| = x' - s₁.pos := abs_of_nonneg (sub_nonneg.mpr hle)
      have hdist_le : max 0 (min (max s₁.pos x') b - max (min s₁.pos x') a) ≤ x' - a := by
        apply max_le (sub_nonneg.mpr hx1)
        rw [max_eq_right hle, min_eq_left hle, max_eq_right (le_of_lt (not_le.mp hs1))]
        linarith [min_le_left x' b]
      linarith
    · have hnot : ¬(s₁.pos < a ∧ a ≤ x') := fun h ↦ hx1 h.2
      have hrc : (if s₁.pos < a ∧ a ≤ x' then (1 : ℕ) else 0) = 0 :=
        ite_eq_right_iff.mpr (fun (hp : s₁.pos < a ∧ a ≤ x') ↦ False.elim (hnot hp))
      rw [hrc]
      simp only [hs1, hx1, ↓reduceIte, Nat.cast_zero, mul_zero]
      have h0 : max 0 (min (max s₁.pos x') b - max (min s₁.pos x') a) = 0 := by
        apply max_eq_left
        have hmax_lt : max s₁.pos x' < a := max_lt (not_le.mp hs1) (not_le.mp hx1)
        linarith [min_le_left (max s₁.pos x') b, le_max_right (min s₁.pos x') a]
      linarith

private lemma fuelRight_trace_bound {B : ℕ} {a b : ℝ} (hab : a ≤ b) {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    fuelRight a s₂ - fuelRight a s₁ + t.distIn a b ≤
      ((B : ℝ) + 2) * (t.rightCross a : ℝ) := by
  induction t with
  | nil _ => simp [CamelTrace.distIn, CamelTrace.rightCross]
  | cons h tr ih =>
    simp only [CamelTrace.distIn, CamelTrace.rightCross]
    have h1 := fuelRight_step_bound hab hv h
    have h2 := ih (h.valid hv)
    push_cast
    linarith

private noncomputable def CamelTrace.innerPts {B : ℕ} (a' a : ℝ) {s₁ s₂ : CamelState} :
    CamelTrace B s₁ s₂ → Finset ℝ
  | .nil s => if a' < s.pos ∧ s.pos < a then {s.pos} else ∅
  | @cons _ s₁ _ _ _ tr =>
    (if a' < s₁.pos ∧ s₁.pos < a then {s₁.pos} else ∅) ∪ tr.innerPts a' a

private lemma CamelTrace.start_notMem_innerPts {B : ℕ} {a' a : ℝ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hno : t.innerPts a' a = ∅) :
    ¬(a' < s₁.pos ∧ s₁.pos < a) := by
  cases t with
  | nil =>
    dsimp only [CamelTrace.innerPts] at hno
    intro h
    have hite : (if a' < s₁.pos ∧ s₁.pos < a then ({s₁.pos} : Finset ℝ) else ∅) = {s₁.pos} :=
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))
    rw [hite] at hno
    exact Finset.singleton_ne_empty _ hno
  | cons _ tr =>
    dsimp only [CamelTrace.innerPts] at hno
    rw [Finset.union_eq_empty] at hno
    intro h
    have hite : (if a' < s₁.pos ∧ s₁.pos < a then ({s₁.pos} : Finset ℝ) else ∅) = {s₁.pos} :=
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))
    rw [hite] at hno
    exact Finset.singleton_ne_empty _ hno.1

private lemma CamelTrace.mem_innerPts_bounds {B : ℕ} {a' a p : ℝ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hp : p ∈ t.innerPts a' a) :
    a' < p ∧ p < a := by
  induction t with
  | nil s =>
    simp only [CamelTrace.innerPts] at hp
    split_ifs at hp with h
    · simp only [Finset.mem_singleton] at hp; subst hp; exact h
    · simp at hp
  | cons _ tr ih =>
    simp only [CamelTrace.innerPts, Finset.mem_union] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 with h
      · simp only [Finset.mem_singleton] at h1; subst h1; exact h
      · simp at h1
    · exact ih h2

private lemma CamelTrace.innerPts_subset_left {B : ℕ} {a' p a : ℝ} (hpa : p ≤ a)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.innerPts a' p ⊆ t.innerPts a' a := by
  intro q hq
  induction t with
  | nil s =>
    simp only [CamelTrace.innerPts] at hq ⊢
    split_ifs at hq with h
    · simp only [Finset.mem_singleton] at hq
      subst hq
      have h' : a' < s.pos ∧ s.pos < a := ⟨h.1, lt_of_lt_of_le h.2 hpa⟩
      simp [h']
    · simp at hq
  | @cons s₁' _ _ _ tr ih =>
    simp only [CamelTrace.innerPts, Finset.mem_union] at hq ⊢
    rcases hq with h1 | h2
    · left
      split_ifs at h1 with h
      · simp only [Finset.mem_singleton] at h1
        subst h1
        have h' : a' < s₁'.pos ∧ s₁'.pos < a := ⟨h.1, lt_of_lt_of_le h.2 hpa⟩
        simp [h']
      · simp at h1
    · exact Or.inr (ih h2)

private lemma CamelTrace.innerPts_subset_right {B : ℕ} {a' p a : ℝ} (ha'p : a' ≤ p)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.innerPts p a ⊆ t.innerPts a' a := by
  intro q hq
  induction t with
  | nil s =>
    simp only [CamelTrace.innerPts] at hq ⊢
    split_ifs at hq with h
    · simp only [Finset.mem_singleton] at hq
      subst hq
      have h' : a' < s.pos ∧ s.pos < a := ⟨lt_of_le_of_lt ha'p h.1, h.2⟩
      simp [h']
    · simp at hq
  | @cons s₁' _ _ _ tr ih =>
    simp only [CamelTrace.innerPts, Finset.mem_union] at hq ⊢
    rcases hq with h1 | h2
    · left
      split_ifs at h1 with h
      · simp only [Finset.mem_singleton] at h1
        subst h1
        have h' : a' < s₁'.pos ∧ s₁'.pos < a := ⟨lt_of_le_of_lt ha'p h.1, h.2⟩
        simp [h']
      · simp at h1
    · exact Or.inr (ih h2)

private lemma exists_split_first_rightCross {B : ℕ} {a' m a : ℝ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hc : 1 ≤ t.rightCross m) :
    ∃ (sm₁ sm₂ : CamelState) (t₁ : CamelTrace B s₁ sm₁) (h : CamelStep B sm₁ sm₂)
      (t₂ : CamelTrace B sm₂ s₂),
      sm₁.pos < m ∧ m ≤ sm₂.pos ∧
      t.rightCross m = 1 + t₂.rightCross m ∧
      t₂.innerPts a' a ⊆ t.innerPts a' a ∧
      ∀ (u v : ℝ), t.distIn u v = t₁.distIn u v + h.distIn u v + t₂.distIn u v := by
  induction t with
  | nil _ => simp [CamelTrace.rightCross] at hc
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.rightCross] at hc
    by_cases hcr : s₁'.pos < m ∧ m ≤ s₂'.pos
    · have h1 : h.rightCross m = 1 := ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcr))
      exact ⟨s₁', s₂', .nil s₁', h, tr, hcr.1, hcr.2,
        by simp [CamelTrace.rightCross, h1],
        fun q hq ↦ by simp only [CamelTrace.innerPts, Finset.mem_union]; exact Or.inr hq,
        fun u v ↦ by simp [CamelTrace.distIn]⟩
    · have h0 : h.rightCross m = 0 := ite_eq_right_iff.mpr (fun hp ↦ False.elim (hcr hp))
      rcases ih (by omega) with ⟨sm₁, sm₂, t₁, hs, t₂, hsm1, hsm2, hcr_eq, hsub, hd_eq⟩
      refine ⟨sm₁, sm₂, .cons h t₁, hs, t₂, hsm1, hsm2, ?_, ?_, ?_⟩
      · simp only [CamelTrace.rightCross, h0]; omega
      · intro q hq
        simp only [CamelTrace.innerPts, Finset.mem_union]
        exact Or.inr (hsub hq)
      · intro u v
        simp only [CamelTrace.distIn, hd_eq u v]
        ring

private lemma exists_visit_lt_of_rightCross_pos {B : ℕ} {a' m a : ℝ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hc : 1 ≤ t.rightCross m) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos < m ∧ 1 ≤ t₂.rightCross m ∧
      t₂.innerPts a' a ⊆ t.innerPts a' a ∧
      ∀ (u v : ℝ), t.distIn u v = t₁.distIn u v + t₂.distIn u v := by
  induction t with
  | nil _ => simp [CamelTrace.rightCross] at hc
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.rightCross] at hc
    by_cases hlt : s₁'.pos < m
    · exact ⟨s₁', .nil s₁', .cons h tr, hlt, by simp only [CamelTrace.rightCross]; omega,
        Finset.Subset.rfl,
        fun u v ↦ by simp [CamelTrace.distIn]⟩
    · have h0 : h.rightCross m = 0 := ite_eq_right_iff.mpr (fun hp ↦ False.elim (hlt hp.1))
      rcases ih (by omega) with ⟨sm, t₁, t₂, hsm, hrc2, hsub, hd_eq⟩
      refine ⟨sm, .cons h t₁, t₂, hsm, hrc2, ?_, ?_⟩
      · intro q hq
        simp only [CamelTrace.innerPts, Finset.mem_union]
        exact Or.inr (hsub hq)
      · intro u v
        simp only [CamelTrace.distIn, hd_eq u v]
        ring

private lemma fuelRight_anti {B : ℕ} {a' a : ℝ} (ha' : a' ≤ a) {s : CamelState} (hv : s.Valid B) :
    fuelRight a s ≤ fuelRight a' s := by
  simp only [CamelState.valid_iff] at hv
  rcases hv with ⟨_, hst0, _, _, _⟩
  unfold fuelRight
  apply add_le_add
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans ha' h1)
    · linarith [show (0 : ℝ) ≤ s.back by positivity]
    · exact le_rfl
  · apply Finsupp.sum_le_sum
    intro x _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans ha' h1)
    · positivity
    · exact le_rfl

/-- Jeep three-pass crossing bound accounting for fuel remaining at positions $\ge a$ at the end
of the trace: if $s_1.\mathrm{pos} \le a' \le a \le b$, $\mathrm{fuelRight}(a', s_1) = 0$, and
$\mathrm{fuelRight}(a, s_2) + t.\mathrm{distIn}(a, b) > B + 2$, then the camel crosses every
point of $(a', a)$ at least three times and walks at least $3(a - a')$ miles inside $[a', a]$. -/
theorem jeep_three_pass_bound_of_end_fuel {B : ℕ} {a' a b : ℝ} (ha' : a' ≤ a) (hab : a ≤ b)
    {s₁ s₂ : CamelState} (hv : s₁.Valid B) (hs₁ : s₁.pos ≤ a') (hfuel0 : fuelRight a' s₁ = 0)
    (t : CamelTrace B s₁ s₂) (hdef : (B : ℝ) + 2 < fuelRight a s₂ + t.distIn a b) :
    3 * (a - a') ≤ t.distIn a' a := by
  suffices hgen : ∀ (k : ℕ) {a' a : ℝ} (ha' : a' ≤ a) (hab : a ≤ b)
      (hs₁ : s₁.pos ≤ a') (hfuel0 : fuelRight a' s₁ = 0),
      (t.innerPts a' a).card ≤ k → (B : ℝ) + 2 < fuelRight a s₂ + t.distIn a b →
      3 * (a - a') ≤ t.distIn a' a from
    hgen (t.innerPts a' a).card ha' hab hs₁ hfuel0 le_rfl hdef
  intro k
  induction k with
  | zero =>
    intro a' a ha' hab hs₁ hfuel0 hcard hdef
    by_cases heq : a' = a
    · subst heq; simp only [sub_self, mul_zero]; exact t.distIn_nonneg a' a'
    have ha'_lt : a' < a := lt_of_le_of_ne ha' heq
    have hno : t.innerPts a' a = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    set m : ℝ := (a' + a) / 2
    have ha'm : a' < m := by simp only [m]; linarith
    have hma : m < a := by simp only [m]; linarith
    have hmb : m ≤ b := le_trans (le_of_lt hma) hab
    have hfuel0_m : fuelRight m s₁ = 0 :=
      le_antisymm (hfuel0 ▸ fuelRight_anti (le_of_lt ha'm) hv) (fuelRight_nonneg m hv)
    have htr_m := fuelRight_trace_bound hmb hv t
    have hfr2_ma := fuelRight_anti (le_of_lt hma) (t.valid hv)
    have hsp_mb := t.distIn_split (le_of_lt hma) hab
    have hdef_m : (B : ℝ) + 2 < fuelRight m s₂ + t.distIn m b := by linarith [t.distIn_nonneg m a]
    have hB2_pos : (0 : ℝ) < (B : ℝ) + 2 := by positivity
    have hcross2 : 2 ≤ t.rightCross m := by
      by_contra hlt
      push Not at hlt
      have hle1 : (t.rightCross m : ℝ) ≤ 1 := by exact_mod_cast (show t.rightCross m ≤ 1 by omega)
      nlinarith
    rcases exists_split_first_rightCross (a' := a') (a := a) (m := m) t (by omega) with
      ⟨sm₁, sm₂, t₁, h₁, t_rest, _, hsm2_m, hcr_eq, hsub_rest, hd_eq1⟩
    have hno_rest : t_rest.innerPts a' a = ∅ := Finset.subset_empty.mp (hno ▸ hsub_rest)
    have hsm2_not : ¬(a' < sm₂.pos ∧ sm₂.pos < a) := t_rest.start_notMem_innerPts hno_rest
    have hsm2_ge : a ≤ sm₂.pos := by
      by_contra hlt
      push Not at hlt
      exact hsm2_not ⟨lt_of_lt_of_le ha'm hsm2_m, hlt⟩
    have hcr_rest : 1 ≤ t_rest.rightCross m := by omega
    rcases exists_visit_lt_of_rightCross_pos (a' := a') (a := a) (m := m) t_rest hcr_rest with
      ⟨sm₃, t₂, t₃, hsm3_m, hcr_t3, hsub_t3, hd_eq2⟩
    have hno_t3 : t₃.innerPts a' a = ∅ := Finset.subset_empty.mp (hno_rest ▸ hsub_t3)
    have hsm3_not : ¬(a' < sm₃.pos ∧ sm₃.pos < a) := t₃.start_notMem_innerPts hno_t3
    have hsm3_le : sm₃.pos ≤ a' := by
      by_contra hgt
      push Not at hgt
      exact hsm3_not ⟨hgt, lt_trans hsm3_m hma⟩
    rcases exists_split_first_rightCross (a' := a') (a := a) (m := m) t₃ hcr_t3 with
      ⟨sm₃', sm₄, t₃a, h₃, t₄, _, hsm4_m, _, hsub_t4, hd_eq3⟩
    have hno_t4 : t₄.innerPts a' a = ∅ := Finset.subset_empty.mp (hno_t3 ▸ hsub_t4)
    have hsm4_not : ¬(a' < sm₄.pos ∧ sm₄.pos < a) := t₄.start_notMem_innerPts hno_t4
    have hsm4_ge : a ≤ sm₄.pos := by
      by_contra hlt
      push Not at hlt
      exact hsm4_not ⟨lt_of_lt_of_le ha'm hsm4_m, hlt⟩
    have hp1 : a - a' ≤ t₁.distIn a' a + h₁.distIn a' a := by
      have h1 := (t₁.append (.cons h₁ (.nil sm₂))).distIn_ge_of_cross_right ha' hs₁ hsm2_ge
      rw [CamelTrace.distIn_append] at h1
      simp only [CamelTrace.distIn, add_zero] at h1
      exact h1
    have hp2 : a - a' ≤ t₂.distIn a' a :=
      t₂.distIn_ge_of_cross_left ha' hsm2_ge hsm3_le
    have hp3 : a - a' ≤ t₃a.distIn a' a + h₃.distIn a' a := by
      have h3 := (t₃a.append (.cons h₃ (.nil sm₄))).distIn_ge_of_cross_right ha' hsm3_le hsm4_ge
      rw [CamelTrace.distIn_append] at h3
      simp only [CamelTrace.distIn, add_zero] at h3
      exact h3
    have htot := hd_eq1 a' a
    rw [hd_eq2 a' a, hd_eq3 a' a] at htot
    linarith [t₄.distIn_nonneg a' a]
  | succ k ih =>
    intro a' a ha' hab hs₁ hfuel0 hcard hdef
    by_cases h0 : (t.innerPts a' a).card ≤ k
    · exact ih ha' hab hs₁ hfuel0 h0 hdef
    · have hpos : 0 < (t.innerPts a' a).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      rcases t.mem_innerPts_bounds hp with ⟨ha'p, hpa⟩
      have hsub1 : t.innerPts a' p ⊂ t.innerPts a' a :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨t.innerPts_subset_left (le_of_lt hpa),
           fun heq ↦ (t.mem_innerPts_bounds (heq ▸ hp)).2.false⟩
      have hsub2 : t.innerPts p a ⊂ t.innerPts a' a :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨t.innerPts_subset_right (le_of_lt ha'p),
           fun heq ↦ (t.mem_innerPts_bounds (heq ▸ hp)).1.false⟩
      have hcard1 : (t.innerPts a' p).card ≤ k := by
        have := Finset.card_lt_card hsub1; omega
      have hcard2 : (t.innerPts p a).card ≤ k := by
        have := Finset.card_lt_card hsub2; omega
      have hfuel0_p : fuelRight p s₁ = 0 :=
        le_antisymm (hfuel0 ▸ fuelRight_anti (le_of_lt ha'p) hv) (fuelRight_nonneg p hv)
      have hfr2_pa := fuelRight_anti (le_of_lt hpa) (t.valid hv)
      have hdef_p : (B : ℝ) + 2 < fuelRight p s₂ + t.distIn p b := by
        have := t.distIn_split (le_of_lt hpa) hab
        linarith [t.distIn_nonneg p a]
      have hb1 := ih (le_of_lt ha'p) (le_trans (le_of_lt hpa) hab) hs₁ hfuel0 hcard1 hdef_p
      have hb2 := ih (le_of_lt hpa) hab (le_trans hs₁ (le_of_lt ha'p)) hfuel0_p hcard2 hdef
      have hsp := t.distIn_split (le_of_lt ha'p) (le_of_lt hpa)
      linarith

/-- Jeep three-pass crossing bound: if a camel starts at $s_1.\mathrm{pos} \le a' \le a$ with zero
fuel stored at positions $\ge a'$ and walks more than $B + 2$ miles inside $[a, b]$ ($a \le b$),
then it crosses every point of $(a', a)$ at least three times (right, left, right) and therefore
walks at least $3(a - a')$ miles inside $[a', a]$. -/
theorem jeep_three_pass_bound {B : ℕ} {a' a b : ℝ} (ha' : a' ≤ a) (hab : a ≤ b)
    {s₁ s₂ : CamelState} (hv : s₁.Valid B) (hs₁ : s₁.pos ≤ a') (hfuel0 : fuelRight a' s₁ = 0)
    (t : CamelTrace B s₁ s₂) (hdef : (B : ℝ) + 2 < t.distIn a b) :
    3 * (a - a') ≤ t.distIn a' a :=
  jeep_three_pass_bound_of_end_fuel ha' hab hv hs₁ hfuel0 t
    (by linarith [fuelRight_nonneg a (t.valid hv)])

end Papers.arxiv_2404_02828

