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

public import Papers.arxiv_2404_02828.OrigAndJeepUpperBounds

/-!
# Trace Infrastructure and Preparatory Transport for `B = 2` Lower Bounds

This module provides trace-transformation and preparatory transport primitives supporting
Lemma 3.4, Theorem 3.5, and Theorem 3.6 of Michiel de Bondt,
*"A camel with a less strict diet"*, `arXiv:2404.02828v1`, Section 3.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Untouched stocks and spatial translation -/

private lemma b2_mapDomain_sub_single {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ)
    (hk : k ≤ f x) :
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

/-- Adding an untouched extra stock `extra` to every state preserves any trace. -/
noncomputable def b2AddStocksTrace {B : ℕ} (extra : ℝ →₀ ℕ) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    CamelTrace B { s₁ with stocks := s₁.stocks + extra }
      { s₂ with stocks := s₂.stocks + extra } :=
  match t with
  | .nil s => .nil { s with stocks := s.stocks + extra }
  | .cons h tr => by
    have ih := b2AddStocksTrace extra tr
    cases h with
    | drop k hk =>
      have hfin :
          { s₁ with
            back := s₁.back - k,
            stocks := (s₁.stocks + extra) + Finsupp.single s₁.pos k } =
          { s₁ with
            back := s₁.back - k,
            stocks := (s₁.stocks + Finsupp.single s₁.pos k) + extra } := by
        ext <;> simp [add_comm, add_left_comm]
      exact .cons (hfin ▸ .drop { s₁ with stocks := s₁.stocks + extra } k hk) ih
    | pickUp k hk hs =>
      have hs' : k ≤ (s₁.stocks + extra) s₁.pos := by
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      have hsub : (s₁.stocks + extra) - Finsupp.single s₁.pos k =
          (s₁.stocks - Finsupp.single s₁.pos k) + extra := by
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hy : y = s₁.pos
        · subst hy; simp only [Finsupp.single_eq_same]; omega
        · simp [hy]
      have hfin :
          { s₁ with
            back := s₁.back + k,
            stocks := (s₁.stocks + extra) - Finsupp.single s₁.pos k } =
          { s₁ with
            back := s₁.back + k,
            stocks := (s₁.stocks - Finsupp.single s₁.pos k) + extra } := by
        ext <;> simp [hsub]
      exact .cons (hfin ▸ .pickUp { s₁ with stocks := s₁.stocks + extra } k hk hs') ih
    | eatFromBack hst hb =>
      exact .cons (.eatFromBack { s₁ with stocks := s₁.stocks + extra } hst hb) ih
    | eatFromStock hst hs =>
      have hs' : 1 ≤ (s₁.stocks + extra) s₁.pos := by
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      have hsub : (s₁.stocks + extra) - Finsupp.single s₁.pos 1 =
          (s₁.stocks - Finsupp.single s₁.pos 1) + extra := by
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hy : y = s₁.pos
        · subst hy; simp only [Finsupp.single_eq_same]; omega
        · simp [hy]
      have hfin :
          { s₁ with
            stomach := s₁.stomach + 1,
            stocks := (s₁.stocks + extra) - Finsupp.single s₁.pos 1 } =
          { s₁ with
            stomach := s₁.stomach + 1,
            stocks := (s₁.stocks - Finsupp.single s₁.pos 1) + extra } := by
        ext <;> simp [hsub]
      exact .cons (hfin ▸ .eatFromStock { s₁ with stocks := s₁.stocks + extra } hst hs') ih
    | walk x' hx' hd =>
      exact .cons (.walk { s₁ with stocks := s₁.stocks + extra } x' hx' hd) ih

lemma b2AddStocksTrace_maxPos {B : ℕ} (extra : ℝ →₀ ℕ) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    (b2AddStocksTrace extra t).maxPos = t.maxPos := by
  induction t with
  | nil _ => rfl
  | cons h _ ih =>
    cases h <;> simp [b2AddStocksTrace, CamelTrace.maxPos_cons, ih]

/-- Spatial translation of a camel state by `x₀ : ℝ` for `B = 2` constructions. -/
@[expose] noncomputable def b2ShiftState (x₀ : ℝ) (s : CamelState) : CamelState where
  pos := s.pos + x₀
  stomach := s.stomach
  back := s.back
  stocks := s.stocks.mapDomain (fun y ↦ y + x₀)

@[simp] lemma b2ShiftState_pos (x₀ : ℝ) (s : CamelState) :
    (b2ShiftState x₀ s).pos = s.pos + x₀ := rfl
@[simp] lemma b2ShiftState_stomach (x₀ : ℝ) (s : CamelState) :
    (b2ShiftState x₀ s).stomach = s.stomach := rfl
@[simp] lemma b2ShiftState_back (x₀ : ℝ) (s : CamelState) :
    (b2ShiftState x₀ s).back = s.back := rfl
@[simp] lemma b2ShiftState_stocks (x₀ : ℝ) (s : CamelState) :
    (b2ShiftState x₀ s).stocks = s.stocks.mapDomain (fun y ↦ y + x₀) := rfl

private noncomputable def b2ShiftStep {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) :
    CamelStep B (b2ShiftState x₀ s₁) (b2ShiftState x₀ s₂) := by
  cases h with
  | drop k hk =>
    have hk' : k ≤ (b2ShiftState x₀ s₁).back := by simpa [b2ShiftState] using hk
    have hfin :
        { b2ShiftState x₀ s₁ with
          back := (b2ShiftState x₀ s₁).back - k,
          stocks := (b2ShiftState x₀ s₁).stocks + Finsupp.single (b2ShiftState x₀ s₁).pos k } =
        b2ShiftState x₀
          { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
      ext <;> simp [b2ShiftState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    exact hfin ▸ .drop (b2ShiftState x₀ s₁) k hk'
  | pickUp k hk hs =>
    have hk' : (b2ShiftState x₀ s₁).back + k ≤ B := by simpa [b2ShiftState] using hk
    let hpair := b2_mapDomain_sub_single (g := fun y ↦ y + x₀) s₁.stocks s₁.pos k hs
    have hfin :
        { b2ShiftState x₀ s₁ with
          back := (b2ShiftState x₀ s₁).back + k,
          stocks := (b2ShiftState x₀ s₁).stocks - Finsupp.single (b2ShiftState x₀ s₁).pos k } =
        b2ShiftState x₀
          { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
      ext <;> simp [b2ShiftState, hpair.2]
    exact hfin ▸ .pickUp (b2ShiftState x₀ s₁) k hk' hpair.1
  | eatFromBack hst hb =>
    have hst' : (b2ShiftState x₀ s₁).stomach ≤ 1 := by simpa [b2ShiftState] using hst
    have hb' : 1 ≤ (b2ShiftState x₀ s₁).back := by simpa [b2ShiftState] using hb
    have hfin :
        { b2ShiftState x₀ s₁ with
          back := (b2ShiftState x₀ s₁).back - 1,
          stomach := (b2ShiftState x₀ s₁).stomach + 1 } =
        b2ShiftState x₀ { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [b2ShiftState]
    exact hfin ▸ .eatFromBack (b2ShiftState x₀ s₁) hst' hb'
  | eatFromStock hst hs =>
    have hst' : (b2ShiftState x₀ s₁).stomach ≤ 1 := by simpa [b2ShiftState] using hst
    let hpair := b2_mapDomain_sub_single (g := fun y ↦ y + x₀) s₁.stocks s₁.pos 1 hs
    have hfin :
        { b2ShiftState x₀ s₁ with
          stocks := (b2ShiftState x₀ s₁).stocks - Finsupp.single (b2ShiftState x₀ s₁).pos 1,
          stomach := (b2ShiftState x₀ s₁).stomach + 1 } =
        b2ShiftState x₀
          { s₁ with stocks := s₁.stocks - Finsupp.single s₁.pos 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [b2ShiftState, hpair.2]
    exact hfin ▸ .eatFromStock (b2ShiftState x₀ s₁) hst' hpair.1
  | walk x' hx' hd =>
    have hx'_sh : 0 ≤ x' + x₀ := add_nonneg hx' hx₀
    have hd_sh : |(x' + x₀) - (b2ShiftState x₀ s₁).pos| ≤ (b2ShiftState x₀ s₁).stomach := by
      simpa [b2ShiftState] using hd
    have hfin :
        { b2ShiftState x₀ s₁ with
          pos := x' + x₀,
          stomach := (b2ShiftState x₀ s₁).stomach - |(x' + x₀) - (b2ShiftState x₀ s₁).pos| } =
        b2ShiftState x₀ { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
      ext <;> simp [b2ShiftState]
    exact hfin ▸ .walk (b2ShiftState x₀ s₁) (x' + x₀) hx'_sh hd_sh

/-- Translate every step of a trace by `x₀ ≥ 0`. -/
noncomputable def b2ShiftTrace {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    CamelTrace B (b2ShiftState x₀ s₁) (b2ShiftState x₀ s₂) :=
  match t with
  | .nil s => .nil (b2ShiftState x₀ s)
  | .cons h tr => .cons (b2ShiftStep hx₀ h) (b2ShiftTrace hx₀ tr)

lemma b2ShiftTrace_maxPos {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    (b2ShiftTrace hx₀ t).maxPos = t.maxPos + x₀ := by
  induction t with
  | nil _ => simp [b2ShiftTrace]
  | cons _ tr ih =>
    simp [b2ShiftTrace, CamelTrace.maxPos_cons, b2ShiftState_pos, ih, max_add_add_right]

/-! ### Base round-trip constructions for `B = 2` -/

/-- With `N ≥ 2` bananas and `B = 2`, the camel can always penetrate `1` mile and return. -/
lemma b2_round_trip_one_of_ge2 {N : ℝ} (hN2 : 2 ≤ N) : CanRoundTrip 2 N 1 := by
  let s₀ := initialState N
  have hfl2 : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf0 : 0 ≤ s₀.stomach := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hf1 : s₀.stomach < 1 := by
    simp only [s₀, initialState_stomach]
    linarith [Nat.lt_floor_add_one N]
  have hs0_0 : 1 ≤ s₀.stocks s₀.pos := by
    have h1 : 1 ≤ ⌊N⌋₊ := by omega
    simpa [s₀] using h1
  let s₁ : CamelState :=
    { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  have hs1_0 : 1 ≤ s₁.stocks s₁.pos := by
    simp only [s₁, s₀, initialState_pos, initialState_stocks, Finsupp.coe_tsub,
      Pi.sub_apply, Finsupp.single_eq_same]
    omega
  let s₂ : CamelState :=
    { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
  have hs2_pos : s₂.pos = 0 := rfl
  have hs2_st : s₂.stomach = s₀.stomach + 1 := rfl
  let s₃ : CamelState := { s₂ with pos := 1, stomach := s₂.stomach - |(1 : ℝ) - s₂.pos| }
  have hs3_pos : s₃.pos = 1 := rfl
  have hs3_st : s₃.stomach = s₀.stomach := by
    dsimp [s₃]; rw [hs2_pos, hs2_st]; norm_num
  let s₄ : CamelState := { s₃ with back := s₃.back - 1, stomach := s₃.stomach + 1 }
  have hs4_pos : s₄.pos = 1 := rfl
  have hs4_st : s₄.stomach = s₀.stomach + 1 := by simp [s₄, hs3_st]
  let s₅ : CamelState := { s₄ with pos := 0, stomach := s₄.stomach - |(0 : ℝ) - s₄.pos| }
  let tr₁ : CamelTrace 2 s₀ s₃ :=
    .cons (.eatFromStock s₀ (by linarith) hs0_0)
      (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs1_0)
        (.cons (.walk s₂ 1 zero_le_one (by rw [hs2_pos, hs2_st]; norm_num; linarith))
          (.nil s₃)))
  let tr₂ : CamelTrace 2 s₃ s₅ :=
    .cons (.eatFromBack s₃ (by linarith) (by simp [s₃, s₂, s₁, s₀]))
      (.cons (.walk s₄ 0 le_rfl (by rw [hs4_pos, hs4_st]; norm_num; linarith))
        (.nil s₅))
  refine ⟨s₅, tr₁.append tr₂, rfl, ?_⟩
  rw [CamelTrace.maxPos_append]
  exact le_trans (le_of_eq hs3_pos.symm) (le_trans tr₁.right_le_maxPos (le_max_left _ _))

/-- For `2 ≤ N ≤ 4` and `B = 2`, the camel can penetrate `N / 2` miles and return. -/
lemma b2_round_trip_le4 {N : ℝ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4) :
    CanRoundTrip 2 N (N / 2) := by
  rcases eq_or_lt_of_le hN4 with rfl | hN4_lt
  · simpa [show (4 : ℝ) / 2 = 2 by norm_num] using theorem_2_2_misprint_counterexample.1
  · rcases lt_or_ge N 3 with hN3_lt | hN3_ge
    · have hfl : ⌊N⌋₊ = 2 := Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith,
        by norm_num; linarith⟩
      let s₀ := initialState N
      let f : ℝ := s₀.stomach
      have hf0 : 0 ≤ f := by simp only [f, s₀, initialState_stomach, hfl]; norm_num; linarith
      have hf1 : f < 1 := by simp only [f, s₀, initialState_stomach, hfl]; norm_num; linarith
      have hs0_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl]
      let s₁ : CamelState :=
        { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs1_0 : 1 ≤ s₁.stocks s₁.pos := by
        simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl, Finsupp.coe_tsub,
          Pi.sub_apply, Finsupp.single_eq_same]
        omega
      let s₂ : CamelState :=
        { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
      have hs2_pos : s₂.pos = 0 := rfl
      have hs2_st : s₂.stomach = 1 + f := by simp [s₂, s₁, f]; ring
      let s₃ : CamelState := { s₂ with pos := f, stomach := s₂.stomach - |f - s₂.pos| }
      have hs3_pos : s₃.pos = f := rfl
      have hs3_st : s₃.stomach = 1 := by
        dsimp [s₃]; rw [hs2_pos, hs2_st, sub_zero, abs_of_nonneg hf0]; ring
      let s₄ : CamelState := { s₃ with back := s₃.back - 1, stomach := s₃.stomach + 1 }
      have hs4_pos : s₄.pos = f := rfl
      have hs4_st : s₄.stomach = 2 := by dsimp [s₄]; rw [hs3_st]; norm_num
      have hN_eq : N = 2 + f := by
        simp only [f, s₀, initialState_stomach, hfl]; norm_num
      have hd_half : |N / 2 - s₄.pos| = 1 - f / 2 := by
        rw [hs4_pos, hN_eq, show (2 + f) / 2 - f = 1 - f / 2 by ring,
          abs_of_nonneg (by linarith)]
      let s₅ : CamelState := { s₄ with pos := N / 2, stomach := s₄.stomach - |N / 2 - s₄.pos| }
      have hs5_pos : s₅.pos = N / 2 := rfl
      have hs5_st : s₅.stomach = N / 2 := by
        dsimp [s₅]; rw [hs4_st, hd_half, hN_eq]; ring
      let s₆ : CamelState := { s₅ with pos := 0, stomach := s₅.stomach - |0 - s₅.pos| }
      let tr₁ : CamelTrace 2 s₀ s₅ :=
        .cons (.eatFromStock s₀ (by change f ≤ 1; linarith) hs0_0)
          (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs1_0)
            (.cons (.walk s₂ f hf0 (by
              rw [hs2_pos, hs2_st, sub_zero, abs_of_nonneg hf0]; linarith))
              (.cons (.eatFromBack s₃ (by linarith) (by simp [s₃, s₂, s₁, s₀]))
                (.cons (.walk s₄ (N / 2) (by linarith) (by rw [hs4_st, hd_half]; linarith))
                  (.nil s₅)))))
      let tr₂ : CamelTrace 2 s₅ s₆ :=
        .cons (.walk s₅ 0 le_rfl (by
          rw [hs5_pos, hs5_st, zero_sub, abs_neg, abs_of_nonneg (by linarith)])) (.nil s₆)
      refine ⟨s₆, tr₁.append tr₂, rfl, ?_⟩
      rw [CamelTrace.maxPos_append]
      exact le_trans (le_of_eq hs5_pos.symm) (le_trans tr₁.right_le_maxPos (le_max_left _ _))
    · have hfl : ⌊N⌋₊ = 3 := Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith,
        by norm_num; linarith⟩
      let s₀ := initialState N
      let f : ℝ := s₀.stomach
      have hf0 : 0 ≤ f := by simp only [f, s₀, initialState_stomach, hfl]; norm_num; linarith
      have hf1 : f < 1 := by simp only [f, s₀, initialState_stomach, hfl]; norm_num; linarith
      have hs0_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl]
      let s₁ : CamelState :=
        { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs1_0 : 2 ≤ s₁.stocks s₁.pos := by
        simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl, Finsupp.coe_tsub,
          Pi.sub_apply, Finsupp.single_eq_same]
        omega
      let s₂ : CamelState :=
        { s₁ with back := s₁.back + 2, stocks := s₁.stocks - Finsupp.single s₁.pos 2 }
      have hs2_pos : s₂.pos = 0 := rfl
      have hs2_st : s₂.stomach = 1 + f := by simp [s₂, s₁, f]; ring
      let s₃ : CamelState := { s₂ with pos := f, stomach := s₂.stomach - |f - s₂.pos| }
      have hs3_pos : s₃.pos = f := rfl
      have hs3_st : s₃.stomach = 1 := by
        dsimp [s₃]; rw [hs2_pos, hs2_st, sub_zero, abs_of_nonneg hf0]; ring
      let s₄ : CamelState := { s₃ with back := s₃.back - 1, stomach := s₃.stomach + 1 }
      have hs4_pos : s₄.pos = f := rfl
      have hs4_st : s₄.stomach = 2 := by dsimp [s₄]; rw [hs3_st]; norm_num
      let s₅ : CamelState := { s₄ with pos := f + 1, stomach := s₄.stomach - |(f + 1) - s₄.pos| }
      have hs5_pos : s₅.pos = f + 1 := rfl
      have hs5_st : s₅.stomach = 1 := by
        dsimp [s₅]; rw [hs4_pos, hs4_st, show (f + 1) - f = 1 by ring]; norm_num
      let s₆ : CamelState := { s₅ with back := s₅.back - 1, stomach := s₅.stomach + 1 }
      have hs6_pos : s₆.pos = f + 1 := rfl
      have hs6_st : s₆.stomach = 2 := by dsimp [s₆]; rw [hs5_st]; norm_num
      have hN_eq : N = 3 + f := by
        simp only [f, s₀, initialState_stomach, hfl]; norm_num
      have hd_half : |N / 2 - s₆.pos| = (1 - f) / 2 := by
        rw [hs6_pos, hN_eq, show (3 + f) / 2 - (f + 1) = (1 - f) / 2 by ring,
          abs_of_nonneg (by linarith)]
      let s₇ : CamelState := { s₆ with pos := N / 2, stomach := s₆.stomach - |N / 2 - s₆.pos| }
      have hs7_pos : s₇.pos = N / 2 := rfl
      have hs7_st : s₇.stomach = N / 2 := by
        dsimp [s₇]; rw [hs6_st, hd_half, hN_eq]; ring
      let s₈ : CamelState := { s₇ with pos := 0, stomach := s₇.stomach - |0 - s₇.pos| }
      let tr₁ : CamelTrace 2 s₀ s₇ :=
        .cons (.eatFromStock s₀ (by change f ≤ 1; linarith) hs0_0)
          (.cons (.pickUp s₁ 2 (by simp [s₁, s₀]) hs1_0)
            (.cons (.walk s₂ f hf0 (by
              rw [hs2_pos, hs2_st, sub_zero, abs_of_nonneg hf0]; linarith))
              (.cons (.eatFromBack s₃ (by linarith) (by simp [s₃, s₂, s₁, s₀]))
                (.cons (.walk s₄ (f + 1) (by linarith) (by
                  rw [hs4_pos, hs4_st, show (f + 1) - f = 1 by ring]; norm_num))
                  (.cons (.eatFromBack s₅ (by linarith) (by simp [s₅, s₄, s₃, s₂, s₁, s₀]))
                    (.cons (.walk s₆ (N / 2) (by linarith) (by rw [hs6_st, hd_half]; linarith))
                      (.nil s₇)))))))
      let tr₂ : CamelTrace 2 s₇ s₈ :=
        .cons (.walk s₇ 0 le_rfl (by
          rw [hs7_pos, hs7_st, zero_sub, abs_neg, abs_of_nonneg (by linarith)])) (.nil s₈)
      refine ⟨s₈, tr₁.append tr₂, rfl, ?_⟩
      rw [CamelTrace.maxPos_append]
      exact le_trans (le_of_eq hs7_pos.symm) (le_trans tr₁.right_le_maxPos (le_max_left _ _))

/-! ### Shifting a `2n` round-trip trace by `x ∈ [0, 1]` -/

private lemma b2_exists_split_first_eat_zero_stomach {B : ℕ} {s₁ s₂ : CamelState}
    (hs₁ : s₁.stomach = 0) (t : CamelTrace B s₁ s₂) (he : 1 ≤ t.eatenCount) :
    ∃ (sa sb : CamelState) (_tr1 : CamelTrace B s₁ sa) (heat : CamelStep B sa sb)
      (tr2 : CamelTrace B sb s₂),
      sa.pos = s₁.pos ∧ sa.stomach = 0 ∧ sa.allBananas = s₁.allBananas ∧
      heat.eaten = 1 ∧ sb.pos = s₁.pos ∧ sb.stomach = 1 ∧
      t.maxPos ≤ max s₁.pos tr2.maxPos := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons s₁' _ _ h tr ih =>
    cases h with
    | drop k hk =>
      have hall :
          CamelState.allBananas
            { s₁' with
              back := s₁'.back - k,
              stocks := s₁'.stocks + Finsupp.single s₁'.pos k } = s₁'.allBananas := by
        ext y
        simp only [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply]
        by_cases hy : y = s₁'.pos
        · subst hy; simp; omega
        · simp [hy]
      rcases ih hs₁ (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, hpos, hst, hall1, he1, hsb_p, hsb_st, hmax⟩
      refine ⟨sa, sb, .cons (.drop s₁' k hk) tr1, heat, tr2,
        hpos, hst, hall1.trans hall, he1, hsb_p, hsb_st, ?_⟩
      rw [CamelTrace.maxPos_cons]
      exact max_le (le_max_left _ _) hmax
    | pickUp k hk hs =>
      have hall :
          CamelState.allBananas
            { s₁' with
              back := s₁'.back + k,
              stocks := s₁'.stocks - Finsupp.single s₁'.pos k } = s₁'.allBananas := by
        ext y
        simp only [CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
          Pi.add_apply, Pi.sub_apply]
        by_cases hy : y = s₁'.pos
        · subst hy; simp; omega
        · simp [hy]
      rcases ih hs₁ (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, hpos, hst, hall1, he1, hsb_p, hsb_st, hmax⟩
      refine ⟨sa, sb, .cons (.pickUp s₁' k hk hs) tr1, heat, tr2,
        hpos, hst, hall1.trans hall, he1, hsb_p, hsb_st, ?_⟩
      rw [CamelTrace.maxPos_cons]
      exact max_le (le_max_left _ _) hmax
    | eatFromBack hst hb =>
      refine ⟨s₁', _, .nil s₁', .eatFromBack s₁' hst hb, tr, rfl, hs₁, rfl, rfl, rfl,
        by dsimp; linarith, ?_⟩
      simp [CamelTrace.maxPos_cons]
    | eatFromStock hst hs =>
      refine ⟨s₁', _, .nil s₁', .eatFromStock s₁' hst hs, tr, rfl, hs₁, rfl, rfl, rfl,
        by dsimp; linarith, ?_⟩
      simp [CamelTrace.maxPos_cons]
    | walk x' hx' hd =>
      have hx_eq : x' = s₁'.pos :=
        sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x' - s₁'.pos)]))
      have hs2_st : ({ s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| }).stomach =
          0 := by
        dsimp; linarith [abs_nonneg (x' - s₁'.pos)]
      rcases ih hs2_st (by simpa [CamelTrace.eatenCount_cons] using he) with
        ⟨sa, sb, tr1, heat, tr2, hpos, hst, hall1, he1, hsb_p, hsb_st, hmax⟩
      refine ⟨sa, sb, .cons (.walk s₁' x' hx' hd) tr1, heat, tr2,
        hpos.trans hx_eq, hst, ?_, he1, hsb_p.trans hx_eq, hsb_st, ?_⟩
      · simpa [CamelState.allBananas_def, hx_eq] using hall1
      · rw [CamelTrace.maxPos_cons]
        have hmax' : tr.maxPos ≤ max s₁'.pos tr2.maxPos := by simpa [hx_eq] using hmax
        exact max_le (le_max_left _ _) hmax'

private lemma b2_first_eat_from_nat {m : ℕ} {s : CamelState}
    (t : CamelTrace 2 (initialState (m : ℝ)) s)
    (he : 1 ≤ t.eatenCount) :
    ∃ (sb : CamelState) (tr2 : CamelTrace 2 sb s),
      sb.pos = 0 ∧ sb.stomach = 1 ∧ sb.back ≤ 2 ∧
      sb.allBananas = Finsupp.single 0 (m - 1) ∧
      t.maxPos ≤ max 0 tr2.maxPos := by
  have hst0 : (initialState (m : ℝ)).stomach = 0 := by simp [initialState_stomach]
  rcases b2_exists_split_first_eat_zero_stomach hst0 t he with
    ⟨sa, sb, tr1, heat, tr2, hsa_pos, _, hsa_all, he1, hsb_pos, hsb_st, hmax⟩
  have h0_init : (initialState (m : ℝ)).pos = 0 := initialState_pos _
  have hsa0 : sa.pos = 0 := hsa_pos.trans h0_init
  have hv0 : (initialState (m : ℝ)).Valid 2 := initialState_valid 2 (Nat.cast_nonneg m)
  have hv_sb : sb.Valid 2 := heat.valid (tr1.valid hv0)
  have hsa_all0 : (initialState (m : ℝ)).allBananas = Finsupp.single 0 m := by
    simp [CamelState.allBananas_def, initialState_pos, initialState_back, initialState_stocks]
  have hsa_all' : sa.allBananas = Finsupp.single 0 m := hsa_all.trans hsa_all0
  have hsb_all : sb.allBananas = Finsupp.single 0 (m - 1) := by
    cases heat with
    | drop _ _ => simp at he1
    | pickUp _ _ _ => simp at he1
    | walk _ _ _ => simp at he1
    | eatFromBack _ hb =>
      ext y
      have hy := DFunLike.congr_fun hsa_all' y
      simp only [CamelState.allBananas_def, Finsupp.coe_add, Pi.add_apply] at hy ⊢
      rw [hsa0] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simp at hy ⊢; omega
      · simp [hy0] at hy ⊢; omega
    | eatFromStock _ hs =>
      rw [hsa0] at hs
      ext y
      have hy := DFunLike.congr_fun hsa_all' y
      simp only [CamelState.allBananas_def, Finsupp.coe_add, Finsupp.coe_tsub,
        Pi.add_apply, Pi.sub_apply] at hy ⊢
      rw [hsa0] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simp at hy ⊢; omega
      · simp [hy0] at hy ⊢; omega
  exact ⟨sb, tr2, hsb_pos.trans h0_init, hsb_st, hv_sb.2.2.2.1, hsb_all, h0_init ▸ hmax⟩

/-- Given a round-trip trace from `initialState (2 * n)` (`n ≥ 1`) with `s.pos = 0`, starting
from `x ∈ [0, 1]` with `stomach = 1`, `back = 0`, and `2 * n` bananas at `x`, the camel can
reach `c + x` (when `c ≤ t.maxPos`) and return to `0`. If `s.stomach = 0`, the return state can
be chosen to have `stomach = 1 - x`. -/
lemma b2_skip_first_eat_shift {n : ℕ} (hn : 1 ≤ n) {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {s : CamelState} (t : CamelTrace 2 (initialState (2 * (n : ℝ))) s)
    (hs_pos : s.pos = 0) (hc_max : c ≤ t.maxPos) :
    ∃ (s_fin : CamelState)
      (t_fin : CamelTrace 2
        { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x (2 * n) } s_fin),
      s_fin.pos = 0 ∧ c + x ≤ t_fin.maxPos ∧ (s.stomach = 0 → s_fin.stomach = 1 - x) := by
  let s_mid : CamelState :=
    { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x (2 * n) }
  have hv0 : (initialState (2 * (n : ℝ))).Valid 2 := initialState_valid 2 (by positivity)
  have hv_s : s.Valid 2 := t.valid hv0
  have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  have hst0 : (initialState (2 * (n : ℝ))).stomach = 0 := by
    simp only [initialState_stomach]; rw [hcast, Nat.floor_natCast, sub_self]
  by_cases he0 : t.eatenCount = 0
  · have hwd : t.walkDist = 0 := by
      have h1 := (t.eatenCount_eq_zero_dist_le_stomach (le_of_eq hst0.symm) he0).1
      linarith [t.walkDist_nonneg]
    have hmax0 : t.maxPos ≤ 0 := by
      have h1 := t.maxPos_sub_start_le_walkDist
      rw [initialState_pos] at h1
      linarith
    have hc0 : c ≤ 0 := le_trans hc_max hmax0
    let s_fin : CamelState := { s_mid with pos := 0, stomach := s_mid.stomach - |0 - s_mid.pos| }
    have hwalk : |0 - s_mid.pos| ≤ s_mid.stomach := by
      simp only [s_mid, zero_sub, abs_neg, abs_of_nonneg hx0]; exact hx1
    have hs_fin_st : s_fin.stomach = 1 - x := by
      simp only [s_fin, s_mid, zero_sub, abs_neg, abs_of_nonneg hx0]
    refine ⟨s_fin, .cons (.walk s_mid 0 le_rfl hwalk) (.nil s_fin), rfl, ?_, fun _ ↦ hs_fin_st⟩
    rw [CamelTrace.maxPos_cons]
    exact le_trans (by linarith) (le_max_left _ _)
  · have he1 : 1 ≤ t.eatenCount := Nat.pos_of_ne_zero he0
    have hinit_eq : initialState (2 * (n : ℝ)) = initialState ((2 * n : ℕ) : ℝ) :=
      congrArg initialState hcast
    let t_nat : CamelTrace 2 (initialState ((2 * n : ℕ) : ℝ)) s := hinit_eq ▸ t
    have he_nat : 1 ≤ t_nat.eatenCount := by
      have hrec : ∀ {a b : CamelState} (h : a = b) (tr : CamelTrace 2 a s),
          (h ▸ tr).eatenCount = tr.eatenCount := by intro a b h tr; subst h; rfl
      simpa [t_nat, hrec hinit_eq t] using he1
    rcases b2_first_eat_from_nat t_nat he_nat with
      ⟨sb, tr2, hsb_pos, hsb_st, hsb_back, hsb_all, hmax2⟩
    have hsb_back_le : sb.back ≤ 2 * n - 1 := by
      have hy0 := DFunLike.congr_fun hsb_all 0
      simp only [CamelState.allBananas_def, hsb_pos, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same] at hy0
      omega
    have hsb_stk : sb.stocks = Finsupp.single 0 (2 * n - 1 - sb.back) := by
      ext y
      have hy := DFunLike.congr_fun hsb_all y
      simp only [CamelState.allBananas_def, hsb_pos, Finsupp.coe_add, Pi.add_apply] at hy ⊢
      by_cases hy0 : y = 0
      · subst hy0; simp at hy ⊢; omega
      · simp [hy0] at hy ⊢; omega
    have hpick_le : sb.back ≤ s_mid.stocks s_mid.pos := by simp [s_mid]; omega
    have hfin :
        { s_mid with
          back := s_mid.back + sb.back,
          stocks := s_mid.stocks - Finsupp.single s_mid.pos sb.back } =
        { b2ShiftState x sb with stocks := (b2ShiftState x sb).stocks + Finsupp.single x 1 } := by
      ext y
      · simp [s_mid, hsb_pos]
      · simp [s_mid, hsb_st]
      · simp [s_mid]
      · simp only [s_mid, b2ShiftState_stocks, hsb_stk, Finsupp.mapDomain_single, zero_add,
          Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hyx : y = x
        · subst hyx; simp; omega
        · simp [hyx]
    let tr_sh := b2AddStocksTrace (Finsupp.single x 1) (b2ShiftTrace hx0 tr2)
    let tr_pre : CamelTrace 2 s_mid
        { b2ShiftState x s with stocks := (b2ShiftState x s).stocks + Finsupp.single x 1 } :=
      .cons (hfin ▸ .pickUp s_mid sb.back (by simp [s_mid, hsb_back]) hpick_le) tr_sh
    have htr2_max : c ≤ tr2.maxPos := by
      have ht_max : t_nat.maxPos = t.maxPos := by
        have hrec : ∀ {a b : CamelState} (h : a = b) (tr : CamelTrace 2 a s),
            (h ▸ tr).maxPos = tr.maxPos := by intro a b h tr; subst h; rfl
        exact hrec hinit_eq t
      have h0_tr2 : 0 ≤ tr2.maxPos := hs_pos ▸ tr2.right_le_maxPos
      have hmax2' := le_trans hc_max (ht_max ▸ hmax2)
      rcases le_max_iff.mp hmax2' with hle0 | hle2
      · exact le_trans hle0 h0_tr2
      · exact hle2
    have hmax_pre : c + x ≤ tr_pre.maxPos := by
      dsimp only [tr_pre, tr_sh]
      rw [CamelTrace.maxPos_cons, b2AddStocksTrace_maxPos, b2ShiftTrace_maxPos hx0]
      exact le_trans (by linarith) (le_max_right _ _)
    let s_ret : CamelState :=
      { b2ShiftState x s with stocks := (b2ShiftState x s).stocks + Finsupp.single x 1 }
    have hs_ret_pos : s_ret.pos = x := by simp [s_ret, hs_pos]
    have hs_ret_st : s_ret.stomach = s.stomach := rfl
    by_cases hst1 : s.stomach ≤ 1
    · have hs_ret_1 : 1 ≤ s_ret.stocks s_ret.pos := by rw [hs_ret_pos]; simp [s_ret]
      let s_eat : CamelState :=
        { s_ret with
          stocks := s_ret.stocks - Finsupp.single s_ret.pos 1,
          stomach := s_ret.stomach + 1 }
      let s_fin : CamelState :=
        { s_eat with pos := 0, stomach := s_eat.stomach - |0 - s_eat.pos| }
      have hwalk_ok : |0 - s_eat.pos| ≤ s_eat.stomach := by
        change |0 - s_ret.pos| ≤ s_ret.stomach + 1
        rw [hs_ret_pos, hs_ret_st, zero_sub, abs_neg, abs_of_nonneg hx0]
        linarith [hv_s.2.1]
      have hs_fin_st : s.stomach = 0 → s_fin.stomach = 1 - x := fun h0 ↦ by
        simp only [s_fin, s_eat, hs_ret_pos, hs_ret_st, h0, zero_add, zero_sub, abs_neg,
          abs_of_nonneg hx0]
      refine ⟨s_fin, tr_pre.append (.cons (.eatFromStock s_ret (by rw [hs_ret_st]; exact hst1)
        hs_ret_1) (.cons (.walk s_eat 0 le_rfl hwalk_ok) (.nil s_fin))), rfl, ?_, hs_fin_st⟩
      rw [CamelTrace.maxPos_append]
      exact le_trans hmax_pre (le_max_left _ _)
    · push Not at hst1
      let s_fin : CamelState :=
        { s_ret with pos := 0, stomach := s_ret.stomach - |0 - s_ret.pos| }
      have hwalk_ok : |0 - s_ret.pos| ≤ s_ret.stomach := by
        rw [hs_ret_pos, hs_ret_st, zero_sub, abs_neg, abs_of_nonneg hx0]; linarith
      refine ⟨s_fin, tr_pre.append (.cons (.walk s_ret 0 le_rfl hwalk_ok) (.nil s_fin)),
        rfl, ?_, fun h0 ↦ by linarith⟩
      rw [CamelTrace.maxPos_append]
      exact le_trans hmax_pre (le_max_left _ _)

/-! ### Preparatory transport for Lemma 3.4 Parts 2 and 3 -/

private lemma b2_carry_pairs_round_trip (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (extra : ℝ →₀ ℕ) (r : ℝ) (hr : 2 * (k : ℝ) * x ≤ r) :
    Nonempty (CamelTrace 2
      { pos := 0, stomach := r, back := 0, stocks := Finsupp.single 0 (2 * k) + extra }
      { pos := 0, stomach := r - 2 * (k : ℝ) * x, back := 0,
        stocks := Finsupp.single x (2 * k) + extra }) := by
  induction k generalizing extra r with
  | zero =>
    refine ⟨?_⟩
    simpa using CamelTrace.nil (B := 2)
      { pos := 0, stomach := r, back := 0, stocks := extra }
  | succ k ih =>
    let s₀ : CamelState :=
      { pos := 0, stomach := r, back := 0, stocks := Finsupp.single 0 (2 * (k + 1)) + extra }
    have hs₀_0 : 2 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
    let s₁ : CamelState :=
      { s₀ with back := s₀.back + 2, stocks := s₀.stocks - Finsupp.single s₀.pos 2 }
    have hx_abs : |x - s₁.pos| = x := by simp [s₁, s₀, abs_of_nonneg hx0]
    let s₂ : CamelState := { s₁ with pos := x, stomach := s₁.stomach - |x - s₁.pos| }
    have hs₂_st : s₂.stomach = r - x := by dsimp [s₂, s₁, s₀]; rw [hx_abs]
    let s₃ : CamelState :=
      { s₂ with back := s₂.back - 2, stocks := s₂.stocks + Finsupp.single s₂.pos 2 }
    have hs₃_pos : s₃.pos = x := rfl
    have h0_abs : |0 - s₃.pos| = x := by rw [hs₃_pos, zero_sub, abs_neg, abs_of_nonneg hx0]
    let s₄ : CamelState := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
    have hs₄_eq : s₄ =
        { pos := 0, stomach := r - 2 * x, back := 0,
          stocks := Finsupp.single 0 (2 * k) + (extra + Finsupp.single x 2) } := by
      ext y
      · rfl
      · dsimp [s₄, s₃]; rw [h0_abs, hs₂_st]; ring
      · simp [s₄, s₃, s₂, s₁, s₀]
      · simp only [s₄, s₃, s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
          Pi.sub_apply]
        by_cases hy0 : y = 0
        · subst hy0
          by_cases hx_0 : x = 0 <;> simp [hx_0] <;> omega
        · by_cases hyx : y = x
          · subst hyx; simp [hy0]
          · simp [hy0, hyx]
    have hr1 : 2 * (k : ℝ) * x ≤ r - 2 * x := by push_cast at hr; linarith
    rcases ih (extra + Finsupp.single x 2) (r - 2 * x) hr1 with ⟨tr_rec⟩
    have hfin_eq :
        CamelState.mk 0 ((r - 2 * x) - 2 * (k : ℝ) * x) 0
          (Finsupp.single x (2 * k) + (extra + Finsupp.single x 2)) =
        CamelState.mk 0 (r - 2 * ((k + 1 : ℕ) : ℝ) * x) 0
          (Finsupp.single x (2 * (k + 1)) + extra) := by
      ext y
      · rfl
      · push_cast; ring
      · rfl
      · simp only [Finsupp.coe_add, Pi.add_apply]
        by_cases hyx : y = x
        · subst hyx; simp; omega
        · simp [hyx]
    have hwalk1 : |x - s₁.pos| ≤ s₁.stomach := by
      rw [hx_abs]; dsimp [s₁, s₀]
      have : 0 ≤ 2 * (k : ℝ) * x := by positivity
      push_cast at hr; linarith
    have hwalk2 : |0 - s₃.pos| ≤ s₃.stomach := by
      rw [h0_abs]; dsimp [s₃]; rw [hs₂_st]
      have : 0 ≤ 2 * (k : ℝ) * x := by positivity
      push_cast at hr; linarith
    exact ⟨.cons (.pickUp s₀ 2 (by simp [s₀]) hs₀_0)
      (.cons (.walk s₁ x hx0 hwalk1)
        (.cons (.drop s₂ 2 (by simp [s₂, s₁, s₀]))
          (.cons (hs₄_eq ▸ .walk s₃ 0 le_rfl hwalk2) (hfin_eq ▸ tr_rec))))⟩

/-- Preparatory transport for Lemma 3.4 Part 2: for `n ≥ 1` and `2 * n ≤ N ≤ 2 * n + 2`,
let `x = (N - 2 * n) / (2 * n - 1)`. Starting from `initialState N`, the camel can transport
`2 * n` bananas to position `x` and finish at `x` with an empty stomach. -/
lemma b2_prep_to_pos_le {n : ℕ} (hn : 1 ≤ n) {N : ℝ}
    (hN1 : 2 * (n : ℝ) ≤ N) (hN2 : N ≤ 2 * (n : ℝ) + 2) :
    let x : ℝ := (N - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)
    Nonempty (CamelTrace 2 (initialState N)
      { pos := x, stomach := 0, back := 0, stocks := Finsupp.single x (2 * n) }) := by
  intro x
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt hden_pos)
  have hx_mul : (2 * (n : ℝ) - 1) * x = N - 2 * (n : ℝ) := by
    dsimp [x]; field_simp [ne_of_gt hden_pos]
  have hfl_ge : 2 * n ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hfl_le : ⌊N⌋₊ ≤ 2 * n + 2 := by
    by_contra hgt
    push Not at hgt
    have h1 : ((2 * n + 3 : ℕ) : ℝ) ≤ (⌊N⌋₊ : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
    push_cast at h1; linarith
  have hN_fl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have h_eat_to_2n : Nonempty (CamelTrace 2 (initialState N)
      (CamelState.mk 0 (N - 2 * (n : ℝ)) 0 (Finsupp.single 0 (2 * n)))) := by
    let s₀ := initialState N
    have hf0 : 0 ≤ s₀.stomach := sub_nonneg.mpr hN_fl
    have hf1 : s₀.stomach < 1 := by
      simp only [s₀, initialState_stomach]; linarith [Nat.lt_floor_add_one N]
    by_cases hfl_eq : ⌊N⌋₊ = 2 * n + 2
    · have hN_eq : N = 2 * (n : ℝ) + 2 := by
        have : (⌊N⌋₊ : ℝ) ≤ N := hN_fl
        rw [hfl_eq] at this; push_cast at this; linarith
      have hs₀_st : s₀.stomach = 0 := by
        simp only [s₀, initialState_stomach, hN_eq]
        rw [show 2 * (n : ℝ) + 2 = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
          sub_self]
      have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl_eq]
      let s₁ : CamelState :=
        { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
        simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl_eq, Finsupp.coe_tsub,
          Pi.sub_apply, Finsupp.single_eq_same]
        omega
      let s₂ : CamelState :=
        { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
      have hs₂_eq : s₂ = CamelState.mk 0 (N - 2 * (n : ℝ)) 0 (Finsupp.single 0 (2 * n)) := by
        ext y
        · rfl
        · dsimp [s₂, s₁]; rw [hs₀_st, hN_eq]; ring
        · rfl
        · simp only [s₂, s₁, s₀, initialState_pos, initialState_stocks, hfl_eq, Finsupp.coe_tsub,
            Pi.sub_apply]
          by_cases hy0 : y = 0
          · subst hy0; simp
          · simp [hy0]
      exact ⟨.cons (.eatFromStock s₀ (by linarith) hs₀_0)
        (.cons (hs₂_eq ▸ .eatFromStock s₁ (by dsimp [s₁]; linarith) hs₁_0) (.nil _))⟩
    · by_cases hfl_eq1 : ⌊N⌋₊ = 2 * n + 1
      · have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl_eq1]
        let s₁ : CamelState :=
          { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
        have hs₁_eq : s₁ = CamelState.mk 0 (N - 2 * (n : ℝ)) 0 (Finsupp.single 0 (2 * n)) := by
          ext y
          · rfl
          · simp only [s₁, s₀, initialState_stomach, hfl_eq1]; push_cast; ring
          · rfl
          · simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl_eq1, Finsupp.coe_tsub,
              Pi.sub_apply]
            by_cases hy0 : y = 0
            · subst hy0; simp
            · simp [hy0]
        exact ⟨.cons (hs₁_eq ▸ .eatFromStock s₀ (le_of_lt hf1) hs₀_0) (.nil _)⟩
      · have hfl_eq0 : ⌊N⌋₊ = 2 * n := by omega
        have hs₀_eq : s₀ = CamelState.mk 0 (N - 2 * (n : ℝ)) 0 (Finsupp.single 0 (2 * n)) := by
          ext y
          · rfl
          · simp only [s₀, initialState_stomach, hfl_eq0]; push_cast; ring
          · rfl
          · simp [s₀, hfl_eq0]
        exact ⟨hs₀_eq ▸ .nil s₀⟩
  rcases h_eat_to_2n with ⟨tr_eat⟩
  have h2n_eq : 2 * n = 2 * (n - 1) + 2 := by omega
  have hr_ge : 2 * ((n - 1 : ℕ) : ℝ) * x ≤ N - 2 * (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith [hx0, hx_mul]
  rcases b2_carry_pairs_round_trip (n - 1) x hx0 (Finsupp.single 0 2) (N - 2 * (n : ℝ)) hr_ge
    with ⟨tr_loop⟩
  have hstart_eq :
      CamelState.mk 0 (N - 2 * (n : ℝ)) 0 (Finsupp.single 0 (2 * n)) =
      CamelState.mk 0 (N - 2 * (n : ℝ)) 0
        (Finsupp.single 0 (2 * (n - 1)) + Finsupp.single 0 2) := by
    ext <;> simp [h2n_eq, Finsupp.single_add]
  let sm : CamelState :=
    { pos := 0, stomach := N - 2 * (n : ℝ) - 2 * ((n - 1 : ℕ) : ℝ) * x, back := 0,
      stocks := Finsupp.single x (2 * (n - 1)) + Finsupp.single 0 2 }
  have hsm_st : sm.stomach = x := by
    dsimp [sm]; rw [Nat.cast_sub hn, Nat.cast_one]; linarith
  have hsm_0 : 2 ≤ sm.stocks sm.pos := by
    simp only [sm, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  let s₁ : CamelState :=
    { sm with back := sm.back + 2, stocks := sm.stocks - Finsupp.single sm.pos 2 }
  have hx_abs : |x - s₁.pos| = x := by simp [s₁, sm, abs_of_nonneg hx0]
  let s₂ : CamelState := { s₁ with pos := x, stomach := s₁.stomach - |x - s₁.pos| }
  let s₃ : CamelState :=
    { s₂ with back := s₂.back - 2, stocks := s₂.stocks + Finsupp.single s₂.pos 2 }
  have hs₃_eq : s₃ =
      CamelState.mk x 0 0 (Finsupp.single x (2 * n)) := by
    ext y
    · rfl
    · dsimp [s₃, s₂, s₁]; rw [hx_abs, hsm_st, sub_self]
    · simp [s₃, s₂, s₁, sm]
    · simp only [s₃, s₂, s₁, sm, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hyx : y = x
      · subst hyx
        by_cases hx_0 : x = 0 <;> simp [hx_0] <;> omega
      · by_cases hy0 : y = 0
        · subst hy0; simp [hyx]
        · simp [hyx, hy0]
  have hwalk_fin : |x - s₁.pos| ≤ s₁.stomach := by
    rw [hx_abs]; dsimp [s₁]; rw [hsm_st]
  have tr_last : CamelTrace 2 sm (CamelState.mk x 0 0 (Finsupp.single x (2 * n))) :=
    .cons (.pickUp sm 2 (by simp [sm]) hsm_0)
      (.cons (.walk s₁ x hx0 hwalk_fin)
        (.cons (hs₃_eq ▸ CamelStep.drop s₂ 2 (by simp [s₂, s₁, sm])) (.nil _)))
  exact ⟨tr_eat.append ((hstart_eq ▸ tr_loop).append tr_last)⟩

/-! ### Pair-transport helpers and `b2_prep_to_pos` (Lemma 3.4 Part 3) -/

private noncomputable def b2PairStocks (L : List ℝ) : ℝ →₀ ℕ :=
  (L.map (fun a ↦ Finsupp.single a 2)).sum

@[simp] private lemma b2PairStocks_nil : b2PairStocks [] = 0 := rfl

@[simp] private lemma b2PairStocks_cons (a : ℝ) (L : List ℝ) :
    b2PairStocks (a :: L) = Finsupp.single a 2 + b2PairStocks L := rfl

private lemma b2PairStocks_replicate (k : ℕ) (a : ℝ) :
    b2PairStocks (List.replicate k a) = Finsupp.single a (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, b2PairStocks_cons, ih, ← Finsupp.single_add]
    congr 1; omega

private noncomputable def b2PairFuel (x : ℝ) (L : List ℝ) : ℝ :=
  (L.map (fun a ↦ 2 * (x - a))).sum

@[simp] private lemma b2PairFuel_nil (x : ℝ) : b2PairFuel x [] = 0 := rfl

@[simp] private lemma b2PairFuel_cons (x a : ℝ) (L : List ℝ) :
    b2PairFuel x (a :: L) = 2 * (x - a) + b2PairFuel x L := rfl

private lemma b2PairFuel_replicate_zero (x : ℝ) (k : ℕ) :
    b2PairFuel x (List.replicate k 0) = 2 * (k : ℝ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, b2PairFuel_cons, ih]
    push_cast; ring

private lemma b2PairFuel_nonneg {x : ℝ} (L : List ℝ) (hL : ∀ a ∈ L, a ≤ x) :
    0 ≤ b2PairFuel x L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [b2PairFuel_cons]
    have ha : 0 ≤ 2 * (x - a) := by linarith [hL a (by simp)]
    exact add_nonneg ha (ih fun b hb ↦ hL b (by simp [hb]))

private lemma b2_carry_pairs_from_zero (u : ℕ) (x r : ℝ) (hx0 : 0 ≤ x)
    (hr0 : 0 ≤ r) (hru : r ≤ 2 * (u : ℝ) * x) :
    ∃ (L' : List ℝ), L'.length = u ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      b2PairFuel x L' = 2 * (u : ℝ) * x - r ∧
      Nonempty (CamelTrace 2
        { pos := 0, stomach := r, back := 0, stocks := b2PairStocks (List.replicate u 0) }
        { pos := 0, stomach := 0, back := 0, stocks := b2PairStocks L' }) := by
  induction u generalizing r with
  | zero =>
    have hr_zero : r = 0 := by simp at hru; linarith
    refine ⟨[], rfl, fun _ h ↦ by simp at h, by simp [hr_zero],
      ⟨by simpa [hr_zero] using CamelTrace.nil (B := 2) _⟩⟩
  | succ u ih =>
    let s₀ : CamelState :=
      { pos := 0, stomach := r, back := 0, stocks := b2PairStocks (List.replicate (u + 1) 0) }
    have hs₀_0 : 2 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, List.replicate_succ, b2PairStocks_cons, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same]
      omega
    let s₁ : CamelState :=
      { s₀ with back := s₀.back + 2, stocks := s₀.stocks - Finsupp.single s₀.pos 2 }
    have hs₁_st : s₁.stomach = r := rfl
    by_cases hrx : r ≤ 2 * x
    · let a : ℝ := r / 2
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have hax : a ≤ x := by dsimp [a]; linarith
      have ha_abs : |a - s₁.pos| = a := by simp [s₁, s₀, abs_of_nonneg ha0]
      let s₂ : CamelState := { s₁ with pos := a, stomach := s₁.stomach - |a - s₁.pos| }
      have hs₂_st : s₂.stomach = a := by dsimp [s₂]; rw [hs₁_st, ha_abs]; dsimp [a]; ring
      let s₃ : CamelState :=
        { s₂ with back := s₂.back - 2, stocks := s₂.stocks + Finsupp.single s₂.pos 2 }
      have hs₃_pos : s₃.pos = a := rfl
      have hs₃_st : s₃.stomach = a := hs₂_st
      have hs₃_stocks : s₃.stocks = b2PairStocks (a :: List.replicate u 0) := by
        simp only [s₃, s₂, s₁, s₀, List.replicate_succ, b2PairStocks_cons]
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hya : y = a <;> by_cases hy0 : y = 0 <;> simp [hya, hy0] <;> omega
      let s₄ : CamelState := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
      have hs₄_eq : s₄ = CamelState.mk 0 0 0 (b2PairStocks (a :: List.replicate u 0)) := by
        ext y
        · rfl
        · simp only [s₄, hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg ha0, sub_self]
        · simp [s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₃_stocks y
      refine ⟨a :: List.replicate u 0, by simp, fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨ha0, hax⟩
        · rcases List.mem_replicate.mp hb' with ⟨_, rfl⟩; exact ⟨le_rfl, hx0⟩,
        by rw [b2PairFuel_cons, b2PairFuel_replicate_zero]; dsimp [a]; push_cast; ring,
        ⟨.cons (.pickUp s₀ 2 (by simp [s₀]) hs₀_0)
          (.cons (.walk s₁ a ha0 (by rw [hs₁_st, ha_abs]; dsimp [a]; linarith))
            (.cons (.drop s₂ 2 (by simp [s₂, s₁, s₀]))
              (.cons (hs₄_eq ▸ .walk s₃ 0 le_rfl (by
                rw [hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg ha0])) (.nil _))))⟩⟩
    · push Not at hrx
      have hr'_0 : 0 ≤ r - 2 * x := by linarith
      have hr'_u : r - 2 * x ≤ 2 * (u : ℝ) * x := by push_cast at hru; linarith
      rcases ih (r - 2 * x) hr'_0 hr'_u with ⟨L', hlen, hmem, hrem, ⟨tr⟩⟩
      have hx_abs : |x - s₁.pos| = x := by simp [s₁, s₀, abs_of_nonneg hx0]
      let s₂ : CamelState := { s₁ with pos := x, stomach := s₁.stomach - |x - s₁.pos| }
      have hs₂_st : s₂.stomach = r - x := by dsimp [s₂]; rw [hs₁_st, hx_abs]
      let s₃ : CamelState :=
        { s₂ with back := s₂.back - 2, stocks := s₂.stocks + Finsupp.single s₂.pos 2 }
      have hs₃_pos : s₃.pos = x := rfl
      have hs₃_st : s₃.stomach = r - x := hs₂_st
      have hs₃_stocks : s₃.stocks = b2PairStocks (List.replicate u 0) + Finsupp.single x 2 := by
        simp only [s₃, s₂, s₁, s₀, List.replicate_succ, b2PairStocks_cons]
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hyx : y = x
        · by_cases hy0 : y = 0
          · subst hy0; simp [hyx.symm]
          · subst hyx; simp [hy0]
        · by_cases hy0 : y = 0
          · subst hy0; simp [hyx]
          · simp [hyx, hy0]
      let s₄ : CamelState := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
      have hs₄_eq : s₄ = CamelState.mk 0 (r - 2 * x) 0
          (b2PairStocks (List.replicate u 0) + Finsupp.single x 2) := by
        ext y
        · rfl
        · simp only [s₄, hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hx0]; ring
        · simp [s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₃_stocks y
      have htr_rec : CamelTrace 2
          (CamelState.mk 0 (r - 2 * x) 0 (b2PairStocks (List.replicate u 0) + Finsupp.single x 2))
          (CamelState.mk 0 0 0 (b2PairStocks (x :: L'))) := by
        simpa [b2PairStocks_cons, add_comm] using b2AddStocksTrace (Finsupp.single x 2) tr
      refine ⟨x :: L', by simp [hlen], fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨hx0, le_rfl⟩
        · exact hmem b hb',
        by rw [b2PairFuel_cons, hrem]; push_cast; ring,
        ⟨.cons (.pickUp s₀ 2 (by simp [s₀]) hs₀_0)
          (.cons (.walk s₁ x hx0 (by rw [hs₁_st, hx_abs]; linarith))
            (.cons (.drop s₂ 2 (by simp [s₂, s₁, s₀]))
              (.cons (hs₄_eq ▸ .walk s₃ 0 le_rfl (by
                rw [hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hx0]; linarith))
                htr_rec)))⟩⟩

private lemma b2_push_pairs_and_return_zero (L : List ℝ) (x E : ℝ) (hx0 : 0 ≤ x)
    (hE0 : 0 ≤ E) (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x) (hEL : E ≤ b2PairFuel x L) :
    ∃ (L' : List ℝ), L'.length = L.length ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      b2PairFuel x L' = b2PairFuel x L - E ∧
      Nonempty (CamelTrace 2
        { pos := x, stomach := x + E, back := 0, stocks := b2PairStocks L }
        { pos := 0, stomach := 0, back := 0, stocks := b2PairStocks L' }) := by
  induction L generalizing E with
  | nil =>
    have hE_zero : E = 0 := by simp at hEL; linarith
    let s₀ : CamelState :=
      { pos := x, stomach := x + E, back := 0, stocks := b2PairStocks [] }
    have hs_abs : |0 - s₀.pos| = x := by simp [s₀, zero_sub, abs_neg, abs_of_nonneg hx0]
    have hfin : { s₀ with pos := 0, stomach := s₀.stomach - |0 - s₀.pos| } =
        CamelState.mk 0 0 0 (b2PairStocks []) := by
      ext <;> simp [s₀, hE_zero, abs_of_nonneg hx0]
    refine ⟨[], rfl, fun _ h ↦ by simp at h, by simp [hE_zero],
      ⟨.cons (hfin ▸ .walk s₀ 0 le_rfl (by dsimp [s₀]; rw [hs_abs]; linarith)) (.nil _)⟩⟩
  | cons a L ih =>
    have ha : 0 ≤ a ∧ a ≤ x := hL a (by simp)
    have hL' : ∀ b ∈ L, 0 ≤ b ∧ b ≤ x := fun b hb ↦ hL b (by simp [hb])
    let s₀ : CamelState :=
      { pos := x, stomach := x + E, back := 0, stocks := b2PairStocks (a :: L) }
    have hxa : |a - s₀.pos| = x - a := by
      dsimp [s₀]; rw [abs_of_nonpos (by linarith)]; ring
    let s₁ : CamelState := { s₀ with pos := a, stomach := s₀.stomach - |a - s₀.pos| }
    have hs₁_st : s₁.stomach = a + E := by dsimp [s₁, s₀]; rw [hxa]; ring
    have hs₁_a : 2 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, b2PairStocks_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 2, stocks := s₁.stocks - Finsupp.single s₁.pos 2 }
    have hs₂_st : s₂.stomach = a + E := hs₁_st
    have hs₂_pos : s₂.pos = a := rfl
    have hs₂_stocks : s₂.stocks = b2PairStocks L := by
      simp only [s₂, s₁, s₀, b2PairStocks_cons]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy : y = a
      · subst hy; simp
      · simp [hy]
    by_cases hEa : E ≤ 2 * (x - a)
    · let b : ℝ := a + E / 2
      have hb0 : 0 ≤ b := by dsimp [b]; linarith [ha.1]
      have hba : a ≤ b := by dsimp [b]; linarith
      have hbx : b ≤ x := by dsimp [b]; linarith
      have hba_abs : |b - s₂.pos| = E / 2 := by
        rw [hs₂_pos, show b - a = E / 2 by dsimp [b]; ring, abs_of_nonneg (by linarith)]
      let s₃ : CamelState := { s₂ with pos := b, stomach := s₂.stomach - |b - s₂.pos| }
      have hs₃_st : s₃.stomach = b := by dsimp [s₃]; rw [hs₂_st, hba_abs]; dsimp [b]; ring
      let s₄ : CamelState :=
        { s₃ with back := s₃.back - 2, stocks := s₃.stocks + Finsupp.single s₃.pos 2 }
      have hs₄_pos : s₄.pos = b := rfl
      have hs₄_st : s₄.stomach = b := hs₃_st
      have hs₄_stocks : s₄.stocks = b2PairStocks (b :: L) := by
        simp only [s₄, s₃, hs₂_stocks, b2PairStocks_cons, add_comm]
      let s₅ : CamelState := { s₄ with pos := 0, stomach := s₄.stomach - |0 - s₄.pos| }
      have hfin : s₅ = CamelState.mk 0 0 0 (b2PairStocks (b :: L)) := by
        ext
        · rfl
        · simp only [s₅, hs₄_pos, hs₄_st, zero_sub, abs_neg, abs_of_nonneg hb0, sub_self]
        · simp [s₅, s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₄_stocks _
      refine ⟨b :: L, by simp, fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hb0, hbx⟩
        · exact hL' c hc',
        by rw [b2PairFuel_cons, b2PairFuel_cons]; dsimp [b]; ring,
        ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.1]))
          (.cons (.pickUp s₁ 2 (by simp [s₁, s₀]) hs₁_a)
            (.cons (.walk s₂ b hb0 (by rw [hs₂_st, hba_abs]; linarith [ha.1]))
              (.cons (.drop s₃ 2 (by simp [s₃, s₂, s₁, s₀]))
                (.cons (hfin ▸ .walk s₄ 0 le_rfl (by
                  rw [hs₄_pos, hs₄_st, zero_sub, abs_neg, abs_of_nonneg hb0]))
                  (.nil _)))))⟩⟩
    · push Not at hEa
      have hE'_0 : 0 ≤ E - 2 * (x - a) := by linarith
      have hE'_L : E - 2 * (x - a) ≤ b2PairFuel x L := by rw [b2PairFuel_cons] at hEL; linarith
      rcases ih (E - 2 * (x - a)) hE'_0 hL' hE'_L with ⟨L', hlen, hmem, hrem, ⟨tr⟩⟩
      have hax_abs : |x - s₂.pos| = x - a := by
        rw [hs₂_pos, abs_of_nonneg (by linarith [ha.2])]
      let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
      have hs₃_st : s₃.stomach = x + (E - 2 * (x - a)) := by
        dsimp [s₃]; rw [hs₂_st, hax_abs]; ring
      let s₄ : CamelState :=
        { s₃ with back := s₃.back - 2, stocks := s₃.stocks + Finsupp.single s₃.pos 2 }
      have hs₄_eq : s₄ = CamelState.mk x (x + (E - 2 * (x - a))) 0
          (b2PairStocks L + Finsupp.single x 2) := by
        ext
        · rfl
        · exact hs₃_st
        · simp [s₄, s₃, s₂, s₁, s₀]
        · simp only [s₄, s₃, hs₂_stocks]
      have htr_rec : CamelTrace 2
          (CamelState.mk x (x + (E - 2 * (x - a))) 0 (b2PairStocks L + Finsupp.single x 2))
          (CamelState.mk 0 0 0 (b2PairStocks (x :: L'))) := by
        simpa [b2PairStocks_cons, add_comm] using b2AddStocksTrace (Finsupp.single x 2) tr
      refine ⟨x :: L', by simp [hlen], fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hx0, le_rfl⟩
        · exact hmem c hc',
        by rw [b2PairFuel_cons, b2PairFuel_cons, hrem]; ring,
        ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.1]))
          (.cons (.pickUp s₁ 2 (by simp [s₁, s₀]) hs₁_a)
            (.cons (.walk s₂ x hx0 (by rw [hs₂_st, hax_abs]; linarith [ha.1]))
              (.cons (hs₄_eq ▸ .drop s₃ 2 (by simp [s₃, s₂, s₁, s₀])) htr_rec)))⟩⟩

private lemma b2_push_pairs_all_to_x_stay (L : List ℝ) (x : ℝ) (hx0 : 0 ≤ x)
    (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x) :
    Nonempty (CamelTrace 2
      { pos := x, stomach := 1 + b2PairFuel x L, back := 0, stocks := b2PairStocks L }
      { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x (2 * L.length) }) := by
  induction L with
  | nil =>
    simp only [b2PairFuel_nil, add_zero, b2PairStocks_nil, List.length_nil, mul_zero,
      Finsupp.single_zero]
    exact ⟨.nil _⟩
  | cons a L ih =>
    have ha : 0 ≤ a ∧ a ≤ x := hL a (by simp)
    have hL' : ∀ b ∈ L, 0 ≤ b ∧ b ≤ x := fun b hb ↦ hL b (by simp [hb])
    have hrem0 : 0 ≤ b2PairFuel x L := b2PairFuel_nonneg L (fun b hb ↦ (hL' b hb).2)
    rcases ih hL' with ⟨tr⟩
    let s₀ : CamelState :=
      { pos := x, stomach := 1 + b2PairFuel x (a :: L), back := 0,
        stocks := b2PairStocks (a :: L) }
    have hxa : |a - s₀.pos| = x - a := by dsimp [s₀]; rw [abs_of_nonpos (by linarith)]; ring
    let s₁ : CamelState := { s₀ with pos := a, stomach := s₀.stomach - |a - s₀.pos| }
    have hs₁_st : s₁.stomach = 1 + (x - a) + b2PairFuel x L := by
      dsimp [s₁, s₀]; rw [hxa]; ring
    have hs₁_a : 2 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, b2PairStocks_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 2, stocks := s₁.stocks - Finsupp.single s₁.pos 2 }
    have hs₂_st : s₂.stomach = 1 + (x - a) + b2PairFuel x L := hs₁_st
    have hax : |x - s₂.pos| = x - a := by dsimp [s₂, s₁]; rw [abs_of_nonneg (by linarith)]
    let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
    have hs₃_st : s₃.stomach = 1 + b2PairFuel x L := by dsimp [s₃]; rw [hs₂_st, hax]; ring
    let s₄ : CamelState :=
      { s₃ with back := s₃.back - 2, stocks := s₃.stocks + Finsupp.single s₃.pos 2 }
    have hs₄_stocks : s₄.stocks = b2PairStocks L + Finsupp.single x 2 := by
      simp only [s₄, s₃, s₂, s₁, s₀, b2PairStocks_cons]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy : y = a
      · by_cases hyx : y = x
        · subst hyx; simp [hy.symm]
        · subst hy; simp [hyx]
      · by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hy, hyx]
    have hs₄_eq : s₄ = CamelState.mk x (1 + b2PairFuel x L) 0
        (b2PairStocks L + Finsupp.single x 2) := by
      ext
      · rfl
      · exact hs₃_st
      · simp [s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₄_stocks _
    have htr_add : CamelTrace 2
        (CamelState.mk x (1 + b2PairFuel x L) 0 (b2PairStocks L + Finsupp.single x 2))
        (CamelState.mk x 1 0 (Finsupp.single x (2 * (a :: L).length))) := by
      have hfin : CamelState.mk x 1 0 (Finsupp.single x (2 * L.length) + Finsupp.single x 2) =
          CamelState.mk x 1 0 (Finsupp.single x (2 * (a :: L).length)) := by
        rw [← Finsupp.single_add, List.length_cons, Nat.mul_add, mul_one]
      exact hfin ▸ b2AddStocksTrace (Finsupp.single x 2) tr
    exact ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.2]))
      (.cons (.pickUp s₁ 2 (by simp [s₁, s₀]) hs₁_a)
        (.cons (.walk s₂ x hx0 (by rw [hs₂_st, hax]; linarith [ha.2]))
          (.cons (hs₄_eq ▸ .drop s₃ 2 (by simp [s₃, s₂, s₁, s₀])) htr_add)))⟩

private lemma b2_pair_return_loop (k : ℕ) (L : List ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x) (hkL : 2 * (k : ℝ) * (1 - x) ≤ b2PairFuel x L) :
    ∃ (L' : List ℝ), L'.length = L.length ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      b2PairFuel x L' = b2PairFuel x L - 2 * (k : ℝ) * (1 - x) ∧
      Nonempty (CamelTrace 2
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single 0 (4 * k) + b2PairStocks L }
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single x (2 * k) + b2PairStocks L' }) := by
  induction k generalizing L with
  | zero =>
    refine ⟨L, rfl, hL, by simp, ⟨by simpa using CamelTrace.nil (B := 2) _⟩⟩
  | succ k ih =>
    let s₀ : CamelState :=
      { pos := 0, stomach := 0, back := 0,
        stocks := Finsupp.single 0 (4 * (k + 1)) + b2PairStocks L }
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach ≤ 1 := by simp [s₁, s₀]
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    let s₂ : CamelState :=
      { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_0 : 2 ≤ s₂.stocks s₂.pos := by
      simp only [s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    let s₃ : CamelState :=
      { s₂ with back := s₂.back + 2, stocks := s₂.stocks - Finsupp.single s₂.pos 2 }
    have hs₃_st : s₃.stomach = 2 := by simp [s₃, s₂, s₁, s₀]; norm_num
    have hs₃_pos : s₃.pos = 0 := rfl
    have hx_abs : |x - s₃.pos| = x := by rw [hs₃_pos, sub_zero, abs_of_nonneg hx0]
    let s₄ : CamelState := { s₃ with pos := x, stomach := s₃.stomach - |x - s₃.pos| }
    have hs₄_st : s₄.stomach = 2 - x := by dsimp [s₄]; rw [hs₃_st, hx_abs]
    let s₅ : CamelState :=
      { s₄ with back := s₄.back - 2, stocks := s₄.stocks + Finsupp.single s₄.pos 2 }
    have hs₅_stocks : s₅.stocks =
        b2PairStocks L + (Finsupp.single 0 (4 * k) + Finsupp.single x 2) := by
      simp only [s₅, s₄, s₃, s₂, s₁, s₀]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy0 : y = 0
      · subst hy0
        by_cases hx_0 : x = 0 <;> simp [hx_0] <;> omega
      · by_cases hyx : y = x
        · subst hyx; simp [hy0]
        · simp [hy0, hyx]
    have hE0 : 0 ≤ 2 * (1 - x) := by linarith
    have hEL : 2 * (1 - x) ≤ b2PairFuel x L := by
      have h0 : 0 ≤ 2 * (k : ℝ) * (1 - x) := by positivity
      push_cast at hkL; linarith
    rcases b2_push_pairs_and_return_zero L x (2 * (1 - x)) hx0 hE0 hL hEL with
      ⟨L₁, hlen₁, hmem₁, hrem₁, ⟨tr₁⟩⟩
    have hs₅_eq : s₅ = CamelState.mk x (x + 2 * (1 - x)) 0
        (b2PairStocks L + (Finsupp.single 0 (4 * k) + Finsupp.single x 2)) := by
      ext
      · rfl
      · dsimp [s₅]; rw [hs₄_st]; ring
      · simp [s₅, s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₅_stocks _
    have htr₁' : CamelTrace 2
        (CamelState.mk x (x + 2 * (1 - x)) 0
          (b2PairStocks L + (Finsupp.single 0 (4 * k) + Finsupp.single x 2)))
        (CamelState.mk 0 0 0
          (b2PairStocks L₁ + (Finsupp.single 0 (4 * k) + Finsupp.single x 2))) :=
      b2AddStocksTrace (Finsupp.single 0 (4 * k) + Finsupp.single x 2) tr₁
    have hkL₁ : 2 * (k : ℝ) * (1 - x) ≤ b2PairFuel x L₁ := by
      rw [hrem₁]; push_cast at hkL; linarith
    rcases ih L₁ hmem₁ hkL₁ with ⟨L₂, hlen₂, hmem₂, hrem₂, ⟨tr₂⟩⟩
    have hmid_stocks :
        b2PairStocks L₁ + (Finsupp.single 0 (4 * k) + Finsupp.single x 2) =
        (Finsupp.single 0 (4 * k) + b2PairStocks L₁) + Finsupp.single x 2 := by
      ext y; simp [add_comm, add_left_comm]
    have hfin_stocks :
        (Finsupp.single x (2 * k) + b2PairStocks L₂) + Finsupp.single x 2 =
        Finsupp.single x (2 * (k + 1)) + b2PairStocks L₂ := by
      ext y
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hyx : y = x
      · subst hyx; simp; omega
      · simp [hyx]
    have htr₂' : CamelTrace 2
        (CamelState.mk 0 0 0
          (b2PairStocks L₁ + (Finsupp.single 0 (4 * k) + Finsupp.single x 2)))
        (CamelState.mk 0 0 0 (Finsupp.single x (2 * (k + 1)) + b2PairStocks L₂)) := by
      have hfin :
          CamelState.mk 0 0 0 ((Finsupp.single x (2 * k) + b2PairStocks L₂) + Finsupp.single x 2) =
          CamelState.mk 0 0 0 (Finsupp.single x (2 * (k + 1)) + b2PairStocks L₂) := by
        rw [hfin_stocks]
      have htr := hfin ▸ b2AddStocksTrace (Finsupp.single x 2) tr₂
      rwa [← hmid_stocks] at htr
    refine ⟨L₂, hlen₂.trans hlen₁, hmem₂, by rw [hrem₂, hrem₁]; push_cast; ring,
      ⟨.cons (.eatFromStock s₀ (by simp [s₀]) hs₀_0)
        (.cons (.eatFromStock s₁ hs₁_st hs₁_0)
          (.cons (.pickUp s₂ 2 (by simp [s₂, s₁, s₀]) hs₂_0)
            (.cons (.walk s₃ x hx0 (by rw [hs₃_st, hx_abs]; linarith))
              (.cons (hs₅_eq ▸ .drop s₄ 2 (by simp [s₄, s₃, s₂, s₁, s₀]))
                (htr₁'.append htr₂')))))⟩⟩

/-- Preparatory transport for Lemma 3.4 Part 3: for `n ≥ 1` and `2 * n + 1 ≤ N ≤ 4 * n`,
let `x = (N - 1 - 2 * n) / (2 * n - 1) ∈ [0, 1]`. Starting from `initialState N`, the camel can
reach position `x` with `stomach = 1`, `back = 0`, and `2 * n` bananas stocked at `x`. -/
lemma b2_prep_to_pos {n : ℕ} (hn : 1 ≤ n) {N : ℝ}
    (hN1 : 2 * (n : ℝ) + 1 ≤ N) (hN2 : N ≤ 4 * (n : ℝ)) :
    let x : ℝ := (N - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)
    Nonempty (CamelTrace 2 (initialState N)
      { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x (2 * n) }) := by
  intro x
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt hden_pos)
  have hx1 : x ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hx_mul : (2 * (n : ℝ) - 1) * x + 1 = N - 2 * (n : ℝ) := by
    dsimp [x]; field_simp [ne_of_gt hden_pos]; ring
  have hfl_ge : 2 * n + 1 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN_fl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hN_lt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  let f₀ : ℝ := N - (⌊N⌋₊ : ℝ)
  have hf₀_0 : 0 ≤ f₀ := sub_nonneg.mpr hN_fl
  have hf₀_lt : f₀ < 1 := by dsimp [f₀]; linarith
  let m : ℕ := ⌊N⌋₊ - 2 * n
  have hm_ge : 1 ≤ m := by omega
  have hfl_eq : ⌊N⌋₊ = m + 2 * n := by omega
  let q : ℕ := m / 2
  let p : ℕ := m % 2
  have hm_div : m = 2 * q + p := (Nat.div_add_mod m 2).symm
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have hm1 : m = 1 := by omega
    have hfl_n1 : ⌊N⌋₊ = 2 * n + 1 := by omega
    have hf₀_eq : f₀ = (2 * (n : ℝ) - 1) * x := by
      dsimp [f₀]; rw [hfl_n1]; push_cast; linarith
    let s₀ : CamelState := initialState N
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl_n1]
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach = 1 + (2 * (n : ℝ) - 1) * x := by
      simp only [s₁, s₀, initialState_stomach]; change f₀ + 1 = _; linarith
    have hs₁_0 : 2 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl_n1, Finsupp.coe_tsub,
        Pi.sub_apply, Finsupp.single_eq_same]; omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 2, stocks := s₁.stocks - Finsupp.single s₁.pos 2 }
    have hs₂_st : s₂.stomach = 1 + (2 * (n : ℝ) - 1) * x := hs₁_st
    have hs₂_pos : s₂.pos = 0 := rfl
    have hx_abs : |x - s₂.pos| = x := by rw [hs₂_pos, sub_zero, abs_of_nonneg hx0]
    let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
    have hs₃_st : s₃.stomach = 1 + b2PairFuel x (List.replicate (n - 1) 0) := by
      rw [b2PairFuel_replicate_zero, Nat.cast_sub hn, Nat.cast_one]
      dsimp [s₃]; rw [hs₂_st, hx_abs]; ring
    have hs₃_stocks : s₃.stocks = b2PairStocks (List.replicate (n - 1) 0) := by
      rw [b2PairStocks_replicate]
      simp only [s₃, s₂, s₁, s₀, initialState_pos, initialState_stocks, hfl_n1]
      ext y
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hy0 : y = 0
      · subst hy0; simp; omega
      · simp [hy0]
    let s₄ : CamelState :=
      { s₃ with back := s₃.back - 2, stocks := s₃.stocks + Finsupp.single s₃.pos 2 }
    have hs₄_stocks :
        s₄.stocks = b2PairStocks (List.replicate (n - 1) 0) + Finsupp.single x 2 := by
      have hs₃_pos : s₃.pos = x := rfl
      change s₃.stocks + Finsupp.single s₃.pos 2 = _
      rw [hs₃_stocks, hs₃_pos]
    have hs₄_eq : s₄ = CamelState.mk x (1 + b2PairFuel x (List.replicate (n - 1) 0)) 0
        (b2PairStocks (List.replicate (n - 1) 0) + Finsupp.single x 2) := by
      ext
      · rfl
      · exact hs₃_st
      · simp [s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₄_stocks _
    have hmem : ∀ a ∈ List.replicate (n - 1) 0, 0 ≤ a ∧ a ≤ x := fun a ha ↦ by
      rcases List.mem_replicate.mp ha with ⟨_, rfl⟩; exact ⟨le_rfl, hx0⟩
    rcases b2_push_pairs_all_to_x_stay (List.replicate (n - 1) 0) x hx0 hmem with ⟨tr_push⟩
    have htr_fin : CamelTrace 2
        (CamelState.mk x (1 + b2PairFuel x (List.replicate (n - 1) 0)) 0
          (b2PairStocks (List.replicate (n - 1) 0) + Finsupp.single x 2))
        (CamelState.mk x 1 0 (Finsupp.single x (2 * n))) := by
      have hlen : (List.replicate (n - 1) (0 : ℝ)).length = n - 1 := List.length_replicate
      have hfin_eq :
          CamelState.mk x 1 0
            (Finsupp.single x (2 * (List.replicate (n - 1) (0 : ℝ)).length) +
              Finsupp.single x 2) =
          CamelState.mk x 1 0 (Finsupp.single x (2 * n)) := by
        rw [hlen, ← Finsupp.single_add, show 2 * (n - 1) + 2 = 2 * n by omega]
      exact hfin_eq ▸ b2AddStocksTrace (Finsupp.single x 2) tr_push
    have hst_x : x ≤ s₂.stomach := by
      rw [hs₂_st]
      have h2x : 0 ≤ (2 * (n : ℝ) - 2) * x := mul_nonneg (by linarith) hx0
      linarith
    exact ⟨.cons (.eatFromStock s₀ (by simp only [s₀, initialState_stomach]; linarith) hs₀_0)
      (.cons (.pickUp s₁ 2 (by simp [s₁, s₀]) hs₁_0)
        (.cons (.walk s₂ x hx0 (by rw [hx_abs]; exact hst_x))
          (.cons (hs₄_eq ▸ CamelStep.drop s₃ 2 (by simp [s₃, s₂, s₁, s₀])) htr_fin)))⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos)
    have hq_le_n : q ≤ n := by
      have h1 : (2 * q : ℝ) ≤ (m : ℝ) + f₀ := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
        rw [hm_div]; push_cast; linarith
      have h2 : (m : ℝ) + f₀ = N - 2 * (n : ℝ) := by
        dsimp [f₀]; rw [hfl_eq]; push_cast; ring
      exact_mod_cast (by linarith : (q : ℝ) ≤ (n : ℝ))
    let u : ℕ := n - q
    let r : ℝ := (p : ℝ) + f₀
    have hr0 : 0 ≤ r := add_nonneg (Nat.cast_nonneg _) hf₀_0
    have hN_eq : N - 2 * (n : ℝ) = 2 * (q : ℝ) + r := by
      dsimp [r, f₀]; rw [hfl_eq, hm_div]; push_cast; ring
    have hu_eq : (u : ℝ) = (n : ℝ) - (q : ℝ) := by simp only [u]; rw [Nat.cast_sub hq_le_n]
    have hru : r ≤ 2 * (u : ℝ) * x := by
      have hdiff : 2 * (u : ℝ) * x - r = (2 * (q : ℝ) - 1) * (1 - x) := by
        rw [hu_eq]; linarith
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
      have hprod : 0 ≤ (2 * (q : ℝ) - 1) * (1 - x) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hfirst : Nonempty (CamelTrace 2 (initialState N)
        (CamelState.mk 0 r 0
          (b2PairStocks (List.replicate u 0) + Finsupp.single 0 (4 * (k + 1))))) := by
      have hstk : b2PairStocks (List.replicate u 0) + Finsupp.single 0 (4 * (k + 1)) =
          Finsupp.single 0 (2 * q + 2 * n) := by
        rw [b2PairStocks_replicate, ← Finsupp.single_add]; congr 1; omega
      rw [hstk]
      have hp01 : p = 0 ∨ p = 1 := by omega
      rcases hp01 with hp_eq | hp_eq
      · have hr_eq : r = f₀ := by dsimp [r]; rw [hp_eq]; simp
        have hfl_eq' : ⌊N⌋₊ = 2 * q + 2 * n := by omega
        have hinit : initialState N = CamelState.mk 0 r 0 (Finsupp.single 0 (2 * q + 2 * n)) := by
          ext <;> simp [initialState_pos, initialState_stomach, initialState_back,
            initialState_stocks, hr_eq, f₀, hfl_eq']
        exact ⟨hinit ▸ .nil _⟩
      · have hr_eq : r = 1 + f₀ := by dsimp [r]; rw [hp_eq]; norm_num
        have hfl_eq' : ⌊N⌋₊ = 2 * q + 2 * n + 1 := by omega
        let s₀ : CamelState := initialState N
        have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl_eq']
        have hstk_fin : s₀.stocks - Finsupp.single s₀.pos 1 =
            Finsupp.single 0 (2 * q + 2 * n) := by
          simp only [s₀, initialState_pos, initialState_stocks, hfl_eq']
          ext y
          simp only [Finsupp.coe_tsub, Pi.sub_apply]
          by_cases hy0 : y = 0 <;> simp [hy0]
        have hfin :
            { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 } =
            CamelState.mk 0 r 0 (Finsupp.single 0 (2 * q + 2 * n)) := by
          ext
          · rfl
          · simp only [s₀, initialState_stomach]; change f₀ + 1 = r; linarith
          · rfl
          · exact DFunLike.congr_fun hstk_fin _
        exact ⟨.cons (hfin ▸ .eatFromStock s₀ (by
          simp only [s₀, initialState_stomach]; change f₀ ≤ 1; linarith) hs₀_0) (.nil _)⟩
    rcases hfirst with ⟨tr₀⟩
    rcases b2_carry_pairs_from_zero u x r hx0 hr0 hru with ⟨L₁, hlen₁, hmem₁, hrem₁, ⟨tr₁⟩⟩
    have htr₁' : CamelTrace 2
        (CamelState.mk 0 r 0 (b2PairStocks (List.replicate u 0) + Finsupp.single 0 (4 * (k + 1))))
        (CamelState.mk 0 0 0 (b2PairStocks L₁ + Finsupp.single 0 (4 * (k + 1)))) :=
      b2AddStocksTrace (Finsupp.single 0 (4 * (k + 1))) tr₁
    have hL₁_rem : b2PairFuel x L₁ = (2 * (k : ℝ) + 1) * (1 - x) := by
      have hq_eq : (q : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hrem₁, hu_eq, hq_eq]; rw [hq_eq] at hN_eq; nlinarith [hx_mul, hN_eq]
    have hkL₁ : 2 * (k : ℝ) * (1 - x) ≤ b2PairFuel x L₁ := by rw [hL₁_rem]; linarith
    rcases b2_pair_return_loop k L₁ x hx0 hx1 hmem₁ hkL₁ with
      ⟨L₂, hlen₂, hmem₂, hrem₂, ⟨tr₂⟩⟩
    have hstk₁ : b2PairStocks L₁ + Finsupp.single 0 (4 * (k + 1)) =
        (Finsupp.single 0 (4 * k) + b2PairStocks L₁) + Finsupp.single 0 4 := by
      ext y
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hy0 : y = 0
      · subst hy0; simp; omega
      · simp [hy0]
    have htr₂' : CamelTrace 2
        (CamelState.mk 0 0 0 (b2PairStocks L₁ + Finsupp.single 0 (4 * (k + 1))))
        (CamelState.mk 0 0 0
          ((Finsupp.single x (2 * k) + b2PairStocks L₂) + Finsupp.single 0 4)) := by
      rw [hstk₁]; exact b2AddStocksTrace (Finsupp.single 0 4) tr₂
    let s₀ : CamelState :=
      CamelState.mk 0 0 0 ((Finsupp.single x (2 * k) + b2PairStocks L₂) + Finsupp.single 0 4)
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach ≤ 1 := by simp [s₁, s₀]
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    let s₂ : CamelState :=
      { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_0 : 2 ≤ s₂.stocks s₂.pos := by
      simp only [s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]; omega
    let s₃ : CamelState :=
      { s₂ with back := s₂.back + 2, stocks := s₂.stocks - Finsupp.single s₂.pos 2 }
    have hs₃_st : s₃.stomach = 2 := by simp [s₃, s₂, s₁, s₀]; norm_num
    have hs₃_pos : s₃.pos = 0 := rfl
    have hx_abs : |x - s₃.pos| = x := by rw [hs₃_pos, sub_zero, abs_of_nonneg hx0]
    let s₄ : CamelState := { s₃ with pos := x, stomach := s₃.stomach - |x - s₃.pos| }
    have hL₂_rem : b2PairFuel x L₂ = 1 - x := by rw [hrem₂, hL₁_rem]; ring
    have hs₄_st : s₄.stomach = 1 + b2PairFuel x L₂ := by
      dsimp [s₄]; rw [hs₃_st, hx_abs, hL₂_rem]; ring
    let s₅ : CamelState :=
      { s₄ with back := s₄.back - 2, stocks := s₄.stocks + Finsupp.single s₄.pos 2 }
    have hs₅_stocks : s₅.stocks = b2PairStocks L₂ + Finsupp.single x (2 * (k + 1)) := by
      simp only [s₅, s₄, s₃, s₂, s₁, s₀]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy0 : y = 0
      · subst hy0
        by_cases hx_0 : x = 0
        · simp [hx_0]; omega
        · simp [hx_0]
      · by_cases hyx : y = x
        · subst hyx; simp [hy0]; omega
        · simp [hy0, hyx]
    have hs₅_eq : s₅ = CamelState.mk x (1 + b2PairFuel x L₂) 0
        (b2PairStocks L₂ + Finsupp.single x (2 * (k + 1))) := by
      ext
      · rfl
      · exact hs₄_st
      · simp [s₅, s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₅_stocks _
    rcases b2_push_pairs_all_to_x_stay L₂ x hx0 hmem₂ with ⟨tr₃⟩
    have htr₃' : CamelTrace 2
        (CamelState.mk x (1 + b2PairFuel x L₂) 0
          (b2PairStocks L₂ + Finsupp.single x (2 * (k + 1))))
        (CamelState.mk x 1 0 (Finsupp.single x (2 * n))) := by
      have hfin_eq :
          CamelState.mk x 1 0 (Finsupp.single x (2 * L₂.length) +
            Finsupp.single x (2 * (k + 1))) =
          CamelState.mk x 1 0 (Finsupp.single x (2 * n)) := by
        rw [← Finsupp.single_add]; congr 2; omega
      exact hfin_eq ▸ b2AddStocksTrace (Finsupp.single x (2 * (k + 1))) tr₃
    have tr_last : CamelTrace 2 s₀ (CamelState.mk x 1 0 (Finsupp.single x (2 * n))) :=
      .cons (.eatFromStock s₀ (by simp [s₀]) hs₀_0)
        (.cons (.eatFromStock s₁ hs₁_st hs₁_0)
          (.cons (.pickUp s₂ 2 (by simp [s₂, s₁, s₀]) hs₂_0)
            (.cons (.walk s₃ x hx0 (by rw [hs₃_st, hx_abs]; linarith))
              (.cons (hs₅_eq ▸ CamelStep.drop s₄ 2 (by simp [s₄, s₃, s₂, s₁, s₀])) htr₃'))))
    exact ⟨tr₀.append (htr₁'.append (htr₂'.append tr_last))⟩

end Papers.arxiv_2404_02828
