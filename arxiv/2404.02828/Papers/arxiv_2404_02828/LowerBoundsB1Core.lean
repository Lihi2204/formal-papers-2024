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
# Trace Infrastructure for `B = 1` Lower Bounds (`arXiv:2404.02828v1`, Section 3)

This module provides trajectory transformation primitives (adding untouched stock reserves,
spatial translation, and path folding) and the preparatory transport construction for Lemma 3.1,
Theorems 3.2, and 3.3 of Michiel de Bondt, *"A camel with a less strict diet"*, Section 3.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Adding untouched stocks and spatial translation -/

private lemma mapDomain_sub_single_local {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ)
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
noncomputable def addStocksTrace {B : ℕ} (extra : ℝ →₀ ℕ) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    CamelTrace B { s₁ with stocks := s₁.stocks + extra }
      { s₂ with stocks := s₂.stocks + extra } :=
  match t with
  | .nil s => .nil { s with stocks := s.stocks + extra }
  | .cons h tr => by
    have ih := addStocksTrace extra tr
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
        simp only [Finsupp.coe_add, Pi.add_apply]
        omega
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
        simp only [Finsupp.coe_add, Pi.add_apply]
        omega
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

lemma addStocksTrace_maxPos {B : ℕ} (extra : ℝ →₀ ℕ) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    (addStocksTrace extra t).maxPos = t.maxPos := by
  induction t with
  | nil s => rfl
  | @cons a b c h tr ih =>
    cases h <;> simp [addStocksTrace, CamelTrace.maxPos_cons, ih]

/-- Spatial translation of a camel state by `x₀ : ℝ`. -/
@[expose] noncomputable def shiftState (x₀ : ℝ) (s : CamelState) : CamelState where
  pos := s.pos + x₀
  stomach := s.stomach
  back := s.back
  stocks := s.stocks.mapDomain (fun y ↦ y + x₀)

@[simp] lemma shiftState_pos (x₀ : ℝ) (s : CamelState) :
    (shiftState x₀ s).pos = s.pos + x₀ := rfl
@[simp] lemma shiftState_stomach (x₀ : ℝ) (s : CamelState) :
    (shiftState x₀ s).stomach = s.stomach := rfl
@[simp] lemma shiftState_back (x₀ : ℝ) (s : CamelState) :
    (shiftState x₀ s).back = s.back := rfl
@[simp] lemma shiftState_stocks (x₀ : ℝ) (s : CamelState) :
    (shiftState x₀ s).stocks = s.stocks.mapDomain (fun y ↦ y + x₀) := rfl

private noncomputable def shiftStep {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) :
    CamelStep B (shiftState x₀ s₁) (shiftState x₀ s₂) := by
  cases h with
  | drop k hk =>
    have hk' : k ≤ (shiftState x₀ s₁).back := by simpa [shiftState] using hk
    have hfin :
        { shiftState x₀ s₁ with
          back := (shiftState x₀ s₁).back - k,
          stocks := (shiftState x₀ s₁).stocks + Finsupp.single (shiftState x₀ s₁).pos k } =
        shiftState x₀
          { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
      ext <;> simp [shiftState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    exact hfin ▸ .drop (shiftState x₀ s₁) k hk'
  | pickUp k hk hs =>
    have hk' : (shiftState x₀ s₁).back + k ≤ B := by simpa [shiftState] using hk
    let hpair := mapDomain_sub_single_local (g := fun y ↦ y + x₀) s₁.stocks s₁.pos k hs
    have hfin :
        { shiftState x₀ s₁ with
          back := (shiftState x₀ s₁).back + k,
          stocks := (shiftState x₀ s₁).stocks - Finsupp.single (shiftState x₀ s₁).pos k } =
        shiftState x₀
          { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
      ext <;> simp [shiftState, hpair.2]
    exact hfin ▸ .pickUp (shiftState x₀ s₁) k hk' hpair.1
  | eatFromBack hst hb =>
    have hst' : (shiftState x₀ s₁).stomach ≤ 1 := by simpa [shiftState] using hst
    have hb' : 1 ≤ (shiftState x₀ s₁).back := by simpa [shiftState] using hb
    have hfin :
        { shiftState x₀ s₁ with
          back := (shiftState x₀ s₁).back - 1, stomach := (shiftState x₀ s₁).stomach + 1 } =
        shiftState x₀ { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [shiftState]
    exact hfin ▸ .eatFromBack (shiftState x₀ s₁) hst' hb'
  | eatFromStock hst hs =>
    have hst' : (shiftState x₀ s₁).stomach ≤ 1 := by simpa [shiftState] using hst
    let hpair := mapDomain_sub_single_local (g := fun y ↦ y + x₀) s₁.stocks s₁.pos 1 hs
    have hfin :
        { shiftState x₀ s₁ with
          stocks := (shiftState x₀ s₁).stocks - Finsupp.single (shiftState x₀ s₁).pos 1,
          stomach := (shiftState x₀ s₁).stomach + 1 } =
        shiftState x₀
          { s₁ with stocks := s₁.stocks - Finsupp.single s₁.pos 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [shiftState, hpair.2]
    exact hfin ▸ .eatFromStock (shiftState x₀ s₁) hst' hpair.1
  | walk x' hx' hd =>
    have hx'_sh : 0 ≤ x' + x₀ := add_nonneg hx' hx₀
    have hd_sh : |(x' + x₀) - (shiftState x₀ s₁).pos| ≤ (shiftState x₀ s₁).stomach := by
      simpa [shiftState] using hd
    have hfin :
        { shiftState x₀ s₁ with
          pos := x' + x₀,
          stomach := (shiftState x₀ s₁).stomach - |(x' + x₀) - (shiftState x₀ s₁).pos| } =
        shiftState x₀ { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
      ext <;> simp [shiftState]
    exact hfin ▸ .walk (shiftState x₀ s₁) (x' + x₀) hx'_sh hd_sh

/-- Translate every step of a valid trace by `x₀ ≥ 0`. -/
noncomputable def shiftTrace {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    CamelTrace B (shiftState x₀ s₁) (shiftState x₀ s₂) :=
  match t with
  | .nil s => .nil (shiftState x₀ s)
  | .cons h tr => .cons (shiftStep hx₀ h) (shiftTrace hx₀ tr)

lemma shiftTrace_maxPos {B : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    (shiftTrace hx₀ t).maxPos = t.maxPos + x₀ := by
  induction t with
  | nil _ => simp [shiftTrace]
  | cons _ tr ih =>
    simp [shiftTrace, CamelTrace.maxPos_cons, shiftState_pos, ih, max_add_add_right]

/-! ### Path folding around a midpoint `D` -/

/-- Fold position `v` across `D`: `min v (2 * D - v)`. -/
@[expose] noncomputable def foldPos (D v : ℝ) : ℝ := min v (2 * D - v)

lemma foldPos_def (D v : ℝ) : foldPos D v = min v (2 * D - v) := rfl

/-- Fold a state across `D` via `foldPos D`. -/
@[expose] noncomputable def foldState (D : ℝ) (s : CamelState) : CamelState where
  pos := foldPos D s.pos
  stomach := s.stomach
  back := s.back
  stocks := s.stocks.mapDomain (foldPos D)

@[simp] lemma foldState_pos (D : ℝ) (s : CamelState) :
    (foldState D s).pos = foldPos D s.pos := rfl
@[simp] lemma foldState_stomach (D : ℝ) (s : CamelState) :
    (foldState D s).stomach = s.stomach := rfl
@[simp] lemma foldState_back (D : ℝ) (s : CamelState) :
    (foldState D s).back = s.back := rfl
@[simp] lemma foldState_stocks (D : ℝ) (s : CamelState) :
    (foldState D s).stocks = s.stocks.mapDomain (foldPos D) := rfl

private lemma foldPos_nonneg {D v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ≤ 2 * D) :
    0 ≤ foldPos D v :=
  le_min hv0 (sub_nonneg.mpr hv2)

private lemma foldPos_eq_self {D v : ℝ} (hv : v ≤ D) : foldPos D v = v :=
  min_eq_left (by linarith)

private lemma foldPos_eq_reflect {D v : ℝ} (hv : D ≤ v) : foldPos D v = 2 * D - v :=
  min_eq_right (by linarith)

private noncomputable def foldStep {B : ℕ} (D : ℝ) (hD0 : 0 ≤ D) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) (hs2 : s₂.pos ≤ 2 * D) :
    CamelTrace B (foldState D s₁) (foldState D s₂) := by
  cases h with
  | drop k hk =>
    have hk' : k ≤ (foldState D s₁).back := by simpa [foldState] using hk
    have hfin :
        { foldState D s₁ with
          back := (foldState D s₁).back - k,
          stocks := (foldState D s₁).stocks + Finsupp.single (foldState D s₁).pos k } =
        foldState D
          { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
      ext <;> simp [foldState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    exact .cons (hfin ▸ .drop (foldState D s₁) k hk') (.nil _)
  | pickUp k hk hs =>
    have hk' : (foldState D s₁).back + k ≤ B := by simpa [foldState] using hk
    let hpair := mapDomain_sub_single_local (g := foldPos D) s₁.stocks s₁.pos k hs
    have hfin :
        { foldState D s₁ with
          back := (foldState D s₁).back + k,
          stocks := (foldState D s₁).stocks - Finsupp.single (foldState D s₁).pos k } =
        foldState D
          { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
      ext <;> simp [foldState, hpair.2]
    exact .cons (hfin ▸ .pickUp (foldState D s₁) k hk' hpair.1) (.nil _)
  | eatFromBack hst hb =>
    have hst' : (foldState D s₁).stomach ≤ 1 := by simpa [foldState] using hst
    have hb' : 1 ≤ (foldState D s₁).back := by simpa [foldState] using hb
    have hfin :
        { foldState D s₁ with
          back := (foldState D s₁).back - 1, stomach := (foldState D s₁).stomach + 1 } =
        foldState D { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [foldState]
    exact .cons (hfin ▸ .eatFromBack (foldState D s₁) hst' hb') (.nil _)
  | eatFromStock hst hs =>
    have hst' : (foldState D s₁).stomach ≤ 1 := by simpa [foldState] using hst
    let hpair := mapDomain_sub_single_local (g := foldPos D) s₁.stocks s₁.pos 1 hs
    have hfin :
        { foldState D s₁ with
          stocks := (foldState D s₁).stocks - Finsupp.single (foldState D s₁).pos 1,
          stomach := (foldState D s₁).stomach + 1 } =
        foldState D
          { s₁ with stocks := s₁.stocks - Finsupp.single s₁.pos 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [foldState, hpair.2]
    exact .cons (hfin ▸ .eatFromStock (foldState D s₁) hst' hpair.1) (.nil _)
  | walk x' hx' hd =>
    have hx'_2D : x' ≤ 2 * D := hs2
    have hfx'0 : 0 ≤ foldPos D x' := foldPos_nonneg hx' hx'_2D
    by_cases h1 : s₁.pos ≤ D <;> by_cases h2 : x' ≤ D
    · have heq : |foldPos D x' - foldPos D s₁.pos| = |x' - s₁.pos| := by
        rw [foldPos_eq_self h1, foldPos_eq_self h2]
      have hd' : |foldPos D x' - (foldState D s₁).pos| ≤ (foldState D s₁).stomach := by
        simpa [foldState_pos, foldState_stomach, heq] using hd
      have hfin :
          { foldState D s₁ with
            pos := foldPos D x',
            stomach := (foldState D s₁).stomach - |foldPos D x' - (foldState D s₁).pos| } =
          foldState D { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [foldState, heq]
      exact .cons (hfin ▸ .walk (foldState D s₁) (foldPos D x') hfx'0 hd') (.nil _)
    · push Not at h2
      have hd1_eq : |D - foldPos D s₁.pos| = D - s₁.pos := by
        rw [foldPos_eq_self h1, abs_of_nonneg (by linarith)]
      have horig : |x' - s₁.pos| = x' - s₁.pos := abs_of_nonneg (by linarith)
      have hd1 : |D - (foldState D s₁).pos| ≤ (foldState D s₁).stomach := by
        rw [foldState_pos, hd1_eq, foldState_stomach]; linarith
      let smid : CamelState :=
        { foldState D s₁ with
          pos := D, stomach := (foldState D s₁).stomach - |D - (foldState D s₁).pos| }
      have hd2_eq : |foldPos D x' - smid.pos| = x' - D := by
        simp only [smid, foldPos_eq_reflect (le_of_lt h2)]
        rw [show (2 * D - x') - D = -(x' - D) by ring, abs_neg, abs_of_nonneg (by linarith)]
      have hd2 : |foldPos D x' - smid.pos| ≤ smid.stomach := by
        rw [hd2_eq]
        dsimp [smid]
        rw [hd1_eq]
        linarith
      have hfin :
          { smid with pos := foldPos D x', stomach := smid.stomach - |foldPos D x' - smid.pos| } =
          foldState D { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [smid, foldState, hd1_eq, hd2_eq, horig]
        linarith
      exact .cons (.walk (foldState D s₁) D hD0 hd1)
        (.cons (hfin ▸ .walk smid (foldPos D x') hfx'0 hd2) (.nil _))
    · push Not at h1
      have hd1_eq : |D - foldPos D s₁.pos| = s₁.pos - D := by
        rw [foldPos_eq_reflect (le_of_lt h1)]
        rw [show D - (2 * D - s₁.pos) = s₁.pos - D by ring, abs_of_nonneg (by linarith)]
      have horig : |x' - s₁.pos| = s₁.pos - x' := by
        rw [abs_of_nonpos (by linarith)]; ring
      have hd1 : |D - (foldState D s₁).pos| ≤ (foldState D s₁).stomach := by
        rw [foldState_pos, hd1_eq, foldState_stomach]; linarith
      let smid : CamelState :=
        { foldState D s₁ with
          pos := D, stomach := (foldState D s₁).stomach - |D - (foldState D s₁).pos| }
      have hd2_eq : |foldPos D x' - smid.pos| = D - x' := by
        simp only [smid, foldPos_eq_self h2]
        rw [abs_of_nonpos (by linarith)]; ring
      have hd2 : |foldPos D x' - smid.pos| ≤ smid.stomach := by
        rw [hd2_eq]
        dsimp [smid]
        rw [hd1_eq]
        linarith
      have hfin :
          { smid with pos := foldPos D x', stomach := smid.stomach - |foldPos D x' - smid.pos| } =
          foldState D { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [smid, foldState, hd1_eq, hd2_eq, horig]
        linarith
      exact .cons (.walk (foldState D s₁) D hD0 hd1)
        (.cons (hfin ▸ .walk smid (foldPos D x') hfx'0 hd2) (.nil _))
    · push Not at h1 h2
      have heq : |foldPos D x' - foldPos D s₁.pos| = |x' - s₁.pos| := by
        rw [foldPos_eq_reflect (le_of_lt h1), foldPos_eq_reflect (le_of_lt h2)]
        rw [show (2 * D - x') - (2 * D - s₁.pos) = -(x' - s₁.pos) by ring, abs_neg]
      have hd' : |foldPos D x' - (foldState D s₁).pos| ≤ (foldState D s₁).stomach := by
        simpa [foldState_pos, foldState_stomach, heq] using hd
      have hfin :
          { foldState D s₁ with
            pos := foldPos D x',
            stomach := (foldState D s₁).stomach - |foldPos D x' - (foldState D s₁).pos| } =
          foldState D { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [foldState, heq]
      exact .cons (hfin ▸ .walk (foldState D s₁) (foldPos D x') hfx'0 hd') (.nil _)

/-- Fold every step of a trace around `D ≥ 0`, provided `t.maxPos ≤ 2 * D`. Any walk crossing `D`
is split at `D` so that `D` is visited along the folded trace and exact stomach fuel is
preserved. -/
noncomputable def foldTrace {B : ℕ} (D : ℝ) (hD0 : 0 ≤ D) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (ht_max : t.maxPos ≤ 2 * D) :
    CamelTrace B (foldState D s₁) (foldState D s₂) :=
  match t with
  | .nil s => .nil (foldState D s)
  | .cons h tr => by
    have hmax_cons : max s₁.pos tr.maxPos ≤ 2 * D := by
      simpa [CamelTrace.maxPos_cons] using ht_max
    have htr_2D : tr.maxPos ≤ 2 * D := le_trans (le_max_right _ _) hmax_cons
    have hs2_2D : _ ≤ 2 * D := le_trans tr.left_le_maxPos htr_2D
    exact (foldStep D hD0 h hs2_2D).append (foldTrace D hD0 tr htr_2D)

lemma foldTrace_maxPos_ge {B : ℕ} {D : ℝ} (hD0 : 0 ≤ D) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (hs1 : s₁.pos ≤ D) (hD : D ≤ t.maxPos) (ht_max : t.maxPos ≤ 2 * D) :
    D ≤ (foldTrace D hD0 t ht_max).maxPos := by
  induction t with
  | nil s =>
    simp only [CamelTrace.maxPos_nil] at hD
    have hsd : s.pos = D := le_antisymm hs1 hD
    simp [foldTrace, hsd, foldPos_eq_self le_rfl]
  | @cons s₁' s₂' s₃' h tr ih =>
    have ht_max' : max s₁'.pos tr.maxPos ≤ 2 * D := by
      simpa [CamelTrace.maxPos_cons] using ht_max
    simp only [CamelTrace.maxPos_cons] at hD
    have htr_2D : tr.maxPos ≤ 2 * D := le_trans (le_max_right _ _) ht_max'
    rcases eq_or_lt_of_le hs1 with hs1_eq | hs1_lt
    · have hL := (foldTrace D hD0 (.cons h tr) ht_max).left_le_maxPos
      simpa [foldState_pos, hs1_eq, foldPos_eq_self le_rfl] using hL
    · rw [foldTrace.eq_2, CamelTrace.maxPos_append]
      rcases le_or_gt D s₂'.pos with hs2_ge | hs2_lt
      · refine le_trans ?_ (le_max_left _ _)
        rcases eq_or_lt_of_le hs2_ge with hs2_eq | hs2_gt
        · have hR := (foldStep D hD0 h (le_trans tr.left_le_maxPos htr_2D)).right_le_maxPos
          simpa [foldState_pos, ← hs2_eq, foldPos_eq_self le_rfl] using hR
        · cases h with
          | drop _ _ => dsimp at hs2_gt; linarith
          | pickUp _ _ _ => dsimp at hs2_gt; linarith
          | eatFromBack _ _ => dsimp at hs2_gt; linarith
          | eatFromStock _ _ => dsimp at hs2_gt; linarith
          | walk x' hx' hd =>
            dsimp at hs2_gt hs1_lt
            simp only [foldStep]
            split_ifs with h1
            · linarith
            · simp only [CamelTrace.maxPos_cons]
              exact le_trans (le_max_left _ _) (le_max_right _ _)
      · have hD_tr : D ≤ tr.maxPos := by
          rcases le_max_iff.mp hD with h1 | h2
          · linarith
          · exact h2
        exact le_trans (ih (le_of_lt hs2_lt) hD_tr htr_2D) (le_max_right _ _)

/-! ### Preparatory transport to `x = (N - n - 1) / (2n - 1)` for `B = 1` -/

/-- Stock multiset encoded by a list of banana positions. -/
private noncomputable def stocksOfList : List ℝ → (ℝ →₀ ℕ)
  | [] => 0
  | a :: L => stocksOfList L + Finsupp.single a 1

@[simp] private lemma stocksOfList_nil : stocksOfList [] = 0 := rfl
@[simp] private lemma stocksOfList_cons (a : ℝ) (L : List ℝ) :
    stocksOfList (a :: L) = stocksOfList L + Finsupp.single a 1 := rfl

private lemma stocksOfList_replicate (k : ℕ) (x : ℝ) :
    stocksOfList (List.replicate k x) = Finsupp.single x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, stocksOfList_cons, ih, ← Finsupp.single_add]

private lemma stocksOfList_eq_single {x : ℝ} (L : List ℝ) (hL : ∀ a ∈ L, a = x) :
    stocksOfList L = Finsupp.single x L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a = x := hL a (by simp)
    have hL' : ∀ b ∈ L, b = x := fun b hb ↦ hL b (by simp [hb])
    rw [stocksOfList_cons, ih hL', ha, ← Finsupp.single_add, List.length_cons]

/-- Remaining round-trip carrying fuel `∑ 2 * (x - a)` for a list of banana positions. -/
private noncomputable def remainingFuel (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: L => 2 * (x - a) + remainingFuel x L

@[simp] private lemma remainingFuel_nil (x : ℝ) : remainingFuel x [] = 0 := rfl
@[simp] private lemma remainingFuel_cons (x a : ℝ) (L : List ℝ) :
    remainingFuel x (a :: L) = 2 * (x - a) + remainingFuel x L := rfl

private lemma remainingFuel_replicate_zero (u : ℕ) (x : ℝ) :
    remainingFuel x (List.replicate u 0) = 2 * (u : ℝ) * x := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [List.replicate_succ, remainingFuel_cons, ih]
    push_cast
    ring

private lemma remainingFuel_nonneg {x : ℝ} (L : List ℝ) (hL : ∀ a ∈ L, a ≤ x) :
    0 ≤ remainingFuel x L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ≤ x := hL a (by simp)
    have hL' : ∀ b ∈ L, b ≤ x := fun b hb ↦ hL b (by simp [hb])
    rw [remainingFuel_cons]
    linarith [ih hL']

/-- Spend `r ∈ [0, 2]` initial stomach fuel at `0` advancing `u` bananas from `0` into `[0, x]`
and returning to `0` with `stomach = 0`. -/
private lemma carryFromZeroPhase (u : ℕ) (x r : ℝ) (hx0 : 0 ≤ x)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hru : r ≤ 2 * (u : ℝ) * x) :
    ∃ (L' : List ℝ),
      L'.length = u ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      remainingFuel x L' = 2 * (u : ℝ) * x - r ∧
      Nonempty (CamelTrace 1
        { pos := 0, stomach := r, back := 0, stocks := stocksOfList (List.replicate u 0) }
        { pos := 0, stomach := 0, back := 0, stocks := stocksOfList L' }) := by
  induction u generalizing r with
  | zero =>
    have hr_zero : r = 0 := by simp at hru; linarith
    refine ⟨[], rfl, fun _ h ↦ by simp at h, by simp [hr_zero], ⟨by simpa [hr_zero] using .nil _⟩⟩
  | succ u ih =>
    by_cases hrx : r ≤ 2 * x
    · let b : ℝ := r / 2
      have hb0 : 0 ≤ b := by dsimp [b]; linarith
      have hbx : b ≤ x := by dsimp [b]; linarith
      have hbr : b ≤ r := by dsimp [b]; linarith
      let s₀ : CamelState :=
        { pos := 0, stomach := r, back := 0, stocks := stocksOfList (List.replicate (u + 1) 0) }
      have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
        simp [s₀, List.replicate_succ]
      let s₁ : CamelState :=
        { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs₁_st : s₁.stomach = r := rfl
      have hs₁_pos : s₁.pos = 0 := rfl
      let s₂ : CamelState :=
        { s₁ with pos := b, stomach := s₁.stomach - |b - s₁.pos| }
      have hb_abs : |b - s₁.pos| = b := by
        rw [hs₁_pos, sub_zero, abs_of_nonneg hb0]
      have hs₂_st : s₂.stomach = b := by
        dsimp [s₂]; rw [hs₁_st, hb_abs]; dsimp [b]; ring
      let s₃ : CamelState :=
        { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
      have hs₃_st : s₃.stomach = b := hs₂_st
      have hs₃_pos : s₃.pos = b := rfl
      have hs₃_stocks : s₃.stocks = stocksOfList (b :: List.replicate u 0) := by
        simp only [s₃, s₂, s₁, s₀, List.replicate_succ, stocksOfList_cons]
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        omega
      let s₄ : CamelState :=
        { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
      have hfin : s₄ = CamelState.mk 0 0 0 (stocksOfList (b :: List.replicate u 0)) := by
        ext
        · rfl
        · simp only [s₄, hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hb0]
          dsimp [b]; ring
        · simp [s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₃_stocks _
      refine ⟨b :: List.replicate u 0, by simp, fun a ha ↦ by
        simp only [List.mem_cons, List.mem_replicate] at ha
        rcases ha with rfl | ⟨_, rfl⟩
        · exact ⟨hb0, hbx⟩
        · exact ⟨le_rfl, hx0⟩,
        by
          rw [remainingFuel_cons, remainingFuel_replicate_zero]
          push_cast; dsimp [b]; ring,
        ⟨.cons (.pickUp s₀ 1 (by simp [s₀]) hs₀_0)
          (.cons (.walk s₁ b hb0 (by rw [hs₁_st, hb_abs]; exact hbr))
            (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
              (.cons (hfin ▸ .walk s₃ 0 le_rfl (by
                rw [hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hb0]))
                (.nil _))))⟩⟩
    · have h2x_lt : 2 * x < r := lt_of_not_ge hrx
      have hr'_0 : 0 ≤ r - 2 * x := by linarith
      have hr'_2 : r - 2 * x ≤ 2 := by linarith
      have hru' : r - 2 * x ≤ 2 * (u : ℝ) * x := by
        push_cast at hru; linarith
      rcases ih (r - 2 * x) hr'_0 hr'_2 hru' with ⟨L', hlen, hmem, hrem, ⟨tr⟩⟩
      let s₀ : CamelState :=
        { pos := 0, stomach := r, back := 0, stocks := stocksOfList (List.replicate (u + 1) 0) }
      have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
        simp [s₀, List.replicate_succ]
      let s₁ : CamelState :=
        { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
      have hs₁_st : s₁.stomach = r := rfl
      have hs₁_pos : s₁.pos = 0 := rfl
      have hx_abs : |x - s₁.pos| = x := by rw [hs₁_pos, sub_zero, abs_of_nonneg hx0]
      let s₂ : CamelState :=
        { s₁ with pos := x, stomach := s₁.stomach - |x - s₁.pos| }
      have hs₂_st : s₂.stomach = r - x := by dsimp [s₂]; rw [hs₁_st, hx_abs]
      let s₃ : CamelState :=
        { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
      have hs₃_pos : s₃.pos = x := rfl
      have hs₃_st : s₃.stomach = r - x := hs₂_st
      have hs₃_stocks : s₃.stocks = stocksOfList (List.replicate u 0) + Finsupp.single x 1 := by
        simp only [s₃, s₂, s₁, s₀, List.replicate_succ, stocksOfList_cons]
        ext y
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        omega
      let s₄ : CamelState :=
        { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
      have hs₄_eq : s₄ = CamelState.mk 0 (r - 2 * x) 0
          (stocksOfList (List.replicate u 0) + Finsupp.single x 1) := by
        ext
        · rfl
        · simp only [s₄, hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hx0]
          ring
        · simp [s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₃_stocks _
      have htr_rec : CamelTrace 1
          (CamelState.mk 0 (r - 2 * x) 0
            (stocksOfList (List.replicate u 0) + Finsupp.single x 1))
          (CamelState.mk 0 0 0 (stocksOfList (x :: L'))) := by
        simpa [stocksOfList_cons] using addStocksTrace (Finsupp.single x 1) tr
      refine ⟨x :: L', by simp [hlen], fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hx0, le_rfl⟩
        · exact hmem a ha',
        by
          rw [remainingFuel_cons, hrem]
          push_cast; ring,
        ⟨.cons (.pickUp s₀ 1 (by simp [s₀]) hs₀_0)
          (.cons (.walk s₁ x hx0 (by rw [hs₁_st, hx_abs]; linarith))
            (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
              (.cons (hs₄_eq ▸ .walk s₃ 0 le_rfl (by
                rw [hs₃_pos, hs₃_st, zero_sub, abs_neg, abs_of_nonneg hx0]; linarith))
                htr_rec)))⟩⟩

/-- Starting at `x` with stomach `x + E`, advance bananas in `L` toward `x` to spend `E` excess
fuel and return to `0` with `stomach = 0`. -/
private lemma pushAndReturnZero (L : List ℝ) (x E : ℝ) (hx0 : 0 ≤ x)
    (hE0 : 0 ≤ E) (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x) (hEL : E ≤ remainingFuel x L) :
    ∃ (L' : List ℝ),
      L'.length = L.length ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      remainingFuel x L' = remainingFuel x L - E ∧
      Nonempty (CamelTrace 1
        { pos := x, stomach := x + E, back := 0, stocks := stocksOfList L }
        { pos := 0, stomach := 0, back := 0, stocks := stocksOfList L' }) := by
  induction L generalizing E with
  | nil =>
    have hE_zero : E = 0 := by simp at hEL; linarith
    let s₀ : CamelState :=
      { pos := x, stomach := x + E, back := 0, stocks := stocksOfList [] }
    have hs_abs : |0 - s₀.pos| = x := by
      simp [s₀, zero_sub, abs_neg, abs_of_nonneg hx0]
    have hfin : { s₀ with pos := 0, stomach := s₀.stomach - |0 - s₀.pos| } =
        CamelState.mk 0 0 0 (stocksOfList []) := by
      ext <;> simp [s₀, hE_zero, abs_of_nonneg hx0]
    refine ⟨[], rfl, fun _ h ↦ by simp at h, by simp [hE_zero],
      ⟨.cons (hfin ▸ .walk s₀ 0 le_rfl (by dsimp [s₀]; rw [hs_abs]; linarith)) (.nil _)⟩⟩
  | cons a L ih =>
    have ha : 0 ≤ a ∧ a ≤ x := hL a (by simp)
    have hL' : ∀ b ∈ L, 0 ≤ b ∧ b ≤ x := fun b hb ↦ hL b (by simp [hb])
    let s₀ : CamelState :=
      { pos := x, stomach := x + E, back := 0, stocks := stocksOfList (a :: L) }
    have hxa : |a - s₀.pos| = x - a := by
      dsimp [s₀]; rw [abs_of_nonpos (by linarith)]; ring
    let s₁ : CamelState := { s₀ with pos := a, stomach := s₀.stomach - |a - s₀.pos| }
    have hs₁_st : s₁.stomach = a + E := by dsimp [s₁, s₀]; rw [hxa]; ring
    have hs₁_a : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, stocksOfList_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_st : s₂.stomach = a + E := hs₁_st
    have hs₂_pos : s₂.pos = a := rfl
    have hs₂_stocks : s₂.stocks = stocksOfList L := by
      simp only [s₂, s₁, s₀, stocksOfList_cons]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      omega
    by_cases hEa : E ≤ 2 * (x - a)
    · let b : ℝ := a + E / 2
      have hb0 : 0 ≤ b := by dsimp [b]; linarith [ha.1]
      have hba : a ≤ b := by dsimp [b]; linarith
      have hbx : b ≤ x := by dsimp [b]; linarith
      have hba_abs : |b - s₂.pos| = E / 2 := by
        rw [hs₂_pos, show b - a = E / 2 by dsimp [b]; ring, abs_of_nonneg (by linarith)]
      let s₃ : CamelState := { s₂ with pos := b, stomach := s₂.stomach - |b - s₂.pos| }
      have hs₃_st : s₃.stomach = b := by
        dsimp [s₃]; rw [hs₂_st, hba_abs]; dsimp [b]; ring
      let s₄ : CamelState :=
        { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
      have hs₄_pos : s₄.pos = b := rfl
      have hs₄_st : s₄.stomach = b := hs₃_st
      have hs₄_stocks : s₄.stocks = stocksOfList (b :: L) := by
        simp only [s₄, s₃, hs₂_stocks, stocksOfList_cons]
      let s₅ : CamelState := { s₄ with pos := 0, stomach := s₄.stomach - |0 - s₄.pos| }
      have hfin : s₅ = CamelState.mk 0 0 0 (stocksOfList (b :: L)) := by
        ext
        · rfl
        · simp only [s₅, hs₄_pos, hs₄_st, zero_sub, abs_neg, abs_of_nonneg hb0, sub_self]
        · simp [s₅, s₄, s₃, s₂, s₁, s₀]
        · exact DFunLike.congr_fun hs₄_stocks _
      refine ⟨b :: L, by simp, fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hb0, hbx⟩
        · exact hL' c hc',
        by rw [remainingFuel_cons, remainingFuel_cons]; dsimp [b]; ring,
        ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.1]))
          (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_a)
            (.cons (.walk s₂ b hb0 (by rw [hs₂_st, hba_abs]; linarith [ha.1]))
              (.cons (.drop s₃ 1 (by simp [s₃, s₂, s₁, s₀]))
                (.cons (hfin ▸ .walk s₄ 0 le_rfl (by
                  rw [hs₄_pos, hs₄_st, zero_sub, abs_neg, abs_of_nonneg hb0]))
                  (.nil _)))))⟩⟩
    · have hEa_lt : 2 * (x - a) < E := lt_of_not_ge hEa
      have hE'_0 : 0 ≤ E - 2 * (x - a) := by linarith
      have hE'_L : E - 2 * (x - a) ≤ remainingFuel x L := by
        rw [remainingFuel_cons] at hEL; linarith
      rcases ih (E - 2 * (x - a)) hE'_0 hL' hE'_L with ⟨L', hlen, hmem, hrem, ⟨tr⟩⟩
      have hax_abs : |x - s₂.pos| = x - a := by
        rw [hs₂_pos, abs_of_nonneg (by linarith [ha.2])]
      let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
      have hs₃_st : s₃.stomach = x + (E - 2 * (x - a)) := by
        dsimp [s₃]; rw [hs₂_st, hax_abs]; ring
      let s₄ : CamelState :=
        { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
      have hs₄_eq : s₄ = CamelState.mk x (x + (E - 2 * (x - a))) 0
          (stocksOfList L + Finsupp.single x 1) := by
        ext
        · rfl
        · exact hs₃_st
        · simp [s₄, s₃, s₂, s₁, s₀]
        · simp only [s₄, s₃, hs₂_stocks]
      have htr_rec : CamelTrace 1
          (CamelState.mk x (x + (E - 2 * (x - a))) 0 (stocksOfList L + Finsupp.single x 1))
          (CamelState.mk 0 0 0 (stocksOfList (x :: L'))) := by
        simpa [stocksOfList_cons] using addStocksTrace (Finsupp.single x 1) tr
      refine ⟨x :: L', by simp [hlen], fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hx0, le_rfl⟩
        · exact hmem c hc',
        by rw [remainingFuel_cons, remainingFuel_cons, hrem]; ring,
        ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.1]))
          (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_a)
            (.cons (.walk s₂ x hx0 (by rw [hs₂_st, hax_abs]; linarith [ha.1]))
              (.cons (hs₄_eq ▸ .drop s₃ 1 (by simp [s₃, s₂, s₁, s₀])) htr_rec)))⟩⟩

/-- Starting at `x` with stomach `1 + remainingFuel x L`, finish carrying all bananas in `L` to
`x`, ending at `x` with `stomach = 1`. -/
private lemma pushAllToXStay (L : List ℝ) (x : ℝ) (hx0 : 0 ≤ x)
    (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x) :
    Nonempty (CamelTrace 1
      { pos := x, stomach := 1 + remainingFuel x L, back := 0, stocks := stocksOfList L }
      { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x L.length }) := by
  induction L with
  | nil =>
    simp only [remainingFuel_nil, add_zero, stocksOfList_nil, List.length_nil, Finsupp.single_zero]
    exact ⟨.nil _⟩
  | cons a L ih =>
    have ha : 0 ≤ a ∧ a ≤ x := hL a (by simp)
    have hL' : ∀ b ∈ L, 0 ≤ b ∧ b ≤ x := fun b hb ↦ hL b (by simp [hb])
    have hrem0 : 0 ≤ remainingFuel x L := remainingFuel_nonneg L (fun b hb ↦ (hL' b hb).2)
    rcases ih hL' with ⟨tr⟩
    let s₀ : CamelState :=
      { pos := x, stomach := 1 + remainingFuel x (a :: L), back := 0,
        stocks := stocksOfList (a :: L) }
    have hxa : |a - s₀.pos| = x - a := by
      dsimp [s₀]; rw [abs_of_nonpos (by linarith)]; ring
    let s₁ : CamelState := { s₀ with pos := a, stomach := s₀.stomach - |a - s₀.pos| }
    have hs₁_st : s₁.stomach = 1 + (x - a) + remainingFuel x L := by
      dsimp [s₁, s₀]; rw [hxa]; ring
    have hs₁_a : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, stocksOfList_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_st : s₂.stomach = 1 + (x - a) + remainingFuel x L := hs₁_st
    have hax : |x - s₂.pos| = x - a := by
      dsimp [s₂, s₁]; rw [abs_of_nonneg (by linarith)]
    let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
    have hs₃_st : s₃.stomach = 1 + remainingFuel x L := by
      dsimp [s₃]; rw [hs₂_st, hax]; ring
    let s₄ : CamelState :=
      { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
    have hs₄_stocks : s₄.stocks = stocksOfList L + Finsupp.single x 1 := by
      simp only [s₄, s₃, s₂, s₁, s₀, stocksOfList_cons]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      omega
    have hs₄_eq : s₄ = CamelState.mk x (1 + remainingFuel x L) 0
        (stocksOfList L + Finsupp.single x 1) := by
      ext
      · rfl
      · exact hs₃_st
      · simp [s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₄_stocks _
    have htr_add : CamelTrace 1
        (CamelState.mk x (1 + remainingFuel x L) 0 (stocksOfList L + Finsupp.single x 1))
        (CamelState.mk x 1 0 (Finsupp.single x (a :: L).length)) := by
      have hlen :
          Finsupp.single x (a :: L).length = Finsupp.single x L.length + Finsupp.single x 1 := by
        rw [List.length_cons, ← Finsupp.single_add]
      simpa [hlen] using addStocksTrace (Finsupp.single x 1) tr
    exact ⟨.cons (.walk s₀ a ha.1 (by dsimp [s₀]; rw [hxa]; linarith [ha.2]))
      (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_a)
        (.cons (.walk s₂ x hx0 (by rw [hs₂_st, hax]; linarith [ha.2]))
          (.cons (hs₄_eq ▸ .drop s₃ 1 (by simp [s₃, s₂, s₁, s₀])) htr_add)))⟩

/-- Execute `k` full pair-transport round trips from `0` to `x` and back, depositing `k` bananas at
`x` and using the excess `2 * k * (1 - x)` miles to advance bananas in `L`. -/
private lemma pairReturnLoop (k : ℕ) (L : List ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ x)
    (hkL : 2 * (k : ℝ) * (1 - x) ≤ remainingFuel x L) :
    ∃ (L' : List ℝ),
      L'.length = L.length ∧ (∀ a ∈ L', 0 ≤ a ∧ a ≤ x) ∧
      remainingFuel x L' = remainingFuel x L - 2 * (k : ℝ) * (1 - x) ∧
      Nonempty (CamelTrace 1
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single 0 (3 * k) + stocksOfList L }
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single x k + stocksOfList L' }) := by
  induction k generalizing L with
  | zero =>
    refine ⟨L, rfl, hL, by simp, ⟨by simpa using .nil _⟩⟩
  | succ k ih =>
    let s₀ : CamelState :=
      { pos := 0, stomach := 0, back := 0,
        stocks := Finsupp.single 0 (3 * (k + 1)) + stocksOfList L }
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach ≤ 1 := by simp [s₁, s₀]
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_0 : 1 ≤ s₂.stocks s₂.pos := by
      simp only [s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    let s₃ : CamelState :=
      { s₂ with back := s₂.back + 1, stocks := s₂.stocks - Finsupp.single s₂.pos 1 }
    have hs₃_st : s₃.stomach = 2 := by simp [s₃, s₂, s₁, s₀]; norm_num
    have hs₃_pos : s₃.pos = 0 := rfl
    have hx_abs : |x - s₃.pos| = x := by rw [hs₃_pos, sub_zero, abs_of_nonneg hx0]
    let s₄ : CamelState := { s₃ with pos := x, stomach := s₃.stomach - |x - s₃.pos| }
    have hs₄_st : s₄.stomach = 2 - x := by dsimp [s₄]; rw [hs₃_st, hx_abs]
    let s₅ : CamelState :=
      { s₄ with back := s₄.back - 1, stocks := s₄.stocks + Finsupp.single s₄.pos 1 }
    have hs₅_stocks : s₅.stocks =
        stocksOfList L + (Finsupp.single 0 (3 * k) + Finsupp.single x 1) := by
      simp only [s₅, s₄, s₃, s₂, s₁, s₀]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy0 : y = 0
      · by_cases hx0 : x = 0
        · simp [hy0, hx0]; omega
        · simp [hy0, Ne.symm hx0]; omega
      · by_cases hyx : y = x
        · simp [hy0, ← hyx]
        · simp [hy0, hyx]
    have hE0 : 0 ≤ 2 * (1 - x) := by linarith
    have hEL : 2 * (1 - x) ≤ remainingFuel x L := by
      have h0 : 0 ≤ 2 * (k : ℝ) * (1 - x) := by positivity
      push_cast at hkL; linarith
    rcases pushAndReturnZero L x (2 * (1 - x)) hx0 hE0 hL hEL with
      ⟨L₁, hlen₁, hmem₁, hrem₁, ⟨tr₁⟩⟩
    have hs₅_eq : s₅ = CamelState.mk x (x + 2 * (1 - x)) 0
        (stocksOfList L + (Finsupp.single 0 (3 * k) + Finsupp.single x 1)) := by
      ext
      · rfl
      · dsimp [s₅]; rw [hs₄_st]; ring
      · simp [s₅, s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₅_stocks _
    have htr₁' : CamelTrace 1
        (CamelState.mk x (x + 2 * (1 - x)) 0
          (stocksOfList L + (Finsupp.single 0 (3 * k) + Finsupp.single x 1)))
        (CamelState.mk 0 0 0
          (stocksOfList L₁ + (Finsupp.single 0 (3 * k) + Finsupp.single x 1))) :=
      addStocksTrace (Finsupp.single 0 (3 * k) + Finsupp.single x 1) tr₁
    have hkL₁ : 2 * (k : ℝ) * (1 - x) ≤ remainingFuel x L₁ := by
      rw [hrem₁]; push_cast at hkL; linarith
    rcases ih L₁ hmem₁ hkL₁ with ⟨L₂, hlen₂, hmem₂, hrem₂, ⟨tr₂⟩⟩
    have hmid_stocks :
        stocksOfList L₁ + (Finsupp.single 0 (3 * k) + Finsupp.single x 1) =
        (Finsupp.single 0 (3 * k) + stocksOfList L₁) + Finsupp.single x 1 := by
      ext y; simp [add_comm, add_left_comm]
    have hfin_stocks :
        (Finsupp.single x k + stocksOfList L₂) + Finsupp.single x 1 =
        Finsupp.single x (k + 1) + stocksOfList L₂ := by
      ext y
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hyx : y = x
      · simp [hyx]; omega
      · simp [hyx]
    have htr₂' : CamelTrace 1
        (CamelState.mk 0 0 0 (stocksOfList L₁ + (Finsupp.single 0 (3 * k) + Finsupp.single x 1)))
        (CamelState.mk 0 0 0 (Finsupp.single x (k + 1) + stocksOfList L₂)) := by
      have htr := addStocksTrace (Finsupp.single x 1) tr₂
      rw [← hmid_stocks] at htr
      simpa [hfin_stocks] using htr
    refine ⟨L₂, hlen₂.trans hlen₁, hmem₂, by rw [hrem₂, hrem₁]; push_cast; ring,
      ⟨.cons (.eatFromStock s₀ (by simp [s₀]) hs₀_0)
        (.cons (.eatFromStock s₁ hs₁_st hs₁_0)
          (.cons (.pickUp s₂ 1 (by simp [s₂, s₁, s₀]) hs₂_0)
            (.cons (.walk s₃ x hx0 (by rw [hs₃_st, hx_abs]; linarith))
              (.cons (hs₅_eq ▸ .drop s₄ 1 (by simp [s₄, s₃, s₂, s₁, s₀]))
                (htr₁'.append htr₂')))))⟩⟩

/-- Preparatory transport for `B = 1` (Lemma 3.1): starting from `initialState N` with
`(n : ℝ) + 1 ≤ N ≤ 3 * n` (`1 ≤ n`), the camel can reach position `x = (N - n - 1) / (2 * n - 1)`
with `stomach = 1`, `back = 0`, and `n` bananas stocked at `x`. -/
lemma b1_prep_to_pos {n : ℕ} (hn : 1 ≤ n) {N : ℝ}
    (hN1 : (n : ℝ) + 1 ≤ N) (hN2 : N ≤ 3 * (n : ℝ)) :
    let x : ℝ := (N - (n : ℝ) - 1) / (2 * (n : ℝ) - 1)
    Nonempty (CamelTrace 1 (initialState N)
      { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x n }) := by
  intro x
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (le_of_lt hden_pos)
  have hx1 : x ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hx_mul : (2 * (n : ℝ) - 1) * x + 1 = N - (n : ℝ) := by
    dsimp [x]; field_simp [ne_of_gt hden_pos]; ring
  have hfl_ge : n + 1 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN_fl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hN_lt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  let f₀ : ℝ := N - (⌊N⌋₊ : ℝ)
  have hf₀_0 : 0 ≤ f₀ := sub_nonneg.mpr hN_fl
  have hf₀_lt : f₀ < 1 := by dsimp [f₀]; linarith
  let m : ℕ := ⌊N⌋₊ - n
  have hm_ge : 1 ≤ m := by omega
  have hfl_eq : ⌊N⌋₊ = m + n := by omega
  let q : ℕ := m / 2
  let p : ℕ := m % 2
  have hm_div : m = 2 * q + p := (Nat.div_add_mod m 2).symm
  have hp_lt : p < 2 := Nat.mod_lt m (by omega)
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have hm1 : m = 1 := by omega
    have hfl_n1 : ⌊N⌋₊ = n + 1 := by omega
    have hf₀_eq : f₀ = (2 * (n : ℝ) - 1) * x := by
      dsimp [f₀]; rw [hfl_n1]; push_cast; linarith
    let s₀ : CamelState := initialState N
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
      simp [s₀, hfl_n1]
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach = 1 + (2 * (n : ℝ) - 1) * x := by
      simp only [s₁, s₀, initialState_stomach]
      change f₀ + 1 = _
      linarith
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, initialState_pos, initialState_stocks, hfl_n1, Finsupp.coe_tsub,
        Pi.sub_apply, Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_st : s₂.stomach = 1 + (2 * (n : ℝ) - 1) * x := hs₁_st
    have hs₂_pos : s₂.pos = 0 := rfl
    have hx_abs : |x - s₂.pos| = x := by rw [hs₂_pos, sub_zero, abs_of_nonneg hx0]
    let s₃ : CamelState := { s₂ with pos := x, stomach := s₂.stomach - |x - s₂.pos| }
    have hs₃_st : s₃.stomach = 1 + remainingFuel x (List.replicate (n - 1) 0) := by
      rw [remainingFuel_replicate_zero, Nat.cast_sub hn, Nat.cast_one]
      dsimp [s₃]; rw [hs₂_st, hx_abs]; ring
    have hs₃_stocks : s₃.stocks = stocksOfList (List.replicate (n - 1) 0) := by
      rw [stocksOfList_replicate]
      simp only [s₃, s₂, s₁, s₀, initialState_pos, initialState_stocks, hfl_n1]
      ext y
      simp only [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hy0 : y = 0 <;> simp [hy0]
    let s₄ : CamelState :=
      { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
    have hs₄_stocks :
        s₄.stocks = stocksOfList (List.replicate (n - 1) 0) + Finsupp.single x 1 := by
      have hs₃_pos : s₃.pos = x := rfl
      change s₃.stocks + Finsupp.single s₃.pos 1 = _
      rw [hs₃_stocks, hs₃_pos]
    have hs₄_eq : s₄ = CamelState.mk x (1 + remainingFuel x (List.replicate (n - 1) 0)) 0
        (stocksOfList (List.replicate (n - 1) 0) + Finsupp.single x 1) := by
      ext
      · rfl
      · exact hs₃_st
      · simp [s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₄_stocks _
    have hmem : ∀ a ∈ List.replicate (n - 1) 0, 0 ≤ a ∧ a ≤ x := by
      intro a ha
      rcases List.mem_replicate.mp ha with ⟨_, rfl⟩
      exact ⟨le_rfl, hx0⟩
    rcases pushAllToXStay (List.replicate (n - 1) 0) x hx0 hmem with ⟨tr_push⟩
    have htr_fin : CamelTrace 1
        (CamelState.mk x (1 + remainingFuel x (List.replicate (n - 1) 0)) 0
          (stocksOfList (List.replicate (n - 1) 0) + Finsupp.single x 1))
        (CamelState.mk x 1 0 (Finsupp.single x n)) := by
      have hn_eq : Finsupp.single x (n - 1) + Finsupp.single x 1 = Finsupp.single x n := by
        rw [← Finsupp.single_add, Nat.sub_add_cancel hn]
      have hlen : (List.replicate (n - 1) (0 : ℝ)).length = n - 1 := List.length_replicate
      have hfin_eq :
          CamelState.mk x 1 0
            (Finsupp.single x (List.replicate (n - 1) (0 : ℝ)).length + Finsupp.single x 1) =
          CamelState.mk x 1 0 (Finsupp.single x n) := by
        rw [hlen, hn_eq]
      exact hfin_eq ▸ addStocksTrace (Finsupp.single x 1) tr_push
    have hst_x : x ≤ s₂.stomach := by
      rw [hs₂_st]
      have h2x : 0 ≤ (2 * (n : ℝ) - 2) * x := mul_nonneg (by linarith) hx0
      linarith
    exact ⟨.cons (.eatFromStock s₀ (by simp only [s₀, initialState_stomach]; linarith) hs₀_0)
      (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_0)
        (.cons (.walk s₂ x hx0 (by rw [hx_abs]; exact hst_x))
          (.cons (hs₄_eq ▸ .drop s₃ 1 (by simp [s₃, s₂, s₁, s₀])) htr_fin)))⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq_pos)
    have hq_le_n : q ≤ n := by
      have h1 : (2 * q : ℝ) ≤ (m : ℝ) + f₀ := by
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
        rw [hm_div]; push_cast; linarith
      have h2 : (m : ℝ) + f₀ = N - (n : ℝ) := by
        dsimp [f₀]; rw [hfl_eq]; push_cast; ring
      have h3 : (2 * q : ℝ) ≤ 2 * (n : ℝ) := by linarith
      exact_mod_cast (by linarith : (q : ℝ) ≤ (n : ℝ))
    let u : ℕ := n - q
    let r : ℝ := (p : ℝ) + f₀
    have hr0 : 0 ≤ r := add_nonneg (Nat.cast_nonneg _) hf₀_0
    have hr2 : r ≤ 2 := by
      have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast (by omega : p ≤ 1)
      dsimp [r]; linarith
    have hN_eq : N - (n : ℝ) = 2 * (q : ℝ) + r := by
      dsimp [r, f₀]; rw [hfl_eq, hm_div]; push_cast; ring
    have hu_eq : (u : ℝ) = (n : ℝ) - (q : ℝ) := by
      simp only [u]; rw [Nat.cast_sub hq_le_n]
    have hru : r ≤ 2 * (u : ℝ) * x := by
      have hdiff : 2 * (u : ℝ) * x - r = (2 * (q : ℝ) - 1) * (1 - x) := by
        rw [hu_eq]; linarith
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
      have hprod : 0 ≤ (2 * (q : ℝ) - 1) * (1 - x) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hfirst : Nonempty (CamelTrace 1 (initialState N)
        (CamelState.mk 0 r 0
          (stocksOfList (List.replicate u 0) + Finsupp.single 0 (3 * (k + 1))))) := by
      have hstk : stocksOfList (List.replicate u 0) + Finsupp.single 0 (3 * (k + 1)) =
          Finsupp.single 0 (2 * q + n) := by
        rw [stocksOfList_replicate, ← Finsupp.single_add]
        congr 1; omega
      rw [hstk]
      have hp01 : p = 0 ∨ p = 1 := by omega
      rcases hp01 with hp_eq | hp_eq
      · have hr_eq : r = f₀ := by dsimp [r]; rw [hp_eq]; simp
        have hfl_eq' : ⌊N⌋₊ = 2 * q + n := by omega
        have hinit : initialState N = CamelState.mk 0 r 0 (Finsupp.single 0 (2 * q + n)) := by
          ext <;> simp [initialState_pos, initialState_stomach, initialState_back,
            initialState_stocks, hr_eq, f₀, hfl_eq']
        exact ⟨hinit ▸ .nil _⟩
      · have hr_eq : r = 1 + f₀ := by dsimp [r]; rw [hp_eq]; norm_num
        have hfl_eq' : ⌊N⌋₊ = 2 * q + n + 1 := by omega
        let s₀ : CamelState := initialState N
        have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀, hfl_eq']
        have hstk_fin : s₀.stocks - Finsupp.single s₀.pos 1 = Finsupp.single 0 (2 * q + n) := by
          simp only [s₀, initialState_pos, initialState_stocks, hfl_eq']
          ext y
          simp only [Finsupp.coe_tsub, Pi.sub_apply]
          by_cases hy0 : y = 0 <;> simp [hy0]
        have hfin :
            { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 } =
            CamelState.mk 0 r 0 (Finsupp.single 0 (2 * q + n)) := by
          ext
          · rfl
          · simp only [s₀, initialState_stomach]; change f₀ + 1 = r; linarith
          · rfl
          · exact DFunLike.congr_fun hstk_fin _
        exact ⟨.cons (hfin ▸ .eatFromStock s₀ (by
          simp only [s₀, initialState_stomach]; change f₀ ≤ 1; linarith) hs₀_0) (.nil _)⟩
    rcases hfirst with ⟨tr₀⟩
    rcases carryFromZeroPhase u x r hx0 hr0 hr2 hru with ⟨L₁, hlen₁, hmem₁, hrem₁, ⟨tr₁⟩⟩
    have htr₁' : CamelTrace 1
        (CamelState.mk 0 r 0
          (stocksOfList (List.replicate u 0) + Finsupp.single 0 (3 * (k + 1))))
        (CamelState.mk 0 0 0 (stocksOfList L₁ + Finsupp.single 0 (3 * (k + 1)))) :=
      addStocksTrace (Finsupp.single 0 (3 * (k + 1))) tr₁
    have hL₁_rem : remainingFuel x L₁ = (2 * (k : ℝ) + 1) * (1 - x) := by
      have hq_eq : (q : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hrem₁, hu_eq, hq_eq]
      rw [hq_eq] at hN_eq
      nlinarith [hx_mul, hN_eq]
    have hkL₁ : 2 * (k : ℝ) * (1 - x) ≤ remainingFuel x L₁ := by
      rw [hL₁_rem]; linarith
    rcases pairReturnLoop k L₁ x hx0 hx1 hmem₁ hkL₁ with ⟨L₂, hlen₂, hmem₂, hrem₂, ⟨tr₂⟩⟩
    have hstk₁ : stocksOfList L₁ + Finsupp.single 0 (3 * (k + 1)) =
        (Finsupp.single 0 (3 * k) + stocksOfList L₁) + Finsupp.single 0 3 := by
      ext y
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hy0 : y = 0
      · simp [hy0]; omega
      · simp [hy0]
    have htr₂' : CamelTrace 1
        (CamelState.mk 0 0 0 (stocksOfList L₁ + Finsupp.single 0 (3 * (k + 1))))
        (CamelState.mk 0 0 0 ((Finsupp.single x k + stocksOfList L₂) + Finsupp.single 0 3)) := by
      rw [hstk₁]
      exact addStocksTrace (Finsupp.single 0 3) tr₂
    let s₀ : CamelState :=
      CamelState.mk 0 0 0 ((Finsupp.single x k + stocksOfList L₂) + Finsupp.single 0 3)
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by
      simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_st : s₁.stomach ≤ 1 := by simp [s₁, s₀]
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    let s₂ : CamelState :=
      { s₁ with stomach := s₁.stomach + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_0 : 1 ≤ s₂.stocks s₂.pos := by
      simp only [s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    let s₃ : CamelState :=
      { s₂ with back := s₂.back + 1, stocks := s₂.stocks - Finsupp.single s₂.pos 1 }
    have hs₃_st : s₃.stomach = 2 := by simp [s₃, s₂, s₁, s₀]; norm_num
    have hs₃_pos : s₃.pos = 0 := rfl
    have hx_abs : |x - s₃.pos| = x := by rw [hs₃_pos, sub_zero, abs_of_nonneg hx0]
    let s₄ : CamelState := { s₃ with pos := x, stomach := s₃.stomach - |x - s₃.pos| }
    have hL₂_rem : remainingFuel x L₂ = 1 - x := by
      rw [hrem₂, hL₁_rem]; ring
    have hs₄_st : s₄.stomach = 1 + remainingFuel x L₂ := by
      dsimp [s₄]; rw [hs₃_st, hx_abs, hL₂_rem]; ring
    let s₅ : CamelState :=
      { s₄ with back := s₄.back - 1, stocks := s₄.stocks + Finsupp.single s₄.pos 1 }
    have hs₅_stocks : s₅.stocks = stocksOfList L₂ + Finsupp.single x (k + 1) := by
      simp only [s₅, s₄, s₃, s₂, s₁, s₀]
      ext y
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy0 : y = 0
      · by_cases hx_0 : x = 0
        · simp [hy0, hx_0]; omega
        · simp [hy0, Ne.symm hx_0]
      · by_cases hyx : y = x
        · simp [hy0, ← hyx]; omega
        · simp [hy0, hyx]
    have hs₅_eq : s₅ = CamelState.mk x (1 + remainingFuel x L₂) 0
        (stocksOfList L₂ + Finsupp.single x (k + 1)) := by
      ext
      · rfl
      · exact hs₄_st
      · simp [s₅, s₄, s₃, s₂, s₁, s₀]
      · exact DFunLike.congr_fun hs₅_stocks _
    rcases pushAllToXStay L₂ x hx0 hmem₂ with ⟨tr₃⟩
    have htr₃' : CamelTrace 1
        (CamelState.mk x (1 + remainingFuel x L₂) 0 (stocksOfList L₂ + Finsupp.single x (k + 1)))
        (CamelState.mk x 1 0 (Finsupp.single x n)) := by
      have hn_eq : Finsupp.single x L₂.length + Finsupp.single x (k + 1) = Finsupp.single x n := by
        rw [← Finsupp.single_add]
        congr 1; omega
      have hfin_eq :
          CamelState.mk x 1 0 (Finsupp.single x L₂.length + Finsupp.single x (k + 1)) =
          CamelState.mk x 1 0 (Finsupp.single x n) := by
        rw [hn_eq]
      exact hfin_eq ▸ addStocksTrace (Finsupp.single x (k + 1)) tr₃
    have tr_last : CamelTrace 1 s₀ (CamelState.mk x 1 0 (Finsupp.single x n)) :=
      .cons (.eatFromStock s₀ (by simp [s₀]) hs₀_0)
        (.cons (.eatFromStock s₁ hs₁_st hs₁_0)
          (.cons (.pickUp s₂ 1 (by simp [s₂, s₁, s₀]) hs₂_0)
            (.cons (.walk s₃ x hx0 (by rw [hs₃_st, hx_abs]; linarith))
              (.cons (hs₅_eq ▸ .drop s₄ 1 (by simp [s₄, s₃, s₂, s₁, s₀])) htr₃'))))
    exact ⟨tr₀.append (htr₁'.append (htr₂'.append tr_last))⟩

/-! ### Splitting zero-stomach traces and truncation at exact position -/

lemma trace_zero_dist_zero_eaten {B : ℕ} {s₁ s₂ : CamelState}
    (hs₁ : s₁.stomach = 0) (t : CamelTrace B s₁ s₂)
    (hwd : t.walkDist = 0) (he : t.eatenCount = 0) :
    s₂.pos = s₁.pos ∧ s₂.stomach = 0 ∧ s₂.allBananas = s₁.allBananas ∧
    t.maxPos = s₁.pos := by
  induction t with
  | nil s => exact ⟨rfl, hs₁, rfl, CamelTrace.maxPos_nil s⟩
  | @cons s₁' _ _ h tr ih =>
    simp only [CamelTrace.walkDist_cons] at hwd
    simp only [CamelTrace.eatenCount_cons, Nat.add_eq_zero_iff] at he
    have hdist0 : h.dist = 0 := by
      have hd1 : 0 ≤ h.dist := by
        cases h <;>
          simp only [CamelStep.dist_drop, CamelStep.dist_pickUp, CamelStep.dist_eatFromBack,
            CamelStep.dist_eatFromStock, CamelStep.dist_walk, le_refl, abs_nonneg]
      linarith [tr.walkDist_nonneg]
    have htr0 : tr.walkDist = 0 := by linarith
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
      rcases ih hs₁ htr0 he.2 with ⟨hp, hst, ha, hmp⟩
      refine ⟨hp, hst, ha.trans hall, ?_⟩
      simp [CamelTrace.maxPos_cons, hmp]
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
      rcases ih hs₁ htr0 he.2 with ⟨hp, hst, ha, hmp⟩
      refine ⟨hp, hst, ha.trans hall, ?_⟩
      simp [CamelTrace.maxPos_cons, hmp]
    | eatFromBack _ _ => simp at he
    | eatFromStock _ _ => simp at he
    | walk x' hx' hd =>
      simp only [CamelStep.dist_walk] at hdist0
      have hx_eq : x' = s₁'.pos := sub_eq_zero.mp (abs_eq_zero.mp hdist0)
      have hs2_st : ({ s₁' with pos := x', stomach := s₁'.stomach - |x' - s₁'.pos| }).stomach =
          0 := by
        dsimp; linarith
      rcases ih hs2_st htr0 he.2 with ⟨hp, hst, ha, hmp⟩
      refine ⟨hp.trans hx_eq, hst, ?_, ?_⟩
      · simpa [CamelState.allBananas_def, hx_eq] using ha
      · simp [CamelTrace.maxPos_cons, hmp, hx_eq]

lemma exists_split_first_eat_zero_stomach {B : ℕ} {s₁ s₂ : CamelState}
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

lemma maxPos_cast_start {B : ℕ} {a b c : CamelState} (h : a = b)
    (t : CamelTrace B a c) : (h ▸ t).maxPos = t.maxPos := by
  subst h; rfl

lemma initialState_nat_stomach (m : ℕ) :
    (initialState (m : ℝ)).stomach = 0 := by
  simp [initialState_stomach]

lemma initialState_nat_allBananas (m : ℕ) :
    (initialState (m : ℝ)).allBananas = Finsupp.single 0 m := by
  simp [CamelState.allBananas_def, initialState_pos, initialState_back, initialState_stocks]

lemma first_eat_from_nat {m : ℕ} {N : ℝ} (hN : N = (m : ℝ))
    {s : CamelState} (t : CamelTrace 1 (initialState N) s) (he : 1 ≤ t.eatenCount) :
    ∃ (sb : CamelState) (tr2 : CamelTrace 1 sb s),
      sb.pos = 0 ∧ sb.stomach = 1 ∧ sb.back ≤ 1 ∧
      sb.allBananas = Finsupp.single 0 (m - 1) ∧
      t.maxPos ≤ max 0 tr2.maxPos := by
  have hst0 : (initialState N).stomach = 0 := hN ▸ initialState_nat_stomach m
  rcases exists_split_first_eat_zero_stomach hst0 t he with
    ⟨sa, sb, tr1, heat, tr2, hsa_pos, _, hsa_all, he1, hsb_pos, hsb_st, hmax⟩
  have h0_init : (initialState N).pos = 0 := initialState_pos N
  have hsa0 : sa.pos = 0 := hsa_pos.trans h0_init
  have hv0 : (initialState N).Valid 1 := initialState_valid 1 (by rw [hN]; positivity)
  have hv_sb : sb.Valid 1 := heat.valid (tr1.valid hv0)
  have hsa_all' : sa.allBananas = Finsupp.single 0 m :=
    hsa_all.trans (hN ▸ initialState_nat_allBananas m)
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

lemma exists_trace_reach_exact {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B)
    {c : ℝ} (hs₁ : s₁.pos ≤ c) (t : CamelTrace B s₁ s₂) (hc : c ≤ t.maxPos) :
    ∃ (sc : CamelState) (t' : CamelTrace B s₁ sc), sc.pos = c ∧ t'.maxPos = c := by
  induction t with
  | nil a =>
    simp only [CamelTrace.maxPos_nil] at hc
    have hac : a.pos = c := le_antisymm hs₁ hc
    exact ⟨a, .nil a, hac, by simp [hac]⟩
  | @cons s₁' s₂' _ h tr ih =>
    rcases eq_or_lt_of_le hs₁ with rfl | hlt
    · exact ⟨s₁', .nil s₁', rfl, rfl⟩
    · rcases le_or_gt c s₂'.pos with hge2 | hlt2
      · cases h with
        | drop _ _ => dsimp at hge2; linarith
        | pickUp _ _ _ => dsimp at hge2; linarith
        | eatFromBack _ _ => dsimp at hge2; linarith
        | eatFromStock _ _ => dsimp at hge2; linarith
        | walk x' hx' hd =>
          dsimp at hge2
          have hc0 : 0 ≤ c := le_trans hv.1 hs₁
          have hc_le : |c - s₁'.pos| ≤ s₁'.stomach := by
            have h1 : c - s₁'.pos ≤ x' - s₁'.pos := by linarith
            rw [abs_of_nonneg (by linarith)]
            exact le_trans h1 (le_trans (le_abs_self _) hd)
          let sc : CamelState := { s₁' with pos := c, stomach := s₁'.stomach - |c - s₁'.pos| }
          refine ⟨sc, .cons (.walk s₁' c hc0 hc_le) (.nil sc), rfl, ?_⟩
          simp only [CamelTrace.maxPos_cons]
          exact max_eq_right hs₁
      · have htr_c : c ≤ tr.maxPos := by
          simp only [CamelTrace.maxPos_cons] at hc
          rcases le_max_iff.mp hc with h1 | h2
          · linarith
          · exact h2
        rcases ih (h.valid hv) (le_of_lt hlt2) htr_c with ⟨sc, t', hsc, hmax⟩
        refine ⟨sc, .cons h t', hsc, ?_⟩
        simp only [CamelTrace.maxPos_cons, hmax]
        exact max_eq_right hs₁

/-! ### Crossing distance and level-counting tools for `B = 1` impossibility -/

lemma CamelTrace.distIn_split_three {B : ℕ} {a m₁ m₂ b : ℝ}
    (ham : a ≤ m₁) (hm : m₁ ≤ m₂) (hmb : m₂ ≤ b) {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.distIn a b = t.distIn a m₁ + t.distIn m₁ m₂ + t.distIn m₂ b := by
  rw [t.distIn_split ham (le_trans hm hmb), t.distIn_split hm hmb]
  ring

lemma CamelTrace.distIn_union_le_walkDist {B : ℕ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    t.distIn a m + t.distIn m b ≤ t.walkDist := by
  rw [← t.distIn_split ham hmb]
  exact t.distIn_le_walkDist (le_trans ham hmb)

lemma CamelTrace.distIn_eq_walkDist_of_bounds {B : ℕ} {a b : ℝ} (_hab : a ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂)
    (hlo : TraceAll (fun s ↦ a ≤ s.pos) t) (hhi : TraceAll (fun s ↦ s.pos ≤ b) t) :
    t.distIn a b = t.walkDist := by
  induction t with
  | nil _ => rfl
  | @cons s₁' s₂' s₃' h tr ih =>
    cases hlo with
    | cons _ h1 hlo_tr =>
      cases hhi with
      | cons _ h2 hhi_tr =>
        have h1' : a ≤ s₂'.pos := hlo_tr.start
        have h2' : s₂'.pos ≤ b := hhi_tr.start
        have hstep : h.distIn a b = h.dist := by
          cases h with
          | walk x' _ _ =>
            change max 0 (min (max s₁'.pos x') b - max (min s₁'.pos x') a) = |x' - s₁'.pos|
            have hmin : a ≤ min s₁'.pos x' := le_min h1 h1'
            have hmax : max s₁'.pos x' ≤ b := max_le h2 h2'
            rw [min_eq_left hmax, max_eq_left hmin]
            rcases le_total s₁'.pos x' with hle | hge
            · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
              exact max_eq_right (sub_nonneg.mpr hle)
            · rw [max_eq_left hge, min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge),
                max_eq_right (sub_nonneg.mpr hge)]
              ring
          | drop _ _ => rfl
          | pickUp _ _ _ => rfl
          | eatFromBack _ _ => rfl
          | eatFromStock _ _ => rfl
        change h.distIn a b + tr.distIn a b = h.dist + tr.walkDist
        rw [hstep, ih hlo_tr hhi_tr]

lemma CamelTrace.traceAll_pos_le_maxPos {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    TraceAll (fun s ↦ s.pos ≤ t.maxPos) t := by
  induction t with
  | nil s => exact .nil s (le_rfl)
  | @cons s₁' s₂' _ h tr ih =>
    simp only [CamelTrace.maxPos_cons]
    refine .cons h (le_max_left _ _) (TraceAll.mono (fun s hs ↦ le_trans hs (le_max_right _ _)) ih)

lemma CamelTrace.traceAll_pos_nonneg {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B)
    (t : CamelTrace B s₁ s₂) :
    TraceAll (fun s ↦ 0 ≤ s.pos) t := by
  induction t with
  | nil s => exact .nil s hv.1
  | cons h tr ih => exact .cons h hv.1 (ih (h.valid hv))

lemma CamelTrace.exists_split_maxPos_distIn {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    ∃ (sm : CamelState) (t₁ : CamelTrace B s₁ sm) (t₂ : CamelTrace B sm s₂),
      sm.pos = t.maxPos ∧ t₁.append t₂ = t := by
  induction t with
  | nil a => exact ⟨a, .nil a, .nil a, rfl, rfl⟩
  | @cons s₁' _ _ h tr ih =>
    rcases ih with ⟨sm, t₁, t₂, hsm, happ⟩
    simp only [CamelTrace.maxPos_cons]
    rcases le_total tr.maxPos s₁'.pos with hle | hge
    · rw [max_eq_left hle]
      exact ⟨s₁', .nil s₁', .cons h tr, rfl, rfl⟩
    · rw [max_eq_right hge]
      refine ⟨sm, .cons h t₁, t₂, hsm, ?_⟩
      simp only [CamelTrace.append_cons, happ]

lemma CamelTrace.distIn_ge_round_trip {B : ℕ} {a b : ℝ} (hab : a ≤ b) {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (ha : s₁.pos ≤ a) (hb : s₂.pos ≤ a) (hmax : b ≤ t.maxPos) :
    2 * (b - a) ≤ t.distIn a b := by
  rcases t.exists_split_maxPos_distIn with ⟨sm, t₁, t₂, hm, happ⟩
  have h1 := t₁.distIn_ge_of_cross_right hab ha (by rw [hm]; exact hmax)
  have h2 := t₂.distIn_ge_of_cross_left hab (by rw [hm]; exact hmax) hb
  have hsum : t.distIn a b = t₁.distIn a b + t₂.distIn a b := by
    rw [← happ, CamelTrace.distIn_append]
  linarith

lemma CamelTrace.distIn_ge_visit_top_to_end {B : ℕ} {a b : ℝ} (hab : a ≤ b)
    {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂)
    (h1 : s₁.pos ≤ a) (h2 : a ≤ s₂.pos) (hs2b : s₂.pos ≤ b) (hmax : b ≤ t.maxPos) :
    2 * (b - a) - (s₂.pos - a) ≤ t.distIn a b := by
  rcases t.exists_split_maxPos_distIn with ⟨sm, t₁, t₂, hm, happ⟩
  have h1' := t₁.distIn_ge_of_cross_right hab h1 (by rw [hm]; exact hmax)
  have h2' := t₂.distIn_ge_of_cross_left hs2b (by rw [hm]; exact hmax) le_rfl
  have hsp : t₂.distIn a b = t₂.distIn a s₂.pos + t₂.distIn s₂.pos b := t₂.distIn_split h2 hs2b
  have hnn : 0 ≤ t₂.distIn a s₂.pos := t₂.distIn_nonneg a s₂.pos
  have hsum : t.distIn a b = t₁.distIn a b + t₂.distIn a b := by
    rw [← happ, CamelTrace.distIn_append]
  linarith

lemma fuelRight_eq_stomach_add_whole {a : ℝ} {s : CamelState} (ha : a ≤ s.pos) :
    fuelRight a s = s.stomach + ((s.back : ℝ) +
      (s.stocks.sum fun x n ↦ if a ≤ x then (n : ℝ) else 0)) := by
  change (if a ≤ s.pos then s.stomach + (s.back : ℝ) else 0) +
      (s.stocks.sum fun x n ↦ if a ≤ x then (n : ℝ) else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
  ring

end Papers.arxiv_2404_02828
