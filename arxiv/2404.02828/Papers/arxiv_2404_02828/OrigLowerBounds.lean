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
# Section 3: Lower Bounds for the Original Camel-Banana Problem (Lemma 3.7 and Theorem 3.8)

This module formalizes the constructive lower-bound reductions and the exact optimal formula for
David Klarner's original camel-banana problem ($B_{\mathrm{orig}} = 1$, stomach capacity $1$) from
Section 3 of Michiel de Bondt, *"A camel with a less strict diet"*, `arXiv:2404.02828v1`:

* **Lemma 3.7** (`orig_two_banana_reduction`, `orig_three_banana_reduction`,
  `orig_half_mile_reduction`): the three inductive transport reductions for the original camel.
* **Theorem 3.8** (`orig_one_way_lower_bound_pow_two`, `orig_one_way_exact_pow_two`): with
  $2^k + f$ bananas ($k \ge 1$, $0 \le f \le 2$), the original camel can penetrate exactly
  $\frac{1}{2} k + 1\frac{5}{6} + \frac{f - 1}{3 \cdot 2^{k - 1}}$ miles into the desert.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Reachability and trace-transformation helpers for `OrigCamelState` -/

/-- Reachability from an arbitrary starting state in the original camel-banana problem. -/
@[expose] def OrigCanReachFrom (s₀ : OrigCamelState) (c : ℝ) : Prop :=
  ∃ (s : OrigCamelState) (t : OrigCamelTrace s₀ s), c ≤ t.maxPos

@[simp]
lemma origCanReachFrom_iff (s₀ : OrigCamelState) (c : ℝ) :
    OrigCanReachFrom s₀ c ↔ ∃ (s : OrigCamelState) (t : OrigCamelTrace s₀ s), c ≤ t.maxPos :=
  Iff.rfl

private lemma origCanReachFrom_append {s₀ s₁ : OrigCamelState} {c : ℝ}
    (t : OrigCamelTrace s₀ s₁) (hc : OrigCanReachFrom s₁ c) :
    OrigCanReachFrom s₀ c := by
  rcases hc with ⟨s₂, t₂, ht₂⟩
  refine ⟨s₂, t.append t₂, ?_⟩
  rw [OrigCamelTrace.maxPos_append]
  exact le_trans ht₂ (le_max_right _ _)

private lemma origCanReach_of_trace {N c : ℝ} {s₁ : OrigCamelState}
    (t : OrigCamelTrace (origInitialState N) s₁) (hc : OrigCanReachFrom s₁ c) :
    OrigCanReach N c := by
  rcases origCanReachFrom_append t hc with ⟨s₂, t₂, ht₂⟩
  exact ⟨s₂, t₂, ht₂⟩

private noncomputable def origAddStocksTrace (extra : ℝ →₀ ℕ) {s₁ s₂ : OrigCamelState}
    (t : OrigCamelTrace s₁ s₂) :
    OrigCamelTrace { s₁ with stocks := s₁.stocks + extra }
      { s₂ with stocks := s₂.stocks + extra } :=
  match t with
  | .nil s => .nil { s with stocks := s.stocks + extra }
  | .cons h tr => by
    have ih := origAddStocksTrace extra tr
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

private lemma origMapDomain_sub_single {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ)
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

private noncomputable def origShiftState (x₀ : ℝ) (s : OrigCamelState) : OrigCamelState where
  pos := s.pos + x₀
  stomach := s.stomach
  back := s.back
  stocks := s.stocks.mapDomain (· + x₀)

private noncomputable def origShiftStep {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : OrigCamelState}
    (h : OrigCamelStep s₁ s₂) :
    OrigCamelStep (origShiftState x₀ s₁) (origShiftState x₀ s₂) := by
  cases h with
  | drop k hk =>
    have hk' : k ≤ (origShiftState x₀ s₁).back := by simpa [origShiftState] using hk
    have hfin :
        { origShiftState x₀ s₁ with
          back := (origShiftState x₀ s₁).back - k,
          stocks := (origShiftState x₀ s₁).stocks +
            Finsupp.single (origShiftState x₀ s₁).pos k } =
        origShiftState x₀
          { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
      ext <;> simp [origShiftState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    exact hfin ▸ .drop (origShiftState x₀ s₁) k hk'
  | pickUp k hk hs =>
    have hk' : (origShiftState x₀ s₁).back + k ≤ 1 := by simpa [origShiftState] using hk
    let hpair := origMapDomain_sub_single (g := (· + x₀)) s₁.stocks s₁.pos k hs
    have hfin :
        { origShiftState x₀ s₁ with
          back := (origShiftState x₀ s₁).back + k,
          stocks := (origShiftState x₀ s₁).stocks -
            Finsupp.single (origShiftState x₀ s₁).pos k } =
        origShiftState x₀
          { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
      ext <;> simp [origShiftState, hpair.2]
    exact hfin ▸ .pickUp (origShiftState x₀ s₁) k hk' hpair.1
  | eatFromBack hst hb =>
    have hst' : (origShiftState x₀ s₁).stomach = 0 := by simpa [origShiftState] using hst
    have hb' : 1 ≤ (origShiftState x₀ s₁).back := by simpa [origShiftState] using hb
    have hfin :
        { origShiftState x₀ s₁ with
          back := (origShiftState x₀ s₁).back - 1,
          stomach := (origShiftState x₀ s₁).stomach + 1 } =
        origShiftState x₀ { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [origShiftState]
    exact hfin ▸ .eatFromBack (origShiftState x₀ s₁) hst' hb'
  | eatFromStock hst hs =>
    have hst' : (origShiftState x₀ s₁).stomach = 0 := by simpa [origShiftState] using hst
    let hpair := origMapDomain_sub_single (g := (· + x₀)) s₁.stocks s₁.pos 1 hs
    have hfin :
        { origShiftState x₀ s₁ with
          stocks := (origShiftState x₀ s₁).stocks -
            Finsupp.single (origShiftState x₀ s₁).pos 1,
          stomach := (origShiftState x₀ s₁).stomach + 1 } =
        origShiftState x₀
          { s₁ with stocks := s₁.stocks - Finsupp.single s₁.pos 1, stomach := s₁.stomach + 1 } := by
      ext <;> simp [origShiftState, hpair.2]
    exact hfin ▸ .eatFromStock (origShiftState x₀ s₁) hst' hpair.1
  | walk x' hx' hd =>
    have hx'_sh : 0 ≤ x' + x₀ := add_nonneg hx' hx₀
    have hd_sh : |(x' + x₀) - (origShiftState x₀ s₁).pos| ≤ (origShiftState x₀ s₁).stomach := by
      simpa [origShiftState] using hd
    have hfin :
        { origShiftState x₀ s₁ with
          pos := x' + x₀,
          stomach := (origShiftState x₀ s₁).stomach -
            |(x' + x₀) - (origShiftState x₀ s₁).pos| } =
        origShiftState x₀ { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
      ext <;> simp [origShiftState]
    exact hfin ▸ .walk (origShiftState x₀ s₁) (x' + x₀) hx'_sh hd_sh

private noncomputable def origShiftTrace {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : OrigCamelState}
    (t : OrigCamelTrace s₁ s₂) :
    OrigCamelTrace (origShiftState x₀ s₁) (origShiftState x₀ s₂) :=
  match t with
  | .nil s => .nil (origShiftState x₀ s)
  | .cons h tr => .cons (origShiftStep hx₀ h) (origShiftTrace hx₀ tr)

private lemma origShiftTrace_maxPos {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {s₁ s₂ : OrigCamelState}
    (t : OrigCamelTrace s₁ s₂) :
    (origShiftTrace hx₀ t).maxPos = t.maxPos + x₀ := by
  induction t with
  | nil _ => simp [origShiftTrace, origShiftState]
  | cons _ tr ih =>
    rw [origShiftTrace.eq_2, OrigCamelTrace.maxPos_cons, ih, origShiftState, max_add_add_right,
      OrigCamelTrace.maxPos_cons]

private lemma origCanReachFrom_shift {x₀ c : ℝ} (hx₀ : 0 ≤ x₀) {s₀ : OrigCamelState}
    (h : OrigCanReachFrom s₀ c) :
    OrigCanReachFrom (origShiftState x₀ s₀) (c + x₀) := by
  rcases h with ⟨s₁, t, ht⟩
  exact ⟨origShiftState x₀ s₁, origShiftTrace hx₀ t, by rw [origShiftTrace_maxPos]; linarith⟩

/-! ### Lemma 3.7: Original camel lower-bound reductions -/

/-- Lemma 3.7 (i) (`main.tex`, Section 3): if $y \le z \le y + f$ with $0 \le y$ and $0 \le f$,
then starting at $y$ with $f$ fuel in stomach, $1$ banana at $y$, and $1$ banana at $z$, the
original camel can reach $\frac{1}{3}y + \frac{2}{3}z + 2 + \frac{1}{3}f$. -/
theorem orig_two_banana_reduction {y z f : ℝ} (hy0 : 0 ≤ y) (hf0 : 0 ≤ f)
    (hyz : y ≤ z) (hzy : z ≤ y + f) :
    OrigCanReachFrom
      { pos := y, stomach := f, back := 0,
        stocks := Finsupp.single y 1 + Finsupp.single z 1 }
      (y / 3 + 2 * z / 3 + 2 + f / 3) := by
  let w : ℝ := y / 3 + 2 * z / 3 + f / 3
  have hyw : y ≤ w := by dsimp [w]; linarith
  have hzw : z ≤ w := by dsimp [w]; linarith
  have hw0 : 0 ≤ w := le_trans hy0 hyw
  have hz0 : 0 ≤ z := le_trans hy0 hyz
  have hwy : |w - y| = w - y := abs_of_nonneg (sub_nonneg.mpr hyw)
  have hzw_abs : |z - w| = w - z := by rw [abs_of_nonpos (sub_nonpos.mpr hzw)]; ring
  have hwz : |w - z| = w - z := abs_of_nonneg (sub_nonneg.mpr hzw)
  let s₀ : OrigCamelState :=
    { pos := y, stomach := f, back := 0, stocks := Finsupp.single y 1 + Finsupp.single z 1 }
  have hs₀_1 : 1 ≤ s₀.stocks s₀.pos := by
    simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  let s₁ : OrigCamelState :=
    { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  let s₂ : OrigCamelState :=
    { s₁ with pos := w, stomach := s₁.stomach - |w - s₁.pos| }
  have hs₂_st : s₂.stomach = f - (w - y) := by dsimp [s₂, s₁, s₀]; rw [hwy]
  let s₃ : OrigCamelState :=
    { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
  let s₄ : OrigCamelState :=
    { s₃ with pos := z, stomach := s₃.stomach - |z - s₃.pos| }
  have hs₄_st : s₄.stomach = f - (w - y) - (w - z) := by
    dsimp [s₄, s₃]; rw [hs₂_st, show s₃.pos = w from rfl, hzw_abs]
  have hs₄_1 : 1 ≤ s₄.stocks s₄.pos := by
    dsimp [s₄, s₃, s₂, s₁, s₀]
    simp only [Finsupp.single_eq_same]
    omega
  let s₅ : OrigCamelState :=
    { s₄ with back := s₄.back + 1, stocks := s₄.stocks - Finsupp.single s₄.pos 1 }
  let s₆ : OrigCamelState :=
    { s₅ with pos := w, stomach := s₅.stomach - |w - s₅.pos| }
  have hs₆_st : s₆.stomach = 0 := by
    dsimp [s₆, s₅]; rw [hs₄_st, show s₅.pos = z from rfl, hwz]; dsimp [w]; ring
  have hs₆_1 : 1 ≤ s₆.stocks s₆.pos := by
    dsimp [s₆, s₅, s₄, s₃, s₂, s₁, s₀]
    simp only [Finsupp.single_apply]
    by_cases h1 : y = w <;> by_cases h2 : z = w <;> simp [h1, h2]
  let s₇ : OrigCamelState :=
    { s₆ with stocks := s₆.stocks - Finsupp.single s₆.pos 1, stomach := s₆.stomach + 1 }
  let s₈ : OrigCamelState :=
    { s₇ with pos := w + 1, stomach := s₇.stomach - |(w + 1) - s₇.pos| }
  have hs₈_st : s₈.stomach = 0 := by
    dsimp [s₈, s₇]; rw [hs₆_st, show s₇.pos = w from rfl]; simp
  let s₉ : OrigCamelState :=
    { s₈ with back := s₈.back - 1, stomach := s₈.stomach + 1 }
  let s₁₀ : OrigCamelState :=
    { s₉ with pos := w + 2, stomach := s₉.stomach - |(w + 2) - s₉.pos| }
  let t : OrigCamelTrace s₀ s₁₀ :=
    .cons (.pickUp s₀ 1 (by simp [s₀]) hs₀_1)
      (.cons (.walk s₁ w hw0 (by dsimp [s₁, s₀]; rw [hwy]; dsimp [w]; linarith))
        (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
          (.cons (.walk s₃ z hz0 (by
            dsimp [s₃]; rw [hs₂_st, show s₃.pos = w from rfl, hzw_abs]; dsimp [w]; linarith))
            (.cons (.pickUp s₄ 1 (by simp [s₄, s₃, s₂, s₁, s₀]) hs₄_1)
              (.cons (.walk s₅ w hw0 (by
                dsimp [s₅]; rw [hs₄_st, show s₅.pos = z from rfl, hwz]; dsimp [w]; linarith))
                (.cons (.eatFromStock s₆ hs₆_st hs₆_1)
                  (.cons (.walk s₇ (w + 1) (by linarith) (by
                    dsimp [s₇]; rw [hs₆_st, show s₇.pos = w from rfl]; simp))
                    (.cons (.eatFromBack s₈ hs₈_st (by simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                      (.cons (.walk s₉ (w + 2) (by linarith) (by
                        dsimp [s₉]; rw [hs₈_st, show s₉.pos = w + 1 from rfl]; simp; norm_num))
                        (.nil s₁₀))))))))))
  refine ⟨s₁₀, t, ?_⟩
  have hpos : s₁₀.pos = y / 3 + 2 * z / 3 + 2 + f / 3 := by dsimp [s₁₀, s₉, s₈, s₇, s₆, w]; ring
  rw [← hpos]
  exact t.right_le_maxPos

/-- Lemma 3.7 (ii) (`main.tex`, Section 3): if $x \le y \le x + f$ with $0 \le x$ and
$0 \le f \le 1$, then starting at $x$ with $f$ fuel in stomach, $1$ banana at $x$, and $2$
bananas at $y$, the original camel can reach $\frac{1}{3}x + \frac{2}{3}y + \frac{7}{3} +
\frac{1}{3}f$. -/
theorem orig_three_banana_reduction {x y f : ℝ} (hx0 : 0 ≤ x) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hxy : x ≤ y) (hyx : y ≤ x + f) :
    OrigCanReachFrom
      { pos := x, stomach := f, back := 0,
        stocks := Finsupp.single x 1 + Finsupp.single y 2 }
      (x / 3 + 2 * y / 3 + 7 / 3 + f / 3) := by
  let z : ℝ := x / 2 + y / 2 + f / 2
  have hxz : x ≤ z := by dsimp [z]; linarith
  have hyz : y ≤ z := by dsimp [z]; linarith
  have hz0 : 0 ≤ z := le_trans hx0 hxz
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hzx_abs : |z - x| = z - x := abs_of_nonneg (sub_nonneg.mpr hxz)
  have hyz_abs : |y - z| = z - y := by rw [abs_of_nonpos (sub_nonpos.mpr hyz)]; ring
  let s₀ : OrigCamelState :=
    { pos := x, stomach := f, back := 0, stocks := Finsupp.single x 1 + Finsupp.single y 2 }
  have hs₀_1 : 1 ≤ s₀.stocks s₀.pos := by
    simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  let s₁ : OrigCamelState :=
    { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  let s₂ : OrigCamelState :=
    { s₁ with pos := z, stomach := s₁.stomach - |z - s₁.pos| }
  have hs₂_st : s₂.stomach = f - (z - x) := by dsimp [s₂, s₁, s₀]; rw [hzx_abs]
  let s₃ : OrigCamelState :=
    { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
  let s₄ : OrigCamelState :=
    { s₃ with pos := y, stomach := s₃.stomach - |y - s₃.pos| }
  have hs₄_st : s₄.stomach = 0 := by
    dsimp [s₄, s₃]; rw [hs₂_st, show s₃.pos = z from rfl, hyz_abs]; dsimp [z]; ring
  have hs₄_1 : 1 ≤ s₄.stocks s₄.pos := by
    dsimp [s₄, s₃, s₂, s₁, s₀]
    simp only [Finsupp.single_apply]
    by_cases h1 : x = y <;> by_cases h2 : z = y <;> simp [h1, h2]
  let s₅ : OrigCamelState :=
    { s₄ with stocks := s₄.stocks - Finsupp.single s₄.pos 1, stomach := s₄.stomach + 1 }
  let s_goal : OrigCamelState :=
    { pos := y, stomach := 1, back := 0, stocks := Finsupp.single y 1 + Finsupp.single z 1 }
  have hs₅_eq : s₅ = s_goal := by
    ext u
    · rfl
    · simp only [s₅, hs₄_st, zero_add, s_goal]
    · simp [s₅, s₄, s₃, s₂, s₁, s₀, s_goal]
    · simp only [s₅, s₄, s₃, s₂, s₁, s₀, s_goal, Finsupp.coe_add, Finsupp.coe_tsub,
        Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      by_cases hx : x = u <;> by_cases hy : y = u <;> by_cases hz : z = u <;>
        simp [hx, hy, hz]
  let t : OrigCamelTrace s₀ s_goal :=
    .cons (.pickUp s₀ 1 (by simp [s₀]) hs₀_1)
      (.cons (.walk s₁ z hz0 (by dsimp [s₁, s₀]; rw [hzx_abs]; dsimp [z]; linarith))
        (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
          (.cons (.walk s₃ y hy0 (by
            dsimp [s₃]; rw [hs₂_st, show s₃.pos = z from rfl, hyz_abs]; dsimp [z]; linarith))
            (.cons (hs₅_eq ▸ .eatFromStock s₄ hs₄_st hs₄_1) (.nil s_goal)))))
  have hreach := orig_two_banana_reduction hy0 zero_le_one hyz (by dsimp [z]; linarith [hf1])
  have hcalc : y / 3 + 2 * z / 3 + 2 + 1 / 3 = x / 3 + 2 * y / 3 + 7 / 3 + f / 3 := by
    dsimp [z]; ring
  rw [← hcalc]
  exact origCanReachFrom_append t hreach

private noncomputable def origShuttleOne (x : ℝ) (hx0 : 0 ≤ x) :
    OrigCamelTrace
      { pos := x, stomach := 0, back := 0, stocks := Finsupp.single x 2 }
      { pos := x, stomach := 0, back := 0, stocks := Finsupp.single (x + 1 / 2) 1 } :=
  let s₀ : OrigCamelState := { pos := x, stomach := 0, back := 0, stocks := Finsupp.single x 2 }
  let s₁ : OrigCamelState :=
    { s₀ with stocks := s₀.stocks - Finsupp.single s₀.pos 1, stomach := s₀.stomach + 1 }
  have hs₁_1 : 1 ≤ s₁.stocks s₁.pos := by simp [s₁, s₀]
  let s₂ : OrigCamelState :=
    { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
  have hhalf : |(x + 1 / 2) - x| = 1 / 2 := by
    rw [show (x + 1 / 2) - x = 1 / 2 by ring, abs_of_pos (by norm_num)]
  let s₃ : OrigCamelState :=
    { s₂ with pos := x + 1 / 2, stomach := s₂.stomach - |(x + 1 / 2) - s₂.pos| }
  have hs₃_st : s₃.stomach = 1 / 2 := by
    dsimp [s₃, s₂, s₁, s₀]; rw [hhalf]; norm_num
  let s₄ : OrigCamelState :=
    { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
  have hback_abs : |x - (x + 1 / 2)| = 1 / 2 := by
    rw [show x - (x + 1 / 2) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
  let s₅ : OrigCamelState :=
    { s₄ with pos := x, stomach := s₄.stomach - |x - s₄.pos| }
  let s_end : OrigCamelState :=
    { pos := x, stomach := 0, back := 0, stocks := Finsupp.single (x + 1 / 2) 1 }
  have hs₅_eq : s₅ = s_end := by
    ext u
    · rfl
    · simp only [s₅, s₄, hs₃_st, s_end]; rw [show s₃.pos = x + 1 / 2 from rfl, hback_abs]; ring
    · simp [s₅, s₄, s₃, s₂, s₁, s₀, s_end]
    · simp only [s₅, s₄, s₃, s₂, s₁, s₀, s_end, Finsupp.coe_add, Finsupp.coe_tsub,
        Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      by_cases h1 : x = u <;> simp [h1]
  .cons (.eatFromStock s₀ rfl (by simp [s₀]))
    (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_1)
      (.cons (.walk s₂ (x + 1 / 2) (by linarith) (by dsimp [s₂, s₁, s₀]; rw [hhalf]; norm_num))
        (.cons (.drop s₃ 1 (by simp [s₃, s₂, s₁, s₀]))
          (.cons (hs₅_eq ▸ .walk s₄ x hx0 (by
            dsimp [s₄]; rw [hs₃_st, show s₃.pos = x + 1 / 2 from rfl, hback_abs]))
            (.nil s_end)))))

private lemma origShuttleHalf (x : ℝ) (hx0 : 0 ≤ x) (m : ℕ) :
    Nonempty (OrigCamelTrace
      { pos := x, stomach := 0, back := 0, stocks := Finsupp.single x (2 * m) }
      { pos := x, stomach := 0, back := 0, stocks := Finsupp.single (x + 1 / 2) m }) := by
  induction m with
  | zero => exact ⟨by simp only [mul_zero, Finsupp.single_zero]; exact .nil _⟩
  | succ m ih =>
    rcases ih with ⟨tr⟩
    have h1 := origAddStocksTrace (Finsupp.single x (2 * m)) (origShuttleOne x hx0)
    have h2 := origAddStocksTrace (Finsupp.single (x + 1 / 2) 1) tr
    have hst1 : Finsupp.single x 2 + Finsupp.single x (2 * m) = Finsupp.single x (2 * (m + 1)) := by
      rw [← Finsupp.single_add]; congr 1; omega
    have hst2 : Finsupp.single (x + 1 / 2) 1 + Finsupp.single x (2 * m) =
        Finsupp.single x (2 * m) + Finsupp.single (x + 1 / 2) 1 := add_comm _ _
    have hst3 : Finsupp.single (x + 1 / 2) m + Finsupp.single (x + 1 / 2) 1 =
        Finsupp.single (x + 1 / 2) (m + 1) := by rw [← Finsupp.single_add]
    rw [hst1] at h1
    rw [hst2] at h1
    rw [hst3] at h2
    exact ⟨h1.append h2⟩

private lemma origTwoToNext {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hyx : y ≤ x + 1 / 2) :
    Nonempty (OrigCamelTrace
      { pos := x, stomach := 0, back := 0,
        stocks := Finsupp.single x 2 + Finsupp.single y 2 }
      { pos := x + 1 / 2, stomach := 0, back := 0,
        stocks := Finsupp.single (x / 2 + y / 2 + 1 / 8 + 1 / 2) 2 }) := by
  let z : ℝ := x / 2 + y / 2 + 1 / 2
  let w : ℝ := z + 1 / 8
  have hxz : x ≤ z := by dsimp [z]; linarith
  have hyz : y ≤ z := by dsimp [z]; linarith
  have hzw : z ≤ w := by dsimp [w]; linarith
  have hyw : y ≤ w := le_trans hyz hzw
  have hxw : x + 1 / 2 ≤ w := by dsimp [w, z]; linarith
  have hz0 : 0 ≤ z := le_trans hx0 hxz
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hw0 : 0 ≤ w := le_trans hz0 hzw
  have hzx_abs : |z - x| = z - x := abs_of_nonneg (sub_nonneg.mpr hxz)
  have hyz_abs : |y - z| = z - y := by rw [abs_of_nonpos (sub_nonpos.mpr hyz)]; ring
  have hwy_abs : |w - y| = w - y := abs_of_nonneg (sub_nonneg.mpr hyw)
  have hzw_abs : |z - w| = 1 / 8 := by
    rw [show z - w = -(1 / 8) by dsimp [w]; ring, abs_neg, abs_of_pos (by norm_num)]
  have hwz_abs : |w - z| = 1 / 8 := by
    rw [show w - z = 1 / 8 by dsimp [w]; ring, abs_of_pos (by norm_num)]
  have hxw_abs : |x + 1 / 2 - w| = w - (x + 1 / 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxw)]; ring
  let s₀ : OrigCamelState :=
    { pos := x, stomach := 0, back := 0, stocks := Finsupp.single x 2 + Finsupp.single y 2 }
  have hs₀_1 : 1 ≤ s₀.stocks s₀.pos := by
    simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
  let s₁ : OrigCamelState :=
    { s₀ with stocks := s₀.stocks - Finsupp.single s₀.pos 1, stomach := s₀.stomach + 1 }
  have hs₁_1 : 1 ≤ s₁.stocks s₁.pos := by
    simp only [s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_eq_same]
    omega
  let s₂ : OrigCamelState :=
    { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
  have hs₂_st : s₂.stomach = 1 := by simp [s₂, s₁, s₀]
  have hs₂_sk : s₂.stocks = Finsupp.single y 2 := by
    ext u
    simp only [s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases h1 : x = u <;> by_cases h2 : y = u <;> simp [h1, h2]
  let s₃ : OrigCamelState :=
    { s₂ with pos := z, stomach := s₂.stomach - |z - s₂.pos| }
  have hs₃_st : s₃.stomach = 1 - (z - x) := by
    dsimp [s₃]; rw [hs₂_st, show s₂.pos = x from rfl, hzx_abs]
  let s₄ : OrigCamelState :=
    { s₃ with back := s₃.back - 1, stocks := s₃.stocks + Finsupp.single s₃.pos 1 }
  let s₅ : OrigCamelState :=
    { s₄ with pos := y, stomach := s₄.stomach - |y - s₄.pos| }
  have hs₅_st : s₅.stomach = 0 := by
    dsimp [s₅, s₄]; rw [hs₃_st, show s₄.pos = z from rfl, hyz_abs]; dsimp [z]; ring
  have hs₅_sk : s₅.stocks = Finsupp.single y 2 + Finsupp.single z 1 := by
    dsimp [s₅, s₄, s₃]; rw [hs₂_sk]
  have hs₅_1 : 1 ≤ s₅.stocks s₅.pos := by
    dsimp [s₅]; rw [hs₅_sk]; simp; omega
  let s₆ : OrigCamelState :=
    { s₅ with stocks := s₅.stocks - Finsupp.single s₅.pos 1, stomach := s₅.stomach + 1 }
  have hs₆_1 : 1 ≤ s₆.stocks s₆.pos := by
    dsimp [s₆]; rw [show s₅.pos = y from rfl, hs₅_sk]; simp
  let s₇ : OrigCamelState :=
    { s₆ with back := s₆.back + 1, stocks := s₆.stocks - Finsupp.single s₆.pos 1 }
  have hs₇_st : s₇.stomach = 1 := by dsimp [s₇, s₆]; rw [hs₅_st]; norm_num
  have hs₇_sk : s₇.stocks = Finsupp.single z 1 := by
    dsimp [s₇, s₆]; rw [show s₅.pos = y from rfl, hs₅_sk]
    ext u
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases h : y = u <;> simp [h]
  let s₈ : OrigCamelState :=
    { s₇ with pos := w, stomach := s₇.stomach - |w - s₇.pos| }
  have hs₈_st : s₈.stomach = 1 - (w - y) := by
    dsimp [s₈]; rw [hs₇_st, show s₇.pos = y from rfl, hwy_abs]
  let s₉ : OrigCamelState :=
    { s₈ with back := s₈.back - 1, stocks := s₈.stocks + Finsupp.single s₈.pos 1 }
  let s₁₀ : OrigCamelState :=
    { s₉ with pos := z, stomach := s₉.stomach - |z - s₉.pos| }
  have hs₁₀_st : s₁₀.stomach = 1 - (w - y) - 1 / 8 := by
    dsimp [s₁₀, s₉]; rw [hs₈_st, show s₉.pos = w from rfl, hzw_abs]
  have hs₁₀_1 : 1 ≤ s₁₀.stocks s₁₀.pos := by
    dsimp [s₁₀, s₉, s₈]; rw [hs₇_sk]; simp
  let s₁₁ : OrigCamelState :=
    { s₁₀ with back := s₁₀.back + 1, stocks := s₁₀.stocks - Finsupp.single s₁₀.pos 1 }
  have hs₁₁_sk : s₁₁.stocks = Finsupp.single w 1 := by
    dsimp [s₁₁, s₁₀, s₉, s₈]; rw [hs₇_sk]
    ext u
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases h1 : z = u <;> by_cases h2 : w = u <;> simp [h1, h2]
  let s₁₂ : OrigCamelState :=
    { s₁₁ with pos := w, stomach := s₁₁.stomach - |w - s₁₁.pos| }
  have hs₁₂_st : s₁₂.stomach = 1 - (w - y) - 1 / 4 := by
    dsimp [s₁₂, s₁₁]; rw [hs₁₀_st, show s₁₁.pos = z from rfl, hwz_abs]; ring
  let s₁₃ : OrigCamelState :=
    { s₁₂ with back := s₁₂.back - 1, stocks := s₁₂.stocks + Finsupp.single s₁₂.pos 1 }
  let s₁₄ : OrigCamelState :=
    { s₁₃ with pos := x + 1 / 2, stomach := s₁₃.stomach - |(x + 1 / 2) - s₁₃.pos| }
  let s_end : OrigCamelState :=
    { pos := x + 1 / 2, stomach := 0, back := 0,
      stocks := Finsupp.single (x / 2 + y / 2 + 1 / 8 + 1 / 2) 2 }
  have hs₁₄_eq : s₁₄ = s_end := by
    ext u
    · rfl
    · simp only [s₁₄, s₁₃, hs₁₂_st, s_end]
      rw [show s₁₂.pos = w from rfl, hxw_abs]; dsimp [w, z]; ring
    · simp [s₁₄, s₁₃, s₁₂, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀, s_end]
    · simp only [s₁₄, s₁₃, s₁₂]; rw [hs₁₁_sk]
      simp only [show w = x / 2 + y / 2 + 1 / 8 + 1 / 2 by dsimp [w, z]; ring,
        s_end, ← Finsupp.single_add]
  exact ⟨.cons (.eatFromStock s₀ rfl hs₀_1)
    (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_1)
      (.cons (.walk s₂ z hz0 (by dsimp [s₂, s₁, s₀]; rw [hzx_abs]; dsimp [z]; linarith))
        (.cons (.drop s₃ 1 (by simp [s₃, s₂, s₁, s₀]))
          (.cons (.walk s₄ y hy0 (by
            dsimp [s₄]; rw [hs₃_st, show s₄.pos = z from rfl, hyz_abs]; dsimp [z]; linarith))
            (.cons (.eatFromStock s₅ hs₅_st hs₅_1)
              (.cons (.pickUp s₆ 1 (by simp [s₆, s₅, s₄, s₃, s₂, s₁, s₀]) hs₆_1)
                (.cons (.walk s₇ w hw0 (by
                  rw [hs₇_st, show s₇.pos = y from rfl, hwy_abs]; dsimp [w, z]; linarith))
                  (.cons (.drop s₈ 1 (by simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                    (.cons (.walk s₉ z hz0 (by
                      dsimp [s₉]; rw [hs₈_st, show s₉.pos = w from rfl, hzw_abs]; dsimp [w, z]
                      linarith))
                      (.cons (.pickUp s₁₀ 1
                          (by simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]) hs₁₀_1)
                        (.cons (.walk s₁₁ w hw0 (by
                          dsimp [s₁₁]; rw [hs₁₀_st, show s₁₁.pos = z from rfl, hwz_abs]
                          dsimp [w, z]; linarith))
                          (.cons (.drop s₁₂ 1 (by
                            simp [s₁₂, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                            (.cons (hs₁₄_eq ▸ .walk s₁₃ (x + 1 / 2) (by linarith) (by
                              dsimp [s₁₃]; rw [hs₁₂_st, show s₁₂.pos = w from rfl, hxw_abs]
                              dsimp [w, z]; linarith))
                              (.nil s_end))))))))))))))⟩

/-- Lemma 3.7 (iii) (`main.tex`, Section 3): if $0 \le x \le y \le x + \frac{1}{2}$ and
$n \ge 2$, then starting at $x$ with $4n - 2$ bananas at $x$ and $2$ bananas at $y$, the original
camel can penetrate $\frac{1}{2}$ mile farther than starting at $x$ with $2n - 2$ bananas at $x$
and $2$ bananas at $\frac{1}{2}x + \frac{1}{2}y + \frac{1}{8}$. -/
theorem orig_half_mile_reduction {x y c : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hyx : y ≤ x + 1 / 2) (hn : 2 ≤ n)
    (hc : OrigCanReachFrom
      { pos := x, stomach := 0, back := 0,
        stocks := Finsupp.single x (2 * n - 2) + Finsupp.single (x / 2 + y / 2 + 1 / 8) 2 } c) :
    OrigCanReachFrom
      { pos := x, stomach := 0, back := 0,
        stocks := Finsupp.single x (4 * n - 2) + Finsupp.single y 2 } (c + 1 / 2) := by
  have h1 : 4 * n - 2 = 2 * (2 * n - 2) + 2 := by omega
  rcases origShuttleHalf x hx0 (2 * n - 2) with ⟨t1⟩
  rcases origTwoToNext hx0 hxy hyx with ⟨t2⟩
  have ht1 := origAddStocksTrace (Finsupp.single x 2 + Finsupp.single y 2) t1
  have ht2 := origAddStocksTrace (Finsupp.single (x + 1 / 2) (2 * n - 2)) t2
  have hst0 : Finsupp.single x (2 * (2 * n - 2)) + (Finsupp.single x 2 + Finsupp.single y 2) =
      Finsupp.single x (4 * n - 2) + Finsupp.single y 2 := by
    rw [← add_assoc, ← Finsupp.single_add, h1]
  have hst_mid : Finsupp.single (x + 1 / 2) (2 * n - 2) +
      (Finsupp.single x 2 + Finsupp.single y 2) =
      (Finsupp.single x 2 + Finsupp.single y 2) + Finsupp.single (x + 1 / 2) (2 * n - 2) :=
    add_comm _ _
  have hshift := origCanReachFrom_shift (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
  have hsh_eq : origShiftState (1 / 2)
      { pos := x, stomach := 0, back := 0,
        stocks := Finsupp.single x (2 * n - 2) + Finsupp.single (x / 2 + y / 2 + 1 / 8) 2 } =
      { pos := x + 1 / 2, stomach := 0, back := 0,
        stocks := Finsupp.single (x / 2 + y / 2 + 1 / 8 + 1 / 2) 2 +
          Finsupp.single (x + 1 / 2) (2 * n - 2) } := by
    ext u
    · simp [origShiftState]
    · simp [origShiftState]
    · simp [origShiftState]
    · simp only [origShiftState, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [add_comm]
  rw [hst0] at ht1
  rw [hst_mid] at ht1
  rw [hsh_eq] at hshift
  exact origCanReachFrom_append (ht1.append ht2) hshift

/-! ### Theorem 3.8: Exact optimal reachability for `2 ^ k + f` bananas -/

private lemma orig_pow_two_ge_two_ind (k : ℕ) (hk : 2 ≤ k) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      OrigCanReachFrom
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single 0 (2 ^ k - 2) + Finsupp.single y 2 }
        ((k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (4 * y - 1) / (3 * (2 : ℝ) ^ (k - 1))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro y hy0 hy12
    by_cases hk1 : k = 1
    · subst hk1
      let s₀ : OrigCamelState :=
        { pos := 0, stomach := 0, back := 0,
          stocks := Finsupp.single 0 (2 ^ 2 - 2) + Finsupp.single y 2 }
      have hs₀_1 : 1 ≤ s₀.stocks s₀.pos := by
        simp only [s₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
      let s_mid : OrigCamelState :=
        { pos := 0, stomach := 1, back := 0,
          stocks := Finsupp.single 0 1 + Finsupp.single y 2 }
      have hs_eq :
          { s₀ with stocks := s₀.stocks - Finsupp.single s₀.pos 1, stomach := s₀.stomach + 1 } =
          s_mid := by
        ext u
        · rfl
        · simp [s₀, s_mid]
        · simp [s₀, s_mid]
        · simp only [s₀, s_mid, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          by_cases h1 : 0 = u <;> by_cases h2 : y = u <;> simp [h1, h2]
      have hreach := orig_three_banana_reduction le_rfl zero_le_one le_rfl hy0 (by linarith)
      have hcalc : (0 : ℝ) / 3 + 2 * y / 3 + 7 / 3 + 1 / 3 =
          ((2 : ℕ) : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (4 * y - 1) / (3 * (2 : ℝ) ^ (2 - 1)) := by
        norm_num; ring
      rw [← hcalc]
      exact origCanReachFrom_append
        (.cons (hs_eq ▸ .eatFromStock s₀ rfl hs₀_1) (.nil s_mid)) hreach
    · have hk2 : 2 ≤ k := by omega
      let n : ℕ := 2 ^ (k - 1)
      have hn : 2 ≤ n := by
        simpa [n] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ k - 1)
      have h4n : 4 * n - 2 = 2 ^ (k + 1) - 2 := by
        have h4n_eq : 4 * n = 2 ^ (k + 1) := by
          dsimp [n]; rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
        rw [h4n_eq]
      have h2n : 2 * n - 2 = 2 ^ k - 2 := by
        have h2n_eq : 2 * n = 2 ^ k := by
          dsimp [n]
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [h2n_eq]
      let y' : ℝ := 0 / 2 + y / 2 + 1 / 8
      have hy'0 : 0 ≤ y' := by dsimp [y']; linarith
      have hy'12 : y' ≤ 1 / 2 := by dsimp [y']; linarith
      have hih0 := ih hk2 y' hy'0 hy'12
      rw [← h2n] at hih0
      have hih := orig_half_mile_reduction le_rfl hy0 (by linarith : y ≤ 0 + 1 / 2) hn hih0
      rw [h4n] at hih
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hp_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      have hcalc : ((k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (4 * y' - 1) / (3 * (2 : ℝ) ^ (k - 1))) +
            1 / 2 =
          ((k + 1 : ℕ) : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (4 * y - 1) / (3 * (2 : ℝ) ^ k) := by
        dsimp [y']; rw [hpow]; push_cast; field_simp [hp_ne]; ring
      rwa [hcalc] at hih

private lemma orig_pow_two_k1_ge1 {f : ℝ} (hf1 : 1 ≤ f) (hf2 : f ≤ 2) :
    OrigCanReachFrom
      { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 3 }
      (2 + f / 3) := by
  let w : ℝ := (f - 1) / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw_abs : |w - 0| = w := by rw [sub_zero, abs_of_nonneg hw0]
  have h0w_abs : |0 - w| = w := by rw [zero_sub, abs_neg, abs_of_nonneg hw0]
  let s₀ : OrigCamelState := { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 3 }
  let s₁ : OrigCamelState :=
    { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  let s₂ : OrigCamelState := { s₁ with pos := w, stomach := s₁.stomach - |w - s₁.pos| }
  have hs₂_st : s₂.stomach = w := by dsimp [s₂, s₁, s₀]; rw [hw_abs]; dsimp [w]; ring
  let s₃ : OrigCamelState :=
    { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
  let s₄ : OrigCamelState := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
  have hs₄_st : s₄.stomach = 0 := by
    dsimp [s₄, s₃]; rw [hs₂_st, show s₃.pos = w from rfl, h0w_abs]; ring
  have hs₄_1 : 1 ≤ s₄.stocks s₄.pos := by
    dsimp [s₄, s₃, s₂, s₁, s₀]
    simp only [Finsupp.single_eq_same]
    omega
  let s_mid : OrigCamelState :=
    { pos := 0, stomach := 1, back := 0, stocks := Finsupp.single 0 1 + Finsupp.single w 1 }
  have hs₅_eq :
      { s₄ with stocks := s₄.stocks - Finsupp.single s₄.pos 1, stomach := s₄.stomach + 1 } =
      s_mid := by
    ext u
    · rfl
    · simp only [hs₄_st, zero_add, s_mid]
    · simp [s₄, s₃, s₂, s₁, s₀, s_mid]
    · simp only [s₄, s₃, s₂, s₁, s₀, s_mid, Finsupp.coe_add, Finsupp.coe_tsub,
        Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      by_cases h1 : 0 = u <;> by_cases h2 : w = u <;> simp [h1, h2]
  have hreach := orig_two_banana_reduction le_rfl zero_le_one hw0 (by linarith)
  have hcalc : (0 : ℝ) / 3 + 2 * w / 3 + 2 + 1 / 3 = 2 + f / 3 := by dsimp [w]; ring
  rw [← hcalc]
  exact origCanReachFrom_append
    (.cons (.pickUp s₀ 1 (by simp [s₀]) (by simp [s₀]))
      (.cons (.walk s₁ w hw0 (by dsimp [s₁, s₀]; rw [hw_abs]; dsimp [w]; linarith))
        (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
          (.cons (.walk s₃ 0 le_rfl (by
            dsimp [s₃]; rw [hs₂_st, show s₃.pos = w from rfl, h0w_abs]))
            (.cons (hs₅_eq ▸ .eatFromStock s₄ hs₄_st hs₄_1) (.nil s_mid)))))) hreach

private lemma orig_pow_two_init_le_one {k : ℕ} (hk : 2 ≤ k) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    Nonempty (OrigCamelTrace (origInitialState ((2 : ℝ) ^ k + f))
      { pos := 0, stomach := 0, back := 0,
        stocks := Finsupp.single 0 (2 ^ k - 2) + Finsupp.single (f / 4) 2 }) := by
  have hfl : ⌊(2 : ℝ) ^ k + f⌋₊ = 2 ^ k := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast; exact ⟨by linarith, by linarith⟩
  have h4 : 4 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  let y : ℝ := f / 4
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy_abs : |y - 0| = y := by rw [sub_zero, abs_of_nonneg hy0]
  have h0y_abs : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_nonneg hy0]
  let s₀ := origInitialState ((2 : ℝ) ^ k + f)
  have hs₀_st : s₀.stomach = f := by simp [s₀, hfl]
  have hs₀_sk : s₀.stocks = Finsupp.single 0 (2 ^ k) := by simp [s₀, hfl]
  have hs₀_1 : 1 ≤ s₀.stocks s₀.pos := by rw [origInitialState_pos, hs₀_sk]; simp; omega
  let s₁ := { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  let s₂ := { s₁ with pos := y, stomach := s₁.stomach - |y - s₁.pos| }
  have hs₂_st : s₂.stomach = 3 * y := by
    dsimp [s₂, s₁]; rw [hs₀_st, show s₁.pos = 0 from rfl, hy_abs]; dsimp [y]; ring
  let s₃ := { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
  let s₄ := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
  have hs₄_st : s₄.stomach = 2 * y := by
    dsimp [s₄, s₃]; rw [hs₂_st, show s₃.pos = y from rfl, h0y_abs]; ring
  have hs₄_1 : 1 ≤ s₄.stocks s₄.pos := by
    dsimp [s₄, s₃, s₂, s₁]; rw [origInitialState_pos, hs₀_sk]
    simp only [Finsupp.single_eq_same]
    omega
  let s₅ := { s₄ with back := s₄.back + 1, stocks := s₄.stocks - Finsupp.single s₄.pos 1 }
  let s₆ := { s₅ with pos := y, stomach := s₅.stomach - |y - s₅.pos| }
  have hs₆_st : s₆.stomach = y := by
    dsimp [s₆, s₅]; rw [hs₄_st, show s₅.pos = 0 from rfl, hy_abs]; ring
  let s₇ := { s₆ with back := s₆.back - 1, stocks := s₆.stocks + Finsupp.single s₆.pos 1 }
  let s₈ := { s₇ with pos := 0, stomach := s₇.stomach - |0 - s₇.pos| }
  let s_end : OrigCamelState :=
    { pos := 0, stomach := 0, back := 0,
      stocks := Finsupp.single 0 (2 ^ k - 2) + Finsupp.single y 2 }
  have hs₈_eq : s₈ = s_end := by
    ext u
    · rfl
    · simp only [s₈, s₇, hs₆_st, s_end]; rw [show s₆.pos = y from rfl, h0y_abs]; ring
    · simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀, s_end]
    · simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; rw [origInitialState_pos, hs₀_sk]
      simp only [s_end, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases h1 : 0 = u <;> by_cases h2 : y = u <;> simp [h1, h2] <;> omega
  exact ⟨.cons (.pickUp s₀ 1 (by simp [s₀]) hs₀_1)
    (.cons (.walk s₁ y hy0 (by
      dsimp [s₁]; rw [hs₀_st, show s₁.pos = 0 from rfl, hy_abs]; dsimp [y]; linarith))
      (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
        (.cons (.walk s₃ 0 le_rfl (by
          dsimp [s₃]; rw [hs₂_st, show s₃.pos = y from rfl, h0y_abs]; linarith))
          (.cons (.pickUp s₄ 1 (by simp [s₄, s₃, s₂, s₁, s₀]) hs₄_1)
            (.cons (.walk s₅ y hy0 (by
              dsimp [s₅]; rw [hs₄_st, show s₅.pos = 0 from rfl, hy_abs]; linarith))
              (.cons (.drop s₆ 1 (by simp [s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                (.cons (hs₈_eq ▸ .walk s₇ 0 le_rfl (by
                  dsimp [s₇]; rw [hs₆_st, show s₇.pos = y from rfl, h0y_abs]))
                  (.nil s_end))))))))⟩

private lemma orig_pow_two_init_ge_one {k : ℕ} (hk : 2 ≤ k) {f : ℝ} (hf1 : 1 ≤ f) (hf2 : f ≤ 2) :
    Nonempty (OrigCamelTrace
      { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 (2 ^ k + 1) }
      { pos := 0, stomach := 0, back := 0,
        stocks := Finsupp.single 0 (2 ^ k - 2) + Finsupp.single (f / 4) 2 }) := by
  have h4 : 4 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  let w : ℝ := (f - 1) / 2
  let y : ℝ := f / 4
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hwy : w ≤ y := by dsimp [w, y]; linarith
  have hy0 : 0 ≤ y := le_trans hw0 hwy
  have hw_abs : |w - 0| = w := by rw [sub_zero, abs_of_nonneg hw0]
  have h0w_abs : |0 - w| = w := by rw [zero_sub, abs_neg, abs_of_nonneg hw0]
  have hy_abs : |y - 0| = y := by rw [sub_zero, abs_of_nonneg hy0]
  have hwy_abs : |w - y| = y - w := by rw [abs_of_nonpos (sub_nonpos.mpr hwy)]; ring
  have hyw_abs : |y - w| = y - w := abs_of_nonneg (sub_nonneg.mpr hwy)
  have h0y_abs : |0 - y| = y := by rw [zero_sub, abs_neg, abs_of_nonneg hy0]
  let s₀ : OrigCamelState :=
    { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 (2 ^ k + 1) }
  let s₁ := { s₀ with back := s₀.back + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
  let s₂ := { s₁ with pos := w, stomach := s₁.stomach - |w - s₁.pos| }
  have hs₂_st : s₂.stomach = w := by dsimp [s₂, s₁, s₀]; rw [hw_abs]; dsimp [w]; ring
  let s₃ := { s₂ with back := s₂.back - 1, stocks := s₂.stocks + Finsupp.single s₂.pos 1 }
  let s₄ := { s₃ with pos := 0, stomach := s₃.stomach - |0 - s₃.pos| }
  have hs₄_st : s₄.stomach = 0 := by
    dsimp [s₄, s₃]; rw [hs₂_st, show s₃.pos = w from rfl, h0w_abs]; ring
  have hs₄_sk : s₄.stocks = Finsupp.single 0 (2 ^ k) + Finsupp.single w 1 := by
    ext u
    simp only [s₄, s₃, s₂, s₁, s₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases h1 : 0 = u <;> by_cases h2 : w = u <;> simp [h1, h2]
  have hs₄_1 : 1 ≤ s₄.stocks s₄.pos := by
    dsimp [s₄]; rw [hs₄_sk]; simp; omega
  let s₅ := { s₄ with stocks := s₄.stocks - Finsupp.single s₄.pos 1, stomach := s₄.stomach + 1 }
  have hs₅_1 : 1 ≤ s₅.stocks s₅.pos := by
    dsimp [s₅]; rw [show s₄.pos = 0 from rfl, hs₄_sk]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    omega
  let s₆ := { s₅ with back := s₅.back + 1, stocks := s₅.stocks - Finsupp.single s₅.pos 1 }
  have hs₆_st : s₆.stomach = 1 := by dsimp [s₆, s₅]; rw [hs₄_st]; norm_num
  have hs₆_sk : s₆.stocks = Finsupp.single 0 (2 ^ k - 2) + Finsupp.single w 1 := by
    dsimp [s₆, s₅]; rw [show s₄.pos = 0 from rfl, hs₄_sk]
    ext u
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases h1 : 0 = u <;> by_cases h2 : w = u <;> simp [h1, h2] <;> omega
  let s₇ := { s₆ with pos := y, stomach := s₆.stomach - |y - s₆.pos| }
  have hs₇_st : s₇.stomach = 1 - y := by
    dsimp [s₇]; rw [hs₆_st, show s₆.pos = 0 from rfl, hy_abs]
  let s₈ := { s₇ with back := s₇.back - 1, stocks := s₇.stocks + Finsupp.single s₇.pos 1 }
  let s₉ := { s₈ with pos := w, stomach := s₈.stomach - |w - s₈.pos| }
  have hs₉_st : s₉.stomach = 1 - 2 * y + w := by
    dsimp [s₉, s₈]; rw [hs₇_st, show s₈.pos = y from rfl, hwy_abs]; ring
  have hs₉_sk : s₉.stocks = (Finsupp.single 0 (2 ^ k - 2) + Finsupp.single y 1) +
      Finsupp.single w 1 := by
    dsimp [s₉, s₈, s₇]; rw [hs₆_sk, add_right_comm]
  have hs₉_1 : 1 ≤ s₉.stocks s₉.pos := by
    dsimp [s₉]; rw [hs₉_sk]; simp
  let s₁₀ := { s₉ with back := s₉.back + 1, stocks := s₉.stocks - Finsupp.single s₉.pos 1 }
  have hs₁₀_sk : s₁₀.stocks = Finsupp.single 0 (2 ^ k - 2) + Finsupp.single y 1 := by
    dsimp [s₁₀]; rw [show s₉.pos = w from rfl, hs₉_sk]; exact add_tsub_cancel_right _ _
  let s₁₁ := { s₁₀ with pos := y, stomach := s₁₀.stomach - |y - s₁₀.pos| }
  have hs₁₁_st : s₁₁.stomach = y := by
    dsimp [s₁₁, s₁₀]; rw [hs₉_st, show s₁₀.pos = w from rfl, hyw_abs]; dsimp [w, y]; ring
  let s₁₂ := { s₁₁ with back := s₁₁.back - 1, stocks := s₁₁.stocks + Finsupp.single s₁₁.pos 1 }
  let s₁₃ := { s₁₂ with pos := 0, stomach := s₁₂.stomach - |0 - s₁₂.pos| }
  let s_end : OrigCamelState :=
    { pos := 0, stomach := 0, back := 0,
      stocks := Finsupp.single 0 (2 ^ k - 2) + Finsupp.single y 2 }
  have hs₁₃_eq : s₁₃ = s_end := by
    ext u
    · rfl
    · simp only [s₁₃, s₁₂, hs₁₁_st, s_end]; rw [show s₁₁.pos = y from rfl, h0y_abs]; ring
    · simp [s₁₃, s₁₂, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀, s_end]
    · simp only [s₁₃, s₁₂]; rw [hs₁₀_sk, show s₁₁.pos = y from rfl]
      simp only [s_end, add_assoc, ← Finsupp.single_add]
  exact ⟨.cons (.pickUp s₀ 1 (by simp [s₀]) (by simp [s₀]))
    (.cons (.walk s₁ w hw0 (by dsimp [s₁, s₀]; rw [hw_abs]; dsimp [w]; linarith))
      (.cons (.drop s₂ 1 (by simp [s₂, s₁, s₀]))
        (.cons (.walk s₃ 0 le_rfl (by dsimp [s₃]; rw [hs₂_st, show s₃.pos = w from rfl, h0w_abs]))
          (.cons (.eatFromStock s₄ hs₄_st hs₄_1)
            (.cons (.pickUp s₅ 1 (by simp [s₅, s₄, s₃, s₂, s₁, s₀]) hs₅_1)
              (.cons (.walk s₆ y hy0 (by
                rw [hs₆_st, show s₆.pos = 0 from rfl, hy_abs]; dsimp [y]; linarith))
                (.cons (.drop s₇ 1 (by simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                  (.cons (.walk s₈ w hw0 (by
                    dsimp [s₈]; rw [hs₇_st, show s₈.pos = y from rfl, hwy_abs]
                    dsimp [w, y]; linarith))
                    (.cons (.pickUp s₉ 1
                        (by simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]) hs₉_1)
                      (.cons (.walk s₁₀ y hy0 (by
                        dsimp [s₁₀]; rw [hs₉_st, show s₁₀.pos = w from rfl, hyw_abs]
                        dsimp [w, y]; linarith))
                        (.cons (.drop s₁₁ 1 (by
                          simp [s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]))
                          (.cons (hs₁₃_eq ▸ .walk s₁₂ 0 le_rfl (by
                            dsimp [s₁₂]; rw [hs₁₁_st, show s₁₂.pos = y from rfl, h0y_abs]))
                            (.nil s_end)))))))))))))⟩

/-- Theorem 3.8, lower bound (`main.tex`, Section 3): for $k \ge 1$ and $0 \le f \le 2$, with
$2^k + f$ bananas in the original camel-banana problem, the camel can penetrate at least
$\frac{1}{2}k + 1\frac{5}{6} + \frac{f - 1}{3 \cdot 2^{k - 1}}$ miles into the desert. -/
theorem orig_one_way_lower_bound_pow_two {k : ℕ} (hk : 1 ≤ k) {f : ℝ}
    (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    OrigCanReach ((2 : ℝ) ^ k + f)
      ((k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (k - 1))) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hcalc : ((1 : ℕ) : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (1 - 1)) =
        2 + f / 3 := by norm_num; ring
    rw [hcalc]
    rcases lt_or_ge f 1 with hf_lt1 | hf_ge1
    · have hfl : ⌊(2 : ℝ) + f⌋₊ = 2 := by
        rw [Nat.floor_eq_iff (by linarith)]; push_cast; exact ⟨by linarith, by linarith⟩
      have hst : origInitialState ((2 : ℝ) ^ 1 + f) =
          { pos := 0, stomach := f, back := 0,
            stocks := Finsupp.single 0 1 + Finsupp.single 0 1 } := by
        ext u
        · simp
        · simp [hfl]
        · simp
        · simp [hfl, ← Finsupp.single_add]
      have hreach := orig_two_banana_reduction le_rfl hf0 le_rfl (by linarith)
      have h0 : (0 : ℝ) / 3 + 2 * 0 / 3 + 2 + f / 3 = 2 + f / 3 := by ring
      rw [h0, ← hst] at hreach
      exact origCanReach_of_trace (.nil _) hreach
    · rcases lt_or_ge f 2 with hf_lt2 | hf_ge2
      · have hfl : ⌊(2 : ℝ) + f⌋₊ = 3 := by
          rw [Nat.floor_eq_iff (by linarith)]; push_cast; exact ⟨by linarith, by linarith⟩
        have hst : origInitialState ((2 : ℝ) ^ 1 + f) =
            { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 3 } := by
          ext u
          · simp
          · simp [hfl]; ring
          · simp
          · simp [hfl]
        have hreach := orig_pow_two_k1_ge1 hf_ge1 hf2
        rw [← hst] at hreach
        exact origCanReach_of_trace (.nil _) hreach
      · have hf_eq : f = 2 := le_antisymm hf2 hf_ge2
        subst hf_eq
        have hfl : ⌊(2 : ℝ) + 2⌋₊ = 4 := by
          rw [Nat.floor_eq_iff (by norm_num)]; norm_num
        have hs₀_st : (origInitialState ((2 : ℝ) ^ 1 + 2)).stomach = 0 := by
          simp [hfl]; norm_num
        have hs₀_sk : (origInitialState ((2 : ℝ) ^ 1 + 2)).stocks = Finsupp.single 0 4 := by
          simp [hfl]
        have hs₀_1 : 1 ≤ (origInitialState ((2 : ℝ) ^ 1 + 2)).stocks
            (origInitialState ((2 : ℝ) ^ 1 + 2)).pos := by
          rw [origInitialState_pos, hs₀_sk]; simp
        let s_mid : OrigCamelState :=
          { pos := 0, stomach := (2 : ℝ) - 1, back := 0, stocks := Finsupp.single 0 3 }
        have hs_eq :
            { origInitialState ((2 : ℝ) ^ 1 + 2) with
              stocks := (origInitialState ((2 : ℝ) ^ 1 + 2)).stocks -
                Finsupp.single (origInitialState ((2 : ℝ) ^ 1 + 2)).pos 1,
              stomach := (origInitialState ((2 : ℝ) ^ 1 + 2)).stomach + 1 } = s_mid := by
          ext u
          · rfl
          · simp [hfl, s_mid]; norm_num
          · rfl
          · rw [origInitialState_pos, hs₀_sk]
            simp only [s_mid, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
            by_cases h1 : 0 = u <;> simp [h1]
        exact origCanReach_of_trace
          (.cons (hs_eq ▸ .eatFromStock (origInitialState ((2 : ℝ) ^ 1 + 2)) hs₀_st hs₀_1)
            (.nil s_mid))
          (orig_pow_two_k1_ge1 hf_ge1 hf2)
  · have hk2 : 2 ≤ k := by omega
    have hind := orig_pow_two_ge_two_ind k hk2 (f / 4) (by linarith) (by linarith)
    have hcalc : (k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (4 * (f / 4) - 1) / (3 * (2 : ℝ) ^ (k - 1)) =
        (k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (k - 1)) := by ring
    rw [hcalc] at hind
    rcases lt_or_ge f 1 with hf_lt1 | hf_ge1
    · rcases orig_pow_two_init_le_one hk2 hf0 hf_lt1 with ⟨t⟩
      exact origCanReach_of_trace t hind
    · rcases lt_or_ge f 2 with hf_lt2 | hf_ge2
      · have hfl : ⌊(2 : ℝ) ^ k + f⌋₊ = 2 ^ k + 1 := by
          rw [Nat.floor_eq_iff (by positivity)]; push_cast; exact ⟨by linarith, by linarith⟩
        have hst : origInitialState ((2 : ℝ) ^ k + f) =
            { pos := 0, stomach := f - 1, back := 0, stocks := Finsupp.single 0 (2 ^ k + 1) } := by
          ext u
          · simp
          · simp [hfl]
          · simp
          · simp [hfl]
        rcases orig_pow_two_init_ge_one hk2 hf_ge1 hf2 with ⟨t⟩
        rw [← hst] at t
        exact origCanReach_of_trace t hind
      · have hf_eq : f = 2 := le_antisymm hf2 hf_ge2
        subst hf_eq
        have hfl : ⌊(2 : ℝ) ^ k + 2⌋₊ = 2 ^ k + 2 := by
          rw [Nat.floor_eq_iff (by positivity)]; push_cast; exact ⟨by linarith, by linarith⟩
        have hs₀_st : (origInitialState ((2 : ℝ) ^ k + 2)).stomach = 0 := by
          simp [hfl]
        have hs₀_sk : (origInitialState ((2 : ℝ) ^ k + 2)).stocks =
            Finsupp.single 0 (2 ^ k + 2) := by
          simp [hfl]
        have hs₀_1 : 1 ≤ (origInitialState ((2 : ℝ) ^ k + 2)).stocks
            (origInitialState ((2 : ℝ) ^ k + 2)).pos := by
          rw [origInitialState_pos, hs₀_sk]; simp
        let s_mid : OrigCamelState :=
          { pos := 0, stomach := (2 : ℝ) - 1, back := 0,
            stocks := Finsupp.single 0 (2 ^ k + 1) }
        have hs_eq :
            { origInitialState ((2 : ℝ) ^ k + 2) with
              stocks := (origInitialState ((2 : ℝ) ^ k + 2)).stocks -
                Finsupp.single (origInitialState ((2 : ℝ) ^ k + 2)).pos 1,
              stomach := (origInitialState ((2 : ℝ) ^ k + 2)).stomach + 1 } = s_mid := by
          ext u
          · rfl
          · simp [hfl, s_mid]; norm_num
          · rfl
          · rw [origInitialState_pos, hs₀_sk]
            simp only [s_mid, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
            by_cases h1 : 0 = u <;> simp [h1]
        rcases orig_pow_two_init_ge_one hk2 hf_ge1 hf2 with ⟨t⟩
        let t' : OrigCamelTrace s_mid _ := t
        exact origCanReach_of_trace
          (.cons (hs_eq ▸ .eatFromStock (origInitialState ((2 : ℝ) ^ k + 2)) hs₀_st hs₀_1) t')
          hind

/-- Theorem 3.8 (`main.tex`, Section 3): for $k \ge 1$ and $0 \le f \le 2$, with $2^k + f$
bananas in the original camel-banana problem, the camel can penetrate exactly
$\frac{1}{2}k + 1\frac{5}{6} + \frac{f - 1}{3 \cdot 2^{k - 1}}$ miles into the desert. -/
theorem orig_one_way_exact_pow_two {k : ℕ} (hk : 1 ≤ k) {f : ℝ}
    (hf0 : 0 ≤ f) (hf2 : f ≤ 2) :
    OrigCanReach ((2 : ℝ) ^ k + f)
        ((k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (k - 1))) ∧
      ∀ c : ℝ, OrigCanReach ((2 : ℝ) ^ k + f) c →
        c ≤ (k : ℝ) / 2 + (1 + 5 / 6 : ℝ) + (f - 1) / (3 * (2 : ℝ) ^ (k - 1)) :=
  ⟨orig_one_way_lower_bound_pow_two hk hf0 hf2,
    fun _ hc ↦ orig_one_way_upper_bound_pow_two hk hf0 hf2 hc⟩

end Papers.arxiv_2404_02828
