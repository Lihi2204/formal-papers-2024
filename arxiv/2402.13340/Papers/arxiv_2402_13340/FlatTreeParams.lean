module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_13340.FlatTreeGeom

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FlatTree Arithmetic, Non-Collinearity, and Parameter Selection (Section 2)

2-adic arithmetic of `FlatTree` square centers, the non-collinearity theorem for Observation 3,
and existence of valid separation and triangle-blocking parameters `(ε, δ)` satisfying
Observations 1, 2, and 3 (`main.tex:270-280`).

## Main results

* `Papers.arxiv_2402_13340.xCoord_inj`, `Papers.arxiv_2402_13340.xCoord_surj`: bijection
  between pairs `(i, j)` and `{1, ..., 2^ℓ - 1}`.
* `Papers.arxiv_2402_13340.obs3_centers_noncollinear`: no three squares in the Observation 3
  configuration are collinear.
* `Papers.arxiv_2402_13340.exists_good_params`: existence of `(ε, δ)` satisfying the separation
  bounds and Observations 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Arithmetic and 2-Adic Geometry of FlatTree Centers -/

theorem xCoord_pos (i j : ℕ) : 1 ≤ xCoord i j := by
  simp only [xCoord_eq]
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  omega

theorem xCoord_lt {ℓ : ℕ} (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) :
    xCoord i.val j.val < 2 ^ ℓ := by
  simp only [xCoord_eq]
  have h1 : 2 ^ i.val + j.val * 2 ^ (i.val + 1) = 2 ^ i.val * (2 * j.val + 1) := by
    rw [pow_succ]; ring
  rw [h1]
  have h2 : 2 * j.val + 1 < 2 ^ (ℓ - i.val) := by
    have hsub : ℓ - i.val = (ℓ - 1 - i.val) + 1 := by omega
    rw [hsub, pow_succ]
    omega
  calc 2 ^ i.val * (2 * j.val + 1) < 2 ^ i.val * 2 ^ (ℓ - i.val) :=
        Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ = 2 ^ (i.val + (ℓ - i.val)) := (pow_add 2 _ _).symm
    _ = 2 ^ ℓ := by congr 1; omega

theorem xCoord_inj {i₁ j₁ i₂ j₂ : ℕ} (h : xCoord i₁ j₁ = xCoord i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hrew : ∀ i j, xCoord i j = 2 ^ i * (2 * j + 1) := fun i j ↦ by
    simp only [xCoord_eq]; rw [pow_succ]; ring
  rw [hrew, hrew] at h
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 2 ^ i₁ * (2 * j₁ + 1) = 2 ^ i₁ * (2 ^ (i₂ - i₁) * (2 * j₂ + 1)) := by
        rw [← mul_assoc, ← pow_add, show i₁ + (i₂ - i₁) = i₂ by omega]; exact h
      have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i₁) hd
      have heven : 2 ∣ 2 ^ (i₂ - i₁) * (2 * j₂ + 1) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rw [← hcancel] at heven
      omega
    · have hd : 2 ^ i₂ * (2 ^ (i₁ - i₂) * (2 * j₁ + 1)) = 2 ^ i₂ * (2 * j₂ + 1) := by
        rw [← mul_assoc, ← pow_add, show i₂ + (i₁ - i₂) = i₁ by omega]; exact h
      have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i₂) hd
      have heven : 2 ∣ 2 ^ (i₁ - i₂) * (2 * j₁ + 1) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rw [hcancel] at heven
      omega
  subst hi
  have hj := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i₁) h
  exact ⟨rfl, by omega⟩

theorem xCoord_surj {ℓ x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 2 ^ ℓ) :
    ∃ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))), xCoord i.val j.val = x := by
  -- Strong induction on `x`: pull out factors of 2.
  induction x using Nat.strong_induction_on generalizing ℓ with
  | ind x ih =>
    by_cases hodd : x % 2 = 1
    · have hℓ : 0 < ℓ := by
        by_contra h0
        have : ℓ = 0 := by omega
        subst this; simp at hx2; omega
      refine ⟨⟨0, hℓ⟩, ⟨x / 2, ?_⟩, ?_⟩
      · have : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
        simp only [Nat.sub_zero]
        omega
      · simp only [xCoord_eq]; simp; omega
    · have heven : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      have hx2_pos : 1 ≤ x / 2 := by omega
      have hℓ2 : 2 ≤ ℓ := by
        by_contra hlt
        have : ℓ = 0 ∨ ℓ = 1 := by omega
        rcases this with rfl | rfl <;> simp at hx2 <;> omega
      have hx2_lt : x / 2 < 2 ^ (ℓ - 1) := by
        have : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
        omega
      obtain ⟨i', j', heq⟩ := ih (x / 2) (by omega) hx2_pos hx2_lt
      refine ⟨⟨i'.val + 1, by omega⟩, ⟨j'.val, ?_⟩, ?_⟩
      · have : ℓ - 1 - (i'.val + 1) = (ℓ - 1) - 1 - i'.val := by omega
        rw [this]; exact j'.isLt
      · have h2 : xCoord (i'.val + 1) j'.val = 2 * xCoord i'.val j'.val := by
          simp only [xCoord_eq]; rw [pow_succ, pow_succ]; ring
        rw [h2, heq]; omega

theorem yHeight_bounds (i : ℕ) : (1 / 2 : ℝ) ≤ yHeight i ∧ yHeight i < 5 / 2 := by
  simp only [yHeight_eq]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hdiv : 2 / (2 : ℝ) ^ i ≤ 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have hdiv_pos : 0 < 2 / (2 : ℝ) ^ i := by positivity
  exact ⟨by linarith, by linarith⟩

theorem yHeight_strictMono : StrictMono yHeight := by
  intro a b hab
  simp only [yHeight_eq]
  have hlt : (2 : ℝ) ^ a < (2 : ℝ) ^ b := pow_lt_pow_right₀ (by norm_num) hab
  have hdiv : 2 / (2 : ℝ) ^ b < 2 / (2 : ℝ) ^ a :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hlt
  linarith

theorem yHeight_gap {ℓ : ℕ} {a b : Fin ℓ} (hab : a.val < b.val) :
    (2 : ℝ) / (2 : ℝ) ^ ℓ ≤ yHeight b.val - yHeight a.val := by
  simp only [yHeight_eq]
  have ha1 : a.val + 1 ≤ b.val := hab
  have h2b : (2 : ℝ) ^ (a.val + 1) ≤ (2 : ℝ) ^ b.val := pow_le_pow_right₀ (by norm_num) ha1
  have h2a_le : (2 : ℝ) ^ (a.val + 1) ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hstep : 2 / (2 : ℝ) ^ a.val - 2 / (2 : ℝ) ^ (a.val + 1) = 2 / (2 : ℝ) ^ (a.val + 1) := by
    rw [pow_succ]; field_simp; ring
  have hle1 : 2 / (2 : ℝ) ^ b.val ≤ 2 / (2 : ℝ) ^ (a.val + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2b
  have hle2 : 2 / (2 : ℝ) ^ ℓ ≤ 2 / (2 : ℝ) ^ (a.val + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2a_le
  linarith

theorem squareCenter_inj {ℓ : ℕ} {s₁ s₂ : SquareIdx ℓ}
    (h : squareCenter s₁ = squareCenter s₂) : s₁ = s₂ := by
  have hx := congr_arg (fun p : Point ↦ p 0) h
  have hy := congr_arg (fun p : Point ↦ p 1) h
  simp only [squareCenter_zero, squareCenter_one] at hx hy
  have hxn : xCoord s₁.height.val s₁.pos.val = xCoord s₂.height.val s₂.pos.val :=
    Nat.cast_injective hx
  obtain ⟨hi, hj⟩ := xCoord_inj hxn
  have htop : s₁.top = s₂.top := by
    cases h1 : s₁.top <;> cases h2 : s₂.top
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hy
      linarith [(yHeight_bounds s₁.height.val).1, (yHeight_bounds s₂.height.val).1]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hy
      linarith [(yHeight_bounds s₁.height.val).1, (yHeight_bounds s₂.height.val).1]
    · rfl
  rcases s₁ with ⟨t₁, i₁, j₁⟩
  rcases s₂ with ⟨t₂, i₂, j₂⟩
  simp only at htop hi hj
  subst htop
  have hi' : i₁ = i₂ := Fin.ext hi
  subst hi'
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  rfl

/-- Every non-collinearity needed for Observation 3 (`main.tex:278`): if `s₁` is at height `ℓ' ≥ 1`
and `s₂` is one of its four child squares at height `ℓ' - 1` in the same region, then NO third
distinct square `s₃` of height `≤ ℓ'` in the same region is collinear with `s₁` and `s₂`. -/
theorem obs3_centers_noncollinear {ℓ : ℕ} {s₁ s₂ s₃ : SquareIdx ℓ}
    (h1_pos : 0 < s₁.height.val)
    (h2_h : s₂.height.val = s₁.height.val - 1)
    (h2_j : s₂.pos.val = 2 * s₁.pos.val ∨ s₂.pos.val = 2 * s₁.pos.val + 1)
    (h3_h : s₃.height.val ≤ s₁.height.val)
    (h3_reg : xCoord s₁.height.val s₁.pos.val - 2 ^ s₁.height.val <
        xCoord s₃.height.val s₃.pos.val ∧
      xCoord s₃.height.val s₃.pos.val <
        xCoord s₁.height.val s₁.pos.val + 2 ^ s₁.height.val)
    (h31 : s₃ ≠ s₁) (h32 : s₃ ≠ s₂) :
    det2 (squareCenter s₂ - squareCenter s₁) (squareCenter s₃ - squareCenter s₁) ≠ 0 := by
  -- Note `x₁ - x₂ = ± 2^(ℓ' - 1)`. Shift horizontally by `x₀ = x₁ - 2^ℓ'` (a multiple of
  -- `2^(ℓ'+1)`).
  set ℓ' := s₁.height.val
  set x₁ := xCoord s₁.height.val s₁.pos.val
  set x₂ := xCoord s₂.height.val s₂.pos.val
  set x₃ := xCoord s₃.height.val s₃.pos.val
  have hx1_eq0 : (squareCenter s₁) 0 = (x₁ : ℝ) := squareCenter_zero s₁
  have hx2_eq0 : (squareCenter s₂) 0 = (x₂ : ℝ) := squareCenter_zero s₂
  have hx3_eq0 : (squareCenter s₃) 0 = (x₃ : ℝ) := squareCenter_zero s₃
  have h3_lo : x₁ - 2 ^ ℓ' < x₃ := h3_reg.1
  have h3_hi : x₃ < x₁ + 2 ^ ℓ' := h3_reg.2
  have hx₁_eq : x₁ = 2 ^ ℓ' + s₁.pos.val * 2 ^ (ℓ' + 1) := rfl
  have h2pow : 2 ^ ℓ' = 2 * 2 ^ (ℓ' - 1) := by
    conv_lhs => rw [show ℓ' = (ℓ' - 1) + 1 by omega, pow_succ, mul_comm]
  have hx₂_rel : x₂ + 2 ^ (ℓ' - 1) = x₁ ∨ x₂ = x₁ + 2 ^ (ℓ' - 1) := by
    rcases h2_j with hj | hj
    · left
      simp only [x₂, xCoord_eq, h2_h, hj, x₁]
      rw [show ℓ' - 1 + 1 = ℓ' by omega, pow_succ 2 ℓ']
      linarith
    · right
      simp only [x₂, xCoord_eq, h2_h, hj, x₁]
      rw [show ℓ' - 1 + 1 = ℓ' by omega, pow_succ 2 ℓ']
      linarith
  -- WLOG by vertical sign `s₁.top`: write signed y-coordinates using `σ₁ = ±1`.
  let σ₁ : ℝ := if s₁.top then 1 else -1
  have hσ₁_sq : σ₁ * σ₁ = 1 := by dsimp only [σ₁]; split_ifs <;> norm_num
  have hσ₁_ne : σ₁ ≠ 0 := by dsimp only [σ₁]; split_ifs <;> norm_num
  have hy₁ : (squareCenter s₁) 1 = σ₁ * yHeight ℓ' := by
    cases h : s₁.top <;> simp [squareCenter_one, σ₁, h, ℓ']
  have hy₂ : (squareCenter s₂) 1 = (if s₂.top = s₁.top then σ₁ else -σ₁) * yHeight (ℓ' - 1) := by
    cases h1 : s₁.top <;> cases h2 : s₂.top <;> simp [squareCenter_one, σ₁, h1, h2, h2_h, ℓ']
  have hy₃ : (squareCenter s₃) 1 = (if s₃.top =
    s₁.top then σ₁ else -σ₁) * yHeight s₃.height.val := by
    cases h1 : s₁.top <;> cases h3 : s₃.top <;> simp [squareCenter_one, σ₁, h1, h3]
  -- Also note `x₃ ≠ x₁` unless `s₃ = (!s₁.top, s₁.height, s₁.pos)` (same x, opposite y!).
  by_cases hx31 : x₃ = x₁
  · obtain ⟨hi, hj⟩ := xCoord_inj hx31
    have htop : s₃.top ≠ s₁.top := by
      intro htop
      apply h31
      rcases s₁ with ⟨t₁, i₁, j₁⟩
      rcases s₃ with ⟨t₃, i₃, j₃⟩
      simp only at htop hi hj
      subst htop
      have : i₃ = i₁ := Fin.ext hi
      subst this
      have : j₃ = j₁ := Fin.ext hj
      subst this; rfl
    intro hdet
    simp only [det2_apply, PiLp.sub_apply, hx1_eq0, hx2_eq0, hx3_eq0, hx31, sub_self, mul_zero,
      sub_zero, mul_eq_zero] at hdet
    rcases hdet with hx21 | hy31
    · have : (x₂ : ℝ) = (x₁ : ℝ) := by linarith
      have : x₂ = x₁ := Nat.cast_injective this
      have : 0 < 2 ^ (ℓ' - 1) := by positivity
      omega
    · simp only [squareCenter_one, hi] at hy31
      cases h1 : s₁.top <;> cases h3 : s₃.top <;> simp [h1, h3] at htop hy31 <;>
        linarith [(yHeight_bounds s₁.height.val).1]
  -- Similarly `x₃ ≠ x₂`: if `x₃ = x₂`, then `s₃` is the opposite square of `s₂`, so `y₃ = -y₂ ≠
  -- y₂`, giving `det2 = (x₂ - x₁) * (y₃ - y₂) ≠ 0`!
  by_cases hx32 : x₃ = x₂
  · obtain ⟨hi, hj⟩ := xCoord_inj hx32
    have htop : s₃.top ≠ s₂.top := by
      intro htop
      apply h32
      rcases s₂ with ⟨t₂, i₂, j₂⟩
      rcases s₃ with ⟨t₃, i₃, j₃⟩
      simp only at htop hi hj
      subst htop
      have : i₃ = i₂ := Fin.ext hi
      subst this
      have : j₃ = j₂ := Fin.ext hj
      subst this; rfl
    intro hdet
    have hfact : det2 (squareCenter s₂ - squareCenter s₁) (squareCenter s₃ - squareCenter s₁) =
        ((x₂ : ℝ) - (x₁ : ℝ)) * ((squareCenter s₃) 1 - (squareCenter s₂) 1) := by
      simp only [det2_apply, PiLp.sub_apply, hx1_eq0, hx2_eq0, hx3_eq0, hx32]; ring
    rw [hfact, mul_eq_zero] at hdet
    rcases hdet with hx21 | hy32
    · have hcast : (x₂ : ℝ) = (x₁ : ℝ) := by linarith
      have : x₂ = x₁ := Nat.cast_injective hcast
      have : 0 < 2 ^ (ℓ' - 1) := by positivity
      omega
    · simp only [squareCenter_one, hi] at hy32
      cases h2 : s₂.top <;> cases h3 : s₃.top <;> simp [h2, h3] at htop hy32 <;>
        linarith [(yHeight_bounds s₂.height.val).1]
  -- Now `x₃ ≠ x₁` and `x₃ ≠ x₂`, and `x₃` lies in `(x₁ - 2^ℓ', x₁ + 2^ℓ')`.
  -- Notice `s₃.height.val < ℓ'` (the only multiple of `2^ℓ'` in `(x₁ - 2^ℓ', x₁ + 2^ℓ')` is `x₁`!).
  have h3_lt : s₃.height.val < ℓ' := by
    by_contra hge
    have heq : s₃.height.val = ℓ' := by omega
    have hdiv : 2 ^ ℓ' ∣ x₃ := by
      simp only [x₃, xCoord_eq, heq, pow_succ]; exact ⟨1 + 2 * s₃.pos.val, by ring⟩
    have hdiv1 : 2 ^ ℓ' ∣ x₁ := by
      simp only [x₁, xCoord_eq, pow_succ]; exact ⟨1 + 2 * s₁.pos.val, by ring⟩
    rcases hdiv with ⟨q₃, hq₃⟩
    rcases hdiv1 with ⟨q₁, hq₁⟩
    have hp : 0 < 2 ^ ℓ' := by positivity
    have hlo_n : 2 ^ ℓ' * q₁ < 2 ^ ℓ' * q₃ + 2 ^ ℓ' := by
      have h1 := h3_lo; rw [hq₁, hq₃] at h1; omega
    have hhi_n : 2 ^ ℓ' * q₃ < 2 ^ ℓ' * q₁ + 2 ^ ℓ' := by
      have h2 := h3_hi; rw [hq₁, hq₃] at h2; omega
    have hq_eq : q₃ = q₁ := by nlinarith only [hlo_n, hhi_n, hp]
    exact hx31 (by rw [hq₃, hq₁, hq_eq])
  -- Split into Case A (`s₂.top = s₁.top`, same half-plane) and Case B (`s₂.top ≠ s₁.top`,
  -- opposite).
  have h2pow_real : (2 : ℝ) ^ ℓ' = 2 * (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h2pow
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ' - 1) := by positivity
  by_cases hsame : s₂.top = s₁.top
  · -- Case A: `s₂.top = s₁.top`. Every other `s₃` in the region lies strictly off line `s₁ s₂`.
    -- Signed distance from line `s₁ s₂`:
    -- Line value at `x₃`: `σ₁ * (5/2 - 2^(1-ℓ') + ((x₃ - x₁) / (x₂ - x₁)) * (-2^(1-ℓ')))`!
    -- Wait: `yHeight (ℓ' - 1) - yHeight ℓ' = - 2 / 2^ℓ'`.
    have hdy : yHeight (ℓ' - 1) - yHeight ℓ' = - 2 / (2 : ℝ) ^ ℓ' := by
      simp only [yHeight_eq]; rw [h2pow_real]; field_simp [hpow_pos.ne']; ring
    -- Since `x₂ - x₁ = ± 2^(ℓ'-1)` and `x₃ ∈ (x₁ - 2^ℓ', x₁ + 2^ℓ')`, we have `(x₃ - x₁) / (x₂ -
    -- x₁) ∈ (-2, 2)`.
    -- Wait: `y_line(x₃)` has `σ₁ * y_line(x₃) = yHeight ℓ' - (2 / 2^ℓ') * ((x₃ - x₁)/(x₂ - x₁))`.
    -- Actually check sign of `(x₃ - x₁)/(x₂ - x₁)`:
    -- - If `s₃.height = ℓ' - 1`: the ONLY other square at height `ℓ' - 1` in `(x₁ - 2^ℓ', x₁ +
    -- 2^ℓ')` is
    --   at `x₃ = 2*x₁ - x₂` (so `(x₃ - x₁)/(x₂ - x₁) = -1`), giving `σ₁ * y_line = 5/2 > yHeight
    -- (ℓ'-1)`!
    -- - If `s₃.height ≤ ℓ' - 2`: `yHeight s₃.height ≤ 5/2 - 8 / 2^ℓ'`, whereas `(x₃ - x₁)/(x₂ - x₁)
    -- < 2`,
    --   so `σ₁ * y_line > 5/2 - 2/2^ℓ' - 4/2^ℓ' = 5/2 - 6/2^ℓ' > 5/2 - 8/2^ℓ' ≥ yHeight s₃.height`!
    -- - If `s₃.top ≠ s₁.top`: `σ₁ * y₃ = - yHeight s₃.height ≤ -1/2`, whereas:
    --   - for `ℓ' ≥ 2`: `5/2 - 6/2^ℓ' ≥ 5/2 - 6/4 = 1 > -1/2`!
    --   - for `ℓ' = 1`: `x₃ ∈ (x₁ - 2, x₁ + 2)`, `x₃ ≠ x₁, x₂`, so `x₃ = 2*x₁ - x₂`,
    --     giving `σ₁ * y_line = 5/2 > -1/2`!
    intro hdet
    -- Factor out `σ₁` from `det2`.
    have hdet_eq :
        ((x₂ : ℝ) - (x₁ : ℝ)) * ((squareCenter s₃) 1 - (squareCenter s₁) 1) =
        ((x₃ : ℝ) - (x₁ : ℝ)) * ((squareCenter s₂) 1 - (squareCenter s₁) 1) := by
      simp only [det2_apply, PiLp.sub_apply, squareCenter_zero, squareCenter_one] at hdet
      simp only [squareCenter_one]; linarith
    rw [hy₁, hy₂, hy₃, hsame] at hdet_eq
    simp only [↓reduceIte] at hdet_eq
    have hcancel :
        ((x₂ : ℝ) - (x₁ : ℝ)) *
          ((if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val - yHeight ℓ') =
        ((x₃ : ℝ) - (x₁ : ℝ)) * (yHeight (ℓ' - 1) - yHeight ℓ') := by
      have h1 : σ₁ * (((x₂ : ℝ) - (x₁ : ℝ)) *
            ((if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val - yHeight ℓ')) =
          σ₁ * (((x₃ : ℝ) - (x₁ : ℝ)) * (yHeight (ℓ' - 1) - yHeight ℓ')) := by
        split_ifs at hdet_eq ⊢ <;> linarith only [hdet_eq]
      exact mul_left_cancel₀ hσ₁_ne h1
    rw [hdy] at hcancel
    -- Compute `r = ((x₃ : ℝ) - x₁) / (x₂ - x₁)`: strictly in `(-2, 2)`.
    have hx21_ne : (x₂ : ℝ) - (x₁ : ℝ) ≠ 0 := by
      rcases hx₂_rel with h | h
      · have : (x₂ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) = (x₁ : ℝ) := by exact_mod_cast h
        linarith only [this, hpow_pos]
      · have : (x₂ : ℝ) = (x₁ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h
        linarith only [this, hpow_pos]
    let r : ℝ := ((x₃ : ℝ) - (x₁ : ℝ)) / ((x₂ : ℝ) - (x₁ : ℝ))
    have hr_abs : |r| < 2 := by
      have hnum : |(x₃ : ℝ) - (x₁ : ℝ)| < (2 : ℝ) ^ ℓ' := by
        rw [abs_lt]
        have h1_nat : x₁ < x₃ + 2 ^ ℓ' := by omega
        have h1' : (x₁ : ℝ) < (x₃ : ℝ) + (2 : ℝ) ^ ℓ' := by exact_mod_cast h1_nat
        have h2 : (x₃ : ℝ) < (x₁ : ℝ) + (2 : ℝ) ^ ℓ' := by exact_mod_cast h3_hi
        exact ⟨by linarith only [h1'], by linarith only [h2]⟩
      have hden : |(x₂ : ℝ) - (x₁ : ℝ)| = (2 : ℝ) ^ (ℓ' - 1) := by
        rcases hx₂_rel with h | h
        · have : (x₂ : ℝ) - (x₁ : ℝ) = - (2 : ℝ) ^ (ℓ' - 1) := by
            have h' : (x₂ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) = (x₁ : ℝ) := by exact_mod_cast h
            linarith only [h']
          rw [this, abs_neg, abs_of_pos hpow_pos]
        · have : (x₂ : ℝ) - (x₁ : ℝ) = (2 : ℝ) ^ (ℓ' - 1) := by
            have h' : (x₂ : ℝ) = (x₁ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h
            linarith only [h']
          rw [this, abs_of_pos hpow_pos]
      rw [abs_div, hden, div_lt_iff₀ hpow_pos]
      linarith only [hnum, h2pow_real]
    have hy_line : (if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val =
        yHeight ℓ' + r * (- 2 / (2 : ℝ) ^ ℓ') := by
      have h1 : (if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val - yHeight ℓ' =
          r * (- 2 / (2 : ℝ) ^ ℓ') := by
        dsimp only [r]
        rw [div_mul_eq_mul_div, eq_div_iff hx21_ne]
        linarith only [hcancel]
      linarith only [h1]
    by_cases h3_top : s₃.height.val = ℓ' - 1
    · -- Only possible `x₃ ≠ x₂` at height `ℓ' - 1` in `(x₁ - 2^ℓ', x₁ + 2^ℓ')` has `r = -1`!
      have hx3_other : x₃ + x₂ = 2 * x₁ := by
        have hdiv3 : 2 ^ (ℓ' - 1) ∣ x₃ := by
          simp only [x₃, xCoord_eq, h3_top, pow_succ]; exact ⟨1 + 2 * s₃.pos.val, by ring⟩
        have hdiv1 : 2 ^ (ℓ' - 1) ∣ x₁ := by
          rw [hx₁_eq, pow_succ, h2pow]; exact ⟨2 + 4 * s₁.pos.val, by ring⟩
        rcases hdiv3 with ⟨q₃, hq₃⟩
        rcases hdiv1 with ⟨q₁, hq₁⟩
        have hq3_odd : q₃ % 2 = 1 := by
          have : x₃ = 2 ^ (ℓ' - 1) * (1 + 2 * s₃.pos.val) := by
            simp only [x₃, xCoord_eq, h3_top, pow_succ]; ring
          have : q₃ = 1 + 2 * s₃.pos.val :=
            Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (ℓ' - 1)) (hq₃.symm.trans this)
          omega
        have hq1_even : q₁ % 2 = 0 := by
          have : x₁ = 2 ^ (ℓ' - 1) * (2 + 4 * s₁.pos.val) := by
            rw [hx₁_eq, pow_succ, h2pow]; ring
          have : q₁ = 2 + 4 * s₁.pos.val :=
            Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (ℓ' - 1)) (hq₁.symm.trans this)
          omega
        have hp : 0 < 2 ^ (ℓ' - 1) := by positivity
        have hlo_n : 2 ^ (ℓ' - 1) * q₁ < 2 ^ (ℓ' - 1) * q₃ + 2 * 2 ^ (ℓ' - 1) := by
          have h1 := h3_reg.1; rw [hq₁, hq₃, h2pow] at h1; omega
        have hhi_n : 2 ^ (ℓ' - 1) * q₃ < 2 ^ (ℓ' - 1) * q₁ + 2 * 2 ^ (ℓ' - 1) := by
          have h2 := h3_reg.2; rw [hq₁, hq₃, h2pow] at h2; omega
        have hq_lo : q₁ < q₃ + 2 := by nlinarith only [hlo_n, hp]
        have hq_hi : q₃ < q₁ + 2 := by nlinarith only [hhi_n, hp]
        have hq_cases : q₃ = q₁ - 1 ∨ q₃ = q₁ + 1 := by omega
        have hminus1 : q₃ = q₁ - 1 → x₃ + 2 ^ (ℓ' - 1) = x₁ := fun hq ↦ by
          have hq1_pos : 1 ≤ q₁ := by omega
          rw [hq₃, hq₁, hq]
          calc 2 ^ (ℓ' - 1) * (q₁ - 1) + 2 ^ (ℓ' - 1) = 2 ^ (ℓ' - 1) * (q₁ - 1 + 1) := by ring
            _ = 2 ^ (ℓ' - 1) * q₁ := by rw [Nat.sub_add_cancel hq1_pos]
        have hplus1 : q₃ = q₁ + 1 → x₃ = x₁ + 2 ^ (ℓ' - 1) := fun hq ↦ by
          rw [hq₃, hq₁, hq]; ring
        rcases hx₂_rel with h | h <;> rcases hq_cases with hq | hq
        · exact absurd (by have := hminus1 hq; omega) hx32
        · have := hplus1 hq; omega
        · have := hminus1 hq; omega
        · exact absurd (by have := hplus1 hq; omega) hx32
      have hr_neg1 : r = -1 := by
        simp only [r]
        rw [div_eq_iff hx21_ne]
        have : (x₃ : ℝ) + (x₂ : ℝ) = 2 * (x₁ : ℝ) := by exact_mod_cast hx3_other
        linarith
      rw [hr_neg1] at hy_line
      have hrhs : yHeight ℓ' + (-1) * (-2 / (2 : ℝ) ^ ℓ') = 5 / 2 := by
        simp only [yHeight_eq]; ring
      rw [hrhs] at hy_line
      split_ifs at hy_line
      · linarith [(yHeight_bounds s₃.height.val).2]
      · linarith [(yHeight_bounds s₃.height.val).1]
    · -- `s₃.height.val ≤ ℓ' - 2`, so `ℓ' ≥ 2`.
      have hℓ'2 : 2 ≤ ℓ' := by omega
      have h3_le : s₃.height.val ≤ ℓ' - 2 := by omega
      have hpow_le : (2 : ℝ) ^ s₃.height.val ≤ (2 : ℝ) ^ (ℓ' - 2) :=
        pow_le_pow_right₀ (by norm_num) h3_le
      have hpow4 : (2 : ℝ) ^ ℓ' = 4 * (2 : ℝ) ^ (ℓ' - 2) := by
        conv_lhs => rw [show ℓ' = (ℓ' - 2) + 2 by omega, pow_add]
        norm_num; ring
      have hy3_ub : yHeight s₃.height.val ≤ 5 / 2 - 8 / (2 : ℝ) ^ ℓ' := by
        simp only [yHeight_eq]
        have hdiv : 2 / (2 : ℝ) ^ (ℓ' - 2) ≤ 2 / (2 : ℝ) ^ s₃.height.val :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
        have h4 : 8 / (2 : ℝ) ^ ℓ' = 2 / (2 : ℝ) ^ (ℓ' - 2) := by
          rw [hpow4]; field_simp; ring
        linarith
      have hline_lb : 5 / 2 - 6 / (2 : ℝ) ^ ℓ' < yHeight ℓ' + r * (-2 / (2 : ℝ) ^ ℓ') := by
        simp only [yHeight_eq]
        have hr2 : r < 2 := (abs_lt.mp hr_abs).2
        have hpos : (0 : ℝ) < 2 / (2 : ℝ) ^ ℓ' := by positivity
        have h6 : 6 / (2 : ℝ) ^ ℓ' = 3 * (2 / (2 : ℝ) ^ ℓ') := by ring
        have hneg : -2 / (2 : ℝ) ^ ℓ' = -(2 / (2 : ℝ) ^ ℓ') := by ring
        nlinarith only [hr2, hpos, h6, hneg]
      have h2ℓ'_ge : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ' := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ ℓ' := pow_le_pow_right₀ (by norm_num) hℓ'2
      split_ifs at hy_line
      · have hpos : 0 < 2 / (2 : ℝ) ^ ℓ' := by positivity
        have h86 : 8 / (2 : ℝ) ^ ℓ' - 6 / (2 : ℝ) ^ ℓ' = 2 / (2 : ℝ) ^ ℓ' := by ring
        linarith only [hy3_ub, hline_lb, hy_line, h86, hpos]
      · have h1 : (1 : ℝ) ≤ 5 / 2 - 6 / (2 : ℝ) ^ ℓ' := by
          have : 6 / (2 : ℝ) ^ ℓ' ≤ 6 / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2ℓ'_ge
          linarith only [this]
        linarith only [hy_line, hline_lb, h1, (yHeight_bounds s₃.height.val).1]
  · -- Case B: `s₂.top ≠ s₁.top` (opposite half-planes!). Use the 2-adic valuation proof!
    intro hdet
    have hdet_eq :
        ((x₂ : ℝ) - (x₁ : ℝ)) * ((squareCenter s₃) 1 - (squareCenter s₁) 1) =
        ((x₃ : ℝ) - (x₁ : ℝ)) * ((squareCenter s₂) 1 - (squareCenter s₁) 1) := by
      simp only [det2_apply, PiLp.sub_apply, squareCenter_zero, squareCenter_one] at hdet
      simp only [squareCenter_one]; linarith
    rw [hy₁, hy₂, hy₃, ite_eq_right_iff.mpr (fun h ↦ absurd h hsame)] at hdet_eq
    have hcancel :
        ((x₂ : ℝ) - (x₁ : ℝ)) *
          ((if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val - yHeight ℓ') =
        ((x₃ : ℝ) - (x₁ : ℝ)) * (- yHeight (ℓ' - 1) - yHeight ℓ') := by
      have h1 : σ₁ * (((x₂ : ℝ) - (x₁ : ℝ)) *
            ((if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val - yHeight ℓ')) =
          σ₁ * (((x₃ : ℝ) - (x₁ : ℝ)) * (- yHeight (ℓ' - 1) - yHeight ℓ')) := by
        split_ifs at hdet_eq ⊢ <;> linarith only [hdet_eq]
      exact mul_left_cancel₀ hσ₁_ne h1
    -- Note `-yHeight (ℓ'-1) - yHeight ℓ' = -(5 - 6 / 2^ℓ') < 0`.
    have hdy_neg : - yHeight (ℓ' - 1) - yHeight ℓ' = - (5 - 6 / (2 : ℝ) ^ ℓ') := by
      simp only [yHeight_eq]; rw [h2pow_real]; field_simp [hpow_pos.ne']; ring
    -- First show `x₃` MUST lie strictly between `x₁` and `x₂`!
    -- Indeed, `y₃' = ± yHeight s₃.height` satisfies `- yHeight (ℓ' - 1) ≤ y₃' ≤ yHeight (ℓ' - 1) <
    -- yHeight ℓ'`,
    -- so `0 < yHeight ℓ' - y₃' ≤ yHeight ℓ' + yHeight (ℓ' - 1)`, forcing `0 < (x₃ - x₁) / (x₂ - x₁)
    -- ≤ 1`!
    have hy3_le_prev : yHeight s₃.height.val ≤ yHeight (ℓ' - 1) := by
      rcases eq_or_lt_of_le (show s₃.height.val ≤ ℓ' - 1 by omega) with h | h
      · rw [h]
      · exact (yHeight_strictMono h).le
    have hy_prev_lt : yHeight (ℓ' - 1) < yHeight ℓ' := yHeight_strictMono (by omega)
    have hdiff_pos : 0 < yHeight ℓ' - (if s₃.top =
      s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val := by
      split_ifs
      · linarith
      · linarith [(yHeight_bounds s₃.height.val).1, (yHeight_bounds ℓ').1]
    have hdiff_le : yHeight ℓ' - (if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight s₃.height.val ≤
        yHeight ℓ' + yHeight (ℓ' - 1) := by
      split_ifs
      · linarith [(yHeight_bounds s₃.height.val).1, (yHeight_bounds (ℓ' - 1)).1]
      · linarith
    have hsum_pos : 0 < yHeight ℓ' + yHeight (ℓ' - 1) := by
      linarith [(yHeight_bounds ℓ').1, (yHeight_bounds (ℓ' - 1)).1]
    -- Therefore `0 < (x₃ - x₁) / (x₂ - x₁) ≤ 1`, and since `x₃ ≠ x₂`, STRICTLY `< 1`!
    have hstrict_between :
        (x₂ < x₃ ∧ x₃ < x₁) ∨ (x₁ < x₃ ∧ x₃ < x₂) := by
      rcases hx₂_rel with h | h
      · left
        have hx21_neg : (x₂ : ℝ) - (x₁ : ℝ) < 0 := by
          have : (x₂ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) = (x₁ : ℝ) := by exact_mod_cast h
          linarith only [this, hpow_pos]
        have hx31_neg : (x₃ : ℝ) - (x₁ : ℝ) < 0 := by
          nlinarith only [hcancel, hx21_neg, hdiff_pos, hsum_pos]
        have hx32_ge : (x₂ : ℝ) ≤ (x₃ : ℝ) := by
          nlinarith only [hcancel, hx21_neg, hdiff_pos, hdiff_le, hsum_pos]
        have hx31_nat : x₃ < x₁ := by
          exact_mod_cast (by linarith only [hx31_neg] : (x₃ : ℝ) < (x₁ : ℝ))
        have hx23_nat : x₂ ≤ x₃ := by exact_mod_cast hx32_ge
        exact ⟨lt_of_le_of_ne hx23_nat (Ne.symm hx32), hx31_nat⟩
      · right
        have hx21_pos : 0 < (x₂ : ℝ) - (x₁ : ℝ) := by
          have : (x₂ : ℝ) = (x₁ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h
          linarith only [this, hpow_pos]
        have hx31_pos : 0 < (x₃ : ℝ) - (x₁ : ℝ) := by
          nlinarith only [hcancel, hx21_pos, hdiff_pos, hsum_pos]
        have hx32_le : (x₃ : ℝ) ≤ (x₂ : ℝ) := by
          nlinarith only [hcancel, hx21_pos, hdiff_pos, hdiff_le, hsum_pos]
        have hx13_nat : x₁ < x₃ := by
          exact_mod_cast (by linarith only [hx31_pos] : (x₁ : ℝ) < (x₃ : ℝ))
        have hx32_nat : x₃ ≤ x₂ := by exact_mod_cast hx32_le
        exact ⟨hx13_nat, lt_of_le_of_ne hx32_nat hx32⟩
    -- Since `|x₃ - x₁| < |x₂ - x₁| = 2^(ℓ'-1)`, we MUST have `ℓ' ≥ 2` and `s₃.height.val ≤ ℓ' - 2`!
    have hd_nat_lt : (if x₃ < x₁ then x₁ - x₃ else x₃ - x₁) < 2 ^ (ℓ' - 1) := by
      rcases hstrict_between with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h2, ↓reduceIte]; rcases hx₂_rel with h | h <;> omega
      · simp only [show ¬ x₃ < x₁ by omega, ↓reduceIte]; rcases hx₂_rel with h | h <;> omega
    have hℓ'2 : 2 ≤ ℓ' := by
      by_contra hlt
      have h1 : ℓ' = 1 := by omega
      rw [h1] at hd_nat_lt
      simp only [Nat.sub_self, pow_zero] at hd_nat_lt
      rcases hstrict_between with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · simp only [h2', ↓reduceIte] at hd_nat_lt; omega
      · simp only [show ¬ x₃ < x₁ by omega, ↓reduceIte] at hd_nat_lt; omega
    have h3_le2 : s₃.height.val ≤ ℓ' - 2 := by
      by_contra hgt
      have h3_eq : s₃.height.val = ℓ' - 1 := by omega
      have hdiv3 : 2 ^ (ℓ' - 1) ∣ x₃ := by
        simp only [x₃, xCoord_eq, h3_eq, pow_succ]; exact ⟨1 + 2 * s₃.pos.val, by ring⟩
      have hdiv1 : 2 ^ (ℓ' - 1) ∣ x₁ := by
        rw [hx₁_eq, pow_succ, h2pow]; exact ⟨2 + 4 * s₁.pos.val, by ring⟩
      rcases hstrict_between with ⟨_, hlt⟩ | ⟨hlt, _⟩
      · have hd_div : 2 ^ (ℓ' - 1) ∣ (x₁ - x₃) := Nat.dvd_sub hdiv1 hdiv3
        have hd_pos : 0 < x₁ - x₃ := by omega
        have hd_ge := Nat.le_of_dvd hd_pos hd_div
        simp [hlt] at hd_nat_lt; omega
      · have hd_div : 2 ^ (ℓ' - 1) ∣ (x₃ - x₁) := Nat.dvd_sub hdiv3 hdiv1
        have hd_pos : 0 < x₃ - x₁ := by omega
        have hd_ge := Nat.le_of_dvd hd_pos hd_div
        simp [show ¬ x₃ < x₁ by omega] at hd_nat_lt; omega
    -- Now clear all denominators in `hcancel` by multiplying by `2^(ℓ' - 1)` and derive `even =
    -- odd` in `ℤ`!
    -- Let `d = |x₃ - x₁| = 2^i * m` with `i = s₃.height.val ≤ ℓ' - 2` and `m` ODD!
    set i := s₃.height.val
    let d : ℕ := if x₃ < x₁ then x₁ - x₃ else x₃ - x₁
    have hd_sign : ((x₃ : ℝ) - (x₁ : ℝ)) / ((x₂ : ℝ) - (x₁ : ℝ)) =
      (d : ℝ) / (2 : ℝ) ^ (ℓ' - 1) := by
      rcases hstrict_between with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx₂_rel with h | h
      · simp only [d, h2, ↓reduceIte]
        have hx21 : (x₂ : ℝ) - (x₁ : ℝ) = - (2 : ℝ) ^ (ℓ' - 1) := by
          have : (x₂ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) = (x₁ : ℝ) := by exact_mod_cast h
          linarith
        have hx31 : (x₃ : ℝ) - (x₁ : ℝ) = - ((x₁ - x₃ : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h2)]; ring
        rw [hx21, hx31, neg_div_neg_eq]
      · omega
      · omega
      · simp only [d, show ¬ x₃ < x₁ by omega, ↓reduceIte]
        have hx21 : (x₂ : ℝ) - (x₁ : ℝ) = (2 : ℝ) ^ (ℓ' - 1) := by
          have : (x₂ : ℝ) = (x₁ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h
          linarith
        have hx31 : (x₃ : ℝ) - (x₁ : ℝ) = ((x₃ - x₁ : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt h1)]
        rw [hx21, hx31]
    have hd_fact : ∃ m : ℕ, d = 2 ^ i * m ∧ m % 2 = 1 := by
      have hx1_f : x₁ = 2 ^ i * (2 ^ (ℓ' - i) * (2 * s₁.pos.val + 1)) := by
        simp only [x₁, xCoord_eq, pow_succ]
        have : 2 ^ ℓ' = 2 ^ i * 2 ^ (ℓ' - i) := by rw [← pow_add, show i + (ℓ' - i) = ℓ' by omega]
        rw [this]; ring
      have hx3_f : x₃ = 2 ^ i * (2 * s₃.pos.val + 1) := by
        simp only [x₃, xCoord_eq, pow_succ]; ring
      have heven_lhs : 2 ∣ 2 ^ (ℓ' - i) * (2 * s₁.pos.val + 1) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rcases heven_lhs with ⟨q, hq⟩
      by_cases hlt : x₃ < x₁
      · refine ⟨2 * q - (2 * s₃.pos.val + 1), ?_, ?_⟩
        · simp only [d, hlt, ↓reduceIte]
          rw [hx1_f, hx3_f, hq, ← Nat.mul_sub]
        · have : 2 * s₃.pos.val + 1 < 2 * q := by
            have := hlt; rw [hx1_f, hx3_f, hq] at this
            exact Nat.lt_of_mul_lt_mul_left this
          omega
      · refine ⟨(2 * s₃.pos.val + 1) - 2 * q, ?_, ?_⟩
        · simp only [d, hlt, ↓reduceIte]
          rw [hx1_f, hx3_f, hq, ← Nat.mul_sub]
        · have : 2 * q < 2 * s₃.pos.val + 1 := by
            have : x₁ < x₃ := by rcases hstrict_between with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
            rw [hx1_f, hx3_f, hq] at this
            exact Nat.lt_of_mul_lt_mul_left this
          omega
    obtain ⟨m, hd_eq, hm_odd⟩ := hd_fact
    -- Rewrite `hcancel` as `yHeight ℓ' - (± yHeight i) = (d / 2^(ℓ'-1)) * (5 - 6 / 2^ℓ')`,
    -- multiply by `2^(2*ℓ' - 2 - i)`: LHS is EVEN (`∈ 2ℤ`), RHS is `(5 * 2^(ℓ'-1) - 3) * m` which
    -- is ODD!
    have hx21_ne : (x₂ : ℝ) - (x₁ : ℝ) ≠ 0 := by
      rcases hx₂_rel with h | h
      · have : (x₂ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) = (x₁ : ℝ) := by exact_mod_cast h
        linarith
      · have : (x₂ : ℝ) = (x₁ : ℝ) + (2 : ℝ) ^ (ℓ' - 1) := by exact_mod_cast h
        linarith
    have hreal_eq :
        yHeight ℓ' - (if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight i =
        ((d : ℝ) / (2 : ℝ) ^ (ℓ' - 1)) * (5 - 6 / (2 : ℝ) ^ ℓ') := by
      rw [← hd_sign]
      have h1 := congr_arg (· / ((x₂ : ℝ) - (x₁ : ℝ))) hcancel
      rw [hdy_neg] at h1
      field_simp [hx21_ne] at h1 ⊢
      linarith
    -- Multiply both sides by `(2 : ℝ) ^ (2 * ℓ' - 2 - i)` and cast to `ℤ`.
    set E := 2 * ℓ' - 2 - i
    have hE_ge_ℓ' : ℓ' ≤ E := by omega
    have hE_ge_i : i + 1 ≤ E := by omega
    have hE_eq : (2 : ℝ) ^ E * (2 : ℝ) ^ i = (2 : ℝ) ^ (ℓ' - 1) * (2 : ℝ) ^ (ℓ' - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hmult := congr_arg (fun z : ℝ ↦ (2 : ℝ) ^ E * z) hreal_eq
    have hrhs_simp :
        (2 : ℝ) ^ E * (((d : ℝ) / (2 : ℝ) ^ (ℓ' - 1)) * (5 - 6 / (2 : ℝ) ^ ℓ')) =
        ((m * (5 * 2 ^ (ℓ' - 1) - 3) : ℕ) : ℝ) := by
      have hd_r : (d : ℝ) = (2 : ℝ) ^ i * (m : ℝ) := by exact_mod_cast hd_eq
      have h5_ge : 3 ≤ 5 * 2 ^ (ℓ' - 1) := by
        have : 2 ≤ 2 ^ (ℓ' - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (ℓ' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hd_r, Nat.cast_mul, Nat.cast_sub h5_ge]
      push_cast
      rw [h2pow_real]
      have h1 : (2 : ℝ) ^ E * ((2 : ℝ) ^ i * (m : ℝ)) =
          (2 : ℝ) ^ (ℓ' - 1) * (2 : ℝ) ^ (ℓ' - 1) * (m : ℝ) := by
        linear_combination (m : ℝ) * hE_eq
      field_simp [hpow_pos.ne']
      linear_combination 2 * (5 * (2 : ℝ) ^ (ℓ' - 1) - 3) * h1
    have hlhs_int : ∃ K : ℤ,
        (2 : ℝ) ^ E * (yHeight ℓ' - (if s₃.top = s₁.top then (1 : ℝ) else -1) * yHeight i) =
        ((2 * K : ℤ) : ℝ) := by
      let a₁ : ℤ := (2 : ℤ) ^ (E - 2) * 5 - (2 : ℤ) ^ (E - ℓ')
      let a₂ : ℤ := (2 : ℤ) ^ (E - 2) * 5 - (2 : ℤ) ^ (E - i)
      refine ⟨if s₃.top = s₁.top then a₁ - a₂ else a₁ + a₂, ?_⟩
      have hE2 : (2 : ℝ) ^ E = 4 * (2 : ℝ) ^ (E - 2) := by
        have h1 : (2 : ℝ) ^ E = (2 : ℝ) ^ (E - 2) * (2 : ℝ) ^ 2 := by
          rw [← pow_add, show E - 2 + 2 = E by omega]
        rw [h1]; ring
      have hEℓ' : (2 : ℝ) ^ E = (2 : ℝ) ^ (E - ℓ') * (2 : ℝ) ^ ℓ' := by
        rw [← pow_add, show E - ℓ' + ℓ' = E by omega]
      have hEi : (2 : ℝ) ^ E = (2 : ℝ) ^ (E - i) * (2 : ℝ) ^ i := by
        rw [← pow_add, show E - i + i = E by omega]
      have hterm1 : (2 : ℝ) ^ E * yHeight ℓ' = (2 : ℝ) * (a₁ : ℝ) := by
        simp only [yHeight_eq]
        simp only [a₁, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        have hposℓ : (2 : ℝ) ^ ℓ' ≠ 0 := by positivity
        field_simp [hposℓ]
        linear_combination 5 * (2 : ℝ) ^ ℓ' * hE2 - 4 * hEℓ'
      have hterm2 : (2 : ℝ) ^ E * yHeight i = (2 : ℝ) * (a₂ : ℝ) := by
        simp only [yHeight_eq]
        simp only [a₂, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        have hposi : (2 : ℝ) ^ i ≠ 0 := by positivity
        field_simp [hposi]
        linear_combination 5 * (2 : ℝ) ^ i * hE2 - 4 * hEi
      split_ifs <;> push_cast <;> linarith only [hterm1, hterm2]
    obtain ⟨K, hK⟩ := hlhs_int
    rw [hK, hrhs_simp] at hmult
    have hint : (2 * K : ℤ) = ((m * (5 * 2 ^ (ℓ' - 1) - 3) : ℕ) : ℤ) := by
      exact_mod_cast hmult
    have hodd_rhs : (m * (5 * 2 ^ (ℓ' - 1) - 3)) % 2 = 1 := by
      have h2even : 2 ∣ 2 ^ (ℓ' - 1) := dvd_pow_self 2 (by omega)
      rcases h2even with ⟨q, hq⟩
      have h5odd : (5 * 2 ^ (ℓ' - 1) - 3) % 2 = 1 := by
        rw [hq]
        have : 1 ≤ q := by
          have : 0 < 2 ^ (ℓ' - 1) := by positivity
          omega
        omega
      rw [Nat.mul_mod, hm_odd, h5odd]
    omega

/-! ### Choosing `(ε, δ)` for Fixed `ℓ` and Verifying Structural Properties -/

/-- Valid separation and triangle-blocking parameter constraints for `FlatTree(ℓ, ε, δ)`. -/
theorem exists_good_params (ℓ : ℕ) :
    ∃ ε δ : ℝ, 0 < δ ∧ δ < ε ∧
      ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) ∧
      δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)) ∧
      -- Observation 1 (`main.tex:272`): distinct `s₁, s₂` on same layer and `s₃` on another layer.
      (∀ s₁ s₂ s₃ : SquareIdx ℓ,
        s₁.top = s₂.top → s₁.height = s₂.height → s₁.pos.val < s₂.pos.val →
        (s₃.top ≠ s₁.top ∨ s₃.height ≠ s₁.height) →
        ∀ p₁ p₂ p₃ : Point,
          dist p₁ (squareCenter s₁) < δ / 2 →
          dist p₂ (squareCenter s₂) < δ / 2 →
          dist p₃ (squareCenter s₃) < δ / 2 →
          ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point)) ∧
      -- Observation 2 (`main.tex:275`): opposing `s₁, s₂` and any third `s₃`.
      (∀ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) (s₃ : SquareIdx ℓ),
        s₃ ≠ ⟨true, i, j⟩ → s₃ ≠ ⟨false, i, j⟩ →
        ∀ p₁ p₂ p₃ : Point,
          dist p₁ (squareCenter ⟨true, i, j⟩) < δ / 2 →
          dist p₂ (squareCenter ⟨false, i, j⟩) < δ / 2 →
          dist p₃ (squareCenter s₃) < δ / 2 →
          ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point)) ∧
      -- Observation 3 (`main.tex:278`): `s₁` at `ℓ' > 0`, child `s₂` at `ℓ' - 1`, `s₃` in region.
      (∀ s₁ s₂ s₃ : SquareIdx ℓ,
        0 < s₁.height.val →
        s₂.height.val = s₁.height.val - 1 →
        (s₂.pos.val = 2 * s₁.pos.val ∨ s₂.pos.val = 2 * s₁.pos.val + 1) →
        s₃.height.val ≤ s₁.height.val →
        xCoord s₁.height.val s₁.pos.val - 2 ^ s₁.height.val <
          xCoord s₃.height.val s₃.pos.val →
        xCoord s₃.height.val s₃.pos.val <
          xCoord s₁.height.val s₁.pos.val + 2 ^ s₁.height.val →
        s₃ ≠ s₁ → s₃ ≠ s₂ →
        ∀ p₁ p₂ p₃ : Point,
          dist p₁ (squareCenter s₁) < δ / 2 →
          dist p₂ (squareCenter s₂) < δ / 2 →
          dist p₃ (squareCenter s₃) < δ / 2 →
          ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point)) := by
  -- Collect all non-collinear triples `(s₁, s₂, s₃)` of `SquareIdx ℓ` where `s₂ ∈ squareNeighbors
  -- s₁`
  -- (for Obs 2 & Obs 3) AND all Obs-1 triples `(s₁, s₂, s₃)` (where we use `s₁`'s right sibling or
  -- `s₂`'s left sibling — actually just directly take the finite set of all non-collinear triples
  -- `(a, b, c) : SquareIdx ℓ × SquareIdx ℓ × SquareIdx ℓ`!).
  classical
  let triples := (Finset.univ : Finset (SquareIdx ℓ × SquareIdx ℓ × SquareIdx ℓ)).filter fun t ↦
    det2 (squareCenter t.2.1 - squareCenter t.1) (squareCenter t.2.2 - squareCenter t.1) ≠ 0
  have htri : ∀ t ∈ triples,
      ∃ (σ : Bool) (ε₀ : ℝ), 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < ε ∧
            ∀ δ : ℝ, 0 < δ → δ < δ₀ →
              ∀ p₁ p₂ p₃ : Point,
                dist p₁ (squareCenter t.1) < δ / 2 →
                dist p₂ (squareCenter t.2.1) < δ / 2 →
                dist p₃ (squareCenter t.2.2) < δ / 2 →
                outerTangentSqPt ε δ (squareCenter t.1) (squareCenter t.2.1) σ ∈
                  convexHull ℝ ({p₁, p₂, p₃} : Set Point) :=
    fun t ht ↦ outerTangentSqPt_mem_triangle (Finset.mem_filter.mp ht).2
  choose σ_of ε₀_of hε₀_pos hδ_fn using fun t : {x // x ∈ triples} ↦ htri t.1 t.2
  -- Pick `ε` smaller than `1 / (64 * 2^(2ℓ))` and all `ε₀_of t`.
  let epsList : Finset ℝ := insert (1 / (64 * (2 : ℝ) ^ (2 * ℓ))) (triples.attach.image ε₀_of)
  have heps_ne : epsList.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let ε_bound := epsList.min' heps_ne
  have hε_bound_pos : 0 < ε_bound := by
    change 0 < epsList.min' heps_ne
    have hmem := Finset.min'_mem epsList heps_ne
    rcases Finset.mem_insert.mp hmem with heq | himg
    · rw [heq]; positivity
    · rcases Finset.mem_image.mp himg with ⟨t, _, heq⟩
      rw [← heq]; exact hε₀_pos t
  let ε := ε_bound / 2
  have hε_pos : 0 < ε := half_pos hε_bound_pos
  have hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) := by
    have hle : ε_bound ≤ 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) :=
      Finset.min'_le epsList _ (Finset.mem_insert_self _ _)
    dsimp only [ε]; linarith
  have hε_lt_all : ∀ t : {x // x ∈ triples}, ε < ε₀_of t := fun t ↦ by
    have hle : ε_bound ≤ ε₀_of t :=
      Finset.min'_le epsList _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩))
    dsimp only [ε]; linarith
  -- Now pick `δ` smaller than `ε / (64 * 2^(2ℓ))` and all `δ₀_of t` for this fixed `ε`.
  choose δ₀_of hδ₀_pos hδ₀_lt hδ_works using fun t : {x // x ∈ triples} ↦
    hδ_fn t ε hε_pos (hε_lt_all t)
  let delList : Finset ℝ := insert (ε / (64 * (2 : ℝ) ^ (2 * ℓ))) (triples.attach.image δ₀_of)
  have hdel_ne : delList.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let δ_bound := delList.min' hdel_ne
  have hδ_bound_pos : 0 < δ_bound := by
    change 0 < delList.min' hdel_ne
    have hmem := Finset.min'_mem delList hdel_ne
    rcases Finset.mem_insert.mp hmem with heq | himg
    · rw [heq]; positivity
    · rcases Finset.mem_image.mp himg with ⟨t, _, heq⟩
      rw [← heq]; exact hδ₀_pos t
  let δ := δ_bound / 2
  have hδ_pos : 0 < δ := half_pos hδ_bound_pos
  have hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)) := by
    have hle : δ_bound ≤ ε / (64 * (2 : ℝ) ^ (2 * ℓ)) :=
      Finset.min'_le delList _ (Finset.mem_insert_self _ _)
    dsimp only [δ]; linarith
  have hδε : δ < ε := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
    have : ε / (64 * (2 : ℝ) ^ (2 * ℓ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hδ_lt_all : ∀ t : {x // x ∈ triples}, δ < δ₀_of t := fun t ↦ by
    have hle : δ_bound ≤ δ₀_of t :=
      Finset.min'_le delList _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩))
    dsimp only [δ]; linarith
  -- Helper: if `nb ∈ squareNeighbors s₁` and `(s₁, nb, s₃)` is non-collinear, the tangent point is
  -- blue!
  have hblue_of_nb : ∀ (s₁ nb s₃ : SquareIdx ℓ), nb ∈ squareNeighbors s₁ →
      det2 (squareCenter nb - squareCenter s₁) (squareCenter s₃ - squareCenter s₁) ≠ 0 →
      ∀ p₁ p₂ p₃ : Point,
        dist p₁ (squareCenter s₁) < δ / 2 →
        dist p₂ (squareCenter nb) < δ / 2 →
        dist p₃ (squareCenter s₃) < δ / 2 →
        ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
    intro s₁ nb s₃ hnb hnc p₁ p₂ p₃ hp₁ hp₂ hp₃
    have ht_mem : (s₁, nb, s₃) ∈ triples :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩
    let t : {x // x ∈ triples} := ⟨(s₁, nb, s₃), ht_mem⟩
    refine ⟨outerTangentSqPt ε δ (squareCenter s₁) (squareCenter nb) (σ_of t), ?_,
      hδ_works t δ hδ_pos (hδ_lt_all t) p₁ p₂ p₃ hp₁ hp₂ hp₃⟩
    rw [mem_flatTreeBlueSet_iff]
    exact ⟨s₁, mem_flatTreeBlueAt_iff.mpr ⟨nb, hnb, σ_of t, rfl⟩⟩
  refine ⟨ε, δ, hδ_pos, hδε, hε_small, hδ_small, ?_, ?_, ?_⟩
  · -- Observation 1: `s₁, s₂` on same layer (`s₁.pos < s₂.pos`), `s₃` on different layer.
    intro s₁ s₂ s₃ htop hh hpos hdiff p₁ p₂ p₃ hp₁ hp₂ hp₃
    have hnb_lt : s₁.pos.val + 1 < 2 ^ (ℓ - 1 - s₁.height.val) := by
      have h2 : s₂.pos.val < 2 ^ (ℓ - 1 - s₁.height.val) := by
        have hlt := s₂.pos.isLt
        have heq : s₁.height.val = s₂.height.val := congr_arg Fin.val hh
        rw [heq]; exact hlt
      omega
    let nb : SquareIdx ℓ := ⟨s₁.top, s₁.height, ⟨s₁.pos.val + 1, hnb_lt⟩⟩
    have hnb_mem : nb ∈ squareNeighbors s₁ := mem_squareNeighbors_rightSib s₁ hnb_lt
    have hnc :
        det2 (squareCenter s₂ - squareCenter s₁) (squareCenter s₃ - squareCenter s₁) ≠ 0 := by
      have hy12 : (squareCenter s₂) 1 = (squareCenter s₁) 1 := by
        simp [squareCenter_one, htop, hh]
      have hx12 : (squareCenter s₁) 0 < (squareCenter s₂) 0 := by
        simp only [squareCenter_zero, xCoord_eq, hh]
        have hlt : s₁.pos.val < s₂.pos.val := hpos
        have : s₁.pos.val * 2 ^ (s₂.height.val + 1) < s₂.pos.val * 2 ^ (s₂.height.val + 1) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        exact_mod_cast (by omega : 2 ^ s₂.height.val + s₁.pos.val * 2 ^ (s₂.height.val + 1) <
          2 ^ s₂.height.val + s₂.pos.val * 2 ^ (s₂.height.val + 1))
      have hy13 : (squareCenter s₃) 1 ≠ (squareCenter s₁) 1 := by
        intro heq
        simp only [squareCenter_one] at heq
        rcases hdiff with htn | hhn
        · cases h1 : s₁.top <;> cases h3 : s₃.top <;> simp [h1, h3] at htn heq <;>
            linarith [(yHeight_bounds s₁.height.val).1, (yHeight_bounds s₃.height.val).1]
        · cases h1 : s₁.top <;> cases h3 : s₃.top <;>
            simp only [h1, h3, Bool.false_eq_true, ↓reduceIte] at heq
          · exact hhn (Fin.ext (yHeight_strictMono.injective (by linarith)))
          · linarith [(yHeight_bounds s₁.height.val).1, (yHeight_bounds s₃.height.val).1]
          · linarith [(yHeight_bounds s₁.height.val).1, (yHeight_bounds s₃.height.val).1]
          · exact hhn (Fin.ext (yHeight_strictMono.injective heq))
      simp only [det2_apply, PiLp.sub_apply, hy12, sub_self, zero_mul, sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr hx12.ne') (sub_ne_zero.mpr hy13)
    have htan_eq : ∀ σ : Bool,
        outerTangentSqPt ε δ (squareCenter s₁) (squareCenter s₂) σ =
        outerTangentSqPt ε δ (squareCenter s₁) (squareCenter nb) σ := by
      intro σ
      have hdir : ∀ c : Point, c 1 = (squareCenter s₁) 1 → (squareCenter s₁) 0 < c 0 →
          (1 / ‖c - squareCenter s₁‖) • (c - squareCenter s₁) = pt 1 0 := by
        intro c hc1 hc0
        have hdiff : c - squareCenter s₁ = pt (c 0 - (squareCenter s₁) 0) 0 := by
          ext i; fin_cases i
          · change (c - squareCenter s₁) 0 = pt (c 0 - (squareCenter s₁) 0) 0 0; simp
          · change (c - squareCenter s₁) 1 = pt (c 0 - (squareCenter s₁) 0) 0 1; simp [hc1]
        have hnorm : ‖c - squareCenter s₁‖ = c 0 - (squareCenter s₁) 0 := by
          rw [hdiff]
          have hsq : ‖pt (c 0 - (squareCenter s₁) 0) 0‖ ^ 2 = (c 0 - (squareCenter s₁) 0) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
          nlinarith [norm_nonneg (pt (c 0 - (squareCenter s₁) 0) 0)]
        rw [hnorm, hdiff, smul_pt, mul_zero]
        have hpos_d : 0 < c 0 - (squareCenter s₁) 0 := by linarith
        congr 1; field_simp [hpos_d.ne']
      have hu2 :
          (1 / ‖squareCenter s₂ - squareCenter s₁‖) • (squareCenter s₂ - squareCenter s₁) =
          pt 1 0 := hdir _ (by simp [squareCenter_one, htop, hh]) (by
        simp only [squareCenter_zero, xCoord_eq, hh]
        have hlt : s₁.pos.val < s₂.pos.val := hpos
        have : s₁.pos.val * 2 ^ (s₂.height.val + 1) < s₂.pos.val * 2 ^ (s₂.height.val + 1) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        exact_mod_cast (by omega : 2 ^ s₂.height.val + s₁.pos.val * 2 ^ (s₂.height.val + 1) <
          2 ^ s₂.height.val + s₂.pos.val * 2 ^ (s₂.height.val + 1)))
      have hunb :
          (1 / ‖squareCenter nb - squareCenter s₁‖) • (squareCenter nb - squareCenter s₁) =
          pt 1 0 := hdir _ (by simp [squareCenter_one, nb]) (by
        simp only [squareCenter_zero, xCoord_eq, nb]
        have : s₁.pos.val * 2 ^ (s₁.height.val + 1) <
            (s₁.pos.val + 1) * 2 ^ (s₁.height.val + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
        exact_mod_cast (by omega : 2 ^ s₁.height.val + s₁.pos.val * 2 ^ (s₁.height.val + 1) <
          2 ^ s₁.height.val + (s₁.pos.val + 1) * 2 ^ (s₁.height.val + 1)))
      exact outerTangentSqPt_eq_of_unitDir_eq σ (hu2.trans hunb.symm)
    have ht_mem : (s₁, s₂, s₃) ∈ triples := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩
    let t : {x // x ∈ triples} := ⟨(s₁, s₂, s₃), ht_mem⟩
    refine ⟨outerTangentSqPt ε δ (squareCenter s₁) (squareCenter s₂) (σ_of t), ?_,
      hδ_works t δ hδ_pos (hδ_lt_all t) p₁ p₂ p₃ hp₁ hp₂ hp₃⟩
    rw [htan_eq (σ_of t), mem_flatTreeBlueSet_iff]
    exact ⟨s₁, mem_flatTreeBlueAt_iff.mpr ⟨nb, hnb_mem, σ_of t, rfl⟩⟩
  · -- Observation 2: opposing `⟨true, i, j⟩`, `⟨false, i, j⟩`, and any third `s₃`.
    intro i j s₃ h3t h3f p₁ p₂ p₃ hp₁ hp₂ hp₃
    let s₁ : SquareIdx ℓ := ⟨true, i, j⟩
    let s₂ : SquareIdx ℓ := ⟨false, i, j⟩
    have hnb : s₂ ∈ squareNeighbors s₁ := mem_squareNeighbors_opp s₁
    have hnc :
        det2 (squareCenter s₂ - squareCenter s₁) (squareCenter s₃ - squareCenter s₁) ≠ 0 := by
      have hx12 : (squareCenter s₂) 0 = (squareCenter s₁) 0 := by
        simp [squareCenter_zero, s₁, s₂]
      have hy12 : (squareCenter s₂) 1 - (squareCenter s₁) 1 ≠ 0 := by
        simp only [squareCenter_one, s₁, s₂, ↓reduceIte, Bool.false_eq_true]
        linarith [(yHeight_bounds i.val).1]
      have hx13 : (squareCenter s₃) 0 - (squareCenter s₁) 0 ≠ 0 := by
        intro h
        have hcast : ((xCoord s₃.height.val s₃.pos.val : ℕ) : ℝ) = (xCoord i.val j.val : ℝ) :=
          sub_eq_zero.mp (by simpa [squareCenter_zero, s₁] using h)
        have hxn : xCoord s₃.height.val s₃.pos.val = xCoord i.val j.val :=
          Nat.cast_injective hcast
        obtain ⟨hi, hj⟩ := xCoord_inj hxn
        rcases s₃ with ⟨t₃, i₃, j₃⟩
        simp only at hi hj
        have hi' : i₃ = i := Fin.ext hi
        subst hi'
        have hj' : j₃ = j := Fin.ext hj
        subst hj'
        cases t₃
        · exact h3f rfl
        · exact h3t rfl
      simp only [det2_apply, PiLp.sub_apply, hx12, sub_self, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hy12 hx13)
    exact hblue_of_nb s₁ s₂ s₃ hnb hnc p₁ p₂ p₃ hp₁ hp₂ hp₃
  · -- Observation 3: `s₁` at height `ℓ' > 0`, child `s₂` at `ℓ' - 1`, third `s₃` in same region.
    intro s₁ s₂ s₃ h1pos h2h h2j h3h h3lo h3hi h31 h32 p₁ p₂ p₃ hp₁ hp₂ hp₃
    have hnb : s₂ ∈ squareNeighbors s₁ := mem_squareNeighbors_child s₁ s₂ h1pos h2h h2j
    have hnc := obs3_centers_noncollinear h1pos h2h h2j h3h ⟨h3lo, h3hi⟩ h31 h32
    exact hblue_of_nb s₁ s₂ s₃ hnb hnc p₁ p₂ p₃ hp₁ hp₂ hp₃


end Papers.arxiv_2402_13340
