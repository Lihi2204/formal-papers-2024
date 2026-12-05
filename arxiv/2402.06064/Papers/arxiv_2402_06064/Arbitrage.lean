module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Pusceddu, Massimo Bartoletti,
   "Formalizing Automated Market Makers in the Lean 4 Theorem Prover", arXiv:2402.06064,
   https://arxiv.org/abs/2402.06064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06064.ValueAndGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Product AMMs: Unique Swap Direction, Optimality, and Arbitrage

Formalization of Lemma 5 (`th:swapdirection`), Theorem 6 (`th:suffopt`), and Theorem 7
(`th:arbitsol`) from Section 3 of Daniele Pusceddu and Massimo Bartoletti,
*Formalizing Automated Market Makers in the Lean 4 Theorem Prover* (`arXiv:2402.06064`,
`main.tex`).

## Main results

- `swap_unique_direction`: Lemma 5 (Unique direction for swap gain, `th:swapdirection`,
  `main.tex:600–604`): on a constant-product AMM, if swapping `τ₀` for `τ₁` yields strictly
  positive gain, then any swap in the opposite direction (`τ₁` for `τ₀`) yields strictly
  negative gain.
- `constprod_gain_sub_of_aligned`: exact algebraic identity for the gain difference between an
  oracle-aligned constant-product swap and any competing swap.
- `suffopt_le`, `suffopt`, `suffopt_of_no_mints`: Theorem 6 (Sufficient condition for optimal
  swaps, `th:suffopt`, `main.tex:631–640`): unconditional weak optimality, sharp strict
  optimality under the non-sole-LP condition
  `s.mints.get a τ₀ τ₁ = 0 ∨ s.mints.get a τ₀ τ₁ < s.mintsupply τ₀ τ₁`, and the non-LP
  specialization `s.mints.get a τ₀ τ₁ = 0` (the literal statement omitting this hypothesis fails
  when `a` owns the entire minted supply, witnessed by `suffopt_literal_counterexample` in
  `Examples.lean`).
- `arbitrage_constprod`: Theorem 7 (Arbitrage for constant-product AMMs, `th:arbitsol`,
  `main.tex:659–669`): explicit closed-form optimal input amount
  `x = √(o(τ₁) · r₀ · r₁ / o(τ₀)) - r₀` for a non-LP trader.
- `exists_optimal_constprod_swap`: constructive existence of a profitable optimal swap whenever
  the pool rate exceeds the oracle exchange rate and the trader holds sufficient balance.
-/

public section

namespace Papers.arxiv_2402_06064

open scoped NNReal

/-! ### Minted-token share bounds -/

/-- The LP dilution factor `1 - m / M` is always nonnegative because every user's minted balance
is bounded above by the total minted supply. -/
theorem one_sub_mint_share_nonneg (s : Γ) (a : A) (τ₀ τ₁ : T) :
    0 ≤ 1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ) := by
  by_cases hM : s.mintsupply τ₀ τ₁ = 0
  · simp [hM]
  · have hM_pos : (0 : ℝ) < (s.mintsupply τ₀ τ₁ : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM)
    have hle : (s.mints.get a τ₀ τ₁ : ℝ) ≤ (s.mintsupply τ₀ τ₁ : ℝ) := by
      exact_mod_cast (by rw [Γ.mintsupply_eq]; exact s.mints.get_le_supply a τ₀ τ₁)
    rw [sub_nonneg, div_le_one hM_pos]
    exact hle

/-- The LP dilution factor `1 - m / M` is strictly positive if and only if user `a` does not
own the entire positive minted supply (`m = 0 ∨ m < M`). -/
theorem one_sub_mint_share_pos_iff (s : Γ) (a : A) (τ₀ τ₁ : T) :
    0 < 1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ) ↔
      s.mints.get a τ₀ τ₁ = 0 ∨ s.mints.get a τ₀ τ₁ < s.mintsupply τ₀ τ₁ := by
  by_cases hM : s.mintsupply τ₀ τ₁ = 0
  · have hm0 : s.mints.get a τ₀ τ₁ = 0 := by
      have hle : s.mints.get a τ₀ τ₁ ≤ 0 := by
        rw [← hM, Γ.mintsupply_eq]; exact s.mints.get_le_supply a τ₀ τ₁
      exact le_antisymm hle zero_le
    simp [hM, hm0]
  · have hM_pos_nn : 0 < s.mintsupply τ₀ τ₁ := pos_iff_ne_zero.mpr hM
    have hM_pos : (0 : ℝ) < (s.mintsupply τ₀ τ₁ : ℝ) := NNReal.coe_pos.mpr hM_pos_nn
    rw [sub_pos, div_lt_one hM_pos, NNReal.coe_lt_coe]
    constructor
    · exact Or.inr
    · rintro (hm0 | hlt)
      · rw [hm0]; exact hM_pos_nn
      · exact hlt

/-! ### Lemma 5 (`th:swapdirection`): Unique direction for swap gain -/

/-- **Lemma 5** (Unique direction for swap gain, `th:swapdirection`, `main.tex:600–604`):
given two constant-product swap transactions `sw` (swapping `τ₀` for `τ₁`) and `sw'` (swapping
`τ₁` for `τ₀`) in opposite directions from the same state `s`, if `sw` yields strictly positive
gain under price oracle `o`, then `sw'` yields strictly negative gain.

(Note: the result holds unconditionally for every user `a`, without requiring `a` to hold zero
minted tokens.) -/
theorem swap_unique_direction {s : Γ} {a : A} {τ₀ τ₁ : T} {x x' : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (sw' : Swap SX.constprod s a τ₁ τ₀ x')
    (o : T → PosReal) (hpos : 0 < a.gain o s sw.apply) :
    a.gain o s sw'.apply < 0 := by
  set c : ℝ := 1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)
  have hc_nonneg : 0 ≤ c := one_sub_mint_share_nonneg s a τ₀ τ₁
  have hg1 : a.gain o s sw.apply =
      (((sw.y : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ)) * c :=
    swap_gain sw o
  have hc_symm : 1 - (s.mints.get a τ₁ τ₀ : ℝ) / (s.mintsupply τ₁ τ₀ : ℝ) = c := by
    rw [s.mints.get_comm a τ₁ τ₀, s.mintsupply_comm τ₁ τ₀]
  have hg2 : a.gain o s sw'.apply =
      (((sw'.y : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ)) * c := by
    rw [swap_gain sw' o, hc_symm]
  -- Positivity of `d * c` with `0 ≤ c` yields both `0 < c` and `0 < d`.
  rw [hg1] at hpos
  have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le hc_nonneg with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hd_pos :
      0 < ((sw.y : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) - ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ) :=
    pos_of_mul_pos_left hpos hc_nonneg
  -- Extract `r₀ * o(τ₀) < r₁ * o(τ₁)` from `sw` being profitable.
  set r₀ : ℝ := ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  set r₁ : ℝ := ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  have hr₀_pos : 0 < r₀ := (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos
  have hr₁_pos : 0 < r₁ := (s.amms.r₁ τ₀ τ₁ sw.exi).real_pos
  have hx_pos : 0 < ((x : ℝ≥0) : ℝ) := x.real_pos
  have hx'_pos : 0 < ((x' : ℝ≥0) : ℝ) := x'.real_pos
  have ho₀_pos : 0 < ((o τ₀ : ℝ≥0) : ℝ) := (o τ₀).real_pos
  have ho₁_pos : 0 < ((o τ₁ : ℝ≥0) : ℝ) := (o τ₁).real_pos
  have hy1 : ((sw.y : ℝ≥0) : ℝ) = ((x : ℝ≥0) : ℝ) * (r₁ / (r₀ + ((x : ℝ≥0) : ℝ))) := by
    rw [sw.y_eq, SX.constprod_apply]
    push_cast
    rfl
  have hr₀_eq : ((s.amms.r₁ τ₁ τ₀ sw'.exi : ℝ≥0) : ℝ) = r₀ := by
    simp only [r₀, AMMs.coe_r₀, AMMs.coe_r₁]
  have hr₁_eq : ((s.amms.r₀ τ₁ τ₀ sw'.exi : ℝ≥0) : ℝ) = r₁ := by
    simp only [r₁, AMMs.coe_r₀, AMMs.coe_r₁]
  have hy2 : ((sw'.y : ℝ≥0) : ℝ) = ((x' : ℝ≥0) : ℝ) * (r₀ / (r₁ + ((x' : ℝ≥0) : ℝ))) := by
    rw [sw'.y_eq, SX.constprod_apply]
    push_cast
    rw [hr₀_eq, hr₁_eq]
  have hrate : r₀ * ((o τ₀ : ℝ≥0) : ℝ) < r₁ * ((o τ₁ : ℝ≥0) : ℝ) := by
    rw [hy1] at hd_pos
    have hden : 0 < r₀ + ((x : ℝ≥0) : ℝ) := by linarith
    have hmul :
        0 < (((x : ℝ≥0) : ℝ) * (r₁ / (r₀ + ((x : ℝ≥0) : ℝ))) * ((o τ₁ : ℝ≥0) : ℝ) -
          ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ)) * (r₀ + ((x : ℝ≥0) : ℝ)) :=
      mul_pos hd_pos hden
    have hsimp :
        (((x : ℝ≥0) : ℝ) * (r₁ / (r₀ + ((x : ℝ≥0) : ℝ))) * ((o τ₁ : ℝ≥0) : ℝ) -
          ((x : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ)) * (r₀ + ((x : ℝ≥0) : ℝ)) =
        ((x : ℝ≥0) : ℝ) *
          (r₁ * ((o τ₁ : ℝ≥0) : ℝ) - (r₀ + ((x : ℝ≥0) : ℝ)) * ((o τ₀ : ℝ≥0) : ℝ)) := by
      field_simp [hden.ne']
    rw [hsimp] at hmul
    have hdiff : 0 < r₁ * ((o τ₁ : ℝ≥0) : ℝ) - (r₀ + ((x : ℝ≥0) : ℝ)) * ((o τ₀ : ℝ≥0) : ℝ) :=
      pos_of_mul_pos_right hmul hx_pos.le
    nlinarith
  -- Deduce negative gain for the opposite-direction swap `sw'`.
  have hd'_neg :
      ((sw'.y : ℝ≥0) : ℝ) * ((o τ₀ : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) < 0 := by
    rw [hy2]
    have hden' : 0 < r₁ + ((x' : ℝ≥0) : ℝ) := by linarith
    have hnum :
        ((x' : ℝ≥0) : ℝ) *
          (r₀ * ((o τ₀ : ℝ≥0) : ℝ) - (r₁ + ((x' : ℝ≥0) : ℝ)) * ((o τ₁ : ℝ≥0) : ℝ)) < 0 := by
      have hlt : r₀ * ((o τ₀ : ℝ≥0) : ℝ) - (r₁ + ((x' : ℝ≥0) : ℝ)) * ((o τ₁ : ℝ≥0) : ℝ) < 0 := by
        nlinarith
      exact mul_neg_of_pos_of_neg hx'_pos hlt
    have heq :
        ((x' : ℝ≥0) : ℝ) * (r₀ / (r₁ + ((x' : ℝ≥0) : ℝ))) * ((o τ₀ : ℝ≥0) : ℝ) -
          ((x' : ℝ≥0) : ℝ) * ((o τ₁ : ℝ≥0) : ℝ) =
        ((x' : ℝ≥0) : ℝ) *
          (r₀ * ((o τ₀ : ℝ≥0) : ℝ) - (r₁ + ((x' : ℝ≥0) : ℝ)) * ((o τ₁ : ℝ≥0) : ℝ)) /
          (r₁ + ((x' : ℝ≥0) : ℝ)) := by
      field_simp [hden'.ne']
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hden'
  rw [hg2]
  exact mul_neg_of_neg_of_pos hd'_neg hc_pos

/-! ### Constant-product reserve update and gain-difference identity -/

/-- For a constant-product swap, the output reserve after the swap is `r₀ * r₁ / (r₀ + x)`. -/
theorem constprod_apply_r₁_real {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) :
    ((sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : ℝ≥0) : ℝ) =
      ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) * ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) /
        (((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ)) := by
  rw [sw.apply_r₁_real, sw.y_eq, SX.constprod_apply]
  push_cast
  have hden : ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ) ≠ 0 :=
    (add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x.real_pos).ne'
  field_simp [hden]
  ring

/-- For a constant-product swap, the post-swap reserve ratio `r₁' / r₀'` equals
`r₀ * r₁ / (r₀ + x)^2`. -/
theorem constprod_ratio_after_real {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) :
    (((sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) : PosReal) : ℝ≥0) : ℝ) =
      ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) * ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) /
        (((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ)) ^ 2 := by
  rw [PosReal.coe_div]
  push_cast
  rw [sw.apply_r₀_real, constprod_apply_r₁_real sw]
  have hden : ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x : ℝ≥0) : ℝ) ≠ 0 :=
    (add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x.real_pos).ne'
  field_simp [hden]

/-- Exact gain-difference identity for an oracle-aligned constant-product swap:
if `r₁' / r₀' = o(τ₀) / o(τ₁)` after `sw`, then for any competing swap `sw'` with input `x'`,
`gain(sw) - gain(sw') = o(τ₀) · (x - x')² / (r₀ + x') · (1 - m / M)`. -/
theorem constprod_gain_sub_of_aligned {s : Γ} {a : A} {τ₀ τ₁ : T} {x x' : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (sw' : Swap SX.constprod s a τ₀ τ₁ x')
    (o : T → PosReal)
    (halign :
      sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) = o τ₀ / o τ₁) :
    a.gain o s sw.apply - a.gain o s sw'.apply =
      ((o τ₀ : ℝ≥0) : ℝ) * (((x : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ)) ^ 2 /
        (((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x' : ℝ≥0) : ℝ)) *
        (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) := by
  set r₀ : ℝ := ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  set r₁ : ℝ := ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  set o₀ : ℝ := ((o τ₀ : ℝ≥0) : ℝ)
  set o₁ : ℝ := ((o τ₁ : ℝ≥0) : ℝ)
  set xr : ℝ := ((x : ℝ≥0) : ℝ)
  set x'r : ℝ := ((x' : ℝ≥0) : ℝ)
  have hden : r₀ + xr ≠ 0 := (add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x.real_pos).ne'
  have hden' : r₀ + x'r ≠ 0 := (add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x'.real_pos).ne'
  have ho₁ : o₁ ≠ 0 := (o τ₁).real_ne_zero
  -- Convert `r₁' / r₀' = o(τ₀) / o(τ₁)` into `r₀ * r₁ * o₁ = (r₀ + x)^2 * o₀`.
  have halign_real : r₀ * r₁ / (r₀ + xr) ^ 2 = o₀ / o₁ := by
    rw [← constprod_ratio_after_real sw, halign, PosReal.coe_div]
    push_cast
    rfl
  have hprod : r₀ * r₁ * o₁ = (r₀ + xr) ^ 2 * o₀ := by
    have h := halign_real
    field_simp [hden, ho₁] at h
    linarith
  -- Compute the unscaled gain difference via `swap_gain`.
  rw [swap_gain sw o, swap_gain sw' o]
  have hy1 : ((sw.y : ℝ≥0) : ℝ) = xr * (r₁ / (r₀ + xr)) := by
    rw [sw.y_eq, SX.constprod_apply]; push_cast; rfl
  have hy2 : ((sw'.y : ℝ≥0) : ℝ) = x'r * (r₁ / (r₀ + x'r)) := by
    rw [sw'.y_eq, SX.constprod_apply]; push_cast; rfl
  rw [hy1, hy2]
  have hcore :
      (xr * (r₁ / (r₀ + xr)) * o₁ - xr * o₀) - (x'r * (r₁ / (r₀ + x'r)) * o₁ - x'r * o₀) =
        o₀ * (xr - x'r) ^ 2 / (r₀ + x'r) := by
    field_simp [hden, hden']
    have hfact :
        (xr * (r₁ * o₁ - (r₀ + xr) * o₀) * (r₀ + x'r) -
          (r₀ + xr) * x'r * (r₁ * o₁ - o₀ * (r₀ + x'r))) -
        (r₀ + xr) * o₀ * (xr - x'r) ^ 2 =
        (xr - x'r) * (r₀ * r₁ * o₁ - (r₀ + xr) ^ 2 * o₀) := by ring
    rw [hprod, sub_self, mul_zero] at hfact
    linarith
  change (xr * (r₁ / (r₀ + xr)) * o₁ - xr * o₀) *
      (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) -
    (x'r * (r₁ / (r₀ + x'r)) * o₁ - x'r * o₀) *
      (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) = _
  calc (xr * (r₁ / (r₀ + xr)) * o₁ - xr * o₀) *
          (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) -
        (x'r * (r₁ / (r₀ + x'r)) * o₁ - x'r * o₀) *
          (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ))
      = ((xr * (r₁ / (r₀ + xr)) * o₁ - xr * o₀) -
          (x'r * (r₁ / (r₀ + x'r)) * o₁ - x'r * o₀)) *
          (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) := by ring
    _ = o₀ * (xr - x'r) ^ 2 / (r₀ + x'r) *
          (1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ)) := by rw [hcore]

/-! ### Theorem 6 (`th:suffopt`): Sufficient condition for optimal swaps -/

/-- Unconditional weak optimality for Theorem 6 (`th:suffopt`): even when user `a` owns the
entire minted supply (so all swaps yield zero gain), an oracle-aligned constant-product swap
achieves gain `≥` every competing swap. -/
theorem suffopt_le {s : Γ} {a : A} {τ₀ τ₁ : T} {x x' : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (sw' : Swap SX.constprod s a τ₀ τ₁ x')
    (o : T → PosReal)
    (halign :
      sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) = o τ₀ / o τ₁) :
    a.gain o s sw'.apply ≤ a.gain o s sw.apply := by
  have hdiff := constprod_gain_sub_of_aligned sw sw' o halign
  have hnonneg : 0 ≤ a.gain o s sw.apply - a.gain o s sw'.apply := by
    rw [hdiff]
    have h1 : 0 ≤ ((o τ₀ : ℝ≥0) : ℝ) * (((x : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ)) ^ 2 /
        (((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x' : ℝ≥0) : ℝ)) := by
      have ho₀ : 0 ≤ ((o τ₀ : ℝ≥0) : ℝ) := (o τ₀).real_pos.le
      have hden : 0 < ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x' : ℝ≥0) : ℝ) :=
        add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x'.real_pos
      exact div_nonneg (mul_nonneg ho₀ (sq_nonneg _)) hden.le
    exact mul_nonneg h1 (one_sub_mint_share_nonneg s a τ₀ τ₁)
  linarith

/-- **Theorem 6** (Sufficient condition for optimal swaps, `th:suffopt`, `main.tex:631–640`,
with the sharp non-sole-LP hypothesis): if executing `sw` aligns the post-swap AMM reserve ratio
`r₁' / r₀'` with the oracle exchange rate `o(τ₀) / o(τ₁)` and user `a` does not hold the entire
positive minted supply (`s.mints.get a τ₀ τ₁ = 0 ∨ s.mints.get a τ₀ τ₁ < s.mintsupply τ₀ τ₁`),
then `sw` is strictly optimal (`sw.isOptimal o`).

See `suffopt_literal_counterexample` in `Examples.lean` and `README.md` (`## Formalization Notes`)
for the reachable counterexample showing strict optimality fails when `a` is the sole LP. -/
theorem suffopt {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (o : T → PosReal)
    (hshare : s.mints.get a τ₀ τ₁ = 0 ∨ s.mints.get a τ₀ τ₁ < s.mintsupply τ₀ τ₁)
    (halign :
      sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) = o τ₀ / o τ₁) :
    sw.isOptimal o := by
  rw [Swap.isOptimal_iff]
  intro x' sw' hne
  have hdiff := constprod_gain_sub_of_aligned sw sw' o halign
  have hne_real : ((x : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ) ≠ 0 := by
    intro h0
    apply hne
    have hnn : (x' : ℝ≥0) = (x : ℝ≥0) := by
      apply NNReal.eq
      linarith
    exact PosReal.coe_inj.mp hnn
  have hsq : 0 < (((x : ℝ≥0) : ℝ) - ((x' : ℝ≥0) : ℝ)) ^ 2 := sq_pos_of_ne_zero hne_real
  have hden : 0 < ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) + ((x' : ℝ≥0) : ℝ) :=
    add_pos (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos x'.real_pos
  have hc : 0 < 1 - (s.mints.get a τ₀ τ₁ : ℝ) / (s.mintsupply τ₀ τ₁ : ℝ) :=
    (one_sub_mint_share_pos_iff s a τ₀ τ₁).mpr hshare
  have hpos : 0 < a.gain o s sw.apply - a.gain o s sw'.apply := by
    rw [hdiff]
    exact mul_pos (div_pos (mul_pos (o τ₀).real_pos hsq) hden) hc
  linarith

/-- Non-LP specialization of Theorem 6 (`th:suffopt`): when user `a` holds no minted tokens for
`(τ₀, τ₁)` (`s.mints.get a τ₀ τ₁ = 0`), aligning `r₁' / r₀' = o(τ₀) / o(τ₁)` implies `sw` is
strictly optimal. -/
theorem suffopt_of_no_mints {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (o : T → PosReal)
    (hm : s.mints.get a τ₀ τ₁ = 0)
    (halign :
      sw.apply.amms.r₁ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) /
        sw.apply.amms.r₀ τ₀ τ₁ ((sw.apply_amms_init τ₀ τ₁).mpr sw.exi) = o τ₀ / o τ₁) :
    sw.isOptimal o :=
  suffopt sw o (Or.inl hm) halign

/-! ### Theorem 7 (`th:arbitsol`): Arbitrage for constant-product AMMs -/

/-- **Theorem 7** (Arbitrage for constant-product AMMs, `th:arbitsol`, `main.tex:659–669`):
if user `a` holds no minted tokens for `(τ₀, τ₁)` (`s.mints.get a τ₀ τ₁ = 0`) and swaps the
closed-form input amount
`x = √(o(τ₁) · r₀ · r₁ / o(τ₀)) - r₀`
on a constant-product AMM, then the swap transaction `sw` is optimal (`sw.isOptimal o`). -/
theorem arbitrage_constprod {s : Γ} {a : A} {τ₀ τ₁ : T} {x : PosReal}
    (sw : Swap SX.constprod s a τ₀ τ₁ x) (o : T → PosReal)
    (hm : s.mints.get a τ₀ τ₁ = 0)
    (hx : ((x : ℝ≥0) : ℝ) =
      Real.sqrt (((o τ₁ : ℝ≥0) : ℝ) * ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) *
        ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ) / ((o τ₀ : ℝ≥0) : ℝ)) -
      ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)) :
    sw.isOptimal o := by
  apply suffopt_of_no_mints sw o hm
  apply PosReal.coe_inj.mp
  apply NNReal.eq
  rw [constprod_ratio_after_real sw, PosReal.coe_div]
  push_cast
  set r₀ : ℝ := ((s.amms.r₀ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  set r₁ : ℝ := ((s.amms.r₁ τ₀ τ₁ sw.exi : ℝ≥0) : ℝ)
  set o₀ : ℝ := ((o τ₀ : ℝ≥0) : ℝ)
  set o₁ : ℝ := ((o τ₁ : ℝ≥0) : ℝ)
  have hr₀_pos : 0 < r₀ := (s.amms.r₀ τ₀ τ₁ sw.exi).real_pos
  have hr₁_pos : 0 < r₁ := (s.amms.r₁ τ₀ τ₁ sw.exi).real_pos
  have ho₀_pos : 0 < o₀ := (o τ₀).real_pos
  have ho₁_pos : 0 < o₁ := (o τ₁).real_pos
  have hrad_nonneg : 0 ≤ o₁ * r₀ * r₁ / o₀ := by positivity
  have hsum : r₀ + ((x : ℝ≥0) : ℝ) = Real.sqrt (o₁ * r₀ * r₁ / o₀) := by linarith
  have hsq : (r₀ + ((x : ℝ≥0) : ℝ)) ^ 2 = o₁ * r₀ * r₁ / o₀ := by
    rw [hsum, Real.sq_sqrt hrad_nonneg]
  rw [hsq]
  field_simp [hr₀_pos.ne', hr₁_pos.ne', ho₀_pos.ne', ho₁_pos.ne']

/-- Constructive arbitrage existence companion to Theorem 7: whenever an initialized
constant-product AMM has marginal rate `r₁ / r₀ > o(τ₀) / o(τ₁)` and a non-LP trader `a` has
enough balance of `τ₀` to supply `x_opt = √(o(τ₁) · r₀ · r₁ / o(τ₀)) - r₀`, there exists a valid
optimal swap transaction `sw` with strictly positive gain. -/
theorem exists_optimal_constprod_swap {s : Γ} {a : A} {τ₀ τ₁ : T} (o : T → PosReal)
    (hex : s.amms.init τ₀ τ₁) (hm : s.mints.get a τ₀ τ₁ = 0)
    (hrate : o τ₀ / o τ₁ < s.amms.r₁ τ₀ τ₁ hex / s.amms.r₀ τ₀ τ₁ hex)
    (hbal :
      Real.sqrt (((o τ₁ : ℝ≥0) : ℝ) * ((s.amms.r₀ τ₀ τ₁ hex : ℝ≥0) : ℝ) *
          ((s.amms.r₁ τ₀ τ₁ hex : ℝ≥0) : ℝ) / ((o τ₀ : ℝ≥0) : ℝ)) -
        ((s.amms.r₀ τ₀ τ₁ hex : ℝ≥0) : ℝ) ≤ (s.atoms.get a τ₀ : ℝ)) :
    ∃ (x : PosReal) (sw : Swap SX.constprod s a τ₀ τ₁ x),
      sw.isOptimal o ∧ 0 < a.gain o s sw.apply := by
  set r₀ : ℝ := ((s.amms.r₀ τ₀ τ₁ hex : ℝ≥0) : ℝ)
  set r₁ : ℝ := ((s.amms.r₁ τ₀ τ₁ hex : ℝ≥0) : ℝ)
  set o₀ : ℝ := ((o τ₀ : ℝ≥0) : ℝ)
  set o₁ : ℝ := ((o τ₁ : ℝ≥0) : ℝ)
  have hr₀_pos : 0 < r₀ := (s.amms.r₀ τ₀ τ₁ hex).real_pos
  have hr₁_pos : 0 < r₁ := (s.amms.r₁ τ₀ τ₁ hex).real_pos
  have ho₀_pos : 0 < o₀ := (o τ₀).real_pos
  have ho₁_pos : 0 < o₁ := (o τ₁).real_pos
  have hrate_real : o₀ / o₁ < r₁ / r₀ := by
    rw [← PosReal.coe_lt_coe, PosReal.coe_div, PosReal.coe_div, ← NNReal.coe_lt_coe] at hrate
    push_cast at hrate
    exact hrate
  have hrad_gt : r₀ ^ 2 < o₁ * r₀ * r₁ / o₀ := by
    rw [div_lt_div_iff₀ ho₁_pos hr₀_pos] at hrate_real
    rw [lt_div_iff₀ ho₀_pos]
    nlinarith
  have hx_pos : 0 < Real.sqrt (o₁ * r₀ * r₁ / o₀) - r₀ := by
    have hsqrt_gt : r₀ < Real.sqrt (o₁ * r₀ * r₁ / o₀) := by
      calc r₀ = Real.sqrt (r₀ ^ 2) := (Real.sqrt_sq hr₀_pos.le).symm
        _ < Real.sqrt (o₁ * r₀ * r₁ / o₀) := Real.sqrt_lt_sqrt (sq_nonneg r₀) hrad_gt
    linarith
  let x : PosReal := PosReal.ofReal (Real.sqrt (o₁ * r₀ * r₁ / o₀) - r₀) hx_pos
  have hx_real : ((x : ℝ≥0) : ℝ) = Real.sqrt (o₁ * r₀ * r₁ / o₀) - r₀ :=
    PosReal.coe_ofReal _ hx_pos
  have henough : (x : ℝ≥0) ≤ s.atoms.get a τ₀ := by
    rw [← NNReal.coe_le_coe, hx_real]
    exact hbal
  let sw : Swap SX.constprod s a τ₀ τ₁ x :=
    { enough := henough
      exi := hex
      nodrain := SX.constprod_nodrain x _ _ }
  have hopt : sw.isOptimal o := arbitrage_constprod sw o hm hx_real
  have hgain_pos : 0 < a.gain o s sw.apply := by
    rw [swap_gain_gt_zero_iff sw o hm]
    rw [← PosReal.coe_lt_coe, SX.constprod_apply, PosReal.coe_div, PosReal.coe_div,
      PosReal.coe_add, ← NNReal.coe_lt_coe]
    push_cast
    rw [hx_real]
    have hsum_eq : r₀ + (Real.sqrt (o₁ * r₀ * r₁ / o₀) - r₀) = Real.sqrt (o₁ * r₀ * r₁ / o₀) := by
      ring
    rw [hsum_eq, div_lt_div_iff₀ ho₁_pos (by linarith)]
    have hsq_lt : (o₀ * Real.sqrt (o₁ * r₀ * r₁ / o₀)) ^ 2 < (r₁ * o₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcross : o₀ * r₀ < r₁ * o₁ := (div_lt_div_iff₀ ho₁_pos hr₀_pos).mp hrate_real
      have hlhs : o₀ ^ 2 * (o₁ * r₀ * r₁ / o₀) = (o₀ * r₀) * (r₁ * o₁) := by
        field_simp [ho₀_pos.ne']
      rw [hlhs, sq]
      exact mul_lt_mul_of_pos_right hcross (mul_pos hr₁_pos ho₁_pos)
    have h1 : 0 ≤ o₀ * Real.sqrt (o₁ * r₀ * r₁ / o₀) := by positivity
    have h2 : 0 ≤ r₁ * o₁ := by positivity
    nlinarith
  exact ⟨x, sw, hopt, hgain_pos⟩

end Papers.arxiv_2402_06064
