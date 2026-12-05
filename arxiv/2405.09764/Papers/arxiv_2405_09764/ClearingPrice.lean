module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibaut Mastrolia, Tianrui Xu, "Clearing
   time randomization and transaction fees for auction market design", arXiv:2405.09764 (v1),
   https://arxiv.org/abs/2405.09764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clearing Price, Strategic Payoffs, and Geometric Illustration

This module formalizes the single-auction clearing price mechanism, volume maximization, strategic
seller payoff formulas, full-information two-sided optimality, and geometric line-intercept
illustration for the periodic auction model of Mastrolia and Xu.

## Main declarations

* **No-trader clearing price**: `noTraderClearingPrice`, `noTraderClearingPriceFin`, `buyDemand`,
  `mmSellSupply`, `noTraderVolume`, `buyDemand_sub_mmSellSupply`, `buyDemand_eq_mmSellSupply_iff`,
  `noTraderClearingPrice_max_volume`, `noTraderClearingPrice_strict_max_volume`.
* **Strategic-seller clearing price**: `strategicSupply`, `totalSellSupply`, `auctionVolume`,
  `clearingPrice`, `clearingPriceOfSum`, `clearingPrice_eq_clearingPriceOfSum`,
  `clearingPrice_eq_indicator`, `buyDemand_eq_totalSellSupply_iff`, `clearingPrice_max_volume`,
  `clearingPrice_strict_max_volume`, `lt_clearingPrice_iff`, `clearingPrice_le_iff`,
  `le_clearingPrice_iff`.
* **Strategic payoff and two-sided optimum**: `stratPayoff`, `stratExecVol`, `stratPayoffOfSum`,
  `stratExecVolOfSum`, `stratPayoff_eq_stratPayoffOfSum`, `stratPayoffOfSum_eq_quadratic`,
  `stratPayoffOfSum_bound`, `stratExecVol_bound`, `twoSidedClearingPrice`, `twoSidedPayoff`,
  `fullInfoOptMean`, `twoSidedClearingPrice_fullInfoOptMean_sub`,
  `twoSidedPayoff_le_fullInfoOptMean`, `twoSidedPayoff_lt_fullInfoOptMean`.
* **Geometric illustration**: `illustrationLine`, `illustration_point_on_line`,
  `illustration_x_intercept`, `illustration_y_intercept`, `illustration_midpoint`.

## Source correspondence

Anchored to `main-final-arxiv.tex` (`arXiv:2405.09764v1`):

* Section 2.1–2.2 (`\eqref{Eqcl}`): `noTraderClearingPrice`, `buyDemand`, `mmSellSupply`,
  `noTraderVolume`, `buyDemand_sub_mmSellSupply`, `buyDemand_eq_mmSellSupply_iff`,
  `noTraderClearingPrice_max_volume`.
* Section 2.2 (`Proposition \ref{prop:clearingp}`, `\eqref{eq:clear}`, and the indicator form
  immediately following `\eqref{eq:clear}`): `strategicSupply`, `totalSellSupply`, `auctionVolume`,
  `clearingPrice`, `clearingPriceOfSum`, `clearingPrice_eq_indicator`,
  `buyDemand_eq_totalSellSupply_iff`, `clearingPrice_max_volume`, `lt_clearingPrice_iff`,
  `clearingPrice_le_iff`, `le_clearingPrice_iff`.
* Section 2.3.1, Section 2.5.1 (`Theorem \ref{thm:notrader}`, `\eqref{eq:noind}`), and
  Appendix A.1 (`\label{appendix:discrete}`): `stratPayoff`, `stratExecVol`, `stratPayoffOfSum`,
  `stratPayoff_eq_stratPayoffOfSum`, `stratPayoffOfSum_eq_quadratic`, `stratPayoffOfSum_bound`,
  `stratExecVol_bound`, `twoSidedClearingPrice`, `twoSidedPayoff`, `fullInfoOptMean`,
  `twoSidedClearingPrice_fullInfoOptMean_sub`, `twoSidedPayoff_le_fullInfoOptMean`,
  `twoSidedPayoff_lt_fullInfoOptMean`.
* Appendix B (`\label{appendix:illustrate}`, `\label{graph:proofillu}`, and `illustration.png`):
  `illustrationLine`, `illustration_point_on_line`, `illustration_x_intercept`,
  `illustration_y_intercept`, `illustration_midpoint`.
-/

@[expose] public section

namespace Papers.arxiv_2405_09764

/-! ### Section 1: No-Trader Clearing Price and Volume Maximization -/

section NoTrader

/-- The benchmark clearing price with `n` limit orders having prices `p 0, ..., p (n - 1)`,
defined as their sample mean `(∑ i ∈ Finset.range n, p i) / n`. When `n = 0`, Lean's division
convention sets this value to `0`; theorems using this quantity assume `0 < n`. -/
noncomputable def noTraderClearingPrice (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, p i) / n

/-- Definitional unfolding of `noTraderClearingPrice`. -/
theorem noTraderClearingPrice_def (n : ℕ) (p : ℕ → ℝ) :
    noTraderClearingPrice n p = (∑ i ∈ Finset.range n, p i) / n := by rfl

/-- Benchmark no-trader clearing price indexed by `Fin n`. -/
noncomputable def noTraderClearingPriceFin (n : ℕ) (p : Fin n → ℝ) : ℝ := (∑ i : Fin n, p i) / n

/-- Definitional unfolding of `noTraderClearingPriceFin`. -/
theorem noTraderClearingPriceFin_def (n : ℕ) (p : Fin n → ℝ) :
    noTraderClearingPriceFin n p = (∑ i : Fin n, p i) / n := by rfl

/-- Expressing `noTraderClearingPrice` as an average over `Fin n`. -/
theorem noTraderClearingPrice_eq_fin (n : ℕ) (p : ℕ → ℝ) :
    noTraderClearingPrice n p = (∑ i : Fin n, p i.val) / n := by
  rw [noTraderClearingPrice_def, Fin.sum_univ_eq_sum_range]

/-- Compatibility between `noTraderClearingPriceFin` and `noTraderClearingPrice`. -/
theorem noTraderClearingPriceFin_eq (n : ℕ) (p : ℕ → ℝ) :
    noTraderClearingPriceFin n (fun i => p i.val) = noTraderClearingPrice n p := by
  rw [noTraderClearingPriceFin_def, ← noTraderClearingPrice_eq_fin]

/-- Zero-extending a `Fin n → ℝ` vector to `ℕ → ℝ` preserves the clearing price. -/
theorem noTraderClearingPrice_extend (n : ℕ) (p : Fin n → ℝ) :
    noTraderClearingPrice n (fun i => if h : i < n then p ⟨i, h⟩ else 0) =
      noTraderClearingPriceFin n p := by
  rw [noTraderClearingPrice_eq_fin, noTraderClearingPriceFin_def]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [i.isLt]

/-- The no-trader clearing price vanishes when there are zero orders. -/
@[simp, grind =]
theorem noTraderClearingPrice_zero (p : ℕ → ℝ) : noTraderClearingPrice 0 p = 0 := by
  simp [noTraderClearingPrice_def]

/-- When all `n > 0` limit orders share the same price `c`, the clearing price is `c`. -/
theorem noTraderClearingPrice_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    noTraderClearingPrice n (fun _ => c) = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [noTraderClearingPrice_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Aggregate buying demand from `n` market-maker limit orders at candidate clearing price `q`
with supply slope `K`: `K * ∑_{i < n, q < p i} (p i - q)`. -/
noncomputable def buyDemand (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) : ℝ :=
  K * ∑ i ∈ Finset.range n with q < p i, (p i - q)

/-- Definitional unfolding of `buyDemand`. -/
theorem buyDemand_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    buyDemand K n p q = K * ∑ i ∈ Finset.range n with q < p i, (p i - q) := by rfl

/-- Aggregate selling supply from `n` market-maker limit orders at candidate clearing price `q`
with supply slope `K`: `K * ∑_{i < n, p i < q} (q - p i)`. -/
noncomputable def mmSellSupply (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) : ℝ :=
  K * ∑ i ∈ Finset.range n with p i < q, (q - p i)

/-- Definitional unfolding of `mmSellSupply`. -/
theorem mmSellSupply_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    mmSellSupply K n p q = K * ∑ i ∈ Finset.range n with p i < q, (q - p i) := by rfl

/-- Executed trading volume without a strategic trader at candidate clearing price `q`. -/
noncomputable def noTraderVolume (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) : ℝ :=
  min (buyDemand K n p q) (mmSellSupply K n p q)

/-- Definitional unfolding of `noTraderVolume`. -/
theorem noTraderVolume_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    noTraderVolume K n p q = min (buyDemand K n p q) (mmSellSupply K n p q) := by rfl

/-- Positive-part sum representation of `buyDemand`. -/
theorem buyDemand_eq_sum_max (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    buyDemand K n p q = K * ∑ i ∈ Finset.range n, max (p i - q) 0 := by
  rw [buyDemand_def]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · exact (max_eq_right (sub_nonpos.mpr (not_lt.mp h))).symm

/-- Positive-part sum representation of `mmSellSupply`. -/
theorem mmSellSupply_eq_sum_max (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    mmSellSupply K n p q = K * ∑ i ∈ Finset.range n, max (q - p i) 0 := by
  rw [mmSellSupply_def]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · exact (max_eq_right (sub_nonpos.mpr (not_lt.mp h))).symm

/-- `buyDemand` is nonnegative whenever `0 ≤ K`. -/
theorem buyDemand_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    0 ≤ buyDemand K n p q := by
  rw [buyDemand_eq_sum_max]; exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => le_max_right _ _)

/-- `mmSellSupply` is nonnegative whenever `0 ≤ K`. -/
theorem mmSellSupply_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    0 ≤ mmSellSupply K n p q := by
  rw [mmSellSupply_eq_sum_max]; exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => le_max_right _ _)

/-- `noTraderVolume` is nonnegative whenever `0 ≤ K`. -/
theorem noTraderVolume_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    0 ≤ noTraderVolume K n p q :=
  le_min (buyDemand_nonneg hK n p q) (mmSellSupply_nonneg hK n p q)

/-- `buyDemand` is antitone in the candidate clearing price `q` when `0 ≤ K`. -/
theorem buyDemand_antitone {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) : buyDemand K n p q₂ ≤ buyDemand K n p q₁ := by
  rw [buyDemand_eq_sum_max, buyDemand_eq_sum_max]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => max_le_max_right 0 (sub_le_sub_left hq (p i))) hK

/-- `buyDemand` strictly decreases from `q₁` to `q₂` when `0 < K`, `q₁ < q₂`, and some limit
order sits strictly above `q₁`. -/
theorem buyDemand_strict_antitone {K : ℝ} (hK : 0 < K) (n : ℕ) (p : ℕ → ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ < q₂) (hex : ∃ i ∈ Finset.range n, q₁ < p i) :
    buyDemand K n p q₂ < buyDemand K n p q₁ := by
  rw [buyDemand_eq_sum_max, buyDemand_eq_sum_max]
  refine mul_lt_mul_of_pos_left ?_ hK
  rcases hex with ⟨i₀, hi₀, hlt⟩
  refine Finset.sum_lt_sum (fun i _ => max_le_max_right 0 (sub_le_sub_left hq.le (p i))) ?_
  refine ⟨i₀, hi₀, ?_⟩
  rw [max_eq_left (sub_nonneg.mpr hlt.le)]
  exact max_lt (sub_lt_sub_left hq (p i₀)) (sub_pos.mpr hlt)

/-- `mmSellSupply` is monotone in the candidate clearing price `q` when `0 ≤ K`. -/
theorem mmSellSupply_monotone {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) : mmSellSupply K n p q₁ ≤ mmSellSupply K n p q₂ := by
  rw [mmSellSupply_eq_sum_max, mmSellSupply_eq_sum_max]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => max_le_max_right 0 (sub_le_sub_right hq (p i))) hK

/-- `mmSellSupply` strictly increases from `q₁` to `q₂` when `0 < K`, `q₁ < q₂`, and some limit
order sits strictly below `q₂`. -/
theorem mmSellSupply_strict_monotone {K : ℝ} (hK : 0 < K) (n : ℕ) (p : ℕ → ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ < q₂) (hex : ∃ i ∈ Finset.range n, p i < q₂) :
    mmSellSupply K n p q₁ < mmSellSupply K n p q₂ := by
  rw [mmSellSupply_eq_sum_max, mmSellSupply_eq_sum_max]
  refine mul_lt_mul_of_pos_left ?_ hK
  rcases hex with ⟨i₀, hi₀, hlt⟩
  refine Finset.sum_lt_sum (fun i _ => max_le_max_right 0 (sub_le_sub_right hq.le (p i))) ?_
  refine ⟨i₀, hi₀, ?_⟩
  rw [max_eq_left (sub_nonneg.mpr hlt.le)]
  exact max_lt (sub_lt_sub_right hq (p i₀)) (sub_pos.mpr hlt)

/-- Order-imbalance identity: `buyDemand - mmSellSupply = K * ∑ i < n, (p i - q)`. -/
theorem buyDemand_sub_mmSellSupply (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    buyDemand K n p q - mmSellSupply K n p q = K * ∑ i ∈ Finset.range n, (p i - q) := by
  rw [buyDemand_eq_sum_max, mmSellSupply_eq_sum_max, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (p i) q with hlt | heq | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  · simp [heq]
  · rw [max_eq_left (sub_nonneg.mpr hgt.le), max_eq_right (sub_nonpos.mpr hgt.le)]; ring

private lemma sum_sub_const_eq (n : ℕ) (p : ℕ → ℝ) (q : ℝ) :
    ∑ i ∈ Finset.range n, (p i - q) = (∑ i ∈ Finset.range n, p i) - (n : ℝ) * q := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Characterization of the no-trader market-clearing price as the unique price equating buy
demand and market-maker sell supply when `0 < K` and `0 < n`. -/
theorem buyDemand_eq_mmSellSupply_iff {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) (q : ℝ) :
    buyDemand K n p q = mmSellSupply K n p q ↔ q = noTraderClearingPrice n p := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← sub_eq_zero, buyDemand_sub_mmSellSupply, mul_eq_zero, sum_sub_const_eq,
    noTraderClearingPrice_def]
  constructor
  · rintro (hK0 | hsum)
    · linarith
    · field_simp; linarith
  · intro hq; right; rw [hq]; field_simp; ring

private lemma sum_sub_mean_eq_zero (n : ℕ) (p : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (p i - noTraderClearingPrice n p) = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h0 := (buyDemand_eq_mmSellSupply_iff zero_lt_one hn_pos p
      (noTraderClearingPrice n p)).mpr rfl
    have hsub := buyDemand_sub_mmSellSupply 1 n p (noTraderClearingPrice n p)
    linarith

private lemma exists_lt_of_exists_ne_mean (n : ℕ) (p : ℕ → ℝ)
    (hex : ∃ i ∈ Finset.range n, p i ≠ noTraderClearingPrice n p) :
    ∃ i ∈ Finset.range n, p i < noTraderClearingPrice n p := by
  classical
  by_contra hnone
  push Not at hnone
  have hall : ∀ i ∈ Finset.range n, p i - noTraderClearingPrice n p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.mpr (hnone i hi)).mp
      (sum_sub_mean_eq_zero n p)
  rcases hex with ⟨i, hi, hne⟩; exact hne (sub_eq_zero.mp (hall i hi))

private lemma exists_gt_of_exists_ne_mean (n : ℕ) (p : ℕ → ℝ)
    (hex : ∃ i ∈ Finset.range n, p i ≠ noTraderClearingPrice n p) :
    ∃ i ∈ Finset.range n, noTraderClearingPrice n p < p i := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i ∈ Finset.range n, (noTraderClearingPrice n p - p i) = 0 := by
    simpa [Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_sub_mean_eq_zero n p)
  have hall : ∀ i ∈ Finset.range n, noTraderClearingPrice n p - p i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.mpr (hnone i hi)).mp hzero
  rcases hex with ⟨i, hi, hne⟩; exact hne (sub_eq_zero.mp (hall i hi)).symm

/-- The no-trader clearing price maximizes executed trading volume over all `q : ℝ`. -/
theorem noTraderClearingPrice_max_volume {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) (q : ℝ) :
    noTraderVolume K n p q ≤ noTraderVolume K n p (noTraderClearingPrice n p) := by
  have heq := (buyDemand_eq_mmSellSupply_iff hK hn p (noTraderClearingPrice n p)).mpr rfl
  have hvol : noTraderVolume K n p (noTraderClearingPrice n p) =
      buyDemand K n p (noTraderClearingPrice n p) := by rw [noTraderVolume_def, heq, min_self]
  have hvol' : noTraderVolume K n p (noTraderClearingPrice n p) =
      mmSellSupply K n p (noTraderClearingPrice n p) := by rw [← heq, hvol]
  rcases le_total q (noTraderClearingPrice n p) with hle | hge
  · exact (min_le_right _ _).trans
      ((mmSellSupply_monotone hK.le n p hle).trans (le_of_eq hvol'.symm))
  · exact (min_le_left _ _).trans ((buyDemand_antitone hK.le n p hge).trans (le_of_eq hvol.symm))

/-- Strict volume maximization: when limit prices are not all equal to `noTraderClearingPrice n p`,
any distinct price `q ≠ noTraderClearingPrice n p` achieves strictly smaller volume. -/
theorem noTraderClearingPrice_strict_max_volume {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) {q : ℝ} (hq : q ≠ noTraderClearingPrice n p)
    (hex : ∃ i ∈ Finset.range n, p i ≠ noTraderClearingPrice n p) :
    noTraderVolume K n p q < noTraderVolume K n p (noTraderClearingPrice n p) := by
  have heq := (buyDemand_eq_mmSellSupply_iff hK hn p (noTraderClearingPrice n p)).mpr rfl
  have hvol : noTraderVolume K n p (noTraderClearingPrice n p) =
      buyDemand K n p (noTraderClearingPrice n p) := by rw [noTraderVolume_def, heq, min_self]
  have hvol' : noTraderVolume K n p (noTraderClearingPrice n p) =
      mmSellSupply K n p (noTraderClearingPrice n p) := by rw [← heq, hvol]
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · exact (min_le_right _ _).trans_lt ((mmSellSupply_strict_monotone hK n p hlt
      (exists_lt_of_exists_ne_mean n p hex)).trans_eq hvol'.symm)
  · exact (min_le_left _ _).trans_lt ((buyDemand_strict_antitone hK n p hgt
      (exists_gt_of_exists_ne_mean n p hex)).trans_eq hvol.symm)

end NoTrader

/-! ### Section 2: Strategic-Seller Clearing Price Rule -/

section StrategicClearing

/-- Strategic seller supply at candidate clearing price `q` for submitted ask price `s` and
slope `K`: `K * max (q - s) 0`. -/
noncomputable def strategicSupply (K s q : ℝ) : ℝ := K * max (q - s) 0

/-- Definitional unfolding of `strategicSupply`. -/
theorem strategicSupply_def (K s q : ℝ) : strategicSupply K s q = K * max (q - s) 0 := by rfl

/-- `strategicSupply` vanishes when `q ≤ s`. -/
@[simp, grind =]
theorem strategicSupply_of_le {K s q : ℝ} (h : q ≤ s) : strategicSupply K s q = 0 := by
  rw [strategicSupply_def, max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- `strategicSupply` equals `K * (q - s)` when `s ≤ q`. -/
theorem strategicSupply_of_ge {K s q : ℝ} (h : s ≤ q) :
    strategicSupply K s q = K * (q - s) := by
  rw [strategicSupply_def, max_eq_left (sub_nonneg.mpr h)]

/-- `strategicSupply` is monotone in `q` when `0 ≤ K`. -/
theorem strategicSupply_monotone {K : ℝ} (hK : 0 ≤ K) (s : ℝ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    strategicSupply K s q₁ ≤ strategicSupply K s q₂ := by
  rw [strategicSupply_def, strategicSupply_def]
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hq s)) hK

/-- `strategicSupply` strictly increases from `q₁` to `q₂` when `0 < K`, `q₁ < q₂`, and `s < q₂`. -/
theorem strategicSupply_strict_monotone {K : ℝ} (hK : 0 < K) (s : ℝ) {q₁ q₂ : ℝ}
    (hq : q₁ < q₂) (hs : s < q₂) : strategicSupply K s q₁ < strategicSupply K s q₂ := by
  rw [strategicSupply_def, strategicSupply_def]
  refine mul_lt_mul_of_pos_left ?_ hK
  rw [max_eq_left (sub_nonneg.mpr hs.le)]
  exact max_lt (sub_lt_sub_right hq s) (sub_pos.mpr hs)

/-- Total sell-side supply from the `n` market makers and the strategic seller submitting `s`. -/
noncomputable def totalSellSupply (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s q : ℝ) : ℝ :=
  mmSellSupply K n p q + strategicSupply K s q

/-- Definitional unfolding of `totalSellSupply`. -/
theorem totalSellSupply_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s q : ℝ) :
    totalSellSupply K n p s q = mmSellSupply K n p q + strategicSupply K s q := by rfl

/-- Executed auction volume with `n` market makers and a strategic seller submitting price `s`. -/
noncomputable def auctionVolume (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s q : ℝ) : ℝ :=
  min (buyDemand K n p q) (totalSellSupply K n p s q)

/-- Definitional unfolding of `auctionVolume`. -/
theorem auctionVolume_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s q : ℝ) :
    auctionVolume K n p s q = min (buyDemand K n p q) (totalSellSupply K n p s q) := by rfl

/-- Strategic-seller clearing price given `n` limit prices `p` and strategic ask `s`. -/
noncomputable def clearingPrice (n : ℕ) (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  if s < noTraderClearingPrice n p then
    ((∑ i ∈ Finset.range n, p i) + s) / (n + 1)
  else noTraderClearingPrice n p

/-- Definitional unfolding of `clearingPrice`. -/
theorem clearingPrice_def (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s =
      if s < noTraderClearingPrice n p then
        ((∑ i ∈ Finset.range n, p i) + s) / (n + 1)
      else noTraderClearingPrice n p := by rfl

/-- Strategic-seller clearing price expressed directly in terms of the order count `n`, limit-price
sum `S`, and strategic ask `s`. -/
noncomputable def clearingPriceOfSum (n : ℕ) (S s : ℝ) : ℝ :=
  if s < S / n then (S + s) / (n + 1) else S / n

/-- Definitional unfolding of `clearingPriceOfSum`. -/
theorem clearingPriceOfSum_def (n : ℕ) (S s : ℝ) :
    clearingPriceOfSum n S s = if s < S / n then (S + s) / (n + 1) else S / n := by rfl

/-- Simplification of `clearingPrice` when the strategic seller is strictly below the no-trader
clearing price. -/
theorem clearingPrice_of_lt {n : ℕ} {p : ℕ → ℝ} {s : ℝ} (h : s < noTraderClearingPrice n p) :
    clearingPrice n p s = ((∑ i ∈ Finset.range n, p i) + s) / (n + 1) := by
  rw [clearingPrice_def, ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- Simplification of `clearingPrice` when the strategic seller meets or exceeds the no-trader
clearing price. -/
theorem clearingPrice_of_le {n : ℕ} {p : ℕ → ℝ} {s : ℝ} (h : noTraderClearingPrice n p ≤ s) :
    clearingPrice n p s = noTraderClearingPrice n p := by
  rw [clearingPrice_def]
  split_ifs with hlt
  · exact absurd h (not_le.mpr hlt)
  · rfl

/-- Compatibility between `clearingPrice` and `clearingPriceOfSum`. -/
theorem clearingPrice_eq_clearingPriceOfSum (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s = clearingPriceOfSum n (∑ i ∈ Finset.range n, p i) s := by
  rw [clearingPrice_def, clearingPriceOfSum_def, noTraderClearingPrice_def]

/-- Indicator representation of the clearing price. -/
theorem clearingPrice_eq_indicator (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s =
      ((∑ i ∈ Finset.range n, p i) + (if s < noTraderClearingPrice n p then s else 0)) /
        ((n : ℝ) + if s < noTraderClearingPrice n p then 1 else 0) := by
  rw [clearingPrice_def, noTraderClearingPrice_def]; split_ifs <;> simp

/-- A strategic seller executes strictly below the clearing price iff
`s < noTraderClearingPrice`. -/
theorem lt_clearingPrice_iff {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    s < clearingPrice n p s ↔ s < noTraderClearingPrice n p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def]
  split_ifs with h
  · refine ⟨fun _ => h, fun h' => ?_⟩
    rw [lt_div_iff₀ hn1_pos]; rw [lt_div_iff₀ hn_pos] at h'; linarith
  · exact ⟨fun hs => absurd hs h, fun hs => absurd hs h⟩

/-- The strategic seller's ask meets or exceeds the clearing price iff it meets or exceeds the
no-trader clearing price. -/
theorem clearingPrice_le_iff {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s ≤ s ↔ noTraderClearingPrice n p ≤ s := by
  rw [← not_lt, ← not_lt, lt_clearingPrice_iff hn p s]

/-- Execution condition `s ≤ clearingPrice n p s` is equivalent to `s ≤ noTraderClearingPrice`. -/
theorem le_clearingPrice_iff {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    s ≤ clearingPrice n p s ↔ s ≤ noTraderClearingPrice n p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def]
  split_ifs with h
  · refine ⟨fun _ => h.le, fun _ => ?_⟩
    rw [le_div_iff₀ hn1_pos]; rw [lt_div_iff₀ hn_pos] at h; linarith
  · exact Iff.rfl

/-- Adding a strategic seller never raises the clearing price above `noTraderClearingPrice n p`. -/
theorem clearingPrice_le_noTraderClearingPrice {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s ≤ noTraderClearingPrice n p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def]
  split_ifs with h
  · rw [div_le_div_iff₀ hn1_pos hn_pos]; rw [lt_div_iff₀ hn_pos] at h; linarith
  · exact le_rfl

/-- The strategic seller strictly lowers the clearing price iff `s < noTraderClearingPrice n p`. -/
theorem clearingPrice_lt_noTraderClearingPrice_iff {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    clearingPrice n p s < noTraderClearingPrice n p ↔ s < noTraderClearingPrice n p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def]
  split_ifs with h
  · refine ⟨fun _ => h, fun h' => ?_⟩
    rw [div_lt_div_iff₀ hn1_pos hn_pos]; rw [lt_div_iff₀ hn_pos] at h'; linarith
  · exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hs => absurd hs h⟩

/-- Sum-form version of `lt_clearingPrice_iff`. -/
theorem lt_clearingPriceOfSum_iff {n : ℕ} (hn : 0 < n) (S s : ℝ) :
    s < clearingPriceOfSum n S s ↔ s < S / n := by
  have h := lt_clearingPrice_iff hn (fun _ => S / n) s
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ _i ∈ Finset.range n, S / n) = S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rwa [clearingPrice_eq_clearingPriceOfSum, noTraderClearingPrice_def, hsum] at h

/-- Sum-form version of `clearingPrice_le_noTraderClearingPrice`. -/
theorem clearingPriceOfSum_le_div {n : ℕ} (hn : 0 < n) (S s : ℝ) :
    clearingPriceOfSum n S s ≤ S / n := by
  have h := clearingPrice_le_noTraderClearingPrice hn (fun _ => S / n) s
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ _i ∈ Finset.range n, S / n) = S := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  rwa [clearingPrice_eq_clearingPriceOfSum, noTraderClearingPrice_def, hsum] at h

private lemma imbalance_strategic_eq (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s q : ℝ) :
    buyDemand K n p q - totalSellSupply K n p s q =
      K * (((∑ i ∈ Finset.range n, p i) - (n : ℝ) * q) - max (q - s) 0) := by
  rw [totalSellSupply_def, sub_add_eq_sub_sub, buyDemand_sub_mmSellSupply, sum_sub_const_eq,
    strategicSupply_def]; ring

private lemma imbalance_nonneg_of_le_clearingPrice {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s q : ℝ)
    (hq : q ≤ clearingPrice n p s) :
    0 ≤ ((∑ i ∈ Finset.range n, p i) - (n : ℝ) * q) - max (q - s) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def] at hq
  split_ifs at hq with hs
  · rw [le_div_iff₀ hn1_pos] at hq; rw [lt_div_iff₀ hn_pos] at hs
    rcases le_or_gt q s with hqs | hqs
    · rw [max_eq_right (sub_nonpos.mpr hqs)]; nlinarith
    · rw [max_eq_left (sub_nonneg.mpr hqs.le)]; linarith
  · rw [max_eq_right (sub_nonpos.mpr (hq.trans (not_lt.mp hs)))]
    rw [le_div_iff₀ hn_pos] at hq; linarith

private lemma imbalance_nonpos_of_clearingPrice_le {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s q : ℝ)
    (hq : clearingPrice n p s ≤ q) :
    ((∑ i ∈ Finset.range n, p i) - (n : ℝ) * q) - max (q - s) 0 ≤ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [clearingPrice_def, noTraderClearingPrice_def] at hq
  split_ifs at hq with hs
  · have hs_lt_cp : s < ((∑ i ∈ Finset.range n, p i) + s) / (n + 1) := by
      rw [lt_div_iff₀ hn1_pos]; rw [lt_div_iff₀ hn_pos] at hs; linarith
    rw [div_le_iff₀ hn1_pos] at hq
    have hsq : s ≤ q := hs_lt_cp.le.trans ((div_le_iff₀ hn1_pos).mpr hq)
    rw [max_eq_left (sub_nonneg.mpr hsq)]; linarith
  · rw [div_le_iff₀ hn_pos] at hq
    have hmax : 0 ≤ max (q - s) 0 := le_max_right _ _; linarith

/-- Characterization of the strategic-seller clearing price as the unique price equating buy
demand and total sell supply when `0 < K` and `0 < n`. -/
theorem buyDemand_eq_totalSellSupply_iff {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) (s q : ℝ) :
    buyDemand K n p q = totalSellSupply K n p s q ↔ q = clearingPrice n p s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← sub_eq_zero, imbalance_strategic_eq, mul_eq_zero]
  constructor
  · rintro (hK0 | himb)
    · linarith
    · rw [clearingPrice_def, noTraderClearingPrice_def]
      split_ifs with hs
      · rw [lt_div_iff₀ hn_pos] at hs
        rcases le_or_gt q s with hqs | hqs
        · rw [max_eq_right (sub_nonpos.mpr hqs)] at himb; nlinarith
        · rw [max_eq_left (sub_nonneg.mpr hqs.le)] at himb; field_simp; linarith
      · have hs' : (∑ i ∈ Finset.range n, p i) ≤ (n : ℝ) * s := by
          linarith [(div_le_iff₀ hn_pos).mp (not_lt.mp hs)]
        rcases le_or_gt q s with hqs | hqs
        · rw [max_eq_right (sub_nonpos.mpr hqs)] at himb; field_simp; linarith
        · rw [max_eq_left (sub_nonneg.mpr hqs.le)] at himb; nlinarith
  · intro hq; right; rw [hq]
    exact le_antisymm
      (imbalance_nonpos_of_clearingPrice_le hn p s (clearingPrice n p s) le_rfl)
      (imbalance_nonneg_of_le_clearingPrice hn p s (clearingPrice n p s) le_rfl)

private lemma exists_ge_mean (n : ℕ) (hn : 0 < n) (p : ℕ → ℝ) :
    ∃ i ∈ Finset.range n, noTraderClearingPrice n p ≤ p i := by
  classical
  by_contra hnone; push Not at hnone
  have hsum : ∑ i ∈ Finset.range n, p i < ∑ _i ∈ Finset.range n, noTraderClearingPrice n p :=
    Finset.sum_lt_sum (fun i hi => (hnone i hi).le)
      ⟨0, Finset.mem_range.mpr hn, hnone 0 (Finset.mem_range.mpr hn)⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, noTraderClearingPrice_def] at hsum
  have hrhs : (n : ℝ) * ((∑ i ∈ Finset.range n, p i) / n) = ∑ i ∈ Finset.range n, p i := by
    field_simp
  linarith

/-- The strategic-seller clearing price maximizes executed auction volume over all `q : ℝ`. -/
theorem clearingPrice_max_volume {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) (s q : ℝ) :
    auctionVolume K n p s q ≤ auctionVolume K n p s (clearingPrice n p s) := by
  have heq := (buyDemand_eq_totalSellSupply_iff hK hn p s (clearingPrice n p s)).mpr rfl
  have hvol : auctionVolume K n p s (clearingPrice n p s) =
      buyDemand K n p (clearingPrice n p s) := by rw [auctionVolume_def, heq, min_self]
  have hvol' : auctionVolume K n p s (clearingPrice n p s) =
      totalSellSupply K n p s (clearingPrice n p s) := by rw [← heq, hvol]
  rcases le_total q (clearingPrice n p s) with hle | hge
  · refine (min_le_right _ _).trans (le_trans ?_ (le_of_eq hvol'.symm))
    rw [totalSellSupply_def, totalSellSupply_def]
    exact add_le_add (mmSellSupply_monotone hK.le n p hle) (strategicSupply_monotone hK.le s hle)
  · exact (min_le_left _ _).trans ((buyDemand_antitone hK.le n p hge).trans (le_of_eq hvol.symm))

/-- Strict volume maximization for the strategic-seller clearing price: whenever either the
strategic seller is active (`s < noTraderClearingPrice n p`) or the market makers do not all quote
the same price, every `q ≠ clearingPrice n p s` achieves strictly smaller auction volume. -/
theorem clearingPrice_strict_max_volume {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (p : ℕ → ℝ) (s : ℝ) {q : ℝ} (hq : q ≠ clearingPrice n p s)
    (hact : s < noTraderClearingPrice n p ∨
      ∃ i ∈ Finset.range n, p i ≠ noTraderClearingPrice n p) :
    auctionVolume K n p s q < auctionVolume K n p s (clearingPrice n p s) := by
  have heq := (buyDemand_eq_totalSellSupply_iff hK hn p s (clearingPrice n p s)).mpr rfl
  have hvol : auctionVolume K n p s (clearingPrice n p s) =
      buyDemand K n p (clearingPrice n p s) := by rw [auctionVolume_def, heq, min_self]
  have hvol' : auctionVolume K n p s (clearingPrice n p s) =
      totalSellSupply K n p s (clearingPrice n p s) := by rw [← heq, hvol]
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [hvol', totalSellSupply_def, totalSellSupply_def]
    rcases hact with hs_lt | hex
    · exact add_lt_add_of_le_of_lt (mmSellSupply_monotone hK.le n p hlt.le)
        (strategicSupply_strict_monotone hK s hlt ((lt_clearingPrice_iff hn p s).mpr hs_lt))
    · by_cases hs_lt : s < noTraderClearingPrice n p
      · exact add_lt_add_of_le_of_lt (mmSellSupply_monotone hK.le n p hlt.le)
          (strategicSupply_strict_monotone hK s hlt ((lt_clearingPrice_iff hn p s).mpr hs_lt))
      · rw [clearingPrice_of_le (not_lt.mp hs_lt)] at hlt ⊢
        exact add_lt_add_of_lt_of_le
          (mmSellSupply_strict_monotone hK n p hlt (exists_lt_of_exists_ne_mean n p hex))
          (strategicSupply_monotone hK.le s hlt.le)
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [hvol]
    refine buyDemand_strict_antitone hK n p hgt ?_
    rcases hact with hs_lt | hex
    · rcases exists_ge_mean n hn p with ⟨i, hi, hge⟩
      exact ⟨i, hi, ((clearingPrice_lt_noTraderClearingPrice_iff hn p s).mpr hs_lt).trans_le hge⟩
    · rcases exists_gt_of_exists_ne_mean n p hex with ⟨i, hi, hgt_mean⟩
      exact ⟨i, hi, (clearingPrice_le_noTraderClearingPrice hn p s).trans_lt hgt_mean⟩

end StrategicClearing

/-! ### Section 3: Strategic Payoff, Quadratic Expansion, Bounds, and Two-Sided Optimum -/

section StrategicPayoff

/-- Executed volume of the strategic seller submitting ask `s` against `n` limit prices `p`. -/
noncomputable def stratExecVol (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ clearingPrice n p s then K * (clearingPrice n p s - s) else 0

/-- Definitional unfolding of `stratExecVol`. -/
theorem stratExecVol_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    stratExecVol K n p s =
      if s ≤ clearingPrice n p s then K * (clearingPrice n p s - s) else 0 := by rfl

/-- Strategic seller payoff when submitting ask `s` against `n` limit prices `p` and benchmark
efficient price `xStar`. -/
noncomputable def stratPayoff (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar s : ℝ) : ℝ :=
  if s ≤ clearingPrice n p s then
    K * (clearingPrice n p s - s) * (clearingPrice n p s - xStar)
  else 0

/-- Definitional unfolding of `stratPayoff`. -/
theorem stratPayoff_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar s : ℝ) :
    stratPayoff K n p xStar s =
      if s ≤ clearingPrice n p s then
        K * (clearingPrice n p s - s) * (clearingPrice n p s - xStar)
      else 0 := by rfl

/-- Strategic seller executed volume parameterized directly by the sum `S = ∑ i < n, p i`. -/
noncomputable def stratExecVolOfSum (K : ℝ) (n : ℕ) (S s : ℝ) : ℝ :=
  if s < S / n then K * ((S + s) / (n + 1) - s) else 0

/-- Definitional unfolding of `stratExecVolOfSum`. -/
theorem stratExecVolOfSum_def (K : ℝ) (n : ℕ) (S s : ℝ) :
    stratExecVolOfSum K n S s = if s < S / n then K * ((S + s) / (n + 1) - s) else 0 := by rfl

/-- Strategic seller payoff parameterized directly by the sum `S = ∑ i < n, p i`. -/
noncomputable def stratPayoffOfSum (K : ℝ) (n : ℕ) (S xStar s : ℝ) : ℝ :=
  if s < S / n then K * ((S + s) / (n + 1) - s) * ((S + s) / (n + 1) - xStar) else 0

/-- Definitional unfolding of `stratPayoffOfSum`. -/
theorem stratPayoffOfSum_def (K : ℝ) (n : ℕ) (S xStar s : ℝ) :
    stratPayoffOfSum K n S xStar s =
      if s < S / n then K * ((S + s) / (n + 1) - s) * ((S + s) / (n + 1) - xStar) else 0 := by rfl

/-- `stratPayoff` factors into `stratExecVol` times the clearing spread `clearingPrice - xStar`. -/
theorem stratPayoff_eq_stratExecVol_mul (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar s : ℝ) :
    stratPayoff K n p xStar s = stratExecVol K n p s * (clearingPrice n p s - xStar) := by
  rw [stratPayoff_def, stratExecVol_def]; split_ifs <;> ring

/-- Strict vs non-strict execution threshold agree for `stratPayoff`. -/
theorem stratPayoff_eq_lt (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar s : ℝ) :
    stratPayoff K n p xStar s =
      if s < clearingPrice n p s then
        K * (clearingPrice n p s - s) * (clearingPrice n p s - xStar)
      else 0 := by
  rw [stratPayoff_def]
  by_cases hlt : s < clearingPrice n p s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt.le), ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    split_ifs with hle
    · rw [le_antisymm (not_lt.mp hlt) hle]; ring
    · rfl

/-- `stratExecVol` equals `stratExecVolOfSum` evaluated at `∑ i ∈ Finset.range n, p i`, for all
`n : ℕ` and `s : ℝ` (including the boundary `s = S / n`). -/
theorem stratExecVol_eq_stratExecVolOfSum (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    stratExecVol K n p s = stratExecVolOfSum K n (∑ i ∈ Finset.range n, p i) s := by
  by_cases hn : n = 0
  · subst hn
    rw [stratExecVol_def, stratExecVolOfSum_def, clearingPrice_def, noTraderClearingPrice_def]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero, zero_add, div_one]
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · simp [hlt]
    · simp
    · simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [stratExecVol_def, stratExecVolOfSum_def]
    by_cases hlt : s < (∑ i ∈ Finset.range n, p i) / n
    · have hlt_mean : s < noTraderClearingPrice n p := by rwa [noTraderClearingPrice_def]
      have hle_cp : s ≤ clearingPrice n p s := (le_clearingPrice_iff hn_pos p s).mpr hlt_mean.le
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle_cp), ite_eq_left_of_eq_true _ _ (eq_true hlt),
        clearingPrice_of_lt hlt_mean]
    · have hge_mean : noTraderClearingPrice n p ≤ s := by
        rw [noTraderClearingPrice_def]; exact not_lt.mp hlt
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), clearingPrice_of_le hge_mean]
      split_ifs with hle
      · rw [le_antisymm hge_mean hle, sub_self, mul_zero]
      · rfl

/-- `stratPayoff` equals `stratPayoffOfSum` evaluated at `∑ i ∈ Finset.range n, p i`, for all
`n : ℕ` and `s : ℝ` (including the boundary `s = S / n`). -/
theorem stratPayoff_eq_stratPayoffOfSum (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar s : ℝ) :
    stratPayoff K n p xStar s =
      stratPayoffOfSum K n (∑ i ∈ Finset.range n, p i) xStar s := by
  rw [stratPayoff_eq_stratExecVol_mul, stratExecVol_eq_stratExecVolOfSum,
    stratExecVolOfSum_def, stratPayoffOfSum_def, clearingPrice_def, noTraderClearingPrice_def]
  split_ifs with h
  · ring
  · simp

/-- `stratExecVol` is nonnegative whenever `0 ≤ K`. -/
theorem stratExecVol_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) (s : ℝ) :
    0 ≤ stratExecVol K n p s := by
  rw [stratExecVol_def]; split_ifs with h
  · exact mul_nonneg hK (sub_nonneg.mpr h)
  · exact le_rfl

/-- Two-sided clearing price `(S + s) / (n + 1)` without the directional activation threshold. -/
noncomputable def twoSidedClearingPrice (n : ℕ) (S s : ℝ) : ℝ := (S + s) / (n + 1)

/-- Definitional unfolding of `twoSidedClearingPrice`. -/
theorem twoSidedClearingPrice_def (n : ℕ) (S s : ℝ) :
    twoSidedClearingPrice n S s = (S + s) / (n + 1) := by rfl

/-- Two-sided strategic trader payoff `K * (twoSidedClearingPrice n S s - s) *
(twoSidedClearingPrice n S s - xStar)`. -/
noncomputable def twoSidedPayoff (K : ℝ) (n : ℕ) (S xStar s : ℝ) : ℝ :=
  K * (twoSidedClearingPrice n S s - s) * (twoSidedClearingPrice n S s - xStar)

/-- Definitional unfolding of `twoSidedPayoff`. -/
theorem twoSidedPayoff_def (K : ℝ) (n : ℕ) (S xStar s : ℝ) :
    twoSidedPayoff K n S xStar s =
      K * (twoSidedClearingPrice n S s - s) * (twoSidedClearingPrice n S s - xStar) := by rfl

/-- On the active region `s < S / n`, `stratPayoffOfSum` agrees with `twoSidedPayoff`. -/
theorem stratPayoffOfSum_eq_twoSidedPayoff_of_lt (K : ℝ) (n : ℕ) (S xStar s : ℝ)
    (hs : s < S / n) :
    stratPayoffOfSum K n S xStar s = twoSidedPayoff K n S xStar s := by
  rw [stratPayoffOfSum_def, twoSidedPayoff_def, twoSidedClearingPrice_def,
    ite_eq_left_of_eq_true _ _ (eq_true hs)]

/-- Unconditional quadratic polynomial expansion of the two-sided payoff in `s`. -/
theorem twoSidedPayoff_eq_quadratic (K : ℝ) (n : ℕ) (S xStar s : ℝ) :
    twoSidedPayoff K n S xStar s =
      s ^ 2 * (-K * n / (n + 1 : ℝ) ^ 2) +
        s * (K * S * (1 - n) / (n + 1 : ℝ) ^ 2 + xStar * K * n / (n + 1 : ℝ)) +
        (K * S ^ 2 / (n + 1 : ℝ) ^ 2 - xStar * K * S / (n + 1 : ℝ)) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [twoSidedPayoff_def, twoSidedClearingPrice_def]; field_simp; ring

/-- Quadratic polynomial expansion of `stratPayoffOfSum` on the active region `s < S / n`. -/
theorem stratPayoffOfSum_eq_quadratic (K : ℝ) (n : ℕ) (S xStar s : ℝ) (hs : s < S / n) :
    stratPayoffOfSum K n S xStar s =
      s ^ 2 * (-K * n / (n + 1 : ℝ) ^ 2) +
        s * (K * S * (1 - n) / (n + 1 : ℝ) ^ 2 + xStar * K * n / (n + 1 : ℝ)) +
        (K * S ^ 2 / (n + 1 : ℝ) ^ 2 - xStar * K * S / (n + 1 : ℝ)) := by
  rw [stratPayoffOfSum_eq_twoSidedPayoff_of_lt K n S xStar s hs, twoSidedPayoff_eq_quadratic]

private lemma abs_twoSided_sub_self_le {n : ℕ} (hn : 0 < n) (S s : ℝ) :
    |(S + s) / (n + 1) - s| ≤ |S / n - s| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid : (S + s) / ((n : ℝ) + 1) - s = ((n : ℝ) / ((n : ℝ) + 1)) * (S / n - s) := by
    field_simp; ring
  have hratio_le : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (n : ℝ) / ((n : ℝ) + 1) * |S / n - s| ≤ 1 * |S / n - s| :=
      mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _)
    _ = |S / n - s| := one_mul _

private lemma abs_twoSided_sub_xStar_le {n : ℕ} (hn : 0 < n) (S s xStar : ℝ) :
    |(S + s) / (n + 1) - xStar| ≤ |S / n| + |s| + |xStar| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid : (S + s) / ((n : ℝ) + 1) =
      ((n : ℝ) / ((n : ℝ) + 1)) * (S / n) + (1 / ((n : ℝ) + 1)) * s := by field_simp
  have h1_nonneg : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have h2_nonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h1_le : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  have h2_le : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  have hmean : |(S + s) / ((n : ℝ) + 1)| ≤ |S / n| + |s| := by
    rw [hid]
    calc
      |((n : ℝ) / ((n : ℝ) + 1)) * (S / n) + (1 / ((n : ℝ) + 1)) * s|
          ≤ |((n : ℝ) / ((n : ℝ) + 1)) * (S / n)| + |(1 / ((n : ℝ) + 1)) * s| := abs_add_le _ _
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * |S / n| + (1 / ((n : ℝ) + 1)) * |s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1_nonneg, abs_of_nonneg h2_nonneg]
      _ ≤ 1 * |S / n| + 1 * |s| := add_le_add
        (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
        (mul_le_mul_of_nonneg_right h2_le (abs_nonneg _))
      _ = |S / n| + |s| := by ring
  exact (abs_sub _ _).trans (add_le_add hmean le_rfl)

/-- Quadratic upper bound on `stratPayoffOfSum` when `0 < n`. -/
theorem stratPayoffOfSum_bound (K : ℝ) {n : ℕ} (hn : 0 < n) (S xStar s : ℝ) :
    |stratPayoffOfSum K n S xStar s| ≤ |K| * (|S / n - s| * (|S / n| + |s| + |xStar|)) := by
  rw [stratPayoffOfSum_def]
  split_ifs with hs
  · rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_twoSided_sub_self_le hn S s)
      (abs_twoSided_sub_xStar_le hn S s xStar) (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  · rw [abs_zero]; positivity

/-- Linear upper bound on `stratExecVolOfSum` when `0 < n`. -/
theorem stratExecVolOfSum_bound (K : ℝ) {n : ℕ} (hn : 0 < n) (S s : ℝ) :
    |stratExecVolOfSum K n S s| ≤ |K| * |S / n - s| := by
  rw [stratExecVolOfSum_def]
  split_ifs with hs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_twoSided_sub_self_le hn S s) (abs_nonneg _)
  · rw [abs_zero]; positivity

/-- Linear upper bound on `stratExecVol` when `0 < n`. -/
theorem stratExecVol_bound (K : ℝ) {n : ℕ} (hn : 0 < n) (p : ℕ → ℝ) (s : ℝ) :
    |stratExecVol K n p s| ≤ |K| * |noTraderClearingPrice n p - s| := by
  rw [stratExecVol_eq_stratExecVolOfSum, noTraderClearingPrice_def]
  exact stratExecVolOfSum_bound K hn (∑ i ∈ Finset.range n, p i) s

/-- Full-information optimal mean `((n * (n + 1) * xStar - (n - 1) * S) / (2 * n))` maximizing
the two-sided payoff when `0 < n` and `0 < K`. -/
noncomputable def fullInfoOptMean (n : ℕ) (S xStar : ℝ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) + 1) * xStar - ((n : ℝ) - 1) * S) / (2 * (n : ℝ))

/-- Definitional unfolding of `fullInfoOptMean`. -/
theorem fullInfoOptMean_def (n : ℕ) (S xStar : ℝ) :
    fullInfoOptMean n S xStar =
      ((n : ℝ) * ((n : ℝ) + 1) * xStar - ((n : ℝ) - 1) * S) / (2 * (n : ℝ)) := by rfl

/-- At `fullInfoOptMean n S xStar`, the two-sided clearing price halves the spread `S / n - xStar`
between the no-trader clearing price and the efficient price `xStar`. -/
theorem twoSidedClearingPrice_fullInfoOptMean_sub {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    twoSidedClearingPrice n S (fullInfoOptMean n S xStar) - xStar = (S / n - xStar) / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [twoSidedClearingPrice_def, fullInfoOptMean_def]; field_simp; ring

/-- Completing-the-square identity for the two-sided payoff around `fullInfoOptMean n S xStar`. -/
theorem twoSidedPayoff_sub_eq_sq (K : ℝ) {n : ℕ} (hn : 0 < n) (S xStar s : ℝ) :
    twoSidedPayoff K n S xStar (fullInfoOptMean n S xStar) - twoSidedPayoff K n S xStar s =
      K * n / (n + 1 : ℝ) ^ 2 * (s - fullInfoOptMean n S xStar) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [twoSidedPayoff_eq_quadratic, twoSidedPayoff_eq_quadratic, fullInfoOptMean_def]
  field_simp; ring

/-- Global optimality of `fullInfoOptMean n S xStar` for `twoSidedPayoff` when `0 ≤ K` and
`0 < n`. -/
theorem twoSidedPayoff_le_fullInfoOptMean {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 0 < n)
    (S xStar s : ℝ) :
    twoSidedPayoff K n S xStar s ≤ twoSidedPayoff K n S xStar (fullInfoOptMean n S xStar) := by
  rw [← sub_nonneg, twoSidedPayoff_sub_eq_sq K hn S xStar s]; positivity

/-- Strict uniqueness of the optimizer `fullInfoOptMean n S xStar` when `0 < K` and `0 < n`. -/
theorem twoSidedPayoff_lt_fullInfoOptMean {K : ℝ} (hK : 0 < K) {n : ℕ} (hn : 0 < n)
    (S xStar : ℝ) {s : ℝ} (hs : s ≠ fullInfoOptMean n S xStar) :
    twoSidedPayoff K n S xStar s < twoSidedPayoff K n S xStar (fullInfoOptMean n S xStar) := by
  rw [← sub_pos, twoSidedPayoff_sub_eq_sq K hn S xStar s]
  have hsq : 0 < (s - fullInfoOptMean n S xStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
  have hcoeff : 0 < K * (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by positivity
  exact mul_pos hcoeff hsq

private lemma fullInfoOptMean_sub_div {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    fullInfoOptMean n S xStar - S / n = (((n : ℝ) + 1) / 2) * (xStar - S / n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [fullInfoOptMean_def]; field_simp; ring

/-- `fullInfoOptMean n S xStar` lies strictly below `S / n` iff `xStar < S / n`. -/
theorem fullInfoOptMean_lt_div_iff {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    fullInfoOptMean n S xStar < S / n ↔ xStar < S / n := by
  have hpos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  rw [← sub_lt_zero, ← sub_lt_zero (a := xStar), fullInfoOptMean_sub_div hn]
  refine ⟨fun hm => ?_, fun hb => mul_neg_of_pos_of_neg hpos hb⟩
  by_contra hge; push Not at hge; linarith [mul_nonneg (le_of_lt hpos) hge]

/-- `fullInfoOptMean n S xStar` lies at or below `S / n` iff `xStar ≤ S / n`. -/
theorem fullInfoOptMean_le_div_iff {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    fullInfoOptMean n S xStar ≤ S / n ↔ xStar ≤ S / n := by
  have hpos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  rw [← sub_nonpos, ← sub_nonpos (a := xStar), fullInfoOptMean_sub_div hn]
  refine ⟨fun hm => ?_, fun hb => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hb⟩
  by_contra hgt; push Not at hgt; linarith [mul_pos hpos hgt]

end StrategicPayoff

/-! ### Section 4: Geometric Line-Intercept Illustration -/

section Illustration

/-- Affine line `x ↦ -K * n * x + K * S - K * n * xStar` relating the clearing spread
`x = P^{cl} - P^*` and the executed volume `y = K * (P^{cl} - s)`. -/
noncomputable def illustrationLine (K : ℝ) (n : ℕ) (S xStar x : ℝ) : ℝ :=
  -K * n * x + K * S - K * n * xStar

/-- Definitional unfolding of `illustrationLine`. -/
theorem illustrationLine_def (K : ℝ) (n : ℕ) (S xStar x : ℝ) :
    illustrationLine K n S xStar x = -K * n * x + K * S - K * n * xStar := by rfl

/-- Every strategic price `s` maps `(x, y) = ((S + s)/(n + 1) - xStar, K * ((S + s)/(n + 1) - s))`
onto `illustrationLine`. -/
theorem illustration_point_on_line (K : ℝ) (n : ℕ) (S xStar s : ℝ) :
    K * ((S + s) / (n + 1) - s) =
      illustrationLine K n S xStar ((S + s) / (n + 1) - xStar) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [illustrationLine_def]; field_simp; ring

/-- The product `x * y` equals the two-sided payoff `twoSidedPayoff K n S xStar s`. -/
theorem illustration_area_eq_twoSidedPayoff (K : ℝ) (n : ℕ) (S xStar s : ℝ) :
    ((S + s) / (n + 1) - xStar) * (K * ((S + s) / (n + 1) - s)) =
      twoSidedPayoff K n S xStar s := by
  rw [twoSidedPayoff_def, twoSidedClearingPrice_def]; ring

/-- At `s = S / n` (`0 < n`), `(x, y)` hits the `x`-intercept `(S / n - xStar, 0)` on
`illustrationLine`. -/
theorem illustration_x_intercept (K : ℝ) {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    (S + S / n) / (n + 1) - xStar = S / n - xStar ∧
      K * ((S + S / n) / (n + 1) - S / n) = 0 ∧
      illustrationLine K n S xStar (S / n - xStar) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [illustrationLine_def]
  refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

/-- At `s = (n + 1) * xStar - S`, `(x, y)` hits the `y`-intercept `(0, K * (S - n * xStar))` on
`illustrationLine`. -/
theorem illustration_y_intercept (K : ℝ) (n : ℕ) (S xStar : ℝ) :
    (S + ((n + 1) * xStar - S)) / (n + 1) - xStar = 0 ∧
      K * ((S + ((n + 1) * xStar - S)) / (n + 1) - ((n + 1) * xStar - S)) =
        K * (S - n * xStar) ∧
      illustrationLine K n S xStar 0 = K * (S - n * xStar) := by
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [illustrationLine_def]
  refine ⟨by field_simp; ring, by field_simp; ring, by ring⟩

/-- At `s = fullInfoOptMean n S xStar` (`0 < n`), `(x, y)` is the midpoint between the intercepts
and `x * y = twoSidedPayoff K n S xStar s`. -/
theorem illustration_midpoint (K : ℝ) {n : ℕ} (hn : 0 < n) (S xStar : ℝ) :
    let s := fullInfoOptMean n S xStar
    let x := (S + s) / (n + 1) - xStar
    let y := K * ((S + s) / (n + 1) - s)
    x = (S / n - xStar) / 2 ∧
      y = K * (S - n * xStar) / 2 ∧
      x * y = twoSidedPayoff K n S xStar s := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp only
  refine ⟨?_, ?_, illustration_area_eq_twoSidedPayoff K n S xStar (fullInfoOptMean n S xStar)⟩
  · rw [fullInfoOptMean_def]; field_simp; ring
  · rw [fullInfoOptMean_def]; field_simp; ring

end Illustration

end Papers.arxiv_2405_09764
