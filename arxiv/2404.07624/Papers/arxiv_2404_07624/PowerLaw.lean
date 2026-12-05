module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Mastikhina, Oleg Senkevich, Dmitry
   Sirotkin, Danila Demin, Stanislav Moiseev, "An improvement of degree-based hashing (DBH)
   graph partition method, using a novel metric", arXiv:2404.07624,
   https://arxiv.org/abs/2404.07624. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Degree Distribution Bounds and Corollaries 5.2.1–5.2.2

Formalization of the power-law integral comparison bounds (`main.tex:380-420`, `main.tex:454-470`)
and the two Corollaries of Section 5.2 (`main.tex:474-505`) of Mastikhina, Senkevich, Sirotkin,
Demin, and Moiseev, *An improvement of degree-based hashing (DBH) graph partition method, using a
novel metric* (`arXiv:2404.07624`), proved under standard Lean axioms.

## Main definitions

- `powerLawSum`: the discrete power-law normalization sum
  `B(α, d_min, d_max) = ∑_{x = d_min}^{d_max} x^(-α)` (`main.tex:382`).
- `dbhDecentralProb`: the DBH decentralized-hashing probability
  `b_i = P(d < d_i) + (1 / 2) * P(d = d_i)` under a discrete power-law degree distribution
  supported on `{d_min, ..., d_max}` (`main.tex:376, 380-386`).

## Main results

- `dbhDecentralProb_bounds`: equation `\label{bi}` (`main.tex:386`).
- `integral_lt_powerLawSum`, `powerLawSum_le_integral_add`, `powerLawSum_lt_integral_add`:
  integral-sum comparison bounds (`main.tex:393`).
- `dbhDecentralProb_lt_upper_bound` and `dbhDecentralProb_tendsto_zero`: equation
  `\label{bi_ineq}` (`main.tex:402`) and the `0 < α < 1` vanishing limit (`main.tex:413`).
- `dbhDecentralProb_gt_general_lower_bound`: equation `\label{general_eq_bi}` (`main.tex:457`).
- `dbhDecentralProb_gt_lower_bound`: **Corollary 5.2.1** (`main.tex:474-497`), proving
  `b_i > (1 - (d_i / d_min)^(1 - α)) / α` for `α > 1` and `d_min ≥ 1`.
- `dbhDecentralProb_gt_half`: **Corollary 5.2.2** (`main.tex:501-504`), proving `b_i > 0.5`
  for `1 < α < 2` and `d_i > d_min * (1 - α / 2)^(-1 / (α - 1))`.
- `powerLaw_corollaries_witness`: non-degenerate concrete witness (`α = 3/2`, `d_min = 1`,
  `d_i = 17`, `d_max = 20`).
-/

public section

namespace Papers.arxiv_2404_07624

/-- The discrete power-law sum `B(α, d_min, d_max) = ∑_{x = d_min}^{d_max} x^(-α)`
(`main.tex:382`). -/
noncomputable def powerLawSum (α : ℝ) (dMin dMax : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc dMin dMax, (x : ℝ) ^ (-α)

/-- The probability `b_i = P(d < d_i) + (1 / 2) * P(d = d_i)` that a random edge incident to a
vertex of degree `d` is decentrally hashed under DBH in a discrete power-law degree distribution
supported on `{d_min, ..., d_max}` (`main.tex:376, 380-386`). -/
noncomputable def dbhDecentralProb (α : ℝ) (dMin dMax d : ℕ) : ℝ :=
  (powerLawSum α dMin (d - 1) + (1 / 2 : ℝ) * (d : ℝ) ^ (-α)) / powerLawSum α dMin dMax

/-- `powerLawSum α dMin dMax` is strictly positive whenever `1 ≤ dMin ≤ dMax`. -/
theorem powerLawSum_pos (α : ℝ) {dMin dMax : ℕ} (hdMin : 1 ≤ dMin) (hle : dMin ≤ dMax) :
    0 < powerLawSum α dMin dMax := by
  rw [powerLawSum]
  refine Finset.sum_pos (fun x hx ↦ ?_) ⟨dMin, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have h1 : 1 ≤ x := hdMin.trans (Finset.mem_Icc.mp hx).1
    exact Nat.cast_pos.mpr (by omega)
  exact Real.rpow_pos_of_pos hx_pos (-α)

/-- `powerLawSum α dMin dMax` is always nonnegative when `1 ≤ dMin`. -/
theorem powerLawSum_nonneg (α : ℝ) {dMin dMax : ℕ} (hdMin : 1 ≤ dMin) :
    0 ≤ powerLawSum α dMin dMax := by
  rw [powerLawSum]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have h1 : 1 ≤ x := hdMin.trans (Finset.mem_Icc.mp hx).1
    exact Nat.cast_pos.mpr (by omega)
  exact (Real.rpow_pos_of_pos hx_pos (-α)).le

/-- Splitting the top term `d` off `B(α, d_min, d)`:
`B(α, d_min, d - 1) + d^(-α) = B(α, d_min, d)` for `1 ≤ d_min ≤ d`. -/
theorem powerLawSum_pred_add (α : ℝ) {dMin d : ℕ} (hdMin : 1 ≤ dMin) (hle : dMin ≤ d) :
    powerLawSum α dMin (d - 1) + (d : ℝ) ^ (-α) = powerLawSum α dMin d := by
  rw [powerLawSum, powerLawSum]
  have hmem : d ∉ Finset.Icc dMin (d - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  have hins : insert d (Finset.Icc dMin (d - 1)) = Finset.Icc dMin d := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← hins, Finset.sum_insert hmem, add_comm]

/-- Equation `\label{bi}` (`main.tex:386`):
`B(α, d_min, d - 1) / B(α, d_min, d_max) < b_i < B(α, d_min, d) / B(α, d_min, d_max)`. -/
theorem dbhDecentralProb_bounds (α : ℝ) {dMin dMax d : ℕ}
    (hdMin : 1 ≤ dMin) (hd_lo : dMin ≤ d) (hd_hi : d ≤ dMax) :
    powerLawSum α dMin (d - 1) / powerLawSum α dMin dMax < dbhDecentralProb α dMin dMax d ∧
      dbhDecentralProb α dMin dMax d < powerLawSum α dMin d / powerLawSum α dMin dMax := by
  have hB_pos : 0 < powerLawSum α dMin dMax := powerLawSum_pos α hdMin (hd_lo.trans hd_hi)
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ (-α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-α)
  rw [dbhDecentralProb]
  constructor
  · exact div_lt_div_of_pos_right (by linarith) hB_pos
  · rw [← powerLawSum_pred_add α hdMin hd_lo]
    exact div_lt_div_of_pos_right (by linarith) hB_pos

/-- `t ↦ t ^ (-α)` is strictly decreasing on `(0, ∞)` when `α > 0`. -/
private theorem strictAntiOn_rpow_neg {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun t : ℝ ↦ t ^ (-α)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have h1 : x ^ α < y ^ α := Real.rpow_lt_rpow (le_of_lt hx) hxy hα
  rw [Real.rpow_neg (le_of_lt hx), Real.rpow_neg (le_of_lt hy)]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx α) h1

/-- Exact integral of `t ^ (-α)` on `[a, b]` for `0 < a ≤ b` and `α ≠ 1`. -/
private theorem integral_rpow_neg_eq {α a b : ℝ} (hα : α ≠ 1) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-α) = (a ^ (1 - α) - b ^ (1 - α)) / (α - 1) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]
    intro h
    linarith
  have hne : -α ≠ -1 := by intro h; apply hα; linarith
  rw [integral_rpow (Or.inr ⟨hne, hzero⟩)]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1]
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hα'' : 1 - α ≠ 0 := by intro h; apply hα; linarith
  field_simp
  ring

/-- Strict single-unit-step lower bound: `∫_x^{x+1} t^(-α) dt < x^(-α)` for `x > 0, α > 0`. -/
private theorem integral_unit_lt_left {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ∫ t in x..(x + 1), t ^ (-α) < x ^ (-α) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc x (x + 1)) :=
    (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le hx ht.1
  have hanti1 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc x (x + 1 / 2)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hanti.mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hanti2 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc (x + 1 / 2) (x + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hanti.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) MeasureTheory.volume x (x + 1 / 2) :=
    hanti1.intervalIntegrable
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) MeasureTheory.volume (x + 1 / 2) (x + 1) :=
    hanti2.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hle1 : ∫ t in x..(x + 1 / 2), t ^ (-α) ≤ ∫ _t in x..(x + 1 / 2), x ^ (-α) :=
    intervalIntegral.integral_mono_on (by linarith) hint1 intervalIntegrable_const fun t ht ↦
      hanti ⟨le_rfl, by linarith⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1
  have hle2 :
      ∫ t in (x + 1 / 2)..(x + 1), t ^ (-α) ≤
        ∫ _t in (x + 1 / 2)..(x + 1), (x + 1 / 2) ^ (-α) :=
    intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const fun t ht ↦
      hanti ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
  have hc1 : ∫ _t in x..(x + 1 / 2), x ^ (-α) = (1 / 2 : ℝ) * x ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hc2 : ∫ _t in (x + 1 / 2)..(x + 1), (x + 1 / 2) ^ (-α) =
      (1 / 2 : ℝ) * (x + 1 / 2) ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hstrict : (x + 1 / 2) ^ (-α) < x ^ (-α) :=
    strictAntiOn_rpow_neg hα hx (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  linarith

/-- Strict single-unit-step upper bound: `(x + 1)^(-α) < ∫_x^{x+1} t^(-α) dt`
for `x > 0, α > 0`. -/
private theorem right_lt_integral_unit {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (x + 1) ^ (-α) < ∫ t in x..(x + 1), t ^ (-α) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc x (x + 1)) :=
    (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le hx ht.1
  have hanti1 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc x (x + 1 / 2)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hanti.mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hanti2 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc (x + 1 / 2) (x + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact hanti.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) MeasureTheory.volume x (x + 1 / 2) :=
    hanti1.intervalIntegrable
  have hint2 :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) MeasureTheory.volume (x + 1 / 2) (x + 1) :=
    hanti2.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hle1 :
      ∫ _t in x..(x + 1 / 2), (x + 1 / 2) ^ (-α) ≤ ∫ t in x..(x + 1 / 2), t ^ (-α) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint1 fun t ht ↦
      hanti ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2
  have hle2 :
      ∫ _t in (x + 1 / 2)..(x + 1), (x + 1) ^ (-α) ≤
        ∫ t in (x + 1 / 2)..(x + 1), t ^ (-α) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 fun t ht ↦
      hanti ⟨by linarith [ht.1], ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2
  have hc1 : ∫ _t in x..(x + 1 / 2), (x + 1 / 2) ^ (-α) = (1 / 2 : ℝ) * (x + 1 / 2) ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hc2 : ∫ _t in (x + 1 / 2)..(x + 1), (x + 1) ^ (-α) = (1 / 2 : ℝ) * (x + 1) ^ (-α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hstrict : (x + 1) ^ (-α) < (x + 1 / 2) ^ (-α) :=
    strictAntiOn_rpow_neg hα (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  linarith

/-- Left integral bound in `main.tex:393`: for `α > 0`, `α ≠ 1`, and `1 ≤ a ≤ b`,
`(a^(1 - α) - (b + 1)^(1 - α)) / (α - 1) < B(α, a, b)`. -/
theorem integral_lt_powerLawSum {α : ℝ} {a b : ℕ}
    (hα : 0 < α) (hα1 : α ≠ 1) (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) ^ (1 - α) - ((b + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) < powerLawSum α a b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (a : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ b + 1)
  rw [← integral_rpow_neg_eq hα1 ha_pos hle]
  have hanti1 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc (a : ℝ) ((a + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a ≤ a + 1))]
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hanti2 :
      AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a + 1 ≤ b + 1))]
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hanti1.intervalIntegrable
    hanti2.intervalIntegrable]
  have hstep1 : ∫ t in (a : ℝ)..((a + 1 : ℕ) : ℝ), t ^ (-α) < (a : ℝ) ^ (-α) := by
    simpa [Nat.cast_add, Nat.cast_one] using integral_unit_lt_left hα ha_pos
  have hstep2 :
      ∫ t in ((a + 1 : ℕ) : ℝ)..((b + 1 : ℕ) : ℝ), t ^ (-α) ≤
        ∑ x ∈ Finset.Ico (a + 1) (b + 1), (x : ℝ) ^ (-α) := by
    refine AntitoneOn.integral_le_sum_Ico (by omega) ?_
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ht.1
  have hsum : (a : ℝ) ^ (-α) + ∑ x ∈ Finset.Ico (a + 1) (b + 1), (x : ℝ) ^ (-α) =
      powerLawSum α a b := by
    rw [powerLawSum]
    have hmem : a ∉ Finset.Ico (a + 1) (b + 1) := by simp
    have hins : insert a (Finset.Ico (a + 1) (b + 1)) = Finset.Icc a b := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [← hins, Finset.sum_insert hmem]
  linarith

/-- Non-strict left integral bound allowing `b = a - 1` (needed for `B(α, d_min, d_i - 1)` when
`d_i = d_min`): `(a^(1 - α) - c^(1 - α)) / (α - 1) ≤ B(α, a, c - 1)` for `1 ≤ a ≤ c`. -/
theorem integral_le_powerLawSum_pred {α : ℝ} {a c : ℕ}
    (hα : 0 < α) (hα1 : α ≠ 1) (ha : 1 ≤ a) (hac : a ≤ c) :
    ((a : ℝ) ^ (1 - α) - (c : ℝ) ^ (1 - α)) / (α - 1) ≤ powerLawSum α a (c - 1) := by
  rcases eq_or_lt_of_le hac with rfl | hlt
  · have hemp : Finset.Icc a (a - 1) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and, not_le]
      intro _
      omega
    rw [powerLawSum, hemp, Finset.sum_empty, sub_self, zero_div]
  · have hsub : a ≤ c - 1 := by omega
    have hsucc : c - 1 + 1 = c := by omega
    have hstrict := integral_lt_powerLawSum hα hα1 ha hsub
    rw [hsucc] at hstrict
    exact hstrict.le

/-- Right integral bound in `main.tex:393` (holds with `≤` for all `1 ≤ a ≤ b`):
`B(α, a, b) ≤ (a^(1 - α) - b^(1 - α)) / (α - 1) + a^(-α)`. -/
theorem powerLawSum_le_integral_add {α : ℝ} {a b : ℕ}
    (hα : 0 < α) (hα1 : α ≠ 1) (ha : 1 ≤ a) (hab : a ≤ b) :
    powerLawSum α a b ≤ ((a : ℝ) ^ (1 - α) - (b : ℝ) ^ (1 - α)) / (α - 1) + (a : ℝ) ^ (-α) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [← integral_rpow_neg_eq hα1 ha_pos hle]
  have hsplit : powerLawSum α a b =
      (a : ℝ) ^ (-α) + ∑ x ∈ Finset.Ico a b, ((x + 1 : ℕ) : ℝ) ^ (-α) := by
    rw [powerLawSum]
    have hmem : a ∉ Finset.Icc (a + 1) b := by simp
    have hins : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [← hins, Finset.sum_insert hmem]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_Ico]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_Icc] at hx₁ hx₂
      omega
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      exact ⟨y + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      congr 1
      exact_mod_cast (by omega : x = x - 1 + 1)
  rw [hsplit]
  have htail : ∑ x ∈ Finset.Ico a b, ((x + 1 : ℕ) : ℝ) ^ (-α) ≤
      ∫ t in (a : ℝ)..(b : ℝ), t ^ (-α) := by
    refine AntitoneOn.sum_le_integral_Ico (f := fun t : ℝ ↦ t ^ (-α)) hab ?_
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  linarith

/-- Strict right integral bound in `main.tex:393` when `a < b`:
`B(α, a, b) < (a^(1 - α) - b^(1 - α)) / (α - 1) + a^(-α)`. -/
theorem powerLawSum_lt_integral_add {α : ℝ} {a b : ℕ}
    (hα : 0 < α) (hα1 : α ≠ 1) (ha : 1 ≤ a) (hab : a < b) :
    powerLawSum α a b < ((a : ℝ) ^ (1 - α) - (b : ℝ) ^ (1 - α)) / (α - 1) + (a : ℝ) ^ (-α) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab.le
  rw [← integral_rpow_neg_eq hα1 ha_pos hle]
  have hanti1 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc (a : ℝ) ((a + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a ≤ a + 1))]
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hanti2 : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.uIcc ((a + 1 : ℕ) : ℝ) (b : ℝ)) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : a + 1 ≤ b))]
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hanti1.intervalIntegrable
    hanti2.intervalIntegrable]
  have hstep1 : ((a + 1 : ℕ) : ℝ) ^ (-α) < ∫ t in (a : ℝ)..((a + 1 : ℕ) : ℝ), t ^ (-α) := by
    simpa [Nat.cast_add, Nat.cast_one] using right_lt_integral_unit hα ha_pos
  have hstep2 :
      ∑ x ∈ Finset.Ico (a + 1) b, ((x + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∫ t in ((a + 1 : ℕ) : ℝ)..(b : ℝ), t ^ (-α) := by
    refine AntitoneOn.sum_le_integral_Ico (f := fun t : ℝ ↦ t ^ (-α)) (by omega) ?_
    exact (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ht.1
  have hsplit : powerLawSum α a b =
      (a : ℝ) ^ (-α) + ((a + 1 : ℕ) : ℝ) ^ (-α) +
        ∑ x ∈ Finset.Ico (a + 1) b, ((x + 1 : ℕ) : ℝ) ^ (-α) := by
    rw [powerLawSum]
    have hmem1 : a ∉ Finset.Icc (a + 1) b := by simp
    have hins1 : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : a + 1 ∉ Finset.Icc (a + 2) b := by simp
    have hins2 : insert (a + 1) (Finset.Icc (a + 2) b) = Finset.Icc (a + 1) b := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← hins1, Finset.sum_insert hmem1, ← hins2, Finset.sum_insert hmem2, add_assoc]
    congr 2
    refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_Ico]; omega
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      exact ⟨y + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      congr 1; exact_mod_cast (by omega : x = x - 1 + 1)
  linarith

/-- Equation `\label{bi_ineq}` (`main.tex:402`): upper bound on `b_i` for `α > 0`, `α ≠ 1`,
and `1 ≤ d_min ≤ d ≤ d_max`. -/
theorem dbhDecentralProb_lt_upper_bound {α : ℝ} {dMin dMax d : ℕ}
    (hα : 0 < α) (hα1 : α ≠ 1) (hdMin : 1 ≤ dMin) (hd_lo : dMin ≤ d) (hd_hi : d ≤ dMax) :
    dbhDecentralProb α dMin dMax d <
      ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) /
        ((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) := by
  have h1 := (dbhDecentralProb_bounds α hdMin hd_lo hd_hi).2
  have hnum_le : powerLawSum α dMin d ≤
      ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α) :=
    powerLawSum_le_integral_add hα hα1 hdMin hd_lo
  have hden_lt :
      ((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) <
        powerLawSum α dMin dMax :=
    integral_lt_powerLawSum hα hα1 hdMin (hd_lo.trans hd_hi)
  have hden_pos : 0 < ((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
    have ha_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt_ab : (dMin : ℝ) < ((dMax + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : dMin < dMax + 1)
    rw [← integral_rpow_neg_eq hα1 ha_pos hlt_ab.le]
    have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc (dMin : ℝ) ((dMax + 1 : ℕ) : ℝ)) :=
      (strictAntiOn_rpow_neg hα).antitoneOn.mono fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
    have hint :
        IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) MeasureTheory.volume (dMin : ℝ)
          ((dMax + 1 : ℕ) : ℝ) := by
      rw [← Set.uIcc_of_le hlt_ab.le] at hanti
      exact hanti.intervalIntegrable
    have hpos_const :
        0 < ∫ _t in (dMin : ℝ)..((dMax + 1 : ℕ) : ℝ), (((dMax + 1 : ℕ) : ℝ) ^ (-α)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_pos (sub_pos.mpr hlt_ab) (Real.rpow_pos_of_pos (by positivity) (-α))
    have hmono :
        ∫ _t in (dMin : ℝ)..((dMax + 1 : ℕ) : ℝ), (((dMax + 1 : ℕ) : ℝ) ^ (-α)) ≤
          ∫ t in (dMin : ℝ)..((dMax + 1 : ℕ) : ℝ), t ^ (-α) :=
      intervalIntegral.integral_mono_on hlt_ab.le intervalIntegrable_const hint fun t ht ↦
        hanti ⟨ht.1, ht.2⟩ ⟨hlt_ab.le, le_rfl⟩ ht.2
    linarith
  have hB_pos : 0 < powerLawSum α dMin dMax := powerLawSum_pos α hdMin (hd_lo.trans hd_hi)
  have hB_d_nonneg : 0 ≤ powerLawSum α dMin d := powerLawSum_nonneg α hdMin
  have hmid :
      powerLawSum α dMin d / powerLawSum α dMin dMax ≤
        (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) /
          (((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) := by
    calc powerLawSum α dMin d / powerLawSum α dMin dMax
        ≤ (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) /
            powerLawSum α dMin dMax := div_le_div_of_nonneg_right hnum_le hB_pos.le
      _ ≤ (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) /
            (((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) :=
          div_le_div_of_nonneg_left (hB_d_nonneg.trans hnum_le) hden_pos hden_lt.le
  have hα_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hden_ne : (dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α) ≠ 0 := by
    intro h
    rw [h, zero_div] at hden_pos
    exact lt_irrefl 0 hden_pos
  have halg :
      (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) /
          (((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1)) =
        ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) /
          ((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)) := by
    field_simp
  linarith

/-- Xie et al. asymptotic result (`main.tex:413`): when `0 < α < 1` and `d_min ≤ d` are fixed,
`b_i → 0` as `d_max → ∞`. -/
theorem dbhDecentralProb_tendsto_zero {α : ℝ} {dMin d : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdMin : 1 ≤ dMin) (hd_lo : dMin ≤ d) :
    Filter.Tendsto (fun dMax : ℕ ↦ dbhDecentralProb α dMin dMax d)
      Filter.atTop (nhds 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα_ne : α ≠ 1 := ne_of_lt hα1
  let c : ℝ := (dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)
  have h_upper_tendsto :
      Filter.Tendsto
        (fun dMax : ℕ ↦ c / ((dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α)))
        Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun dMax : ℕ ↦ ((dMax + 1 : ℕ) : ℝ) ^ (1 - α))
        Filter.atTop Filter.atTop := by
      have hcast : Filter.Tendsto (fun dMax : ℕ ↦ ((dMax + 1 : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact (tendsto_rpow_atTop h1α).comp hcast
    have hden_neg :
        Filter.Tendsto (fun dMax : ℕ ↦ (dMin : ℝ) ^ (1 - α) - ((dMax + 1 : ℕ) : ℝ) ^ (1 - α))
          Filter.atTop Filter.atBot := by
      have hsub : Filter.Tendsto
          (fun dMax : ℕ ↦ -((dMax + 1 : ℕ) : ℝ) ^ (1 - α) + (dMin : ℝ) ^ (1 - α))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.atBot_add (Filter.tendsto_neg_atTop_atBot.comp hpow) tendsto_const_nhds
      simpa [sub_eq_add_neg, add_comm] using hsub
    exact tendsto_const_nhds.div_atBot hden_neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop d] with dMax hdMax
    have hposB := powerLawSum_pos α hdMin (hd_lo.trans hdMax)
    have hnonneg : 0 ≤ powerLawSum α dMin (d - 1) + (1 / 2 : ℝ) * (d : ℝ) ^ (-α) := by
      have h1 := powerLawSum_nonneg α (dMax := d - 1) hdMin
      have h2 : (0 : ℝ) < (d : ℝ) ^ (-α) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-α)
      linarith
    exact div_nonneg hnonneg hposB.le
  · filter_upwards [Filter.eventually_ge_atTop d] with dMax hdMax
    exact (dbhDecentralProb_lt_upper_bound hα0 hα_ne hdMin hd_lo hdMax).le

/-- Equation `\label{general_eq_bi}` (`main.tex:457`): general lower bound on `b_i` for `α > 1`
and `1 ≤ d_min ≤ d ≤ d_max`. -/
theorem dbhDecentralProb_gt_general_lower_bound {α : ℝ} {dMin dMax d : ℕ}
    (hα : 1 < α) (hdMin : 1 ≤ dMin) (hd_lo : dMin ≤ d) (hd_hi : d ≤ dMax) :
    ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) /
        ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) <
      dbhDecentralProb α dMin dMax d := by
  have hα0 : 0 < α := by linarith
  have hα1 : α ≠ 1 := ne_of_gt hα
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have h1 := (dbhDecentralProb_bounds α hdMin hd_lo hd_hi).1
  have hnum_ge :
      ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) ≤ powerLawSum α dMin (d - 1) :=
    integral_le_powerLawSum_pred hα0 hα1 hdMin hd_lo
  have hden_le :
      powerLawSum α dMin dMax ≤
        ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α) :=
    powerLawSum_le_integral_add hα0 hα1 hdMin (hd_lo.trans hd_hi)
  have hB_pos : 0 < powerLawSum α dMin dMax := powerLawSum_pos α hdMin (hd_lo.trans hd_hi)
  have hnum_nonneg : 0 ≤ ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1) := by
    refine div_nonneg ?_ hα_sub.le
    rcases eq_or_lt_of_le hd_lo with rfl | hlt
    · simp
    · have hlt' : (dMin : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hlt
      have ha_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow : (d : ℝ) ^ (1 - α) < (dMin : ℝ) ^ (1 - α) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1' : (d : ℝ) ^ (-(α - 1)) < (dMin : ℝ) ^ (-(α - 1)) :=
          strictAntiOn_rpow_neg hα_sub ha_pos (Set.mem_Ioi.mpr hd_pos) hlt'
        have hexp : -(α - 1) = 1 - α := by ring
        rwa [hexp] at h1'
      linarith
  have hmid :
      (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1)) /
          (((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) ≤
        powerLawSum α dMin (d - 1) / powerLawSum α dMin dMax := by
    calc (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1)) /
            (((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α))
        ≤ (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1)) /
            powerLawSum α dMin dMax :=
          div_le_div_of_nonneg_left hnum_nonneg hB_pos hden_le
      _ ≤ powerLawSum α dMin (d - 1) / powerLawSum α dMin dMax :=
          div_le_div_of_nonneg_right hnum_ge hB_pos.le
  have hden_pos' :
      0 < (dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α) := by
    have hden_pos :
        0 < ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α) :=
      lt_of_lt_of_le hB_pos hden_le
    have hmul :
        (α - 1) * (((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) =
          (dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α) := by
      field_simp
    rw [← hmul]
    exact mul_pos hα_sub hden_pos
  have hα_ne : α - 1 ≠ 0 := ne_of_gt hα_sub
  have hden_ne : (dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α) ≠ 0 :=
    ne_of_gt hden_pos'
  have halg :
      (((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (α - 1)) /
          (((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α)) / (α - 1) + (dMin : ℝ) ^ (-α)) =
        ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) /
          ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) := by
    field_simp
  linarith

/-- **Corollary 5.2.1** (`main.tex:474-497`): in a power-law graph with `α > 1` and `d_min ≥ 1`,
the DBH decentralized-hashing probability `b_i` satisfies
`b_i > (1 - (d_i / d_min)^(1 - α)) / α`. -/
theorem dbhDecentralProb_gt_lower_bound {α : ℝ} {dMin dMax d : ℕ}
    (hα : 1 < α) (hdMin : 1 ≤ dMin) (hd_lo : dMin ≤ d) (hd_hi : d ≤ dMax) :
    (1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α)) / α < dbhDecentralProb α dMin dMax d := by
  have hgen := dbhDecentralProb_gt_general_lower_bound hα hdMin hd_lo hd_hi
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (dMin : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hdMin_pos (1 - α)
  -- Step 1: Divide numerator and denominator by `dMin ^ (1 - α)` (`main.tex:486`).
  have hnum_eq :
      ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) / (dMin : ℝ) ^ (1 - α) =
        1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α) := by
    rw [sub_div, div_self (ne_of_gt hpow_pos), Real.div_rpow hd_pos.le hdMin_pos.le]
  have hden_eq :
      ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) /
          (dMin : ℝ) ^ (1 - α) =
        1 - ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) + (α - 1) * (dMin : ℝ)⁻¹ := by
    rw [add_div, sub_div, div_self (ne_of_gt hpow_pos), Real.div_rpow hdMax_pos.le hdMin_pos.le,
      mul_div_assoc]
    congr 2
    rw [← Real.rpow_sub hdMin_pos]
    have hexp : -α - (1 - α) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
  have hfrac_eq :
      ((dMin : ℝ) ^ (1 - α) - (d : ℝ) ^ (1 - α)) /
          ((dMin : ℝ) ^ (1 - α) - (dMax : ℝ) ^ (1 - α) + (α - 1) * (dMin : ℝ) ^ (-α)) =
        (1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α)) /
          (1 - ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) + (α - 1) * (dMin : ℝ)⁻¹) := by
    rw [← hnum_eq, ← hden_eq, div_div_div_cancel_right₀ (ne_of_gt hpow_pos)]
  -- Step 2: Bound the scaled denominator above by `α` (`main.tex:490-494`).
  have hnum_nonneg : 0 ≤ 1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α) := by
    have hratio : (1 : ℝ) ≤ (d : ℝ) / (dMin : ℝ) := by
      rw [one_le_div hdMin_pos]; exact Nat.cast_le.mpr hd_lo
    have hpow_le : ((d : ℝ) / (dMin : ℝ)) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hratio (by linarith)
    linarith
  have hden_pos :
      0 < 1 - ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) + (α - 1) * (dMin : ℝ)⁻¹ := by
    have hratio : (1 : ℝ) ≤ (dMax : ℝ) / (dMin : ℝ) := by
      rw [one_le_div hdMin_pos]; exact Nat.cast_le.mpr (hd_lo.trans hd_hi)
    have hpow_le : ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hratio (by linarith)
    have hterm : 0 < (α - 1) * (dMin : ℝ)⁻¹ := mul_pos (sub_pos.mpr hα) (inv_pos.mpr hdMin_pos)
    linarith
  have hden_le :
      1 - ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) + (α - 1) * (dMin : ℝ)⁻¹ ≤ α := by
    have hpos_pow : 0 < ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) :=
      Real.rpow_pos_of_pos (div_pos hdMax_pos hdMin_pos) (1 - α)
    have hinv_le : (dMin : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact_mod_cast hdMin
    have hmul_le : (α - 1) * (dMin : ℝ)⁻¹ ≤ α - 1 := by
      nlinarith
    linarith
  have hstep :
      (1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α)) / α ≤
        (1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α)) /
          (1 - ((dMax : ℝ) / (dMin : ℝ)) ^ (1 - α) + (α - 1) * (dMin : ℝ)⁻¹) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  linarith

/-- **Corollary 5.2.2** (`main.tex:501-504`): for `1 < α < 2`, `d_min ≥ 1`, `d ≤ d_max`, and
`d > d_min * (1 - α / 2) ^ (-1 / (α - 1))`, the DBH decentralized-hashing probability satisfies
`b_i > 0.5`. -/
theorem dbhDecentralProb_gt_half {α : ℝ} {dMin dMax d : ℕ}
    (hα1 : 1 < α) (hα2 : α < 2) (hdMin : 1 ≤ dMin) (hd_hi : d ≤ dMax)
    (hd : (dMin : ℝ) * (1 - α / 2) ^ (-(1 : ℝ) / (α - 1)) < (d : ℝ)) :
    (1 / 2 : ℝ) < dbhDecentralProb α dMin dMax d := by
  have hdMin_pos : (0 : ℝ) < (dMin : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < 1 - α / 2 := by linarith
  have hbase_lt_one : 1 - α / 2 < 1 := by linarith
  have hexp_neg : -(1 : ℝ) / (α - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hthresh_gt_one : 1 < (1 - α / 2) ^ (-(1 : ℝ) / (α - 1)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hbase_pos hbase_lt_one hexp_neg
  have hd_gt_dMin : (dMin : ℝ) < (d : ℝ) := by
    calc (dMin : ℝ) = (dMin : ℝ) * 1 := (mul_one _).symm
      _ < (dMin : ℝ) * (1 - α / 2) ^ (-(1 : ℝ) / (α - 1)) :=
        mul_lt_mul_of_pos_left hthresh_gt_one hdMin_pos
      _ < (d : ℝ) := hd
  have hd_lo : dMin ≤ d := by
    have : dMin < d := by exact_mod_cast hd_gt_dMin
    exact this.le
  have hcor1 := dbhDecentralProb_gt_lower_bound hα1 hdMin hd_lo hd_hi
  have hratio_gt : (1 - α / 2) ^ (-(1 : ℝ) / (α - 1)) < (d : ℝ) / (dMin : ℝ) := by
    rwa [lt_div_iff₀ hdMin_pos, mul_comm]
  have hpow_lt :
      ((d : ℝ) / (dMin : ℝ)) ^ (1 - α) <
        ((1 - α / 2) ^ (-(1 : ℝ) / (α - 1))) ^ (1 - α) := by
    have h1 : ((d : ℝ) / (dMin : ℝ)) ^ (-(α - 1)) <
        ((1 - α / 2) ^ (-(1 : ℝ) / (α - 1))) ^ (-(α - 1)) :=
      strictAntiOn_rpow_neg (sub_pos.mpr hα1)
        (Real.rpow_pos_of_pos hbase_pos _)
        (div_pos (by linarith) hdMin_pos)
        hratio_gt
    have hexp : -(α - 1) = 1 - α := by ring
    rwa [hexp] at h1
  have hcancel : ((1 - α / 2) ^ (-(1 : ℝ) / (α - 1))) ^ (1 - α) = 1 - α / 2 := by
    rw [← Real.rpow_mul hbase_pos.le]
    have hα_ne : α - 1 ≠ 0 := by linarith
    have hexp : -(1 : ℝ) / (α - 1) * (1 - α) = 1 := by
      field_simp
      ring
    rw [hexp, Real.rpow_one]
  rw [hcancel] at hpow_lt
  have hhalf : (1 / 2 : ℝ) < (1 - ((d : ℝ) / (dMin : ℝ)) ^ (1 - α)) / α := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < α)]
    linarith
  linarith

/-- Non-degenerate concrete witness verifying joint satisfiability of all hypotheses of
**Corollaries 5.2.1 and 5.2.2** at `α = 3/2`, `d_min = 1`, `d_i = 17`, `d_max = 20`
(since `(1 - (3/2)/2)^(-1/(3/2 - 1)) = (1/4)^(-2) = 16 < 17`). -/
theorem powerLaw_corollaries_witness :
    ∃ (α : ℝ) (dMin dMax d : ℕ),
      1 < α ∧ α < 2 ∧ 1 ≤ dMin ∧ dMin ≤ d ∧ d ≤ dMax ∧
      (dMin : ℝ) * (1 - α / 2) ^ (-(1 : ℝ) / (α - 1)) < (d : ℝ) ∧
      (1 / 2 : ℝ) < dbhDecentralProb α dMin dMax d := by
  refine ⟨(3 / 2 : ℝ), 1, 20, 17, by norm_num, by norm_num, by omega, by omega, by omega, ?_, ?_⟩
  · have hexp : -(1 : ℝ) / ((3 / 2 : ℝ) - 1) = (-2 : ℝ) := by norm_num
    have hbase : (1 : ℝ) - (3 / 2 : ℝ) / 2 = (1 / 4 : ℝ) := by norm_num
    rw [hexp, hbase]
    have hpow : ((1 / 4 : ℝ)) ^ (-2 : ℝ) = 16 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    rw [hpow]
    norm_num
  · refine dbhDecentralProb_gt_half (by norm_num) (by norm_num) (by omega) (by omega) ?_
    have hexp : -(1 : ℝ) / ((3 / 2 : ℝ) - 1) = (-2 : ℝ) := by norm_num
    have hbase : (1 : ℝ) - (3 / 2 : ℝ) / 2 = (1 / 4 : ℝ) := by norm_num
    rw [hexp, hbase]
    have hpow : ((1 / 4 : ℝ)) ^ (-2 : ℝ) = 16 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    rw [hpow]
    norm_num

end Papers.arxiv_2404_07624
