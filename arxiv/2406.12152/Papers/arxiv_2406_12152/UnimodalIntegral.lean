module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform-Partition Riemann-Sum Bounds for Unimodal Functions

This module formalizes uniform-partition upper and lower Riemann-sum estimates for integrals of
real-valued unimodal functions on compact intervals `[a, b]`. These are general unimodal
Riemann-sum auxiliary lemmas retained as support for `PartialError.lean` (`arXiv:2406.12152v4`).

Given `a < b`, a point `xstar ∈ [a, b]` such that `f` is nondecreasing on `[a, xstar]` and
nonincreasing on `[xstar, b]`, and a positive integer `n ≥ 1` with step size `Δ = (b - a) / n` and
grid points `x_i = a + i * Δ`, splitting `[a, b]` into monotone left subintervals, a central cell
straddling `xstar`, and antitone right subintervals yields
`((∑_{i=0}^{n} f(x_i)) - f(xstar)) * Δ ≤ ∫_a^b f(x) dx ≤ ((∑_{i=1}^{n-1} f(x_i)) + f(xstar)) * Δ`.

## Main declarations

- `monotoneOn_riemann_sum_bounds`: left-hand and right-hand uniform Riemann-sum bounds on a
  monotone subgrid.
- `antitoneOn_riemann_sum_bounds`: left-hand and right-hand uniform Riemann-sum bounds on an
  antitone subgrid.
- `unimodal_riemann_sum_bounds_of_monotoneOn`: sharp uniform-partition upper and lower
  Riemann-sum bounds for functions monotone on `[a, xstar]` and antitone on `[xstar, b]`.
- `unimodal_riemann_sum_bounds_of_monotoneOn_of_nonneg_right`: specialization omitting the
  right-endpoint term `f b` from the lower sum when `0 ≤ f b`.
- `unimodal_riemann_sum_bounds_of_monotoneOn_of_endpoints_zero`: interior-grid lower and upper
  bounds when `f a = 0` and `f b = 0`.
- `strictMonoOn_and_strictAntiOn_of_deriv_sign`: strict monotonicity on `[a, xstar]`, strict
  antitonicity on `[xstar, b]`, and strict global maximization at `xstar` from derivative signs on
  `(a, xstar)` and `(xstar, b)`.
- `unimodal_riemann_sum_bounds`: derivative-sign version of the sharp uniform-partition
  Riemann-sum bounds.
- `unimodal_riemann_sum_bounds_of_nonneg_right`: derivative-sign version with `0 ≤ f b` using the
  `Finset.range n` lower sum.
- `unimodal_riemann_sum_bounds_of_endpoints_zero`: derivative-sign version when
  `f a = 0` and `f b = 0`, summing over interior indices `Finset.Ico 1 n`.

## Source correspondence

- General unimodal Riemann-sum auxiliary lemmas retained as support for `PartialError.lean`:
  - Subgrid bounds: `monotoneOn_riemann_sum_bounds`, `antitoneOn_riemann_sum_bounds`.
  - Monotone/antitone unimodal bounds: `unimodal_riemann_sum_bounds_of_monotoneOn`,
    `unimodal_riemann_sum_bounds_of_monotoneOn_of_nonneg_right`,
    `unimodal_riemann_sum_bounds_of_monotoneOn_of_endpoints_zero`.
  - Derivative-sign unimodal bounds: `strictMonoOn_and_strictAntiOn_of_deriv_sign`,
    `unimodal_riemann_sum_bounds`, `unimodal_riemann_sum_bounds_of_nonneg_right`,
    `unimodal_riemann_sum_bounds_of_endpoints_zero`.
-/

public section

namespace Papers.arxiv_2406_12152

open Real

private lemma monotoneOn_cell_integral_bounds {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hmono : MonotoneOn f (Set.Icc u v)) :
    IntervalIntegrable f MeasureTheory.volume u v ∧
      f u * (v - u) ≤ ∫ x in u..v, f x ∧
      (∫ x in u..v, f x) ≤ f v * (v - u) := by
  have hint : IntervalIntegrable f MeasureTheory.volume u v :=
    (Set.uIcc_of_le huv ▸ hmono).intervalIntegrable
  have hconst_u : (∫ _ in u..v, f u) = f u * (v - u) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hconst_v : (∫ _ in u..v, f v) = f v * (v - u) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨hint, ?_, ?_⟩
  · rw [← hconst_u]
    exact intervalIntegral.integral_mono_on huv intervalIntegrable_const hint
      fun x hx ↦ hmono ⟨le_rfl, huv⟩ hx hx.1
  · rw [← hconst_v]
    exact intervalIntegral.integral_mono_on huv hint intervalIntegrable_const
      fun x hx ↦ hmono hx ⟨huv, le_rfl⟩ hx.2

private lemma antitoneOn_cell_integral_bounds {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hanti : AntitoneOn f (Set.Icc u v)) :
    IntervalIntegrable f MeasureTheory.volume u v ∧
      f v * (v - u) ≤ ∫ x in u..v, f x ∧
      (∫ x in u..v, f x) ≤ f u * (v - u) := by
  have hint : IntervalIntegrable f MeasureTheory.volume u v :=
    (Set.uIcc_of_le huv ▸ hanti).intervalIntegrable
  have hneg := monotoneOn_cell_integral_bounds huv hanti.neg
  have hint_neg : (∫ x in u..v, -f x) = -(∫ x in u..v, f x) :=
    intervalIntegral.integral_neg
  refine ⟨hint, ?_, ?_⟩
  · have hupper := hneg.2.2
    simp only [neg_mul] at hupper
    linarith
  · have hlower := hneg.2.1
    simp only [neg_mul] at hlower
    linarith

private lemma unimodal_central_cell_bounds {f : ℝ → ℝ} {u xstar v : ℝ}
    (hux : u ≤ xstar) (hxv : xstar ≤ v)
    (hmono : MonotoneOn f (Set.Icc u xstar)) (hanti : AntitoneOn f (Set.Icc xstar v)) :
    IntervalIntegrable f MeasureTheory.volume u v ∧
      (f u + f v - f xstar) * (v - u) ≤ ∫ x in u..v, f x ∧
      (∫ x in u..v, f x) ≤ f xstar * (v - u) := by
  have hleft := monotoneOn_cell_integral_bounds hux hmono
  have hright := antitoneOn_cell_integral_bounds hxv hanti
  have hint : IntervalIntegrable f MeasureTheory.volume u v := hleft.1.trans hright.1
  have hsplit : (∫ x in u..xstar, f x) + (∫ x in xstar..v, f x) = ∫ x in u..v, f x :=
    intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1
  have hfu : f u ≤ f xstar := hmono ⟨le_rfl, hux⟩ ⟨hux, le_rfl⟩ hux
  have hfv : f v ≤ f xstar := hanti ⟨le_rfl, hxv⟩ ⟨hxv, le_rfl⟩ hxv
  refine ⟨hint, ?_, ?_⟩
  · nlinarith [hleft.2.1, hright.2.1, hsplit]
  · nlinarith [hleft.2.2, hright.2.2, hsplit]

/-- For a function `f` that is nondecreasing on `[a, a + k * Δ]` with `0 ≤ Δ`, the integral of `f`
over `[a, a + k * Δ]` is bounded below by the left uniform Riemann sum and bounded above by the
right uniform Riemann sum across the `k` subintervals of width `Δ`. -/
theorem monotoneOn_riemann_sum_bounds {f : ℝ → ℝ} {a Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℕ)
    (hmono : MonotoneOn f (Set.Icc a (a + (k : ℝ) * Δ))) :
    (∑ i ∈ Finset.range k, f (a + (i : ℝ) * Δ)) * Δ ≤
      ∫ x in a..(a + (k : ℝ) * Δ), f x ∧
    (∫ x in a..(a + (k : ℝ) * Δ), f x) ≤
      (∑ i ∈ Finset.Ico 1 (k + 1), f (a + (i : ℝ) * Δ)) * Δ := by
  let x : ℕ → ℝ := fun i ↦ a + (i : ℝ) * Δ
  have hcell : ∀ i < k,
      IntervalIntegrable f MeasureTheory.volume (x i) (x (i + 1)) ∧
        f (x i) * Δ ≤ ∫ t in x i..x (i + 1), f t ∧
        (∫ t in x i..x (i + 1), f t) ≤ f (x (i + 1)) * Δ := by
    intro i hi
    have hi1 : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    have hik : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi
    have hxi_le : x i ≤ x (i + 1) := by
      dsimp [x]
      nlinarith
    have hsub : Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc a (a + (k : ℝ) * Δ) := by
      intro t ht
      refine ⟨?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ
        linarith [ht.1]
      · have h1 : ((i + 1 : ℕ) : ℝ) * Δ ≤ (k : ℝ) * Δ := mul_le_mul_of_nonneg_right hik hΔ
        linarith [ht.2]
    have hstep : x (i + 1) - x i = Δ := by
      dsimp [x]
      push_cast
      ring
    simpa [hstep] using monotoneOn_cell_integral_bounds hxi_le (hmono.mono hsub)
  have hsum_int :
      (∑ i ∈ Finset.range k, ∫ t in x i..x (i + 1), f t) =
        ∫ t in a..(a + (k : ℝ) * Δ), f t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := k)
      (μ := MeasureTheory.volume) (f := f) (fun i hi ↦ (hcell i hi).1)
    simpa [x] using hadj
  refine ⟨?_, ?_⟩
  · rw [← hsum_int, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hcell i (Finset.mem_range.mp hi)).2.1
  · have hshift :
        (∑ i ∈ Finset.Ico 1 (k + 1), f (x i)) = ∑ i ∈ Finset.range k, f (x (i + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm]
    rw [← hsum_int]
    change (∑ i ∈ Finset.range k, ∫ t in x i..x (i + 1), f t) ≤
      (∑ i ∈ Finset.Ico 1 (k + 1), f (x i)) * Δ
    rw [hshift, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hcell i (Finset.mem_range.mp hi)).2.2

/-- For a function `f` that is nonincreasing on `[a + (k + 1) * Δ, a + n * Δ]` with `0 ≤ Δ` and
`k < n`, the integral of `f` over `[a + (k + 1) * Δ, a + n * Δ]` is bounded below by the right
uniform Riemann sum and bounded above by the left uniform Riemann sum across the `n - (k + 1)`
subintervals of width `Δ`. -/
theorem antitoneOn_riemann_sum_bounds {f : ℝ → ℝ} {a Δ : ℝ} (hΔ : 0 ≤ Δ) {k n : ℕ}
    (hkn : k < n)
    (hanti : AntitoneOn f (Set.Icc (a + ((k + 1 : ℕ) : ℝ) * Δ) (a + (n : ℝ) * Δ))) :
    (∑ i ∈ Finset.Ico (k + 2) (n + 1), f (a + (i : ℝ) * Δ)) * Δ ≤
      ∫ x in (a + ((k + 1 : ℕ) : ℝ) * Δ)..(a + (n : ℝ) * Δ), f x ∧
    (∫ x in (a + ((k + 1 : ℕ) : ℝ) * Δ)..(a + (n : ℝ) * Δ), f x) ≤
      (∑ i ∈ Finset.Ico (k + 1) n, f (a + (i : ℝ) * Δ)) * Δ := by
  let x : ℕ → ℝ := fun i ↦ a + (i : ℝ) * Δ
  have hcell : ∀ i ∈ Finset.Ico (k + 1) n,
      IntervalIntegrable f MeasureTheory.volume (x i) (x (i + 1)) ∧
        f (x (i + 1)) * Δ ≤ ∫ t in x i..x (i + 1), f t ∧
        (∫ t in x i..x (i + 1), f t) ≤ f (x i) * Δ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_lo : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hi_step : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    have hi_hi : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi.2
    have hxi_le : x i ≤ x (i + 1) := by
      dsimp [x]
      nlinarith
    have hsub :
        Set.Icc (x i) (x (i + 1)) ⊆
          Set.Icc (a + ((k + 1 : ℕ) : ℝ) * Δ) (a + (n : ℝ) * Δ) := by
      intro t ht
      refine ⟨?_, ?_⟩
      · have h0 : ((k + 1 : ℕ) : ℝ) * Δ ≤ (i : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hi_lo hΔ
        linarith [ht.1]
      · have h1 : ((i + 1 : ℕ) : ℝ) * Δ ≤ (n : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hi_hi hΔ
        linarith [ht.2]
    have hstep : x (i + 1) - x i = Δ := by
      dsimp [x]
      push_cast
      ring
    simpa [hstep] using antitoneOn_cell_integral_bounds hxi_le (hanti.mono hsub)
  have hsum_int :
      (∑ i ∈ Finset.Ico (k + 1) n, ∫ t in x i..x (i + 1), f t) =
        ∫ t in (a + ((k + 1 : ℕ) : ℝ) * Δ)..(a + (n : ℝ) * Δ), f t :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := x) hkn
      (μ := MeasureTheory.volume) (f := f) (fun i hi ↦ (hcell i (Finset.mem_Ico.mpr hi)).1)
  refine ⟨?_, ?_⟩
  · have hshift :
        (∑ i ∈ Finset.Ico (k + 2) (n + 1), f (x i)) =
          ∑ i ∈ Finset.Ico (k + 1) n, f (x (i + 1)) := by
      rw [← Finset.sum_Ico_add (fun i ↦ f (x i)) (k + 1) n 1]
      exact congrArg₂ Finset.sum (by grind) (funext fun i ↦ by rw [Nat.add_comm 1 i])
    rw [← hsum_int]
    change (∑ i ∈ Finset.Ico (k + 2) (n + 1), f (x i)) * Δ ≤
      ∑ i ∈ Finset.Ico (k + 1) n, ∫ t in x i..x (i + 1), f t
    rw [hshift, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hcell i hi).2.1
  · rw [← hsum_int, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hcell i hi).2.2

/-- Uniform-partition lower and upper Riemann-sum bounds for a unimodal function `f` on `[a, b]`
that is nondecreasing on `[a, xstar]` and nonincreasing on `[xstar, b]` for `xstar ∈ [a, b]`. -/
theorem unimodal_riemann_sum_bounds_of_monotoneOn {f : ℝ → ℝ} {a b xstar : ℝ}
    (hab : a < b) (hxstar : xstar ∈ Set.Icc a b)
    (hmono : MonotoneOn f (Set.Icc a xstar)) (hanti : AntitoneOn f (Set.Icc xstar b))
    {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.range (n + 1), f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  intro Δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hab) hn_pos
  have hΔ_nonneg : 0 ≤ Δ := hΔ_pos.le
  let x : ℕ → ℝ := fun i ↦ a + (i : ℝ) * Δ
  have hxn : x n = b := by
    dsimp [x, Δ]
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  let k : ℕ := min (n - 1) ⌊(xstar - a) / Δ⌋₊
  have hk_lt_n : k < n := by
    have hk_le : k ≤ n - 1 := Nat.min_le_left _ _
    omega
  have hak : a ≤ x k := by
    dsimp [x]
    nlinarith [mul_nonneg (Nat.cast_nonneg k) hΔ_nonneg]
  have hxk_le : x k ≤ xstar := by
    have hk_floor : (k : ℝ) ≤ (⌊(xstar - a) / Δ⌋₊ : ℝ) := by
      exact_mod_cast Nat.min_le_right (n - 1) ⌊(xstar - a) / Δ⌋₊
    have hfloor_le : (⌊(xstar - a) / Δ⌋₊ : ℝ) ≤ (xstar - a) / Δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hxstar.1) hΔ_nonneg)
    have hmul : (k : ℝ) * Δ ≤ xstar - a :=
      (le_div_iff₀ hΔ_pos).mp (hk_floor.trans hfloor_le)
    dsimp [x]
    linarith
  have hxstar_le : xstar ≤ x (k + 1) := by
    rcases le_total ⌊(xstar - a) / Δ⌋₊ (n - 1) with hle | hge
    · have hk_eq : k = ⌊(xstar - a) / Δ⌋₊ := Nat.min_eq_right hle
      have hlt_succ : (xstar - a) / Δ < (k : ℝ) + 1 := by
        rw [hk_eq]
        exact Nat.lt_floor_add_one _
      have hmul : xstar - a < ((k + 1 : ℕ) : ℝ) * Δ := by
        push_cast
        exact (div_lt_iff₀ hΔ_pos).mp hlt_succ
      dsimp [x]
      linarith
    · have hk_eq : k + 1 = n := by
        have hmin : k = n - 1 := Nat.min_eq_left hge
        omega
      rw [hk_eq, hxn]
      exact hxstar.2
  have hxk1_le_b : x (k + 1) ≤ b := by
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt_n
    have hmul : ((k + 1 : ℕ) : ℝ) * Δ ≤ (n : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right hk1_le hΔ_nonneg
    dsimp [x] at hxn ⊢
    linarith
  have hmono_left : MonotoneOn f (Set.Icc a (x k)) :=
    hmono.mono (Set.Icc_subset_Icc_right hxk_le)
  have hanti_right : AntitoneOn f (Set.Icc (x (k + 1)) (x n)) := by
    rw [hxn]
    exact hanti.mono (Set.Icc_subset_Icc_left hxstar_le)
  have hstep1 := monotoneOn_riemann_sum_bounds hΔ_nonneg k hmono_left
  have hstep2 := antitoneOn_riemann_sum_bounds hΔ_nonneg hk_lt_n hanti_right
  have hstep3 := unimodal_central_cell_bounds hxk_le hxstar_le
    (hmono.mono (Set.Icc_subset_Icc_left hak))
    (hanti.mono (Set.Icc_subset_Icc_right hxk1_le_b))
  have hint_left : IntervalIntegrable f MeasureTheory.volume a (x k) :=
    (Set.uIcc_of_le hak ▸ hmono_left).intervalIntegrable
  have hint_right : IntervalIntegrable f MeasureTheory.volume (x (k + 1)) b := by
    have hanti_b : AntitoneOn f (Set.Icc (x (k + 1)) b) := by
      simpa [hxn] using hanti_right
    exact (Set.uIcc_of_le hxk1_le_b ▸ hanti_b).intervalIntegrable
  have hsplit_int :
      ∫ t in a..b, f t =
        (∫ t in a..x k, f t) + (∫ t in x k..x (k + 1), f t) +
          (∫ t in x (k + 1)..b, f t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hint_left hstep3.1
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hstep3.1)
      hint_right
    linarith
  have hcell_width : x (k + 1) - x k = Δ := by
    dsimp [x]
    push_cast
    ring
  have hsum_lower :
      ∑ i ∈ Finset.range (n + 1), f (x i) =
        (∑ i ∈ Finset.range k, f (x i)) + f (x k) + f (x (k + 1)) +
          ∑ i ∈ Finset.Ico (k + 2) (n + 1), f (x i) := by
    have hk2 : k + 2 ≤ n + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ f (x i)) hk2,
      Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_upper :
      ∑ i ∈ Finset.Ico 1 n, f (x i) =
        (∑ i ∈ Finset.Ico 1 (k + 1), f (x i)) + ∑ i ∈ Finset.Ico (k + 1) n, f (x i) :=
    (Finset.sum_Ico_consecutive (fun i ↦ f (x i)) (by omega) (by omega)).symm
  have hstep2_b :
      (∑ i ∈ Finset.Ico (k + 2) (n + 1), f (x i)) * Δ ≤ ∫ t in x (k + 1)..b, f t ∧
        (∫ t in x (k + 1)..b, f t) ≤ (∑ i ∈ Finset.Ico (k + 1) n, f (x i)) * Δ := by
    simpa [x, hxn] using hstep2
  have hstep3_Δ :
      (f (x k) + f (x (k + 1)) - f xstar) * Δ ≤ ∫ t in x k..x (k + 1), f t ∧
        (∫ t in x k..x (k + 1), f t) ≤ f xstar * Δ := by
    simpa [hcell_width] using hstep3.2
  refine ⟨?_, ?_⟩
  · change ((∑ i ∈ Finset.range (n + 1), f (x i)) - f xstar) * Δ ≤ ∫ t in a..b, f t
    rw [hsum_lower, hsplit_int]
    linarith [hstep1.1, hstep2_b.1, hstep3_Δ.1]
  · change (∫ t in a..b, f t) ≤ ((∑ i ∈ Finset.Ico 1 n, f (x i)) + f xstar) * Δ
    rw [hsum_upper, hsplit_int]
    linarith [hstep1.2, hstep2_b.2, hstep3_Δ.2]

/-- When `0 ≤ f b`, the right-endpoint term `f b` in the lower Riemann sum of
`unimodal_riemann_sum_bounds_of_monotoneOn` may be omitted while preserving the lower
bound over `Finset.range n`. -/
theorem unimodal_riemann_sum_bounds_of_monotoneOn_of_nonneg_right {f : ℝ → ℝ} {a b xstar : ℝ}
    (hab : a < b) (hxstar : xstar ∈ Set.Icc a b)
    (hmono : MonotoneOn f (Set.Icc a xstar)) (hanti : AntitoneOn f (Set.Icc xstar b))
    (hfb : 0 ≤ f b) {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.range n, f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  intro Δ
  have hfull := unimodal_riemann_sum_bounds_of_monotoneOn hab hxstar hmono hanti hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hΔ_nonneg : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab.le) hn_pos.le
  have hxn : a + (n : ℝ) * Δ = b := by
    dsimp [Δ]
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  refine ⟨?_, hfull.2⟩
  have hsplit :
      ∑ i ∈ Finset.range (n + 1), f (a + (i : ℝ) * Δ) =
        (∑ i ∈ Finset.range n, f (a + (i : ℝ) * Δ)) + f b := by
    rw [Finset.sum_range_succ, hxn]
  nlinarith [hfull.1, hsplit]

/-- When a unimodal function `f` vanishes at both endpoints (`f a = 0` and `f b = 0`), the uniform
Riemann-sum lower and upper bounds on `[a, b]` both sum purely over the interior grid indices
`1 ≤ i < n`. -/
theorem unimodal_riemann_sum_bounds_of_monotoneOn_of_endpoints_zero {f : ℝ → ℝ}
    {a b xstar : ℝ} (hab : a < b) (hxstar : xstar ∈ Set.Icc a b)
    (hmono : MonotoneOn f (Set.Icc a xstar)) (hanti : AntitoneOn f (Set.Icc xstar b))
    (hfa : f a = 0) (hfb : f b = 0) {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  intro Δ
  have hfull := unimodal_riemann_sum_bounds_of_monotoneOn hab hxstar hmono hanti hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hxn : a + (n : ℝ) * Δ = b := by
    dsimp [Δ]
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  have hsum_eq :
      ∑ i ∈ Finset.range (n + 1), f (a + (i : ℝ) * Δ) =
        ∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ) := by
    rw [Finset.sum_range_succ, hxn, hfb, add_zero,
      ← Finset.sum_range_add_sum_Ico (fun i ↦ f (a + (i : ℝ) * Δ)) hn]
    simp [hfa]
  refine ⟨?_, hfull.2⟩
  rw [← hsum_eq]
  exact hfull.1

/-- If `f` is continuous on `[a, b]`, differentiable on `(a, b)`, has strictly positive derivative
on `(a, xstar)` and strictly negative derivative on `(xstar, b)` for `xstar ∈ (a, b)`, then `f` is
strictly increasing on `[a, xstar]`, strictly decreasing on `[xstar, b]`, and achieves its unique
global maximum on `[a, b]` at `xstar`. -/
theorem strictMonoOn_and_strictAntiOn_of_deriv_sign {f : ℝ → ℝ} {a b xstar : ℝ}
    (hxstar : xstar ∈ Set.Ioo a b) (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo a xstar, 0 < deriv f x)
    (hneg : ∀ x ∈ Set.Ioo xstar b, deriv f x < 0) :
    StrictMonoOn f (Set.Icc a xstar) ∧ StrictAntiOn f (Set.Icc xstar b) ∧
      (∀ x ∈ Set.Icc a b, x ≠ xstar → f x < f xstar) := by
  have hmono : StrictMonoOn f (Set.Icc a xstar) := by
    intro x hx y hy hxy
    have hcont_left : ContinuousOn f (Set.Icc a xstar) :=
      hcont.mono (Set.Icc_subset_Icc_right hxstar.2.le)
    have hdiff_left : DifferentiableOn ℝ f (interior (Set.Icc a xstar)) := by
      rw [interior_Icc]
      exact hdiff.mono (Set.Ioo_subset_Ioo_right hxstar.2.le)
    have hpos_int : ∀ z ∈ interior (Set.Icc a xstar), 0 < deriv f z := by
      rw [interior_Icc]
      exact hpos
    have hlt := (convex_Icc a xstar).mul_sub_lt_image_sub_of_lt_deriv
      hcont_left hdiff_left hpos_int x hx y hy hxy
    linarith
  have hanti : StrictAntiOn f (Set.Icc xstar b) := by
    intro x hx y hy hxy
    have hcont_right : ContinuousOn f (Set.Icc xstar b) :=
      hcont.mono (Set.Icc_subset_Icc_left hxstar.1.le)
    have hdiff_right : DifferentiableOn ℝ f (interior (Set.Icc xstar b)) := by
      rw [interior_Icc]
      exact hdiff.mono (Set.Ioo_subset_Ioo_left hxstar.1.le)
    have hneg_int : ∀ z ∈ interior (Set.Icc xstar b), deriv f z < 0 := by
      rw [interior_Icc]
      exact hneg
    have hlt := (convex_Icc xstar b).image_sub_lt_mul_sub_of_deriv_lt
      hcont_right hdiff_right hneg_int x hx y hy hxy
    linarith
  refine ⟨hmono, hanti, fun x hx hxne ↦ ?_⟩
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact hmono ⟨hx.1, hlt.le⟩ ⟨hxstar.1.le, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, hxstar.2.le⟩ ⟨hgt.le, hx.2⟩ hgt

/-- Sharp uniform-partition Riemann-sum bounds for a function `f` that is continuous on `[a, b]`,
differentiable on `(a, b)`, strictly increasing on `(a, xstar)` via `0 < deriv f x`, and strictly
decreasing on `(xstar, b)` via `deriv f x < 0`. -/
theorem unimodal_riemann_sum_bounds {f : ℝ → ℝ} {a b xstar : ℝ}
    (hab : a < b) (hxstar : xstar ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo a xstar, 0 < deriv f x)
    (hneg : ∀ x ∈ Set.Ioo xstar b, deriv f x < 0)
    {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.range (n + 1), f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  have h := strictMonoOn_and_strictAntiOn_of_deriv_sign hxstar hcont hdiff hpos hneg
  exact unimodal_riemann_sum_bounds_of_monotoneOn hab (Set.Ioo_subset_Icc_self hxstar)
    h.1.monotoneOn h.2.1.antitoneOn hn

/-- Uniform-partition Riemann-sum bounds under the derivative-sign unimodality assumptions together
with `0 ≤ f b`, yielding the lower sum indexed over `Finset.range n`. -/
theorem unimodal_riemann_sum_bounds_of_nonneg_right {f : ℝ → ℝ} {a b xstar : ℝ}
    (hab : a < b) (hxstar : xstar ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo a xstar, 0 < deriv f x)
    (hneg : ∀ x ∈ Set.Ioo xstar b, deriv f x < 0)
    (hfb : 0 ≤ f b) {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.range n, f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  have h := strictMonoOn_and_strictAntiOn_of_deriv_sign hxstar hcont hdiff hpos hneg
  exact unimodal_riemann_sum_bounds_of_monotoneOn_of_nonneg_right hab
    (Set.Ioo_subset_Icc_self hxstar) h.1.monotoneOn h.2.1.antitoneOn hfb hn

/-- Uniform-partition Riemann-sum bounds under the derivative-sign unimodality assumptions when `f`
vanishes at both endpoints (`f a = 0` and `f b = 0`), expressing both bounds via the interior grid
sum over `Finset.Ico 1 n`. -/
theorem unimodal_riemann_sum_bounds_of_endpoints_zero {f : ℝ → ℝ} {a b xstar : ℝ}
    (hab : a < b) (hxstar : xstar ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hpos : ∀ x ∈ Set.Ioo a xstar, 0 < deriv f x)
    (hneg : ∀ x ∈ Set.Ioo xstar b, deriv f x < 0)
    (hfa : f a = 0) (hfb : f b = 0) {n : ℕ} (hn : 1 ≤ n) :
    let Δ : ℝ := (b - a) / (n : ℝ)
    ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) - f xstar) * Δ ≤
      ∫ x in a..b, f x ∧
    (∫ x in a..b, f x) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (a + (i : ℝ) * Δ)) + f xstar) * Δ := by
  have h := strictMonoOn_and_strictAntiOn_of_deriv_sign hxstar hcont hdiff hpos hneg
  exact unimodal_riemann_sum_bounds_of_monotoneOn_of_endpoints_zero hab
    (Set.Ioo_subset_Icc_self hxstar) h.1.monotoneOn h.2.1.antitoneOn hfa hfb hn

end Papers.arxiv_2406_12152

end
