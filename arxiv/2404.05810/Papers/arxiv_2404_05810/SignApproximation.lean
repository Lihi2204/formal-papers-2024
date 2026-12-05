module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2404_05810.GQSP
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Polynomial and Fourier Approximations of the Sign Function (Lemmas 2 & 3)

This module proves Lemma 2 (`lem:Poly_Approximation_of_sign`, `main.tex:161-166`) and Lemma 3
(`lem:Fourier_Approximation_of_sign`, `main.tex:169-185`) of *Ground State Preparation via
Dynamical Cooling* (`arXiv:2404.05810`) unconditionally under standard Lean axioms.

## Main definitions

* `realSign` — the real sign function (`1` for `x > 0`, `-1` for `x < 0`, `0` for `x = 0`).
* `polySignApprox` — explicit odd real polynomial approximating `realSign` on `[-1, 1]` via the
  Jacobi–Anger / Chebyshev expansion of `erf(k x)`.
* `fourierSignApprox` — explicit odd complex Laurent polynomial `S(x) = P((x - x⁻¹) / (2i))`
  approximating `realSign` on `[-π, π]`.
* `fourierSignDegree` — explicit integer degree bound `2 * M - 1 = O((1 / ε) log(2 / δ))`.

## Main results

* `poly_approximation_of_sign` — Lemma 2 (`lem:Poly_Approximation_of_sign`) uniformly for all
  `ε, δ ∈ (0, 1)` with degree `≤ 60 / ε * Real.log (2 / δ)`.
* `poly_approximation_of_sign_le_half` — Lemma 2 with literal `≤ 120 / ε * Real.log (1 / δ)` for
  `ε ∈ (0, 1)` and `δ ∈ (0, 1 / 2]`.
* `fourier_approximation_of_sign` — Lemma 3 (`lem:Fourier_Approximation_of_sign`) uniformly for all
  `ε, δ ∈ (0, 1)` with degree `≤ 120 / ε * Real.log (2 / δ)`.
* `fourier_approximation_of_sign_le_half` — Lemma 3 with literal `≤ 240 / ε * Real.log (1 / δ)`
  for `ε ∈ (0, 1)` and `δ ∈ (0, 1 / 2]`.
-/

public section

noncomputable section

open Real Complex Polynomial Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_05810

/-! ### The Real Sign Function -/

/-- The real sign function returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSign_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

theorem realSign_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign, hx, not_lt.mpr hx.le]

theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

theorem realSign_neg_arg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [realSign_neg h, realSign_pos (neg_pos.mpr h), neg_neg]
  · simp [realSign]
  · rw [realSign_pos h, realSign_neg (neg_lt_zero.mpr h)]

/-! ### Step 1: Gaussian Tail Bound for `TauCeti.Real.erfc` -/

private theorem erfc_le_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.Real.erfc u ≤ Real.exp (-u ^ 2) := by
  have hstep : ∀ b : ℝ, u ≤ b →
      TauCeti.Real.erf b - TauCeti.Real.erf u ≤ Real.exp (-u ^ 2) := by
    intro b hub
    have hint : ∀ a c : ℝ,
        IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume a c := fun a c =>
      (Real.continuous_exp.comp (continuous_pow 2).neg).intervalIntegrable a c
    have hdiff : TauCeti.Real.erf b - TauCeti.Real.erf u =
        2 / Real.sqrt Real.pi * ∫ t in u..b, Real.exp (-t ^ 2) := by
      rw [TauCeti.Real.erf_def, TauCeti.Real.erf_def, ← mul_sub]
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u b)
      linarith
    rw [hdiff]
    have hshift : (∫ t in u..b, Real.exp (-t ^ 2)) =
        ∫ s in (0 : ℝ)..(b - u), Real.exp (-(s + u) ^ 2) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun t : ℝ => Real.exp (-t ^ 2)) u (a := (0 : ℝ)) (b := b - u)
      simpa only [zero_add, sub_add_cancel] using h.symm
    rw [hshift]
    have hmono : (∫ s in (0 : ℝ)..(b - u), Real.exp (-(s + u) ^ 2)) ≤
        ∫ s in (0 : ℝ)..(b - u), Real.exp (-u ^ 2) * Real.exp (-s ^ 2) := by
      refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hub)
        ((Real.continuous_exp.comp
          ((continuous_id.add continuous_const).pow 2).neg).intervalIntegrable _ _)
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable _ _)
        fun s hs => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs0 : 0 ≤ s := hs.1
      nlinarith
    have hfactor : (∫ s in (0 : ℝ)..(b - u), Real.exp (-u ^ 2) * Real.exp (-s ^ 2)) =
        Real.exp (-u ^ 2) * ∫ s in (0 : ℝ)..(b - u), Real.exp (-s ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    calc
      2 / Real.sqrt Real.pi * ∫ s in (0 : ℝ)..(b - u), Real.exp (-(s + u) ^ 2)
        ≤ 2 / Real.sqrt Real.pi *
            (Real.exp (-u ^ 2) * ∫ s in (0 : ℝ)..(b - u), Real.exp (-s ^ 2)) := by
          rw [← hfactor]
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = Real.exp (-u ^ 2) * TauCeti.Real.erf (b - u) := by
          rw [TauCeti.Real.erf_def]; ring
      _ ≤ Real.exp (-u ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (TauCeti.Real.erf_le_one (b - u)) (by positivity)
      _ = Real.exp (-u ^ 2) := mul_one _
  have htend : Tendsto (fun b : ℝ => TauCeti.Real.erf b - TauCeti.Real.erf u)
      atTop (𝓝 (TauCeti.Real.erfc u)) := by
    rw [TauCeti.Real.erfc_def]
    exact TauCeti.Real.tendsto_erf_atTop.sub tendsto_const_nhds
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨u, hstep⟩)

/-! ### Step 2: Generating-Function Summability and Tail Bounds for `Real.besselI` -/

private theorem besselI_neg_right (n : ℕ) (κ : ℝ) :
    Real.besselI (n : ℝ) (-κ) = (-1 : ℝ) ^ n * Real.besselI (n : ℝ) κ := by
  have h1 := Real.hasSum_besselI_natCast n (-κ)
  have h2 := (Real.hasSum_besselI_natCast n κ).mul_left ((-1 : ℝ) ^ n)
  refine h1.unique (h2.congr_fun fun j => ?_)
  have hneg : (-κ / 2) ^ (2 * j + n) = (-1 : ℝ) ^ n * (κ / 2) ^ (2 * j + n) := by
    rw [neg_div, neg_eq_neg_one_mul, mul_pow, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg, mul_div_assoc]

private theorem besselI_nat_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ Real.besselI (n : ℝ) κ := by
  rcases eq_or_lt_of_le hκ with rfl | hpos
  · rw [Real.besselI_zero]; split_ifs <;> norm_num
  · exact (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpos).le

private theorem sum_range_pow_mul_besselI_le {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (N : ℕ) :
    ∑ n ∈ Finset.range N, r ^ n * Real.besselI (n : ℝ) κ ≤ Real.exp (κ / 2 * (r + r⁻¹)) := by
  have htend : Tendsto (fun J : ℕ =>
      ∑ n ∈ Finset.range N, r ^ n *
        ∑ j ∈ Finset.range J, (κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial)))
      atTop (𝓝 (∑ n ∈ Finset.range N, r ^ n * Real.besselI (n : ℝ) κ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((Real.hasSum_besselI_natCast N κ).tendsto_sum_nat).const_mul (r ^ N))
  refine le_of_tendsto htend (Eventually.of_forall fun J => ?_)
  have hrew : (∑ n ∈ Finset.range N, r ^ n *
        ∑ j ∈ Finset.range J, (κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial))) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range J,
        ((κ * r / 2) ^ (p.2 + p.1) / ((p.2 + p.1).factorial : ℝ)) *
          ((κ * r⁻¹ / 2) ^ p.2 / (p.2.factorial : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrpow : (κ * r / 2) ^ (j + n) * (κ * r⁻¹ / 2) ^ j =
        r ^ n * (κ / 2) ^ (2 * j + n) := by
      have h1 : κ * r / 2 = r * (κ / 2) := by ring
      have h2 : κ * r⁻¹ / 2 = r⁻¹ * (κ / 2) := by ring
      rw [h1, h2, mul_pow, mul_pow]
      have hcancel : r ^ (j + n) * (r⁻¹) ^ j = r ^ n := by
        rw [pow_add, mul_comm (r ^ j) (r ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne',
          one_pow, mul_one]
      have hexp : (κ / 2) ^ (j + n) * (κ / 2) ^ j = (κ / 2) ^ (2 * j + n) := by
        rw [← pow_add]; congr 1; omega
      calc
        r ^ (j + n) * (κ / 2) ^ (j + n) * ((r⁻¹) ^ j * (κ / 2) ^ j)
          = (r ^ (j + n) * (r⁻¹) ^ j) * ((κ / 2) ^ (j + n) * (κ / 2) ^ j) := by ring
        _ = r ^ n * (κ / 2) ^ (2 * j + n) := by rw [hcancel, hexp]
    calc
      r ^ n * ((κ / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ)))
        = (r ^ n * (κ / 2) ^ (2 * j + n)) / (((j + n).factorial : ℝ) * (j.factorial : ℝ)) := by
          ring
      _ = ((κ * r / 2) ^ (j + n) * (κ * r⁻¹ / 2) ^ j) /
            (((j + n).factorial : ℝ) * (j.factorial : ℝ)) := by rw [hrpow]
      _ = ((κ * r / 2) ^ (j + n) / ((j + n).factorial : ℝ)) *
            ((κ * r⁻¹ / 2) ^ j / (j.factorial : ℝ)) := by ring
  rw [hrew]
  let injMap : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 + p.1, p.2)
  have hinj : Function.Injective injMap := by
    rintro ⟨n₁, j₁⟩ ⟨n₂, j₂⟩ h
    simp only [injMap, Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hsub : (Finset.range N ×ˢ Finset.range J).image injMap ⊆
      Finset.range (N + J) ×ˢ Finset.range J := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨n, j⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hn, hj⟩
    rw [Finset.mem_range] at hn hj
    dsimp only [injMap]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hj⟩
  have hsum_le :
      (∑ p ∈ Finset.range N ×ˢ Finset.range J,
        ((κ * r / 2) ^ (p.2 + p.1) / ((p.2 + p.1).factorial : ℝ)) *
          ((κ * r⁻¹ / 2) ^ p.2 / (p.2.factorial : ℝ))) ≤
      ∑ q ∈ Finset.range (N + J) ×ˢ Finset.range J,
        ((κ * r / 2) ^ q.1 / (q.1.factorial : ℝ)) *
          ((κ * r⁻¹ / 2) ^ q.2 / (q.2.factorial : ℝ)) := by
    rw [← Finset.sum_image (s := Finset.range N ×ˢ Finset.range J)
      (f := fun q : ℕ × ℕ =>
        ((κ * r / 2) ^ q.1 / (q.1.factorial : ℝ)) * ((κ * r⁻¹ / 2) ^ q.2 / (q.2.factorial : ℝ)))
      (g := injMap) (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by positivity
  have hprod_eq :
      (∑ q ∈ Finset.range (N + J) ×ˢ Finset.range J,
        ((κ * r / 2) ^ q.1 / (q.1.factorial : ℝ)) *
          ((κ * r⁻¹ / 2) ^ q.2 / (q.2.factorial : ℝ))) =
      (∑ a ∈ Finset.range (N + J), (κ * r / 2) ^ a / (a.factorial : ℝ)) *
        (∑ b ∈ Finset.range J, (κ * r⁻¹ / 2) ^ b / (b.factorial : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    exact (Finset.mul_sum _ _ _).symm
  calc
    (∑ p ∈ Finset.range N ×ˢ Finset.range J,
        ((κ * r / 2) ^ (p.2 + p.1) / ((p.2 + p.1).factorial : ℝ)) *
          ((κ * r⁻¹ / 2) ^ p.2 / (p.2.factorial : ℝ)))
      ≤ (∑ a ∈ Finset.range (N + J), (κ * r / 2) ^ a / (a.factorial : ℝ)) *
          (∑ b ∈ Finset.range J, (κ * r⁻¹ / 2) ^ b / (b.factorial : ℝ)) :=
        hsum_le.trans_eq hprod_eq
    _ ≤ Real.exp (κ * r / 2) * Real.exp (κ * r⁻¹ / 2) := by
        refine mul_le_mul (Real.sum_le_exp_of_nonneg (by positivity) _)
          (Real.sum_le_exp_of_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = Real.exp (κ / 2 * (r + r⁻¹)) := by
        rw [← Real.exp_add]; congr 1; ring

private theorem summable_pow_mul_besselI {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    Summable (fun n : ℕ => r ^ n * Real.besselI (n : ℝ) κ) :=
  summable_of_sum_range_le (fun n => mul_nonneg (pow_nonneg hr.le n) (besselI_nat_nonneg n hκ))
    (fun N => sum_range_pow_mul_besselI_le hκ hr N)

private theorem summable_besselI_nat {κ : ℝ} (hκ : 0 ≤ κ) :
    Summable (fun n : ℕ => Real.besselI (n : ℝ) κ) := by
  simpa only [one_pow, one_mul] using summable_pow_mul_besselI hκ one_pos

private theorem tsum_exp_neg_mul_besselI_tail_le {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    {M : ℕ} (hM : 3 * Real.sqrt (κ * L) + 3 * L ≤ (M : ℝ)) :
    (∑' m : ℕ, Real.exp (-κ) * Real.besselI ((m + M : ℕ) : ℝ) κ) ≤ Real.exp (-L) := by
  let u : ℝ := Real.sqrt (L / (κ + L))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_le_one : u ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one (by positivity)]
    linarith
  let r : ℝ := 1 + u
  have hr_gt_one : 1 < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hsum_r := summable_pow_mul_besselI hκ.le hr_pos
  have htsum_r_le : (∑' n : ℕ, r ^ n * Real.besselI (n : ℝ) κ) ≤ Real.exp (κ / 2 * (r + r⁻¹)) :=
    hsum_r.tsum_le_of_sum_range_le (fun N => sum_range_pow_mul_besselI_le hκ.le hr_pos N)
  have hsum_shift : Summable (fun m : ℕ => Real.besselI ((m + M : ℕ) : ℝ) κ) :=
    (summable_nat_add_iff M).mpr (summable_besselI_nat hκ.le)
  have hsum_r_shift : Summable (fun m : ℕ => r ^ (m + M) * Real.besselI ((m + M : ℕ) : ℝ) κ) :=
    (summable_nat_add_iff M).mpr hsum_r
  have htail_r : (∑' m : ℕ, r ^ M * Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
      ∑' n : ℕ, r ^ n * Real.besselI (n : ℝ) κ := by
    have h1 : (∑' m : ℕ, r ^ M * Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
        ∑' m : ℕ, r ^ (m + M) * Real.besselI ((m + M : ℕ) : ℝ) κ := by
      refine Summable.tsum_le_tsum (fun m => ?_) (hsum_shift.mul_left _) hsum_r_shift
      refine mul_le_mul_of_nonneg_right ?_ (besselI_nat_nonneg (m + M) hκ.le)
      exact pow_le_pow_right₀ hr_gt_one.le (Nat.le_add_left M m)
    have h2 : (∑' m : ℕ, r ^ (m + M) * Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
        ∑' n : ℕ, r ^ n * Real.besselI (n : ℝ) κ := by
      have hsplit := hsum_r.sum_add_tsum_nat_add M
      have h0 : 0 ≤ ∑ n ∈ Finset.range M, r ^ n * Real.besselI (n : ℝ) κ :=
        Finset.sum_nonneg fun n _ =>
          mul_nonneg (pow_nonneg hr_pos.le n) (besselI_nat_nonneg n hκ.le)
      linarith
    exact h1.trans h2
  have hbound1 : (∑' m : ℕ, Real.exp (-κ) * Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
      r⁻¹ ^ M * Real.exp (κ * u ^ 2 / (2 * r)) := by
    rw [tsum_mul_left]
    have hdiv : (∑' m : ℕ, Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
        r⁻¹ ^ M * Real.exp (κ / 2 * (r + r⁻¹)) := by
      have hpull : r ^ M * (∑' m : ℕ, Real.besselI ((m + M : ℕ) : ℝ) κ) ≤
          Real.exp (κ / 2 * (r + r⁻¹)) := by
        rw [← tsum_mul_left]
        exact htail_r.trans htsum_r_le
      calc
        ∑' m : ℕ, Real.besselI ((m + M : ℕ) : ℝ) κ
          = r⁻¹ ^ M * (r ^ M * ∑' m : ℕ, Real.besselI ((m + M : ℕ) : ℝ) κ) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
        _ ≤ r⁻¹ ^ M * Real.exp (κ / 2 * (r + r⁻¹)) :=
            mul_le_mul_of_nonneg_left hpull (by positivity)
    have hexp_eq : Real.exp (-κ) * Real.exp (κ / 2 * (r + r⁻¹)) =
        Real.exp (κ * u ^ 2 / (2 * r)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hr_pos.ne']
      simp only [r]
      ring
    calc
      Real.exp (-κ) * ∑' m : ℕ, Real.besselI ((m + M : ℕ) : ℝ) κ
        ≤ Real.exp (-κ) * (r⁻¹ ^ M * Real.exp (κ / 2 * (r + r⁻¹))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = r⁻¹ ^ M * (Real.exp (-κ) * Real.exp (κ / 2 * (r + r⁻¹))) := by ring
      _ = r⁻¹ ^ M * Real.exp (κ * u ^ 2 / (2 * r)) := by rw [hexp_eq]
  refine hbound1.trans ?_
  have hpow_exp : r⁻¹ ^ M = Real.exp (-(M : ℝ) * Real.log r) := by
    rw [inv_pow, ← Real.exp_log (pow_pos hr_pos M), ← Real.exp_neg, Real.log_pow]
    congr 1; ring
  rw [hpow_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog_ge : u / 2 ≤ Real.log r := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr_pos
    have h2 : u / 2 ≤ 1 - r⁻¹ := by
      have hr_le2 : r ≤ 2 := by simp only [r]; linarith
      have hdiff : 1 - r⁻¹ = u / r := by
        simp only [r]; field_simp [hr_pos.ne']; ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left hu_pos.le hr_pos hr_le2
    exact h2.trans h1
  have hu2 : u ^ 2 = L / (κ + L) := Real.sq_sqrt (by positivity)
  have hquad : κ * u ^ 2 / (2 * r) ≤ L / 2 := by
    have h1 : κ * u ^ 2 / (2 * r) ≤ κ * u ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have h2 : κ * (L / (κ + L)) / 2 ≤ L / 2 := by
      have hfrac : κ / (κ + L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        κ * (L / (κ + L)) / 2 = (κ / (κ + L)) * (L / 2) := by ring
        _ ≤ 1 * (L / 2) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = L / 2 := one_mul _
    rw [hu2] at h1 ⊢
    exact h1.trans h2
  have hMu : 3 * L ≤ (M : ℝ) * u := by
    have hsqrt_le : Real.sqrt (L * (κ + L)) ≤ Real.sqrt (κ * L) + L := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : (Real.sqrt (κ * L) + L) ^ 2 =
          κ * L + 2 * Real.sqrt (κ * L) * L + L ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (κ * L)]
    have hprod : 3 * L ≤ (3 * Real.sqrt (κ * L) + 3 * L) * u := by
      have hu_mul : Real.sqrt (L * (κ + L)) * u = L := by
        rw [show u = Real.sqrt (L / (κ + L)) from rfl, ← Real.sqrt_mul (by positivity)]
        have hEq : L * (κ + L) * (L / (κ + L)) = L ^ 2 := by
          field_simp [(by positivity : κ + L ≠ 0)]
        rw [hEq, Real.sqrt_sq hL.le]
      calc
        3 * L = 3 * (Real.sqrt (L * (κ + L)) * u) := by rw [hu_mul]
        _ ≤ 3 * ((Real.sqrt (κ * L) + L) * u) := by gcongr
        _ = (3 * Real.sqrt (κ * L) + 3 * L) * u := by ring
    exact hprod.trans (mul_le_mul_of_nonneg_right hM hu_pos.le)
  have hMlog : (M : ℝ) * (u / 2) ≤ (M : ℝ) * Real.log r :=
    mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg M)
  linarith

/-! ### Step 3: Jacobi–Anger Expansion of the Gaussian in Chebyshev Polynomials -/

private theorem exp_neg_mul_cos_eq_tsum_besselI {κ : ℝ} (hκ : 0 ≤ κ) (theta : ℝ) :
    Real.exp (-κ * Real.cos theta) =
      Real.besselI 0 κ +
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ (m + 1) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
          Real.cos (((m + 1 : ℕ) : ℝ) * theta) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let f : ℝ → ℂ := fun θ => (Real.exp (-κ * Real.cos θ) : ℂ)
  have hf_per : Function.Periodic f (2 * Real.pi) := by
    intro θ; simp only [f, Real.cos_add_two_pi]
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hf_per.lift, hf_cont.quotient_lift _⟩
  have hg_coe : ∀ θ : ℝ, g (θ : AddCircle (2 * Real.pi)) = (Real.exp (-κ * Real.cos θ) : ℂ) :=
    fun θ => Function.Periodic.lift_coe hf_per θ
  have hcoeff : ∀ n : ℤ,
      fourierCoeff g n = (((-1 : ℝ) ^ n.natAbs * Real.besselI (n.natAbs : ℝ) κ : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral g n (-Real.pi)]
    have hlim : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hlim]
    have hint_eq : (∫ θ in -Real.pi..Real.pi,
          @fourier (2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi)) •
            g (θ : AddCircle (2 * Real.pi))) =
        ∫ θ in -Real.pi..Real.pi,
          (Real.exp (-κ * Real.cos θ) : ℂ) *
            Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hg_coe, smul_eq_mul, mul_comm, fourier_coe_apply]
      congr 2
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      push_cast
      field_simp [h2pi]
    rw [hint_eq, Real.integral_exp_mul_cos_mul_cexp (-κ) (-n), Int.natAbs_neg, besselI_neg_right]
    rw [Complex.real_smul]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast
    field_simp [h2pi]
  have hsum_coeff : Summable (fourierCoeff g) := by
    have hnorm : Summable (fun n : ℤ => ‖fourierCoeff g n‖) := by
      have heq : (fun n : ℤ => ‖fourierCoeff g n‖) =
          fun n : ℤ => Real.besselI (n.natAbs : ℝ) κ := by
        ext n
        rw [hcoeff n, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_nonneg (besselI_nat_nonneg _ hκ)]
      rw [heq, summable_int_iff_summable_nat_and_neg]
      constructor
      · simpa only [Int.natAbs_natCast] using summable_besselI_nat hκ
      · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_besselI_nat hκ
    exact hnorm.of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff
    (theta : AddCircle (2 * Real.pi))
  have hre := Complex.reCLM.hasSum hpt
  rw [Complex.reCLM_apply, hg_coe, Complex.ofReal_re] at hre
  have hterm : ∀ n : ℤ,
      Complex.reCLM (fourierCoeff g n • fourier n (theta : AddCircle (2 * Real.pi))) =
        (-1 : ℝ) ^ n.natAbs * Real.besselI (n.natAbs : ℝ) κ * Real.cos ((n : ℝ) * theta) := by
    intro n
    rw [Complex.reCLM_apply, hcoeff n, smul_eq_mul, fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (theta : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) = (((n : ℝ) * theta : ℝ) : ℂ) * Complex.I := by
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      push_cast; field_simp [h2pi]
    rw [harg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hre' : HasSum (fun n : ℤ =>
      (-1 : ℝ) ^ n.natAbs * Real.besselI (n.natAbs : ℝ) κ * Real.cos ((n : ℝ) * theta))
      (Real.exp (-κ * Real.cos theta)) :=
    hre.congr_fun fun n => (hterm n).symm
  have hsum_nat : Summable (fun m : ℕ =>
      (-1 : ℝ) ^ m * Real.besselI (m : ℝ) κ * Real.cos ((m : ℝ) * theta)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => Real.besselI (m : ℝ) κ)
      (summable_besselI_nat hκ) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (besselI_nat_nonneg m hκ)]
    exact mul_le_of_le_one_right (besselI_nat_nonneg m hκ) (Real.abs_cos_le_one _)
  have hsum_succ : Summable (fun m : ℕ =>
      (-1 : ℝ) ^ (m + 1) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
        Real.cos (((m + 1 : ℕ) : ℝ) * theta)) :=
    (summable_nat_add_iff 1).mpr hsum_nat
  have hneg_term : ∀ m : ℕ,
      (-1 : ℝ) ^ (-(↑m + 1 : ℤ)).natAbs * Real.besselI ((-(↑m + 1 : ℤ)).natAbs : ℝ) κ *
        Real.cos (Int.cast (R := ℝ) (-(↑m + 1 : ℤ)) * theta) =
      (-1 : ℝ) ^ (m + 1) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
        Real.cos (((m + 1 : ℕ) : ℝ) * theta) := by
    intro m
    have hcast : (-(↑m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul,
      Real.cos_neg]
  have htsum_eq := hre'.tsum_eq.symm
  rw [tsum_of_nat_of_neg_add_one
    (by simpa only [Int.natAbs_natCast, Int.cast_natCast] using hsum_nat)
    (hsum_succ.congr fun m => (hneg_term m).symm)] at htsum_eq
  rw [htsum_eq]
  have h0 : (∑' n : ℕ, (-1 : ℝ) ^ (n : ℤ).natAbs * Real.besselI ((n : ℤ).natAbs : ℝ) κ *
      Real.cos (((n : ℤ) : ℝ) * theta)) =
      Real.besselI 0 κ +
        ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
          Real.cos (((m + 1 : ℕ) : ℝ) * theta) := by
    have hsplit := hsum_nat.tsum_eq_zero_add
    simp only [Int.natAbs_natCast, Int.cast_natCast]
    rw [hsplit]
    simp
  have hneg : (∑' m : ℕ, (-1 : ℝ) ^ (-(↑m + 1 : ℤ)).natAbs *
        Real.besselI ((-(↑m + 1 : ℤ)).natAbs : ℝ) κ *
          Real.cos (Int.cast (R := ℝ) (-(↑m + 1 : ℤ)) * theta)) =
      ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
        Real.cos (((m + 1 : ℕ) : ℝ) * theta) :=
    tsum_congr hneg_term
  rw [h0, hneg, add_assoc, ← hsum_succ.tsum_add hsum_succ]
  congr 1
  refine tsum_congr fun m => by ring

private theorem exp_neg_sq_eq_tsum_chebyshev {k t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp (-(k * t) ^ 2) =
      Real.exp (-(k ^ 2 / 2)) * Real.besselI 0 (k ^ 2 / 2) +
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-(k ^ 2 / 2)) *
          Real.besselI ((m + 1 : ℕ) : ℝ) (k ^ 2 / 2) *
          (Polynomial.Chebyshev.T ℝ (2 * (m + 1 : ℕ))).eval t := by
  let κ : ℝ := k ^ 2 / 2
  have hκ : 0 ≤ κ := by positivity
  have hcos : Real.cos (2 * Real.arccos t) = 2 * t ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos ht.1 ht.2]
  have harg : Real.exp (-(k * t) ^ 2) =
      Real.exp (-κ) * Real.exp (-κ * Real.cos (2 * Real.arccos t)) := by
    rw [hcos, ← Real.exp_add]
    congr 1; simp only [κ]; ring
  rw [harg, exp_neg_mul_cos_eq_tsum_besselI hκ (2 * Real.arccos t), mul_add, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => ?_
  have hT : Real.cos (((m + 1 : ℕ) : ℝ) * (2 * Real.arccos t)) =
      (Polynomial.Chebyshev.T ℝ (2 * (m + 1 : ℕ))).eval t := by
    have h1 := Polynomial.Chebyshev.T_real_cos (Real.arccos t) (2 * (m + 1 : ℕ))
    rw [Real.cos_arccos ht.1 ht.2] at h1
    rw [h1]
    congr 1
    push_cast; ring
  rw [hT]; ring

/-! ### Step 4: Term-by-Term Chebyshev Integration and Lemma 2 -/

/-- Exact polynomial antiderivative `∫_0^x T_{2m}(t) dt` for `m : ℕ` (`m ≥ 1`). -/
private def chebEvenInt (m : ℕ) : ℝ[X] :=
  Polynomial.C (1 / (2 * (2 * (m : ℝ) + 1))) * Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1) -
  Polynomial.C (1 / (2 * (2 * (m : ℝ) - 1))) * Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) - 1)

private theorem natDegree_chebEvenInt_le {m : ℕ} (hm : 1 ≤ m) :
    (chebEvenInt m).natDegree ≤ 2 * m + 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]; omega
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]; omega

private theorem chebEvenInt_eval_zero (m : ℕ) :
    (chebEvenInt m).eval 0 = 0 := by
  simp only [chebEvenInt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  have h1 : Odd (2 * (m : ℤ) + 1) := ⟨m, by ring⟩
  have h2 : Odd (2 * (m : ℤ) - 1) := ⟨m - 1, by ring⟩
  rw [Polynomial.Chebyshev.T_eval_zero_of_odd ℝ h1,
    Polynomial.Chebyshev.T_eval_zero_of_odd ℝ h2]
  ring

private theorem chebEvenInt_eval_neg (m : ℕ) (x : ℝ) :
    (chebEvenInt m).eval (-x) = -((chebEvenInt m).eval x) := by
  simp only [chebEvenInt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.Chebyshev.T_eval_neg]
  have h1 : Odd (2 * (m : ℤ) + 1) := ⟨m, by ring⟩
  have h2 : Odd (2 * (m : ℤ) - 1) := ⟨m - 1, by ring⟩
  rw [Int.negOnePow_odd _ h1, Int.negOnePow_odd _ h2]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

private theorem derivative_chebEvenInt {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.derivative (chebEvenInt m) = Polynomial.Chebyshev.T ℝ (2 * (m : ℤ)) := by
  simp only [chebEvenInt, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.Chebyshev.T_derivative_eq_U]
  have h1 : ((2 * (m : ℤ) + 1 : ℤ) : ℝ[X]) = Polynomial.C (2 * (m : ℝ) + 1) := by
    rw [← Polynomial.C_eq_intCast]; congr 1; push_cast; ring
  have h2 : ((2 * (m : ℤ) - 1 : ℤ) : ℝ[X]) = Polynomial.C (2 * (m : ℝ) - 1) := by
    rw [← Polynomial.C_eq_intCast]; congr 1; push_cast; ring
  have hne1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hne2 : 2 * (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  rw [h1, h2, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hc1 : 1 / (2 * (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) + 1) = 1 / 2 := by
    field_simp [hne1]
  have hc2 : 1 / (2 * (2 * (m : ℝ) - 1)) * (2 * (m : ℝ) - 1) = 1 / 2 := by
    field_simp [hne2]
  rw [hc1, hc2, show (2 * (m : ℤ) + 1 - 1 : ℤ) = 2 * (m : ℤ) by ring,
    show (2 * (m : ℤ) - 1 - 1 : ℤ) = 2 * (m : ℤ) - 2 by ring, ← mul_sub]
  have hU := Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (2 * (m : ℤ) - 2)
  rw [show 2 * (m : ℤ) - 2 + 2 = 2 * (m : ℤ) by ring] at hU
  rw [← hU, ← mul_assoc, show Polynomial.C (1 / 2 : ℝ) * 2 = 1 by
    rw [show (2 : ℝ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm, ← Polynomial.C_mul]
    norm_num, one_mul]

private theorem integral_chebyshev_even {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ))).eval t) =
      (chebEvenInt m).eval x := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => (chebEvenInt m).eval u)
        ((Polynomial.Chebyshev.T ℝ (2 * (m : ℤ))).eval t) t := by
    intro t _
    rw [← derivative_chebEvenInt hm]
    exact Polynomial.hasDerivAt (chebEvenInt m) t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Polynomial.Chebyshev.T ℝ (2 * (m : ℤ))).continuous.intervalIntegrable 0 x),
    chebEvenInt_eval_zero m, sub_zero]

private theorem abs_chebEvenInt_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(chebEvenInt m).eval x| ≤ 1 / (2 * (m : ℝ) - 1) := by
  have hT_le : ∀ n : ℤ, |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 := by
    intro n
    rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hpos1 : 0 < 2 * (m : ℝ) + 1 := by linarith
  have hpos2 : 0 < 2 * (m : ℝ) - 1 := by linarith
  simp only [chebEvenInt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  calc
    |1 / (2 * (2 * (m : ℝ) + 1)) * (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval x -
        1 / (2 * (2 * (m : ℝ) - 1)) * (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) - 1)).eval x|
      ≤ |1 / (2 * (2 * (m : ℝ) + 1)) * (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval x| +
        |1 / (2 * (2 * (m : ℝ) - 1)) * (Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) - 1)).eval x| :=
        abs_sub _ _
    _ = 1 / (2 * (2 * (m : ℝ) + 1)) * |(Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) + 1)).eval x| +
        1 / (2 * (2 * (m : ℝ) - 1)) * |(Polynomial.Chebyshev.T ℝ (2 * (m : ℤ) - 1)).eval x| := by
        rw [abs_mul, abs_mul,
          abs_of_pos (one_div_pos.mpr (mul_pos two_pos hpos1)),
          abs_of_pos (one_div_pos.mpr (mul_pos two_pos hpos2))]
    _ ≤ 1 / (2 * (2 * (m : ℝ) + 1)) * 1 + 1 / (2 * (2 * (m : ℝ) - 1)) * 1 := by
        gcongr
        · exact hT_le _
        · exact hT_le _
    _ ≤ 1 / (2 * (2 * (m : ℝ) - 1)) + 1 / (2 * (2 * (m : ℝ) - 1)) := by
        rw [mul_one, mul_one]
        gcongr
        linarith
    _ = 1 / (2 * (m : ℝ) - 1) := by field_simp [hpos2.ne']; ring

/-- Auxiliary truncation index `M(ε, δ)` for the Chebyshev expansion of `erf(k x)`. -/
def polySignTrunc (ε δ : ℝ) : ℕ :=
  let L : ℝ := Real.log (8 / δ)
  let κ : ℝ := 2 * L / ε ^ 2
  Nat.ceil (3 * Real.sqrt (κ * L) + 3 * L) + 1

private theorem polySignTrunc_degree_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * (polySignTrunc ε δ : ℝ) - 1 ≤ 60 / ε * Real.log (2 / δ) := by
  let L : ℝ := Real.log (8 / δ)
  let κ : ℝ := 2 * L / ε ^ 2
  have h8δ : (8 : ℝ) < 8 / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hL_gt_one : (1 : ℝ) < L := by
    have hexp1 : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_d9]
    have hlog8 : 1 < Real.log 8 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    exact hlog8.trans (Real.log_lt_log (by norm_num) h8δ)
  have hL_pos : 0 < L := by linarith
  have hM_le : (polySignTrunc ε δ : ℝ) ≤ 3 * Real.sqrt (κ * L) + 3 * L + 2 := by
    have hceil : (Nat.ceil (3 * Real.sqrt (κ * L) + 3 * L) : ℝ) <
        3 * Real.sqrt (κ * L) + 3 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM_def : (polySignTrunc ε δ : ℝ) =
        (Nat.ceil (3 * Real.sqrt (κ * L) + 3 * L) : ℝ) + 1 := by
      simp only [polySignTrunc, L, κ, Nat.cast_add, Nat.cast_one]
    linarith
  let A : ℝ := L / ε
  have hA_ge_L : L ≤ A := by
    simp only [A]; rw [le_div_iff₀ hε0]; nlinarith
  have hA_gt_one : 1 < A := hL_gt_one.trans_le hA_ge_L
  have hsqrt_κL : Real.sqrt (κ * L) = Real.sqrt 2 * A := by
    simp only [κ, A]
    rw [show 2 * L / ε ^ 2 * L = 2 * (L / ε) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3sqrt : 3 * Real.sqrt (κ * L) ≤ (9 / 2) * A := by
    rw [hsqrt_κL]
    nlinarith
  have hL_le : L ≤ 3 * Real.log (2 / δ) := by
    have hpow : (8 : ℝ) / δ ≤ (2 / δ) ^ 3 := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      rw [show (2 / δ) ^ 3 = 8 / δ ^ 3 by ring, div_le_div_iff₀ hδ0 (by positivity)]
      nlinarith
    calc
      L = Real.log (8 / δ) := rfl
      _ ≤ Real.log ((2 / δ) ^ 3) := Real.log_le_log (by positivity) hpow
      _ = 3 * Real.log (2 / δ) := by rw [Real.log_pow]; norm_num
  have h2M : 2 * (polySignTrunc ε δ : ℝ) - 1 ≤ 20 * A := by linarith
  calc
    2 * (polySignTrunc ε δ : ℝ) - 1 ≤ 20 * A := h2M
    _ = 20 / ε * L := by simp only [A]; ring
    _ ≤ 20 / ε * (3 * Real.log (2 / δ)) := by gcongr
    _ = 60 / ε * Real.log (2 / δ) := by ring

/-- Explicit odd polynomial `P(x, ε, δ) ∈ ℝ[X]` approximating `realSign` on `[-1, 1]`
(Lemma 2, `lem:Poly_Approximation_of_sign`, `main.tex:161-166`). -/
def polySignApprox (ε δ : ℝ) : ℝ[X] :=
  let L : ℝ := Real.log (8 / δ)
  let k : ℝ := 2 / ε * Real.sqrt L
  let κ : ℝ := k ^ 2 / 2
  let M : ℕ := polySignTrunc ε δ
  let Q : ℝ[X] :=
    Polynomial.C (2 * k / Real.sqrt Real.pi) *
      (Polynomial.C (Real.exp (-κ) * Real.besselI 0 κ) * Polynomial.X +
        ∑ m ∈ Finset.range (M - 1),
          Polynomial.C (2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) *
            Real.besselI ((m + 1 : ℕ) : ℝ) κ) * chebEvenInt (m + 1))
  Polynomial.C ((1 + δ / 4)⁻¹) * Q

theorem polySignApprox_odd (ε δ : ℝ) (x : ℝ) :
    (polySignApprox ε δ).eval (-x) = -((polySignApprox ε δ).eval x) := by
  simp only [polySignApprox, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_finsetSum]
  have hsum : (∑ m ∈ Finset.range (polySignTrunc ε δ - 1),
      2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-((2 / ε * Real.sqrt (Real.log (8 / δ))) ^ 2 / 2)) *
        Real.besselI ((m + 1 : ℕ) : ℝ) ((2 / ε * Real.sqrt (Real.log (8 / δ))) ^ 2 / 2) *
        (chebEvenInt (m + 1)).eval (-x)) =
      -(∑ m ∈ Finset.range (polySignTrunc ε δ - 1),
        2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-((2 / ε * Real.sqrt (Real.log (8 / δ))) ^ 2 / 2)) *
          Real.besselI ((m + 1 : ℕ) : ℝ) ((2 / ε * Real.sqrt (Real.log (8 / δ))) ^ 2 / 2) *
          (chebEvenInt (m + 1)).eval x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [chebEvenInt_eval_neg (m + 1) x]
    ring
  rw [hsum]
  ring

private theorem coeff_even_zero_of_odd {P : ℝ[X]} (h : ∀ x : ℝ, P.eval (-x) = -P.eval x)
    {n : ℕ} (hn : Even n) : P.coeff n = 0 := by
  let Pneg : ℝ[X] := ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((-1 : ℝ) ^ j * P.coeff j) * Polynomial.X ^ j
  have hPneg_eval : ∀ x : ℝ, Pneg.eval x = P.eval (-x) := by
    intro x
    rw [Polynomial.eval_eq_sum_range (p := P) (-x)]
    simp only [Pneg, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hPneg_eq : Pneg = -P := Polynomial.funext fun x => by
    rw [hPneg_eval x, Polynomial.eval_neg, h x]
  by_cases hle : n ≤ P.natDegree
  · have hc := congrArg (fun p : ℝ[X] => p.coeff n) hPneg_eq
    have hcoeff_Pneg : Pneg.coeff n = (-1 : ℝ) ^ n * P.coeff n := by
      change (Polynomial.lcoeff ℝ n) Pneg = (-1 : ℝ) ^ n * P.coeff n
      simp only [Pneg, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hne; exact ite_eq_right (fun h => absurd h (by omega))
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    rw [hcoeff_Pneg, Polynomial.coeff_neg, hn.neg_one_pow, one_mul] at hc
    linarith
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hle)

theorem polySignApprox_coeff_even_zero (ε δ : ℝ) {n : ℕ} (hn : Even n) :
    (polySignApprox ε δ).coeff n = 0 :=
  coeff_even_zero_of_odd (polySignApprox_odd ε δ) hn

theorem polySignApprox_natDegree_le_trunc (ε δ : ℝ) :
    (polySignApprox ε δ).natDegree ≤ 2 * polySignTrunc ε δ - 1 := by
  simp only [polySignApprox]
  have hM : 1 ≤ polySignTrunc ε δ := Nat.succ_le_succ (Nat.zero_le _)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X]; omega
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm' : m < polySignTrunc ε δ - 1 := Finset.mem_range.mp hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_chebEvenInt_le (Nat.succ_pos m)).trans (by omega)

/-- **Lemma 2 (`lem:Poly_Approximation_of_sign`, `main.tex:161-166`)**:
For all `ε, δ ∈ (0, 1)`, `P = polySignApprox ε δ ∈ ℝ[X]` is an odd polynomial of degree
`≤ (60 / ε) * log(2 / δ)` satisfying `|P(x)| ≤ 1` for all `x ∈ [-1, 1]` and
`|P(x) - realSign x| ≤ δ` for all `x ∈ [-1, -ε / 2] ∪ [ε / 2, 1]`. -/
theorem poly_approximation_of_sign {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P := polySignApprox ε δ
    (∀ x : ℝ, P.eval (-x) = -P.eval x) ∧
    (∀ n : ℕ, Even n → P.coeff n = 0) ∧
    (P.natDegree : ℝ) ≤ 60 / ε * Real.log (2 / δ) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |P.eval x| ≤ 1) ∧
    (∀ x : ℝ, (x ∈ Set.Icc (-1 : ℝ) (-ε / 2) ∨ x ∈ Set.Icc (ε / 2) 1) →
      |P.eval x - realSign x| ≤ δ) := by
  dsimp only
  let L : ℝ := Real.log (8 / δ)
  let k : ℝ := 2 / ε * Real.sqrt L
  let κ : ℝ := k ^ 2 / 2
  let M : ℕ := polySignTrunc ε δ
  have h8δ : (8 : ℝ) < 8 / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hL_gt_one : (1 : ℝ) < L := by
    have hexp1 : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_d9]
    have hlog8 : 1 < Real.log 8 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    exact hlog8.trans (Real.log_lt_log (by norm_num) h8δ)
  have hL_pos : 0 < L := by linarith
  have hk_pos : 0 < k := by positivity
  have hκ_eq : κ = 2 * L / ε ^ 2 := by
    simp only [κ, k, mul_pow, div_pow, Real.sq_sqrt hL_pos.le]; ring
  have hκ_pos : 0 < κ := by rw [hκ_eq]; positivity
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_ge : 3 * Real.sqrt (κ * L) + 3 * L ≤ (M : ℝ) := by
    have h1 : 3 * Real.sqrt (κ * L) + 3 * L ≤ (Nat.ceil (3 * Real.sqrt (κ * L) + 3 * L) : ℝ) :=
      Nat.le_ceil _
    have hM_def : (M : ℝ) = (Nat.ceil (3 * Real.sqrt (κ * L) + 3 * L) : ℝ) + 1 := by
      simp only [M, polySignTrunc, L, hκ_eq, Nat.cast_add, Nat.cast_one]
    linarith
  -- Step A: Degree bound `deg P ≤ (60 / ε) log(2 / δ)`.
  have hdeg : ((polySignApprox ε δ).natDegree : ℝ) ≤ 60 / ε * Real.log (2 / δ) := by
    have hnat := polySignApprox_natDegree_le_trunc ε δ
    have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact ((Nat.cast_le.mpr hnat).trans_eq hcast).trans
      (polySignTrunc_degree_bound hε0 hε1 hδ0 hδ1)
  -- Step B: Uniform approximation of `erf(k x)` by `Q(x)` on `[0, 1]`.
  let Q : ℝ[X] :=
    Polynomial.C (2 * k / Real.sqrt Real.pi) *
      (Polynomial.C (Real.exp (-κ) * Real.besselI 0 κ) * Polynomial.X +
        ∑ m ∈ Finset.range (M - 1),
          Polynomial.C (2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) *
            Real.besselI ((m + 1 : ℕ) : ℝ) κ) * chebEvenInt (m + 1))
  have hP_eq_Q : polySignApprox ε δ = Polynomial.C ((1 + δ / 4)⁻¹) * Q := by
    simp only [polySignApprox, Q, L, k, κ, M]
  have hQ_approx_nonneg : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      |TauCeti.Real.erf (k * x) - Q.eval x| ≤ δ / 4 := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have herf_int : TauCeti.Real.erf (k * x) =
        (2 * k / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(k * t) ^ 2) := by
      rw [TauCeti.Real.erf_def]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => Real.exp (-u ^ 2)) hk_pos.ne' (a := (0 : ℝ)) (b := x)
      simp only [mul_zero, smul_eq_mul] at hsub
      have hmul : ∫ u in (0 : ℝ)..(k * x), Real.exp (-u ^ 2) =
          k * ∫ t in (0 : ℝ)..x, Real.exp (-(k * t) ^ 2) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      rw [hmul]; ring
    let F : ℕ → ℝ → ℝ := fun m t =>
      2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
        (Polynomial.Chebyshev.T ℝ (2 * (m + 1 : ℕ))).eval t
    have hF_bound : ∀ m : ℕ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |F m t| ≤ 2 * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ := by
      intro m t ht
      have hbn : 0 ≤ Real.besselI ((m + 1 : ℕ) : ℝ) κ := besselI_nat_nonneg (m + 1) hκ_pos.le
      have hT : |(Polynomial.Chebyshev.T ℝ (2 * (m + 1 : ℕ))).eval t| ≤ 1 := by
        rw [← Real.cos_arccos ht.1 ht.2, Polynomial.Chebyshev.T_real_cos]
        exact Real.abs_cos_le_one _
      simp only [F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos (-κ)),
        abs_of_nonneg hbn]
      exact mul_le_of_le_one_right (by positivity) hT
    have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioc 0 x)) := fun m =>
      ((continuous_const.mul
        (Polynomial.Chebyshev.T ℝ (2 * (m + 1 : ℕ))).continuous).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hdom_bessel : Summable (fun m : ℕ =>
        2 * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ) :=
      ((summable_nat_add_iff 1).mpr (summable_besselI_nat hκ_pos.le)).mul_left _
    have hF_sum_norm : Summable (fun m : ℕ => ∫ t in Set.Ioc 0 x, ‖F m t‖) := by
      refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
        (fun m => ?_) hdom_bessel
      have hle : ∫ t in Set.Ioc 0 x, ‖F m t‖ ≤
          ∫ _t in Set.Ioc 0 x, (2 * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ) := by
        refine setIntegral_mono_on (hF_int m).norm (integrableOn_const (by simp))
          measurableSet_Ioc fun t ht => ?_
        rw [Real.norm_eq_abs]
        exact hF_bound m t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hle.trans ?_
      have hbn : 0 ≤ Real.besselI ((m + 1 : ℕ) : ℝ) κ := besselI_nat_nonneg (m + 1) hκ_pos.le
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx0), sub_zero, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hx1
    have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
    have hterm_int : ∀ m : ℕ, (∫ t in Set.Ioc 0 x, F m t) =
        2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
          (chebEvenInt (m + 1)).eval x := by
      intro m
      rw [← intervalIntegral.integral_of_le hx0]
      simp only [F]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact integral_chebyshev_even (Nat.succ_pos m) x
    have hgauss_int : (∫ t in (0 : ℝ)..x, Real.exp (-(k * t) ^ 2)) =
        Real.exp (-κ) * Real.besselI 0 κ * x +
          ∑' m : ℕ, 2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) *
            Real.besselI ((m + 1 : ℕ) : ℝ) κ * (chebEvenInt (m + 1)).eval x := by
      rw [intervalIntegral.integral_of_le hx0]
      have hcongr : ∫ t in Set.Ioc 0 x, Real.exp (-(k * t) ^ 2) =
          ∫ t in Set.Ioc 0 x, (Real.exp (-κ) * Real.besselI 0 κ + ∑' m : ℕ, F m t) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        exact exp_neg_sq_eq_tsum_chebyshev ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hcongr]
      have hsum_int : Integrable (fun t => ∑' m : ℕ, F m t) (volume.restrict (Set.Ioc 0 x)) := by
        have hcont : Integrable
            (fun t : ℝ => Real.exp (-(k * t) ^ 2) - Real.exp (-κ) * Real.besselI 0 κ)
            (volume.restrict (Set.Ioc 0 x)) :=
          (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2).neg).sub
            continuous_const).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        refine hcont.congr
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_))
        have h := exp_neg_sq_eq_tsum_chebyshev (k := k) (t := t)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      rw [integral_add (integrableOn_const (by simp)) hsum_int, setIntegral_const,
        Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx0), sub_zero,
        smul_eq_mul, mul_comm x, ← htsum_int]
      congr 1
      exact tsum_congr hterm_int
    have hsum_terms : Summable (fun m : ℕ =>
        2 * (-1 : ℝ) ^ (m + 1) * Real.exp (-κ) * Real.besselI ((m + 1 : ℕ) : ℝ) κ *
          (chebEvenInt (m + 1)).eval x) := by
      refine Summable.of_norm_bounded hdom_bessel fun m => ?_
      have hbn : 0 ≤ Real.besselI ((m + 1 : ℕ) : ℝ) κ := besselI_nat_nonneg (m + 1) hκ_pos.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos (-κ)),
        abs_of_nonneg hbn]
      have hcheb := abs_chebEvenInt_le (Nat.succ_pos m) ⟨by linarith, hx1⟩
      have hle1 : 1 / (2 * ((m + 1 : ℕ) : ℝ) - 1) ≤ 1 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        rw [div_le_one (by linarith)]
        linarith
      exact mul_le_of_le_one_right (by positivity) (hcheb.trans hle1)
    have hdiff_eq : TauCeti.Real.erf (k * x) - Q.eval x =
        (2 * k / Real.sqrt Real.pi) *
          ∑' j : ℕ, 2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
            Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
            (chebEvenInt (j + (M - 1) + 1)).eval x := by
      rw [herf_int, hgauss_int, ← hsum_terms.sum_add_tsum_nat_add (M - 1)]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_finsetSum]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * k / Real.sqrt Real.pi)]
    have htail_sum : Summable (fun j : ℕ =>
        2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
          Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
          (chebEvenInt (j + (M - 1) + 1)).eval x) :=
      (summable_nat_add_iff (M - 1)).mpr hsum_terms
    have htail_dom : Summable (fun j : ℕ =>
        (2 / (M : ℝ)) * (Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ)) :=
      (((summable_nat_add_iff M).mpr (summable_besselI_nat hκ_pos.le)).mul_left _).mul_left _
    have htail_abs : |∑' j : ℕ, 2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
          Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
          (chebEvenInt (j + (M - 1) + 1)).eval x| ≤
        (2 / (M : ℝ)) * ∑' j : ℕ, Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ := by
      rw [← tsum_mul_left]
      calc
        |∑' j : ℕ, 2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
              Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
              (chebEvenInt (j + (M - 1) + 1)).eval x|
          = ‖∑' j : ℕ, 2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
              Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
              (chebEvenInt (j + (M - 1) + 1)).eval x‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' j : ℕ, ‖2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
              Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
              (chebEvenInt (j + (M - 1) + 1)).eval x‖ :=
            norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ ∑' j : ℕ, (2 / (M : ℝ)) * (Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ) := by
            refine Summable.tsum_le_tsum (fun j => ?_) htail_sum.norm htail_dom
            have hidx : j + (M - 1) + 1 = j + M := by omega
            have hbn : 0 ≤ Real.besselI ((j + M : ℕ) : ℝ) κ :=
              besselI_nat_nonneg (j + M) hκ_pos.le
            rw [hidx, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
              abs_one, one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (Real.exp_pos (-κ)), abs_of_nonneg hbn]
            have hcheb := abs_chebEvenInt_le (by omega : 1 ≤ j + M) ⟨by linarith, hx1⟩
            have hM_le_denom : (M : ℝ) ≤ 2 * ((j + M : ℕ) : ℝ) - 1 := by
              have h1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
              have h2 : (M : ℝ) ≤ ((j + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M j
              linarith
            have hinv : 1 / (2 * ((j + M : ℕ) : ℝ) - 1) ≤ 1 / (M : ℝ) :=
              one_div_le_one_div_of_le (by positivity) hM_le_denom
            calc
              2 * Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ *
                  |(chebEvenInt (j + M)).eval x|
                ≤ 2 * Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ * (1 / (M : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hcheb.trans hinv) (by positivity)
              _ = (2 / (M : ℝ)) * (Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ) := by ring
    have hbessel_tail : (∑' j : ℕ, Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ) ≤ δ / 8 := by
      have h := tsum_exp_neg_mul_besselI_tail_le hκ_pos hL_pos hM_ge
      rwa [show Real.exp (-L) = δ / 8 by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]] at h
    have hprefactor : (2 * k / Real.sqrt Real.pi) * (2 / (M : ℝ)) ≤ 2 := by
      have hM_lb : 3 * (k / Real.sqrt 2) ≤ (M : ℝ) := by
        have h1 : k / Real.sqrt 2 ≤ Real.sqrt (κ * L) := by
          have hκL : k ^ 2 / 2 ≤ κ * L := by simp only [κ]; nlinarith
          calc
            k / Real.sqrt 2 = Real.sqrt (k ^ 2 / 2) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq hk_pos.le]
            _ ≤ Real.sqrt (κ * L) := Real.sqrt_le_sqrt hκL
        linarith
      have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
        Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have h4 : (2 * k / Real.sqrt Real.pi) * (2 / (M : ℝ)) ≤
          4 * Real.sqrt 2 / (3 * Real.sqrt Real.pi) := by
        calc
          (2 * k / Real.sqrt Real.pi) * (2 / (M : ℝ))
            ≤ (2 * k / Real.sqrt Real.pi) * (2 / (3 * (k / Real.sqrt 2))) := by gcongr
          _ = 4 * Real.sqrt 2 / (3 * Real.sqrt Real.pi) := by
              field_simp [hk_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
              ring
      have hratio : 4 * Real.sqrt 2 / (3 * Real.sqrt Real.pi) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Real.sqrt_nonneg Real.pi]
      exact h4.trans hratio
    calc
      2 * k / Real.sqrt Real.pi *
          |∑' j : ℕ, 2 * (-1 : ℝ) ^ (j + (M - 1) + 1) * Real.exp (-κ) *
            Real.besselI ((j + (M - 1) + 1 : ℕ) : ℝ) κ *
            (chebEvenInt (j + (M - 1) + 1)).eval x|
        ≤ (2 * k / Real.sqrt Real.pi) *
            ((2 / (M : ℝ)) * ∑' j : ℕ, Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ) :=
          mul_le_mul_of_nonneg_left htail_abs (by positivity)
      _ = ((2 * k / Real.sqrt Real.pi) * (2 / (M : ℝ))) *
            (∑' j : ℕ, Real.exp (-κ) * Real.besselI ((j + M : ℕ) : ℝ) κ) := by ring
      _ ≤ 2 * (δ / 8) :=
          mul_le_mul hprefactor hbessel_tail
            (tsum_nonneg fun j => mul_nonneg (Real.exp_pos _).le (besselI_nat_nonneg _ hκ_pos.le))
            (by norm_num)
      _ = δ / 4 := by ring
  -- Step C: Uniform bound on `[-1, 1]` and sign approximation on `[-1, -ε/2] ∪ [ε/2, 1]`.
  have hbound_Icc : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |(polySignApprox ε δ).eval x| ≤ 1 := by
    intro x hx
    have hQ_le : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → |Q.eval y| ≤ 1 + δ / 4 := by
      intro y hy
      have herr := hQ_approx_nonneg y hy
      have herf := (TauCeti.Real.abs_erf_lt_one (k * y)).le
      have htri : |Q.eval y| ≤
          |TauCeti.Real.erf (k * y)| + |TauCeti.Real.erf (k * y) - Q.eval y| := by
        have := abs_sub_le (Q.eval y) (TauCeti.Real.erf (k * y)) 0
        simp only [sub_zero] at this
        rw [abs_sub_comm (Q.eval y)] at this
        linarith
      linarith
    have hP_abs : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 → |(polySignApprox ε δ).eval y| ≤ 1 := by
      intro y hy
      rw [hP_eq_Q, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
        abs_of_pos (by positivity : 0 < (1 + δ / 4)⁻¹)]
      calc
        (1 + δ / 4)⁻¹ * |Q.eval y| ≤ (1 + δ / 4)⁻¹ * (1 + δ / 4) :=
          mul_le_mul_of_nonneg_left (hQ_le y hy) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hP_abs x ⟨hx0, hx.2⟩
    · have hneg : |(polySignApprox ε δ).eval x| = |(polySignApprox ε δ).eval (-x)| := by
        rw [polySignApprox_odd, abs_neg]
      rw [hneg]
      exact hP_abs (-x) ⟨by linarith, by linarith [hx.1]⟩
  have happrox : ∀ x : ℝ, (x ∈ Set.Icc (-1 : ℝ) (-ε / 2) ∨ x ∈ Set.Icc (ε / 2) 1) →
      |(polySignApprox ε δ).eval x - realSign x| ≤ δ := by
    have hpos_case : ∀ y : ℝ, y ∈ Set.Icc (ε / 2) 1 →
        |(polySignApprox ε δ).eval y - 1| ≤ δ := by
      intro y hy
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hky_ge : Real.sqrt L ≤ k * y := by
        calc
          Real.sqrt L = (2 / ε * Real.sqrt L) * (ε / 2) := by field_simp [hε0.ne']
          _ ≤ k * y := mul_le_mul_of_nonneg_left hy.1 hk_pos.le
      have herfc_le : TauCeti.Real.erfc (k * y) ≤ δ / 8 := by
        calc
          TauCeti.Real.erfc (k * y) ≤ Real.exp (-(k * y) ^ 2) :=
            erfc_le_exp_neg_sq (mul_nonneg hk_pos.le hy0)
          _ ≤ Real.exp (-L) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : L ≤ (k * y) ^ 2 := by
              rw [← Real.sq_sqrt hL_pos.le]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg L) hky_ge 2
            linarith
          _ = δ / 8 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have herf_ge : 1 - δ / 8 ≤ TauCeti.Real.erf (k * y) := by
        rw [TauCeti.Real.erfc_def] at herfc_le; linarith
      have hQ_err := (abs_le.mp (hQ_approx_nonneg y ⟨hy0, hy.2⟩)).2
      have hQ_ge : 1 - 3 * δ / 8 ≤ Q.eval y := by linarith
      have hP_le1 : (polySignApprox ε δ).eval y ≤ 1 :=
        (abs_le.mp (hbound_Icc y ⟨by linarith, hy.2⟩)).2
      have hP_ge : (1 - 3 * δ / 8) / (1 + δ / 4) ≤ (polySignApprox ε δ).eval y := by
        rw [hP_eq_Q, Polynomial.eval_mul, Polynomial.eval_C, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hQ_ge (by positivity)
      have h1sub : 1 - (1 - 3 * δ / 8) / (1 + δ / 4) ≤ δ := by
        have hd : 0 < 1 + δ / 4 := by positivity
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd]
        nlinarith
      rw [abs_le]
      constructor <;> linarith
    intro x hx
    rcases hx with hneg | hpos
    · have hx_neg : x < 0 := by linarith [hneg.2]
      rw [realSign_neg hx_neg]
      have hsym : (polySignApprox ε δ).eval x - (-1) = -((polySignApprox ε δ).eval (-x) - 1) := by
        rw [polySignApprox_odd]; ring
      rw [hsym, abs_neg]
      exact hpos_case (-x) ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
    · have hx_pos : 0 < x := by linarith [hpos.1]
      rw [realSign_pos hx_pos]
      exact hpos_case x hpos
  exact ⟨polySignApprox_odd ε δ, fun _ hn => polySignApprox_coeff_even_zero ε δ hn,
    hdeg, hbound_Icc, happrox⟩

/-- Corollary of **Lemma 2 (`lem:Poly_Approximation_of_sign`)** with the literal
`O((1 / ε) log(1 / δ))` degree bound for `ε ∈ (0, 1)` and `δ ∈ (0, 1 / 2]`. -/
theorem poly_approximation_of_sign_le_half {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let P := polySignApprox ε δ
    (∀ x : ℝ, P.eval (-x) = -P.eval x) ∧
    (∀ n : ℕ, Even n → P.coeff n = 0) ∧
    (P.natDegree : ℝ) ≤ 120 / ε * Real.log (1 / δ) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → |P.eval x| ≤ 1) ∧
    (∀ x : ℝ, (x ∈ Set.Icc (-1 : ℝ) (-ε / 2) ∨ x ∈ Set.Icc (ε / 2) 1) →
      |P.eval x - realSign x| ≤ δ) := by
  have h := poly_approximation_of_sign hε0 hε1 hδ0 (by linarith : δ < 1)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have hpow : 2 / δ ≤ (1 / δ) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (by positivity)]
      nlinarith
    calc
      Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) hpow
      _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
  calc
    ((polySignApprox ε δ).natDegree : ℝ) ≤ 60 / ε * Real.log (2 / δ) := h.2.2.1
    _ ≤ 60 / ε * (2 * Real.log (1 / δ)) := by gcongr
    _ = 120 / ε * Real.log (1 / δ) := by ring

/-! ### Step 5: Fourier Approximation of the Sign Function (Lemma 3) -/

/-- The Laurent polynomial `(T 1 - T (-1)) / (2i)` representing `sin x` on the unit circle. -/
private def sinLaurent : LaurentPolynomial ℂ :=
  LaurentPolynomial.C (-(Complex.I / 2)) * LaurentPolynomial.T 1 +
  LaurentPolynomial.C (Complex.I / 2) * LaurentPolynomial.T (-1)

/-- Degree bound for the Fourier sign approximation `fourierSignApprox ε δ`. -/
def fourierSignDegree (ε δ : ℝ) : ℕ :=
  2 * polySignTrunc (ε / 2) δ - 1

/-- Explicit odd Laurent polynomial `S(x, ε, δ) = P((x - x⁻¹)/(2i), ε/2, δ) ∈ ℂ[x, x⁻¹]`
approximating `realSign` on `[-π, π]` (Lemma 3, `lem:Fourier_Approximation_of_sign`,
`main.tex:169-185`). -/
def fourierSignApprox (ε δ : ℝ) : LaurentPolynomial ℂ :=
  (polySignApprox (ε / 2) δ).eval₂ (LaurentPolynomial.C.comp Complex.ofRealHom) sinLaurent

private def unitCircleChar (x : ℝ) : Multiplicative ℤ →* ℂ where
  toFun g := Complex.exp (((Multiplicative.toAdd g : ℤ) : ℂ) * (x : ℂ) * Complex.I)
  map_one' := by simp
  map_mul' a b := by simp only [toAdd_mul, Int.cast_add, add_mul, Complex.exp_add]

private def evalUnitCircleAlgHom (x : ℝ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ (unitCircleChar x)

private theorem evalUnitCircleAlgHom_eq (P : LaurentPolynomial ℂ) (x : ℝ) :
    evalUnitCircleAlgHom x P = evalLaurentUnitCircle P x := by
  rw [evalUnitCircleAlgHom, AddMonoidAlgebra.lift_apply, evalLaurentUnitCircle_eq, Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [unitCircleChar, smul_eq_mul]

private theorem evalUnitCircleAlgHom_sinLaurent (x : ℝ) :
    evalUnitCircleAlgHom x sinLaurent = (Real.sin x : ℂ) := by
  have hC : ∀ c : ℂ, evalUnitCircleAlgHom x (LaurentPolynomial.C c) = c := fun c => by
    rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
    rfl
  have hT : ∀ m : ℤ,
      evalUnitCircleAlgHom x (LaurentPolynomial.T m) =
        Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) := fun m => by
    rw [evalUnitCircleAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
    simp [unitCircleChar]
  simp only [sinLaurent, map_add, map_mul, hC, hT, Int.cast_one, one_mul, Int.cast_neg, neg_mul]
  rw [Complex.ofReal_sin, Complex.sin]
  have harg : -((x : ℂ) * Complex.I) = -(x : ℂ) * Complex.I := by ring
  rw [harg]
  ring

private theorem evalLaurentUnitCircle_fourierSignApprox (ε δ x : ℝ) :
    evalLaurentUnitCircle (fourierSignApprox ε δ) x =
      (((polySignApprox (ε / 2) δ).eval (Real.sin x) : ℝ) : ℂ) := by
  rw [← evalUnitCircleAlgHom_eq, fourierSignApprox]
  have hhom := Polynomial.hom_eval₂ (polySignApprox (ε / 2) δ)
    (LaurentPolynomial.C.comp Complex.ofRealHom) (evalUnitCircleAlgHom x).toRingHom sinLaurent
  rw [show (evalUnitCircleAlgHom x) ((polySignApprox (ε / 2) δ).eval₂
      (LaurentPolynomial.C.comp Complex.ofRealHom) sinLaurent) =
      (evalUnitCircleAlgHom x).toRingHom ((polySignApprox (ε / 2) δ).eval₂
      (LaurentPolynomial.C.comp Complex.ofRealHom) sinLaurent) from rfl, hhom]
  have hcomp : (evalUnitCircleAlgHom x).toRingHom.comp
      (LaurentPolynomial.C.comp Complex.ofRealHom) = Complex.ofRealHom := by
    ext r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hsin : (evalUnitCircleAlgHom x).toRingHom sinLaurent = Complex.ofRealHom (Real.sin x) :=
    evalUnitCircleAlgHom_sinLaurent x
  rw [hcomp, hsin]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom (Real.sin x)

private theorem coeff_mul_C_mul_T (Q : LaurentPolynomial ℂ) (c : ℂ) (k n : ℤ) :
    (Q * (LaurentPolynomial.C c * LaurentPolynomial.T k)).coeff n = Q.coeff (n - k) * c := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ m₁ r₁,
      ((AddMonoidAlgebra.single k c).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = n then r₁ * r₂ else (0 : ℂ)) =
      if m₁ + k = n then r₁ * c else 0 := fun m₁ r₁ => by
    change (Finsupp.single k c).sum (fun m₂ r₂ => if m₁ + m₂ = n then r₁ * r₂ else (0 : ℂ)) = _
    rw [Finsupp.sum_single_index (by simp)]
  simp_rw [hinner]
  rw [Finsupp.sum]
  by_cases hmem : n - k ∈ Q.coeff.support
  · rw [Finset.sum_eq_single (n - k)]
    · rw [sub_add_cancel]; simp
    · intro m _ hne; exact ite_eq_right (fun h => absurd (by omega : m = n - k) hne)
    · intro hnot; exact absurd hmem hnot
  · have hzero : Q.coeff (n - k) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun m hm => ite_eq_right fun heq => ?_
    exact hmem (by rwa [show n - k = m by omega])

private theorem coeff_C_mul (c : ℂ) (Q : LaurentPolynomial ℂ) (n : ℤ) :
    (LaurentPolynomial.C c * Q).coeff n = c * Q.coeff n := by
  rw [mul_comm, show LaurentPolynomial.C c = LaurentPolynomial.C c * LaurentPolynomial.T 0 by simp,
    coeff_mul_C_mul_T, sub_zero, mul_comm]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℂ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih]

private theorem coeff_mul_sinLaurent (Q : LaurentPolynomial ℂ) (n : ℤ) :
    (Q * sinLaurent).coeff n =
      Q.coeff (n - 1) * (-(Complex.I / 2)) + Q.coeff (n + 1) * (Complex.I / 2) := by
  rw [sinLaurent, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_C_mul_T,
    coeff_mul_C_mul_T, sub_neg_eq_add]

private theorem sinLaurent_pow_support (k : ℕ) :
    ∀ n ∈ (sinLaurent ^ k).coeff.support, -(k : ℤ) ≤ n ∧ n ≤ k := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, Finsupp.mem_support_iff,
      show (1 : LaurentPolynomial ℂ) = LaurentPolynomial.C 1 from (map_one _).symm,
      LaurentPolynomial.C_apply] at hn
    split_ifs at hn with h0
    · omega
    · exact absurd rfl hn
  | succ k ih =>
    intro n hn
    rw [pow_succ, Finsupp.mem_support_iff, coeff_mul_sinLaurent] at hn
    by_contra hnot
    have h1 : (sinLaurent ^ k).coeff (n - 1) = 0 := by
      by_contra hne
      have hm := ih (n - 1) (Finsupp.mem_support_iff.mpr hne)
      exact hnot (by omega)
    have h2 : (sinLaurent ^ k).coeff (n + 1) = 0 := by
      by_contra hne
      have hm := ih (n + 1) (Finsupp.mem_support_iff.mpr hne)
      exact hnot (by omega)
    exact hn (by rw [h1, h2]; ring)

private theorem sinLaurent_pow_parity (k : ℕ) :
    ∀ n ∈ (sinLaurent ^ k).coeff.support, Even n ↔ Even (k : ℤ) := by
  induction k with
  | zero =>
    intro n hn
    rw [pow_zero, Finsupp.mem_support_iff,
      show (1 : LaurentPolynomial ℂ) = LaurentPolynomial.C 1 from (map_one _).symm,
      LaurentPolynomial.C_apply] at hn
    split_ifs at hn with h0
    · subst h0; simp
    · exact absurd rfl hn
  | succ k ih =>
    intro n hn
    rw [pow_succ, Finsupp.mem_support_iff, coeff_mul_sinLaurent] at hn
    by_cases h1 : (sinLaurent ^ k).coeff (n - 1) ≠ 0
    · have hp := ih (n - 1) (Finsupp.mem_support_iff.mpr h1)
      have hpar1 : Even n ↔ ¬Even (n - 1) := by rw [Int.even_sub]; simp
      have hpar2 : Even ((k + 1 : ℕ) : ℤ) ↔ ¬Even (k : ℤ) := by
        push_cast; rw [Int.even_add]; simp
      tauto
    · push Not at h1
      have h2 : (sinLaurent ^ k).coeff (n + 1) ≠ 0 := by
        intro h2'; exact hn (by rw [h1, h2']; ring)
      have hp := ih (n + 1) (Finsupp.mem_support_iff.mpr h2)
      have hpar1 : Even n ↔ ¬Even (n + 1) := by rw [Int.even_add]; simp
      have hpar2 : Even ((k + 1 : ℕ) : ℤ) ↔ ¬Even (k : ℤ) := by
        push_cast; rw [Int.even_add]; simp
      tauto

theorem fourierSignApprox_support (ε δ : ℝ) :
    ∀ n ∈ (fourierSignApprox ε δ).coeff.support,
      -(fourierSignDegree ε δ : ℤ) ≤ n ∧ n ≤ fourierSignDegree ε δ := by
  let P := polySignApprox (ε / 2) δ
  have hdeg : P.natDegree ≤ fourierSignDegree ε δ := polySignApprox_natDegree_le_trunc (ε / 2) δ
  have heq : fourierSignApprox ε δ =
      ∑ j ∈ Finset.range (fourierSignDegree ε δ + 1),
        LaurentPolynomial.C ((P.coeff j : ℝ) : ℂ) * sinLaurent ^ j := by
    rw [fourierSignApprox,
      Polynomial.eval₂_eq_sum_range' (LaurentPolynomial.C.comp Complex.ofRealHom)
        (Nat.lt_succ_of_le hdeg) sinLaurent]
    rfl
  intro n hn
  rw [heq, Finsupp.mem_support_iff, coeff_finset_sum] at hn
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hj' : j ≤ fourierSignDegree ε δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_C_mul] at hne
  have hpow_ne : (sinLaurent ^ j).coeff n ≠ 0 := right_ne_zero_of_mul hne
  have hsupp := sinLaurent_pow_support j n (Finsupp.mem_support_iff.mpr hpow_ne)
  omega

theorem fourierSignApprox_coeff_even_zero (ε δ : ℝ) {n : ℤ} (hn : Even n) :
    (fourierSignApprox ε δ).coeff n = 0 := by
  let P := polySignApprox (ε / 2) δ
  have hdeg : P.natDegree ≤ fourierSignDegree ε δ := polySignApprox_natDegree_le_trunc (ε / 2) δ
  have heq : fourierSignApprox ε δ =
      ∑ j ∈ Finset.range (fourierSignDegree ε δ + 1),
        LaurentPolynomial.C ((P.coeff j : ℝ) : ℂ) * sinLaurent ^ j := by
    rw [fourierSignApprox,
      Polynomial.eval₂_eq_sum_range' (LaurentPolynomial.C.comp Complex.ofRealHom)
        (Nat.lt_succ_of_le hdeg) sinLaurent]
    rfl
  rw [heq, coeff_finset_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul]
  by_cases hj : Even j
  · rw [polySignApprox_coeff_even_zero (ε / 2) δ hj, Complex.ofReal_zero, zero_mul]
  · have hzero : (sinLaurent ^ j).coeff n = 0 := by
      by_contra hne
      have hp := (sinLaurent_pow_parity j n (Finsupp.mem_support_iff.mpr hne)).mp hn
      rcases hp with ⟨r, hr⟩
      exact hj ⟨r.toNat, by omega⟩
    rw [hzero, mul_zero]

/-- **Lemma 3 (`lem:Fourier_Approximation_of_sign`, `main.tex:169-185`)**:
For all `ε, δ ∈ (0, 1)`, `S = fourierSignApprox ε δ ∈ ℂ[T, T⁻¹]` is an odd Laurent polynomial
supported in `[-d, d]` with `d = fourierSignDegree ε δ ≤ (120 / ε) * log(2 / δ)` such that:
1. `‖S(e^{ix})‖ ≤ 1` for all `x ∈ [-π, π]` (in fact all `x : ℝ`);
2. `‖S(e^{ix}) - realSign x‖ ≤ δ` for all `x ∈ [-π + ε / 2, -ε / 2] ∪ [ε / 2, π - ε / 2]`. -/
theorem fourier_approximation_of_sign {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let S := fourierSignApprox ε δ
    let d := fourierSignDegree ε δ
    (∀ n ∈ S.coeff.support, -(d : ℤ) ≤ n ∧ n ≤ d) ∧
    (∀ n : ℤ, Even n → S.coeff n = 0) ∧
    (∀ x : ℝ, evalLaurentUnitCircle S (-x) = -evalLaurentUnitCircle S x) ∧
    (d : ℝ) ≤ 120 / ε * Real.log (2 / δ) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-Real.pi) Real.pi → ‖evalLaurentUnitCircle S x‖ ≤ 1) ∧
    (∀ x : ℝ,
      (x ∈ Set.Icc (-Real.pi + ε / 2) (-ε / 2) ∨ x ∈ Set.Icc (ε / 2) (Real.pi - ε / 2)) →
      ‖evalLaurentUnitCircle S x - (realSign x : ℂ)‖ ≤ δ) := by
  dsimp only
  have hP := poly_approximation_of_sign (ε := ε / 2) (δ := δ) (by linarith) (by linarith) hδ0 hδ1
  refine ⟨fourierSignApprox_support ε δ, fun _ hn => fourierSignApprox_coeff_even_zero ε δ hn,
    fun x => ?_, ?_, fun x _ => ?_, fun x hx => ?_⟩
  · rw [evalLaurentUnitCircle_fourierSignApprox, evalLaurentUnitCircle_fourierSignApprox,
      Real.sin_neg, hP.1, Complex.ofReal_neg]
  · have hM_pos : 1 ≤ polySignTrunc (ε / 2) δ := Nat.succ_le_succ (Nat.zero_le _)
    have hcast : ((fourierSignDegree ε δ : ℕ) : ℝ) = 2 * (polySignTrunc (ε / 2) δ : ℝ) - 1 := by
      rw [fourierSignDegree, Nat.cast_sub (by omega : 1 ≤ 2 * polySignTrunc (ε / 2) δ),
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hbd := polySignTrunc_degree_bound (ε := ε / 2) (δ := δ) (by linarith) (by linarith) hδ0 hδ1
    calc
      2 * (polySignTrunc (ε / 2) δ : ℝ) - 1 ≤ 60 / (ε / 2) * Real.log (2 / δ) := hbd
      _ = 120 / ε * Real.log (2 / δ) := by ring
  · rw [evalLaurentUnitCircle_fourierSignApprox, Complex.norm_real, Real.norm_eq_abs]
    exact hP.2.2.2.1 (Real.sin x) ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  · rw [evalLaurentUnitCircle_fourierSignApprox, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hsin_lower : ∀ y : ℝ, y ∈ Set.Icc (ε / 2) (Real.pi - ε / 2) → ε / 4 ≤ Real.sin y := by
      intro y hy
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rcases le_or_gt y (Real.pi / 2) with hle | hgt
      · have hJ := Real.mul_le_sin (by linarith [hy.1]) hle
        calc
          ε / 4 ≤ 2 / Real.pi * (ε / 2) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          _ ≤ 2 / Real.pi * y := by gcongr; exact hy.1
          _ ≤ Real.sin y := hJ
      · have hJ := Real.mul_le_sin (x := Real.pi - y) (by linarith [hy.2]) (by linarith)
        rw [Real.sin_pi_sub] at hJ
        calc
          ε / 4 ≤ 2 / Real.pi * (ε / 2) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          _ ≤ 2 / Real.pi * (Real.pi - y) := by gcongr; linarith [hy.2]
          _ ≤ Real.sin y := hJ
    rcases hx with hneg | hpos
    · have hx_neg : x < 0 := by linarith [hneg.2]
      have hsin_neg : Real.sin x ∈ Set.Icc (-1 : ℝ) (-(ε / 2) / 2) := by
        refine ⟨Real.neg_one_le_sin x, ?_⟩
        have h := hsin_lower (-x) ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
        rw [Real.sin_neg] at h
        linarith
      have hsign_eq : realSign x = realSign (Real.sin x) := by
        rw [realSign_neg hx_neg, realSign_neg (by linarith [hsin_neg.2])]
      rw [hsign_eq]
      exact hP.2.2.2.2 (Real.sin x) (Or.inl hsin_neg)
    · have hx_pos : 0 < x := by linarith [hpos.1]
      have hsin_pos : Real.sin x ∈ Set.Icc ((ε / 2) / 2) 1 := by
        refine ⟨?_, Real.sin_le_one x⟩
        linarith [hsin_lower x hpos]
      have hsign_eq : realSign x = realSign (Real.sin x) := by
        rw [realSign_pos hx_pos, realSign_pos (by linarith [hsin_pos.1])]
      rw [hsign_eq]
      exact hP.2.2.2.2 (Real.sin x) (Or.inr hsin_pos)

/-- Corollary of **Lemma 3 (`lem:Fourier_Approximation_of_sign`)** with the literal
`O((1 / ε) log(1 / δ))` degree bound for `ε ∈ (0, 1)` and `δ ∈ (0, 1 / 2]`. -/
theorem fourier_approximation_of_sign_le_half {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let S := fourierSignApprox ε δ
    let d := fourierSignDegree ε δ
    (∀ n ∈ S.coeff.support, -(d : ℤ) ≤ n ∧ n ≤ d) ∧
    (∀ n : ℤ, Even n → S.coeff n = 0) ∧
    (∀ x : ℝ, evalLaurentUnitCircle S (-x) = -evalLaurentUnitCircle S x) ∧
    (d : ℝ) ≤ 240 / ε * Real.log (1 / δ) ∧
    (∀ x : ℝ, x ∈ Set.Icc (-Real.pi) Real.pi → ‖evalLaurentUnitCircle S x‖ ≤ 1) ∧
    (∀ x : ℝ,
      (x ∈ Set.Icc (-Real.pi + ε / 2) (-ε / 2) ∨ x ∈ Set.Icc (ε / 2) (Real.pi - ε / 2)) →
      ‖evalLaurentUnitCircle S x - (realSign x : ℂ)‖ ≤ δ) := by
  have h := fourier_approximation_of_sign hε0 hε1 hδ0 (by linarith : δ < 1)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have hpow : 2 / δ ≤ (1 / δ) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (by positivity)]
      nlinarith
    calc
      Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) hpow
      _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
  calc
    (fourierSignDegree ε δ : ℝ) ≤ 120 / ε * Real.log (2 / δ) := h.2.2.2.1
    _ ≤ 120 / ε * (2 * Real.log (1 / δ)) := by gcongr
    _ = 240 / ε * Real.log (1 / δ) := by ring

end Papers.arxiv_2404_05810

end
