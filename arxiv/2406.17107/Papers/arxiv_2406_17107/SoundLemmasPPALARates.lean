module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.SoundLemmasPPALA

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sound PPALA Ergodic Primal Stationarity and Iterate Rates (`arXiv:2406.17107`)

Formalization of the ergodic primal stationarity convergence rates, complexity bound, and
squared successive-difference rates for PPALA (`alg:ppala`) from Moon–Kim–Chandra–Brinton–Hashemi
(*Beyond Convexity: Proximal-Perturbed Lagrangian Methods for Efficient Functional Constrained
Optimization*, `arXiv:2406.17107`, 2025-10-28):

- `lem_stationarity_ppala_part1_q_one`, `lem_stationarity_ppala_part1_q_lt_one`: ergodic primal
  stationarity convergence (`O(log(T+1)/T)` for `q = 1`, `O(T^{-q})` for `2/3 < q < 1`).
- `cor1_primal_stationarity`: `Õ(1/ε²)` iteration complexity for `ε`-primal stationarity (`q = 1`).
- `rmk_rate_iterates_ppala`: squared successive-difference ergodic rates and vanishing limit.
- `ppala_iterates_sum_core`, `ppala_residual_sum_of_iterates`, `avg_rates_of_delta_sum`:
  cumulative delta-sum and ergodic rate transfer bounds used by `SoundLemmasPPALABounds`.

All omitted boundedness hypotheses (`‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ`), `L_ℓ`
calibration, and `k = 0` initialization consistency (`x_0 ∈ dom(r)`, `u_0 ∈ ℝᵐ_+`, `z_0 = optZ`,
`λ_0 = optLambda`) are stated explicitly.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section PPALARates

private lemma exists_lower_bound_f_add_r_ppala {n m : ℕ} {P : FuncConstrainedProb n m}
    {Dx : ℝ} (hr : IsProperClosedConvex P.r) (hDx : HasBoundedDom P Dx)
    (hf : ∀ x ∈ effDom P.r, DifferentiableAt ℝ P.f x) :
    ∃ Lfr : ℝ, ∀ x ∈ effDom P.r, Lfr ≤ P.f x + (P.r x).toReal := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hDx' := hasBoundedDom_iff.mp hDx
  have hlsc : LowerSemicontinuousOn (fun x ↦ P.f x + (P.r x).toReal) (effDom P.r) := by
    intro x hx a ha
    set rx : ℝ := (P.r x).toReal
    set eps : ℝ := (P.f x + rx - a) / 2
    have heps : 0 < eps := by dsimp only [eps, rx]; linarith
    have hf_nhds : ∀ᶠ y in 𝓝 x, P.f x - eps < P.f y :=
      (hf x hx).continuousAt.tendsto.eventually (Ioi_mem_nhds (by linarith))
    have hlt_r : ((rx - eps : ℝ) : EReal) < P.r x := by
      have hx_coe : (rx : EReal) = P.r x :=
        EReal.coe_toReal (mem_effDom_iff.mp hx) (hr'.1.ne_bot x)
      rw [← hx_coe, EReal.coe_lt_coe_iff]
      linarith
    have hr_nhds : ∀ᶠ y in 𝓝 x, ((rx - eps : ℝ) : EReal) < P.r y := hr'.2.1 x _ hlt_r
    have hmem : ∀ᶠ y in 𝓝[effDom P.r] x, y ∈ effDom P.r := self_mem_nhdsWithin
    filter_upwards [hf_nhds.filter_mono nhdsWithin_le_nhds,
      hr_nhds.filter_mono nhdsWithin_le_nhds, hmem] with y hfy hry hy
    set ry : ℝ := (P.r y).toReal
    have hy_coe : (ry : EReal) = P.r y :=
      EReal.coe_toReal (mem_effDom_iff.mp hy) (hr'.1.ne_bot y)
    rw [← hy_coe, EReal.coe_lt_coe_iff] at hry
    dsimp only [eps, rx, ry] at hfy hry
    linarith
  obtain ⟨xmin, _, hmin⟩ := hlsc.exists_isMinOn hDx'.1 hDx'.2.1
  exact ⟨P.f xmin + (P.r xmin).toReal, fun x hx ↦ hmin hx⟩

private lemma telescope_decrease_rate_ppala {a L dhat : ℕ → ℝ} {Cp Lmin : ℝ} (hCp : 0 < Cp)
    (hdec : ∀ k, Cp * a k ≤ L k - L (k + 1) + dhat k)
    (hlow : ∀ T : ℕ, 1 ≤ T → Lmin ≤ L T) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, a k ≤ (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / Cp := by
  have hsum : Cp * ∑ k ∈ Finset.range T, a k ≤
      L 0 - L T + ∑ k ∈ Finset.range T, dhat k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range T, Cp * a k
        ≤ ∑ k ∈ Finset.range T, (L k - L (k + 1) + dhat k) :=
            Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (∑ k ∈ Finset.range T, (L k - L (k + 1))) + ∑ k ∈ Finset.range T, dhat k :=
            Finset.sum_add_distrib
      _ = L 0 - L T + ∑ k ∈ Finset.range T, dhat k := by
            rw [Finset.sum_range_sub' L T]
  have hL : L 0 - L T ≤ L 0 - Lmin := sub_le_sub_left (hlow T hT) _
  rw [le_div_iff₀ hCp, mul_comm]
  linarith

private lemma rpow_mvt_neg {r a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, b ^ r - a ^ r = r * c ^ (r - 1) * (b - a) := by
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun x : ℝ ↦ x ^ r) (r * t ^ (r - 1)) t :=
    fun t ht ↦ (Real.hasStrictDerivAt_rpow_const_of_ne (lt_of_lt_of_le ha ht.1).ne' r).hasDerivAt
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Icc a b) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ r) (fun t ↦ r * t ^ (r - 1)) hab hcont
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)) with ⟨c, hc, hslope⟩
  refine ⟨c, hc, ?_⟩
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at hslope
  linarith

private lemma rpow_neg_le_sub_of_neg {r : ℝ} (hr : r < 0) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (r - 1) ≤ ((k : ℝ) ^ r - ((k : ℝ) + 1) ^ r) / (-r) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hab : (k : ℝ) < (k : ℝ) + 1 := by linarith
  rcases rpow_mvt_neg (r := r) hk_pos hab with ⟨c, hc, hslope⟩
  have hmono : ((k : ℝ) + 1) ^ (r - 1) ≤ c ^ (r - 1) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc.1) hc.2.le (by linarith)
  have hneg : -r > 0 := by linarith
  have hmul : (-r) * ((k : ℝ) + 1) ^ (r - 1) ≤ (-r) * c ^ (r - 1) :=
    mul_le_mul_of_nonneg_left hmono hneg.le
  have heq : (-r) * c ^ (r - 1) = (k : ℝ) ^ r - ((k : ℝ) + 1) ^ r := by
    rw [add_sub_cancel_left, mul_one] at hslope
    linarith
  rw [le_div_iff₀ hneg, mul_comm]
  linarith

private lemma rpow_neg_le_sub_of_pos_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (r - 1) ≤ (((k : ℝ) + 1) ^ r - (k : ℝ) ^ r) / r := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hab : (k : ℝ) < (k : ℝ) + 1 := by linarith
  rcases rpow_mvt_neg (r := r) hk_pos hab with ⟨c, hc, hslope⟩
  have hmono : ((k : ℝ) + 1) ^ (r - 1) ≤ c ^ (r - 1) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc.1) hc.2.le (by linarith)
  have hmul : r * ((k : ℝ) + 1) ^ (r - 1) ≤ r * c ^ (r - 1) :=
    mul_le_mul_of_nonneg_left hmono hr0.le
  have heq : r * c ^ (r - 1) = ((k : ℝ) + 1) ^ r - (k : ℝ) ^ r := by
    rw [add_sub_cancel_left, mul_one] at hslope
    exact hslope.symm
  rw [le_div_iff₀ hr0, mul_comm]
  linarith

/-- Uniform upper bound on the partial sums of squared PPALA `δ_k` step sizes (`q > 2/3`). -/
theorem sum_ppalaDelta_sq_le {p q : ℝ} (hp : 0 < p) (hq : (2 : ℝ) / 3 < q) (T : ℕ) :
    ∑ k ∈ Finset.range T, (ppalaDelta p q k) ^ 2 ≤ 2 + 1 / (p ^ 2 * (2 * q - 1)) := by
  have h2q : 0 < 2 * q - 1 := by linarith
  have hd0 : (ppalaDelta p q 0) ^ 2 ≤ 1 := by
    have hq0 : q ≠ 0 := by linarith
    rw [ppalaDelta_def, Nat.cast_zero, Real.zero_rpow hq0, mul_zero, zero_add, div_one, one_pow]
  have hd1 : (ppalaDelta p q 1) ^ 2 ≤ 1 := by
    rw [ppalaDelta_def, Nat.cast_one, Real.one_rpow, mul_one]
    have hle : 1 / (p + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ 1 / (p + 1) := by positivity
    nlinarith
  cases T with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
  | succ T1 =>
      cases T1 with
      | zero =>
          rw [Finset.sum_range_one]
          linarith [show (0 : ℝ) ≤ 1 / (p ^ 2 * (2 * q - 1)) by positivity]
      | succ T2 =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have htail : ∑ j ∈ Finset.range T2, (ppalaDelta p q (j + 2)) ^ 2 ≤
              1 / (p ^ 2 * (2 * q - 1)) := by
            have hterm : ∀ j ∈ Finset.range T2,
                (ppalaDelta p q (j + 2)) ^ 2 ≤
                  (1 / (p ^ 2 * (2 * q - 1))) *
                    (((j : ℝ) + 1) ^ (1 - 2 * q) -
                      (((j + 1 : ℕ) : ℝ) + 1) ^ (1 - 2 * q)) := fun j _ ↦ by
              have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
              have hrpow : (ppalaDelta p q (j + 2)) ^ 2 ≤
                  (1 / p ^ 2) * ((j : ℝ) + 2) ^ (-(2 * q)) := by
                rw [ppalaDelta_def, div_pow, one_pow]
                have hpos : 0 < p * ((j + 2 : ℕ) : ℝ) ^ q :=
                  mul_pos hp (Real.rpow_pos_of_pos (by push_cast; positivity) q)
                have hsq_le : (p * ((j + 2 : ℕ) : ℝ) ^ q) ^ 2 ≤
                    (p * ((j + 2 : ℕ) : ℝ) ^ q + 1) ^ 2 := by
                  have : p * ((j + 2 : ℕ) : ℝ) ^ q ≤ p * ((j + 2 : ℕ) : ℝ) ^ q + 1 := by linarith
                  nlinarith
                have hdiv := one_div_le_one_div_of_le (sq_pos_of_pos hpos) hsq_le
                have hrpow_eq : (((j : ℝ) + 2) ^ q) ^ 2 = ((j : ℝ) + 2) ^ (2 * q) := by
                  rw [← Real.rpow_natCast (((j : ℝ) + 2) ^ q) 2, ← Real.rpow_mul hj2.le]
                  congr 1; ring
                have hinv : 1 / ((j : ℝ) + 2) ^ (2 * q) = ((j : ℝ) + 2) ^ (-(2 * q)) := by
                  rw [Real.rpow_neg hj2.le, one_div]
                push_cast at hdiv ⊢
                rw [mul_pow, hrpow_eq] at hdiv
                calc 1 / (p * ((j : ℝ) + 2) ^ q + 1) ^ 2
                    ≤ 1 / (p ^ 2 * ((j : ℝ) + 2) ^ (2 * q)) := hdiv
                  _ = (1 / p ^ 2) * (1 / ((j : ℝ) + 2) ^ (2 * q)) := by ring
                  _ = (1 / p ^ 2) * ((j : ℝ) + 2) ^ (-(2 * q)) := by rw [hinv]
              have hmvt := rpow_neg_le_sub_of_neg (r := 1 - 2 * q) (by linarith)
                (k := j + 1) (by omega)
              have hj1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
              have hexp : 1 - 2 * q - 1 = -(2 * q) := by ring
              have hneg : -(1 - 2 * q) = 2 * q - 1 := by ring
              rw [hj1, hexp, hneg] at hmvt
              have hmul := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ 1 / p ^ 2)
              have hcast1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
              have hcast2 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
              have heq : (1 / p ^ 2) *
                  ((((j + 1 : ℕ) : ℝ) ^ (1 - 2 * q) - ((j : ℝ) + 2) ^ (1 - 2 * q)) /
                    (2 * q - 1)) =
                  (1 / (p ^ 2 * (2 * q - 1))) *
                    (((j : ℝ) + 1) ^ (1 - 2 * q) -
                      (((j + 1 : ℕ) : ℝ) + 1) ^ (1 - 2 * q)) := by
                rw [hcast2, hcast1]
                field_simp [hp.ne', h2q.ne']
              exact hrpow.trans (hmul.trans_eq heq)
            calc ∑ j ∈ Finset.range T2, (ppalaDelta p q (j + 2)) ^ 2
                ≤ ∑ j ∈ Finset.range T2, (1 / (p ^ 2 * (2 * q - 1))) *
                    (((j : ℝ) + 1) ^ (1 - 2 * q) -
                      (((j + 1 : ℕ) : ℝ) + 1) ^ (1 - 2 * q)) :=
                    Finset.sum_le_sum hterm
              _ = (1 / (p ^ 2 * (2 * q - 1))) * ∑ j ∈ Finset.range T2,
                    (((j : ℝ) + 1) ^ (1 - 2 * q) -
                      (((j + 1 : ℕ) : ℝ) + 1) ^ (1 - 2 * q)) := by
                    rw [← Finset.mul_sum]
              _ = (1 / (p ^ 2 * (2 * q - 1))) *
                    ((1 : ℝ) ^ (1 - 2 * q) - ((T2 : ℝ) + 1) ^ (1 - 2 * q)) := by
                    rw [Finset.sum_range_sub' (fun j ↦ ((j : ℝ) + 1) ^ (1 - 2 * q)) T2]
                    simp
              _ ≤ (1 / (p ^ 2 * (2 * q - 1))) * 1 := by
                    have hrn : 0 ≤ ((T2 : ℝ) + 1) ^ (1 - 2 * q) :=
                      Real.rpow_nonneg (by positivity) _
                    rw [Real.one_rpow]
                    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = 1 / (p ^ 2 * (2 * q - 1)) := mul_one _
          linarith

private lemma sum_inv_succ_le_log_succ_ppala (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) ≤
      (1 / Real.log 2 + 1) * Real.log ((T : ℝ) + 1) := by
  have hlog : ∀ s : ℕ, 1 ≤ s →
      ∑ k ∈ Finset.range s, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (s : ℝ) := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
        cases s with
        | zero => simp
        | succ s0 =>
            rw [Finset.sum_range_succ]
            have ihs := ih (by omega)
            set r : ℝ := (s0 : ℝ) + 1
            have hr : 0 < r := by positivity
            have hr1 : 0 < r + 1 := by positivity
            have hlog_ineq : Real.log (r / (r + 1)) ≤ r / (r + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hr hr1)
            rw [Real.log_div hr.ne' hr1.ne'] at hlog_ineq
            have hfrac : r / (r + 1) - 1 = -(1 / (r + 1)) := by
              field_simp [hr1.ne']; ring
            have hstep : 1 / (r + 1) ≤ Real.log (r + 1) - Real.log r := by linarith
            push_cast at ihs ⊢
            change ∑ k ∈ Finset.range (s0 + 1), (1 : ℝ) / ((k : ℝ) + 1) + 1 / (r + 1) ≤
              1 + Real.log (r + 1)
            change ∑ k ∈ Finset.range (s0 + 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log r at ihs
            linarith
  have hbase := hlog T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlog_mono : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log hTpos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log ((T : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hmul : 1 ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  nlinarith

private lemma sum_ppalaDelta_q_one_le {p : ℝ} (hp : 0 < p) (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, ppalaDelta p 1 k ≤
      (1 / Real.log 2 + (1 / p) * (1 / Real.log 2 + 1)) * Real.log ((T : ℝ) + 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log ((T : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hone : 1 ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) := by
    calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / Real.log 2) * Real.log ((T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  cases T with
  | zero => omega
  | succ t =>
      rw [Finset.sum_range_succ']
      have hd0 : ppalaDelta p 1 0 = 1 := by simp [ppalaDelta_q_one]
      cases t with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          rw [hd0]
          have hlog_nn : 0 ≤ Real.log ((1 : ℝ) + 1) := Real.log_nonneg (by norm_num)
          have hpos : 0 ≤ (1 / p) * (1 / Real.log 2 + 1) * Real.log ((1 : ℝ) + 1) := by positivity
          push_cast at hone ⊢
          nlinarith
      | succ t0 =>
          have htail : ∑ k ∈ Finset.range (t0 + 1), ppalaDelta p 1 (k + 1) ≤
              (1 / p) * (1 / Real.log 2 + 1) * Real.log ((t0 + 2 : ℕ) : ℝ) := by
            have hterm : ∀ k ∈ Finset.range (t0 + 1),
                ppalaDelta p 1 (k + 1) ≤ (1 / p) * ((1 : ℝ) / ((k : ℝ) + 1)) := fun k _ ↦ by
              rw [ppalaDelta_q_one]
              have hk1 : 0 < p * ((k : ℝ) + 1) := mul_pos hp (by positivity)
              have hle : p * ((k : ℝ) + 1) ≤ p * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
              calc 1 / (p * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / (p * ((k : ℝ) + 1)) :=
                    one_div_le_one_div_of_le hk1 hle
                _ = (1 / p) * (1 / ((k : ℝ) + 1)) := by field_simp [hp.ne']
            have hsum1 := Finset.sum_le_sum hterm
            rw [← Finset.mul_sum] at hsum1
            have hharm := sum_inv_succ_le_log_succ_ppala (t0 + 1) (by omega)
            have hlog_le : Real.log ((t0 + 1 : ℕ) + 1 : ℝ) ≤ Real.log ((t0 + 2 : ℕ) : ℝ) := by
              apply Real.log_le_log (by positivity)
              push_cast; linarith
            calc ∑ k ∈ Finset.range (t0 + 1), ppalaDelta p 1 (k + 1)
                ≤ (1 / p) * ∑ k ∈ Finset.range (t0 + 1), (1 : ℝ) / ((k : ℝ) + 1) := hsum1
              _ ≤ (1 / p) * ((1 / Real.log 2 + 1) * Real.log ((t0 + 1 : ℕ) + 1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hharm (by positivity)
              _ ≤ (1 / p) * ((1 / Real.log 2 + 1) * Real.log ((t0 + 2 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by positivity)
              _ = (1 / p) * (1 / Real.log 2 + 1) * Real.log ((t0 + 2 : ℕ) : ℝ) := by ring
          have hlog_mon : Real.log ((t0 + 2 : ℕ) : ℝ) ≤
              Real.log (((t0 + 1 + 1 : ℕ) : ℝ) + 1) := by
            apply Real.log_le_log (by positivity)
            push_cast; linarith
          have htail2 : ∑ k ∈ Finset.range (t0 + 1), ppalaDelta p 1 (k + 1) ≤
              (1 / p) * (1 / Real.log 2 + 1) * Real.log (((t0 + 1 + 1 : ℕ) : ℝ) + 1) :=
            htail.trans (mul_le_mul_of_nonneg_left hlog_mon (by positivity))
          rw [hd0]
          push_cast at hone htail2 ⊢
          linarith

private lemma sum_ppalaDelta_q_lt_one_le {p q : ℝ} (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1)
    (T : ℕ) :
    ∑ k ∈ Finset.range T, ppalaDelta p q k ≤
      2 + (1 / (p * (1 - q))) * (T : ℝ) ^ (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hd0 : ppalaDelta p q 0 = 1 := by
    rw [ppalaDelta_def, Nat.cast_zero, Real.zero_rpow hq0.ne', mul_zero, zero_add, div_one]
  have hd1 : ppalaDelta p q 1 ≤ 1 := by
    rw [ppalaDelta_def, Nat.cast_one, Real.one_rpow, mul_one, div_le_one (by positivity)]
    linarith
  cases T with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
  | succ T1 =>
      cases T1 with
      | zero =>
          rw [Finset.sum_range_one, hd0]
          have hrn : 0 ≤ ((1 : ℕ) : ℝ) ^ (1 - q) := Real.rpow_nonneg (by norm_num) _
          have hpos : 0 ≤ (1 / (p * (1 - q))) * ((1 : ℕ) : ℝ) ^ (1 - q) := by positivity
          linarith
      | succ T2 =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have htail : ∑ j ∈ Finset.range T2, ppalaDelta p q (j + 2) ≤
              (1 / (p * (1 - q))) * ((T2 + 2 : ℕ) : ℝ) ^ (1 - q) := by
            have hterm : ∀ j ∈ Finset.range T2,
                ppalaDelta p q (j + 2) ≤
                  (1 / (p * (1 - q))) *
                    ((((j + 1 : ℕ) : ℝ) + 1) ^ (1 - q) - ((j : ℝ) + 1) ^ (1 - q)) :=
              fun j _ ↦ by
                have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
                have hrpow : ppalaDelta p q (j + 2) ≤ (1 / p) * ((j : ℝ) + 2) ^ (-q) := by
                  rw [ppalaDelta_def]
                  have hpos : 0 < p * ((j + 2 : ℕ) : ℝ) ^ q :=
                    mul_pos hp (Real.rpow_pos_of_pos (by push_cast; positivity) q)
                  have hle : p * ((j + 2 : ℕ) : ℝ) ^ q ≤
                      p * ((j + 2 : ℕ) : ℝ) ^ q + 1 := by linarith
                  have hdiv := one_div_le_one_div_of_le hpos hle
                  have hinv : 1 / ((j : ℝ) + 2) ^ q = ((j : ℝ) + 2) ^ (-q) := by
                    rw [Real.rpow_neg hj2.le, one_div]
                  push_cast at hdiv ⊢
                  calc 1 / (p * ((j : ℝ) + 2) ^ q + 1) ≤ 1 / (p * ((j : ℝ) + 2) ^ q) := hdiv
                    _ = (1 / p) * (1 / ((j : ℝ) + 2) ^ q) := by ring
                    _ = (1 / p) * ((j : ℝ) + 2) ^ (-q) := by rw [hinv]
                have hmvt := rpow_neg_le_sub_of_pos_lt_one (r := 1 - q) h1q (by linarith)
                  (k := j + 1) (by omega)
                have hj1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
                have hexp : 1 - q - 1 = -q := by ring
                rw [hj1, hexp] at hmvt
                have hmul := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ 1 / p)
                have hcast1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
                have hcast2 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
                have heq : (1 / p) *
                    ((((j : ℝ) + 2) ^ (1 - q) - ((j + 1 : ℕ) : ℝ) ^ (1 - q)) / (1 - q)) =
                    (1 / (p * (1 - q))) *
                      ((((j + 1 : ℕ) : ℝ) + 1) ^ (1 - q) - ((j : ℝ) + 1) ^ (1 - q)) := by
                  rw [hcast2, hcast1]
                  field_simp [hp.ne', h1q.ne']
                exact hrpow.trans (hmul.trans_eq heq)
            calc ∑ j ∈ Finset.range T2, ppalaDelta p q (j + 2)
                ≤ ∑ j ∈ Finset.range T2, (1 / (p * (1 - q))) *
                    ((((j + 1 : ℕ) : ℝ) + 1) ^ (1 - q) - ((j : ℝ) + 1) ^ (1 - q)) :=
                    Finset.sum_le_sum hterm
              _ = (1 / (p * (1 - q))) * ∑ j ∈ Finset.range T2,
                    ((((j + 1 : ℕ) : ℝ) + 1) ^ (1 - q) - ((j : ℝ) + 1) ^ (1 - q)) := by
                    rw [← Finset.mul_sum]
              _ = (1 / (p * (1 - q))) *
                    (((T2 : ℝ) + 1) ^ (1 - q) - (1 : ℝ) ^ (1 - q)) := by
                    rw [Finset.sum_range_sub (fun j ↦ ((j : ℝ) + 1) ^ (1 - q)) T2]
                    simp
              _ ≤ (1 / (p * (1 - q))) * ((T2 + 2 : ℕ) : ℝ) ^ (1 - q) := by
                    have h1 : (1 : ℝ) ^ (1 - q) = 1 := Real.one_rpow _
                    have hm : ((T2 : ℝ) + 1) ^ (1 - q) ≤ ((T2 + 2 : ℕ) : ℝ) ^ (1 - q) := by
                      apply Real.rpow_le_rpow (by positivity)
                      · push_cast; linarith
                      · exact h1q.le
                    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith

private lemma tendsto_const_add_log_succ_div_ppala (A1 A2 : ℝ) :
    Tendsto (fun T : ℕ ↦ A1 / (T : ℝ) + A2 * Real.log ((T : ℝ) + 1) / (T : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ A1 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun T : ℕ ↦ Real.log ((T : ℝ) + 1) / ((T : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun T : ℕ ↦ ((T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun T : ℕ ↦ (1 : ℝ) + 1 / (T : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hTpos : (T : ℝ) ≠ 0 := by positivity
    field_simp [hTpos]
  have h2 : Tendsto (fun T : ℕ ↦ A2 * Real.log ((T : ℝ) + 1) / (T : ℝ)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun T : ℕ ↦
        A2 * ((Real.log ((T : ℝ) + 1) / ((T : ℝ) + 1)) * (((T : ℝ) + 1) / (T : ℝ))))
        atTop (𝓝 (A2 * (0 * 1))) :=
      tendsto_const_nhds.mul (hlog.mul hrat)
    simp only [zero_mul, mul_zero] at hprod
    refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hTpos : (T : ℝ) ≠ 0 := by positivity
    have hT1pos : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hTpos, hT1pos]
  simpa using h1.add h2

private lemma tendsto_const_add_div_rpow_ppala (A1 A2 q : ℝ) (hq : 0 < q) :
    Tendsto (fun T : ℕ ↦ A1 / (T : ℝ) + A2 / (T : ℝ) ^ q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ A1 / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun T : ℕ ↦ A2 / (T : ℝ) ^ q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  simpa using h1.add h2

private lemma ppala_ppal_lower_bound {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Dx Bmu Ll Mg : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu) :
    ∃ Lmin : ℝ, ∀ T : ℕ, 1 ≤ T →
      Lmin ≤ (ppalLagrangian P hp.alpha hp.beta (wSeq T).x (wSeq T).u
        (wSeq T).z (wSeq T).lam (wSeq T).mu).toReal := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hLf' := hasLipschitzGradF_iff.mp hLf
  obtain ⟨Lfr, hLfr⟩ := exists_lower_bound_f_add_r_ppala hr hDx hLf'.2.1
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have halpha : 0 < hp.alpha := lt_trans zero_lt_one hp.alpha_gt_one
  have hab : 1 + hp.alpha * hp.beta ≠ 0 := (add_pos one_pos (mul_pos halpha hp.beta_pos)).ne'
  refine ⟨Lfr - (1 / (2 * rho)) * Bmu ^ 2, fun T hT ↦ ?_⟩
  cases T with
  | zero => omega
  | succ t =>
      have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj t
      have hxT := ppala_traj_mem_effDom htraj hx0 (t + 1)
      have hL_eq : (ppalLagrangian P hp.alpha hp.beta (wSeq (t + 1)).x (wSeq (t + 1)).u
          (wSeq (t + 1)).z (wSeq (t + 1)).lam (wSeq (t + 1)).mu).toReal =
          ppalSmooth P hp.alpha hp.beta (wSeq (t + 1)).x (wSeq (t + 1)).u
            (wSeq (t + 1)).z (wSeq (t + 1)).lam (wSeq (t + 1)).mu +
            (P.r (wSeq (t + 1)).x).toReal := by
        rw [ppalLagrangian_def,
          EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
            (mem_effDom_iff.mp hxT) (hr'.1.ne_bot _),
          EReal.toReal_coe]
      have hsm_eq := ppalSmooth_eq_norm_sq_diff P halpha.ne' hab
        hstep.2.2.2.1 hstep.2.2.2.2
      have hmu_sq : ‖(wSeq (t + 1)).mu‖ ^ 2 ≤ Bmu ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hBmu (t + 1)) 2
      have hlam_sq : 0 ≤ (1 / (2 * rho)) * ‖(wSeq (t + 1)).lam‖ ^ 2 := by positivity
      have hdiff_sq : 0 ≤ (1 / (2 * rho)) * ‖(wSeq (t + 1)).lam - (wSeq (t + 1)).mu‖ ^ 2 := by
        positivity
      have hfr : Lfr ≤ P.f (wSeq (t + 1)).x + (P.r (wSeq (t + 1)).x).toReal := hLfr _ hxT
      dsimp only [rho] at hsm_eq hlam_sq hdiff_sq ⊢
      rw [hL_eq, hsm_eq]
      nlinarith [show 0 ≤ 1 / (2 * rhoParam hp.alpha hp.beta) by positivity]

/-- Telescoped cumulative upper bound on squared PPALA primal differences
`‖x_{k+1} - x_k‖² + ‖u_{k+1} - u_k‖²`. -/
theorem ppala_iterates_sum_core {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2)) :
    ∃ c3 B0 : ℝ, 0 < c3 ∧ 0 ≤ B0 ∧
      ∀ T : ℕ, 1 ≤ T →
        ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          B0 + (1 / (rhoParam hp.alpha hp.beta * c3)) *
            ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
  set rho := rhoParam hp.alpha hp.beta
  set c1 := (1 / 2) * (1 / hp.eta - Ll - 3 * rho * Mg ^ 2)
  set c2 := 1 / hp.tau - 2 * rho
  set c3 := min c1 c2
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have h0 := lem_one_iter_ppal hr hLf hLg hBg htraj hx0 hu0 hz0 hlam0 hBla hBu hLl 0
  have hc3 : 0 < c3 := lt_min h0.1 h0.2.1
  let L : ℕ → ℝ := fun k ↦ (ppalLagrangian P hp.alpha hp.beta (wSeq k).x (wSeq k).u
    (wSeq k).z (wSeq k).lam (wSeq k).mu).toReal
  let dhat : ℕ → ℝ := fun k ↦
    (ppalaDelta hp.p hp.q k) ^ 2 / (4 * rho) + (ppalaDelta hp.p hp.q k) / rho
  have hdec : ∀ k, c3 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
      ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤ L k - L (k + 1) + dhat k := fun k ↦ by
    have hk := lem_one_iter_ppal hr hLf hLg hBg htraj hx0 hu0 hz0 hlam0 hBla hBu hLl k
    have hle1 : c3 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 ≤
        c1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : c3 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 ≤
        c2 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    dsimp only at hk
    dsimp only [L, dhat, rho, c1, c2] at hle1 hle2 ⊢
    linarith [hk.2.2]
  obtain ⟨Lmin, hlow⟩ := ppala_ppal_lower_bound hr hLf hDx htraj hx0 hBmu
  set S2 := 2 + 1 / (hp.p ^ 2 * (2 * hp.q - 1))
  have hS2 : 0 ≤ S2 := by
    have h2q : 0 < 2 * hp.q - 1 := by linarith [hp.q_gt]
    have hp_pos := hp.p_pos
    positivity
  set B0 := max 0 ((L 0 - Lmin + S2 / (4 * rho)) / c3)
  refine ⟨c3, B0, hc3, le_max_left _ _, fun T hT ↦ ?_⟩
  have htel := telescope_decrease_rate_ppala hc3 hdec hlow hT
  have hsum_sq := sum_ppalaDelta_sq_le hp.p_pos hp.q_gt T
  have hdhat_sum : ∑ k ∈ Finset.range T, dhat k ≤
      S2 / (4 * rho) + (1 / rho) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
    have hsplit : ∑ k ∈ Finset.range T, dhat k =
        (1 / (4 * rho)) * ∑ k ∈ Finset.range T, (ppalaDelta hp.p hp.q k) ^ 2 +
          (1 / rho) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [dhat]; ring
    rw [hsplit]
    have h1 : (1 / (4 * rho)) * ∑ k ∈ Finset.range T, (ppalaDelta hp.p hp.q k) ^ 2 ≤
        S2 / (4 * rho) := by
      calc (1 / (4 * rho)) * ∑ k ∈ Finset.range T, (ppalaDelta hp.p hp.q k) ^ 2
          ≤ (1 / (4 * rho)) * S2 := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = S2 / (4 * rho) := by ring
    linarith
  have hdiv : (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / c3 ≤
      (L 0 - Lmin + S2 / (4 * rho)) / c3 +
        (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
    have heq : (L 0 - Lmin + (S2 / (4 * rho) +
        (1 / rho) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k)) / c3 =
        (L 0 - Lmin + S2 / (4 * rho)) / c3 +
          (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
      field_simp [hc3.ne', hrho.ne']; ring
    calc (L 0 - Lmin + ∑ k ∈ Finset.range T, dhat k) / c3
        ≤ (L 0 - Lmin + (S2 / (4 * rho) +
            (1 / rho) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k)) / c3 :=
            div_le_div_of_nonneg_right (by linarith) hc3.le
      _ = _ := heq
  have hB0 : (L 0 - Lmin + S2 / (4 * rho)) / c3 ≤ B0 := le_max_right _ _
  linarith

/-- Cumulative upper bound on squared PPALA primal stationarity residuals in terms of `δ_k`. -/
theorem ppala_residual_sum_of_iterates {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2)) :
    ∃ K0 K1 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧
      ∀ T : ℕ, 1 ≤ T →
        ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
  set rho := rhoParam hp.alpha hp.beta
  set d1 := max (Lf + Bla * Lg + rho * (Mg + Lg * (Bg + Bu) + 2 * Mg ^ 2) + 1 / hp.eta)
    (2 * rho * (Mg + 1) + 1 / hp.tau)
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hBg' := hasBoundedConstraintValAndJac_iff.mp hBg
  obtain ⟨c3, B0, hc3, hB0, hsum⟩ := ppala_iterates_sum_core hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  have hstep_sq : ∀ k : ℕ,
      ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
        ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖ ^ 2 ≤
      3 * d1 ^ 2 *
        (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
        3 * (Mg + 1) ^ 2 * (ppalaDelta hp.p hp.q k) ^ 2 := fun k ↦ by
    have hbd := (lem_upper_bound_primal_gradient_norm hLf hLg hBg htraj hx0 hlam0 hBla hBu k).2
    have hres_sq : ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
        ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖ ^ 2 ≤
        (d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
          (Mg + 1) * ppalaDelta hp.p hp.q k) ^ 2 := by
      have hsq := Real.sq_sqrt (by positivity :
        0 ≤ ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖ ^ 2)
      have hsq2 : (Real.sqrt (‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 ≤
          (d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
            (Mg + 1) * ppalaDelta hp.p hp.q k) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hbd 2
      linarith
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
      fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have h3' := h3 (d1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖)
      (d1 * ‖(wSeq (k + 1)).u - (wSeq k).u‖) ((Mg + 1) * ppalaDelta hp.p hp.q k)
    have hrew : d1 * (‖(wSeq (k + 1)).x - (wSeq k).x‖ + ‖(wSeq (k + 1)).u - (wSeq k).u‖) +
        (Mg + 1) * ppalaDelta hp.p hp.q k =
        d1 * ‖(wSeq (k + 1)).x - (wSeq k).x‖ + d1 * ‖(wSeq (k + 1)).u - (wSeq k).u‖ +
          (Mg + 1) * ppalaDelta hp.p hp.q k := by ring
    rw [mul_pow, mul_pow, mul_pow] at h3'
    rw [hrew] at hres_sq
    linarith
  set S2 := 2 + 1 / (hp.p ^ 2 * (2 * hp.q - 1))
  have h2q : 0 < 2 * hp.q - 1 := by linarith [hp.q_gt]
  have hp_pos := hp.p_pos
  have hS2 : 0 ≤ S2 := by positivity
  set K0 := 3 * d1 ^ 2 * B0 + 3 * (Mg + 1) ^ 2 * S2
  set K1 := 3 * d1 ^ 2 * (1 / (rho * c3))
  refine ⟨K0, K1, by positivity, by positivity, fun T hT ↦ ?_⟩
  have hsum_d2 := sum_ppalaDelta_sq_le hp.p_pos hp.q_gt T
  calc ∑ k ∈ Finset.range T,
        (‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖ ^ 2)
      ≤ ∑ k ∈ Finset.range T, (3 * d1 ^ 2 *
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
          3 * (Mg + 1) ^ 2 * (ppalaDelta hp.p hp.q k) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep_sq k
    _ = 3 * d1 ^ 2 * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
          3 * (Mg + 1) ^ 2 * ∑ k ∈ Finset.range T, (ppalaDelta hp.p hp.q k) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 3 * d1 ^ 2 * (B0 + (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k) +
          3 * (Mg + 1) ^ 2 * S2 := by
        gcongr
        exact hsum T hT
    _ = K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by
        dsimp only [K0, K1]; ring

/-- Ergodic primal stationarity convergence for PPALA in the `q = 1` case
(`lem_stationarity_ppala` Part 1, `arxiv.tex:473-482`, `1495-1511`), explicitly adding
`‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ` and `k = 0` initialization consistency. -/
theorem lem_stationarity_ppala_part1_q_one {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (hq : hp.q = 1) :
    ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
        atTop (𝓝 0) := by
  obtain ⟨K0, K1, hK0, hK1, hsum⟩ := ppala_residual_sum_of_iterates hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  set Mlog := 1 / Real.log 2 + (1 / hp.p) * (1 / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp_pos := hp.p_pos
  have hMlog : 0 ≤ Mlog := by positivity
  set C1' := K0
  set C2' := K1 * Mlog
  have hbound : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
      C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := fun T hT ↦ by
    have hd : ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k ≤
        Mlog * Real.log ((T : ℝ) + 1) := by
      simpa only [hq] using sum_ppalaDelta_q_one_le hp.p_pos T hT
    have htot : ∑ k ∈ Finset.range T,
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
        C1' + C2' * Real.log ((T : ℝ) + 1) := by
      calc _ ≤ K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := hsum T hT
        _ ≤ K0 + K1 * (Mlog * Real.log ((T : ℝ) + 1)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hK1)
        _ = C1' + C2' * Real.log ((T : ℝ) + 1) := by dsimp only [C1', C2']; ring
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)
        ≤ (1 / (T : ℝ)) * (C1' + C2' * Real.log ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
      _ = C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring
  refine ⟨C1', C2', hK0, mul_nonneg hK1 hMlog, hbound, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_log_succ_div_ppala C1' C2')
    (Filter.Eventually.of_forall fun T ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)

/-- Ergodic primal stationarity convergence for PPALA in the `2/3 < q < 1` case
(`lem_stationarity_ppala` Part 1, `arxiv.tex:473-482`, `1495-1511`), explicitly adding
`‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ` and `k = 0` initialization consistency. -/
theorem lem_stationarity_ppala_part1_q_lt_one {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (hq : hp.q < 1) :
    ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
        atTop (𝓝 0) := by
  obtain ⟨K0, K1, hK0, hK1, hsum⟩ := ppala_residual_sum_of_iterates hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  have hq0 : 0 < hp.q := lt_trans (by norm_num) hp.q_gt
  have h1q : 0 < 1 - hp.q := by linarith
  have hp_pos := hp.p_pos
  set C1' := K0 + 2 * K1
  set C2' := K1 * (1 / (hp.p * (1 - hp.q)))
  have hC1' : 0 ≤ C1' := by positivity
  have hC2' : 0 ≤ C2' := by positivity
  have hbound : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
      C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q := fun T hT ↦ by
    have hTpos : (0 : ℝ) < T := by positivity
    have hd := sum_ppalaDelta_q_lt_one_le hp.p_pos hq0 hq T
    have htot : ∑ k ∈ Finset.range T,
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
        C1' + C2' * (T : ℝ) ^ (1 - hp.q) := by
      calc _ ≤ K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := hsum T hT
        _ ≤ K0 + K1 * (2 + (1 / (hp.p * (1 - hp.q))) * (T : ℝ) ^ (1 - hp.q)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hK1)
        _ = C1' + C2' * (T : ℝ) ^ (1 - hp.q) := by dsimp only [C1', C2']; ring
    have hrpow : (1 / (T : ℝ)) * (T : ℝ) ^ (1 - hp.q) = 1 / (T : ℝ) ^ hp.q := by
      rw [one_div, Real.rpow_sub hTpos, Real.rpow_one, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ hTpos.ne', one_mul, one_div]
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)
        ≤ (1 / (T : ℝ)) * (C1' + C2' * (T : ℝ) ^ (1 - hp.q)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
      _ = C1' / (T : ℝ) + C2' * ((1 / (T : ℝ)) * (T : ℝ) ^ (1 - hp.q)) := by ring
      _ = C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q := by rw [hrpow]; ring
  refine ⟨C1', C2', hC1', hC2', hbound, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_div_rpow_ppala C1' C2' hp.q hq0)
    (Filter.Eventually.of_forall fun T ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
    (Filter.eventually_atTop.mpr ⟨1, hbound⟩)

/-- Iteration complexity `Õ(1 / ε²)` for `ε`-primal stationarity under PPALA with `q = 1`
(`cor1`, `arxiv.tex:486-491`, `1559-1572`), explicitly adding `‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`,
`‖μ_k‖ ≤ B_μ` and `k = 0` initialization consistency. -/
theorem cor1_primal_stationarity {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (hq : hp.q = 1) :
    ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          Real.sqrt (C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ))) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
        atTop (𝓝 0) ∧
      (∀ eps : ℝ, 0 < eps → ∃ T0 : ℕ, 1 ≤ T0 ∧ ∀ T : ℕ, T0 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          eps) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∃ T0 : ℕ, 1 ≤ T0 ∧
        (T0 : ℝ) ≤ K * Real.log (1 / eps + 2) / eps ^ 2 + 2 ∧
        ∀ T : ℕ, T0 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
              ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
            eps) := by
  obtain ⟨C1', C2', hC1', hC2', hsq_bd, _⟩ := lem_stationarity_ppala_part1_q_one hr hLf hLg hBg
    hDx htraj hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl hq
  have havg_bd : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
        Real.sqrt (C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) := fun T hT ↦ by
    have hTpos : (0 : ℝ) < T := by positivity
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
      (f := fun k ↦ Real.sqrt
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
    rw [Finset.card_range] at hcs
    have hsq_eq : ∑ k ∈ Finset.range T,
        (Real.sqrt
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 =
        ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (by positivity)
    rw [hsq_eq] at hcs
    have havg_sq : ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 ≤
        C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := by
      have h1 : ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 ≤
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
              ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) := by
        rw [mul_pow]
        calc (1 / (T : ℝ)) ^ 2 * (∑ k ∈ Finset.range T, Real.sqrt _) ^ 2
            ≤ (1 / (T : ℝ)) ^ 2 * ((T : ℝ) * ∑ k ∈ Finset.range T, _) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, _ := by field_simp [hTpos.ne']
      exact h1.trans (hsq_bd T hT)
    exact Real.le_sqrt_of_sq_le havg_sq
  have htend_rhs : Tendsto
      (fun T : ℕ ↦ Real.sqrt (C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)))
      atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_add_log_succ_div_ppala C1' C2')
    rw [Real.sqrt_zero] at ht
    exact ht
  have htend : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
        ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _))
      (Filter.eventually_atTop.mpr ⟨1, havg_bd⟩)
  have hthresh : ∀ eps : ℝ, 0 < eps → ∃ T0 : ℕ, 1 ≤ T0 ∧ ∀ T : ℕ, T0 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
        eps := fun eps heps ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (Metric.ball_mem_nhds 0 heps))
    refine ⟨max 1 N, le_max_left _ _, fun T hT ↦ ?_⟩
    have hball := hN T (le_trans (le_max_right _ _) hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _))] at hball
    exact hball.le
  set M := 2 * C1' + 8 * C2' + 4
  have hM : 4 ≤ M := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogM_pos : 0 < Real.log (M + 2) := Real.log_pos (by linarith)
  set K := M * (Real.log (M + 2) / Real.log 2 + 2)
  have hcomp : ∃ K : ℝ, 0 < K ∧ ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∃ T0 : ℕ, 1 ≤ T0 ∧
      (T0 : ℝ) ≤ K * Real.log (1 / eps + 2) / eps ^ 2 + 2 ∧
      ∀ T : ℕ, T0 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          eps := by
    refine ⟨K, by positivity, fun eps heps ↦ ?_⟩
    set y : ℝ := M / eps ^ 2
    have hy4 : 4 ≤ y := by
      have heps2 : eps ^ 2 < 1 := by nlinarith [heps.1, heps.2]
      have hinv : 1 ≤ 1 / eps ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos heps.1)]; linarith
      calc (4 : ℝ) ≤ M := hM
        _ = M * 1 := (mul_one _).symm
        _ ≤ M * (1 / eps ^ 2) := mul_le_mul_of_nonneg_left hinv (by linarith)
        _ = y := by dsimp only [y]; ring
    have hy_log1 : 1 ≤ Real.log (y + 2) := by
      have hle : (2 : ℝ) ^ (2 : ℕ) ≤ y + 2 := by linarith
      have hlog4 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (y + 2) :=
        Real.log_le_log (by norm_num) hle
      rw [Real.log_pow] at hlog4
      push_cast at hlog4
      linarith
    set T0 : ℕ := Nat.ceil (y * Real.log (y + 2)) + 1
    have hT0_ge1 : 1 ≤ T0 := by omega
    have hT0_ub : (T0 : ℝ) ≤ K * Real.log (1 / eps + 2) / eps ^ 2 + 2 := by
      have hceil : (T0 : ℝ) ≤ y * Real.log (y + 2) + 2 := by
        have hnn : 0 ≤ y * Real.log (y + 2) := mul_nonneg (by linarith) (by linarith)
        have hc := Nat.ceil_lt_add_one hnn
        push_cast [T0]
        linarith
      set z : ℝ := 1 / eps + 2
      have hinv : 0 < 1 / eps := one_div_pos.mpr heps.1
      have hz2 : 2 ≤ z := by dsimp only [z]; linarith
      have h1_z2 : 1 ≤ z ^ 2 := by nlinarith
      have hinv_z2 : 1 / eps ^ 2 ≤ z ^ 2 := by
        have h1 : 1 / eps ≤ z := by dsimp only [z]; linarith
        have hsq : (1 / eps) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hinv.le h1 2
        simpa [one_div, inv_pow] using hsq
      have hy2_le : y + 2 ≤ (M + 2) * z ^ 2 := by
        calc y + 2 = M * (1 / eps ^ 2) + 2 * 1 := by dsimp only [y]; ring
          _ ≤ M * z ^ 2 + 2 * z ^ 2 := add_le_add
              (mul_le_mul_of_nonneg_left hinv_z2 (by linarith))
              (mul_le_mul_of_nonneg_left h1_z2 (by norm_num : (0 : ℝ) ≤ 2))
          _ = (M + 2) * z ^ 2 := by ring
      have hlog_ub : Real.log (y + 2) ≤ (Real.log (M + 2) / Real.log 2 + 2) * Real.log z := by
        have h1 : Real.log (y + 2) ≤ Real.log ((M + 2) * z ^ 2) :=
          Real.log_le_log (by linarith) hy2_le
        have h2 : Real.log ((M + 2) * z ^ 2) = Real.log (M + 2) + 2 * Real.log z := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
          push_cast; ring
        have h3 : 1 ≤ Real.log z / Real.log 2 := by
          rw [one_le_div hlog2_pos]
          exact Real.log_le_log (by norm_num) hz2
        have h4 : Real.log (M + 2) ≤ (Real.log (M + 2) / Real.log 2) * Real.log z := by
          calc Real.log (M + 2) = Real.log (M + 2) * 1 := (mul_one _).symm
            _ ≤ Real.log (M + 2) * (Real.log z / Real.log 2) :=
                mul_le_mul_of_nonneg_left h3 hlogM_pos.le
            _ = (Real.log (M + 2) / Real.log 2) * Real.log z := by ring
        linarith
      have hmul : y * Real.log (y + 2) ≤ K * Real.log z / eps ^ 2 := by
        calc y * Real.log (y + 2)
            ≤ y * ((Real.log (M + 2) / Real.log 2 + 2) * Real.log z) :=
                mul_le_mul_of_nonneg_left hlog_ub (by linarith)
          _ = K * Real.log z / eps ^ 2 := by dsimp only [K, y]; ring
      linarith
    refine ⟨T0, hT0_ge1, hT0_ub, fun T hT ↦ ?_⟩
    have hT_ge1 : 1 ≤ T := le_trans hT0_ge1 hT
    have hTpos : (0 : ℝ) < T := by positivity
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_ge1
    have hT_ge_ylog : y * Real.log (y + 2) ≤ T := by
      have hceil : y * Real.log (y + 2) ≤ (Nat.ceil (y * Real.log (y + 2)) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (y * Real.log (y + 2)) : ℝ) ≤ T0 := by
        push_cast [T0]; linarith
      have hle : (T0 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have hT_ge_y : y ≤ T := by
      calc y = y * 1 := (mul_one _).symm
        _ ≤ y * Real.log (y + 2) := mul_le_mul_of_nonneg_left hy_log1 (by linarith)
        _ ≤ T := hT_ge_ylog
    have hlogT_y : Real.log ((T : ℝ) + 1) * y ≤ 4 * (T : ℝ) := by
      by_cases hcase : (T : ℝ) ≤ y ^ 2
      · have hT1_le : (T : ℝ) + 1 ≤ (y + 2) ^ 2 := by nlinarith
        have hlog_le : Real.log ((T : ℝ) + 1) ≤ Real.log ((y + 2) ^ 2) :=
          Real.log_le_log (by positivity) hT1_le
        rw [Real.log_pow] at hlog_le
        push_cast at hlog_le
        have hmul : Real.log ((T : ℝ) + 1) * y ≤ (2 * Real.log (y + 2)) * y :=
          mul_le_mul_of_nonneg_right hlog_le (by linarith)
        linarith
      · push Not at hcase
        set u : ℝ := Real.sqrt ((T : ℝ) + 1)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
        have hu_sq : u ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hlog_u : Real.log ((T : ℝ) + 1) ≤ 2 * u := by
          have h1 : Real.log ((T : ℝ) + 1) = 2 * Real.log u := by
            rw [← hu_sq, Real.log_pow]; push_cast; ring
          have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
          linarith
        have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
        have hsq : (Real.log ((T : ℝ) + 1) * y) ^ 2 ≤ (4 * (T : ℝ)) ^ 2 := by
          have h1 : Real.log ((T : ℝ) + 1) * y ≤ 2 * u * y :=
            mul_le_mul_of_nonneg_right hlog_u (by linarith)
          have h2 : (Real.log ((T : ℝ) + 1) * y) ^ 2 ≤ (2 * u * y) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hlog_nn (by linarith)) h1 2
          have h3 : (2 * u * y) ^ 2 = 4 * ((T : ℝ) + 1) * y ^ 2 := by
            rw [mul_pow, mul_pow, hu_sq]; ring
          have h4 : 4 * ((T : ℝ) + 1) * y ^ 2 ≤ 4 * (2 * (T : ℝ)) * (T : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hcase.le
              (sq_nonneg y) (by positivity)
          have h5 : 4 * (2 * (T : ℝ)) * (T : ℝ) = 8 * (T : ℝ) ^ 2 := by ring
          have h6 : (4 * (T : ℝ)) ^ 2 = 16 * (T : ℝ) ^ 2 := by ring
          have h7 : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
          linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hpart1 : C1' ≤ (eps ^ 2 / 2) * (T : ℝ) := by
      have hM_eq : M = y * eps ^ 2 := by
        dsimp only [y]
        field_simp [heps.1.ne']
      have h1 : C1' ≤ M / 2 := by dsimp only [M]; linarith
      have h2 : M / 2 = (eps ^ 2 / 2) * y := by rw [hM_eq]; ring
      have h3 : (eps ^ 2 / 2) * y ≤ (eps ^ 2 / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hT_ge_y (by positivity)
      linarith
    have hpart2 : C2' * Real.log ((T : ℝ) + 1) ≤ (eps ^ 2 / 2) * (T : ℝ) := by
      have hM_eq : M = y * eps ^ 2 := by
        dsimp only [y]
        field_simp [heps.1.ne']
      have h1 : y * (C2' * Real.log ((T : ℝ) + 1)) ≤ 4 * C2' * (T : ℝ) := by
        calc y * (C2' * Real.log ((T : ℝ) + 1))
            = C2' * (Real.log ((T : ℝ) + 1) * y) := by ring
          _ ≤ C2' * (4 * (T : ℝ)) := mul_le_mul_of_nonneg_left hlogT_y hC2'
          _ = 4 * C2' * (T : ℝ) := by ring
      have h2 : 4 * C2' ≤ y * (eps ^ 2 / 2) := by
        have hM8 : 8 * C2' ≤ M := by dsimp only [M]; linarith
        linarith
      have h3 : 4 * C2' * (T : ℝ) ≤ y * ((eps ^ 2 / 2) * (T : ℝ)) := by
        calc 4 * C2' * (T : ℝ) ≤ (y * (eps ^ 2 / 2)) * (T : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hTpos.le
          _ = y * ((eps ^ 2 / 2) * (T : ℝ)) := by ring
      exact le_of_mul_le_mul_left (h1.trans h3) (by linarith : 0 < y)
    have hdiv_sq : C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) ≤ eps ^ 2 := by
      have hsum_le : C1' + C2' * Real.log ((T : ℝ) + 1) ≤ eps ^ 2 * (T : ℝ) := by linarith
      calc C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)
          = (C1' + C2' * Real.log ((T : ℝ) + 1)) / (T : ℝ) := by ring
        _ ≤ (eps ^ 2 * (T : ℝ)) / (T : ℝ) := div_le_div_of_nonneg_right hsum_le hTpos.le
        _ = eps ^ 2 := by field_simp [hTpos.ne']
    calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)
        ≤ Real.sqrt (C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) :=
            havg_bd T hT_ge1
      _ ≤ Real.sqrt (eps ^ 2) := Real.sqrt_le_sqrt hdiv_sq
      _ = eps := Real.sqrt_sq heps.1.le
  exact ⟨C1', C2', hC1', hC2', havg_bd, htend, hthresh, hcomp⟩

/-- Iteration complexity `O(1 / ε^{2/q})` for `ε`-primal stationarity under PPALA with
`2/3 < q < 1` (`arxiv.tex:493`), explicitly adding `‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ`,
and `k = 0` initialization consistency. -/
theorem cor1_primal_stationarity_q_lt_one {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2))
    (hq : hp.q < 1) :
    ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
          Real.sqrt (C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q)) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
        atTop (𝓝 0) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∃ T0 : ℕ, 1 ≤ T0 ∧
        (T0 : ℝ) ≤ K / eps ^ (2 / hp.q) + 2 ∧
        ∀ T : ℕ, T0 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
              ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
            eps) := by
  obtain ⟨C1', C2', hC1', hC2', hsq_bd, _⟩ := lem_stationarity_ppala_part1_q_lt_one hr hLf hLg hBg
    hDx htraj hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl hq
  have hq0 : 0 < hp.q := lt_trans (by norm_num) hp.q_gt
  have havg_bd : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) ≤
        Real.sqrt (C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) := fun T hT ↦ by
    have hTpos : (0 : ℝ) < T := by positivity
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
      (f := fun k ↦ Real.sqrt
        (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
    rw [Finset.card_range] at hcs
    have hsq_eq : ∑ k ∈ Finset.range T,
        (Real.sqrt
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 =
        ∑ k ∈ Finset.range T,
          (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (by positivity)
    rw [hsq_eq] at hcs
    have havg_sq : ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 ≤
        C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q := by
      have h1 : ((1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
            ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)) ^ 2 ≤
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
              ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2) := by
        rw [mul_pow]
        calc (1 / (T : ℝ)) ^ 2 * (∑ k ∈ Finset.range T, Real.sqrt _) ^ 2
            ≤ (1 / (T : ℝ)) ^ 2 * ((T : ℝ) * ∑ k ∈ Finset.range T, _) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, _ := by field_simp [hTpos.ne']
      exact h1.trans (hsq_bd T hT)
    exact Real.le_sqrt_of_sq_le havg_sq
  have htend_rhs : Tendsto
      (fun T : ℕ ↦ Real.sqrt (C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q))
      atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_add_div_rpow_ppala C1' C2' hp.q hq0)
    rw [Real.sqrt_zero] at ht
    exact ht
  have htend : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
        ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _))
      (Filter.eventually_atTop.mpr ⟨1, havg_bd⟩)
  set K : ℝ := (2 * C1' + 2 * C2' + 2) ^ (1 / hp.q)
  have hM : 2 ≤ 2 * C1' + 2 * C2' + 2 := by linarith
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C1', C2', hC1', hC2', havg_bd, htend, K, hK, fun eps heps ↦ ?_⟩
  set M : ℝ := 2 * C1' + 2 * C2' + 2
  set B : ℝ := (M / eps ^ 2) ^ (1 / hp.q)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (div_pos (by linarith) (sq_pos_of_pos heps.1)) _
  have heps_sq_lt1 : eps ^ 2 < 1 := by nlinarith [heps.1, heps.2]
  have hM_div_ge1 : 1 ≤ M / eps ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos heps.1)]; linarith
  have hB_ge1 : 1 ≤ B := Real.one_le_rpow hM_div_ge1 (by positivity)
  have hB_eq : B = K / eps ^ (2 / hp.q) := by
    dsimp only [B, K]
    rw [Real.div_rpow (by linarith) (sq_nonneg eps), ← Real.rpow_natCast eps 2,
      ← Real.rpow_mul heps.1.le, show ((2 : ℕ) : ℝ) * (1 / hp.q) = 2 / hp.q by ring]
  set T0 : ℕ := Nat.ceil B + 1
  have hT0_ge1 : 1 ≤ T0 := by omega
  have hT0_ub : (T0 : ℝ) ≤ K / eps ^ (2 / hp.q) + 2 := by
    have hc := Nat.ceil_lt_add_one hB_pos.le
    push_cast [T0]
    linarith [hB_eq]
  refine ⟨T0, hT0_ge1, hT0_ub, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans hT0_ge1 hT
  have hTpos : (0 : ℝ) < T := by positivity
  have hB_le_T : B ≤ (T : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ T0 := by push_cast [T0]; linarith
    have h3 : (T0 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hTq : M / eps ^ 2 ≤ (T : ℝ) ^ hp.q := by
    have hpow := Real.rpow_le_rpow hB_pos.le hB_le_T hq0.le
    have hBq : B ^ hp.q = M / eps ^ 2 := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_pos (by linarith) (sq_pos_of_pos heps.1)).le,
        one_div_mul_cancel hq0.ne', Real.rpow_one]
    linarith
  have hT_ge : M / eps ^ 2 ≤ (T : ℝ) := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_ge1
    have hTq_le : (T : ℝ) ^ hp.q ≤ (T : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hq.le
    linarith
  have hp1 : C1' / (T : ℝ) ≤ eps ^ 2 / 2 := by
    rw [div_le_iff₀ hTpos]
    have hM1 : C1' ≤ M / 2 := by dsimp only [M]; linarith
    have h1 : M ≤ (T : ℝ) * eps ^ 2 := by rwa [div_le_iff₀ (sq_pos_of_pos heps.1)] at hT_ge
    nlinarith
  have hTq_pos : 0 < (T : ℝ) ^ hp.q := Real.rpow_pos_of_pos hTpos _
  have hp2 : C2' / (T : ℝ) ^ hp.q ≤ eps ^ 2 / 2 := by
    rw [div_le_iff₀ hTq_pos]
    have hM2 : C2' ≤ M / 2 := by dsimp only [M]; linarith
    have h1 : M ≤ (T : ℝ) ^ hp.q * eps ^ 2 := by rwa [div_le_iff₀ (sq_pos_of_pos heps.1)] at hTq
    nlinarith
  calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        Real.sqrt (‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).1‖ ^ 2 +
          ‖(ppalaPrimalResidual P (rhoParam hp.alpha hp.beta) hp.eta wSeq k).2.1‖ ^ 2)
      ≤ Real.sqrt (C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) := havg_bd T hT_ge1
    _ ≤ Real.sqrt (eps ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = eps := Real.sqrt_sq heps.1.le

/-- Squared successive-difference ergodic rates and vanishing limit for PPALA
(`rmk_rate_iterates_ppala`, `arxiv.tex:495-506`), explicitly adding `‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`,
`‖μ_k‖ ≤ B_μ` and `k = 0` initialization consistency. -/
theorem rmk_rate_iterates_ppala {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
        (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2))
      atTop (𝓝 0) ∧
      (hp.q = 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
            C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      (hp.q < 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
            C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) := by
  obtain ⟨c3, B0, hc3, hB0, hsum⟩ := ppala_iterates_sum_core hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hp_pos := hp.p_pos
  have hrate1 : hp.q = 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2))
        atTop (𝓝 0) := fun hq ↦ by
    set Mlog := 1 / Real.log 2 + (1 / hp.p) * (1 / Real.log 2 + 1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hMlog : 0 ≤ Mlog := by positivity
    set C1' := B0
    set C2' := (1 / (rho * c3)) * Mlog
    have hbd : ∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := fun T hT ↦ by
      have hd : ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k ≤ Mlog * Real.log ((T : ℝ) + 1) := by
        simpa only [hq] using sum_ppalaDelta_q_one_le hp.p_pos T hT
      have htot : ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' + C2' * Real.log ((T : ℝ) + 1) := by
        calc _ ≤ B0 + (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k :=
              hsum T hT
          _ ≤ B0 + (1 / (rho * c3)) * (Mlog * Real.log ((T : ℝ) + 1)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))
          _ = C1' + C2' * Real.log ((T : ℝ) + 1) := by dsimp only [C1', C2']; ring
      calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2)
          ≤ (1 / (T : ℝ)) * (C1' + C2' * Real.log ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
        _ = C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring
    refine ⟨C1', C2', hB0, by positivity, hbd, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_add_log_succ_div_ppala C1' C2')
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
      (Filter.eventually_atTop.mpr ⟨1, hbd⟩)
  have hrate2 : hp.q < 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2))
        atTop (𝓝 0) := fun hq ↦ by
    have hq0 : 0 < hp.q := lt_trans (by norm_num) hp.q_gt
    have h1q : 0 < 1 - hp.q := by linarith
    set C1' := B0 + 2 * (1 / (rho * c3))
    set C2' := (1 / (rho * c3)) * (1 / (hp.p * (1 - hp.q)))
    have hbd : ∀ T : ℕ, 1 ≤ T →
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q := fun T hT ↦ by
      have hTpos : (0 : ℝ) < T := by positivity
      have hd := sum_ppalaDelta_q_lt_one_le hp.p_pos hq0 hq T
      have htot : ∑ k ∈ Finset.range T,
          (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) ≤
          C1' + C2' * (T : ℝ) ^ (1 - hp.q) := by
        calc _ ≤ B0 + (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k :=
              hsum T hT
          _ ≤ B0 + (1 / (rho * c3)) * (2 + (1 / (hp.p * (1 - hp.q))) * (T : ℝ) ^ (1 - hp.q)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))
          _ = C1' + C2' * (T : ℝ) ^ (1 - hp.q) := by dsimp only [C1', C2']; ring
      have hrpow : (1 / (T : ℝ)) * (T : ℝ) ^ (1 - hp.q) = 1 / (T : ℝ) ^ hp.q := by
        rw [one_div, Real.rpow_sub hTpos, Real.rpow_one, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ hTpos.ne', one_mul, one_div]
      calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
            (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2)
          ≤ (1 / (T : ℝ)) * (C1' + C2' * (T : ℝ) ^ (1 - hp.q)) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
        _ = C1' / (T : ℝ) + C2' * ((1 / (T : ℝ)) * (T : ℝ) ^ (1 - hp.q)) := by ring
        _ = C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q := by rw [hrpow]; ring
    refine ⟨C1', C2', by positivity, by positivity, hbd, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_add_div_rpow_ppala C1' C2' hp.q hq0)
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity))
      (Filter.eventually_atTop.mpr ⟨1, hbd⟩)
  have htend : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T,
      (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2))
      atTop (𝓝 0) := by
    rcases lt_or_eq_of_le hp.q_le with hlt | heq
    · rcases hrate2 hlt with ⟨_, _, _, _, _, ht⟩; exact ht
    · rcases hrate1 heq with ⟨_, _, _, _, _, ht⟩; exact ht
  exact ⟨htend,
    fun hq ↦ let ⟨C1', C2', h1, h2, h3, _⟩ := hrate1 hq; ⟨C1', C2', h1, h2, h3⟩,
    fun hq ↦ let ⟨C1', C2', h1, h2, h3, _⟩ := hrate2 hq; ⟨C1', C2', h1, h2, h3⟩⟩

/-- Generic ergodic convergence rates (`O(log(T+1)/T)` for `q = 1`, `O(T^{-q})` for `q < 1`)
and vanishing limit from an affine `∑ δ_k` upper bound. -/
theorem avg_rates_of_delta_sum {f : ℕ → ℝ} {p q A0 A1 : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hp : 0 < p) (hq0 : 0 < q) (hqle : q ≤ 1) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hsum : ∀ T : ℕ, 1 ≤ T → ∑ k ∈ Finset.range T, f k ≤ A0 + A1 * ∑ k ∈ Finset.range T,
      ppalaDelta p q k) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k) atTop (𝓝 0) ∧
      (q = 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
          C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      (q < 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
          C1' / (T : ℝ) + C2' / (T : ℝ) ^ q) := by
  have hrate1 : q = 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
        C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k) atTop (𝓝 0) := fun hq ↦ by
    set Mlog := 1 / Real.log 2 + (1 / p) * (1 / Real.log 2 + 1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hMlog : 0 ≤ Mlog := by positivity
    set C1' := A0
    set C2' := A1 * Mlog
    have hbd : ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
        C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := fun T hT ↦ by
      have hd : ∑ k ∈ Finset.range T, ppalaDelta p q k ≤ Mlog * Real.log ((T : ℝ) + 1) := by
        simpa only [hq] using sum_ppalaDelta_q_one_le hp T hT
      have htot : ∑ k ∈ Finset.range T, f k ≤ C1' + C2' * Real.log ((T : ℝ) + 1) := by
        calc ∑ k ∈ Finset.range T, f k ≤ A0 + A1 * ∑ k ∈ Finset.range T, ppalaDelta p q k :=
              hsum T hT
          _ ≤ A0 + A1 * (Mlog * Real.log ((T : ℝ) + 1)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hA1)
          _ = C1' + C2' * Real.log ((T : ℝ) + 1) := by dsimp only [C1', C2']; ring
      calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k
          ≤ (1 / (T : ℝ)) * (C1' + C2' * Real.log ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
        _ = C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ) := by ring
    refine ⟨C1', C2', hA0, by positivity, hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_add_log_succ_div_ppala C1' C2')
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hf k))
      (Filter.eventually_atTop.mpr ⟨1, hbd⟩)⟩
  have hrate2 : q < 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
      (∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
        C1' / (T : ℝ) + C2' / (T : ℝ) ^ q) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k) atTop (𝓝 0) := fun hq ↦ by
    have h1q : 0 < 1 - q := by linarith
    set C1' := A0 + 2 * A1
    set C2' := A1 * (1 / (p * (1 - q)))
    have hbd : ∀ T : ℕ, 1 ≤ T → (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k ≤
        C1' / (T : ℝ) + C2' / (T : ℝ) ^ q := fun T hT ↦ by
      have hTpos : (0 : ℝ) < T := by positivity
      have hd := sum_ppalaDelta_q_lt_one_le hp hq0 hq T
      have htot : ∑ k ∈ Finset.range T, f k ≤ C1' + C2' * (T : ℝ) ^ (1 - q) := by
        calc ∑ k ∈ Finset.range T, f k ≤ A0 + A1 * ∑ k ∈ Finset.range T, ppalaDelta p q k :=
              hsum T hT
          _ ≤ A0 + A1 * (2 + (1 / (p * (1 - q))) * (T : ℝ) ^ (1 - q)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hA1)
          _ = C1' + C2' * (T : ℝ) ^ (1 - q) := by dsimp only [C1', C2']; ring
      have hrpow : (1 / (T : ℝ)) * (T : ℝ) ^ (1 - q) = 1 / (T : ℝ) ^ q := by
        rw [one_div, Real.rpow_sub hTpos, Real.rpow_one, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ hTpos.ne', one_mul, one_div]
      calc (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k
          ≤ (1 / (T : ℝ)) * (C1' + C2' * (T : ℝ) ^ (1 - q)) :=
              mul_le_mul_of_nonneg_left htot (by positivity)
        _ = C1' / (T : ℝ) + C2' * ((1 / (T : ℝ)) * (T : ℝ) ^ (1 - q)) := by ring
        _ = C1' / (T : ℝ) + C2' / (T : ℝ) ^ q := by rw [hrpow]; ring
    refine ⟨C1', C2', by positivity, by positivity, hbd, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (tendsto_const_add_div_rpow_ppala C1' C2' q hq0)
      (Filter.Eventually.of_forall fun T ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hf k))
      (Filter.eventually_atTop.mpr ⟨1, hbd⟩)⟩
  have htend : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, f k) atTop (𝓝 0) := by
    rcases lt_or_eq_of_le hqle with hlt | heq
    · rcases hrate2 hlt with ⟨_, _, _, _, _, ht⟩; exact ht
    · rcases hrate1 heq with ⟨_, _, _, _, _, ht⟩; exact ht
  exact ⟨htend,
    fun hq ↦ let ⟨C1', C2', h1, h2, h3, _⟩ := hrate1 hq; ⟨C1', C2', h1, h2, h3⟩,
    fun hq ↦ let ⟨C1', C2', h1, h2, h3, _⟩ := hrate2 hq; ⟨C1', C2', h1, h2, h3⟩⟩

end PPALARates

end Papers.arxiv_2406_17107
