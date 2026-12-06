module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, "A symbolic computational
   approach to the generalized gambler's ruin problem in one and two dimensions",
   arXiv:2412.07667v1, https://arxiv.org/abs/2412.07667, DOI:
   https://doi.org/10.1080/10236198.2025.2603390. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Binomial-Shift and Derivative Bridge for Duration PGFs

This helper module provides the common analytic bridge linking an unshifted duration probability
generating function `F(t) = ∑' k, a_k t^k` (for nonnegative exit-time probabilities `a_k ≥ 0`
satisfying a geometric block-decay bound `a_{k+1} ≤ ρ^{⌊k/K⌋}` with `0 ≤ ρ < 1` and `1 ≤ K`) to
its shifted Taylor expansion `G(z) = F(1 + z) = ∑' m, (∑' k, (k choose m) a_k) z^m` around
`t = 1`.

## Main declarations

* `Papers.arxiv_2412_07667.summable_exp_decay_radius`: explicit convergence radius `δ > 0`
  around `t = 1` where `∑' k, a_k (1 + δ)^k` converges.
* `Papers.arxiv_2412_07667.summable_choose_mul_of_radius`: convergence of all factorial/binomial
  moments `∑' k, (k choose m) a_k`.
* `Papers.arxiv_2412_07667.binom_tsum_eq_subst_add_one`: absolute convergence and substitution
  identity `∑' m, b_m z^m = ∑' k, a_k (1 + z)^k` for `|z| ≤ δ`.
* `Papers.arxiv_2412_07667.binom_hasDerivAt_of_radius`: first and second `HasDerivAt` identities
  at `t = 1` recovering `b_1` and `2 b_2`.
-/

public section

namespace Papers.arxiv_2412_07667

private lemma pow_one_add_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ K : ℕ, (1 + ε) ^ K ≤ 1 + (2 : ℝ) ^ K * ε
  | 0 => by simpa using hε0
  | K + 1 => by
    have ih := pow_one_add_le hε0 hε1 K
    have hpow2 : (1 + ε) ^ K ≤ (2 : ℝ) ^ K :=
      pow_le_pow_left₀ (by linarith) (by linarith) K
    calc (1 + ε) ^ (K + 1)
        = (1 + ε) ^ K + ε * (1 + ε) ^ K := by rw [pow_succ]; ring
      _ ≤ (1 + (2 : ℝ) ^ K * ε) + ε * (2 : ℝ) ^ K :=
          add_le_add ih (mul_le_mul_of_nonneg_left hpow2 hε0)
      _ = 1 + (2 : ℝ) ^ (K + 1) * ε := by rw [pow_succ]; ring

/-- From a geometric block-decay bound `a (k + 1) ≤ ρ ^ (k / K)` (`0 ≤ ρ < 1`, `1 ≤ K`,
`0 ≤ a k`), produces an explicit `δ > 0` such that `∑' k, a k * (1 + δ)^k` converges. -/
theorem summable_exp_decay_radius {a : ℕ → ℝ} {ρ : ℝ} {K : ℕ}
    (ha0 : ∀ k, 0 ≤ a k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hK : 1 ≤ K)
    (ha_bound : ∀ k, a (k + 1) ≤ ρ ^ (k / K)) :
    let δ := (1 - ρ) / (2 * (2 : ℝ) ^ K)
    0 < δ ∧ δ ≤ 1 ∧ ρ * (1 + δ) ^ K < 1 ∧ Summable (fun k => a k * (1 + δ) ^ k) := by
  let δ := (1 - ρ) / (2 * (2 : ℝ) ^ K)
  have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hδ0 : 0 < δ := div_pos (sub_pos.mpr hρ1) (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hpow : (1 + δ) ^ K ≤ 1 + (1 - ρ) / 2 := by
    have h1 := pow_one_add_le hδ0.le hδ1 K
    have hmul : (2 : ℝ) ^ K * δ = (1 - ρ) / 2 := by
      dsimp [δ]
      field_simp
    linarith
  set θ := ρ * (1 + δ) ^ K
  have hθ0 : 0 ≤ θ := mul_nonneg hρ0 (pow_nonneg (by linarith) K)
  have hθ1 : θ < 1 := by
    have hmul : ρ * (1 + δ) ^ K ≤ ρ * (1 + (1 - ρ) / 2) :=
      mul_le_mul_of_nonneg_left hpow hρ0
    have hident : 1 - ρ * (1 + (1 - ρ) / 2) = (1 - ρ) * (2 - ρ) / 2 := by ring
    have hpos : 0 < (1 - ρ) * (2 - ρ) / 2 := by nlinarith
    linarith
  have hsum_succ : Summable (fun n : ℕ => a (n + 1) * (1 + δ) ^ (n + 1)) := by
    refine summable_of_sum_range_le
      (c := (1 + δ) ^ K * (K : ℝ) * (1 / (1 - θ)))
      (fun n => mul_nonneg (ha0 (n + 1)) (pow_nonneg (by linarith) (n + 1))) ?_
    intro n
    let m := n / K + 1
    have hnm : n ≤ m * K := by
      have := Nat.lt_mul_div_succ n (by omega : 0 < K)
      dsimp [m]
      rw [Nat.mul_comm]
      omega
    have hrange_le :
        (∑ i ∈ Finset.range n, a (i + 1) * (1 + δ) ^ (i + 1)) ≤
          ∑ i ∈ Finset.range (m * K), a (i + 1) * (1 + δ) ^ (i + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        (fun i _ _ => mul_nonneg (ha0 (i + 1)) (pow_nonneg (by linarith) (i + 1)))
    have hblock_sum : ∀ q : ℕ,
        (∑ i ∈ Finset.range (q * K), a (i + 1) * (1 + δ) ^ (i + 1)) ≤
          (1 + δ) ^ K * (K : ℝ) * ∑ j ∈ Finset.range q, θ ^ j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
        have htail :
            (∑ j ∈ Finset.range K, a (q * K + j + 1) * (1 + δ) ^ (q * K + j + 1)) ≤
              (1 + δ) ^ K * (K : ℝ) * θ ^ q := by
          calc (∑ j ∈ Finset.range K, a (q * K + j + 1) * (1 + δ) ^ (q * K + j + 1))
              ≤ ∑ _j ∈ Finset.range K, (1 + δ) ^ K * θ ^ q := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjK : j < K := Finset.mem_range.mp hj
                have hdiv : (q * K + j) / K = q := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
                    Nat.div_eq_of_lt hjK, Nat.zero_add]
                have hpow_le : (1 + δ) ^ (q * K + j + 1) ≤ (1 + δ) ^ (K * q + K) :=
                  pow_le_pow_right₀ (by linarith) (by nlinarith)
                have ha_q := ha_bound (q * K + j)
                rw [hdiv] at ha_q
                calc a (q * K + j + 1) * (1 + δ) ^ (q * K + j + 1)
                    ≤ ρ ^ q * (1 + δ) ^ (K * q + K) :=
                      mul_le_mul ha_q hpow_le (pow_nonneg (by linarith) _) (pow_nonneg hρ0 q)
                  _ = (1 + δ) ^ K * θ ^ q := by
                      dsimp [θ]
                      rw [pow_add, pow_mul, mul_pow]
                      ring
            _ = (1 + δ) ^ K * (K : ℝ) * θ ^ q := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        linarith
    have hgeom : (∑ j ∈ Finset.range m, θ ^ j) ≤ 1 / (1 - θ) := by
      have h := geom_sum_mul_neg θ m
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hnonneg : 0 ≤ θ ^ m := pow_nonneg hθ0 m
      nlinarith [div_mul_cancel₀ (1 : ℝ) h1θ.ne']
    calc (∑ i ∈ Finset.range n, a (i + 1) * (1 + δ) ^ (i + 1))
        ≤ (1 + δ) ^ K * (K : ℝ) * ∑ j ∈ Finset.range m, θ ^ j := hrange_le.trans (hblock_sum m)
      _ ≤ (1 + δ) ^ K * (K : ℝ) * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  exact ⟨hδ0, hδ1, hθ1, (summable_nat_add_iff 1).mp hsum_succ⟩

/-- Summability of every binomial moment `∑' k, (k choose m) * a k` when
`∑' k, a k * (1 + δ)^k` converges for `δ > 0`. -/
theorem summable_choose_mul_of_radius {a : ℕ → ℝ} {δ : ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hδ0 : 0 < δ) (hsum : Summable (fun k => a k * (1 + δ) ^ k)) (m : ℕ) :
    Summable (fun k => (Nat.choose k m : ℝ) * a k) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (ha0 k))
    (fun k => ?_) (hsum.mul_left (δ⁻¹ ^ m))
  have hchoose : (Nat.choose k m : ℝ) * δ ^ m ≤ (1 + δ) ^ k := by
    by_cases hmk : m ≤ k
    · have h := Finset.single_le_sum (f := fun j => (Nat.choose k j : ℝ) * δ ^ j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ0.le j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
      rw [add_comm (1 : ℝ) δ, add_pow]
      simpa [one_pow, mul_one, mul_comm] using h
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmk)]
      simp only [Nat.cast_zero, zero_mul]
      exact pow_nonneg (by linarith) k
  have hpow_pos : 0 < δ ^ m := pow_pos hδ0 m
  calc (Nat.choose k m : ℝ) * a k
      = (δ⁻¹ ^ m) * ((Nat.choose k m : ℝ) * δ ^ m * a k) := by
        rw [inv_pow]
        field_simp [hpow_pos.ne']
    _ ≤ (δ⁻¹ ^ m) * ((1 + δ) ^ k * a k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hchoose (ha0 k)) (pow_nonneg (inv_nonneg.mpr hδ0.le) m)
    _ = δ⁻¹ ^ m * (a k * (1 + δ) ^ k) := by ring

private lemma summable_of_abs_le {f : ℕ → ℝ} {g : ℕ → ℝ}
    (hfg : ∀ k, |f k| ≤ g k) (hg : Summable g) : Summable f := by
  have habs : Summable (fun k => |f k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hfg hg
  exact (Summable.of_norm habs)

private lemma abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable (fun k => |f k|)) :
    |∑' k, f k| ≤ ∑' k, |f k| := by
  have hsf : Summable f := Summable.of_norm hf
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg : -(∑' k, f k) = ∑' k, (-f k) := tsum_neg.symm
    have hle : ∑' k, (-f k) ≤ ∑' k, |f k| :=
      hsf.neg.tsum_le_tsum (fun k => neg_le_abs (f k)) hf
    linarith
  · exact hsf.tsum_le_tsum (fun k => le_abs_self (f k)) hf

/-- Substitution identity `G(z) = F(1 + z)` on `|z| ≤ δ` via Fubini exchange of the convergent
double binomial series. -/
theorem binom_tsum_eq_subst_add_one {a : ℕ → ℝ} {δ : ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hδ0 : 0 < δ) (hsum : Summable (fun k => a k * (1 + δ) ^ k)) {z : ℝ} (hz : |z| ≤ δ) :
    Summable (fun k => a k * (1 + z) ^ k) ∧
      Summable (fun m => (∑' k, (Nat.choose k m : ℝ) * a k) * z ^ m) ∧
      ∑' m, (∑' k, (Nat.choose k m : ℝ) * a k) * z ^ m = ∑' k, a k * (1 + z) ^ k := by
  have hsum_abs_k : Summable (fun k => a k * (1 + |z|) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (ha0 k) (pow_nonneg (by positivity) k))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) k) (ha0 k))
      hsum
  have hsum_k : Summable (fun k => a k * (1 + z) ^ k) := by
    refine summable_of_abs_le (fun k => ?_) hsum_abs_k
    rw [abs_mul, abs_of_nonneg (ha0 k), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le 1 z |>.trans (by simp)) k) (ha0 k)
  let g : ℕ → ℕ → ℝ := fun k m => (Nat.choose k m : ℝ) * a k * z ^ m
  have hg_abs_eq : ∀ k m, |g k m| = a k * ((Nat.choose k m : ℝ) * |z| ^ m) := by
    intro k m
    dsimp [g]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (ha0 k), abs_pow]
    ring
  have hg_abs_prod : Summable (fun p : ℕ × ℕ => |g p.1 p.2|) := by
    refine (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => |g p.1 p.2|)
      (fun p => abs_nonneg _)).mpr ⟨?_, ?_⟩
    · intro k
      refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun m hm => ?_
      have hkm : k < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      simp [g, Nat.choose_eq_zero_of_lt hkm]
    · have htsum_eq : ∀ k, (∑' m, |g k m|) = a k * (1 + |z|) ^ k := by
        intro k
        have hfin : (∑' m, |g k m|) = ∑ m ∈ Finset.range (k + 1), |g k m| := by
          refine tsum_eq_sum fun m hm => ?_
          have hkm : k < m := by simp only [Finset.mem_range, not_lt] at hm; omega
          simp [g, Nat.choose_eq_zero_of_lt hkm]
        rw [hfin]
        calc (∑ m ∈ Finset.range (k + 1), |g k m|)
            = a k * ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * |z| ^ m := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => hg_abs_eq k m
          _ = a k * (1 + |z|) ^ k := by
              congr 1
              rw [add_comm (1 : ℝ) |z|, add_pow]
              refine Finset.sum_congr rfl fun m _ => by simp [one_pow]; ring
      simpa only [htsum_eq] using hsum_abs_k
  have hg_prod : Summable (Function.uncurry g) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs, Function.uncurry] using hg_abs_prod)
  have hsum_m_delta :
      Summable (fun m => (∑' k, (Nat.choose k m : ℝ) * a k) * δ ^ m) := by
    refine summable_of_sum_range_le
      (c := ∑' k, a k * (1 + δ) ^ k)
      (fun m => mul_nonneg (tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (ha0 k))
        (pow_nonneg hδ0.le m)) ?_
    intro M
    have hswap :
        (∑ m ∈ Finset.range M, (∑' k, (Nat.choose k m : ℝ) * a k) * δ ^ m) =
          ∑' k, ∑ m ∈ Finset.range M, (Nat.choose k m : ℝ) * a k * δ ^ m := by
      simp_rw [← tsum_mul_right]
      exact (Summable.tsum_finsetSum (fun m _ =>
        (summable_choose_mul_of_radius ha0 hδ0 hsum m).mul_right (δ ^ m))).symm
    rw [hswap]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hsum
    · calc (∑ m ∈ Finset.range M, (Nat.choose k m : ℝ) * a k * δ ^ m)
          ≤ ∑ m ∈ Finset.range (max M (k + 1)), (Nat.choose k m : ℝ) * a k * δ ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
              (fun m _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha0 k))
                (pow_nonneg hδ0.le m))
        _ = ∑ m ∈ Finset.range (k + 1), (Nat.choose k m : ℝ) * a k * δ ^ m := by
            symm
            refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hm => ?_
            have hkm : k < m := by simp only [Finset.mem_range, not_lt] at hm; omega
            simp [Nat.choose_eq_zero_of_lt hkm]
        _ = a k * (1 + δ) ^ k := by
            have h := (add_pow δ (1 : ℝ) k).symm
            simp only [one_pow, mul_one] at h
            rw [add_comm 1 δ, ← h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
    · exact summable_sum fun m _ =>
        (summable_choose_mul_of_radius ha0 hδ0 hsum m).mul_right (δ ^ m)
  have hsum_m : Summable (fun m => (∑' k, (Nat.choose k m : ℝ) * a k) * z ^ m) := by
    refine summable_of_abs_le (fun m => ?_) hsum_m_delta
    rw [abs_mul,
      abs_of_nonneg (tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (ha0 k)), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz m)
      (tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (ha0 k))
  refine ⟨hsum_k, hsum_m, ?_⟩
  have hleft : (∑' m, (∑' k, (Nat.choose k m : ℝ) * a k) * z ^ m) = ∑' m, ∑' k, g k m := by
    refine tsum_congr fun m => ?_
    dsimp [g]
    rw [← tsum_mul_right]
  have hright : (∑' k, ∑' m, g k m) = ∑' k, a k * (1 + z) ^ k := by
    refine tsum_congr fun k => ?_
    have hfin : (∑' m, g k m) = ∑ m ∈ Finset.range (k + 1), g k m := by
      refine tsum_eq_sum fun m hm => ?_
      have hkm : k < m := by simp only [Finset.mem_range, not_lt] at hm; omega
      simp [g, Nat.choose_eq_zero_of_lt hkm]
    rw [hfin]
    have h := (add_pow z (1 : ℝ) k).symm
    simp only [one_pow, mul_one] at h
    rw [add_comm 1 z, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by dsimp [g]; ring
  rw [hleft, ← hright]
  exact Summable.tsum_comm hg_prod

private lemma nat_add_one_le_two_pow (m : ℕ) : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    push_cast
    linarith

private lemma hasDerivAt_of_quadratic_remainder {f : ℝ → ℝ} {f' x₀ c C : ℝ}
    (hc0 : 0 < c) (_hC0 : 0 ≤ C)
    (hrem : ∀ h : ℝ, |h| ≤ c → |f (x₀ + h) - f x₀ - h * f'| ≤ C * |h| ^ 2) :
    HasDerivAt f f' x₀ := by
  rw [hasDerivAt_iff_tendsto]
  have hsqueeze : Filter.Tendsto (fun x => C * |x - x₀|) (nhds x₀) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ => C * |x - x₀|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa using hcont.tendsto x₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqueeze ?_ ?_
  · filter_upwards with x
    positivity
  · filter_upwards [Metric.ball_mem_nhds x₀ hc0] with x hx
    rw [mem_ball_iff_norm, Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    by_cases hxx : x = x₀
    · subst hxx; simp
    · have hpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hxx)
      have hbound := hrem (x - x₀) hx.le
      rw [add_sub_cancel] at hbound
      calc |x - x₀|⁻¹ * |f x - f x₀ - (x - x₀) * f'|
          ≤ |x - x₀|⁻¹ * (C * |x - x₀| ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
        _ = C * |x - x₀| := by
            rw [sq]
            field_simp [hpos.ne']

/-- First and second derivative identities at `t = 1` for `t ↦ ∑' k, a k * t ^ k`, recovering
the binomial moments `b 1` and `2 * b 2`. -/
theorem binom_hasDerivAt_of_radius {a : ℕ → ℝ} {δ : ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hδ0 : 0 < δ) (hsum : Summable (fun k => a k * (1 + δ) ^ k)) :
    let b : ℕ → ℝ := fun m => ∑' k, (Nat.choose k m : ℝ) * a k
    HasDerivAt (fun t : ℝ => ∑' k, a k * t ^ k) (b 1) 1 ∧
      HasDerivAt (deriv (fun t : ℝ => ∑' k, a k * t ^ k)) (2 * b 2) 1 := by
  intro b
  have hb0 : ∀ m, 0 ≤ b m := fun m =>
    tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (ha0 k)
  have hsum_b_delta : Summable (fun m => b m * δ ^ m) :=
    (binom_tsum_eq_subst_add_one ha0 hδ0 hsum (by simp [abs_of_pos hδ0])).2.1
  have hsum_b_half : Summable (fun m => ((m + 1 : ℕ) : ℝ) * b (m + 1) * (δ / 2) ^ m) := by
    have hshift : Summable (fun m => b (m + 1) * δ ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_b_delta
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 1)))
        (pow_nonneg (by positivity) m))
      (fun m => ?_) (hshift.mul_left (1 / δ))
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa [Nat.cast_add, Nat.cast_one] using nat_add_one_le_two_pow m
    have hpow : ((m + 1 : ℕ) : ℝ) * (δ / 2) ^ m ≤ δ ^ m := by
      calc ((m + 1 : ℕ) : ℝ) * (δ / 2) ^ m
          ≤ (2 : ℝ) ^ m * (δ / 2) ^ m :=
            mul_le_mul_of_nonneg_right hm2 (pow_nonneg (by positivity) m)
        _ = δ ^ m := by rw [← mul_pow]; field_simp
    calc ((m + 1 : ℕ) : ℝ) * b (m + 1) * (δ / 2) ^ m
        = b (m + 1) * (((m + 1 : ℕ) : ℝ) * (δ / 2) ^ m) := by ring
      _ ≤ b (m + 1) * δ ^ m := mul_le_mul_of_nonneg_left hpow (hb0 (m + 1))
      _ = (1 / δ) * (b (m + 1) * δ ^ (m + 1)) := by rw [pow_succ']; field_simp [hδ0.ne']
  let g : ℝ → ℝ := fun z => ∑' m, b m * z ^ m
  let g' : ℝ → ℝ := fun z => ∑' m, ((m + 1 : ℕ) : ℝ) * b (m + 1) * z ^ m
  have hg'_sum : ∀ z : ℝ, |z| ≤ δ / 2 →
      Summable (fun m => ((m + 1 : ℕ) : ℝ) * b (m + 1) * z ^ m) := by
    intro z hz
    refine summable_of_abs_le (fun m => ?_) hsum_b_half
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (hb0 (m + 1)), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz m)
      (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 1)))
  have hg_deriv : ∀ z : ℝ, |z| ≤ δ / 2 → HasDerivAt g (g' z) z := by
    intro z hz
    have hsum_gz : Summable (fun m => b m * z ^ m) :=
      (binom_tsum_eq_subst_add_one ha0 hδ0 hsum (by linarith)).2.1
    have hsum_gpz : Summable (fun m => ((m + 1 : ℕ) : ℝ) * b (m + 1) * z ^ m) := hg'_sum z hz
    let c := δ / 4
    have hc0 : 0 < c := by positivity
    let C := (∑' m, b m * δ ^ m) / c ^ 2
    have hC0 : 0 ≤ C := div_nonneg
      (tsum_nonneg fun m => mul_nonneg (hb0 m) (pow_nonneg hδ0.le m)) (sq_nonneg c)
    refine hasDerivAt_of_quadratic_remainder hc0 hC0 fun h hh => ?_
    have hzh : |z + h| ≤ δ := by
      calc |z + h| ≤ |z| + |h| := abs_add_le z h
        _ ≤ δ / 2 + δ / 4 := add_le_add hz hh
        _ ≤ δ := by linarith
    have hsum_gzh : Summable (fun m => b m * (z + h) ^ m) :=
      (binom_tsum_eq_subst_add_one ha0 hδ0 hsum hzh).2.1
    have hsum_lin : Summable (fun m : ℕ => h * (((m + 1 : ℕ) : ℝ) * b (m + 1) * z ^ m)) :=
      hsum_gpz.mul_left h
    have hsum0 : Summable (fun m : ℕ => (m : ℝ) * b m * z ^ (m - 1) * h) := by
      rw [← summable_nat_add_iff 1]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsum_lin
    have hshift_lin :
        (∑' m : ℕ, h * (((m + 1 : ℕ) : ℝ) * b (m + 1) * z ^ m)) =
          ∑' m : ℕ, (m : ℝ) * b m * z ^ (m - 1) * h := by
      rw [hsum0.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
      refine tsum_congr fun m => by ring
    have hdiff_eq :
        g (z + h) - g z - h * g' z =
          ∑' m : ℕ, b m * ((z + h) ^ m - z ^ m - (m : ℝ) * z ^ (m - 1) * h) := by
      dsimp [g, g']
      rw [← tsum_mul_left, hshift_lin, ← hsum_gzh.tsum_sub hsum_gz,
        ← (hsum_gzh.sub hsum_gz).tsum_sub hsum0]
      refine tsum_congr fun m => by ring
    rw [hdiff_eq]
    have hterm_bound : ∀ m : ℕ,
        |b m * ((z + h) ^ m - z ^ m - (m : ℝ) * z ^ (m - 1) * h)| ≤
          (|h| / c) ^ 2 * (b m * δ ^ m) := by
      intro m
      rw [abs_mul, abs_of_nonneg (hb0 m)]
      cases m with
      | zero =>
        simp only [pow_zero, sub_self, Nat.cast_zero, zero_tsub, mul_one, zero_mul, abs_zero,
          mul_zero]
        exact mul_nonneg (sq_nonneg _) (hb0 0)
      | succ m =>
        cases m with
        | zero =>
          simp only [zero_add, pow_one, add_sub_cancel_left, Nat.cast_one, tsub_self, pow_zero,
            mul_one, one_mul, sub_self, abs_zero, mul_zero]
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (hb0 1) hδ0.le)
        | succ m =>
          change b (m + 2) * |(z + h) ^ (m + 2) - z ^ (m + 2) -
              ((m + 2 : ℕ) : ℝ) * z ^ (m + 1) * h| ≤
            (|h| / c) ^ 2 * (b (m + 2) * δ ^ (m + 2))
          have hbin : (z + h) ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * z ^ (m + 1) * h =
              ∑ j ∈ Finset.Ico 2 (m + 3),
                (Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j := by
            rw [add_comm z h, add_pow h z (m + 2)]
            have h1 : (∑ j ∈ Finset.range (m + 3),
                h ^ j * z ^ (m + 2 - j) * (Nat.choose (m + 2) j : ℝ)) =
                (∑ j ∈ Finset.Ico 0 (m + 3),
                  (Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j) := by
              rw [Nat.Ico_zero_eq_range]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 3),
              Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 3)]
            simp [Nat.choose_one_right, mul_comm]
          rw [hbin]
          have hhc : |h| / c ≤ 1 := (div_le_one hc0).mpr hh
          have hhc_nonneg : 0 ≤ |h| / c := div_nonneg (abs_nonneg _) hc0.le
          have hsum_le :
              |∑ j ∈ Finset.Ico 2 (m + 3),
                  (Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j| ≤
                (|h| / c) ^ 2 * (|z| + c) ^ (m + 2) := by
            calc |∑ j ∈ Finset.Ico 2 (m + 3),
                    (Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j|
                ≤ ∑ j ∈ Finset.Ico 2 (m + 3),
                    |(Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ Finset.Ico 2 (m + 3),
                    (|h| / c) ^ 2 *
                      ((Nat.choose (m + 2) j : ℝ) * |z| ^ (m + 2 - j) * c ^ j) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
                  have hpow_j : |h| ^ j ≤ (|h| / c) ^ 2 * c ^ j := by
                    have heq : |h| ^ j = (|h| / c) ^ j * c ^ j := by
                      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hc0.ne')]
                    rw [heq]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_of_le_one hhc_nonneg hhc hj2) (pow_nonneg hc0.le j)
                  calc (Nat.choose (m + 2) j : ℝ) * |z| ^ (m + 2 - j) * |h| ^ j
                      ≤ (Nat.choose (m + 2) j : ℝ) * |z| ^ (m + 2 - j) *
                          ((|h| / c) ^ 2 * c ^ j) :=
                        mul_le_mul_of_nonneg_left hpow_j
                          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _))
                    _ = (|h| / c) ^ 2 *
                          ((Nat.choose (m + 2) j : ℝ) * |z| ^ (m + 2 - j) * c ^ j) := by ring
              _ ≤ ∑ j ∈ Finset.range (m + 3),
                    (|h| / c) ^ 2 *
                      ((Nat.choose (m + 2) j : ℝ) * |z| ^ (m + 2 - j) * c ^ j) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
                  intro j hj
                  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
              _ = (|h| / c) ^ 2 * (|z| + c) ^ (m + 2) := by
                  rw [← Finset.mul_sum, add_comm |z| c, add_pow c |z| (m + 2)]
                  congr 1
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hc_eq : c = δ / 4 := rfl
          have hzc : (|z| + c) ^ (m + 2) ≤ δ ^ (m + 2) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (m + 2)
          calc b (m + 2) * |∑ j ∈ Finset.Ico 2 (m + 3),
                  (Nat.choose (m + 2) j : ℝ) * z ^ (m + 2 - j) * h ^ j|
              ≤ b (m + 2) * ((|h| / c) ^ 2 * δ ^ (m + 2)) :=
                mul_le_mul_of_nonneg_left
                  (hsum_le.trans (mul_le_mul_of_nonneg_left hzc (sq_nonneg _))) (hb0 (m + 2))
            _ = (|h| / c) ^ 2 * (b (m + 2) * δ ^ (m + 2)) := by ring
    have hsum_abs : Summable (fun m : ℕ =>
        |b m * ((z + h) ^ m - z ^ m - (m : ℝ) * z ^ (m - 1) * h)|) :=
      Summable.of_nonneg_of_le (fun m => abs_nonneg _) hterm_bound
        (hsum_b_delta.mul_left ((|h| / c) ^ 2))
    calc |∑' m : ℕ, b m * ((z + h) ^ m - z ^ m - (m : ℝ) * z ^ (m - 1) * h)|
        ≤ ∑' m : ℕ, |b m * ((z + h) ^ m - z ^ m - (m : ℝ) * z ^ (m - 1) * h)| :=
          abs_tsum_le_tsum_abs hsum_abs
      _ ≤ ∑' m : ℕ, (|h| / c) ^ 2 * (b m * δ ^ m) :=
          Summable.tsum_le_tsum hterm_bound hsum_abs (hsum_b_delta.mul_left ((|h| / c) ^ 2))
      _ = C * |h| ^ 2 := by
          rw [tsum_mul_left, div_pow]
          dsimp [C]
          ring
  have hg_zero : HasDerivAt g (b 1) 0 := by
    have h := hg_deriv 0 (by simp only [abs_zero]; positivity)
    have hgp0 : g' 0 = b 1 := by
      dsimp [g']
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [hm]
    rwa [hgp0] at h
  have hf_eq : (fun t : ℝ => ∑' k, a k * t ^ k) =ᶠ[nhds 1] (fun t => g (t - 1)) := by
    filter_upwards [Metric.ball_mem_nhds 1 hδ0] with t ht
    rw [mem_ball_iff_norm, Real.norm_eq_abs] at ht
    have h := (binom_tsum_eq_subst_add_one ha0 hδ0 hsum ht.le).2.2
    dsimp [g]
    rw [h]
    simp [add_sub_cancel]
  have hf_one : HasDerivAt (fun t : ℝ => ∑' k, a k * t ^ k) (b 1) 1 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hf_eq
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 1 :=
      (hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)
    have hcomp : HasDerivAt (g ∘ fun t : ℝ => t - 1) (b 1 * 1) 1 :=
      HasDerivAt.comp (1 : ℝ) (by simpa using hg_zero) hsub
    simpa [Function.comp_def] using hcomp
  have hderiv_eq : deriv (fun t : ℝ => ∑' k, a k * t ^ k) =ᶠ[nhds 1] (fun t => g' (t - 1)) := by
    have hball : Metric.ball (1 : ℝ) (δ / 2) ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by positivity)
    filter_upwards [hball] with t ht
    rw [mem_ball_iff_norm, Real.norm_eq_abs] at ht
    have hf_t : (fun s : ℝ => ∑' k, a k * s ^ k) =ᶠ[nhds t] (fun s => g (s - 1)) := by
      have hpos : 0 < δ - |t - 1| := by linarith
      filter_upwards [Metric.ball_mem_nhds t hpos] with s hs
      rw [mem_ball_iff_norm, Real.norm_eq_abs] at hs
      have hsδ : |s - 1| ≤ δ := by
        calc |s - 1| = |(s - t) + (t - 1)| := by ring_nf
          _ ≤ |s - t| + |t - 1| := abs_add_le _ _
          _ ≤ δ := by linarith
      have h := (binom_tsum_eq_subst_add_one ha0 hδ0 hsum hsδ).2.2
      dsimp [g]; rw [h]; simp [add_sub_cancel]
    have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id' t).sub_const (1 : ℝ)
    have hcomp : HasDerivAt (g ∘ fun s : ℝ => s - 1) (g' (t - 1) * 1) t :=
      HasDerivAt.comp t (hg_deriv (t - 1) ht.le) hsub
    have hcomp' : HasDerivAt (fun s : ℝ => g (s - 1)) (g' (t - 1) * 1) t := hcomp
    exact (hcomp'.congr_of_eventuallyEq hf_t).deriv.trans (mul_one _)
  have hgp_zero : HasDerivAt g' (2 * b 2) 0 := by
    have hsum_gp_quarter : Summable (fun m => ((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m) := by
      have hshift2 : Summable (fun m => ((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 2) ^ (m + 2)) := by
        simpa [Nat.add_assoc] using (summable_nat_add_iff 2).mpr hsum_b_half
      refine Summable.of_nonneg_of_le
        (fun m => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 3)))
          (pow_nonneg (by positivity) m))
        (fun m => ?_) (hshift2.mul_left ((δ / 2)⁻¹ ^ 2))
      have hpow_le : (δ / 4) ^ m ≤ (δ / 2) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      have hpos2 : 0 < (δ / 2) ^ 2 := by positivity
      calc ((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m
          ≤ ((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 2) ^ m :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 3)))
        _ = (δ / 2)⁻¹ ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 2) ^ (m + 2)) := by
            rw [inv_pow, pow_add]; field_simp [hpos2.ne']
    let C₂ := ∑' m, ((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m
    have hC₂ : 0 ≤ C₂ := tsum_nonneg fun m =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 3))) (pow_nonneg (by positivity) m)
    refine hasDerivAt_of_quadratic_remainder (by positivity : 0 < δ / 4) hC₂ fun h hh => ?_
    rw [zero_add]
    have hg'0 : g' 0 = b 1 := by
      dsimp [g']
      rw [tsum_eq_single 0] <;> simp +contextual
    have hsum_h : Summable (fun m => ((m + 1 : ℕ) : ℝ) * b (m + 1) * h ^ m) :=
      hg'_sum h (by linarith)
    have hsum_h_shift :
        g' h = b 1 + (2 * b 2) * h +
          ∑' m, ((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2) := by
      dsimp [g']
      rw [hsum_h.tsum_eq_zero_add]
      have hsum1 : Summable (fun m => ((m + 2 : ℕ) : ℝ) * b (m + 2) * h ^ (m + 1)) :=
        (summable_nat_add_iff 1).mpr hsum_h
      rw [hsum1.tsum_eq_zero_add]
      have htsum_eq :
          (∑' x : ℕ, ((x + 1 + 1 + 1 : ℕ) : ℝ) * b (x + 1 + 1 + 1) * h ^ (x + 1 + 1)) =
            ∑' m : ℕ, ((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2) :=
        tsum_congr fun m => by rfl
      rw [htsum_eq]
      norm_num
      ring
    have hdiff2 : g' h - g' 0 - h * (2 * b 2) =
        ∑' m, ((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2) := by
      rw [hsum_h_shift, hg'0]; ring
    rw [hdiff2]
    have hsum_tail_abs :
        Summable (fun m => |((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2)|) := by
      refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_)
        (hsum_gp_quarter.mul_left (|h| ^ 2))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (hb0 (m + 3)), abs_pow, pow_add]
      have hpow_le : |h| ^ m ≤ (δ / 4) ^ m := pow_le_pow_left₀ (abs_nonneg _) hh m
      calc ((m + 3 : ℕ) : ℝ) * b (m + 3) * (|h| ^ m * |h| ^ 2)
          = |h| ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * |h| ^ m) := by ring
        _ ≤ |h| ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 3))))
              (sq_nonneg _)
    calc |∑' m, ((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2)|
        ≤ ∑' m, |((m + 3 : ℕ) : ℝ) * b (m + 3) * h ^ (m + 2)| :=
          abs_tsum_le_tsum_abs hsum_tail_abs
      _ ≤ ∑' m, |h| ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m) := by
          refine Summable.tsum_le_tsum (fun m => ?_) hsum_tail_abs
            (hsum_gp_quarter.mul_left (|h| ^ 2))
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (hb0 (m + 3)), abs_pow, pow_add]
          have hpow_le : |h| ^ m ≤ (δ / 4) ^ m := pow_le_pow_left₀ (abs_nonneg _) hh m
          calc ((m + 3 : ℕ) : ℝ) * b (m + 3) * (|h| ^ m * |h| ^ 2)
              = |h| ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * |h| ^ m) := by ring
            _ ≤ |h| ^ 2 * (((m + 3 : ℕ) : ℝ) * b (m + 3) * (δ / 4) ^ m) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_le
                    (mul_nonneg (Nat.cast_nonneg _) (hb0 (m + 3))))
                  (sq_nonneg _)
      _ = C₂ * |h| ^ 2 := by rw [tsum_mul_left]; ring
  refine ⟨hf_one, HasDerivAt.congr_of_eventuallyEq ?_ hderiv_eq⟩
  have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 1 := (hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)
  have hcomp : HasDerivAt (g' ∘ fun t : ℝ => t - 1) ((2 * b 2) * 1) 1 :=
    HasDerivAt.comp (1 : ℝ) (by simpa using hgp_zero) hsub
  simpa [Function.comp_def] using hcomp

end Papers.arxiv_2412_07667
