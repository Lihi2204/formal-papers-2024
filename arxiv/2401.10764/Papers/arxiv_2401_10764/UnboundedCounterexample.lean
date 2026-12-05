module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10764.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Explicit Unbounded Counterexample (`Remark \ref{R2}`, `arXiv:2401.10764`)

This module formalizes Remark 2 of Backes, Dragičević, and Pituk
(`arXiv:2401.10764`), providing the explicit Daleckii–Krein counterexample (`[Dal, p. 131]`) for
$r = 0$ and $E = \mathbb{R}$ showing that the uniform boundedness hypothesis `\eqref{bc}` in
Theorems 2 and 3 cannot be omitted:

- Explicit $C^1$ positive function `dkV` and sequence `dkAlpha` with `\eqref{vpr1}`
  (`dkV_vpr1`), `\eqref{vpr2}` (`dkV_vpr2`), and `\eqref{vpr3}` (`dkV_vpr3`).
- Scalar linear delay operator `dkL` continuous on $[0, \infty)$ with
  `¬ IsUniformlyBounded dkL`.
- Explicit integrating-factor proof of `isHyersUlamStable_dkL` (and hence `isShadowable_dkL`).
- Proof of `not_hasExponentialDichotomy_dkL` and the bundled theorem
  `remark2_unbounded_counterexample`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2401_10764

section BumpAndWeight

/-- Explicit $C^1$ bump spline $\phi(u) = (1 - u^2)^2$ for $|u| \le 1$ and $0$ otherwise. -/
noncomputable def dkBump (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (1 - u ^ 2) ^ 2 else 0

private lemma dkBump_eq_sq_max (u : ℝ) : dkBump u = (max (1 - u ^ 2) 0) ^ 2 := by
  by_cases hu : |u| ≤ 1
  · have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.mp hu]
    simp [dkBump, hu]
  · have hlt : 1 < |u| := not_le.mp hu
    have h1 : 1 - u ^ 2 ≤ 0 := by nlinarith [sq_abs u]
    simp [dkBump, hu, max_eq_right h1]

lemma dkBump_nonneg (u : ℝ) : 0 ≤ dkBump u := by
  rw [dkBump_eq_sq_max]
  positivity

lemma dkBump_le_one (u : ℝ) : dkBump u ≤ 1 := by
  rw [dkBump]
  split_ifs with hu
  · have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    nlinarith [sq_nonneg u]
  · norm_num

@[simp]
lemma dkBump_zero : dkBump 0 = 1 := by
  norm_num [dkBump]

lemma dkBump_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : dkBump u = 0 := by
  rw [dkBump]
  split_ifs with h
  · have h1 : |u| = 1 := le_antisymm h hu
    have h2 : u ^ 2 = 1 := by nlinarith [sq_abs u]
    simp [h2]
  · rfl

private def sqMax (x : ℝ) : ℝ :=
  (max x 0) ^ 2

private lemma hasDerivAt_sqMax (x : ℝ) : HasDerivAt sqMax (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : sqMax =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp [sqMax, max_eq_right hy.le]
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv
      (by simp [max_eq_right hx.le])
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [sqMax, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
    rw [mem_ball_zero_iff] at hy
    have hmax : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
    have hsq : (max y 0) ^ 2 ≤ |y| * |y| := by
      rw [← sq]
      exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact hsq.trans (mul_le_mul_of_nonneg_right hy.le (abs_nonneg y))
  · have hev : sqMax =ᶠ[𝓝 x] fun y ↦ y ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [sqMax, max_eq_left hy.le]
    exact ((hasDerivAt_pow 2 x).congr_of_eventuallyEq hev).congr_deriv
      (by simp [max_eq_left hx.le])

private lemma hasDerivAt_dkBump (u : ℝ) :
    HasDerivAt dkBump (2 * max (1 - u ^ 2) 0 * (-2 * u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * u) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)
  have h2 : HasDerivAt (sqMax ∘ fun x ↦ 1 - x ^ 2) (2 * max (1 - u ^ 2) 0 * (-2 * u)) u :=
    (hasDerivAt_sqMax (1 - u ^ 2)).comp u h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ dkBump_eq_sq_max x)

theorem contDiff_dkBump : ContDiff ℝ 1 dkBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_dkBump u).differentiableAt, ?_⟩
  have hder : deriv dkBump = fun u ↦ 2 * max (1 - u ^ 2) 0 * (-2 * u) :=
    funext fun u ↦ (hasDerivAt_dkBump u).deriv
  rw [hder]
  fun_prop

/-- Peak height $H_k = (k + 2) e^{2(k + 1)}$ of the $k$-th Daleckii–Krein bump. -/
noncomputable def dkHeight (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) * Real.exp (2 * ((k : ℝ) + 1))

/-- Half-width $\beta_k = \bigl(8 \cdot 2^{k + 1} H_k\bigr)^{-1}$ of the $k$-th bump. -/
noncomputable def dkBeta (k : ℕ) : ℝ :=
  1 / (8 * (2 : ℝ) ^ (k + 1) * dkHeight k)

/-- Shift sequence $\alpha_k = 2 \beta_k$ (indexing $\alpha_{n - 1}$ at $n \ge 1$). -/
noncomputable def dkAlpha (k : ℕ) : ℝ :=
  2 * dkBeta k

/-- Center $c_k = (k + 1) - \alpha_k$ of the $k$-th bump. -/
noncomputable def dkCenter (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) - dkAlpha k

lemma dkHeight_pos (k : ℕ) : 0 < dkHeight k := by
  dsimp [dkHeight]
  positivity

private lemma two_le_dkHeight (k : ℕ) : 2 ≤ dkHeight k := by
  dsimp [dkHeight]
  have hexp : 1 ≤ Real.exp (2 * ((k : ℝ) + 1)) := Real.one_le_exp (by positivity)
  nlinarith

lemma dkBeta_pos (k : ℕ) : 0 < dkBeta k := by
  dsimp [dkBeta]
  have := dkHeight_pos k
  positivity

private lemma dkBeta_le_inv_32 (k : ℕ) : dkBeta k ≤ 1 / 32 := by
  dsimp [dkBeta]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) 2
  have hh : 2 ≤ dkHeight k := two_le_dkHeight k
  have hden : 32 ≤ 8 * (2 : ℝ) ^ (k + 1) * dkHeight k := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

lemma dkAlpha_pos (k : ℕ) : 0 < dkAlpha k := by
  dsimp [dkAlpha]
  exact mul_pos zero_lt_two (dkBeta_pos k)

private lemma dkAlpha_le_inv_16 (k : ℕ) : dkAlpha k ≤ 1 / 16 := by
  dsimp [dkAlpha]
  linarith [dkBeta_le_inv_32 k]

private lemma dkAlpha_le_pow (k : ℕ) : dkAlpha k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold dkAlpha dkBeta
  have hh : 2 ≤ dkHeight k := two_le_dkHeight k
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hpow]
  nlinarith

theorem dkAlpha_tendsto_zero : Tendsto dkAlpha atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (dkAlpha_pos k).le) dkAlpha_le_pow ?_
  have hbase : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)
  exact hbase.comp (tendsto_add_atTop_nat 1)

private lemma two_mul_dkHeight_mul_dkBeta (k : ℕ) :
    2 * dkHeight k * dkBeta k = 1 / (4 * (2 : ℝ) ^ (k + 1)) := by
  dsimp [dkBeta]
  have hh : dkHeight k ≠ 0 := (dkHeight_pos k).ne'
  field_simp
  ring

private noncomputable def dkBumpTerm (k : ℕ) (t : ℝ) : ℝ :=
  dkHeight k * dkBump ((t - dkCenter k) / dkBeta k)

private lemma dkBumpTerm_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dkBumpTerm k t :=
  mul_nonneg (dkHeight_pos k).le (dkBump_nonneg _)

private lemma dkBumpTerm_le_dkHeight (k : ℕ) (t : ℝ) : dkBumpTerm k t ≤ dkHeight k :=
  mul_le_of_le_one_right (dkHeight_pos k).le (dkBump_le_one _)

private lemma dkBumpTerm_eq_zero_of_out (k : ℕ) {t : ℝ}
    (ht : t ≤ dkCenter k - dkBeta k ∨ dkCenter k + dkBeta k ≤ t) : dkBumpTerm k t = 0 := by
  dsimp [dkBumpTerm]
  have hβ : 0 < dkBeta k := dkBeta_pos k
  have habs : dkBeta k ≤ |t - dkCenter k| := by
    rcases ht with h | h
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  have hge : 1 ≤ |(t - dkCenter k) / dkBeta k| := by
    rw [abs_div, abs_of_pos hβ, one_le_div hβ]
    exact habs
  rw [dkBump_eq_zero_of_one_le_abs hge, mul_zero]

private lemma dkHalf_lt_sub_dkBeta (k : ℕ) :
    (k : ℝ) + 1 / 2 < dkCenter k - dkBeta k := by
  dsimp [dkCenter, dkAlpha]
  linarith [dkBeta_le_inv_32 k]

private lemma add_dkBeta_lt_succ (k : ℕ) :
    dkCenter k + dkBeta k < (k : ℝ) + 1 := by
  dsimp [dkCenter, dkAlpha]
  linarith [dkBeta_pos k]

private lemma dkBumpTerm_eq_zero_of_le_nat {k n : ℕ} (hn : n ≤ k) {t : ℝ}
    (ht : t ≤ (n : ℝ)) : dkBumpTerm k t = 0 := by
  refine dkBumpTerm_eq_zero_of_out k (Or.inl ?_)
  have hn_le : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  linarith [dkHalf_lt_sub_dkBeta k]

private lemma dkBumpTerm_at_nat (k n : ℕ) : dkBumpTerm k (n : ℝ) = 0 := by
  by_cases hn : n ≤ k
  · exact dkBumpTerm_eq_zero_of_le_nat hn le_rfl
  · have hk_lt : k + 1 ≤ n := not_le.mp hn
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk_lt
    exact dkBumpTerm_eq_zero_of_out k (Or.inr (le_trans (add_dkBeta_lt_succ k).le hk_le))

private lemma dkBumpTerm_at_center (k : ℕ) : dkBumpTerm k (dkCenter k) = dkHeight k := by
  simp [dkBumpTerm]

/-- Explicit $C^1$ positive function $v(t) = e^{2t} + \sum_{k=0}^\infty H_k \phi((t - c_k)/\beta_k)$
from Daleckii–Krein (`[Dal, p. 131]`). -/
noncomputable def dkV (t : ℝ) : ℝ :=
  Real.exp (2 * t) + ∑' k : ℕ, dkBumpTerm k t

private lemma dkV_eq_sum_of_le {N : ℕ} {t : ℝ} (ht : t ≤ (N : ℝ)) :
    dkV t = Real.exp (2 * t) + ∑ k ∈ Finset.range N, dkBumpTerm k t := by
  dsimp [dkV]
  congr 1
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact dkBumpTerm_eq_zero_of_le_nat hk ht

lemma exp_le_dkV (t : ℝ) : Real.exp (2 * t) ≤ dkV t := by
  unfold dkV
  exact le_add_of_nonneg_right (tsum_nonneg fun k ↦ dkBumpTerm_nonneg k t)

lemma dkV_pos (t : ℝ) : 0 < dkV t :=
  (Real.exp_pos (2 * t)).trans_le (exp_le_dkV t)

lemma dkV_at_nat (n : ℕ) : dkV (n : ℝ) = Real.exp (2 * (n : ℝ)) := by
  rw [dkV_eq_sum_of_le (N := n) le_rfl]
  simp [dkBumpTerm_at_nat]

private lemma dkHeight_lt_dkV_center (k : ℕ) : dkHeight k < dkV (dkCenter k) := by
  have hle : dkCenter k ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [add_dkBeta_lt_succ k, dkBeta_pos k]
  rw [dkV_eq_sum_of_le (N := k + 1) hle]
  have hsingle : dkHeight k ≤ ∑ j ∈ Finset.range (k + 1), dkBumpTerm j (dkCenter k) := by
    rw [← dkBumpTerm_at_center k]
    exact Finset.single_le_sum (fun j _ ↦ dkBumpTerm_nonneg j (dkCenter k))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  linarith [Real.exp_pos (2 * dkCenter k)]

theorem contDiff_dkV : ContDiff ℝ 1 dkV := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt t
  let g : ℝ → ℝ := fun u ↦ Real.exp (2 * u) + ∑ k ∈ Finset.range N, dkBumpTerm k u
  have hg : ContDiff ℝ 1 g := by
    refine (ContDiff.exp (contDiff_const.mul contDiff_id)).add ?_
    refine ContDiff.sum fun k _ ↦ ?_
    refine contDiff_const.mul (contDiff_dkBump.comp ?_)
    exact (contDiff_id.sub contDiff_const).div_const _
  have hev : dkV =ᶠ[𝓝 t] g := by
    filter_upwards [eventually_lt_nhds hN] with u hu
    exact dkV_eq_sum_of_le hu.le
  exact (hg.contDiffAt).congr_of_eventuallyEq hev

private lemma continuous_dkBumpTerm (k : ℕ) : Continuous (dkBumpTerm k) := by
  unfold dkBumpTerm
  exact continuous_const.mul
    (contDiff_dkBump.continuous.comp ((continuous_id.sub continuous_const).div_const _))

private lemma integral_dkBumpTerm_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, dkBumpTerm k s ≤ 1 / (4 * (2 : ℝ) ^ (k + 1)) := by
  have hcont : Continuous (dkBumpTerm k) := continuous_dkBumpTerm k
  let a := dkCenter k - dkBeta k
  let b := dkCenter k + dkBeta k
  have ha_pos : 0 < a := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [dkHalf_lt_sub_dkBeta k]
  have hab : a < b := by
    dsimp [a, b]
    linarith [dkBeta_pos k]
  have hbound : ∫ s in (0 : ℝ)..t, dkBumpTerm k s ≤ 2 * dkHeight k * dkBeta k := by
    by_cases hta : t ≤ a
    · have hz : ∀ s ∈ Set.uIcc (0 : ℝ) t, dkBumpTerm k s = 0 := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact dkBumpTerm_eq_zero_of_out k (Or.inl (hs.2.trans hta))
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (dkHeight_pos k).le) (dkBeta_pos k).le
    · have hat : a < t := not_le.mp hta
      have h0a : ∫ s in (0 : ℝ)..a, dkBumpTerm k s = 0 := by
        have hz : ∀ s ∈ Set.uIcc (0 : ℝ) a, dkBumpTerm k s = 0 := by
          intro s hs
          rw [Set.uIcc_of_le ha_pos.le] at hs
          exact dkBumpTerm_eq_zero_of_out k (Or.inl hs.2)
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a t), h0a, zero_add]
      by_cases htb : t ≤ b
      · have hle : ∫ s in a..t, dkBumpTerm k s ≤ ∫ _ in a..t, dkHeight k := by
          refine intervalIntegral.integral_mono_on hat.le
            (hcont.intervalIntegrable a t) intervalIntegrable_const ?_
          intro s _
          exact dkBumpTerm_le_dkHeight k s
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        have hba : t - a ≤ 2 * dkBeta k := by
          dsimp [a, b] at htb ⊢
          linarith
        have hmul : (t - a) * dkHeight k ≤ (2 * dkBeta k) * dkHeight k :=
          mul_le_mul_of_nonneg_right hba (dkHeight_pos k).le
        linarith
      · have hbt : b < t := not_le.mp htb
        have hbt0 : ∫ s in b..t, dkBumpTerm k s = 0 := by
          have hz : ∀ s ∈ Set.uIcc b t, dkBumpTerm k s = 0 := by
            intro s hs
            rw [Set.uIcc_of_le hbt.le] at hs
            exact dkBumpTerm_eq_zero_of_out k (Or.inr hs.1)
          rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b t), hbt0, add_zero]
        have hle : ∫ s in a..b, dkBumpTerm k s ≤ ∫ _ in a..b, dkHeight k := by
          refine intervalIntegral.integral_mono_on hab.le
            (hcont.intervalIntegrable a b) intervalIntegrable_const ?_
          intro s _
          exact dkBumpTerm_le_dkHeight k s
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        have hba : b - a = 2 * dkBeta k := by
          dsimp [a, b]
          ring
        rw [hba] at hle
        linarith
  exact hbound.trans_eq (two_mul_dkHeight_mul_dkBeta k)

private lemma intervalIntegrable_sum_range (N : ℕ) (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ k < N, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range N, f k s) volume a b := by
  induction N with
  | zero => simp [intervalIntegrable_const]
  | succ m ih =>
      have hfun : (fun s ↦ ∑ k ∈ Finset.range (m + 1), f k s) =
          fun s ↦ (∑ k ∈ Finset.range m, f k s) + f m s := by
        ext s
        exact Finset.sum_range_succ (fun k ↦ f k s) m
      rw [hfun]
      exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

private lemma intervalIntegral_sum_range (N : ℕ) (f : ℕ → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ k < N, IntervalIntegrable (f k) volume a b) :
    ∫ s in a..b, (∑ k ∈ Finset.range N, f k s) = ∑ k ∈ Finset.range N, ∫ s in a..b, f k s := by
  induction N with
  | zero => simp
  | succ m ih =>
      have hfm : ∀ k < m, IntervalIntegrable (f k) volume a b :=
        fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
      have hint_sum : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range m, f k s) volume a b :=
        intervalIntegrable_sum_range m f a b hfm
      have hint_last : IntervalIntegrable (f m) volume a b := hf m (Nat.lt_succ_self m)
      have hfun : (fun s ↦ ∑ k ∈ Finset.range (m + 1), f k s) =
          fun s ↦ (∑ k ∈ Finset.range m, f k s) + f m s := by
        ext s
        exact Finset.sum_range_succ (fun k ↦ f k s) m
      rw [hfun, intervalIntegral.integral_add hint_sum hint_last, ih hfm, Finset.sum_range_succ]

private lemma sum_half_pow_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have heq : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  rw [heq N]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Property `\eqref{vpr1}`: $\int_0^t v(s)\,ds \le v(t)$ for all $t \ge 0$. -/
theorem dkV_vpr1 {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, dkV s ≤ dkV t := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have heq : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      dkV s = Real.exp (2 * s) + ∑ k ∈ Finset.range N, dkBumpTerm k s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact dkV_eq_sum_of_le (hs.2.trans hN)
  have hexp_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (2 * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  have hbump_int : ∀ k < N, IntervalIntegrable (dkBumpTerm k) volume 0 t :=
    fun k _ ↦ (continuous_dkBumpTerm k).intervalIntegrable 0 t
  have hsum_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range N, dkBumpTerm k s) volume 0 t :=
    intervalIntegrable_sum_range N dkBumpTerm 0 t hbump_int
  have hsum_eval : ∫ s in (0 : ℝ)..t, (∑ k ∈ Finset.range N, dkBumpTerm k s) =
      ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..t, dkBumpTerm k s :=
    intervalIntegral_sum_range N dkBumpTerm 0 t hbump_int
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hexp_int hsum_int,
    hsum_eval]
  have hexp_eval : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) = (Real.exp (2 * t) - 1) / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u) / 2) (Real.exp (2 * s)) s := by
      intro s _
      have h := ((hasDerivAt_id s).const_mul (2 : ℝ)).exp.div_const (2 : ℝ)
      simpa using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hexp_int]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hsum_bound : ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..t, dkBumpTerm k s ≤ 1 / 4 := by
    have h1 : ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..t, dkBumpTerm k s ≤
        ∑ k ∈ Finset.range N, 1 / (4 * (2 : ℝ) ^ (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ integral_dkBumpTerm_le k ht
    have h2 : ∑ k ∈ Finset.range N, 1 / (4 * (2 : ℝ) ^ (k + 1)) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div_pow]
      ring
    nlinarith [sum_half_pow_le_one N]
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  have hV : Real.exp (2 * t) ≤ dkV t := exp_le_dkV t
  linarith

/-- Property `\eqref{vpr2}`: $v(t) \to \infty$ as $t \to \infty$. -/
theorem dkV_vpr2 : Tendsto dkV atTop atTop := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  exact tendsto_atTop_mono exp_le_dkV hexp

/-- Property `\eqref{vpr3}`: $v(n - \alpha_{n - 1}) / v(n) > n$ for all $n \ge 1$. -/
theorem dkV_vpr3 {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) < dkV ((n : ℝ) - dkAlpha (n - 1)) / dkV (n : ℝ) := by
  have hcenter : (n : ℝ) - dkAlpha (n - 1) = dkCenter (n - 1) := by
    dsimp [dkCenter]
    have hm : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    rw [hm]
  have hheight : dkHeight (n - 1) = ((n : ℝ) + 1) * Real.exp (2 * (n : ℝ)) := by
    dsimp [dkHeight]
    have hm : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      exact_mod_cast this
    have hm2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by linarith
    rw [hm, hm2]
  have hexp : 0 < Real.exp (2 * (n : ℝ)) := Real.exp_pos (2 * (n : ℝ))
  have hnum : (n : ℝ) * Real.exp (2 * (n : ℝ)) < dkV ((n : ℝ) - dkAlpha (n - 1)) := by
    rw [hcenter]
    have hlt := dkHeight_lt_dkV_center (n - 1)
    rw [hheight] at hlt
    nlinarith
  rw [dkV_at_nat n, lt_div_iff₀ hexp]
  exact hnum

end BumpAndWeight

section CounterexampleOperator

/-- Continuous evaluation functional $\phi \mapsto \phi(0)$ on $C([-0, 0], \mathbb{R})$. -/
noncomputable def dkEvalZero : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) →L[ℝ] ℝ where
  toFun φ := φ ⟨0, by simp, le_rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const (⟨0, by simp, le_rfl⟩ : Set.Icc (-(0 : ℝ)) (0 : ℝ))

@[simp]
lemma dkEvalZero_apply (φ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ)) :
    dkEvalZero φ = φ ⟨0, by simp, le_rfl⟩ := by
  unfold dkEvalZero
  rfl

/-- Scalar coefficient $a(t) = -v'(t) / v(t)$ of the Daleckii–Krein counterexample. -/
noncomputable def dkCoeff (t : ℝ) : ℝ :=
  -deriv dkV t / dkV t

/-- Linear delay operator $L(t)\phi = a(t)\phi(0)$ on $C([-0, 0], \mathbb{R})$. -/
noncomputable def dkL (t : ℝ) : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) →L[ℝ] ℝ :=
  dkCoeff t • dkEvalZero

@[simp]
lemma dkL_apply (t : ℝ) (φ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ)) :
    dkL t φ = dkCoeff t * φ ⟨0, by simp, le_rfl⟩ := by
  unfold dkL
  simp

private lemma continuous_dkCoeff : Continuous dkCoeff := by
  have hder : Continuous (deriv dkV) := (contDiff_one_iff_deriv.mp contDiff_dkV).2
  exact hder.neg.div contDiff_dkV.continuous fun t ↦ (dkV_pos t).ne'

lemma continuous_dkL : Continuous dkL :=
  continuous_dkCoeff.smul continuous_const

theorem continuousOn_dkL : ContinuousOn dkL (Set.Ici 0) :=
  continuous_dkL.continuousOn

private lemma Icc_neg_zero_eq_zero (θ : Set.Icc (-(0 : ℝ)) (0 : ℝ)) :
    θ = ⟨0, by simp, le_rfl⟩ :=
  Subtype.ext (le_antisymm θ.2.2 (by linarith [θ.2.1]))

private lemma isHomDelaySolOn_dkV_ratio (s : ℝ) (φ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ)) :
    ODE.IsHomDelaySolOn 0 dkL s (fun t ↦ (dkV s / dkV t) * φ ⟨0, by simp, le_rfl⟩) ∧
      ODE.historySlice 0 (fun t ↦ (dkV s / dkV t) * φ ⟨0, by simp, le_rfl⟩) s = φ := by
  let x : ℝ → ℝ := fun t ↦ (dkV s / dkV t) * φ ⟨0, by simp, le_rfl⟩
  have hx_cont : Continuous x :=
    (continuous_const.div contDiff_dkV.continuous fun t ↦ (dkV_pos t).ne').mul continuous_const
  have hinit : ODE.historySlice 0 x s = φ := by
    ext θ
    rw [ODE.historySlice_apply hx_cont.continuousOn, Icc_neg_zero_eq_zero θ]
    simp [x, (dkV_pos s).ne']
  refine ⟨⟨hx_cont.continuousOn, fun t _ ↦ ?_⟩, hinit⟩
  have hdV : HasDerivAt dkV (deriv dkV t) t :=
    ((contDiff_one_iff_deriv.mp contDiff_dkV).1 t).hasDerivAt
  have hdinv : HasDerivAt (fun u ↦ (dkV u)⁻¹) (-deriv dkV t / dkV t ^ 2) t :=
    hdV.inv (dkV_pos t).ne'
  have hdx : HasDerivAt x ((dkV s * φ ⟨0, by simp, le_rfl⟩) * (-deriv dkV t / dkV t ^ 2)) t := by
    have hmul : x = fun u ↦ (dkV s * φ ⟨0, by simp, le_rfl⟩) * (dkV u)⁻¹ := by
      ext u
      dsimp [x]
      ring
    rw [hmul]
    exact hdinv.const_mul _
  have hrhs : dkL t (ODE.historySlice 0 x t) + (0 : ℝ → ℝ) t =
      (dkV s * φ ⟨0, by simp, le_rfl⟩) * (-deriv dkV t / dkV t ^ 2) := by
    rw [dkL_apply, ODE.historySlice_apply hx_cont.continuousOn, Pi.zero_apply, add_zero]
    dsimp only [x]
    rw [dkCoeff]
    have hVt : dkV t ≠ 0 := (dkV_pos t).ne'
    simp only [add_zero]
    field_simp
  rw [hrhs]
  exact hdx.hasDerivWithinAt

/-- Solution representation `\eqref{solrep}`: $x(t) = \frac{v(s)}{v(t)} x(s)$ for $t \ge s$. -/
theorem homDelaySol_dkL_eq {s : ℝ} (φ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ))
    {t : ℝ} (ht : s ≤ t) :
    ODE.homDelaySol 0 dkL s φ t = (dkV s / dkV t) * φ ⟨0, by simp, le_rfl⟩ := by
  have hspec := isHomDelaySolOn_dkV_ratio s φ
  have hhom := ODE.homDelaySol_spec (s := s) le_rfl continuous_dkL.continuousOn φ
  have heq := ODE.eqOn_of_isNonhomDelaySolOn le_rfl continuous_dkL.continuousOn
    (ODE.isHomDelaySolOn_iff.mp hhom.1) (ODE.isHomDelaySolOn_iff.mp hspec.1)
    (hhom.2.trans hspec.2.symm)
  exact heq (Set.mem_Ici.mpr (by linarith))

private lemma delayEvolOp_dkL_apply {s t : ℝ} (hst : s ≤ t)
    (φ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ)) (θ : Set.Icc (-(0 : ℝ)) (0 : ℝ)) :
    ODE.delayEvolOp 0 dkL t s φ θ = (dkV s / dkV t) * φ ⟨0, by simp, le_rfl⟩ := by
  rw [ODE.delayEvolOp_apply le_rfl hst continuous_dkL.continuousOn]
  have hcont : ContinuousOn (ODE.homDelaySol 0 dkL s φ) (Set.Icc (t - 0) t) :=
    (ODE.homDelaySol_spec le_rfl continuous_dkL.continuousOn φ).1.1.mono
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith)))
  rw [ODE.historySlice_apply hcont, Icc_neg_zero_eq_zero θ]
  simp only [add_zero]
  exact homDelaySol_dkL_eq φ hst

/-- Evolution-operator norm identity `\eqref{normeq}`: $\|T(t, s)\| = v(s) / v(t)$ for
$t \ge s$. -/
theorem norm_delayEvolOp_dkL {s t : ℝ} (hst : s ≤ t) :
    ‖ODE.delayEvolOp 0 dkL t s‖ = dkV s / dkV t := by
  have hratio_pos : 0 < dkV s / dkV t := div_pos (dkV_pos s) (dkV_pos t)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hratio_pos.le fun φ ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hratio_pos.le (norm_nonneg φ))]
    intro θ
    rw [delayEvolOp_dkL_apply hst φ θ, Real.norm_eq_abs, abs_mul, abs_of_pos hratio_pos]
    have hφ : |φ ⟨0, by simp, le_rfl⟩| ≤ ‖φ‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ ⟨0, by simp, le_rfl⟩
    exact mul_le_mul_of_nonneg_left hφ hratio_pos.le
  · let φ₁ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) := ContinuousMap.const _ 1
    have hφ₁_norm : ‖φ₁‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro _
      simp [φ₁]
    have hval : dkV s / dkV t ≤ ‖ODE.delayEvolOp 0 dkL t s φ₁‖ := by
      have h1 : ‖(ODE.delayEvolOp 0 dkL t s φ₁) ⟨0, by simp, le_rfl⟩‖ ≤
          ‖ODE.delayEvolOp 0 dkL t s φ₁‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      rw [delayEvolOp_dkL_apply hst φ₁ ⟨0, by simp, le_rfl⟩] at h1
      change ‖dkV s / dkV t * (1 : ℝ)‖ ≤ ‖ODE.delayEvolOp 0 dkL t s φ₁‖ at h1
      rwa [mul_one, Real.norm_eq_abs, abs_of_pos hratio_pos] at h1
    exact hval.trans ((ODE.delayEvolOp 0 dkL t s).le_opNorm φ₁ |>.trans
      (mul_le_of_le_one_right (norm_nonneg _) hφ₁_norm))

end CounterexampleOperator

section MainCounterexampleProofs

/-- Explicit integrating-factor proof of Hyers–Ulam stability (`Definition \ref{hus}`) for
`dkL` with constant $\kappa = 1$. -/
theorem isHyersUlamStable_dkL : IsHyersUlamStable 0 dkL := by
  rw [isHyersUlamStable_iff]
  refine ⟨1, zero_lt_one, fun y δ hδ hy_cont hy_c1 hy_bdd ↦ ?_⟩
  let φ₀ : C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) := ContinuousMap.const _ (y 0)
  let x : ℝ → ℝ := fun t ↦ (dkV 0 / dkV t) * φ₀ ⟨0, by simp, le_rfl⟩
  have hx_sol : ODE.IsHomDelaySolOn 0 dkL 0 x := (isHomDelaySolOn_dkV_ratio 0 φ₀).1
  refine ⟨x, hx_sol, fun t ht ↦ ?_⟩
  have hy_ici : ContinuousOn y (Set.Ici 0) := by simpa only [neg_zero] using hy_cont
  have hx_cont : Continuous x :=
    (continuous_const.div contDiff_dkV.continuous fun u ↦ (dkV_pos u).ne').mul continuous_const
  obtain ⟨hy_diff, hy_dcont⟩ := continuousOn_derivWithin_Ici_of_contDiffOn hy_c1
  let w : ℝ → ℝ := fun s ↦ dkV s * y s
  let z : ℝ → ℝ := fun s ↦ derivWithin y (Set.Ici 0) s - dkCoeff s * y s
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    contDiff_dkV.continuous.continuousOn.mul (hy_ici.mono Set.Icc_subset_Ici_self)
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    hy_dcont.sub (continuous_dkCoeff.continuousOn.mul hy_ici)
  have hwz_int : IntervalIntegrable (fun s ↦ dkV s * z s) volume 0 t := by
    have hcont_wz : ContinuousOn (fun s ↦ dkV s * z s) (Set.Icc 0 t) :=
      contDiff_dkV.continuous.continuousOn.mul (hz_cont.mono Set.Icc_subset_Ici_self)
    exact (Set.uIcc_of_le ht ▸ hcont_wz).intervalIntegrable
  have hw_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w (dkV s * z s) s := by
    intro s hs
    have hs_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 s :=
      mem_nhds_iff.mpr ⟨Set.Ioi 0, Set.Ioi_subset_Ici_self, isOpen_Ioi, hs.1⟩
    have hy_at : DifferentiableAt ℝ y s :=
      (hy_diff s (Set.Ioi_subset_Ici_self hs.1)).differentiableAt hs_nhds
    have hder_eq : derivWithin y (Set.Ici 0) s = deriv y s :=
      hy_at.derivWithin (uniqueDiffOn_Ici 0 s (Set.Ioi_subset_Ici_self hs.1))
    have hdV : HasDerivAt dkV (deriv dkV s) s :=
      ((contDiff_one_iff_deriv.mp contDiff_dkV).1 s).hasDerivAt
    have hdw : HasDerivAt w (deriv dkV s * y s + dkV s * deriv y s) s :=
      hdV.mul hy_at.hasDerivAt
    have hmul : deriv dkV s * y s + dkV s * deriv y s = dkV s * z s := by
      dsimp only [z]
      rw [dkCoeff, hder_eq]
      have hVs : dkV s ≠ 0 := (dkV_pos s).ne'
      field_simp
      ring
    exact hdw.congr_deriv hmul
  have hint_eq : ∫ s in (0 : ℝ)..t, dkV s * z s = dkV t * y t - dkV 0 * y 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hw_cont hw_deriv hwz_int
    simpa [w] using h
  have hdiff_eq : dkV t * (y t - x t) = ∫ s in (0 : ℝ)..t, dkV s * z s := by
    rw [hint_eq]
    have hx_val : x t = (dkV 0 / dkV t) * y 0 := rfl
    rw [hx_val]
    have hVt : dkV t ≠ 0 := (dkV_pos t).ne'
    field_simp
  have hz_bdd : ∀ s ∈ Set.Icc 0 t, |z s| ≤ δ := by
    intro s hs
    have hslice : ODE.historySlice 0 y s ⟨0, by simp, le_rfl⟩ = y s := by
      rw [ODE.historySlice_apply_of_continuousOn_Ici hy_ici (by linarith [hs.1])]
      simp
    have hzs : z s = derivWithin y (Set.Ici 0) s - dkL s (ODE.historySlice 0 y s) := by
      dsimp only [z]
      rw [dkL_apply, hslice]
    rw [hzs, ← Real.norm_eq_abs]
    exact hy_bdd s hs.1
  have hnorm_bound : dkV t * |y t - x t| ≤ δ * dkV t := by
    have h1 : dkV t * |y t - x t| = ‖∫ s in (0 : ℝ)..t, dkV s * z s‖ := by
      rw [← hdiff_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (dkV_pos t)]
    have h2 : ‖∫ s in (0 : ℝ)..t, dkV s * z s‖ ≤ ∫ s in (0 : ℝ)..t, ‖dkV s * z s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    have h3 : ∫ s in (0 : ℝ)..t, ‖dkV s * z s‖ ≤ ∫ s in (0 : ℝ)..t, δ * dkV s := by
      have hint_norm : IntervalIntegrable (fun s ↦ ‖dkV s * z s‖) volume 0 t := hwz_int.norm
      have hint_rhs : IntervalIntegrable (fun s ↦ δ * dkV s) volume 0 t :=
        (continuous_const.mul contDiff_dkV.continuous).intervalIntegrable 0 t
      refine intervalIntegral.integral_mono_on ht hint_norm hint_rhs fun s hs ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dkV_pos s), mul_comm]
      exact mul_le_mul_of_nonneg_right (hz_bdd s hs) (dkV_pos s).le
    have h4 : ∫ s in (0 : ℝ)..t, δ * dkV s = δ * ∫ s in (0 : ℝ)..t, dkV s :=
      intervalIntegral.integral_const_mul δ dkV
    have h5 : δ * ∫ s in (0 : ℝ)..t, dkV s ≤ δ * dkV t :=
      mul_le_mul_of_nonneg_left (dkV_vpr1 ht) hδ.le
    exact h1.trans_le (h2.trans (h3.trans (h4.trans_le h5)))
  have hxy : |x t - y t| ≤ 1 * δ := by
    rw [one_mul, abs_sub_comm]
    nlinarith [dkV_pos t]
  rw [ContinuousMap.norm_le _ (mul_nonneg zero_le_one hδ.le)]
  intro θ
  have hslice_x : ODE.historySlice 0 x t θ = x t := by
    rw [ODE.historySlice_apply (hx_cont.continuousOn.mono Set.Icc_subset_Ici_self),
      Icc_neg_zero_eq_zero θ]
    simp
  have hslice_y : ODE.historySlice 0 y t θ = y t := by
    rw [ODE.historySlice_apply_of_continuousOn_Ici hy_ici (by linarith),
      Icc_neg_zero_eq_zero θ]
    simp
  rw [ContinuousMap.sub_apply, hslice_x, hslice_y, Real.norm_eq_abs]
  exact hxy

/-- The Daleckii–Krein equation for `dkL` is shadowable (`Definition \ref{shadow}`). -/
theorem isShadowable_dkL : IsShadowable 0 dkL :=
  isHyersUlamStable_dkL.isShadowable

/-- The Daleckii–Krein equation for `dkL` has no exponential dichotomy
(`Definition \ref{ed}`). -/
theorem not_hasExponentialDichotomy_dkL : ¬ HasExponentialDichotomy 0 dkL := by
  intro hED
  obtain ⟨P, D, lam, hD, hlam, hidem, hcomm, hker, hfwd, hbwd⟩ :=
    hasExponentialDichotomy_iff_projections.mp hED
  let T := ODE.delayEvolOp 0 dkL
  let idC := ContinuousLinearMap.id ℝ (C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ))
  have hP_id : ∀ s ≥ 0, P s = idC := by
    intro s hs
    ext1 φ
    rw [ContinuousLinearMap.id_apply]
    symm
    rw [← sub_eq_zero]
    by_contra hne
    let ψ := (idC - P s) φ
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
    have hPs_idem : P s (P s φ) = P s φ := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem s hs).eq φ
    have hPs_ψ : P s ψ = 0 := by
      dsimp only [ψ, idC]
      rw [sub_apply, ContinuousLinearMap.id_apply, map_sub, hPs_idem, sub_self]
    have hψ_ker : ψ ∈ LinearMap.ker (P s :
        C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) →ₗ[ℝ] C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ)) :=
      LinearMap.mem_ker.mpr hPs_ψ
    have hbounded : ∀ t ≥ s, dkV t ≤ D * dkV s := by
      intro t hst
      have ht : 0 ≤ t := hs.trans hst
      have hback : Dynamics.contEvolBack T P s t (T t s ψ) = ψ :=
        Dynamics.contEvolBack_apply_evol_of_mem_ker (hidem t ht) (hker t ht s hs hst) hψ_ker
      have hPt_Tψ : P t (T t s ψ) = 0 := by
        have hc := DFunLike.congr_fun (hcomm t ht s hs hst) ψ
        dsimp [T] at hc ⊢
        rw [← hc, hPs_ψ, map_zero]
      have hid_sub : (idC - P t) (T t s ψ) = T t s ψ := by
        dsimp only [idC]
        rw [sub_apply, ContinuousLinearMap.id_apply, hPt_Tψ, sub_zero]
      have hnorm1 : ‖ψ‖ ≤ D * Real.exp (-lam * (t - s)) * ((dkV s / dkV t) * ‖ψ‖) := by
        calc ‖ψ‖
            = ‖((Dynamics.contEvolBack T P s t).comp (idC - P t)) (T t s ψ)‖ := by
                  rw [ContinuousLinearMap.comp_apply, hid_sub, hback]
          _ ≤ ‖(Dynamics.contEvolBack T P s t).comp (idC - P t)‖ * ‖T t s ψ‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (D * Real.exp (-lam * (t - s))) * (‖T t s‖ * ‖ψ‖) :=
              mul_le_mul (hbwd s hs t ht hst) ((T t s).le_opNorm ψ) (norm_nonneg _)
                (mul_nonneg hD.le (Real.exp_pos _).le)
          _ = D * Real.exp (-lam * (t - s)) * ((dkV s / dkV t) * ‖ψ‖) := by
              rw [norm_delayEvolOp_dkL hst]
      have hexp_le : Real.exp (-lam * (t - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
          (sub_nonneg.mpr hst))
      have hnorm2 : ‖ψ‖ ≤ D * (dkV s / dkV t) * ‖ψ‖ := by
        have hpos : 0 ≤ dkV s / dkV t * ‖ψ‖ :=
          mul_nonneg (div_pos (dkV_pos s) (dkV_pos t)).le (norm_nonneg _)
        have hmul : D * Real.exp (-lam * (t - s)) * ((dkV s / dkV t) * ‖ψ‖) ≤
            D * 1 * ((dkV s / dkV t) * ‖ψ‖) := by
          gcongr
        nlinarith
      have h1_le : 1 ≤ D * (dkV s / dkV t) := by
        nlinarith [hψ_pos]
      have hVt : 0 < dkV t := dkV_pos t
      rw [mul_div_assoc', le_div_iff₀ hVt] at h1_le
      linarith
    have hev : ∀ᶠ t in atTop, D * dkV s + 1 ≤ dkV t ∧ s ≤ t :=
      (dkV_vpr2.eventually_ge_atTop (D * dkV s + 1)).and (eventually_ge_atTop s)
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    linarith [hbounded t ht2]
  let n : ℕ := Nat.ceil D + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hDn : D < (n : ℝ) := by
    have : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
    push_cast [n]
    linarith
  let s : ℝ := (n : ℝ) - dkAlpha (n - 1)
  have hs0 : 0 ≤ s := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith [dkAlpha_le_inv_16 (n - 1)]
  have hsn : s ≤ (n : ℝ) := by
    dsimp [s]
    linarith [dkAlpha_pos (n - 1)]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbound := hfwd (n : ℝ) hn0 s hs0 hsn
  rw [hP_id s hs0, ContinuousLinearMap.comp_id, norm_delayEvolOp_dkL hsn] at hbound
  have hexp_le : Real.exp (-lam * ((n : ℝ) - s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (sub_nonneg.mpr hsn))
  have hle_D : dkV s / dkV (n : ℝ) ≤ D := hbound.trans (by nlinarith)
  linarith [dkV_vpr3 hn1]

/-- The Daleckii–Krein coefficient operator `dkL` is not uniformly bounded (`\eqref{bc}`). -/
theorem not_isUniformlyBounded_dkL : ¬ IsUniformlyBounded dkL := by
  intro hUb
  obtain ⟨M, hM, hLM⟩ := hUb.exists_nonneg
  let n : ℕ := Nat.ceil (Real.exp M) + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hMn : Real.exp M < (n : ℝ) := by
    have : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    push_cast [n]
    linarith
  let s : ℝ := (n : ℝ) - dkAlpha (n - 1)
  have hs0 : 0 ≤ s := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith [dkAlpha_le_inv_16 (n - 1)]
  have hsn : s ≤ (n : ℝ) := by
    dsimp [s]
    linarith [dkAlpha_pos (n - 1)]
  have hgron : ‖ODE.delayEvolOp 0 dkL (n : ℝ) s‖ ≤ Real.exp (M * ((n : ℝ) - s)) :=
    ODE.norm_delayEvolOp_le_exp le_rfl hsn (continuousOn_dkL.mono (Set.Ici_subset_Ici.mpr hs0))
      hM fun τ hτ ↦ hLM τ (hs0.trans hτ.1)
  have hsub_le : (n : ℝ) - s ≤ 1 := by
    dsimp [s]
    linarith [dkAlpha_le_inv_16 (n - 1)]
  have hexp_le : Real.exp (M * ((n : ℝ) - s)) ≤ Real.exp M :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [norm_delayEvolOp_dkL hsn] at hgron
  linarith [dkV_vpr3 hn1]

/-- **Remark 2**: there exists a continuous linear operator family
$L : [0, \infty) \to \mathcal{L}(C([-0, 0], \mathbb{R}), \mathbb{R})$ that is not uniformly
bounded, yet $x'(t) = L(t) x_t$ is Hyers–Ulam stable and shadowable without admitting an
exponential dichotomy. -/
theorem remark2_unbounded_counterexample :
    ∃ (L : ℝ → C(Set.Icc (-(0 : ℝ)) (0 : ℝ), ℝ) →L[ℝ] ℝ),
      ContinuousOn L (Set.Ici 0) ∧
      ¬ IsUniformlyBounded L ∧
      IsHyersUlamStable 0 L ∧
      IsShadowable 0 L ∧
      ¬ HasExponentialDichotomy 0 L :=
  ⟨dkL, continuousOn_dkL, not_isUniformlyBounded_dkL, isHyersUlamStable_dkL, isShadowable_dkL,
    not_hasExponentialDichotomy_dkL⟩

end MainCounterexampleProofs

end Papers.arxiv_2401_10764

end
