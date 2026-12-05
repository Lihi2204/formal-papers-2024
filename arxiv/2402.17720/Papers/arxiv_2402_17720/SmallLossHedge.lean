module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.TimeVaryingHedge
public import Papers.arxiv_2402_17720.SmallLoss

import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2402_17720.EpochAlternation
import all Papers.arxiv_2402_17720.SmallLoss

/-!
# Time-Varying Hedge Instantiation of Small-Loss SMART

This module formalizes the time-varying Hedge expert-advice instantiation of the doubling
small-loss SMART meta-algorithms and a compiling counterexample to the printed asymptotic
remainder term in Siddhartha Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART approach
to instance-optimal online learning* (`arXiv:2402.17720v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.timeVaryingHedgePolicy`,
  `Papers.arxiv_2402_17720.isAnytimePolicy_timeVaryingHedgePolicy`,
  `Papers.arxiv_2402_17720.onlineRegret_timeVaryingHedgePolicy_le`: anytime causal simplex
  policy wrapping `ProbabilityTheory.timeVaryingHedgeForecaster` and its first-order small-loss
  regret guarantee.
- `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_timeVaryingHedge_le`,
  `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_timeVaryingHedge_le`: repaired
  small-loss instance-optimality bounds for doubling SMART instantiated with
  `timeVaryingHedgePolicy`.
- `Papers.arxiv_2402_17720.counterexample_cor1_printed_bigO`: refutation of the printed
  $O(\log L^* \log m)$ additive remainder for both doubling SMART policies with
  `timeVaryingHedgePolicy` for every $\kappa \ge 0$.

## Source correspondence (`arXiv:2402.17720v1`)

- `introduction_arxiv.tex` & `appendix_arxiv.tex`:
  `Papers.arxiv_2402_17720.timeVaryingHedgePolicy`,
  `Papers.arxiv_2402_17720.onlineRegret_timeVaryingHedgePolicy_le`,
  `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_timeVaryingHedge_le`,
  `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_timeVaryingHedge_le`,
  `Papers.arxiv_2402_17720.counterexample_cor1_printed_bigO`.

## Formalization Notes

- `introduction_arxiv.tex`: the printed corollary writes
  the additive remainder as $O(\log L^* \log m)$, which vanishes at $L^* = 1$
  (`counterexample_cor1_printed_bigO`); the repaired bound has additive remainder
  $21 \log_2(1 + L^* / \log m) \log m + 68 \log m + 2$.
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators
open Convexity Finset ProbabilityTheory

/-! ### Instantiation on Time-Varying Hedge -/

section TimeVaryingHedgeInstantiation

/-- Anytime causal simplex policy wrapping `ProbabilityTheory.timeVaryingHedgeForecaster` with
uniform initial weights via `pmfToStdSimplex`. -/
noncomputable def timeVaryingHedgePolicy (E : Type*) [Fintype E] [Nonempty E] (k : ℕ) :
    Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E :=
  fun t ℓ ↦ pmfToStdSimplex (timeVaryingHedgeForecaster (uniformPMF E)
    (fun s e ↦ if hs : s < k then ℓ ⟨s, hs⟩ (StdSimplex.single e) else 0) t.1)

/-- `timeVaryingHedgePolicy E` is an anytime causal policy. -/
theorem isAnytimePolicy_timeVaryingHedgePolicy (E : Type*) [Fintype E] [Nonempty E] :
    IsAnytimePolicy (timeVaryingHedgePolicy E) := by
  intro k₁ k₂ t h₁ h₂ ℓ₁ ℓ₂ h
  dsimp [timeVaryingHedgePolicy]
  congr 1
  refine timeVaryingHedgeForecaster_congr _ fun s hs ↦ ?_
  have hs1 : s < k₁ := hs.trans h₁
  have hs2 : s < k₂ := hs.trans h₂
  ext e
  simp only [hs1, ↓reduceDIte, hs2, h s hs1 hs2 hs]

/-- All-horizon small-loss external regret guarantee for `timeVaryingHedgePolicy E`. -/
theorem onlineRegret_timeVaryingHedgePolicy_le {E : Type*} [Fintype E] [Nonempty E] (k : ℕ)
    (u : Fin k → E → ℝ) (hu : ∀ t e, u t e ∈ Set.Icc 0 1) :
    onlineRegret (timeVaryingHedgePolicy E k) (fun t ↦ simplexLinearLoss (u t)) ≤
      2 * Real.sqrt (2 * bestExpertLoss u * Real.log (Fintype.card E)) +
        9 * Real.log (Fintype.card E) := by
  let uExt : ℕ → E → ℝ := fun s e ↦ if hs : s < k then u ⟨s, hs⟩ e else 0
  have hreg_eq : onlineRegret (timeVaryingHedgePolicy E k) (fun t ↦ simplexLinearLoss (u t)) =
      onlineRegret (fun t _ ↦ pmfToStdSimplex (timeVaryingHedgeForecaster (uniformPMF E) uExt t.1))
        (fun t ↦ simplexLinearLoss (u t)) := by
    rw [onlineRegret_def, onlineRegret_def, learnerLoss_def, learnerLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    simp only [timeVaryingHedgePolicy]
    congr 2
    ext s e
    by_cases hs : s < k <;> simp [uExt, hs, simplexLinearLoss_single]
  rw [hreg_eq, onlineRegret_pmfToStdSimplex_eq_externalRegret]
  have hb : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss uExt k) = bestExpertLoss u := by
    rw [bestExpertLoss_def]
    congr 1; ext e
    rw [cumExpertLoss_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [uExt, t.2]
  rw [← hb]
  exact externalRegret_timeVaryingHedgeForecaster_le_two_sqrt_two
    fun s hs e ↦ by simpa [uExt, hs] using hu ⟨s, hs⟩ e

private lemma cor1_epoch_sum_le {m : ℕ} (hm : 2 ≤ m) {Lstar : ℝ} (hL : 0 ≤ Lstar) :
    ∑ z ∈ Finset.range (smallLossEpochBound m Lstar + 1),
      (2 * Real.sqrt (2 * ((2 : ℝ) ^ z * Real.log m) * Real.log m) + 9 * Real.log m) ≤
      10 * Real.sqrt (2 * Lstar * Real.log m) +
        9 * Real.logb 2 (1 + Lstar / Real.log m) * Real.log m + 33 * Real.log m := by
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set B := smallLossEpochBound m Lstar
  have hB_le : (B : ℝ) ≤ Real.logb 2 (1 + Lstar / Real.log m) + 1 := by
    dsimp [B]; rw [smallLossEpochBound_def]; push_cast
    linarith [Nat.floor_le (logb_pos_bound hm hL)]
  have hpowB : (2 : ℝ) ^ (B + 1) ≤ 4 * (1 + Lstar / Real.log m) := by
    calc (2 : ℝ) ^ (B + 1)
        = (2 : ℝ) ^ ((B : ℝ) + 1) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (1 + Lstar / Real.log m) + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ Real.logb 2 (1 + Lstar / Real.log m) * (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_add two_pos _ _
      _ = (1 + Lstar / Real.log m) * 4 := by
          rw [Real.rpow_logb two_pos (by norm_num) (by positivity)]; norm_num
      _ = 4 * (1 + Lstar / Real.log m) := by ring
  have hterm : ∀ z : ℕ, Real.sqrt (2 * ((2 : ℝ) ^ z * Real.log m) * Real.log m) =
      Real.sqrt 2 * Real.log m * (Real.sqrt 2) ^ z := fun z ↦ by
    have hsq : 2 * ((2 : ℝ) ^ z * Real.log m) * Real.log m =
        (Real.sqrt 2 * Real.log m * (Real.sqrt 2) ^ z) ^ 2 := by
      have : ((Real.sqrt 2) ^ z) ^ 2 = (2 : ℝ) ^ z := by
        rw [← pow_mul, mul_comm z 2, pow_mul, Real.sq_sqrt zero_le_two]
      calc 2 * ((2 : ℝ) ^ z * Real.log m) * Real.log m
          = (Real.sqrt 2) ^ 2 * (Real.log m) ^ 2 * ((Real.sqrt 2) ^ z) ^ 2 := by
            rw [Real.sq_sqrt zero_le_two, this]; ring
        _ = (Real.sqrt 2 * Real.log m * (Real.sqrt 2) ^ z) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hgeom : (∑ z ∈ Finset.range (B + 1), (Real.sqrt 2) ^ z) * (Real.sqrt 2 - 1) =
      (Real.sqrt 2) ^ (B + 1) - 1 := by
    have h := geom_sum_mul (Real.sqrt 2) (B + 1)
    simpa [mul_comm (∑ _, _)] using h
  have hsqrt2_gt : (0 : ℝ) < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hsum_geom : ∑ z ∈ Finset.range (B + 1), (Real.sqrt 2) ^ z ≤
      (Real.sqrt 2) ^ (B + 1) / (Real.sqrt 2 - 1) := by
    rw [le_div_iff₀ hsqrt2_gt, hgeom]; linarith
  have hpow_sqrt : (Real.sqrt 2) ^ (B + 1) ≤ 2 * Real.sqrt (1 + Lstar / Real.log m) := by
    have h2eq : (2 : ℝ) * Real.sqrt (1 + Lstar / Real.log m) =
        Real.sqrt (4 * (1 + Lstar / Real.log m)) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2eq, Real.le_sqrt (by positivity) (by positivity)]
    have hsq : ((Real.sqrt 2) ^ (B + 1)) ^ 2 = (2 : ℝ) ^ (B + 1) := by
      rw [← pow_mul, mul_comm (B + 1) 2, pow_mul, Real.sq_sqrt zero_le_two]
    linarith
  have hconst : 4 / (Real.sqrt 2 - 1) ≤ 10 := by
    rw [div_le_iff₀ hsqrt2_gt]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hsqrt_add : Real.sqrt (Real.log m ^ 2 + Lstar * Real.log m) ≤
      Real.log m + Real.sqrt (Lstar * Real.log m) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (mul_nonneg hL hlog.le),
      mul_nonneg hlog.le (Real.sqrt_nonneg (Lstar * Real.log m))]
  have hsqrt_prod : Real.sqrt 2 * Real.log m * Real.sqrt (1 + Lstar / Real.log m) =
      Real.sqrt 2 * Real.sqrt (Real.log m ^ 2 + Lstar * Real.log m) := by
    have h1 : Real.log m * Real.sqrt (1 + Lstar / Real.log m) =
        Real.sqrt (Real.log m ^ 2 + Lstar * Real.log m) := by
      have harg : Real.log m ^ 2 * (1 + Lstar / Real.log m) =
          Real.log m ^ 2 + Lstar * Real.log m := by field_simp
      rw [← harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog.le]
    rw [mul_assoc, h1]
  have hsqrt2_two : Real.sqrt 2 * Real.sqrt (Lstar * Real.log m) =
      Real.sqrt (2 * Lstar * Real.log m) := by
    rw [← Real.sqrt_mul zero_le_two]; ring_nf
  have h10_bound : 10 * Real.sqrt 2 ≤ 15 := by nlinarith [Real.sq_sqrt zero_le_two]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpart1 : ∑ z ∈ Finset.range (B + 1),
      2 * Real.sqrt (2 * ((2 : ℝ) ^ z * Real.log m) * Real.log m) =
      (2 * Real.sqrt 2 * Real.log m) * ∑ z ∈ Finset.range (B + 1), (Real.sqrt 2) ^ z := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [hterm z]; ring
  rw [hpart1]
  have hstep1 : (2 * Real.sqrt 2 * Real.log m) * ∑ z ∈ Finset.range (B + 1), (Real.sqrt 2) ^ z ≤
      (4 / (Real.sqrt 2 - 1)) *
        (Real.sqrt 2 * Real.log m * Real.sqrt (1 + Lstar / Real.log m)) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_geom
      (by positivity : 0 ≤ 2 * Real.sqrt 2 * Real.log m)
    have h2 : (2 * Real.sqrt 2 * Real.log m) * ((Real.sqrt 2) ^ (B + 1) / (Real.sqrt 2 - 1)) ≤
        (2 * Real.sqrt 2 * Real.log m) *
          (2 * Real.sqrt (1 + Lstar / Real.log m) / (Real.sqrt 2 - 1)) := by
      gcongr
    have halg : (2 * Real.sqrt 2 * Real.log m) *
        (2 * Real.sqrt (1 + Lstar / Real.log m) / (Real.sqrt 2 - 1)) =
        (4 / (Real.sqrt 2 - 1)) *
          (Real.sqrt 2 * Real.log m * Real.sqrt (1 + Lstar / Real.log m)) := by ring
    linarith
  have hstep2 : (4 / (Real.sqrt 2 - 1)) *
      (Real.sqrt 2 * Real.log m * Real.sqrt (1 + Lstar / Real.log m)) ≤
      10 * Real.sqrt (2 * Lstar * Real.log m) + 15 * Real.log m := by
    have ha := mul_le_mul_of_nonneg_right hconst
      (by positivity : 0 ≤ Real.sqrt 2 * Real.log m * Real.sqrt (1 + Lstar / Real.log m))
    rw [hsqrt_prod] at ha ⊢
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (Real.log m ^ 2 + Lstar * Real.log m),
      Real.sqrt_nonneg (Lstar * Real.log m)]
  have hpart2 : ((B + 1 : ℕ) : ℝ) * (9 * Real.log m) ≤
      9 * Real.logb 2 (1 + Lstar / Real.log m) * Real.log m + 18 * Real.log m := by
    push_cast; nlinarith
  linarith

private lemma cor1_combine {A B R1 R2 L L2 : ℝ}
    (h1 : R1 ≤ 2 * min A B + L) (h2 : B ≤ 10 * R2 + L2) (hL2 : 0 ≤ L2) :
    R1 ≤ 2 * min A (10 * R2) + (L + 2 * L2) := by
  have hmin : min A B ≤ min A (10 * R2) + L2 := by
    rcases le_total A (10 * R2) with ha | ha
    · rw [min_eq_left ha]; exact (min_le_left _ _).trans (le_add_of_nonneg_right hL2)
    · rw [min_eq_right ha]; exact (min_le_right _ _).trans h2
  linarith

/-- **Expert-advice small-loss SMART bound for `smallLossSmartRegretPolicy` with
`timeVaryingHedgePolicy`**: for $m = |E| \ge 2$ and $[0, 1]$-valued losses $v$, regret is at most
$2\min(\mathrm{Reg}(\mathrm{FTL}), 10\sqrt{2 L^* \log m}) + 21 \log_2(1 + L^*/\log m)\log m
+ 68 \log m + 2$. -/
theorem onlineRegret_smallLossSmartRegret_timeVaryingHedge_le {E : Type*} [Fintype E] [Nonempty E]
    (hE : 2 ≤ Fintype.card E) {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) (v : Fin n → E → ℝ)
    (hv : ∀ t e, v t e ∈ Set.Icc 0 1) :
    let g : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (2 * x * Real.log (Fintype.card E)) +
      9 * Real.log (Fintype.card E)
    onlineRegret (smallLossSmartRegretPolicy leader (timeVaryingHedgePolicy E) g)
        (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
        (10 * Real.sqrt (2 * bestExpertLoss v * Real.log (Fintype.card E))) +
      21 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) *
        Real.log (Fintype.card E) + 68 * Real.log (Fintype.card E) + 2 := by
  dsimp only
  have hlog : 0 ≤ Real.log (Fintype.card E) := (log_card_pos hE).le
  have hlog2 : Real.log 2 ≤ Real.log (Fintype.card E) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hE)
  have hlog_ge : (2 / 3 : ℝ) ≤ Real.log (Fintype.card E) := by
    have := Real.log_two_gt_d9; linarith
  have hLnn : 0 ≤ bestExpertLoss v := bestExpertLoss_nonneg fun t e ↦ (hv t e).1
  have hlogb_nn := logb_pos_bound hE hLnn
  have hmain := onlineRegret_smallLossSmartRegret_le
    (g := fun x ↦ 2 * Real.sqrt (2 * x * Real.log (Fintype.card E)) +
      9 * Real.log (Fintype.card E))
    hE hL (isAnytimePolicy_timeVaryingHedgePolicy E)
    (fun x y hxy ↦ by
      dsimp only
      linarith [Real.sqrt_le_sqrt
        (by nlinarith : 2 * x * Real.log (Fintype.card E) ≤ 2 * y * Real.log (Fintype.card E))])
    (fun k u hu ↦ onlineRegret_timeVaryingHedgePolicy_le k u hu) v hv
  have hsum := cor1_epoch_sum_le hE hLnn
  rw [add_assoc] at hmain hsum
  have hcomb := cor1_combine hmain hsum (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hlogb_nn
  linarith

/-- **Expert-advice small-loss SMART bound for `smallLossSmartLossPolicy` with
`timeVaryingHedgePolicy`**: for $m = |E| \ge 2$ and $[0, 1]$-valued losses $v$, regret is at most
$2\min(\mathrm{Reg}(\mathrm{FTL}), 10\sqrt{2 L^* \log m}) + 21 \log_2(1 + L^*/\log m)\log m
+ 68 \log m + 2$. -/
theorem onlineRegret_smallLossSmartLoss_timeVaryingHedge_le {E : Type*} [Fintype E] [Nonempty E]
    (hE : 2 ≤ Fintype.card E) {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader) (v : Fin n → E → ℝ)
    (hv : ∀ t e, v t e ∈ Set.Icc 0 1) :
    let g : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (2 * x * Real.log (Fintype.card E)) +
      9 * Real.log (Fintype.card E)
    onlineRegret (smallLossSmartLossPolicy leader (timeVaryingHedgePolicy E) g)
        (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
        (10 * Real.sqrt (2 * bestExpertLoss v * Real.log (Fintype.card E))) +
      21 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) *
        Real.log (Fintype.card E) + 68 * Real.log (Fintype.card E) + 2 := by
  dsimp only
  have hlog : 0 ≤ Real.log (Fintype.card E) := (log_card_pos hE).le
  have hlog2 : Real.log 2 ≤ Real.log (Fintype.card E) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hE)
  have hlog_ge : (2 / 3 : ℝ) ≤ Real.log (Fintype.card E) := by
    have := Real.log_two_gt_d9; linarith
  have hLnn : 0 ≤ bestExpertLoss v := bestExpertLoss_nonneg fun t e ↦ (hv t e).1
  have hlogb_nn := logb_pos_bound hE hLnn
  have hmain := onlineRegret_smallLossSmartLoss_le
    (g := fun x ↦ 2 * Real.sqrt (2 * x * Real.log (Fintype.card E)) +
      9 * Real.log (Fintype.card E))
    hE hL (isAnytimePolicy_timeVaryingHedgePolicy E)
    (fun x y hxy ↦ by
      dsimp only
      linarith [Real.sqrt_le_sqrt
        (by nlinarith : 2 * x * Real.log (Fintype.card E) ≤ 2 * y * Real.log (Fintype.card E))])
    (fun k u hu ↦ onlineRegret_timeVaryingHedgePolicy_le k u hu) v hv
  have hsum := cor1_epoch_sum_le hE hLnn
  rw [add_assoc] at hmain hsum
  have hcomb := cor1_combine hmain hsum (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hlogb_nn
  linarith

end TimeVaryingHedgeInstantiation

/-! ### Counterexample to the Printed $O(\log L^* \log m)$ Remainder -/

section PrintedBigOCounterexample

private def dyadicVec (K : ℕ) (t : Fin (K + 1)) (b : Fin K → Bool) : ℝ :=
  if h : t.1 < K then if b ⟨t.1, h⟩ then 1 else 0 else 1

private lemma dyadicVec_mem_Icc (K : ℕ) (t : Fin (K + 1)) (b : Fin K → Bool) :
    dyadicVec K t b ∈ Set.Icc 0 1 := by
  dsimp [dyadicVec]
  split_ifs <;> norm_num

private def cor1K : ℕ := 2400
private def cor1M : ℕ := 2 ^ cor1K

private lemma dyadic_smart_eval {K m : ℕ} [NeZero m] (hm : m = 2 ^ K) (hK : K = 2400)
    {κ : ℝ} (hκ : 0 ≤ κ) (ev : Fin m ≃ (Fin K → Bool)) :
    let v : Fin (K + 1) → Fin m → ℝ := fun t e ↦ dyadicVec K t (ev e)
    let g : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (2 * x * Real.log m) + κ * Real.log m
    (∀ t e, v t e ∈ Set.Icc 0 1) ∧
    bestExpertLoss v = 1 ∧
    onlineRegret
      (smallLossSmartRegretPolicy simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g)
      (fun t ↦ simplexLinearLoss (v t)) = 1200 ∧
    onlineRegret
      (smallLossSmartLossPolicy simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g)
      (fun t ↦ simplexLinearLoss (v t)) = 1200 := by
  intro v g
  set ℓ : Fin (K + 1) → Convexity.StdSimplex ℝ (Fin m) → ℝ := fun t ↦ simplexLinearLoss (v t)
  have hv : ∀ t e, v t e ∈ Set.Icc 0 1 := fun t e ↦ dyadicVec_mem_Icc K t (ev e)
  have hℓ : ∀ i, ℓ i ∈ simplexLinearLosses (Fin m) := fun i ↦ ⟨v i, hv i, rfl⟩
  let e0 : Fin m := ev.symm (fun _ ↦ false)
  have he0_lt : ∀ (i : Fin (K + 1)), i.1 < K → v i e0 = 0 := fun i hi ↦ by
    simp [v, e0, dyadicVec, hi]
  have hlast : ∀ e : Fin m, v ⟨K, Nat.lt_succ_self K⟩ e = 1 := fun e ↦ by
    simp [v, dyadicVec]
  have hpre_zero : ∀ t ≤ K,
      Finset.univ.inf' Finset.univ_nonempty (fun e : Fin m ↦ ∑ i : Fin (K + 1) with i.1 < t, v i e)
        = 0 := fun t ht ↦ by
    refine le_antisymm ?_ (by
      rw [Finset.le_inf'_iff]; intro e _; exact Finset.sum_nonneg fun i _ ↦ (hv i e).1)
    calc Finset.univ.inf' Finset.univ_nonempty _
        ≤ ∑ i : Fin (K + 1) with i.1 < t, v i e0 := Finset.inf'_le _ (Finset.mem_univ e0)
      _ = 0 := Finset.sum_eq_zero fun i hi ↦
          he0_lt i ((Finset.mem_filter.mp hi).2.trans_le ht)
  have hbest1 : bestExpertLoss v = 1 := by
    rw [bestExpertLoss_def]
    refine le_antisymm ?_ ?_
    · calc Finset.univ.inf' Finset.univ_nonempty (fun e : Fin m ↦ ∑ i : Fin (K + 1), v i e)
          ≤ ∑ i : Fin (K + 1), v i e0 := Finset.inf'_le _ (Finset.mem_univ e0)
        _ = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1))),
            hlast e0, Finset.sum_eq_zero]
          · ring
          · intro i hi
            have hneK : i.1 ≠ K := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            exact he0_lt i (by have := i.2; omega)
    · rw [Finset.le_inf'_iff]
      intro e _
      calc (1 : ℝ) = v ⟨K, Nat.lt_succ_self K⟩ e := (hlast e).symm
        _ ≤ ∑ i : Fin (K + 1), v i e :=
          Finset.single_le_sum (fun i _ ↦ (hv i e).1) (Finset.mem_univ _)
  have hopt_K1 : Finset.univ.inf' Finset.univ_nonempty
      (fun e : Fin m ↦ ∑ i : Fin (K + 1) with i.1 < K + 1, v i e) = 1 := by
    have hfilt : ∀ e : Fin m, (∑ i : Fin (K + 1) with i.1 < K + 1, v i e) =
        ∑ i : Fin (K + 1), v i e := fun e ↦
      Finset.sum_congr (by ext i; simp; omega) fun _ _ ↦ rfl
    simp only [hfilt]; exact hbest1
  have hloss_lt : ∀ (t : ℕ) (ht : t < K),
      ℓ ⟨t, by omega⟩ (simplexUniformLeader t ℓ) = 1 / 2 := fun t ht ↦ by
    let S : Finset (Fin m) := Finset.univ.filter fun e : Fin m ↦
      ∀ s : Fin K, s.1 < t → ev e s = false
    have hS_spec : ∀ e : Fin m, e ∈ S ↔
        (∑ i : Fin (K + 1) with i.1 < t, v i e) =
          Finset.univ.inf' Finset.univ_nonempty
            (fun e' : Fin m ↦ ∑ i : Fin (K + 1) with i.1 < t, v i e') := fun e ↦ by
      rw [hpre_zero t ht.le]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hv i e).1]
      constructor
      · intro h i hi
        have hit : i.1 < t := (Finset.mem_filter.mp hi).2
        have hiK : i.1 < K := hit.trans ht
        simp [v, dyadicVec, hiK, h ⟨i.1, hiK⟩ hit]
      · intro h s hs
        have h0 := h ⟨s.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        dsimp [v, dyadicVec] at h0
        rw [dite_eq_left_of_eq_true (eq_true s.2)] at h0
        cases hbs : ev e s with
        | false => rfl
        | true => simp [hbs] at h0
    rw [show ℓ ⟨t, by omega⟩ = simplexLinearLoss (v ⟨t, by omega⟩) from rfl,
      simplexLinearLoss_simplexUniformLeader_eq v t (v ⟨t, by omega⟩) S hS_spec]
    let φ : Fin m → Fin m := fun e ↦
      ev.symm (Function.update (ev e) ⟨t, ht⟩ (!(ev e ⟨t, ht⟩)))
    have hφ_inv : ∀ e : Fin m, φ (φ e) = e := fun e ↦ by
      apply ev.injective
      ext s
      simp only [φ, Equiv.apply_symm_apply]
      by_cases hs : s = ⟨t, ht⟩
      · subst hs; simp
      · simp [hs]
    have hφ_mem : ∀ e ∈ S, φ e ∈ S := fun e he ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      intro s hs
      have hne_s : s ≠ ⟨t, ht⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl t hs
      simp [φ, hne_s, he s hs]
    have hpair : ∀ e : Fin m, v ⟨t, by omega⟩ e + v ⟨t, by omega⟩ (φ e) = 1 := fun e ↦ by
      simp only [v, dyadicVec, φ, ht, ↓reduceDIte, Equiv.apply_symm_apply, Function.update_self]
      cases ev e ⟨t, ht⟩ <;> norm_num
    have hsum_flip : ∑ e ∈ S, v ⟨t, by omega⟩ (φ e) = ∑ e ∈ S, v ⟨t, by omega⟩ e :=
      Finset.sum_bij (fun e _ ↦ φ e) hφ_mem
        (fun a _ b _ h ↦ by have := congrArg φ h; rwa [hφ_inv, hφ_inv] at this)
        (fun e he ↦ ⟨φ e, hφ_mem e he, hφ_inv e⟩) (fun _ _ ↦ rfl)
    have htwo : 2 * ∑ e ∈ S, v ⟨t, by omega⟩ e = (S.card : ℝ) := by
      calc 2 * ∑ e ∈ S, v ⟨t, by omega⟩ e
          = (∑ e ∈ S, v ⟨t, by omega⟩ e) + ∑ e ∈ S, v ⟨t, by omega⟩ (φ e) := by
            rw [hsum_flip]; ring
        _ = ∑ e ∈ S, (v ⟨t, by omega⟩ e + v ⟨t, by omega⟩ (φ e)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ _ ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun e _ ↦ hpair e
        _ = (S.card : ℝ) := by simp
    have hS_ne : S.Nonempty := ⟨e0, by simp [S, e0]⟩
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
    rw [← Finset.mul_sum]
    have hhalf : ∑ e ∈ S, v ⟨t, by omega⟩ e = (S.card : ℝ) / 2 := by linarith
    rw [hhalf]; field_simp [hcard_ne]
  have hloss_K : ℓ ⟨K, Nat.lt_succ_self K⟩ (simplexUniformLeader K ℓ) = 1 := by
    simp only [ℓ, simplexLinearLoss_def, hlast, mul_one]
    exact (simplexUniformLeader K ℓ).total_of_fintype
  have htr_eq : ∀ t ≤ K, ftlIntervalTrace simplexUniformLeader ℓ 0 t = (t : ℝ) / 2 := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [ftlIntervalTrace_succ_of_lt _ _ (Nat.zero_le t) (by omega), ih (by omega),
        prefixLoss_succ_of_lt ℓ (by omega),
        prefixLoss_simplexUniformLeader_eq_min v t,
        prefixLoss_simplexUniformLeader_eq_min v (t + 1),
        hpre_zero t (by omega), hpre_zero (t + 1) ht, hloss_lt t (by omega)]
      push_cast; ring
  have htr_K1 : ftlIntervalTrace simplexUniformLeader ℓ 0 (K + 1) = 1200 := by
    rw [ftlIntervalTrace_succ_of_lt _ _ (Nat.zero_le K) (Nat.lt_succ_self K), htr_eq K le_rfl,
      prefixLoss_succ_of_lt ℓ (Nat.lt_succ_self K),
      prefixLoss_simplexUniformLeader_eq_min v K,
      prefixLoss_simplexUniformLeader_eq_min v (K + 1),
      hpre_zero K le_rfl, hopt_K1, hloss_K, hK]
    norm_num
  have htr_le : ∀ t : ℕ, ftlIntervalTrace simplexUniformLeader ℓ 0 t ≤ 1200 := by
    intro t
    rcases le_or_gt t K with htK | htK
    · rw [htr_eq t htK]
      have ht2400 : (t : ℝ) ≤ 2400 := by exact_mod_cast (hK ▸ htK : t ≤ 2400)
      linarith
    · rw [ftlIntervalTrace_zero_left, ftlTrace_of_ge _ _ htK, ← ftlIntervalTrace_zero_left, htr_K1]
  have hlogm : Real.log (m : ℝ) = 2400 * Real.log 2 := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hK]; norm_num
  have hg0_ge : (1200 : ℝ) ≤ g (Real.log m) := by
    dsimp [g]
    rw [hlogm]
    have hsq : Real.sqrt (2 * (2400 * Real.log 2) * (2400 * Real.log 2)) =
        Real.sqrt 2 * (2400 * Real.log 2) := by
      rw [show 2 * (2400 * Real.log 2) * (2400 * Real.log 2) =
        2 * (2400 * Real.log 2) ^ 2 by ring, Real.sqrt_mul zero_le_two,
        Real.sqrt_sq (by linarith [Real.log_two_gt_d9])]
    rw [hsq]
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hκterm : 0 ≤ κ * (2400 * Real.log 2) := by positivity
    nlinarith
  have htr_le_g : ∀ t : ℕ, ftlTrace simplexUniformLeader ℓ t ≤ g (Real.log m) := fun t ↦ by
    rw [← ftlIntervalTrace_zero_left]; exact (htr_le t).trans hg0_ge
  have hftl_reg : onlineRegret (ftlFromLeader simplexUniformLeader) ℓ = 1200 := by
    rw [onlineRegret_ftlFromLeader_eq_ftlTrace isLeaderRule_simplexUniformLeader hℓ,
      ← ftlIntervalTrace_zero_left, htr_K1]
  have hreg_st : ∀ t : ℕ,
      regretStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t =
        (0, 0, none) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (regretStep simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t
        (regretStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t)).1 = _
      rw [ih]
      simp only [regretStep, Fintype.card_fin, pow_zero, one_mul, ftlIntervalTrace_zero_left]
      split_ifs with hc
      · rfl
      · exact absurd (Or.inr (htr_le_g t)) hc
  have hreg_eq : onlineRegret
      (smallLossSmartRegretPolicy simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g) ℓ =
      1200 := by
    rw [← hftl_reg, onlineRegret_def, onlineRegret_def, learnerLoss_def, learnerLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smallLossSmartRegretPolicy_apply, ftlFromLeader_apply, hreg_st t.1]
    simp only [regretStep, Fintype.card_fin, pow_zero, one_mul, ftlIntervalTrace_zero_left]
    split_ifs with hc
    · rfl
    · exact absurd (Or.inr (htr_le_g t.1)) hc
  have hloss_st : ∀ t : ℕ,
      (lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t).1 = 0 ∧
      (lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t).2.1 = 0 ∧
      (lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t).2.2.1 = none := by
    intro t
    induction t with
    | zero => simp [lossStateAux]
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set st := lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t
      have hm_mode : lossNextMode simplexUniformLeader g ℓ t st = (0, 0, none, false) := by
        rcases st with ⟨z, tz, sw, epL⟩
        dsimp at h1 h2 h3; subst h1 h2 h3
        simp only [lossNextMode, Fintype.card_fin, pow_zero, one_mul, ftlIntervalTrace_zero_left]
        split_ifs with hc1 hc2
        · rfl
        · exact absurd (Or.inr (htr_le_g t)) hc1
        · exact absurd (Or.inr (htr_le_g t)) hc1
      have hstep : lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ (t + 1) =
          (lossStep simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t st).1 := rfl
      rw [hstep]
      simp [lossStep, hm_mode]
  have hloss_eq : onlineRegret
      (smallLossSmartLossPolicy simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g) ℓ =
      1200 := by
    rw [← hftl_reg, onlineRegret_def, onlineRegret_def, learnerLoss_def, learnerLoss_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hloss_st t.1
    rw [smallLossSmartLossPolicy_apply, ftlFromLeader_apply]
    set st := lossStateAux simplexUniformLeader (timeVaryingHedgePolicy (Fin m)) g ℓ t.1
    have hm_mode : lossNextMode simplexUniformLeader g ℓ t.1 st = (0, 0, none, false) := by
      rcases st with ⟨z, tz, sw, epL⟩
      dsimp at h1 h2 h3; subst h1 h2 h3
      simp only [lossNextMode, Fintype.card_fin, pow_zero, one_mul, ftlIntervalTrace_zero_left]
      split_ifs with hc1 hc2
      · rfl
      · exact absurd (Or.inr (htr_le_g t.1)) hc1
      · exact absurd (Or.inr (htr_le_g t.1)) hc1
    simp [lossAction, hm_mode]
  exact ⟨hv, hbest1, hreg_eq, hloss_eq⟩

/-- **Counterexample to the printed $O(\log L^* \log m)$ additive remainder**: for every
$\kappa \ge 0$, no constant `C : ℝ` makes the bound
$2 \min(\mathrm{Reg}(\mathrm{FTL}), 10\sqrt{2 L^* \log m}) + C |\log L^* \log m|$ hold across all
$m \ge 2$, horizons $n$, and $[0, 1]$-valued expert losses for either `smallLossSmartRegretPolicy`
or `smallLossSmartLossPolicy` instantiated with `timeVaryingHedgePolicy` (witnessed on
$m = 2^{2400}$, $n = 2401$, $L^* = 1$ where $\log L^* = 0$ and SMART incurs regret
$1200 > 20\sqrt{4800 \log 2}$). -/
theorem counterexample_cor1_printed_bigO {κ : ℝ} (hκ : 0 ≤ κ) :
    (¬ ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ (n : ℕ)
      (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsLeaderRule (simplexLinearLosses (Fin m)) leader →
      ∀ (v : Fin n → Fin m → ℝ), (∀ t e, v t e ∈ Set.Icc 0 1) →
      let g : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (2 * x * Real.log m) + κ * Real.log m
      onlineRegret (smallLossSmartRegretPolicy leader (timeVaryingHedgePolicy (Fin m)) g)
          (fun t ↦ simplexLinearLoss (v t)) ≤
        2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
          (10 * Real.sqrt (2 * bestExpertLoss v * Real.log m)) +
          C * |Real.log (bestExpertLoss v) * Real.log m|) ∧
    (¬ ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ (n : ℕ)
      (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsLeaderRule (simplexLinearLosses (Fin m)) leader →
      ∀ (v : Fin n → Fin m → ℝ), (∀ t e, v t e ∈ Set.Icc 0 1) →
      let g : ℝ → ℝ := fun x ↦ 2 * Real.sqrt (2 * x * Real.log m) + κ * Real.log m
      onlineRegret (smallLossSmartLossPolicy leader (timeVaryingHedgePolicy (Fin m)) g)
          (fun t ↦ simplexLinearLoss (v t)) ≤
        2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
          (10 * Real.sqrt (2 * bestExpertLoss v * Real.log m)) +
          C * |Real.log (bestExpertLoss v) * Real.log m|) := by
  have hne : NeZero cor1M := ⟨by rw [cor1M]; exact pow_ne_zero cor1K two_ne_zero⟩
  have hm2 : 2 ≤ cor1M := by
    rw [cor1M]; exact le_self_pow₀ (by omega) (by rw [cor1K]; omega)
  let ev : Fin cor1M ≃ (Fin cor1K → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [cor1M])).symm
  let v : Fin (cor1K + 1) → Fin cor1M → ℝ := fun t e ↦ dyadicVec cor1K t (ev e)
  obtain ⟨hv, hbest1, hreg, hloss⟩ := @dyadic_smart_eval cor1K cor1M hne rfl rfl κ hκ ev
  have hlogm : Real.log (cor1M : ℝ) = 2400 * Real.log 2 := by
    rw [cor1M, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, cor1K]; norm_num
  have hsqrt_lt : 20 * Real.sqrt (2 * 1 * Real.log (cor1M : ℝ)) < 1200 := by
    rw [hlogm]
    have hlt : 2 * 1 * (2400 * Real.log 2) < 60 ^ 2 := by
      have := Real.log_two_lt_d9; linarith
    have hsq : Real.sqrt (2 * 1 * (2400 * Real.log 2)) < 60 :=
      (Real.sqrt_lt' (by norm_num)).mpr hlt
    linarith
  have hrem0 : ∀ C : ℝ, C * |Real.log (bestExpertLoss v) * Real.log (cor1M : ℝ)| = 0 := fun C ↦ by
    rw [hbest1, Real.log_one, zero_mul, abs_zero, mul_zero]
  constructor
  · rintro ⟨C, hC⟩
    have hspec := @hC cor1M hne hm2 (cor1K + 1) simplexUniformLeader
      isLeaderRule_simplexUniformLeader v hv
    dsimp only at hspec
    rw [hreg, hrem0 C, add_zero, hbest1] at hspec
    linarith [min_le_right
      (onlineRegret (ftlFromLeader simplexUniformLeader) (fun t ↦ simplexLinearLoss (v t)))
      (10 * Real.sqrt (2 * 1 * Real.log (cor1M : ℝ)))]
  · rintro ⟨C, hC⟩
    have hspec := @hC cor1M hne hm2 (cor1K + 1) simplexUniformLeader
      isLeaderRule_simplexUniformLeader v hv
    dsimp only at hspec
    rw [hloss, hrem0 C, add_zero, hbest1] at hspec
    linarith [min_le_right
      (onlineRegret (ftlFromLeader simplexUniformLeader) (fun t ↦ simplexLinearLoss (v t)))
      (10 * Real.sqrt (2 * 1 * Real.log (cor1M : ℝ)))]

end PrintedBigOCounterexample

end Papers.arxiv_2402_17720
