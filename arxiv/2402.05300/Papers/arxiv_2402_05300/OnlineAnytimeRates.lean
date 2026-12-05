module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.OnlineAnytime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Anytime UCB Regret Rates and Intended-Domain Witness (Section II-A, Theorem 1(b))

Formalization of Theorem 1(b) (`\label{lemma:UCBr1_regret_bound}`, `main.tex:309-313, 401-412`)
of Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), together with a concrete non-degenerate intended-domain
witness for Algorithm 1 and Theorem 1(a) ($n = 2, m = 2, r = 1, T = 4$), under standard Lean
axioms.

## Main results

- `Papers.arxiv_2402_05300.anytimeUCB_rhs_le_log_div_sqrt_of_theta`:
  algebraic $\mathcal{O}(\log(T)/\sqrt{T})$ bound on the Theorem 1(a) right-hand side for general
  $\Theta(1/t)$ confidence and $\Theta(1/\sqrt{t})$ step-size schedules.
- `Papers.arxiv_2402_05300.theorem1b_anytimeUCB_rate_theta`,
  `Papers.arxiv_2402_05300.theorem1b_anytimeUCB_rate_theta_of_timeIndep`:
  Theorem 1(b) $\mathcal{O}(\log(T)/\sqrt{T})$ regret bound for general $\Theta$-rate schedules
  in both the pull-table and direct time-indexed supermartingale models.
- `Papers.arxiv_2402_05300.theorem1b_anytimeUCB_rate_canonical`,
  `Papers.arxiv_2402_05300.theorem1b_anytimeUCB_rate_canonical_of_timeIndep`:
  Theorem 1(b) specialization to the canonical schedule $\delta_t = 1/t, \beta_t = 1/\sqrt{t}$.
- `Papers.arxiv_2402_05300.twoResource_twoPlayer_anytime_ucb_witness`:
  concrete non-degenerate intended-domain witness ($n = 2, m = 2, r = 1, T = 4$).

## Source correspondence

- Theorem 1(b) (`\label{lemma:UCBr1_regret_bound}`, `main.tex:309-313, 401-412`).
-/

public section

namespace Papers.arxiv_2402_05300

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Theorem 1(b): $\mathcal{O}(\log(T)/\sqrt{T})$ Regret Rate (`main.tex:309-313, 401-412`) -/

private theorem sum_Icc_one_inv_sqrt_le (T : ℕ) :
    ∑ s ∈ Finset.Icc 1 T, (1 / √(s : ℝ)) ≤ 2 * √(T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : 0 < √((T + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hT1_pos
    have hstep : 1 / √((T + 1 : ℕ) : ℝ) ≤ 2 * √((T + 1 : ℕ) : ℝ) - 2 * √(T : ℝ) := by
      rw [div_le_iff₀ hsqrt_pos]
      have hmul : (2 * √((T + 1 : ℕ) : ℝ) - 2 * √(T : ℝ)) * √((T + 1 : ℕ) : ℝ) =
          2 * ((T + 1 : ℕ) : ℝ) - 2 * √((T : ℝ) * ((T + 1 : ℕ) : ℝ)) := by
        rw [sub_mul, mul_assoc, Real.mul_self_sqrt hT1_pos.le, mul_assoc,
          ← Real.sqrt_mul (Nat.cast_nonneg T)]
      rw [hmul]
      have hsq : (2 * √((T : ℝ) * ((T + 1 : ℕ) : ℝ))) ^ 2 ≤
          (2 * ((T + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast; nlinarith
      have hle := le_of_sq_le_sq hsq (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) T])
      linarith
    linarith

private theorem anytimeUCB_term5_le {n r T : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hT3 : 3 ≤ T)
    {C c₂ b₁ : ℝ} (hC : 0 ≤ C) (hc₂ : 0 < c₂) (hb₁ : 0 < b₁) {β δ : ℕ → ℝ}
    (hδ : ∀ s ∈ Finset.Icc (n + 1) T, 0 ≤ δ s ∧ δ s ≤ c₂ / (s : ℝ))
    (hβ : ∀ s ∈ Finset.Icc (n + 1) T, b₁ / √(s : ℝ) ≤ β s)
    (hinv_le : 1 / √(T : ℝ) ≤ Real.log (T : ℝ) / √(T : ℝ)) :
    (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
      (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁) *
        (Real.log (T : ℝ) / √(T : ℝ)) := by
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_real_pos
  have hsub : Finset.Icc (n + 1) T ⊆ Finset.Icc 1 T := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs ⊢; omega
  have hterm_s : ∀ s ∈ Finset.Icc (n + 1) T,
      (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
      (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (1 / √(s : ℝ)) := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      have := (Finset.mem_Icc.mp hs).1; exact_mod_cast (show 1 ≤ s by omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hsqrts_pos : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs_pos
    have hinv_β : (n : ℝ) / β s ≤ (n : ℝ) * √(s : ℝ) / b₁ := by
      have h1 : (n : ℝ) / β s ≤ (n : ℝ) / (b₁ / √(s : ℝ)) :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) (hβ s hs)
      exact h1.trans_eq (by field_simp [hb₁.ne', hsqrts_pos.ne'])
    have hδs_nn : 0 ≤ δ s := (hδ s hs).1
    have hδs_le : δ s ≤ c₂ / (s : ℝ) := (hδ s hs).2
    have hprod : (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
        (2 * (r : ℝ) * C + (n : ℝ) * √(s : ℝ) / b₁) * (n : ℝ) * (c₂ / (s : ℝ)) := by
      have h1 : (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) ≤
          (2 * (r : ℝ) * C + (n : ℝ) * √(s : ℝ) / b₁) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      exact (mul_le_mul_of_nonneg_right h1 hδs_nn).trans
        (mul_le_mul_of_nonneg_left hδs_le (by positivity))
    have hsqrts_le : √(s : ℝ) ≤ (s : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hs_pos.le, by nlinarith⟩
    have hinv_s : 1 / (s : ℝ) ≤ 1 / √(s : ℝ) := one_div_le_one_div_of_le hsqrts_pos hsqrts_le
    have hsimp : (2 * (r : ℝ) * C + (n : ℝ) * √(s : ℝ) / b₁) * (n : ℝ) * (c₂ / (s : ℝ)) =
        (2 * (r : ℝ) * (n : ℝ) * C * c₂) * (1 / (s : ℝ)) +
        ((n : ℝ) ^ 2 * c₂ / b₁) * (1 / √(s : ℝ)) := by
      have hsqrt_div : √(s : ℝ) / (s : ℝ) = 1 / √(s : ℝ) := by
        rw [div_eq_div_iff hs_pos.ne' hsqrts_pos.ne', one_mul, Real.mul_self_sqrt hs_pos.le]
      calc (2 * (r : ℝ) * C + (n : ℝ) * √(s : ℝ) / b₁) * (n : ℝ) * (c₂ / (s : ℝ))
          = (2 * (r : ℝ) * (n : ℝ) * C * c₂) * (1 / (s : ℝ)) +
              ((n : ℝ) ^ 2 * c₂ / b₁) * (√(s : ℝ) / (s : ℝ)) := by ring
        _ = (2 * (r : ℝ) * (n : ℝ) * C * c₂) * (1 / (s : ℝ)) +
              ((n : ℝ) ^ 2 * c₂ / b₁) * (1 / √(s : ℝ)) := by rw [hsqrt_div]
    rw [hsimp] at hprod
    have hmul1 : (2 * (r : ℝ) * (n : ℝ) * C * c₂) * (1 / (s : ℝ)) ≤
        (2 * (r : ℝ) * (n : ℝ) * C * c₂) * (1 / √(s : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv_s (by positivity)
    linarith
  have hsum5 : ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
      (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (2 * √(T : ℝ)) := by
    calc ∑ s ∈ Finset.Icc (n + 1) T, (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s
        ≤ ∑ s ∈ Finset.Icc (n + 1) T,
            (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (1 / √(s : ℝ)) :=
          Finset.sum_le_sum hterm_s
      _ = (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) *
            ∑ s ∈ Finset.Icc (n + 1) T, (1 / √(s : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) *
            ∑ s ∈ Finset.Icc 1 T, (1 / √(s : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ (2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (2 * √(T : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sqrt_le T) (by positivity)
  have h5_mul := mul_le_mul_of_nonneg_left hsum5 (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
  have h5_eq : (1 / (T : ℝ)) *
      ((2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (2 * √(T : ℝ))) =
      (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁) * (1 / √(T : ℝ)) := by
    have hsqrt_div : √(T : ℝ) / (T : ℝ) = 1 / √(T : ℝ) := by
      rw [div_eq_div_iff hT_real_pos.ne' hsqrtT_pos.ne', one_mul, Real.mul_self_sqrt hT_real_pos.le]
    calc (1 / (T : ℝ)) *
          ((2 * (r : ℝ) * (n : ℝ) * C * c₂ + (n : ℝ) ^ 2 * c₂ / b₁) * (2 * √(T : ℝ)))
        = (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁) *
            (√(T : ℝ) / (T : ℝ)) := by ring
      _ = (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁) *
            (1 / √(T : ℝ)) := by rw [hsqrt_div]
  exact h5_mul.trans (h5_eq.trans_le (mul_le_mul_of_nonneg_left hinv_le (by positivity)))

/-- **Algebraic $\mathcal{O}(\log(T)/\sqrt{T})$ rate bound for Theorem 1(b)**:
for any positive constants $c_1 \le c_2$ and $b_1 \le b_2$, there exists a horizon-independent
constant $K > 0$ (depending only on $n, r, C, c_1, c_2, b_1, b_2$) such that for every
$T \ge n + 2$ and every $\delta_s \in [c_1/s, c_2/s] \cap (0, 1)$,
$\beta_s \in [b_1/\sqrt{s}, b_2/\sqrt{s}]$, the right-hand side of Theorem 1(a) is at most
$K \frac{\log(T)}{\sqrt{T}}$. -/
theorem anytimeUCB_rhs_le_log_div_sqrt_of_theta {n r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ n)
    {C c₁ c₂ b₁ b₂ : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    ∃ K > 0, ∀ T ≥ n + 2, ∀ β δ : ℕ → ℝ,
      (∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1 ∧
        c₁ / (s : ℝ) ≤ δ s ∧ δ s ≤ c₂ / (s : ℝ)) →
      (∀ s ∈ Finset.Icc (n + 1) T, b₁ / √(s : ℝ) ≤ β s ∧ β s ≤ b₂ / √(s : ℝ)) →
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
      K * (Real.log (T : ℝ) / √(T : ℝ)) := by
  have hn : 0 < n := lt_of_lt_of_le hr_pos hr_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  let Mlog : ℝ := max 0 (Real.log (2 / c₁)) + 3
  have hMlog_pos : 0 < Mlog := by dsimp only [Mlog]; linarith [le_max_left 0 (Real.log (2 / c₁))]
  let K : ℝ := (n : ℝ) / (2 * b₁) + (n : ℝ) * (r : ℝ) * C +
    (n : ℝ) * b₂ * (2 * C ^ 2 + 16 * Mlog) +
    4 * √(2 * (n : ℝ) * (r : ℝ) * Mlog) +
    (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁)
  refine ⟨K, by dsimp only [K]; positivity, fun T hT β δ hδ hβ ↦ ?_⟩
  have hT3 : 3 ≤ T := by omega
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT3
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_real_pos
  have hlogT_gt1 : 1 < Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hT_ge3)
  have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
  have hT_mem : T ∈ Finset.Icc (n + 1) T := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨hδT_Ioo, hδT_lo, _⟩ := hδ T hT_mem
  have hδT_pos : 0 < δ T := hδT_Ioo.1
  obtain ⟨hβT_lo, _⟩ := hβ T hT_mem
  have hβT_pos : 0 < β T := lt_of_lt_of_le (by positivity) hβT_lo
  have hlog_bound : Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) ≤ Mlog * Real.log (T : ℝ) := by
    have harg_le : (T : ℝ) * ((T : ℝ) + 1) / δ T ≤ (2 / c₁) * (T : ℝ) ^ 3 := by
      have h1 : (T : ℝ) * ((T : ℝ) + 1) / δ T ≤ (T : ℝ) * ((T : ℝ) + 1) / (c₁ / (T : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hδT_lo
      have h2 : (T : ℝ) * ((T : ℝ) + 1) / (c₁ / (T : ℝ)) =
          ((T : ℝ) + 1) * (T : ℝ) ^ 2 / c₁ := by field_simp [hc₁.ne', hT_real_pos.ne']
      have h3 : ((T : ℝ) + 1) * (T : ℝ) ^ 2 / c₁ ≤ (2 / c₁) * (T : ℝ) ^ 3 := by
        rw [show (2 / c₁) * (T : ℝ) ^ 3 = (2 * (T : ℝ)) * (T : ℝ) ^ 2 / c₁ by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) hc₁.le
      linarith
    have hlog_le := Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    dsimp only [Mlog]
    have hm1 : Real.log (2 / c₁) ≤ max 0 (Real.log (2 / c₁)) := le_max_right _ _
    have hm2 : 0 ≤ max 0 (Real.log (2 / c₁)) := le_max_left _ _
    nlinarith
  have hinv_le : 1 / √(T : ℝ) ≤ Real.log (T : ℝ) / √(T : ℝ) :=
    div_le_div_of_nonneg_right hlogT_gt1.le hsqrtT_pos.le
  have hsqT : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_real_pos.le
  have hterm1 : (n : ℝ) / (2 * β T * (T : ℝ)) ≤
      ((n : ℝ) / (2 * b₁)) * (Real.log (T : ℝ) / √(T : ℝ)) := by
    have h1 : (n : ℝ) / (2 * β T * (T : ℝ)) ≤ (n : ℝ) / (2 * (b₁ / √(T : ℝ)) * (T : ℝ)) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity)
        (by nlinarith [hβT_lo, hT_real_pos])
    have h2 : (n : ℝ) / (2 * (b₁ / √(T : ℝ)) * (T : ℝ)) =
        ((n : ℝ) / (2 * b₁)) * (1 / √(T : ℝ)) := by
      field_simp [hb₁.ne', hsqrtT_pos.ne', hT_real_pos.ne']
      rw [hsqT]
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
  have hterm2 : (n : ℝ) * (r : ℝ) * C / (T : ℝ) ≤
      ((n : ℝ) * (r : ℝ) * C) * (Real.log (T : ℝ) / √(T : ℝ)) := by
    have hsqrt_le : √(T : ℝ) ≤ (T : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hT_real_pos.le, by nlinarith⟩
    have h1 : 1 / (T : ℝ) ≤ 1 / √(T : ℝ) := one_div_le_one_div_of_le hsqrtT_pos hsqrt_le
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h1.trans hinv_le) (by positivity)
  have hterm3 : (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) ≤
      ((n : ℝ) * b₂ * (2 * C ^ 2 + 16 * Mlog)) * (Real.log (T : ℝ) / √(T : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) := (Real.log_pos (by
      rw [one_lt_div hδT_pos]; nlinarith [hδT_Ioo.2])).le
    have hD_sq : (anytimeGradBoundD C δ T) ^ 2 ≤ (2 * C ^ 2 + 16 * Mlog) * Real.log (T : ℝ) := by
      have hsq := anytimeGradBoundD_sq_le C δ T hlog_nn
      nlinarith [sq_nonneg C]
    have hsum_β : ∑ s ∈ Finset.Icc (n + 1) T, β s ≤ 2 * b₂ * √(T : ℝ) := by
      have hsub : Finset.Icc (n + 1) T ⊆ Finset.Icc 1 T := fun s hs ↦ by
        rw [Finset.mem_Icc] at hs ⊢; omega
      calc ∑ s ∈ Finset.Icc (n + 1) T, β s
          ≤ ∑ s ∈ Finset.Icc (n + 1) T, b₂ * (1 / √(s : ℝ)) :=
            Finset.sum_le_sum fun s hs ↦ by
              rw [mul_one_div]; exact (hβ s hs).2
        _ = b₂ * ∑ s ∈ Finset.Icc (n + 1) T, (1 / √(s : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ b₂ * ∑ s ∈ Finset.Icc 1 T, (1 / √(s : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hb₂.le
        _ ≤ b₂ * (2 * √(T : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sqrt_le T) hb₂.le
        _ = 2 * b₂ * √(T : ℝ) := by ring
    have hsum_β_nn : 0 ≤ ∑ s ∈ Finset.Icc (n + 1) T, β s :=
      Finset.sum_nonneg fun s hs ↦ (by positivity : (0 : ℝ) ≤ b₁ / √(s : ℝ)).trans (hβ s hs).1
    have hnum : (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 * (∑ s ∈ Finset.Icc (n + 1) T, β s) ≤
        (n : ℝ) * ((2 * C ^ 2 + 16 * Mlog) * Real.log (T : ℝ)) * (2 * b₂ * √(T : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hD_sq hn_pos.le
      exact (mul_le_mul_of_nonneg_right h1 hsum_β_nn).trans
        (mul_le_mul_of_nonneg_left hsum_β (by positivity))
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    field_simp [hT_real_pos.ne', hsqrtT_pos.ne']
    exact hsqT
  have hterm4 :
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) ≤
      (4 * √(2 * (n : ℝ) * (r : ℝ) * Mlog)) * (Real.log (T : ℝ) / √(T : ℝ)) := by
    have h1 : √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) ≤
        √(2 * (n : ℝ) * (r : ℝ) * (Mlog * Real.log (T : ℝ)) / (T : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_bound (by positivity)) hT_real_pos.le)
    have h2 : √(2 * (n : ℝ) * (r : ℝ) * (Mlog * Real.log (T : ℝ)) / (T : ℝ)) =
        √(2 * (n : ℝ) * (r : ℝ) * Mlog) * (√(Real.log (T : ℝ)) / √(T : ℝ)) := by
      rw [show 2 * (n : ℝ) * (r : ℝ) * (Mlog * Real.log (T : ℝ)) / (T : ℝ) =
        (2 * (n : ℝ) * (r : ℝ) * Mlog) * (Real.log (T : ℝ) / (T : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div hlogT_pos.le]
    have hsqrt_log : √(Real.log (T : ℝ)) ≤ Real.log (T : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨hlogT_pos.le, by nlinarith⟩
    have h3 : √(Real.log (T : ℝ)) / √(T : ℝ) ≤ Real.log (T : ℝ) / √(T : ℝ) :=
      div_le_div_of_nonneg_right hsqrt_log hsqrtT_pos.le
    calc 4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ))
        ≤ 4 * (√(2 * (n : ℝ) * (r : ℝ) * Mlog) * (√(Real.log (T : ℝ)) / √(T : ℝ))) := by
          linarith
      _ ≤ 4 * (√(2 * (n : ℝ) * (r : ℝ) * Mlog) * (Real.log (T : ℝ) / √(T : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
            (by norm_num)
      _ = (4 * √(2 * (n : ℝ) * (r : ℝ) * Mlog)) * (Real.log (T : ℝ) / √(T : ℝ)) := by ring
  have hterm5 : (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s ≤
      (4 * (r : ℝ) * (n : ℝ) * C * c₂ + 2 * (n : ℝ) ^ 2 * c₂ / b₁) *
        (Real.log (T : ℝ) / √(T : ℝ)) :=
    anytimeUCB_term5_le hn_pos hT3 hC hc₂ hb₁
      (fun s hs ↦ ⟨(hδ s hs).1.1.le, (hδ s hs).2.2⟩) (fun s hs ↦ (hβ s hs).1) hinv_le
  dsimp only [K]
  linarith

/-- **Theorem 1(b) (general $\Theta$-rate, pull-table model, `main.tex:309-313`)**:
there exists a horizon-independent constant $K > 0$ depending only on $(n, r, C, c_1, c_2, b_1,
b_2)$
such that for every $T \ge n + 2$ and every nonincreasing $\delta_s \in [c_1/s, c_2/s] \cap (0,1)$,
$\beta_s \in [b_1/\sqrt{s}, b_2/\sqrt{s}]$, Algorithm 1 achieves
$f^{\mathrm{worst}, *} - R^{\mathrm{worst}}(T) \le K \frac{\log(T)}{\sqrt{T}}$. -/
theorem theorem1b_anytimeUCB_rate_theta {n m r : ℕ} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n)
    {C c₁ c₂ b₁ b₂ : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    ∃ K > 0, ∀ {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {mH : ℕ → MeasurableSpace Ω} {T : ℕ} (_hT : n + 2 ≤ T)
      (_hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {β δ : ℕ → ℝ}
      (_hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
      (_hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
      (_hδ_rate : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1 ∧
        c₁ / (s : ℝ) ≤ δ s ∧ δ s ≤ c₂ / (s : ℝ))
      (_hβ_rate : ∀ s ∈ Finset.Icc (n + 1) T, b₁ / √(s : ℝ) ≤ β s ∧ β s ≤ b₂ / √(s : ℝ))
      {E : Fin n → ℝ} (_hE : ∀ k, E k ∈ Set.Icc 0 C)
      {η : Fin n → ℕ → Ω → ℝ} (_h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
      (_h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
      {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
      (_hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
        W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
      (_hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
      (_hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
      (_hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
        μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
      (_hTraj : IsAnytimeUCBTrajectory m r T β
        (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α),
      maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
        K * (Real.log (T : ℝ) / √(T : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := anytimeUCB_rhs_le_log_div_sqrt_of_theta hr_pos hr_le hC hc₁ hc hb₁ hb
  refine ⟨K, hK_pos, ?_⟩
  intro Ω m0 μ _ mH T hT hmH β δ hβ_anti hδ_anti hδ_rate hβ_rate E hE η h_indep h_subG W p x α
    hW_table hα_meas hα_hist hp_cond hTraj
  have hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s := fun s hs ↦ by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have := (Finset.mem_Icc.mp hs).1; exact_mod_cast (show 0 < s by omega)
    exact lt_of_lt_of_le (by positivity) (hβ_rate s hs).1
  exact (theorem1a_anytimeUCB_regret_bound hm hr_pos hr_le hT hmH hβ_pos hβ_anti
    (fun s hs ↦ (hδ_rate s hs).1) hδ_anti hE h_indep h_subG hW_table hα_meas hα_hist hp_cond
    hTraj).trans (hK T hT β δ hδ_rate hβ_rate)

/-- **Theorem 1(b) (general $\Theta$-rate, direct time-indexed model)**. -/
theorem theorem1b_anytimeUCB_rate_theta_of_timeIndep {n m r : ℕ} (hm : 2 ≤ m)
    (hr_pos : 0 < r) (hr_le : r ≤ n) {C c₁ c₂ b₁ b₂ : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hc : c₁ ≤ c₂) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    ∃ K > 0, ∀ {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {mH : ℕ → MeasurableSpace Ω} {T : ℕ} (_hT : n + 2 ≤ T)
      (_hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {β δ : ℕ → ℝ}
      (_hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
      (_hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
      (_hδ_rate : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1 ∧
        c₁ / (s : ℝ) ≤ δ s ∧ δ s ≤ c₂ / (s : ℝ))
      (_hβ_rate : ∀ s ∈ Finset.Icc (n + 1) T, b₁ / √(s : ℝ) ≤ β s ∧ β s ≤ b₂ / √(s : ℝ))
      {E : Fin n → ℝ} (_hE : ∀ k, E k ∈ Set.Icc 0 C)
      {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
      (_hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
      (_hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
      (_hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
      (_hW_indep : ∀ t < T,
        IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
          (fun ω ↦ W t ω) μ)
      (_hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
      (_hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
        μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
      (_hTraj : IsAnytimeUCBTrajectory m r T β
        (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α),
      maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
        K * (Real.log (T : ℝ) / √(T : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := anytimeUCB_rhs_le_log_div_sqrt_of_theta hr_pos hr_le hC hc₁ hc hb₁ hb
  refine ⟨K, hK_pos, ?_⟩
  intro Ω m0 μ _ mH T hT hmH β δ hβ_anti hδ_anti hδ_rate hβ_rate E hE W p x α hα_meas hα_hist
    hW_meas hW_indep hW_subG hp_cond hTraj
  have hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s := fun s hs ↦ by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have := (Finset.mem_Icc.mp hs).1; exact_mod_cast (show 0 < s by omega)
    exact lt_of_lt_of_le (by positivity) (hβ_rate s hs).1
  exact (theorem1a_anytimeUCB_regret_bound_of_timeIndep hm hr_pos hr_le hT hmH hβ_pos hβ_anti
    (fun s hs ↦ (hδ_rate s hs).1) hδ_anti hE hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond
    hTraj).trans (hK T hT β δ hδ_rate hβ_rate)

private theorem canonical_schedule_props {n T : ℕ} (hn : 0 < n) :
    (∀ s, n + 1 ≤ s → s + 1 ≤ T → (1 / √((s + 1 : ℕ) : ℝ)) ≤ 1 / √(s : ℝ)) ∧
    (∀ s, n + 1 ≤ s → s + 1 ≤ T → (1 / ((s + 1 : ℕ) : ℝ)) ≤ 1 / (s : ℝ)) ∧
    (∀ s ∈ Finset.Icc (n + 1) T, (1 / (s : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / (s : ℝ) ≤ 1 / (s : ℝ) ∧ 1 / (s : ℝ) ≤ 1 / (s : ℝ)) ∧
    (∀ s ∈ Finset.Icc (n + 1) T, 1 / √(s : ℝ) ≤ 1 / √(s : ℝ) ∧ 1 / √(s : ℝ) ≤ 1 / √(s : ℝ)) := by
  refine ⟨fun s hs _ ↦ ?_, fun s hs _ ↦ ?_, fun s hs ↦ ⟨⟨?_, ?_⟩, le_rfl, le_rfl⟩,
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs_pos)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s))
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact one_div_le_one_div_of_le hs_pos (by exact_mod_cast Nat.le_succ s)
  · have := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · have := (Finset.mem_Icc.mp hs).1
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
    rw [div_lt_one (by linarith)]; linarith

/-- **Theorem 1(b) (canonical schedule $\delta_s = 1/s, \beta_s = 1/\sqrt{s}$, pull-table model)**:
there exists a horizon-independent constant $K > 0$ depending only on $(n, r, C)$ such that for
every $T \ge n + 2$, Algorithm 1 with $\delta_s = 1/s$ and $\beta_s = 1/\sqrt{s}$ achieves
$f^{\mathrm{worst}, *} - R^{\mathrm{worst}}(T) \le K \frac{\log(T)}{\sqrt{T}}$. -/
theorem theorem1b_anytimeUCB_rate_canonical {n m r : ℕ} (hm : 2 ≤ m) (hr_pos : 0 < r)
    (hr_le : r ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {mH : ℕ → MeasurableSpace Ω} {T : ℕ} (_hT : n + 2 ≤ T)
      (_hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0)
      {E : Fin n → ℝ} (_hE : ∀ k, E k ∈ Set.Icc 0 C)
      {η : Fin n → ℕ → Ω → ℝ} (_h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
      (_h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
      {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
      (_hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
        W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
      (_hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
      (_hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
      (_hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
        μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
      (_hTraj : IsAnytimeUCBTrajectory m r T (fun s ↦ 1 / √(s : ℝ))
        (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) (fun s ↦ 1 / (s : ℝ)) t)
        p x α),
      maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
        K * (Real.log (T : ℝ) / √(T : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := theorem1b_anytimeUCB_rate_theta hm hr_pos hr_le hC
    zero_lt_one le_rfl zero_lt_one le_rfl
  refine ⟨K, hK_pos, ?_⟩
  intro Ω m0 μ _ mH T hT hmH E hE η h_indep h_subG W p x α hW_table hα_meas hα_hist hp_cond hTraj
  obtain ⟨hβa, hδa, hδr, hβr⟩ := canonical_schedule_props (T := T) (lt_of_lt_of_le hr_pos hr_le)
  exact hK hT hmH hβa hδa hδr hβr hE h_indep h_subG hW_table hα_meas hα_hist hp_cond hTraj

/-- **Theorem 1(b) (canonical schedule $\delta_s = 1/s, \beta_s = 1/\sqrt{s}$, direct time-indexed
model)**. -/
theorem theorem1b_anytimeUCB_rate_canonical_of_timeIndep {n m r : ℕ} (hm : 2 ≤ m)
    (hr_pos : 0 < r) (hr_le : r ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K > 0, ∀ {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {mH : ℕ → MeasurableSpace Ω} {T : ℕ} (_hT : n + 2 ≤ T)
      (_hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0)
      {E : Fin n → ℝ} (_hE : ∀ k, E k ∈ Set.Icc 0 C)
      {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
      (_hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
      (_hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
      (_hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
      (_hW_indep : ∀ t < T,
        IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
          (fun ω ↦ W t ω) μ)
      (_hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
      (_hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
        μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
      (_hTraj : IsAnytimeUCBTrajectory m r T (fun s ↦ 1 / √(s : ℝ))
        (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) (fun s ↦ 1 / (s : ℝ)) t)
        p x α),
      maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
        K * (Real.log (T : ℝ) / √(T : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := theorem1b_anytimeUCB_rate_theta_of_timeIndep hm hr_pos hr_le hC
    zero_lt_one le_rfl zero_lt_one le_rfl
  refine ⟨K, hK_pos, ?_⟩
  intro Ω m0 μ _ mH T hT hmH E hE W p x α hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond hTraj
  obtain ⟨hβa, hδa, hδr, hβr⟩ := canonical_schedule_props (T := T) (lt_of_lt_of_le hr_pos hr_le)
  exact hK hT hmH hβa hδa hδr hβr hE hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond hTraj

/-! ### Concrete Non-Degenerate Intended-Domain Witness ($n = 2, m = 2, r = 1, T = 4$) -/

/-- Concrete intended-domain witness for Algorithm 1 and Theorem 1(a) with $n = 2, m = 2, r = 1,
T = 4$ ($T = n + 2$), $C = 1$, $E = (1, 1/2)$, canonical anytime schedule $\delta_s = 1/s$ and
$\beta_s = 1/\sqrt{s}$, deterministic exploration at $t = 0, 1$, and randomized Madow-consistent
anytime UCB steps at $t = 2, 3$ on $\Omega = \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
theorem twoResource_twoPlayer_anytime_ucb_witness :
    let E : Fin 2 → ℝ := ![1, 1 / 2]
    let δ : ℕ → ℝ := fun s ↦ 1 / (s : ℝ)
    let β : ℕ → ℝ := fun s ↦ 1 / √(s : ℝ)
    let W : ℕ → (Fin 2 × Fin 2) → Fin 2 → ℝ := fun _ _ k ↦ E k
    let α : ℕ → (Fin 2 × Fin 2) → Fin 2 → ℕ := fun t ω k ↦
      if t = 0 then (if k = 0 then 1 else 0)
      else if t = 1 then (if k = 1 then 1 else 0)
      else if t = 2 then (if k = ω.1 then 1 else 0)
      else (if k = ω.2 then 1 else 0)
    let Etilde : ℕ → (Fin 2 × Fin 2) → Fin 2 → ℝ :=
      fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t
    let p₂ : EuclideanSpace ℝ (Fin 2) := uniformStrategy 2 1
    let Etilde₂ : Fin 2 → ℝ := fun k ↦ anytimeUcbEstimate (E k) (δ 3) 1
    let x₂ : Fin 2 → ℕ := minOracleAction 2 1 Etilde₂ p₂
    let q : EuclideanSpace ℝ (Fin 2) := oneSlotStep 1 Etilde₂ (β 3) p₂ x₂
    let μ₀ : Measure (Fin 2 × Fin 2) :=
      (1 / 2 : ℝ≥0∞) • (ENNReal.ofReal (q 0) • Measure.dirac (0, 0) +
        ENNReal.ofReal (q 1) • Measure.dirac (0, 1) +
        ENNReal.ofReal (q 0) • Measure.dirac (1, 0) +
        ENNReal.ofReal (q 1) • Measure.dirac (1, 1))
    let p : ℕ → (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      if t = 0 then WithLp.toLp 2 (![(1 : ℝ), 0])
      else if t = 1 then WithLp.toLp 2 (![(0 : ℝ), 1])
      else if t = 2 then p₂
      else if t = 3 then q
      else oneSlotStep 1 (Etilde 3 ω) (β 4) q (minOracleAction 2 1 (Etilde 3 ω) q)
    let x : ℕ → (Fin 2 × Fin 2) → Fin 2 → ℕ := fun t ω ↦
      minOracleAction 2 1 (Etilde t ω) (p t ω)
    IsAnytimeUCBTrajectory 2 1 4 β Etilde p x α ∧
    maximinUtility 2 1 E - timeAvgWorstCaseReward μ₀ 2 1 4 E p ≤
      (2 : ℝ) / (2 * β 4 * 4) + (2 : ℝ) * 1 * 1 / 4 +
      (2 : ℝ) * (anytimeGradBoundD 1 δ 4) ^ 2 * (∑ s ∈ Finset.Icc 3 4, β s) / (2 * 4) +
      4 * √(2 * 2 * 1 * Real.log (4 * (4 + 1) / δ 4) / 4) +
      (1 / 4 : ℝ) * ∑ s ∈ Finset.Icc 3 4, (2 * 1 * 1 + 2 / β s) * 2 * δ s := by
  intro E δ β W α Etilde p₂ Etilde₂ x₂ q μ₀ p x
  have hq_mem : q ∈ hypersimplex 2 (1 : ℝ) := by
    simpa [Nat.cast_one] using oneSlotStep_mem_hypersimplex (n := 2) (r := 1) (by decide)
      (by decide) Etilde₂ (β 3) p₂ x₂
  have hq0_nn : 0 ≤ q 0 := (hq_mem.1 0).1
  have hq1_nn : 0 ≤ q 1 := (hq_mem.1 1).1
  have hq_sum : q 0 + q 1 = 1 := by
    have := hq_mem.2; simpa [Fin.sum_univ_two] using this
  have hEtilde2_eq : ∀ ω, Etilde 2 ω = Etilde₂ := fun ω ↦ by
    ext k
    have hpc : pullCount (fun τ ↦ α τ ω) 2 k = 1 := by
      rw [pullCount_def, Finset.sum_range_succ, Finset.sum_range_one]
      fin_cases k <;> simp [α]
    have hem : empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) 2 k = E k := by
      rw [empiricalMean_def, hpc, Finset.sum_range_succ, Finset.sum_range_one]
      fin_cases k <;> simp [α, W]
    simp only [Etilde, anytimeUcbEstimateVec_apply, Etilde₂, hpc, hem]
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    have hadd : ENNReal.ofReal (q 0) + ENNReal.ofReal (q 1) = 1 := by
      rw [← ENNReal.ofReal_add hq0_nn hq1_nn, hq_sum, ENNReal.ofReal_one]
    have h4 : ENNReal.ofReal (q 0) + ENNReal.ofReal (q 1) + ENNReal.ofReal (q 0) +
        ENNReal.ofReal (q 1) = 2 := by
      calc ENNReal.ofReal (q 0) + ENNReal.ofReal (q 1) + ENNReal.ofReal (q 0) +
            ENNReal.ofReal (q 1)
          = (ENNReal.ofReal (q 0) + ENNReal.ofReal (q 1)) +
              (ENNReal.ofReal (q 0) + ENNReal.ofReal (q 1)) := by ring
        _ = 1 + 1 := by rw [hadd]
        _ = 2 := by norm_num
    rw [h4, one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have hTraj : IsAnytimeUCBTrajectory 2 1 4 β Etilde p x α := by
    refine ⟨fun t ht ω ↦ ?_, fun ω ↦ ?_, fun t ht1 ht2 ω ↦ ?_, fun t ht1 ht2 ω ↦ ?_,
      fun t ht1 ht2 ω y hy ↦ ?_, fun t ht1 ht2 ω ↦ ?_⟩
    · interval_cases t
      · refine ⟨⟨fun k ↦ by fin_cases k <;> simp [α], by simp [α]⟩,
          by simp [α], fun k ↦ by fin_cases k <;> simp [p, α]⟩
      · refine ⟨⟨fun k ↦ by fin_cases k <;> simp [α], by simp [α]⟩,
          by simp [α], fun k ↦ by fin_cases k <;> simp [p, α]⟩
    · simp only [p, OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
      simpa only [Nat.cast_one] using uniformStrategy_mem_hypersimplex (n := 2) (r := 1)
        (by decide) (by decide)
    · interval_cases t
      · exact ⟨fun k ↦ by fin_cases k <;> simp [α] <;> split_ifs <;> omega,
          by rcases ω with ⟨i, j⟩; fin_cases i <;> simp [α]⟩
      · exact ⟨fun k ↦ by fin_cases k <;> simp [α] <;> split_ifs <;> omega,
          by rcases ω with ⟨i, j⟩; fin_cases j <;> simp [α]⟩
    · exact minOracleAction_mem_actionSet (by decide) (by decide) _ _
    · rw [ucbUtility_def, ucbUtility_def]
      dsimp only [x]
      rw [expectedUtility_minOracleAction (by decide) (by decide)]
      exact worstCaseUtility_le_expectedUtility _ _ hy
    · interval_cases t
      · simp only [p, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, Nat.cast_one]
        simp only [q, x, p, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          hEtilde2_eq ω, x₂]
      · simp only [p, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
          show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, Nat.cast_one]
        simp only [x, p, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
  let m0 : MeasurableSpace (Fin 2 × Fin 2) := inferInstance
  let mH : ℕ → MeasurableSpace (Fin 2 × Fin 2) := fun t ↦
    if t = 2 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance
  have hmH : ∀ t ∈ Finset.Ico 2 4, mH t ≤ m0 := fun t _ ↦ by
    dsimp only [mH]; split_ifs
    · exact bot_le
    · exact measurable_fst.comap_le
  have hα_hist : ∀ t ∈ Finset.Ico 2 4, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k) := by
    intro t ht τ hτ k
    have ht' := Finset.mem_Ico.mp ht
    have ht_cases : t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl
    · have hτ_cases : τ = 0 ∨ τ = 1 := by omega
      rcases hτ_cases with rfl | rfl <;> exact measurable_const
    · have hτ_cases : τ = 0 ∨ τ = 1 ∨ τ = 2 := by omega
      rcases hτ_cases with rfl | rfl | rfl
      · exact measurable_const
      · exact measurable_const
      · change Measurable[MeasurableSpace.comap Prod.fst inferInstance] (fun ω ↦ α 2 ω k)
        have heq : (fun ω : Fin 2 × Fin 2 ↦ α 2 ω k) =
            (fun i : Fin 2 ↦ if k = i then 1 else 0) ∘ Prod.fst := by
          ext ω; simp [α]
        rw [heq]
        exact (measurable_of_finite _).comp (comap_measurable Prod.fst)
  have hint_set : ∀ (s : Set (Fin 2 × Fin 2)) (f : Fin 2 × Fin 2 → ℝ),
      (∫ ω in s, f ω ∂μ₀) =
        (1 / 2 : ℝ) * (q 0 * s.indicator f (0, 0) + q 1 * s.indicator f (0, 1) +
          q 0 * s.indicator f (1, 0) + q 1 * s.indicator f (1, 1)) := fun s f ↦ by
    have hsm : ∀ (c : ℝ) (a : Fin 2 × Fin 2),
        Integrable f (ENNReal.ofReal c • (Measure.dirac a).restrict s) := fun c a ↦ by
      have : IsFiniteMeasure (ENNReal.ofReal c • (Measure.dirac a).restrict s) :=
        ⟨by
          simp only [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      exact Integrable.of_finite
    have hμs : μ₀.restrict s =
        (1 / 2 : ℝ≥0∞) • (ENNReal.ofReal (q 0) • (Measure.dirac (0, 0)).restrict s +
          ENNReal.ofReal (q 1) • (Measure.dirac (0, 1)).restrict s +
          ENNReal.ofReal (q 0) • (Measure.dirac (1, 0)).restrict s +
          ENNReal.ofReal (q 1) • (Measure.dirac (1, 1)).restrict s) := by
      simp only [μ₀, Measure.restrict_smul, Measure.restrict_add]
    have hdirac : ∀ a : Fin 2 × Fin 2,
        (∫ x in s, f x ∂Measure.dirac a) = s.indicator f a := fun a ↦ by
      rw [← integral_indicator MeasurableSet.of_discrete, integral_dirac]
    rw [hμs, integral_smul_measure,
      integral_add_measure (((hsm _ _).add_measure (hsm _ _)).add_measure (hsm _ _)) (hsm _ _),
      integral_add_measure ((hsm _ _).add_measure (hsm _ _)) (hsm _ _),
      integral_add_measure (hsm _ _) (hsm _ _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      hdirac, hdirac, hdirac, hdirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hq0_nn, ENNReal.toReal_ofReal hq1_nn, smul_eq_mul]
  have hp_cond : ∀ t ∈ Finset.Ico 2 4, ∀ k,
      μ₀[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ₀] fun ω ↦ p t ω k := by
    intro t ht k
    have ht' := Finset.mem_Ico.mp ht
    have ht_cases : t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl
    · simp only [mH, ↓reduceIte, condExp_bot]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [← setIntegral_univ, hint_set]
      fin_cases k <;> simp [α, p, p₂, uniformStrategy_apply] <;> linarith [hq_sum]
    · simp only [mH, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      have hfst_le : MeasurableSpace.comap (Prod.fst : Fin 2 × Fin 2 → Fin 2) inferInstance ≤
          m0 := measurable_fst.comap_le
      refine (ae_eq_condExp_of_forall_setIntegral_eq hfst_le Integrable.of_finite
        (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
        (by
          have heq : (fun ω : Fin 2 × Fin 2 ↦ p 3 ω k) = fun _ ↦ q k := by
            ext ω; simp [p]
          rw [heq]; exact stronglyMeasurable_const.aestronglyMeasurable)).symm
      rcases hs with ⟨A, _, rfl⟩
      rw [hint_set, hint_set]
      have hp3 : ∀ ω : Fin 2 × Fin 2, p 3 ω k = q k := fun _ ↦ by simp [p]
      simp_rw [hp3]
      by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;> fin_cases k <;>
        simp [Set.indicator, α, h0, h1] <;> ring_nf <;> nlinarith [hq_sum]
  let η : Fin 2 → ℕ → (Fin 2 × Fin 2) → ℝ := fun _ _ _ ↦ 0
  have h_indep : ∀ k : Fin 2, iIndepFun (η k) μ₀ := fun _ ↦ by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases hmem : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · rw [show (⋂ i ∈ S, (fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⁻¹' sets i) = Set.univ by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem,
        measure_univ, Finset.prod_congr rfl fun i hi ↦ by
          rw [show (fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⁻¹' sets i = Set.univ by
            ext ω; simp [hmem i hi], measure_univ], Finset.prod_const_one]
    · push Not at hmem; obtain ⟨i₀, hi₀S, hi₀⟩ := hmem
      rw [show (⋂ i ∈ S, (fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⁻¹' sets i) = ∅ by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]; exact ⟨i₀, hi₀S, hi₀⟩, measure_empty, Finset.prod_eq_zero hi₀S (by
        rw [show (fun _ : Fin 2 × Fin 2 ↦ (0 : ℝ)) ⁻¹' sets i₀ = ∅ by ext ω; simp [hi₀],
          measure_empty])]
  have h_subG : ∀ k : Fin 2, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ₀ := fun _ _ ↦
    ⟨fun _ ↦ by simp [η], fun _ ↦ by
      simp only [mgf, η, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul,
        NNReal.coe_one, one_mul]; exact Real.one_le_exp (by positivity)⟩
  obtain ⟨hβa, hδa, hδr, _⟩ := canonical_schedule_props (n := 2) (T := 4) (by decide)
  refine ⟨hTraj, ?_⟩
  have hmain := theorem1a_anytimeUCB_regret_bound (m := 2) (r := 1) (n := 2) (T := 4)
    (C := 1) (mH := mH) (β := β) (δ := δ) (E := E) (η := η) (W := W) (p := p) (x := x) (α := α)
    (by decide) (by decide) (by decide) (by decide) hmH
    (fun s hs ↦ by
      have := (Finset.mem_Icc.mp hs).1
      dsimp only [β]; positivity)
    hβa (fun s hs ↦ (hδr s hs).1) hδa
    (fun k ↦ by fin_cases k <;> simp [E]; norm_num)
    h_indep h_subG (fun _ _ _ _ _ ↦ by simp [W, η])
    (fun _ _ _ ↦ measurable_of_finite _) hα_hist hp_cond hTraj
  simpa only [Nat.cast_ofNat, Nat.cast_one] using hmain

end Papers.arxiv_2402_05300

end
