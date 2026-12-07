module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v2), https://arxiv.org/abs/2406.13936v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_13936.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Slow Sequences and Technical Lemmas (`arXiv:2406.13936v2`, Appendix B.1)

This module formalizes Definition B.1 ($\tau$-slow decreasing and increasing sequences) and
Technical Lemmas B.1–B.7 from Appendix B.1 (`main_batch_local.tex:1252-1314`) of Tim Tsz-Kit Lau,
Weijian Li, Chenwei Xu, Han Liu, and Mladen Kolar, *Communication-Efficient Adaptive Batch Size
Strategies for Distributed Local Gradient Methods* (`arXiv:2406.13936v2`).

## Main declarations

* `Papers.arxiv_2406_13936.IsTauSlowDecreasing`,
  `Papers.arxiv_2406_13936.IsTauSlowIncreasing`,
  `Papers.arxiv_2406_13936.isTauSlowIncreasing_inv_sub_pow_succ`,
  `Papers.arxiv_2406_13936.IsTauSlowDecreasing.le_two_mul_of_le`,
  `Papers.arxiv_2406_13936.IsTauSlowIncreasing.le_two_mul_of_le`:
  $\tau$-slow positive sequences (Definition B.1), monotonicity in $\tau$, constant and geometric
  weight instances, and bounded-lag factor-of-$2$ bounds across local epochs of length $H$.
* `Papers.arxiv_2406_13936.norm_sum_workers_le`,
  `Papers.arxiv_2406_13936.norm_sum_workers_sq_le`,
  `Papers.arxiv_2406_13936.two_mul_inner_le`,
  `Papers.arxiv_2406_13936.norm_add_sq_le_one_add`,
  `Papers.arxiv_2406_13936.norm_sub_sq_ge_half_sub`,
  `Papers.arxiv_2406_13936.IsSmoothObjective.norm_gradient_sq_le`:
  Euclidean norm, Young/Cauchy–Schwarz, and $L$-smooth gradient self-bounding inequalities
  (Technical Lemmas B.1–B.5).
* `Papers.arxiv_2406_13936.weighted_avg_inv_pow_succ_eq`,
  `Papers.arxiv_2406_13936.linear_recurrence_fixed_lr`,
  `Papers.arxiv_2406_13936.linear_recurrence_bound`:
  geometrically weighted telescoping recurrence bound (Technical Lemma B.6).
* `Papers.arxiv_2406_13936.sublinear_recurrence_fixed_lr`,
  `Papers.arxiv_2406_13936.sublinear_recurrence_bound`,
  `Papers.arxiv_2406_13936.sublinear_recurrence_bound_eps`,
  `Papers.arxiv_2406_13936.not_sublinear_recurrence_bound_at_zero_init`:
  uniformly weighted telescoping recurrence bound (Technical Lemma B.7)
  and its zero-initialization boundary analysis.

## Source correspondence

* Appendix B (`main_batch_local.tex:1254-1258`), Definition B.1: `IsTauSlowDecreasing`,
  `IsTauSlowIncreasing`, `IsTauSlowDecreasing.of_le`, `IsTauSlowIncreasing.of_le`,
  `isTauSlowDecreasing_const`, `isTauSlowIncreasing_const`, `isTauSlowIncreasing_inv_sub_pow_succ`,
  `IsTauSlowDecreasing.le_two_mul_of_le`, `IsTauSlowIncreasing.le_two_mul_of_le`.
* Appendix B.1 (`main_batch_local.tex:1265-1298`),
  `\label{eqn:jensen_2}`: `norm_sum_workers_le`, `norm_sum_workers_sq_le`, `two_mul_inner_le`,
  `norm_add_sq_le_one_add`, `norm_sub_sq_ge_half_sub`, `IsSmoothObjective.norm_gradient_sq_le`.
* Appendix B.1 (`main_batch_local.tex:1300-1312`),
  `\label{lemma:sublinear}`: `weighted_avg_inv_pow_succ_eq`, `linear_recurrence_fixed_lr`,
  `linear_recurrence_bound`, `sublinear_recurrence_fixed_lr`, `sublinear_recurrence_bound`,
  `sublinear_recurrence_bound_eps`, `not_sublinear_recurrence_bound_at_zero_init`.

## Formalization Notes

* **Technical Lemma B.7 (`\label{lemma:sublinear}`, `main_batch_local.tex:1308-1312` in
  `arXiv:2406.13936v2`)**: At $u_0 = 0$ with $\sigma > 0$ (e.g. $u = (0, 0, 1, 1, \dots)$,
  $\kappa = 1$, $\sigma = 1$, $K = 0$), the stated right-hand side evaluates to $0$, whereas every
  positive step size $0 < \alpha \le 1/\kappa$ yields $\Psi_0 = \alpha > 0$
  (`not_sublinear_recurrence_bound_at_zero_init`). `sublinear_recurrence_bound` proves the exact
  bound under $0 < u_0 \lor \sigma = 0$, and `sublinear_recurrence_bound_eps` proves the
  unconditional $+\varepsilon$ bound for all $u_0 \ge 0$, $\sigma \ge 0$, and $\varepsilon > 0$.
-/

public section

open Finset
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2406_13936

/-! ### Definition B.1: $\tau$-slow decreasing and increasing sequences -/

section TauSlowSequences

/-- Definition B.1 (`main_batch_local.tex:1254-1258`): a positive sequence $(a_k)$ is $\tau$-slow
decreasing ($\tau \ge 1$) if $a_{k+1} \le a_k \le a_{k+1}(1 + \frac{1}{2\tau})$ for all $k$. -/
def IsTauSlowDecreasing (τ : ℝ) (a : ℕ → ℝ) : Prop :=
  1 ≤ τ ∧ (∀ k, 0 < a k) ∧ (∀ k, a (k + 1) ≤ a k) ∧ ∀ k, a k ≤ a (k + 1) * (1 + 1 / (2 * τ))

theorem isTauSlowDecreasing_def (τ : ℝ) (a : ℕ → ℝ) :
    IsTauSlowDecreasing τ a =
      (1 ≤ τ ∧ (∀ k, 0 < a k) ∧ (∀ k, a (k + 1) ≤ a k) ∧
        ∀ k, a k ≤ a (k + 1) * (1 + 1 / (2 * τ))) := by rfl

@[simp]
theorem isTauSlowDecreasing_iff {τ : ℝ} {a : ℕ → ℝ} :
    IsTauSlowDecreasing τ a ↔
      1 ≤ τ ∧ (∀ k, 0 < a k) ∧ (∀ k, a (k + 1) ≤ a k) ∧
        ∀ k, a k ≤ a (k + 1) * (1 + 1 / (2 * τ)) := by rfl

theorem IsTauSlowDecreasing.one_le {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowDecreasing τ a) : 1 ≤ τ := h.1

theorem IsTauSlowDecreasing.pos {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowDecreasing τ a) (k : ℕ) :
    0 < a k := h.2.1 k

theorem IsTauSlowDecreasing.antitone_succ {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowDecreasing τ a)
    (k : ℕ) : a (k + 1) ≤ a k := h.2.2.1 k

theorem IsTauSlowDecreasing.antitone {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowDecreasing τ a) :
    Antitone a := antitone_nat_of_succ_le h.antitone_succ

theorem IsTauSlowDecreasing.step_bound {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowDecreasing τ a) (k : ℕ) :
    a k ≤ a (k + 1) * (1 + 1 / (2 * τ)) := h.2.2.2 k

/-- Definition B.1 (`main_batch_local.tex:1257-1258`): $(a_k)$ is $\tau$-slow increasing if
$(1 / a_k)$ is $\tau$-slow decreasing. -/
def IsTauSlowIncreasing (τ : ℝ) (a : ℕ → ℝ) : Prop :=
  IsTauSlowDecreasing τ (fun k ↦ 1 / a k)

theorem isTauSlowIncreasing_def (τ : ℝ) (a : ℕ → ℝ) :
    IsTauSlowIncreasing τ a = IsTauSlowDecreasing τ (fun k ↦ 1 / a k) := by rfl

/-- Direct characterization of $\tau$-slow increasing sequences: $\tau \ge 1$, $a_k > 0$,
$a_k \le a_{k+1}$, and $a_{k+1} \le a_k (1 + \frac{1}{2\tau})$ for all $k \in \mathbb{N}$. -/
@[simp]
theorem isTauSlowIncreasing_iff {τ : ℝ} {a : ℕ → ℝ} :
    IsTauSlowIncreasing τ a ↔
      1 ≤ τ ∧ (∀ k, 0 < a k) ∧ (∀ k, a k ≤ a (k + 1)) ∧
        ∀ k, a (k + 1) ≤ a k * (1 + 1 / (2 * τ)) := by
  rw [isTauSlowIncreasing_def, isTauSlowDecreasing_iff]
  constructor
  · rintro ⟨hτ, hpos, hdec, hstep⟩
    have ha : ∀ k, 0 < a k := fun k ↦ one_div_pos.mp (hpos k)
    refine ⟨hτ, ha, fun k ↦ (one_div_le_one_div (ha (k + 1)) (ha k)).mp (hdec k), fun k ↦ ?_⟩
    have hk := ha k; have hk1 := ha (k + 1)
    have hmul := mul_le_mul_of_nonneg_left (hstep k) (mul_pos hk hk1).le
    have hL : a k * a (k + 1) * (1 / a k) = a (k + 1) := by field_simp
    have hR : a k * a (k + 1) * (1 / a (k + 1) * (1 + 1 / (2 * τ))) =
        a k * (1 + 1 / (2 * τ)) := by field_simp
    linarith
  · rintro ⟨hτ, ha, hinc, hstep⟩
    refine ⟨hτ, fun k ↦ one_div_pos.mpr (ha k),
      fun k ↦ one_div_le_one_div_of_le (ha k) (hinc k), fun k ↦ ?_⟩
    have hk := ha k; have hk1 := ha (k + 1)
    have hdiv := div_le_div_of_nonneg_right (hstep k) (mul_pos hk hk1).le
    have hL : a (k + 1) / (a k * a (k + 1)) = 1 / a k := by field_simp
    have hR : a k * (1 + 1 / (2 * τ)) / (a k * a (k + 1)) =
        1 / a (k + 1) * (1 + 1 / (2 * τ)) := by field_simp
    linarith

theorem IsTauSlowIncreasing.one_le {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowIncreasing τ a) : 1 ≤ τ :=
  (isTauSlowIncreasing_iff.mp h).1

theorem IsTauSlowIncreasing.pos {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowIncreasing τ a) (k : ℕ) :
    0 < a k := (isTauSlowIncreasing_iff.mp h).2.1 k

theorem IsTauSlowIncreasing.mono_succ {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowIncreasing τ a) (k : ℕ) :
    a k ≤ a (k + 1) := (isTauSlowIncreasing_iff.mp h).2.2.1 k

theorem IsTauSlowIncreasing.monotone {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowIncreasing τ a) :
    Monotone a := monotone_nat_of_le_succ h.mono_succ

theorem IsTauSlowIncreasing.step_bound {τ : ℝ} {a : ℕ → ℝ} (h : IsTauSlowIncreasing τ a) (k : ℕ) :
    a (k + 1) ≤ a k * (1 + 1 / (2 * τ)) := (isTauSlowIncreasing_iff.mp h).2.2.2 k

/-- Monotonicity of `IsTauSlowDecreasing` in $\tau$ ($1 \le \tau_1 \le \tau_2$). -/
theorem IsTauSlowDecreasing.of_le {τ₁ τ₂ : ℝ} {a : ℕ → ℝ}
    (hτ₁ : 1 ≤ τ₁) (hle : τ₁ ≤ τ₂) (h : IsTauSlowDecreasing τ₂ a) :
    IsTauSlowDecreasing τ₁ a :=
  ⟨hτ₁, h.pos, h.antitone_succ, fun k ↦ (h.step_bound k).trans <| mul_le_mul_of_nonneg_left
    (add_le_add_right (one_div_le_one_div_of_le (by linarith) (by linarith)) 1) (h.pos (k + 1)).le⟩

/-- Monotonicity of `IsTauSlowIncreasing` in $\tau$ ($1 \le \tau_1 \le \tau_2$). -/
theorem IsTauSlowIncreasing.of_le {τ₁ τ₂ : ℝ} {a : ℕ → ℝ}
    (hτ₁ : 1 ≤ τ₁) (hle : τ₁ ≤ τ₂) (h : IsTauSlowIncreasing τ₂ a) :
    IsTauSlowIncreasing τ₁ a :=
  IsTauSlowDecreasing.of_le hτ₁ hle h

/-- Every positive constant sequence is $\tau$-slow decreasing for $\tau \ge 1$. -/
theorem isTauSlowDecreasing_const {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 < c) :
    IsTauSlowDecreasing τ (fun _ ↦ c) := by
  refine ⟨hτ, fun _ ↦ hc, fun _ ↦ le_rfl, fun _ ↦ ?_⟩
  dsimp only
  have : 0 ≤ 1 / (2 * τ) := by positivity
  nlinarith

/-- Every positive constant sequence is $\tau$-slow increasing for $\tau \ge 1$. -/
theorem isTauSlowIncreasing_const {τ c : ℝ} (hτ : 1 ≤ τ) (hc : 0 < c) :
    IsTauSlowIncreasing τ (fun _ ↦ c) :=
  isTauSlowDecreasing_const hτ (one_div_pos.mpr hc)

/-- Geometric weights $w_k = (1 - c)^{-(k + 1)}$ satisfy `IsTauSlowIncreasing τ` whenever
$\tau \ge 1$ and $0 \le c \le \frac{1}{2\tau + 1}$ (`main_batch_local.tex:1301, 1477`). -/
theorem isTauSlowIncreasing_inv_sub_pow_succ {τ c : ℝ}
    (hτ : 1 ≤ τ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / (2 * τ + 1)) :
    IsTauSlowIncreasing τ (fun k ↦ (1 - c)⁻¹ ^ (k + 1)) := by
  have hden : 0 < 2 * τ + 1 := by linarith
  have h2τ : 0 < 2 * τ := by linarith
  have h1mc_lower : 2 * τ / (2 * τ + 1) ≤ 1 - c := by
    have h1 : 1 - 1 / (2 * τ + 1) = 2 * τ / (2 * τ + 1) := by field_simp; ring
    linarith
  have h1mc_pos : 0 < 1 - c := lt_of_lt_of_le (div_pos h2τ hden) h1mc_lower
  have hr_pos : 0 < (1 - c)⁻¹ := inv_pos.mpr h1mc_pos
  have hr_ge_one : 1 ≤ (1 - c)⁻¹ := (le_inv_comm₀ zero_lt_one h1mc_pos).mpr (by linarith)
  have hr_le : (1 - c)⁻¹ ≤ 1 + 1 / (2 * τ) :=
    (inv_anti₀ (div_pos h2τ hden) h1mc_lower).trans_eq (by field_simp)
  rw [isTauSlowIncreasing_iff]
  refine ⟨hτ, fun k ↦ pow_pos hr_pos (k + 1), fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [pow_succ ((1 - c)⁻¹) (k + 1)]
    exact le_mul_of_one_le_right (pow_nonneg hr_pos.le _) hr_ge_one
  · rw [pow_succ ((1 - c)⁻¹) (k + 1)]
    exact mul_le_mul_of_nonneg_left hr_le (pow_nonneg hr_pos.le _)

/-- Unshifted geometric weights $w_k = (1 - c)^{-k}$ satisfy `IsTauSlowIncreasing τ` whenever
$\tau \ge 1$ and $0 \le c \le \frac{1}{2\tau + 1}$. -/
theorem isTauSlowIncreasing_inv_sub_pow {τ c : ℝ}
    (hτ : 1 ≤ τ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / (2 * τ + 1)) :
    IsTauSlowIncreasing τ (fun k ↦ (1 - c)⁻¹ ^ k) := by
  rcases isTauSlowIncreasing_iff.mp (isTauSlowIncreasing_inv_sub_pow_succ hτ hc0 hc) with
    ⟨_, _, hinc, hstep⟩
  have hr_pos : 0 < (1 - c)⁻¹ := by
    have hlt : 1 / (2 * τ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact inv_pos.mpr (by linarith)
  rw [isTauSlowIncreasing_iff]
  refine ⟨hτ, fun k ↦ pow_pos hr_pos k, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h := hinc k; simp only [pow_succ'] at h ⊢; exact le_of_mul_le_mul_left h hr_pos
  · have h := hstep k; simp only [pow_succ'] at h ⊢
    exact le_of_mul_le_mul_left (by linarith) hr_pos

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4),
    Real.exp_nonneg (1 / 2 : ℝ)]

private lemma le_mul_pow_of_isTauSlowDecreasing {τ : ℝ} {a : ℕ → ℝ}
    (ha : IsTauSlowDecreasing τ a) (j d : ℕ) :
    a j ≤ a (j + d) * (1 + 1 / (2 * τ)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hτ : 1 ≤ τ := ha.one_le
      refine ih.trans ((mul_le_mul_of_nonneg_right (ha.step_bound (j + d))
        (by positivity)).trans_eq ?_)
      rw [Nat.add_assoc, pow_succ']; ring

/-- Bounded-lag factor-of-$2$ bound for $H$-slow decreasing sequences (`main_batch_local.tex:1436`):
if $(a_k)$ is $H$-slow decreasing and $j \le k \le j + H$, then $a_j \le 2 a_k$. -/
theorem IsTauSlowDecreasing.le_two_mul_of_le {H : ℕ} {a : ℕ → ℝ}
    (ha : IsTauSlowDecreasing (H : ℝ) a) {j k : ℕ} (hjk : j ≤ k) (hkH : k ≤ j + H) :
    a j ≤ 2 * a k := by
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le zero_lt_one ha.one_le
  set d : ℕ := k - j
  have hdH : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show k - j ≤ H by omega)
  have hpow : (1 + 1 / (2 * (H : ℝ))) ^ d ≤ 2 := by
    have h1 : 1 + 1 / (2 * (H : ℝ)) ≤ Real.exp (1 / (2 * (H : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (2 * (H : ℝ)))]
    calc (1 + 1 / (2 * (H : ℝ))) ^ d
        ≤ Real.exp (1 / (2 * (H : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * (1 / (2 * (H : ℝ)))) := (Real.exp_nat_mul _ d).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr <| by
          rw [mul_one_div]
          exact (div_le_div_of_nonneg_right hdH (by positivity)).trans_eq (by field_simp)
      _ ≤ 2 := exp_half_le_two
  have hiter := le_mul_pow_of_isTauSlowDecreasing ha j d
  rw [Nat.add_sub_of_le hjk] at hiter
  linarith [mul_le_mul_of_nonneg_left hpow (ha.pos k).le]

/-- Lagged-index specialization: for $h \le H$, $a_{k - h} \le 2 a_k$. -/
theorem IsTauSlowDecreasing.sub_le_two_mul {H : ℕ} {a : ℕ → ℝ}
    (ha : IsTauSlowDecreasing (H : ℝ) a) (k : ℕ) {h : ℕ} (hh : h ≤ H) :
    a (k - h) ≤ 2 * a k :=
  ha.le_two_mul_of_le (Nat.sub_le k h) (by omega)

/-- Bounded-lag factor-of-$2$ bound for $H$-slow increasing sequences (`main_batch_local.tex:1444`):
if $(w_k)$ is $H$-slow increasing and $j \le k \le j + H$, then $w_k \le 2 w_j$. -/
theorem IsTauSlowIncreasing.le_two_mul_of_le {H : ℕ} {w : ℕ → ℝ}
    (hw : IsTauSlowIncreasing (H : ℝ) w) {j k : ℕ} (hjk : j ≤ k) (hkH : k ≤ j + H) :
    w k ≤ 2 * w j := by
  have hdec := IsTauSlowDecreasing.le_two_mul_of_le hw hjk hkH
  have hj := hw.pos j; have hk := hw.pos k
  have hmul := mul_le_mul_of_nonneg_left hdec (mul_pos hj hk).le
  have hL : w j * w k * (1 / w j) = w k := by field_simp
  have hR : w j * w k * (2 * (1 / w k)) = 2 * w j := by field_simp
  linarith

/-- Lagged-index specialization: for $h \le H$, $w_k \le 2 w_{k - h}$. -/
theorem IsTauSlowIncreasing.le_two_mul_sub {H : ℕ} {w : ℕ → ℝ}
    (hw : IsTauSlowIncreasing (H : ℝ) w) (k : ℕ) {h : ℕ} (hh : h ≤ H) :
    w k ≤ 2 * w (k - h) :=
  hw.le_two_mul_of_le (Nat.sub_le k h) (by omega)

end TauSlowSequences

/-! ### Technical Lemmas B.1–B.5: Euclidean norm, Young, and $L$-smoothness inequalities -/

section EuclideanAndSmoothnessLemmas

variable {d M : ℕ}

/-- Technical Lemma B.1 (`\label{eqn:sum_norm}`, `main_batch_local.tex:1265-1270`). -/
theorem norm_sum_workers_le (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    ‖∑ m : Fin M, v m‖ ≤ ∑ m : Fin M, ‖v m‖ :=
  norm_sum_le Finset.univ v

/-- Technical Lemma B.2 (`\label{eqn:sum_norm_sq}`, `main_batch_local.tex:1272-1277`). -/
theorem norm_sum_workers_sq_le (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    ‖∑ m : Fin M, v m‖ ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, ‖v m‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    set S : ℝ := ∑ m : Fin M, ‖v m‖
    have hnonneg : 0 ≤ ∑ m : Fin M, (‖v m‖ - S / M) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ m : Fin M, (‖v m‖ - S / M) ^ 2) = (∑ m : Fin M, ‖v m‖ ^ 2) - S ^ 2 / M := by
      have h1 : ∀ m : Fin M, (‖v m‖ - S / M) ^ 2 =
          ‖v m‖ ^ 2 - (2 * (S / M)) * ‖v m‖ + (S / M) ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (∑ m : Fin M, ‖v m‖ ^ 2) - 2 * (S / M) * S + M * (S / M) ^ 2 = _
      field_simp; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hM_pos, mul_comm] at hnonneg
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_workers_le v) 2).trans hnonneg

/-- Technical Lemma B.4 (`\label{eqn:cs}`, `main_batch_local.tex:1286-1291`). -/
theorem two_mul_inner_le {ρ : ℝ} (hρ : 0 < ρ) (x y : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪x, y⟫ ≤ ρ * ‖x‖ ^ 2 + ρ⁻¹ * ‖y‖ ^ 2 := by
  have hcs : 2 * ⟪x, y⟫ ≤ 2 * (‖x‖ * ‖y‖) := by linarith [real_inner_le_norm x y]
  have hsq : 0 ≤ ρ * (‖x‖ - ρ⁻¹ * ‖y‖) ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
  have hexp : ρ * (‖x‖ - ρ⁻¹ * ‖y‖) ^ 2 = ρ * ‖x‖ ^ 2 - 2 * (‖x‖ * ‖y‖) + ρ⁻¹ * ‖y‖ ^ 2 := by
    have : ρ ≠ 0 := hρ.ne'; field_simp; ring
  linarith

/-- Technical Lemma B.3 (`\label{eqn:jensen}`, `main_batch_local.tex:1279-1284`). -/
theorem norm_add_sq_le_one_add {ρ : ℝ} (hρ : 0 < ρ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x + y‖ ^ 2 ≤ (1 + ρ) * ‖x‖ ^ 2 + (1 + 1 / ρ) * ‖y‖ ^ 2 := by
  rw [one_div]; linarith [norm_add_sq_real x y, two_mul_inner_le hρ x y]

/-- Reverse relaxed triangle inequality (`\label{eqn:jensen_2}`, `main_batch_local.tex:1359`). -/
theorem norm_sub_sq_ge_half_sub (x y z : EuclideanSpace ℝ (Fin d)) :
    -‖x - z‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖y - z‖ ^ 2 + ‖x - y‖ ^ 2 := by
  have h := norm_add_sq_le_one_add zero_lt_one (y - x) (x - z)
  rw [sub_add_sub_cancel, norm_sub_rev y x] at h
  linarith

/-- Technical Lemma B.5 (`\label{eqn:smooth_alt}`, `main_batch_local.tex:1293-1298`). -/
theorem IsSmoothObjective.norm_gradient_sq_le {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : IsSmoothObjective L F xStar) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F x‖ ^ 2 ≤ 2 * L * (F x - F xStar) :=
  h.hasLipschitzGrad.norm_grad_sq_le_two_mul_sub_of_isMin h.isMinOn x

end EuclideanAndSmoothnessLemmas

/-! ### Technical Lemmas B.6 & B.7: Linear and sublinear recurrence bounds -/

section RecurrenceLemmas

/-- Scale invariance of normalized geometric averages when shifting exponents from $r^k$ to
$r^{k + 1}$ ($r \ne 0$), connecting `geometricOutputMeasure` weights $r^k$ to $w_k = r^{k + 1}$. -/
theorem weighted_avg_pow_succ_eq {r : ℝ} (hr : r ≠ 0) (N : ℕ) (A : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, r ^ (k + 1))⁻¹ * ∑ k ∈ Finset.range N, r ^ (k + 1) * A k =
      (∑ k ∈ Finset.range N, r ^ k)⁻¹ * ∑ k ∈ Finset.range N, r ^ k * A k := by
  have hW : (∑ k ∈ Finset.range N, r ^ (k + 1)) = r * ∑ k ∈ Finset.range N, r ^ k := by
    simp_rw [pow_succ', ← Finset.mul_sum]
  have hS : (∑ k ∈ Finset.range N, r ^ (k + 1) * A k) =
      r * ∑ k ∈ Finset.range N, r ^ k * A k := by
    simp_rw [pow_succ', mul_assoc, ← Finset.mul_sum]
  rw [hW, hS, mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel_left₀ hr]

/-- Specialization of `weighted_avg_pow_succ_eq` to reciprocal contraction bases $q^{-1}$. -/
theorem weighted_avg_inv_pow_succ_eq {q : ℝ} (hq : q ≠ 0) (N : ℕ) (A : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, q⁻¹ ^ (k + 1))⁻¹ * ∑ k ∈ Finset.range N, q⁻¹ ^ (k + 1) * A k =
      (∑ k ∈ Finset.range N, q⁻¹ ^ k)⁻¹ * ∑ k ∈ Finset.range N, q⁻¹ ^ k * A k :=
  weighted_avg_pow_succ_eq (inv_ne_zero hq) N A

private lemma sum_inv_sub_pow_succ_pos {χ α : ℝ} (hχα : χ * α < 1) (K : ℕ) :
    0 < ∑ k ∈ Finset.range (K + 1), (1 - χ * α)⁻¹ ^ (k + 1) :=
  Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr (by linarith)) (k + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))

/-- Fixed-learning-rate weighted telescoping bound underlying Technical Lemma B.6
(`\label{lemma:linear}`, `main_batch_local.tex:1300-1305`). -/
theorem linear_recurrence_fixed_lr {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {α χ : ℝ} (hα : 0 < α) (hχα : χ * α < 1) (σ : ℝ) (K : ℕ) :
    let w : ℕ → ℝ := fun k ↦ (1 - χ * α)⁻¹ ^ (k + 1)
    let W : ℝ := ∑ k ∈ Finset.range (K + 1), w k
    0 < W ∧
      W⁻¹ * ∑ k ∈ Finset.range (K + 1),
          w k * ((1 - χ * α) * u k / α - u (k + 1) / α + σ * α) ≤
        (u 0 / α) * Real.exp (-χ * α * ((K : ℝ) + 1)) + σ * α := by
  dsimp only
  have hW_pos : 0 < ∑ k ∈ Finset.range (K + 1), (1 - χ * α)⁻¹ ^ (k + 1) :=
    sum_inv_sub_pow_succ_pos hχα K
  refine ⟨hW_pos, ?_⟩
  set q : ℝ := 1 - χ * α
  have hq : 0 < q := by dsimp [q]; linarith
  set r : ℝ := q⁻¹
  have hr : 0 < r := inv_pos.mpr hq
  set W : ℝ := ∑ k ∈ Finset.range (K + 1), r ^ (k + 1)
  have hterm : ∀ k : ℕ,
      r ^ (k + 1) * (q * u k / α - u (k + 1) / α + σ * α) =
        (r ^ k * u k / α - r ^ (k + 1) * u (k + 1) / α) + r ^ (k + 1) * (σ * α) := fun k ↦ by
    have hwq : r ^ (k + 1) * q = r ^ k := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]
    linear_combination u k / α * hwq
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have htel : (∑ k ∈ Finset.range (K + 1), (r ^ k * u k / α - r ^ (k + 1) * u (k + 1) / α)) =
      u 0 / α - r ^ (K + 1) * u (K + 1) / α := by
    simpa using Finset.sum_range_sub' (fun k ↦ r ^ k * u k / α) (K + 1)
  rw [htel]
  have hdrop : u 0 / α - r ^ (K + 1) * u (K + 1) / α ≤ u 0 / α := by
    linarith [div_nonneg (mul_nonneg (pow_nonneg hr.le (K + 1)) (hu (K + 1))) hα.le]
  have hWinv_mul :
      W⁻¹ * ((u 0 / α - r ^ (K + 1) * u (K + 1) / α) + W * (σ * α)) ≤
        (u 0 / α) * W⁻¹ + σ * α := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hdrop (le_refl (W * (σ * α))))
      (inv_nonneg.mpr hW_pos.le)).trans_eq ?_
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul, mul_comm]
  refine hWinv_mul.trans (add_le_add ?_ le_rfl)
  have hwK_le_W : r ^ (K + 1) ≤ W :=
    Finset.single_le_sum (fun k _ ↦ pow_nonneg hr.le (k + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_self K))
  have hWinv_le_q : W⁻¹ ≤ q ^ (K + 1) := by
    have hinv := inv_anti₀ (pow_pos hr (K + 1)) hwK_le_W
    rwa [← inv_pow, inv_inv] at hinv
  have hq_le_exp : q ^ (K + 1) ≤ Real.exp (-χ * α * ((K : ℝ) + 1)) := by
    have h1 : q ≤ Real.exp (-χ * α) := by dsimp [q]; linarith [Real.add_one_le_exp (-χ * α)]
    calc q ^ (K + 1)
        ≤ Real.exp (-χ * α) ^ (K + 1) := pow_le_pow_left₀ hq.le h1 (K + 1)
      _ = Real.exp (((K + 1 : ℕ) : ℝ) * (-χ * α)) := (Real.exp_nat_mul _ (K + 1)).symm
      _ = Real.exp (-χ * α * ((K : ℝ) + 1)) := by push_cast; ring_nf
  exact mul_le_mul_of_nonneg_left (hWinv_le_q.trans hq_le_exp) (div_nonneg (hu 0) hα.le)

/-- Technical Lemma B.6 (`\label{lemma:linear}`, `main_batch_local.tex:1300-1305`; Stich 2019
Lemma 2, Stich 2020 Lemma 13): explicit non-asymptotic linear-plus-sublinear rate for geometrically
weighted recurrences via optimal constant step-size selection $0 < \alpha \le 1/\kappa$ with
$1 - \chi \alpha > 0$. -/
theorem linear_recurrence_bound {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {χ κ σ : ℝ} (hχ : 0 < χ) (hχκ : χ ≤ κ) (hσ : 0 ≤ σ) (K : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / κ ∧ 0 < 1 - χ * α ∧
      (let w : ℕ → ℝ := fun k ↦ (1 - χ * α)⁻¹ ^ (k + 1)
       let W : ℝ := ∑ k ∈ Finset.range (K + 1), w k
       W⁻¹ * ∑ k ∈ Finset.range (K + 1),
           w k * ((1 - χ * α) * u k / α - u (k + 1) / α + σ * α) ≤
         2 * κ * u 0 * Real.exp (-χ * (K : ℝ) / κ) +
           σ / (χ * ((K : ℝ) + 1)) *
             (2 + Real.log (max 1 (χ ^ 2 * u 0 * ((K : ℝ) + 1) ^ 2 / σ)))) := by
  have hκ : 0 < κ := hχ.trans_le hχκ
  set N : ℝ := (K : ℝ) + 1
  have hN : 0 < N := by positivity
  set α₀ : ℝ := max ((K : ℝ) / (κ * N)) (1 / (2 * κ))
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hα₀_lt : α₀ < 1 / κ := by
    refine max_lt ?_ (one_div_lt_one_div_of_lt hκ (by linarith))
    rw [div_lt_div_iff₀ (mul_pos hκ hN) hκ]; dsimp [N]; nlinarith
  have hα₀_term :
      (u 0 / α₀) * Real.exp (-χ * α₀ * N) ≤ 2 * κ * u 0 * Real.exp (-χ * (K : ℝ) / κ) := by
    have hu0_div : u 0 / α₀ ≤ 2 * κ * u 0 :=
      (div_le_div_of_nonneg_left (hu 0) (by positivity) (le_max_right _ _)).trans_eq (by field_simp)
    have hexp_le : Real.exp (-χ * α₀ * N) ≤ Real.exp (-χ * (K : ℝ) / κ) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : (K : ℝ) / (κ * N) ≤ α₀ := le_max_left _ _
      have hmul : χ * ((K : ℝ) / (κ * N)) * N ≤ χ * α₀ * N := by nlinarith [mul_pos hχ hN]
      have hsimp : -χ * (K : ℝ) / κ = -(χ * ((K : ℝ) / (κ * N)) * N) := by field_simp
      linarith
    exact mul_le_mul hu0_div hexp_le (Real.exp_nonneg _)
      ((div_nonneg (hu 0) hα₀_pos.le).trans hu0_div)
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hχα₀ : χ * α₀ < 1 := by have := (lt_div_iff₀ hκ).mp hα₀_lt; nlinarith
    refine ⟨α₀, hα₀_pos, hα₀_lt.le, by linarith, ?_⟩
    have hfixed := (linear_recurrence_fixed_lr hu hα₀_pos hχα₀ 0 K).2
    dsimp only at hfixed ⊢
    change _ ≤ (u 0 / α₀) * Real.exp (-χ * α₀ * N) + 0 * α₀ at hfixed
    exact hfixed.trans (by simpa using hα₀_term)
  · set M_arg : ℝ := χ ^ 2 * u 0 * N ^ 2 / σ
    set L_log : ℝ := Real.log (max 1 M_arg)
    have hL_nonneg : 0 ≤ L_log := Real.log_nonneg (le_max_left 1 M_arg)
    set α₁ : ℝ := (1 + L_log) / (χ * N)
    have hχN : 0 < χ * N := mul_pos hχ hN
    have hα₁_pos : 0 < α₁ := div_pos (by linarith) hχN
    set α : ℝ := min α₀ α₁
    have hα_pos : 0 < α := lt_min hα₀_pos hα₁_pos
    have hα_lt : α < 1 / κ := (min_le_left α₀ α₁).trans_lt hα₀_lt
    have hχα : χ * α < 1 := by have := (lt_div_iff₀ hκ).mp hα_lt; nlinarith
    refine ⟨α, hα_pos, hα_lt.le, by linarith, ?_⟩
    have hfixed := (linear_recurrence_fixed_lr hu hα_pos hχα σ K).2
    dsimp only at hfixed ⊢
    change _ ≤ (u 0 / α) * Real.exp (-χ * α * N) + σ * α at hfixed
    refine hfixed.trans ?_
    rcases le_total α₀ α₁ with hle | hle
    · rw [show α = α₀ from min_eq_left hle]
      have hnoise : σ * α₀ ≤ σ / (χ * N) * (2 + L_log) := by
        calc σ * α₀ ≤ σ * α₁ := mul_le_mul_of_nonneg_left hle hσ_pos.le
          _ = σ / (χ * N) * (1 + L_log) := by dsimp [α₁]; ring
          _ ≤ σ / (χ * N) * (2 + L_log) := by
              have : 0 ≤ σ / (χ * N) := div_nonneg hσ_pos.le hχN.le; nlinarith
      exact add_le_add hα₀_term hnoise
    · rw [show α = α₁ from min_eq_right hle]
      have hα₁_ge : 1 / (χ * N) ≤ α₁ := div_le_div_of_nonneg_right (by linarith) hχN.le
      have hu0_div : u 0 / α₁ ≤ χ * N * u 0 :=
        (div_le_div_of_nonneg_left (hu 0) (by positivity) hα₁_ge).trans_eq (by field_simp)
      have hexp_le : Real.exp (-χ * α₁ * N) ≤ (max 1 M_arg)⁻¹ := by
        calc Real.exp (-χ * α₁ * N)
            = Real.exp (-(1 + L_log)) := by congr 1; dsimp [α₁]; field_simp
          _ ≤ Real.exp (-L_log) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp L_log)⁻¹ := Real.exp_neg L_log
          _ = (max 1 M_arg)⁻¹ := by rw [Real.exp_log (zero_lt_one.trans_le (le_max_left 1 M_arg))]
      have hfirst : (u 0 / α₁) * Real.exp (-χ * α₁ * N) ≤ σ / (χ * N) := by
        refine (mul_le_mul hu0_div hexp_le (Real.exp_nonneg _) (mul_nonneg hχN.le (hu 0))).trans ?_
        rcases (hu 0).eq_or_lt with hu0_zero | hu0_pos
        · rw [← hu0_zero, mul_zero, zero_mul]; exact div_nonneg hσ_pos.le hχN.le
        · have hM_pos : 0 < M_arg := by dsimp [M_arg]; positivity
          refine (mul_le_mul_of_nonneg_left (inv_anti₀ hM_pos (le_max_right 1 M_arg))
            (by positivity)).trans_eq ?_
          dsimp [M_arg]; field_simp
      have hsecond : σ * α₁ = σ / (χ * N) * (1 + L_log) := by dsimp [α₁]; ring
      have hnonneg_init : 0 ≤ 2 * κ * u 0 * Real.exp (-χ * (K : ℝ) / κ) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hκ.le) (hu 0)) (Real.exp_nonneg _)
      linarith

/-- Fixed-learning-rate uniformly weighted telescoping bound underlying Technical Lemma B.7
(`\label{lemma:sublinear}`, `main_batch_local.tex:1308-1312`). -/
theorem sublinear_recurrence_fixed_lr {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {α : ℝ} (hα : 0 < α) (σ : ℝ) (K : ℕ) :
    ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), (u k / α - u (k + 1) / α + σ * α) ≤
      u 0 / (((K : ℝ) + 1) * α) + σ * α := by
  set N : ℝ := (K : ℝ) + 1
  have hN : 0 < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htel : (∑ k ∈ Finset.range (K + 1), (u k / α - u (k + 1) / α)) =
      u 0 / α - u (K + 1) / α := by
    simpa using Finset.sum_range_sub' (fun k ↦ u k / α) (K + 1)
  have hN_cast : ((K + 1 : ℕ) : ℝ) = N := by dsimp [N]; push_cast; ring
  rw [htel, hN_cast]
  have hdrop : u 0 / α - u (K + 1) / α ≤ u 0 / α := by linarith [div_nonneg (hu (K + 1)) hα.le]
  refine (mul_le_mul_of_nonneg_left (add_le_add hdrop le_rfl) (inv_nonneg.mpr hN.le)).trans_eq ?_
  field_simp

/-- Repaired Technical Lemma B.7 (`\label{lemma:sublinear}`, `main_batch_local.tex:1308-1312`;
Stich 2020 Lemma 14): under $0 < u_0 \lor \sigma = 0$, there exists $0 < \alpha \le 1/\kappa$
achieving the sublinear rate $\frac{\kappa u_0}{K + 1} + 2\sqrt{\frac{\sigma u_0}{K + 1}}$. -/
theorem sublinear_recurrence_bound {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 ≤ σ) (K : ℕ) (hinit : 0 < u 0 ∨ σ = 0) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / κ ∧
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), (u k / α - u (k + 1) / α + σ * α) ≤
        κ * u 0 / ((K : ℝ) + 1) + 2 * Real.sqrt (σ * u 0 / ((K : ℝ) + 1)) := by
  set N : ℝ := (K : ℝ) + 1
  have hN : 0 < N := by positivity
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · refine ⟨1 / κ, one_div_pos.mpr hκ, le_rfl, ?_⟩
    have hfixed := sublinear_recurrence_fixed_lr hu (one_div_pos.mpr hκ) 0 K
    change _ ≤ u 0 / (N * (1 / κ)) + 0 * (1 / κ) at hfixed
    have h1 : u 0 / (N * (1 / κ)) + 0 * (1 / κ) = κ * u 0 / N := by field_simp; ring
    exact hfixed.trans (by rw [h1]; simp)
  · have hu0_pos : 0 < u 0 := hinit.resolve_right hσ_pos.ne'
    set α₁ : ℝ := Real.sqrt (u 0 / (σ * N))
    have hα₁_pos : 0 < α₁ := Real.sqrt_pos.mpr (by positivity)
    set α : ℝ := min (1 / κ) α₁
    have hα_pos : 0 < α := lt_min (one_div_pos.mpr hκ) hα₁_pos
    refine ⟨α, hα_pos, min_le_left _ _, ?_⟩
    have hfixed := sublinear_recurrence_fixed_lr hu hα_pos σ K
    change _ ≤ u 0 / (N * α) + σ * α at hfixed
    have hσα₁ : σ * α₁ = Real.sqrt (σ * u 0 / N) := by
      calc σ * α₁
          = Real.sqrt (σ ^ 2) * Real.sqrt (u 0 / (σ * N)) := by rw [Real.sqrt_sq hσ_pos.le]
        _ = Real.sqrt (σ ^ 2 * (u 0 / (σ * N))) := (Real.sqrt_mul (sq_nonneg σ) _).symm
        _ = Real.sqrt (σ * u 0 / N) := by congr 1; field_simp
    refine hfixed.trans ?_
    rcases le_total (1 / κ) α₁ with hle | hle
    · rw [show α = 1 / κ from min_eq_left hle]
      have h1 : u 0 / (N * (1 / κ)) = κ * u 0 / N := by field_simp
      have h2 : σ * (1 / κ) ≤ 2 * Real.sqrt (σ * u 0 / N) := by
        calc σ * (1 / κ) ≤ σ * α₁ := mul_le_mul_of_nonneg_left hle hσ_pos.le
          _ = Real.sqrt (σ * u 0 / N) := hσα₁
          _ ≤ 2 * Real.sqrt (σ * u 0 / N) := by linarith [Real.sqrt_nonneg (σ * u 0 / N)]
      linarith
    · rw [show α = α₁ from min_eq_right hle]
      have hα₁_sq : α₁ ^ 2 = u 0 / (σ * N) := Real.sq_sqrt (by positivity)
      have h1 : u 0 / (N * α₁) = σ * α₁ := by
        have hu0_eq : u 0 = α₁ ^ 2 * (σ * N) :=
          ((eq_div_iff (mul_pos hσ_pos hN).ne').mp hα₁_sq).symm
        rw [hu0_eq]; field_simp
      rw [h1, hσα₁]
      linarith [div_nonneg (mul_nonneg hκ.le (hu 0)) hN.le]

/-- Unconditional $\varepsilon$-approximate version of Technical Lemma B.7
(`\label{lemma:sublinear}`, `main_batch_local.tex:1308-1312`): for all $u_k \ge 0$, $\kappa > 0$,
$\sigma \ge 0$, $K \in \mathbb{N}$, and $\varepsilon > 0$, there exists $0 < \alpha \le 1/\kappa$
achieving the bound up to $+\varepsilon$. -/
theorem sublinear_recurrence_bound_eps {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 ≤ σ) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / κ ∧
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), (u k / α - u (k + 1) / α + σ * α) ≤
        κ * u 0 / ((K : ℝ) + 1) + 2 * Real.sqrt (σ * u 0 / ((K : ℝ) + 1)) + ε := by
  by_cases hinit : 0 < u 0 ∨ σ = 0
  · obtain ⟨α, hα_pos, hα_le, hbound⟩ := sublinear_recurrence_bound hu hκ hσ K hinit
    exact ⟨α, hα_pos, hα_le, by linarith⟩
  · push Not at hinit
    rcases hinit with ⟨hu0_le, hσ_ne⟩
    have hu0 : u 0 = 0 := le_antisymm hu0_le (hu 0)
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ_ne)
    set α : ℝ := min (1 / κ) (ε / σ)
    have hα_pos : 0 < α := lt_min (one_div_pos.mpr hκ) (div_pos hε hσ_pos)
    refine ⟨α, hα_pos, min_le_left _ _, ?_⟩
    have hfixed := sublinear_recurrence_fixed_lr hu hα_pos σ K
    have hσα : σ * α ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hσ_pos.le).trans_eq
        (mul_div_cancel₀ ε hσ_pos.ne')
    rw [hu0] at hfixed ⊢
    simpa using hfixed.trans (by simpa using hσα)

/-- Zero-initialization boundary counterexample to the literal statement of Technical Lemma B.7
(`\label{lemma:sublinear}`, `main_batch_local.tex:1308-1312` in `arXiv:2406.13936v2`): for the
nontrivial nonnegative sequence $u = (0, 0, 1, 1, \dots)$ with $\kappa = 1$, $\sigma = 1$, $K = 0$,
every positive step size $0 < \alpha \le 1/\kappa$ yields $\Psi_0 = \alpha > 0$, strictly exceeding
$\frac{\kappa u_0}{K + 1} + 2\sqrt{\frac{\sigma u_0}{K + 1}} = 0$. -/
theorem not_sublinear_recurrence_bound_at_zero_init :
    let u : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else 1
    let κ : ℝ := 1
    let σ : ℝ := 1
    let K : ℕ := 0
    (∀ k, 0 ≤ u k) ∧ (∃ k, 0 < u k) ∧ 0 < κ ∧ 0 ≤ σ ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 / κ →
        κ * u 0 / ((K : ℝ) + 1) + 2 * Real.sqrt (σ * u 0 / ((K : ℝ) + 1)) <
          ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), (u k / α - u (k + 1) / α + σ * α) := by
  dsimp only
  refine ⟨fun k ↦ by split_ifs <;> norm_num, ⟨2, by norm_num⟩, zero_lt_one, zero_le_one, ?_⟩
  intro α hα _
  simp [hα]

end RecurrenceLemmas

end Papers.arxiv_2406_13936
