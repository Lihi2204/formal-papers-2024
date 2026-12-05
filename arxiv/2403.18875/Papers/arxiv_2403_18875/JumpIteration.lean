module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_18875.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feller–Reuter Jump-Count Iteration for the Joint Exposed-Infected-Isolated Process

This module constructs the $n$-jump transition probabilities $\delta^{(n)}_t(s, s')$ of the
three-dimensional continuous-time Markov process $(E_t, I_t, Y_{(0,t]})_{t \ge 0}$ with generator
`eiyRateMatrix`, establishes their exact backward and forward differential equations, proves the
discrete Chapman–Kolmogorov convolution identity, and derives uniform polynomial moment bounds for
the finite partial sums $p^{(N)}_t(s, s') = \sum_{n=0}^N \delta^{(n)}_t(s, s')$.

## Main declarations

* `Papers.«arxiv-2403.18875».eiyJumpProb`: the $n$-jump transition probability
  $\delta^{(n)}_t(s, s')$ defined recursively via the first-jump Duhamel integral.
* `Papers.«arxiv-2403.18875».eiyPartialProb`: the at-most-$N$-jump transition probability
  $p^{(N)}_t(s, s') = \sum_{n=0}^N \delta^{(n)}_t(s, s')$.
* `Papers.«arxiv-2403.18875».eiyStateBox`: finite box of states $(e', i', y')$ with
  $e' + i' + y' \le B$, containing the support of `eiyJumpProb n t s`.
* `Papers.«arxiv-2403.18875».hasDerivAt_eiyJumpProb_succ` and
  `Papers.«arxiv-2403.18875».hasDerivAt_eiyJumpProb_forward`: exact backward and forward
  Kolmogorov differential equations for $\delta^{(n)}_t$.
* `Papers.«arxiv-2403.18875».eiyJumpProb_add`: Chapman–Kolmogorov convolution identity for
  $\delta^{(n)}_{t + u}$.
* `Papers.«arxiv-2403.18875».sum_eiyPartialProb_le_one` and
  `Papers.«arxiv-2403.18875».sum_eiyPartialProb_mul_weight_le`: sub-stochasticity and exponential
  polynomial Lyapunov moment bounds for $W_k(e, i, y) = (1 + e + i + y)^k$.
-/

public section

namespace Papers.arxiv_2403_18875

open intervalIntegral

/-! ### Finite State Boxes and Polynomial Weights -/

/-- Total population-plus-isolated count $e + i + y$ of a joint state $s = (e, i, y)$. -/
def eiyTotal (s : ℕ × ℕ × ℕ) : ℕ := s.1 + s.2.1 + s.2.2

theorem eiyTotal_def (s : ℕ × ℕ × ℕ) : eiyTotal s = s.1 + s.2.1 + s.2.2 := by rfl

@[simp, grind =]
theorem eiyTotal_apply (e i y : ℕ) : eiyTotal (e, i, y) = e + i + y := by rfl

/-- Polynomial Lyapunov weight $W_k(e, i, y) = (1 + e + i + y)^k$ on $\mathbb{N}^3$. -/
def eiyWeight (k : ℕ) (s : ℕ × ℕ × ℕ) : ℝ := ((1 + eiyTotal s : ℕ) : ℝ) ^ k

theorem eiyWeight_def (k : ℕ) (s : ℕ × ℕ × ℕ) :
    eiyWeight k s = ((1 + eiyTotal s : ℕ) : ℝ) ^ k := by rfl

@[simp, grind =]
theorem eiyWeight_zero (s : ℕ × ℕ × ℕ) : eiyWeight 0 s = 1 := by
  simp [eiyWeight_def]

theorem eiyWeight_pos (k : ℕ) (s : ℕ × ℕ × ℕ) : 0 < eiyWeight k s := by
  rw [eiyWeight_def]
  have h1 : (0 : ℝ) < (1 + eiyTotal s : ℕ) := by positivity
  exact pow_pos h1 k

/-- Finite box $\{0, \dots, B\}^3$ containing every state with $e + i + y \le B$. -/
def eiyStateBox (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (B + 1) ×ˢ (Finset.range (B + 1) ×ˢ Finset.range (B + 1))

theorem eiyStateBox_def (B : ℕ) :
    eiyStateBox B = Finset.range (B + 1) ×ˢ (Finset.range (B + 1) ×ˢ Finset.range (B + 1)) := by
  rfl

theorem mem_eiyStateBox_of_total_le {B : ℕ} {s : ℕ × ℕ × ℕ} (h : eiyTotal s ≤ B) :
    s ∈ eiyStateBox B := by
  rcases s with ⟨e, i, y⟩
  simp only [eiyStateBox_def, Finset.mem_product, Finset.mem_range]
  simp only [eiyTotal_apply] at h
  omega

/-- Growth constant $C_k = (2^k - 1)(\lambda + \nu)$ for the polynomial weight `eiyWeight k`. -/
def eiyWeightGrowth (k : ℕ) (lam nu : ℝ) : ℝ := (((2 ^ k - 1 : ℕ) : ℝ)) * (lam + nu)

theorem eiyWeightGrowth_def (k : ℕ) (lam nu : ℝ) :
    eiyWeightGrowth k lam nu = (((2 ^ k - 1 : ℕ) : ℝ)) * (lam + nu) := by rfl

theorem eiyWeightGrowth_nonneg (k : ℕ) {lam nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) :
    0 ≤ eiyWeightGrowth k lam nu := by
  rw [eiyWeightGrowth_def]; positivity

private theorem pow_add_one_sub_le (k m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℝ) ^ k - (m : ℝ) ^ k) ≤ ((2 ^ k - 1 : ℕ) : ℝ) * (m : ℝ) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h2k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : (2 ^ (k + 2) - 1 : ℕ) = 2 * (2 ^ (k + 1) - 1) + 1 := by
        have h : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        omega
      have hcast : ((2 ^ (k + 2) - 1 : ℕ) : ℝ) = 2 * ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hpow
      have h1 : (m + 1 : ℝ) ^ (k + 2) - (m : ℝ) ^ (k + 2) =
          (m + 1 : ℝ) * ((m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) + (m : ℝ) ^ (k + 1) := by
        ring
      have h2 : (m + 1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      have hsub_nn : 0 ≤ (m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1) := by
        have : (m : ℝ) ^ (k + 1) ≤ (m + 1 : ℝ) ^ (k + 1) := by gcongr; linarith
        linarith
      calc
        (m + 1 : ℝ) ^ (k + 2) - (m : ℝ) ^ (k + 2)
          = (m + 1 : ℝ) * ((m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1)) + (m : ℝ) ^ (k + 1) := h1
        _ ≤ (2 * (m : ℝ)) * (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (m : ℝ) ^ k) + (m : ℝ) ^ (k + 1) := by
            have ih' : (m + 1 : ℝ) ^ (k + 1) - (m : ℝ) ^ (k + 1) ≤
                ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (m : ℝ) ^ k := by simpa using ih
            gcongr
        _ = (2 * ((2 ^ (k + 1) - 1 : ℕ) : ℝ) + 1) * (m : ℝ) ^ (k + 1) := by ring
        _ = ((2 ^ (k + 2) - 1 : ℕ) : ℝ) * (m : ℝ) ^ (k + 1) := by rw [← hcast]

/-- Generator Lyapunov drift bound:
$\sum_{r \in \mathrm{eiyRateSupport}(s)} \tilde{Q}^+_{s, r} W_k(r) \le (q(s) + C_k) W_k(s)$. -/
theorem sum_eiyOffRate_mul_eiyWeight_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (k : ℕ) (s : ℕ × ℕ × ℕ) :
    ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * eiyWeight k r ≤
      (eiyExitRate lam mu alpha nu s + eiyWeightGrowth k lam nu) * eiyWeight k s := by
  have hdiff : ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * (eiyWeight k r - eiyWeight k s) ≤
      eiyWeightGrowth k lam nu * eiyWeight k s := by
    rcases s with ⟨e, i, y⟩
    rw [sum_eiyRateSupport, eiyOffRate_self, zero_mul, zero_add]
    have hexp_off : eiyOffRate lam mu alpha nu (e, i, y) (e + 1, i, y) = lam * (i : ℝ) + nu := by
      simp [eiyOffRate_def]
    have hinc_wt : eiyOffRate lam mu alpha nu (e, i, y) (e - 1, i + 1, y) *
        (eiyWeight k (e - 1, i + 1, y) - eiyWeight k (e, i, y)) = 0 := by
      rcases e with _ | e
      · have h0 : eiyRateMatrix lam mu alpha nu (0, i, y) (0, i + 1, y) = 0 :=
          eiyRateMatrix_eq_zero_of_other lam mu alpha nu 0 i y (0, i + 1, y)
            (by simp) (by simp) (by simp) (by simp)
        simp [eiyOffRate_def, h0]
      · have ht : eiyTotal (e, i + 1, y) = eiyTotal (e + 1, i, y) := by
          simp only [eiyTotal_apply]; omega
        simp [eiyWeight_def, ht]
    have hiso_wt : eiyOffRate lam mu alpha nu (e, i, y) (e, i - 1, y + 1) *
        (eiyWeight k (e, i - 1, y + 1) - eiyWeight k (e, i, y)) = 0 := by
      rcases i with _ | i
      · have h0 : eiyRateMatrix lam mu alpha nu (e, 0, y) (e, 0, y + 1) = 0 :=
          eiyRateMatrix_eq_zero_of_other lam mu alpha nu e 0 y (e, 0, y + 1)
            (by simp) (by simp) (by simp) (by simp)
        simp [eiyOffRate_def, h0]
      · have ht : eiyTotal (e, i, y + 1) = eiyTotal (e, i + 1, y) := by
          simp only [eiyTotal_apply]; omega
        simp [eiyWeight_def, ht]
    rw [hexp_off, hinc_wt, hiso_wt, add_zero, add_zero]
    set m : ℕ := 1 + eiyTotal (e, i, y)
    have hm1 : 1 ≤ m := by omega
    have hsucc : ((1 + eiyTotal (e + 1, i, y) : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have : 1 + eiyTotal (e + 1, i, y) = m + 1 := by simp only [m, eiyTotal_apply]; omega
      exact_mod_cast this
    rw [eiyWeight_def, eiyWeight_def, hsucc]
    cases k with
    | zero => simp [eiyWeightGrowth_def]
    | succ k =>
      have hpow := pow_add_one_sub_le (k + 1) m hm1
      have hrate : lam * (i : ℝ) + nu ≤ (lam + nu) * (m : ℝ) := by
        have hi_le : (i : ℝ) ≤ (m : ℝ) := by
          have : i ≤ m := by simp only [m, eiyTotal_apply]; omega
          exact_mod_cast this
        have h1_le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      have hsub_nn : 0 ≤ ((m : ℝ) + 1) ^ (k + 1) - (m : ℝ) ^ (k + 1) := by
        have : (m : ℝ) ^ (k + 1) ≤ ((m : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
        linarith
      have hrate_nn : 0 ≤ lam * (i : ℝ) + nu := by positivity
      calc
        (lam * (i : ℝ) + nu) * (((m : ℝ) + 1) ^ (k + 1) - (m : ℝ) ^ (k + 1))
          ≤ ((lam + nu) * (m : ℝ)) * (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (m : ℝ) ^ k) :=
            mul_le_mul hrate hpow hsub_nn (by positivity)
        _ = eiyWeightGrowth (k + 1) lam nu * (m : ℝ) ^ (k + 1) := by
            rw [eiyWeightGrowth_def]; ring
  have hsum : ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * (eiyWeight k r - eiyWeight k s) =
      (∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * eiyWeight k r) -
        eiyExitRate lam mu alpha nu s * eiyWeight k s := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_eiyOffRate_eiyRateSupport]
  linarith

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun v ↦ ∑ i ∈ s, f i v) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun v ↦ ∑ i ∈ insert x s, f i v) = fun v ↦ f x v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert hx
    have hs_int := intervalIntegrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hs_int,
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Recursive $n$-Jump Transition Probabilities $\delta^{(n)}_t(s, s')$ -/

/-- The $n$-jump transition probability $\delta^{(n)}_t(s, s')$ of the joint
exposed-infected-isolated Markov process on $\mathbb{N}^3$, defined by the first-jump Duhamel
recursion. -/
noncomputable def eiyJumpProb (lam mu alpha nu : ℝ) :
    ℕ → ℝ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ
  | 0, t, s, s' => if s' = s then Real.exp (-(eiyExitRate lam mu alpha nu s * t)) else 0
  | n + 1, t, s, s' =>
      Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s'

@[simp]
theorem eiyJumpProb_zero (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu 0 t s s' =
      if s' = s then Real.exp (-(eiyExitRate lam mu alpha nu s * t)) else 0 := by rfl

theorem eiyJumpProb_succ (lam mu alpha nu : ℝ) (n : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu (n + 1) t s s' =
      Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s' := by rfl

/-- Continuity of $t \mapsto \delta^{(n)}_t(s, s')$ on all of $\mathbb{R}$. -/
theorem continuous_eiyJumpProb (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (s s' : ℕ × ℕ × ℕ), Continuous (fun t : ℝ ↦ eiyJumpProb lam mu alpha nu n t s s')
  | 0, s, s' => by
    simp only [eiyJumpProb_zero]
    split_ifs
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    · exact continuous_const
  | n + 1, s, s' => by
    simp only [eiyJumpProb_succ]
    have hcont : Continuous (fun v : ℝ ↦ Real.exp (eiyExitRate lam mu alpha nu s * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s') := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
      exact continuous_finset_sum' _ fun r _ ↦
        continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu n r s')
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0)

/-- At $t = 0$, $\delta^{(0)}_0(s, s') = \mathbf{1}_{s'=s}$ and $\delta^{(n+1)}_0(s, s') = 0$. -/
theorem eiyJumpProb_zero_time_zero (lam mu alpha nu : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu 0 0 s s' = if s' = s then 1 else 0 := by
  simp [eiyJumpProb_zero]

@[simp]
theorem eiyJumpProb_succ_zero_time (lam mu alpha nu : ℝ) (n : ℕ) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu (n + 1) 0 s s' = 0 := by
  simp [eiyJumpProb_succ]

/-- Non-negativity of $\delta^{(n)}_t(s, s')$ for $t \ge 0$ and non-negative rates. -/
theorem eiyJumpProb_nonneg {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ s s' : ℕ × ℕ × ℕ,
      0 ≤ eiyJumpProb lam mu alpha nu n t s s'
  | 0, t, _, s, s' => by
    rw [eiyJumpProb_zero]
    split_ifs
    · exact le_of_lt (Real.exp_pos _)
    · exact le_rfl
  | n + 1, t, ht, s, s' => by
    rw [eiyJumpProb_succ]
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    refine intervalIntegral.integral_nonneg ht fun v hv ↦ ?_
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    refine Finset.sum_nonneg fun r _ ↦ ?_
    exact mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
      (eiyJumpProb_nonneg hlam hmu halpha hnu n hv.1 r s')

/-- Shift invariance of $\delta^{(n)}_t$ along the cumulative isolated coordinate $y$. -/
theorem eiyJumpProb_add_isolated (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t : ℝ) (e i y e' i' y' k : ℕ),
      eiyJumpProb lam mu alpha nu n t (e, i, y + k) (e', i', y' + k) =
        eiyJumpProb lam mu alpha nu n t (e, i, y) (e', i', y')
  | 0, t, e, i, y, e', i', y', k => by
    have hq : eiyExitRate lam mu alpha nu (e, i, y + k) =
        eiyExitRate lam mu alpha nu (e, i, y) := by
      simp [eiyExitRate_apply]
    simp only [eiyJumpProb_zero, Prod.mk.injEq, Nat.add_right_cancel_iff, hq]
  | n + 1, t, e, i, y, e', i', y', k => by
    have hq : eiyExitRate lam mu alpha nu (e, i, y + k) =
        eiyExitRate lam mu alpha nu (e, i, y) := by
      simp [eiyExitRate_apply]
    simp only [eiyJumpProb_succ, hq]
    congr 1
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    congr 1
    rw [sum_eiyRateSupport, sum_eiyRateSupport]
    have hoff : ∀ a b c : ℕ,
        eiyOffRate lam mu alpha nu (e, i, y + k) (a, b, c + k) =
          eiyOffRate lam mu alpha nu (e, i, y) (a, b, c) := by
      intro a b c
      simp only [eiyOffRate_def, Prod.mk.injEq, Nat.add_right_cancel_iff,
        eiyRateMatrix_add_isolated]
    have h1 : y + k + 1 = (y + 1) + k := by omega
    rw [eiyOffRate_self, eiyOffRate_self, hoff (e + 1) i y, hoff (e - 1) (i + 1) y,
      h1, hoff e (i - 1) (y + 1),
      eiyJumpProb_add_isolated lam mu alpha nu n v (e + 1) i y e' i' y' k,
      eiyJumpProb_add_isolated lam mu alpha nu n v (e - 1) (i + 1) y e' i' y' k,
      eiyJumpProb_add_isolated lam mu alpha nu n v e (i - 1) (y + 1) e' i' y' k]
    simp only [zero_mul]

/-- Vanishing of $\delta^{(n)}_t$ whenever $i + y > i' + y'$. -/
theorem eiyJumpProb_eq_zero_of_gt (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t : ℝ) {e i y e' i' y' : ℕ},
      i' + y' < i + y → eiyJumpProb lam mu alpha nu n t (e, i, y) (e', i', y') = 0
  | 0, t, e, i, y, e', i', y', hgt => by
    rw [eiyJumpProb_zero]
    have hne : (e', i', y') ≠ (e, i, y) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    simp [hne]
  | n + 1, t, e, i, y, e', i', y', hgt => by
    rw [eiyJumpProb_succ]
    have hint : ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu (e, i, y) * v) *
        ∑ r ∈ eiyRateSupport (e, i, y),
          eiyOffRate lam mu alpha nu (e, i, y) r *
            eiyJumpProb lam mu alpha nu n v r (e', i', y') = 0 := by
      trans ∫ _ in (0 : ℝ)..t, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hsum : ∑ r ∈ eiyRateSupport (e, i, y),
            eiyOffRate lam mu alpha nu (e, i, y) r *
              eiyJumpProb lam mu alpha nu n v r (e', i', y') = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hrate : eiyOffRate lam mu alpha nu (e, i, y) r = 0
          · rw [hrate, zero_mul]
          · have hne : eiyRateMatrix lam mu alpha nu (e, i, y) r ≠ 0 := by
              rw [eiyOffRate_def] at hrate
              split_ifs at hrate with h <;> simp_all
            have hle := add_isolated_le_of_eiyRateMatrix_ne_zero hne
            rw [eiyJumpProb_eq_zero_of_gt lam mu alpha nu n v (by omega), mul_zero]
        rw [hsum, mul_zero]
      · exact intervalIntegral.integral_zero
    rw [hint, mul_zero]

/-- Monotonicity and finite-range invariant of the total count $e + i + y$ along $n$ jumps:
$\delta^{(n)}_t(s, s') = 0$ unless $e + i + y \le e' + i' + y' \le e + i + y + n$. -/
theorem eiyJumpProb_eq_zero_of_total_outside (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t : ℝ) {s s' : ℕ × ℕ × ℕ},
      (eiyTotal s' < eiyTotal s ∨ eiyTotal s + n < eiyTotal s') →
        eiyJumpProb lam mu alpha nu n t s s' = 0
  | 0, t, s, s', hout => by
    rw [eiyJumpProb_zero]
    have hne : s' ≠ s := by intro h; subst h; omega
    simp [hne]
  | n + 1, t, s, s', hout => by
    rw [eiyJumpProb_succ]
    have hint : ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s' = 0 := by
      trans ∫ _ in (0 : ℝ)..t, (0 : ℝ)
      · refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hsum : ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s' = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hrate : eiyOffRate lam mu alpha nu s r = 0
          · rw [hrate, zero_mul]
          · have hne : eiyRateMatrix lam mu alpha nu s r ≠ 0 := by
              rw [eiyOffRate_def] at hrate
              split_ifs at hrate with h <;> simp_all
            rcases s with ⟨se, si, sy⟩
            rcases r with ⟨re, ri, ry⟩
            rcases s' with ⟨se', si', sy'⟩
            have hstep := total_le_of_eiyRateMatrix_ne_zero hne
            have hout' : eiyTotal (se', si', sy') < eiyTotal (re, ri, ry) ∨
                eiyTotal (re, ri, ry) + n < eiyTotal (se', si', sy') := by
              simp only [eiyTotal_apply] at hout ⊢
              omega
            rw [eiyJumpProb_eq_zero_of_total_outside lam mu alpha nu n v hout', mul_zero]
        rw [hsum, mul_zero]
      · exact intervalIntegral.integral_zero
    rw [hint, mul_zero]

theorem eiyJumpProb_eq_zero_of_notMem_box (lam mu alpha nu : ℝ) (n : ℕ) (t : ℝ)
    {s s' : ℕ × ℕ × ℕ} {B : ℕ} (hB : eiyTotal s + n ≤ B) (hs' : s' ∉ eiyStateBox B) :
    eiyJumpProb lam mu alpha nu n t s s' = 0 := by
  apply eiyJumpProb_eq_zero_of_total_outside lam mu alpha nu n t
  right
  by_contra hle
  exact hs' (mem_eiyStateBox_of_total_le (by omega))

/-! ### Backward and Forward Differential Equations for $\delta^{(n)}_t$ -/

private theorem hasDerivAt_exp_neg_mul (q t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(q * u))) (-q * Real.exp (-(q * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(q * u)) (-q) t := by
    have hmul : HasDerivAt (fun u : ℝ ↦ q * u) (q * 1) t := (hasDerivAt_id t).const_mul q
    simpa only [mul_one] using hmul.fun_neg
  convert h1.exp using 1; ring

private theorem hasDerivAt_exp_mul (q t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (q * u)) (q * Real.exp (q * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ q * u) (q * 1) t := (hasDerivAt_id t).const_mul q
  convert h1.exp using 1; ring

/-- Backward differential equation for $\delta^{(0)}_t(s, s')$. -/
theorem hasDerivAt_eiyJumpProb_zero (lam mu alpha nu : ℝ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u ↦ eiyJumpProb lam mu alpha nu 0 u s s')
      (-eiyExitRate lam mu alpha nu s * eiyJumpProb lam mu alpha nu 0 t s s') t := by
  simp only [eiyJumpProb_zero]
  split_ifs
  · exact hasDerivAt_exp_neg_mul (eiyExitRate lam mu alpha nu s) t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Backward differential equation for $\delta^{(n+1)}_t(s, s')$:
$\frac{d}{dt}\delta^{(n+1)}_t(s, s') = -q(s)\delta^{(n+1)}_t(s, s') +
\sum_{r \in \mathrm{eiyRateSupport}(s)} \tilde{Q}^+_{s, r} \delta^{(n)}_t(r, s')$. -/
theorem hasDerivAt_eiyJumpProb_succ (lam mu alpha nu : ℝ) (n : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    HasDerivAt (fun u ↦ eiyJumpProb lam mu alpha nu (n + 1) u s s')
      (-eiyExitRate lam mu alpha nu s * eiyJumpProb lam mu alpha nu (n + 1) t s s' +
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n t r s') t := by
  set q := eiyExitRate lam mu alpha nu s
  set g : ℝ → ℝ := fun v ↦ ∑ r ∈ eiyRateSupport s,
    eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s'
  have hg_cont : Continuous g :=
    continuous_finset_sum' _ fun r _ ↦
      continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu n r s')
  have hfg_cont : Continuous (fun v ↦ Real.exp (q * v) * g v) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
  have hexp := hasDerivAt_exp_neg_mul q t
  have hint : HasDerivAt (fun u ↦ ∫ v in (0 : ℝ)..u, Real.exp (q * v) * g v)
      (Real.exp (q * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfg_cont.intervalIntegrable 0 t)
      (hfg_cont.stronglyMeasurableAtFilter _ _) hfg_cont.continuousAt
  have hmul := hexp.fun_mul hint
  have hfun : (fun u ↦ Real.exp (-(q * u)) * ∫ v in (0 : ℝ)..u, Real.exp (q * v) * g v) =
      fun u ↦ eiyJumpProb lam mu alpha nu (n + 1) u s s' := by ext u; rfl
  rw [hfun] at hmul
  convert hmul using 1
  rw [eiyJumpProb_succ]
  have hcancel : Real.exp (-(q * t)) * Real.exp (q * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -q * (Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) + g t
      = -q * Real.exp (-(q * t)) * (∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) +
          (Real.exp (-(q * t)) * Real.exp (q * t)) * g t := by rw [hcancel]; ring
    _ = -q * Real.exp (-(q * t)) * (∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) +
          Real.exp (-(q * t)) * (Real.exp (q * t) * g t) := by ring

/-- One-dimensional integration-by-parts identity for the Duhamel integral:
for $I(t) = e^{-q t} \int_0^t e^{q v} g(v)\,dv$ with $g \in C^1$, one has
$I'(t) = e^{-q t} g(0) + e^{-q t} \int_0^t e^{q v} g'(v)\,dv$. -/
private theorem duhamel_deriv_eq_ibp {q t : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ v, HasDerivAt g (g' v) v) (hg'_cont : Continuous g') :
    -q * (Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) + g t =
      Real.exp (-(q * t)) * g 0 +
        Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g' v := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun v ↦ (hg v).continuousAt
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (q * u) * g u)
        (q * Real.exp (q * v) * g v + Real.exp (q * v) * g' v) v := fun v _ ↦
    (hasDerivAt_exp_mul q v).fun_mul (hg v)
  have hint1 : IntervalIntegrable (fun v ↦ q * Real.exp (q * v) * g v) MeasureTheory.volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hg_cont).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun v ↦ Real.exp (q * v) * g' v) MeasureTheory.volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hg'_cont).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : (∫ v in (0 : ℝ)..t, q * Real.exp (q * v) * g v) =
      q * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext v; ring
  rw [hpull, mul_zero, Real.exp_zero, one_mul] at hftc
  have hcancel : Real.exp (-(q * t)) * Real.exp (q * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    -q * (Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) + g t
      = Real.exp (-(q * t)) * (Real.exp (q * t) * g t -
          q * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) := by
        calc
          _ = -q * (Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g v) +
                (Real.exp (-(q * t)) * Real.exp (q * t)) * g t := by rw [hcancel, one_mul]
          _ = _ := by ring
    _ = Real.exp (-(q * t)) * (g 0 + ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g' v) := by
        congr 1; linarith
    _ = Real.exp (-(q * t)) * g 0 +
          Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) * g' v := by ring

/-- Forward differential equation for $\delta^{(n)}_t(s, s')$ (proved by induction via 1D
integration by parts):
$\frac{d}{dt} \delta^{(n+1)}_t(s, s') = -q(s') \delta^{(n+1)}_t(s, s') +
\sum_{w \in \mathrm{eiyInSupport}(s')} \delta^{(n)}_t(s, w) \tilde{Q}^+_{w, s'}$. -/
theorem hasDerivAt_eiyJumpProb_forward (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ),
      HasDerivAt (fun u ↦ eiyJumpProb lam mu alpha nu (n + 1) u s s')
        (-eiyExitRate lam mu alpha nu s' * eiyJumpProb lam mu alpha nu (n + 1) t s s' +
          ∑ w ∈ eiyInSupport s',
            eiyJumpProb lam mu alpha nu n t s w * eiyOffRate lam mu alpha nu w s') t
  | 0, t, s, s' => by
    have hback := hasDerivAt_eiyJumpProb_succ lam mu alpha nu 0 t s s'
    set g : ℝ → ℝ := fun v ↦ ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu 0 v r s'
    set g' : ℝ → ℝ := fun v ↦ -eiyExitRate lam mu alpha nu s' * g v
    have hg : ∀ v, HasDerivAt g (g' v) v := fun v ↦ by
      have hterm : ∀ r ∈ eiyRateSupport s,
          HasDerivAt (fun u ↦ eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu 0 u r s')
            (-eiyExitRate lam mu alpha nu s' *
              (eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu 0 v r s')) v := by
        intro r _
        by_cases hrs : r = s'
        · subst hrs
          convert (hasDerivAt_eiyJumpProb_zero lam mu alpha nu v r r).const_mul
            (eiyOffRate lam mu alpha nu s r) using 1; ring
        · have h0 : ∀ u, eiyJumpProb lam mu alpha nu 0 u r s' = 0 := fun u ↦ by
            simp [eiyJumpProb_zero, Ne.symm hrs]
          simp only [h0, mul_zero]
          exact hasDerivAt_const v 0
      convert HasDerivAt.fun_sum hterm using 1
      simp only [g', g, Finset.mul_sum]
    have hg'_cont : Continuous g' :=
      continuous_const.mul (continuous_finset_sum' _ fun r _ ↦
        continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu 0 r s'))
    have hibp := duhamel_deriv_eq_ibp (q := eiyExitRate lam mu alpha nu s) (t := t) hg hg'_cont
    have hg0 : g 0 = eiyOffRate lam mu alpha nu s s' := by
      simp only [g, eiyJumpProb_zero_time_zero, mul_ite, mul_one, mul_zero]
      by_cases hmem : s' ∈ eiyRateSupport s
      · rw [Finset.sum_eq_single s' (fun r _ hr ↦ by simp [Ne.symm hr])
          (fun h ↦ (h hmem).elim)]
        simp
      · rw [Finset.sum_eq_zero (fun r hr ↦ by
          have : s' ≠ r := fun h ↦ hmem (h ▸ hr)
          simp [this]), eiyOffRate_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu hmem]
    have hsum_in : ∑ w ∈ eiyInSupport s',
        eiyJumpProb lam mu alpha nu 0 t s w * eiyOffRate lam mu alpha nu w s' =
        Real.exp (-(eiyExitRate lam mu alpha nu s * t)) * eiyOffRate lam mu alpha nu s s' := by
      simp only [eiyJumpProb_zero, ite_mul, zero_mul]
      by_cases hmem : s ∈ eiyInSupport s'
      · rw [Finset.sum_eq_single s (fun w _ hw ↦ by simp [hw]) (fun h ↦ (h hmem).elim)]
        simp
      · rw [Finset.sum_eq_zero (fun w hw ↦ by
          have : w ≠ s := fun h ↦ hmem (h ▸ hw)
          simp [this]), eiyOffRate_eq_zero_of_notMem_eiyInSupport lam mu alpha nu hmem, mul_zero]
    convert hback using 1
    rw [eiyJumpProb_succ]
    change _ = -eiyExitRate lam mu alpha nu s *
      (Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) * g v) + g t
    rw [hibp, hg0, hsum_in]
    have hpull : (∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) * g' v) =
        -eiyExitRate lam mu alpha nu s' *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) * g v := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext v; simp only [g']; ring
    rw [hpull]; ring
  | n + 1, t, s, s' => by
    have hback := hasDerivAt_eiyJumpProb_succ lam mu alpha nu (n + 1) t s s'
    set g : ℝ → ℝ := fun v ↦ ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu (n + 1) v r s'
    set g' : ℝ → ℝ := fun v ↦ ∑ r ∈ eiyRateSupport s,
      eiyOffRate lam mu alpha nu s r *
        (-eiyExitRate lam mu alpha nu s' * eiyJumpProb lam mu alpha nu (n + 1) v r s' +
          ∑ w ∈ eiyInSupport s',
            eiyJumpProb lam mu alpha nu n v r w * eiyOffRate lam mu alpha nu w s')
    have hg : ∀ v, HasDerivAt g (g' v) v := fun v ↦
      HasDerivAt.fun_sum fun r _ ↦
        (hasDerivAt_eiyJumpProb_forward lam mu alpha nu n v r s').const_mul _
    have hg'_cont : Continuous g' :=
      continuous_finset_sum' _ fun r _ ↦ continuous_const.mul <|
        (continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu (n + 1) r s')).add
          (continuous_finset_sum' _ fun w _ ↦
            (continuous_eiyJumpProb lam mu alpha nu n r w).mul continuous_const)
    have hibp := duhamel_deriv_eq_ibp (q := eiyExitRate lam mu alpha nu s) (t := t) hg hg'_cont
    have hg0 : g 0 = 0 := by simp [g]
    convert hback using 1
    change _ = -eiyExitRate lam mu alpha nu s *
      (Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
        ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) * g v) + g t
    rw [hibp, hg0, mul_zero, zero_add]
    have hsplit : ∀ v, Real.exp (eiyExitRate lam mu alpha nu s * v) * g' v =
        (-eiyExitRate lam mu alpha nu s' *
          (Real.exp (eiyExitRate lam mu alpha nu s * v) * g v)) +
        ∑ w ∈ eiyInSupport s',
          (Real.exp (eiyExitRate lam mu alpha nu s * v) *
            ∑ r ∈ eiyRateSupport s,
              eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r w) *
            eiyOffRate lam mu alpha nu w s' := fun v ↦ by
      simp only [g', g, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := eiyRateSupport s) (t := eiyInSupport s')]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ by ring
      · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hsplit]
    have hintA : IntervalIntegrable
        (fun v ↦ -eiyExitRate lam mu alpha nu s' *
          (Real.exp (eiyExitRate lam mu alpha nu s * v) * g v))
        MeasureTheory.volume 0 t :=
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦
          continuous_const.mul
            (continuous_eiyJumpProb lam mu alpha nu (n + 1) r s')))).intervalIntegrable 0 t
    have hintB : ∀ w ∈ eiyInSupport s', IntervalIntegrable
        (fun v ↦ (Real.exp (eiyExitRate lam mu alpha nu s * v) *
          ∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r w) *
          eiyOffRate lam mu alpha nu w s')
        MeasureTheory.volume 0 t := fun w _ ↦
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦
          continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu n r w))).mul
        continuous_const).intervalIntegrable 0 t
    have hintB_sum := intervalIntegrable_finset_sum' (eiyInSupport s') hintB
    rw [intervalIntegral.integral_add hintA hintB_sum,
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum' (eiyInSupport s') hintB]
    simp_rw [intervalIntegral.integral_mul_const]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [eiyJumpProb_succ lam mu alpha nu (n + 1)]; ring
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [eiyJumpProb_succ lam mu alpha nu n]; ring

/-- Forward integral equation for $\delta^{(n+1)}_t(s, s')$. -/
theorem eiyJumpProb_forward_integral (lam mu alpha nu : ℝ) (n : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyJumpProb lam mu alpha nu (n + 1) t s s' =
      Real.exp (-(eiyExitRate lam mu alpha nu s' * t)) *
        ∫ u in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s' * u) *
          ∑ w ∈ eiyInSupport s',
            eiyJumpProb lam mu alpha nu n u s w * eiyOffRate lam mu alpha nu w s' := by
  set q' := eiyExitRate lam mu alpha nu s'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun v ↦ Real.exp (q' * v) * eiyJumpProb lam mu alpha nu (n + 1) v s s')
        (Real.exp (q' * u) * ∑ w ∈ eiyInSupport s',
          eiyJumpProb lam mu alpha nu n u s w * eiyOffRate lam mu alpha nu w s') u := fun u _ ↦ by
    convert (hasDerivAt_exp_mul q' u).fun_mul
      (hasDerivAt_eiyJumpProb_forward lam mu alpha nu n u s s') using 1
    ring
  have hint : IntervalIntegrable (fun u ↦ Real.exp (q' * u) *
      ∑ w ∈ eiyInSupport s', eiyJumpProb lam mu alpha nu n u s w * eiyOffRate lam mu alpha nu w s')
      MeasureTheory.volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finset_sum' _ fun w _ ↦
        (continuous_eiyJumpProb lam mu alpha nu n s w).mul continuous_const)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [eiyJumpProb_succ_zero_time, mul_zero, sub_zero] at hftc
  rw [hftc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Chapman–Kolmogorov Convolution for $\delta^{(n)}_t$ -/

/-- Discrete Chapman–Kolmogorov convolution identity:
$\delta^{(n)}_{t + u}(x, z) = \sum_{k=0}^n \sum_{y \in \mathrm{eiyStateBox}(e_x + i_x + y_x + n)}
\delta^{(k)}_t(x, y) \delta^{(n - k)}_u(y, z)$. -/
theorem eiyJumpProb_add (lam mu alpha nu : ℝ) :
    ∀ (n : ℕ) (t u : ℝ) (x z : ℕ × ℕ × ℕ) (B : ℕ), eiyTotal x + n ≤ B →
      eiyJumpProb lam mu alpha nu n (t + u) x z =
        ∑ k ∈ Finset.range (n + 1), ∑ y ∈ eiyStateBox B,
          eiyJumpProb lam mu alpha nu k t x y * eiyJumpProb lam mu alpha nu (n - k) u y z
  | 0, t, u, x, z, B, hB => by
    rw [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero]
    simp only [eiyJumpProb_zero]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      split_ifs
      · rw [← Real.exp_add]; congr 1; ring
      · rw [mul_zero]
    · intro y _ hy; simp [hy]
    · intro hx; exact (hx (mem_eiyStateBox_of_total_le (by omega))).elim
  | n + 1, t, u, x, z, B, hB => by
    set q := eiyExitRate lam mu alpha nu x
    set F : ℝ → ℝ := fun v ↦
      ∑ k ∈ Finset.range (n + 2), ∑ y ∈ eiyStateBox B,
        eiyJumpProb lam mu alpha nu k v x y * eiyJumpProb lam mu alpha nu (n + 1 - k) u y z
    set G : ℝ → ℝ := fun v ↦ eiyJumpProb lam mu alpha nu (n + 1) (v + u) x z
    have hF0 : F 0 = G 0 := by
      simp only [F, G, zero_add]
      rw [Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range (n + 1), ∑ y ∈ eiyStateBox B,
          eiyJumpProb lam mu alpha nu (k + 1) 0 x y *
            eiyJumpProb lam mu alpha nu (n + 1 - (k + 1)) u y z = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        rw [eiyJumpProb_succ_zero_time, zero_mul]
      rw [hrest, zero_add, Nat.sub_zero]
      simp only [eiyJumpProb_zero_time_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy])
        (fun hx ↦ (hx (mem_eiyStateBox_of_total_le (by omega))).elim)]
      simp
    have hG_deriv : ∀ v, HasDerivAt G
        (-q * G v + ∑ r ∈ eiyRateSupport x,
          eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu n (v + u) r z) v :=
      fun v ↦ by
        have hcomp := (hasDerivAt_eiyJumpProb_succ lam mu alpha nu n (v + u) x z).comp v
          ((hasDerivAt_id v).add_const u)
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    have hF_deriv : ∀ v, HasDerivAt F
        (-q * F v + ∑ r ∈ eiyRateSupport x,
          eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu n (v + u) r z) v := by
      intro v
      have hsum_deriv : HasDerivAt F
          (∑ k ∈ Finset.range (n + 2), ∑ y ∈ eiyStateBox B,
            (if k = 0 then -q * eiyJumpProb lam mu alpha nu 0 v x y
             else -q * eiyJumpProb lam mu alpha nu k v x y +
               ∑ r ∈ eiyRateSupport x,
                 eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu (k - 1) v r y) *
            eiyJumpProb lam mu alpha nu (n + 1 - k) u y z) v := by
        refine HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
        cases k with
        | zero =>
          simpa using (hasDerivAt_eiyJumpProb_zero lam mu alpha nu v x y).mul_const _
        | succ k =>
          simpa using (hasDerivAt_eiyJumpProb_succ lam mu alpha nu k v x y).mul_const _
      convert hsum_deriv using 1
      have hsplit : (∑ k ∈ Finset.range (n + 2), ∑ y ∈ eiyStateBox B,
          (if k = 0 then -q * eiyJumpProb lam mu alpha nu 0 v x y
           else -q * eiyJumpProb lam mu alpha nu k v x y +
             ∑ r ∈ eiyRateSupport x,
               eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu (k - 1) v r y) *
          eiyJumpProb lam mu alpha nu (n + 1 - k) u y z) =
          -q * F v +
          ∑ r ∈ eiyRateSupport x, eiyOffRate lam mu alpha nu x r *
            (∑ k ∈ Finset.range (n + 1), ∑ y ∈ eiyStateBox B,
              eiyJumpProb lam mu alpha nu k v r y *
                eiyJumpProb lam mu alpha nu (n - k) u y z) := by
        have hstep1 : ∀ k ∈ Finset.range (n + 2), ∀ y ∈ eiyStateBox B,
            (if k = 0 then -q * eiyJumpProb lam mu alpha nu 0 v x y
             else -q * eiyJumpProb lam mu alpha nu k v x y +
               ∑ r ∈ eiyRateSupport x,
                 eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu (k - 1) v r y) *
              eiyJumpProb lam mu alpha nu (n + 1 - k) u y z =
            (-q * (eiyJumpProb lam mu alpha nu k v x y *
              eiyJumpProb lam mu alpha nu (n + 1 - k) u y z)) +
            (if k = 0 then 0 else
              (∑ r ∈ eiyRateSupport x,
                eiyOffRate lam mu alpha nu x r * eiyJumpProb lam mu alpha nu (k - 1) v r y) *
                eiyJumpProb lam mu alpha nu (n + 1 - k) u y z) := fun k _ y _ ↦ by
          cases k with
          | zero => simp only [↓reduceIte, add_zero]; ring
          | succ k => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun y hy ↦ hstep1 k hk y hy]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Finset.sum_const_zero, add_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.add_sub_cancel]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        trans ∑ y ∈ eiyStateBox B, ∑ r ∈ eiyRateSupport x, ∑ k ∈ Finset.range (n + 1),
            eiyOffRate lam mu alpha nu x r *
              (eiyJumpProb lam mu alpha nu k v r y * eiyJumpProb lam mu alpha nu (n - k) u y z)
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
          rw [hsub]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
      rw [hsplit]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrate : eiyOffRate lam mu alpha nu x r = 0
      · simp [hrate]
      · have hne : eiyRateMatrix lam mu alpha nu x r ≠ 0 := by
          rw [eiyOffRate_def] at hrate
          split_ifs at hrate with h <;> simp_all
        have hr_le : eiyTotal r + n ≤ B := by
          rcases x with ⟨xe, xi, xy⟩
          rcases r with ⟨re, ri, ry⟩
          have := (total_le_of_eiyRateMatrix_ne_zero hne).2
          simp only [eiyTotal_apply] at hB ⊢; omega
        rw [eiyJumpProb_add lam mu alpha nu n v u r z B hr_le]
    have hzero : ∀ v, HasDerivAt (fun w ↦ Real.exp (q * w) * (G w - F w)) 0 v := fun v ↦ by
      convert (hasDerivAt_exp_mul q v).fun_mul ((hG_deriv v).sub (hF_deriv v)) using 1
      simp only [Pi.sub_apply]; ring
    have hconst := is_const_of_deriv_eq_zero (fun v ↦ (hzero v).differentiableAt)
      (fun v ↦ (hzero v).deriv) t 0
    rw [hF0, sub_self, mul_zero] at hconst
    exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (ne_of_gt (Real.exp_pos _)))

/-! ### Partial Sums $p^{(N)}_t$ and Exponential Polynomial Moment Bounds -/

/-- The at-most-$N$-jump transition probability
$p^{(N)}_t(s, s') = \sum_{n=0}^N \delta^{(n)}_t(s, s')$. -/
noncomputable def eiyPartialProb (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    (s s' : ℕ × ℕ × ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), eiyJumpProb lam mu alpha nu n t s s'

theorem eiyPartialProb_def (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu N t s s' =
      ∑ n ∈ Finset.range (N + 1), eiyJumpProb lam mu alpha nu n t s s' := by rfl

theorem eiyPartialProb_zero (lam mu alpha nu t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu 0 t s s' = eiyJumpProb lam mu alpha nu 0 t s s' := by
  simp [eiyPartialProb_def]

/-- Integral recursion for the partial sums $p^{(N+1)}_t$:
$p^{(N+1)}_t(s, s') = \delta^{(0)}_t(s, s') + e^{-q(s) t} \int_0^t e^{q(s) v}
\sum_{r \in \mathrm{eiyRateSupport}(s)} \tilde{Q}^+_{s, r} p^{(N)}_v(r, s')\,dv$. -/
theorem eiyPartialProb_succ_eq (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ) (s s' : ℕ × ℕ × ℕ) :
    eiyPartialProb lam mu alpha nu (N + 1) t s s' =
      eiyJumpProb lam mu alpha nu 0 t s s' +
        Real.exp (-(eiyExitRate lam mu alpha nu s * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp (eiyExitRate lam mu alpha nu s * v) *
            ∑ r ∈ eiyRateSupport s,
              eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s' := by
  rw [eiyPartialProb_def, Finset.sum_range_succ', add_comm]
  congr 1
  simp_rw [eiyJumpProb_succ, ← Finset.mul_sum]
  congr 1
  have hint : ∀ n ∈ Finset.range (N + 1),
      IntervalIntegrable (fun v ↦ Real.exp (eiyExitRate lam mu alpha nu s * v) *
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu n v r s')
        MeasureTheory.volume 0 t := fun n _ ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finset_sum' _ fun r _ ↦
        continuous_const.mul
          (continuous_eiyJumpProb lam mu alpha nu n r s'))).intervalIntegrable 0 t
  rw [← intervalIntegral_finset_sum' (Finset.range (N + 1)) hint]
  congr 1; ext v
  simp_rw [eiyPartialProb_def, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem eiyPartialProb_eq_zero_of_notMem_box (lam mu alpha nu : ℝ) (N : ℕ) (t : ℝ)
    {s s' : ℕ × ℕ × ℕ} {B : ℕ} (hB : eiyTotal s + N ≤ B) (hs' : s' ∉ eiyStateBox B) :
    eiyPartialProb lam mu alpha nu N t s s' = 0 := by
  rw [eiyPartialProb_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact eiyJumpProb_eq_zero_of_notMem_box lam mu alpha nu n t (by omega) hs'

/-- Uniform exponential polynomial moment bound for the finite partial sums $p^{(N)}_t$:
for every $k \in \mathbb{N}$, $N \in \mathbb{N}$, $t \ge 0$, and $B \ge e + i + y + N$,
$\sum_{s' \in \mathrm{eiyStateBox}(B)} p^{(N)}_t(s, s') W_k(s') \le e^{C_k t} W_k(s)$. -/
theorem sum_eiyPartialProb_mul_weight_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu) (k : ℕ) :
    ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → ∀ (s : ℕ × ℕ × ℕ) (B : ℕ), eiyTotal s + N ≤ B →
      ∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N t s s' * eiyWeight k s' ≤
        Real.exp (eiyWeightGrowth k lam nu * t) * eiyWeight k s
  | 0, t, ht, s, B, hB => by
    simp only [eiyPartialProb_zero, eiyJumpProb_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'])
      (fun hs ↦ (hs (mem_eiyStateBox_of_total_le (by omega))).elim)]
    simp only [↓reduceIte]
    have hq := eiyExitRate_nonneg hlam hmu halpha hnu s
    have hC := eiyWeightGrowth_nonneg k hlam hnu
    have hexp : Real.exp (-(eiyExitRate lam mu alpha nu s * t)) ≤
        Real.exp (eiyWeightGrowth k lam nu * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_right hexp (le_of_lt (eiyWeight_pos k s))
  | N + 1, t, ht, s, B, hB => by
    set q := eiyExitRate lam mu alpha nu s
    set C := eiyWeightGrowth k lam nu
    have hint : ∀ s' ∈ eiyStateBox B, IntervalIntegrable
        (fun v ↦ Real.exp (q * v) *
          (∑ r ∈ eiyRateSupport s,
            eiyOffRate lam mu alpha nu s r * eiyPartialProb lam mu alpha nu N v r s') *
          eiyWeight k s') MeasureTheory.volume 0 t := fun s' _ ↦
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_finset_sum' _ fun r _ ↦ continuous_const.mul
          (continuous_finset_sum' _ fun n _ ↦
            continuous_eiyJumpProb lam mu alpha nu n r s'))).mul
        continuous_const).intervalIntegrable 0 t
    have hstep : ∑ s' ∈ eiyStateBox B,
        eiyPartialProb lam mu alpha nu (N + 1) t s s' * eiyWeight k s' =
        Real.exp (-(q * t)) * eiyWeight k s +
        Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
          ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N v r s' * eiyWeight k s') := by
      simp_rw [eiyPartialProb_succ_eq, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [eiyJumpProb_zero, ite_mul, zero_mul]
        rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'])
          (fun hs ↦ (hs (mem_eiyStateBox_of_total_le (by omega))).elim)]
        simp only [↓reduceIte]; rfl
      · simp_rw [mul_assoc, ← Finset.mul_sum, ← intervalIntegral.integral_mul_const]
        congr 1
        rw [← intervalIntegral_finset_sum' (eiyStateBox B) hint]
        congr 1; ext v
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hstep]
    have hbound : ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N v r s' * eiyWeight k s') ≤
        ∫ v in (0 : ℝ)..t, (q + C) * Real.exp ((q + C) * v) * eiyWeight k s := by
      refine intervalIntegral.integral_mono_on ht ?_ ?_ fun v hv ↦ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_finset_sum' _ fun r _ ↦ continuous_const.mul
            (continuous_finset_sum' _ fun s' _ ↦
              (continuous_finset_sum' _ fun n _ ↦
                continuous_eiyJumpProb lam mu alpha nu n r s').mul
                continuous_const))).intervalIntegrable 0 t
      · exact ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          continuous_const).intervalIntegrable 0 t
      · have hinner : ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
            (∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N v r s' * eiyWeight k s') ≤
            (q + C) * (Real.exp (C * v) * eiyWeight k s) := by
          calc
            _ ≤ ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
                (Real.exp (C * v) * eiyWeight k r) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              by_cases hrate : eiyOffRate lam mu alpha nu s r = 0
              · simp [hrate]
              · have hne : eiyRateMatrix lam mu alpha nu s r ≠ 0 := by
                  rw [eiyOffRate_def] at hrate; split_ifs at hrate with h <;> simp_all
                have hrB : eiyTotal r + N ≤ B := by
                  rcases s with ⟨se, si, sy⟩
                  rcases r with ⟨re, ri, ry⟩
                  have := (total_le_of_eiyRateMatrix_ne_zero hne).2
                  simp only [eiyTotal_apply] at hB ⊢; omega
                exact mul_le_mul_of_nonneg_left
                  (sum_eiyPartialProb_mul_weight_le hlam hmu halpha hnu k N hv.1 r B hrB)
                  (eiyOffRate_nonneg hlam hmu halpha hnu s r)
            _ = Real.exp (C * v) *
                ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r * eiyWeight k r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ ≤ Real.exp (C * v) * ((q + C) * eiyWeight k s) :=
              mul_le_mul_of_nonneg_left
                (sum_eiyOffRate_mul_eiyWeight_le hlam hnu k s)
                (le_of_lt (Real.exp_pos _))
            _ = (q + C) * (Real.exp (C * v) * eiyWeight k s) := by ring
        calc
          Real.exp (q * v) * _
              ≤ Real.exp (q * v) * ((q + C) * (Real.exp (C * v) * eiyWeight k s)) :=
            mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.exp_pos _))
          _ = (q + C) * (Real.exp (q * v) * Real.exp (C * v)) * eiyWeight k s := by ring
          _ = (q + C) * Real.exp ((q + C) * v) * eiyWeight k s := by
            rw [← Real.exp_add, ← add_mul]
    have heval : ∫ v in (0 : ℝ)..t, (q + C) * Real.exp ((q + C) * v) * eiyWeight k s =
        (Real.exp ((q + C) * t) - 1) * eiyWeight k s := by
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u ↦ Real.exp ((q + C) * u) * eiyWeight k s)
            ((q + C) * Real.exp ((q + C) * v) * eiyWeight k s) v := fun v _ ↦
        (hasDerivAt_exp_mul (q + C) v).mul_const (eiyWeight k s)
      have hc : IntervalIntegrable (fun v ↦ (q + C) * Real.exp ((q + C) * v) * eiyWeight k s)
          MeasureTheory.volume 0 t :=
        ((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          continuous_const).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc
      rw [mul_zero, Real.exp_zero, one_mul] at hftc
      linarith
    have hcalc : Real.exp (-(q * t)) * eiyWeight k s +
        Real.exp (-(q * t)) * ((Real.exp ((q + C) * t) - 1) * eiyWeight k s) =
        Real.exp (C * t) * eiyWeight k s := by
      calc
        _ = (Real.exp (-(q * t)) * Real.exp ((q + C) * t)) * eiyWeight k s := by ring
        _ = Real.exp (C * t) * eiyWeight k s := by
          rw [← Real.exp_add]; congr 2; ring
    have hstep_le : Real.exp (-(q * t)) * ∫ v in (0 : ℝ)..t, Real.exp (q * v) *
        ∑ r ∈ eiyRateSupport s, eiyOffRate lam mu alpha nu s r *
          (∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N v r s' * eiyWeight k s') ≤
        Real.exp (-(q * t)) * ((Real.exp ((q + C) * t) - 1) * eiyWeight k s) :=
      mul_le_mul_of_nonneg_left (hbound.trans_eq heval) (le_of_lt (Real.exp_pos (-(q * t))))
    linarith

/-- Sub-stochasticity of the partial sums $p^{(N)}_t$:
$\sum_{s' \in \mathrm{eiyStateBox}(B)} p^{(N)}_t(s, s') \le 1$. -/
theorem sum_eiyPartialProb_le_one {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℕ × ℕ × ℕ) (B : ℕ) (hB : eiyTotal s + N ≤ B) :
    ∑ s' ∈ eiyStateBox B, eiyPartialProb lam mu alpha nu N t s s' ≤ 1 := by
  have h := sum_eiyPartialProb_mul_weight_le hlam hmu halpha hnu 0 N ht s B hB
  simpa [eiyWeight_zero, eiyWeightGrowth_def] using h

/-- Strict positivity of a one-step jump probability $\delta^{(1)}_t(s, s')$ whenever $t > 0$
and the direct off-diagonal transition rate $\tilde{Q}^+_{s, s'} > 0$. -/
theorem eiyJumpProb_one_pos {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (hnu : 0 ≤ nu)
    {t : ℝ} (ht : 0 < t) {s s' : ℕ × ℕ × ℕ}
    (hrate : 0 < eiyOffRate lam mu alpha nu s s') :
    0 < eiyJumpProb lam mu alpha nu 1 t s s' := by
  rw [eiyJumpProb_succ]
  refine mul_pos (Real.exp_pos _) ?_
  have hmem : s' ∈ eiyRateSupport s := by
    by_contra h
    rw [eiyOffRate_eq_zero_of_notMem_eiyRateSupport lam mu alpha nu h] at hrate
    exact lt_irrefl _ hrate
  have hcont : Continuous (fun v : ℝ ↦ Real.exp (eiyExitRate lam mu alpha nu s * v) *
      ∑ r ∈ eiyRateSupport s,
        eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu 0 v r s') :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finset_sum' _ fun r _ ↦
        continuous_const.mul (continuous_eiyJumpProb lam mu alpha nu 0 r s'))
  refine intervalIntegral.integral_pos ht hcont.continuousOn (fun v hv ↦ ?_) ⟨t / 2, ?_, ?_⟩
  · refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg fun r _ ↦ ?_)
    exact mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
      (eiyJumpProb_nonneg hlam hmu halpha hnu 0 hv.1.le r s')
  · constructor <;> linarith
  · refine mul_pos (Real.exp_pos _) ?_
    have hterm : 0 < eiyOffRate lam mu alpha nu s s' *
        eiyJumpProb lam mu alpha nu 0 (t / 2) s' s' := by
      simp only [eiyJumpProb_zero, ↓reduceIte]
      exact mul_pos hrate (Real.exp_pos _)
    have hle : eiyOffRate lam mu alpha nu s s' * eiyJumpProb lam mu alpha nu 0 (t / 2) s' s' ≤
        ∑ r ∈ eiyRateSupport s,
          eiyOffRate lam mu alpha nu s r * eiyJumpProb lam mu alpha nu 0 (t / 2) r s' :=
      Finset.single_le_sum (f := fun r ↦ eiyOffRate lam mu alpha nu s r *
        eiyJumpProb lam mu alpha nu 0 (t / 2) r s')
        (fun r _ ↦ mul_nonneg (eiyOffRate_nonneg hlam hmu halpha hnu s r)
          (eiyJumpProb_nonneg hlam hmu halpha hnu 0 (by linarith) r s')) hmem
    linarith

end Papers.arxiv_2403_18875

end
