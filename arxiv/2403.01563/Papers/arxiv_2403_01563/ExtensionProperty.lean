module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Analytic and Combinatorial Foundation for the Extension Property of `arXiv:2403.01563v1`

This module proves the deterministic double-counting identities, binary-entropy estimates,
binomial lower bounds, and asymptotic union-bound estimates underlying the proof of the extension
property $\mathscr{P}(\alpha, t)$ for *The $k$-representation number of the random graph*
(`arXiv:2403.01563v1`) under standard Lean axioms:

- Star double-counting identity (`sum_card_extNeighborsAdj`) and expectation relation
  (`s_mul_omegaExt`), together with the deterministic propagation of two-sided concentration from
  $W_{S,x}^j$ to $W_S^j$ (`inPM_extNeighbors_of_extNeighborsAdj`) and boundary vanishing when
  $s = 0$ or $j = 0$ (`extNeighborsAdj_eq_empty_of_zero`).
- Binary-entropy lower bound for binomial probabilities (`fact7_3_choose_entropy`) via the
  maximum-term argument on $(p + (1 - p))^s$, valid for all $0 \le j \le s$ ($s \ge 1$).
- Quadratic lower bound on the shifted binary entropy (`fact7_4_binEntropy_sub_one_ge`):
  $H(\frac{1}{2} + \beta) - 1 \ge -4\beta^2$ for all $\beta \in [0, \frac{1}{2}]$, proved via an
  inflection-point split into convex and concave regimes.
- Lower bounds on $\binom{s-1}{j-1} 2^{-s}$ and $\binom{s}{j} 2^{-s}$ (`claim7_1_binomial_lower`,
  `choose_div_two_pow_ge_of_le_constC_log`) and asymptotic union-bound inequalities
  (`t_le_constC_log_sq`, `eventually_union_bound_exp`, `eventually_union_bound_prop7_2`).

## Main declarations

- `Papers.«arxiv-2403.01563».sum_card_extNeighborsAdj`,
  `Papers.«arxiv-2403.01563».s_mul_omegaExt`,
  `Papers.«arxiv-2403.01563».inPM_extNeighbors_of_extNeighborsAdj`,
  `Papers.«arxiv-2403.01563».extNeighborsAdj_eq_empty_of_zero`.
- `Papers.«arxiv-2403.01563».fact7_3_choose_entropy`,
  `Papers.«arxiv-2403.01563».fact7_4_binEntropy_sub_one_ge`.
- `Papers.«arxiv-2403.01563».t_le_constC_log_sq`,
  `Papers.«arxiv-2403.01563».choose_div_two_pow_ge_of_le_constC_log`,
  `Papers.«arxiv-2403.01563».claim7_1_binomial_lower`.
- `Papers.«arxiv-2403.01563».eventually_union_bound_exp`,
  `Papers.«arxiv-2403.01563».eventually_union_bound_prop7_2`.

## Source correspondence

- `Section6.tex`: `\label{eqn: countjstars}`,
  `\label{eqn: expjstarcount}`, `\label{eqn: expjstarcount1}`.
- `Section7.tex`: `\label{thm: binomialinequality}`,
  `\label{thm: entropyfact}`, `\label{thm: entropy2}`, `\label{eqn: Prop7.3}`.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset Real SimpleGraph

/-! ### 1. Star Double-Counting and Expectation Identities -/

/-- Star double-counting identity: $j |W_S^j| = \sum_{x \in S} |W_{S, x}^j|$. -/
theorem sum_card_extNeighborsAdj {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (j : ℕ) :
    j * (extNeighbors G S j).card = ∑ x ∈ S, (extNeighborsAdj G S x j).card := by
  classical
  have hterm : ∀ x ∈ S, (extNeighborsAdj G S x j).card =
      ∑ v ∈ extNeighbors G S j, if G.Adj v x then 1 else 0 := by
    intro x _
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [mem_extNeighborsAdj_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ v ∈ extNeighbors G S j,
      (∑ x ∈ S, if G.Adj v x then 1 else 0) = j := by
    intro v hv
    rw [← Finset.card_filter, ← inducedDeg_eq_card_filter]
    exact (mem_extNeighbors_iff.mp hv).2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Identity $s \binom{s - 1}{j - 1} = j \binom{s}{j}$ for positive integers $s, j$. -/
private theorem mul_choose_pred_eq {s j : ℕ} (hs : 1 ≤ s) (hj : 1 ≤ j) :
    s * (s - 1).choose (j - 1) = j * s.choose j := by
  cases s with
  | zero => omega
  | succ s' =>
    cases j with
    | zero => omega
    | succ j' =>
      simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq s' j'

/-- Expectation relation $s \omega_s^j = j \mu_s^j$ for $s \ge 1$ and $j \ge 1$. -/
theorem s_mul_omegaExt (n s j : ℕ) (hs : 1 ≤ s) (hj : 1 ≤ j) :
    (s : ℝ) * omegaExt n s j = (j : ℝ) * muExt n s j := by
  rw [omegaExt_def, muExt_def]
  have hs0 : s ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  by_cases hns : n < s
  · simp [hns]
  · simp only [hns, hs0, hj0, or_self, ↓reduceIte]
    have hch : (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) = (j : ℝ) * (s.choose j : ℝ) := by
      exact_mod_cast mul_choose_pred_eq hs hj
    calc (s : ℝ) * ((((n - s : ℕ) : ℝ) * ((s - 1).choose (j - 1) : ℝ)) * (2 : ℝ) ^ (-(s : ℝ)))
        = ((n - s : ℕ) : ℝ) * ((s : ℝ) * ((s - 1).choose (j - 1) : ℝ)) * (2 : ℝ) ^ (-(s : ℝ)) := by
          ring
      _ = ((n - s : ℕ) : ℝ) * ((j : ℝ) * (s.choose j : ℝ)) * (2 : ℝ) ^ (-(s : ℝ)) := by rw [hch]
      _ = (j : ℝ) * ((((n - s : ℕ) : ℝ) * (s.choose j : ℝ)) * (2 : ℝ) ^ (-(s : ℝ))) := by ring

/-- When $s = 0$ or $j = 0$, every $W_{S,x}^j$ with $x \in S$ and $|S| = s$ is empty. -/
theorem extNeighborsAdj_eq_empty_of_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset V} {s j : ℕ} {x : V} (hS : S.card = s) (hx : x ∈ S) (h0 : s = 0 ∨ j = 0) :
    extNeighborsAdj G S x j = ∅ := by
  classical
  rcases h0 with rfl | rfl
  · rw [Finset.card_eq_zero.mp hS] at hx
    exact (Finset.notMem_empty x hx).elim
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_extNeighborsAdj_iff, mem_extNeighbors_iff] at hv
    have hdeg : (S.filter (G.Adj v)).card = 0 := by
      rw [← inducedDeg_eq_card_filter]
      exact hv.1.2
    have hmem : x ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hx, hv.2⟩
    rw [Finset.card_eq_zero.mp hdeg] at hmem
    exact Finset.notMem_empty x hmem

/-- Deterministic propagation of relative concentration from $W_{S,x}^j$ to $W_S^j$ when
$s \ge 1$ and $j \ge 1$. -/
theorem inPM_extNeighbors_of_extNeighborsAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset V} {n s j : ℕ} {δ : ℝ} (hS : S.card = s) (hs : 1 ≤ s) (hj : 1 ≤ j)
    (h : ∀ x ∈ S, InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
      (δ * omegaExt n s j)) :
    InPM ((extNeighbors G S j).card : ℝ) (muExt n s j) (δ * muExt n s j) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hsum : (j : ℝ) * ((extNeighbors G S j).card : ℝ) =
      ∑ x ∈ S, ((extNeighborsAdj G S x j).card : ℝ) := by
    exact_mod_cast sum_card_extNeighborsAdj G S j
  have hlo : (s : ℝ) * (omegaExt n s j - δ * omegaExt n s j) ≤
      ∑ x ∈ S, ((extNeighborsAdj G S x j).card : ℝ) := by
    calc (s : ℝ) * (omegaExt n s j - δ * omegaExt n s j)
        = ∑ _x ∈ S, (omegaExt n s j - δ * omegaExt n s j) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS]
      _ ≤ ∑ x ∈ S, ((extNeighborsAdj G S x j).card : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ (inPM_iff.mp (h x hx)).1
  have hhi : ∑ x ∈ S, ((extNeighborsAdj G S x j).card : ℝ) ≤
      (s : ℝ) * (omegaExt n s j + δ * omegaExt n s j) := by
    calc ∑ x ∈ S, ((extNeighborsAdj G S x j).card : ℝ)
        ≤ ∑ _x ∈ S, (omegaExt n s j + δ * omegaExt n s j) :=
          Finset.sum_le_sum fun x hx ↦ (inPM_iff.mp (h x hx)).2
      _ = (s : ℝ) * (omegaExt n s j + δ * omegaExt n s j) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS]
  have hrel := s_mul_omegaExt n s j hs hj
  rw [inPM_iff]
  constructor
  · have h1 : (j : ℝ) * (muExt n s j - δ * muExt n s j) ≤
        (j : ℝ) * ((extNeighbors G S j).card : ℝ) := by
      rw [hsum]
      have heq : (j : ℝ) * (muExt n s j - δ * muExt n s j) =
          (s : ℝ) * (omegaExt n s j - δ * omegaExt n s j) := by
        linear_combination -(1 - δ) * hrel
      linarith
    exact le_of_mul_le_mul_left h1 hjpos
  · have h2 : (j : ℝ) * ((extNeighbors G S j).card : ℝ) ≤
        (j : ℝ) * (muExt n s j + δ * muExt n s j) := by
      rw [hsum]
      have heq : (j : ℝ) * (muExt n s j + δ * muExt n s j) =
          (s : ℝ) * (omegaExt n s j + δ * omegaExt n s j) := by
        linear_combination -(1 + δ) * hrel
      linarith
    exact le_of_mul_le_mul_left h2 hjpos

/-! ### 2. Binary-Entropy Binomial Lower Bound -/

/-- Monotonicity of binomial terms $a_k = \binom{s}{k} p^k (1 - p)^{s - k}$ around $p = j/s$. -/
private theorem binomial_term_le_max {s j : ℕ} (hs : 1 ≤ s) (hj0 : 0 < j) (hjs : j < s)
    {k : ℕ} (hk : k ≤ s) :
    let p : ℝ := (j : ℝ) / (s : ℝ)
    (s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k) ≤
      (s.choose j : ℝ) * p ^ j * (1 - p) ^ (s - j) := by
  intro p
  set a : ℕ → ℝ := fun m ↦ (s.choose m : ℝ) * p ^ m * (1 - p) ^ (s - m)
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hj0) hspos
  have hp1 : p < 1 := (div_lt_one hspos).mpr (by exact_mod_cast hjs)
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hnonneg : ∀ m, 0 ≤ a m := fun m ↦ by
    dsimp [a]
    positivity
  have hstep : ∀ m, m < s →
      ((m + 1 : ℝ) * (1 - p)) * a (m + 1) = ((s - m : ℝ) * p) * a m := by
    intro m hm
    have hch : (s.choose (m + 1) : ℝ) * (m + 1 : ℝ) = (s.choose m : ℝ) * (s - m : ℝ) := by
      have hnat := Nat.choose_succ_right_eq s m
      have hsub : ((s - m : ℕ) : ℝ) = (s : ℝ) - (m : ℝ) := Nat.cast_sub hm.le
      have hcast : ((s.choose (m + 1) * (m + 1) : ℕ) : ℝ) =
          ((s.choose m * (s - m) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [hsub] at hcast
      exact hcast
    have hpow : (1 - p) * (1 - p) ^ (s - (m + 1)) = (1 - p) ^ (s - m) := by
      rw [← pow_succ', show s - (m + 1) + 1 = s - m by omega]
    dsimp [a]
    calc ((m + 1 : ℝ) * (1 - p)) * ((s.choose (m + 1) : ℝ) * p ^ (m + 1) *
            (1 - p) ^ (s - (m + 1)))
        = ((s.choose (m + 1) : ℝ) * (m + 1 : ℝ)) * (p * p ^ m) *
            ((1 - p) * (1 - p) ^ (s - (m + 1))) := by rw [pow_succ']; ring
      _ = ((s.choose m : ℝ) * (s - m : ℝ)) * (p * p ^ m) * (1 - p) ^ (s - m) := by
          rw [hch, hpow]
      _ = ((s - m : ℝ) * p) * ((s.choose m : ℝ) * p ^ m * (1 - p) ^ (s - m)) := by ring
  have hinc : ∀ m, m < j → a m ≤ a (m + 1) := by
    intro m hm
    have hms : m < s := lt_trans hm hjs
    have hcoef : (m + 1 : ℝ) * (1 - p) ≤ (s - m : ℝ) * p := by
      have hmj : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hm
      have h1 : (m + 1 : ℝ) * ((s : ℝ) - (j : ℝ)) ≤ ((s : ℝ) - (m : ℝ)) * (j : ℝ) := by
        nlinarith
      have h1mp_eq : 1 - p = ((s : ℝ) - (j : ℝ)) / (s : ℝ) := by
        dsimp [p]
        field_simp
      rw [h1mp_eq]
      dsimp [p]
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hspos.le
    have hmul : ((m + 1 : ℝ) * (1 - p)) * a m ≤ ((m + 1 : ℝ) * (1 - p)) * a (m + 1) := by
      rw [hstep m hms]
      exact mul_le_mul_of_nonneg_right hcoef (hnonneg m)
    exact le_of_mul_le_mul_left hmul (mul_pos (by positivity) h1mp)
  have hdec : ∀ m, j ≤ m → m < s → a (m + 1) ≤ a m := by
    intro m hjm hms
    have hcoef : (s - m : ℝ) * p ≤ (m + 1 : ℝ) * (1 - p) := by
      have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hjs' : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs.le
      have h1 : ((s : ℝ) - (m : ℝ)) * (j : ℝ) ≤ (m + 1 : ℝ) * ((s : ℝ) - (j : ℝ)) := by
        nlinarith [hspos, hjs']
      have h1mp_eq : 1 - p = ((s : ℝ) - (j : ℝ)) / (s : ℝ) := by
        dsimp [p]
        field_simp
      rw [h1mp_eq]
      dsimp [p]
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right h1 hspos.le
    have hmul : ((m + 1 : ℝ) * (1 - p)) * a (m + 1) ≤ ((m + 1 : ℝ) * (1 - p)) * a m := by
      rw [hstep m hms]
      exact mul_le_mul_of_nonneg_right hcoef (hnonneg m)
    exact le_of_mul_le_mul_left hmul (mul_pos (by positivity) h1mp)
  rcases le_total k j with hkj | hjk
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj
    have hstep_k : ∀ d, k + d ≤ j → a k ≤ a (k + d) := by
      intro d hd_le
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc]
        exact le_trans (ih (by omega)) (hinc (k + d) (by omega))
    simpa [← hd] using hstep_k d (by omega)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
    have hstep_j : ∀ d, j + d ≤ s → a (j + d) ≤ a j := by
      intro d hd_le
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc]
        exact le_trans (hdec (j + d) (by omega) (by omega)) (ih (by omega))
    simpa [← hd] using hstep_j d (by omega)

/-- Binary-entropy lower bound on binomial probabilities: for all $s \ge 1$ and $0 \le j \le s$,
$$\frac{\binom{s}{j}}{2^s} \ge \frac{1}{s + 1} 2^{s (H(j/s) - 1)},$$
where $H(p) = \mathrm{binEntropy}(p) / \log 2$. -/
theorem fact7_3_choose_entropy {s j : ℕ} (hs : 1 ≤ s) (hj : j ≤ s) :
    (1 / (s + 1 : ℝ)) *
      (2 : ℝ) ^ ((s : ℝ) * (Real.binEntropy ((j : ℝ) / (s : ℝ)) / Real.log 2 - 1)) ≤
    (s.choose j : ℝ) / (2 : ℝ) ^ s := by
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ (-(s : ℝ)) = 1 / (2 : ℝ) ^ s := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
  · simp only [Nat.cast_zero, zero_div, Real.binEntropy_zero, zero_div, zero_sub, mul_neg, mul_one,
      Nat.choose_zero_right, Nat.cast_one, h2pow]
    have hle : (1 / ((s : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ s by positivity]
  · rcases eq_or_lt_of_le hj with hjs_eq | hjs
    · subst hjs_eq
      rw [div_self hspos.ne', Real.binEntropy_one, zero_div, zero_sub, mul_neg, mul_one,
        Nat.choose_self, Nat.cast_one, h2pow]
      have hle : (1 / ((j : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ j by positivity]
    · set p : ℝ := (j : ℝ) / (s : ℝ)
      have hp0 : 0 < p := div_pos (by exact_mod_cast hj0) hspos
      have hp1 : p < 1 := (div_lt_one hspos).mpr (by exact_mod_cast hjs)
      have h1mp : 0 < 1 - p := sub_pos.mpr hp1
      have hbinom : (1 : ℝ) = ∑ k ∈ Finset.range (s + 1),
          (s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k) := by
        have h := add_pow p (1 - p) s
        rw [add_sub_cancel, one_pow] at h
        refine Eq.trans h (Finset.sum_congr rfl fun k _ ↦ by ring)
      have hsum_le : (1 : ℝ) ≤
          ((s : ℝ) + 1) * ((s.choose j : ℝ) * p ^ j * (1 - p) ^ (s - j)) := by
        calc (1 : ℝ) = ∑ k ∈ Finset.range (s + 1),
              (s.choose k : ℝ) * p ^ k * (1 - p) ^ (s - k) := hbinom
          _ ≤ ∑ _k ∈ Finset.range (s + 1),
              (s.choose j : ℝ) * p ^ j * (1 - p) ^ (s - j) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact binomial_term_le_max hs hj0 hjs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          _ = ((s : ℝ) + 1) * ((s.choose j : ℝ) * p ^ j * (1 - p) ^ (s - j)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
      have hterm_pos : 0 < p ^ j * (1 - p) ^ (s - j) := by positivity
      have hlog_term : Real.log (p ^ j * (1 - p) ^ (s - j)) = -(s : ℝ) * Real.binEntropy p := by
        rw [Real.log_mul (pow_ne_zero _ hp0.ne') (pow_ne_zero _ h1mp.ne'),
          Real.log_pow, Real.log_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.negMulLog_def]
        dsimp only
        have hsub : ((s - j : ℕ) : ℝ) = (s : ℝ) - (j : ℝ) := Nat.cast_sub hjs.le
        have hsp : (s : ℝ) * p = (j : ℝ) := mul_div_cancel₀ _ hspos.ne'
        have hs1mp : (s : ℝ) * (1 - p) = (s : ℝ) - (j : ℝ) := by
          rw [mul_sub, mul_one, hsp]
        rw [hsub]
        linear_combination -hsp * Real.log p - hs1mp * Real.log (1 - p)
      have hexp_eq : p ^ j * (1 - p) ^ (s - j) = Real.exp (-(s : ℝ) * Real.binEntropy p) := by
        rw [← hlog_term, Real.exp_log hterm_pos]
      have hrpow_eq : (2 : ℝ) ^ ((s : ℝ) * (Real.binEntropy p / Real.log 2 - 1)) =
          (p ^ j * (1 - p) ^ (s - j))⁻¹ / (2 : ℝ) ^ s := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hexp_eq, ← Real.exp_neg,
          neg_mul, neg_neg]
        have hexp_arg : Real.log 2 * ((s : ℝ) * (Real.binEntropy p / Real.log 2 - 1)) =
            (s : ℝ) * Real.binEntropy p - (s : ℝ) * Real.log 2 := by
          field_simp [hlog2.ne']
        rw [hexp_arg, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [hrpow_eq]
      have hdiv : 1 / ((s : ℝ) + 1) * (p ^ j * (1 - p) ^ (s - j))⁻¹ ≤ (s.choose j : ℝ) := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) + 1)]
        have h1 : (p ^ j * (1 - p) ^ (s - j))⁻¹ * (p ^ j * (1 - p) ^ (s - j)) ≤
            ((s.choose j : ℝ) * ((s : ℝ) + 1)) * (p ^ j * (1 - p) ^ (s - j)) := by
          rw [inv_mul_cancel₀ hterm_pos.ne']
          linarith
        exact le_of_mul_le_mul_right h1 hterm_pos
      calc (1 / ((s : ℝ) + 1)) * ((p ^ j * (1 - p) ^ (s - j))⁻¹ / (2 : ℝ) ^ s)
          = (1 / ((s : ℝ) + 1) * (p ^ j * (1 - p) ^ (s - j))⁻¹) / (2 : ℝ) ^ s := by ring
        _ ≤ (s.choose j : ℝ) / (2 : ℝ) ^ s :=
            div_le_div_of_nonneg_right hdiv (by positivity)

/-! ### 3. Quadratic Lower Bound on Binary Entropy -/

/-- Auxiliary function $f(\beta) = \mathrm{binEntropy}(\frac{1}{2} + \beta) / \log 2 - 1 + 4\beta^2$
for the quadratic lower bound on shifted binary entropy. -/
private noncomputable def entropyQuadAux (β : ℝ) : ℝ :=
  Real.binEntropy (1 / 2 + β) / Real.log 2 - 1 + 4 * β ^ 2

/-- First derivative candidate of `entropyQuadAux` on $(-\frac{1}{2}, \frac{1}{2})$. -/
private noncomputable def entropyQuadAux' (β : ℝ) : ℝ :=
  (Real.log (1 / 2 - β) - Real.log (1 / 2 + β)) / Real.log 2 + 8 * β

/-- Second derivative candidate of `entropyQuadAux` on $(-\frac{1}{2}, \frac{1}{2})$. -/
private noncomputable def entropyQuadAux'' (β : ℝ) : ℝ :=
  8 - 1 / (Real.log 2 * (1 / 4 - β ^ 2))

private theorem hasDerivAt_entropyQuadAux {β : ℝ} (hβ1 : -(1 / 2 : ℝ) < β) (hβ2 : β < 1 / 2) :
    HasDerivAt entropyQuadAux (entropyQuadAux' β) β := by
  have hp0 : 1 / 2 + β ≠ 0 := by linarith
  have hp1 : 1 / 2 + β ≠ 1 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.binEntropy (1 / 2 + x))
      (Real.log (1 - (1 / 2 + β)) - Real.log (1 / 2 + β)) β := by
    have hcomp := (Real.hasDerivAt_binEntropy hp0 hp1).comp β
      ((hasDerivAt_id β).const_add (1 / 2 : ℝ))
    simpa [Function.comp_def, mul_one] using hcomp
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.binEntropy (1 / 2 + x) / Real.log 2 - 1 + 4 * x ^ 2)
      ((Real.log (1 - (1 / 2 + β)) - Real.log (1 / 2 + β)) / Real.log 2 + 4 * (2 * β)) β := by
    have hdiv := h1.div_const (Real.log 2)
    have hsub := hdiv.sub_const (1 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (4 * (2 * β)) β := by
      simpa using ((hasDerivAt_pow 2 β).const_mul (4 : ℝ))
    exact hsub.fun_add hsq
  have heq : entropyQuadAux =
      fun x : ℝ ↦ Real.binEntropy (1 / 2 + x) / Real.log 2 - 1 + 4 * x ^ 2 := rfl
  rw [heq]
  convert h2 using 1
  have heq' : entropyQuadAux' β =
      (Real.log (1 / 2 - β) - Real.log (1 / 2 + β)) / Real.log 2 + 8 * β := rfl
  rw [heq']
  have hhalf : 1 - (1 / 2 + β) = 1 / 2 - β := by ring
  rw [hhalf]
  ring

private theorem hasDerivAt_entropyQuadAux' {β : ℝ} (hβ1 : -(1 / 2 : ℝ) < β) (hβ2 : β < 1 / 2) :
    HasDerivAt entropyQuadAux' (entropyQuadAux'' β) β := by
  have hm : 1 / 2 - β ≠ 0 := by linarith
  have hp : 1 / 2 + β ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 / 2 - x)) (-(1 / 2 - β)⁻¹) β := by
    have hsub := (hasDerivAt_id β).const_sub (1 / 2 : ℝ)
    simpa [Function.comp_def] using (Real.hasDerivAt_log hm).comp β hsub
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 / 2 + x)) ((1 / 2 + β)⁻¹) β := by
    have hadd := (hasDerivAt_id β).const_add (1 / 2 : ℝ)
    simpa [Function.comp_def] using (Real.hasDerivAt_log hp).comp β hadd
  have h3 := ((h1.fun_sub h2).div_const (Real.log 2)).fun_add
    (by simpa using (hasDerivAt_id β).const_mul (8 : ℝ))
  have heq' : entropyQuadAux' =
      fun x : ℝ ↦ (Real.log (1 / 2 - x) - Real.log (1 / 2 + x)) / Real.log 2 + 8 * x := rfl
  rw [heq']
  convert h3 using 1
  have heq'' : entropyQuadAux'' β = 8 - 1 / (Real.log 2 * (1 / 4 - β ^ 2)) := rfl
  rw [heq'']
  have hdiff : (1 / 4 : ℝ) - β ^ 2 = (1 / 2 - β) * (1 / 2 + β) := by ring
  have hdiff_ne : (1 / 4 : ℝ) - β ^ 2 ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero hm hp
  have hfrac : (1 / 2 - β)⁻¹ + (1 / 2 + β)⁻¹ = ((1 / 4 : ℝ) - β ^ 2)⁻¹ := by
    apply mul_right_cancel₀ hdiff_ne
    calc ((1 / 2 - β)⁻¹ + (1 / 2 + β)⁻¹) * ((1 / 4 : ℝ) - β ^ 2)
        = ((1 / 2 - β)⁻¹ + (1 / 2 + β)⁻¹) * ((1 / 2 - β) * (1 / 2 + β)) := by rw [hdiff]
      _ = ((1 / 2 - β)⁻¹ * (1 / 2 - β)) * (1 / 2 + β) +
            (1 / 2 - β) * ((1 / 2 + β)⁻¹ * (1 / 2 + β)) := by ring
      _ = 1 * (1 / 2 + β) + (1 / 2 - β) * 1 := by rw [inv_mul_cancel₀ hm, inv_mul_cancel₀ hp]
      _ = 1 := by ring
      _ = ((1 / 4 : ℝ) - β ^ 2)⁻¹ * ((1 / 4 : ℝ) - β ^ 2) := (inv_mul_cancel₀ hdiff_ne).symm
  have hdiv_eq : (-(1 / 2 - β)⁻¹ - (1 / 2 + β)⁻¹) / Real.log 2 =
      -(1 / (Real.log 2 * (1 / 4 - β ^ 2))) := by
    rw [show -(1 / 2 - β)⁻¹ - (1 / 2 + β)⁻¹ = -((1 / 2 - β)⁻¹ + (1 / 2 + β)⁻¹) by ring,
      hfrac, neg_div, div_eq_mul_inv, ← mul_inv_rev, one_div (Real.log 2 * (1 / 4 - β ^ 2))]
  rw [hdiv_eq]
  ring

/-- Quadratic lower bound on the shifted binary entropy:
$$H\!\left(\frac{1}{2} + \beta\right) - 1 \ge -4\beta^2 \qquad (0 \le \beta \le \tfrac{1}{2}).$$ -/
theorem fact7_4_binEntropy_sub_one_ge {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    -4 * β ^ 2 ≤ Real.binEntropy (1 / 2 + β) / Real.log 2 - 1 := by
  suffices h : 0 ≤ entropyQuadAux β by
    dsimp [entropyQuadAux] at h
    linarith
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have h2log2_gt : (1 : ℝ) < 2 * Real.log 2 := by linarith
  have hinv_lt : 1 / (2 * Real.log 2) < 1 := (div_lt_one (by linarith)).mpr h2log2_gt
  have hrad_pos : 0 < (1 - 1 / (2 * Real.log 2)) / 4 := by linarith
  have hrad_lt : (1 - 1 / (2 * Real.log 2)) / 4 < 1 / 4 := by
    have hpos : 0 < 1 / (2 * Real.log 2) := by positivity
    linarith
  set β₀ : ℝ := Real.sqrt ((1 - 1 / (2 * Real.log 2)) / 4)
  have hβ₀_pos : 0 < β₀ := Real.sqrt_pos.mpr hrad_pos
  have hβ₀_sq : β₀ ^ 2 = (1 - 1 / (2 * Real.log 2)) / 4 := Real.sq_sqrt hrad_pos.le
  have hβ₀_lt : β₀ < 1 / 2 := by
    have hsq : β₀ ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith
  have hinflect : 1 / 4 - β₀ ^ 2 = 1 / (8 * Real.log 2) := by
    rw [hβ₀_sq]
    field_simp [hlog2_pos.ne']
    ring
  have hf_cont : Continuous entropyQuadAux := by
    change Continuous (fun x : ℝ ↦ Real.binEntropy (1 / 2 + x) / Real.log 2 - 1 + 4 * x ^ 2)
    fun_prop
  have hf_zero : entropyQuadAux 0 = 0 := by
    dsimp [entropyQuadAux]
    have hhalf : (1 / 2 : ℝ) + 0 = 2⁻¹ := by norm_num
    rw [hhalf, Real.binEntropy_two_inv, div_self hlog2_pos.ne']
    ring
  have hf_half : entropyQuadAux (1 / 2) = 0 := by
    dsimp [entropyQuadAux]
    have hone : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hone, Real.binEntropy_one]
    ring
  have hderiv_eq : ∀ x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      deriv entropyQuadAux x = entropyQuadAux' x :=
    fun x hx ↦ (hasDerivAt_entropyQuadAux hx.1 hx.2).deriv
  have hf'_mono : MonotoneOn entropyQuadAux' (Set.Icc 0 β₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 β₀) ?_ ?_ ?_
    · refine ContinuousOn.add ?_ (by fun_prop)
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
      · refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
        linarith [hx.2]
      · refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
        linarith [hx.1]
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_entropyQuadAux' (by linarith [hx.1])
        (lt_trans hx.2 hβ₀_lt)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_entropyQuadAux' (by linarith [hx.1]) (lt_trans hx.2 hβ₀_lt)).deriv]
      dsimp [entropyQuadAux'']
      have hsq : x ^ 2 ≤ β₀ ^ 2 := by nlinarith [hx.1, hx.2]
      have hden_ge : 1 / (8 * Real.log 2) ≤ 1 / 4 - x ^ 2 := by linarith
      have hmul : 1 ≤ 8 * (Real.log 2 * (1 / 4 - x ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hden_ge (show (0 : ℝ) ≤ 8 * Real.log 2 by positivity)
        have hl : 8 * Real.log 2 * (1 / (8 * Real.log 2)) = 1 := by
          field_simp [hlog2_pos.ne']
        linarith
      have h8pos : (0 : ℝ) < 1 / (8 * Real.log 2) := by positivity
      have hdiv : 1 / (Real.log 2 * (1 / 4 - x ^ 2)) ≤ 8 := by
        rw [div_le_iff₀ (mul_pos hlog2_pos (by linarith))]
        linarith
      linarith
  have hf_mono : MonotoneOn entropyQuadAux (Set.Icc 0 β₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 β₀) hf_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_entropyQuadAux (by linarith [hx.1])
        (lt_trans hx.2 hβ₀_lt)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_entropyQuadAux (by linarith [hx.1]) (lt_trans hx.2 hβ₀_lt)).deriv]
      have h0 : entropyQuadAux' 0 = 0 := by
        dsimp [entropyQuadAux']
        ring
      rw [← h0]
      exact hf'_mono ⟨le_rfl, hβ₀_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  have hf_β₀_nonneg : 0 ≤ entropyQuadAux β₀ := by
    rw [← hf_zero]
    exact hf_mono ⟨le_rfl, hβ₀_pos.le⟩ ⟨hβ₀_pos.le, le_rfl⟩ hβ₀_pos.le
  rcases le_total β β₀ with hβ_le | hβ_ge
  · rw [← hf_zero]
    exact hf_mono ⟨le_rfl, hβ₀_pos.le⟩ ⟨hβ₀, hβ_le⟩ hβ₀
  · have hconc : ConcaveOn ℝ (Set.Icc β₀ (1 / 2)) entropyQuadAux := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc β₀ (1 / 2)) hf_cont.continuousOn ?_ ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_entropyQuadAux (by linarith [hx.1])
          hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hev : deriv entropyQuadAux =ᶠ[nhds x] entropyQuadAux' := by
          filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) from
            ⟨by linarith [hx.1], hx.2⟩)] with y hy
          exact hderiv_eq y hy
        have hd : HasDerivAt (deriv entropyQuadAux) (entropyQuadAux'' x) x :=
          (hasDerivAt_entropyQuadAux' (by linarith [hx.1]) hx.2).congr_of_eventuallyEq hev
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hev : deriv entropyQuadAux =ᶠ[nhds x] entropyQuadAux' := by
          filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) from
            ⟨by linarith [hx.1], hx.2⟩)] with y hy
          exact hderiv_eq y hy
        have hd : HasDerivAt (deriv entropyQuadAux) (entropyQuadAux'' x) x :=
          (hasDerivAt_entropyQuadAux' (by linarith [hx.1]) hx.2).congr_of_eventuallyEq hev
        change deriv (deriv entropyQuadAux) x ≤ 0
        rw [hd.deriv]
        dsimp [entropyQuadAux'']
        have hsq : β₀ ^ 2 < x ^ 2 := by nlinarith [hx.1, hβ₀_pos]
        have hden_pos : 0 < 1 / 4 - x ^ 2 := by nlinarith [hx.1, hx.2, hβ₀_pos]
        have hden_lt : 1 / 4 - x ^ 2 < 1 / (8 * Real.log 2) := by linarith
        have hmul : 8 * (Real.log 2 * (1 / 4 - x ^ 2)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hden_lt.le (show (0 : ℝ) ≤ 8 * Real.log 2 by positivity)
          have hl : 8 * Real.log 2 * (1 / (8 * Real.log 2)) = 1 := by
            field_simp [hlog2_pos.ne']
          linarith
        have hdiv : 8 ≤ 1 / (Real.log 2 * (1 / 4 - x ^ 2)) := by
          rw [le_div_iff₀ (mul_pos hlog2_pos hden_pos)]
          linarith
        linarith
    set a : ℝ := (1 / 2 - β) / (1 / 2 - β₀)
    set b : ℝ := (β - β₀) / (1 / 2 - β₀)
    have hden : 0 < 1 / 2 - β₀ := sub_pos.mpr hβ₀_lt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hβ₁) hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hβ_ge) hden.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_eq_one_iff_eq hden.ne']
      ring
    have hcomb : a * β₀ + b * (1 / 2 : ℝ) = β := by
      dsimp [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']
      ring
    have hineq := hconc.2 ⟨le_rfl, hβ₀_lt.le⟩ ⟨hβ₀_lt.le, le_rfl⟩ ha hb hab
    simp only [smul_eq_mul, hcomb, hf_half, mul_zero, add_zero] at hineq
    exact le_trans (mul_nonneg ha hf_β₀_nonneg) hineq

/-! ### 4. Parameter Bounds, Claim 7.1, and Union-Bound Asymptotics -/

/-- For $n \ge 3$, $\log n > 1$. -/
private theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) hexp

/-- Standing parameter consequences: under $n \ge 3$, $\varepsilon > 0$,
$(1 / \log n)^{1/2 - \varepsilon} \le \alpha$, and $t = \lfloor c \alpha^{-2} \log n \rfloor$,
we have $\alpha^{-2} \le \log n$ and $t \le c \log^2 n$. -/
theorem t_le_constC_log_sq {n t : ℕ} {ε α : ℝ} (hn : 3 ≤ n) (hε : 0 < ε)
    (hα₁ : (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α)
    (ht : t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊) :
    α ^ (-2 : ℤ) ≤ Real.log n ∧ (t : ℝ) ≤ constC * (Real.log n) ^ 2 := by
  have hlog_gt : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  have hinv_pos : 0 < 1 / Real.log n := by positivity
  have hinv_le : 1 / Real.log n ≤ 1 := (div_le_one hlog_pos).mpr hlog_gt.le
  have hα_ge : (1 / Real.log n) ^ (1 / 2 : ℝ) ≤ α :=
    le_trans (Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le (by linarith)) hα₁
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hinv_pos _) hα_ge
  have hsq : 1 / Real.log n ≤ α ^ 2 := by
    have hmul := mul_le_mul hα_ge hα_ge (Real.rpow_nonneg hinv_pos.le _) hα_pos.le
    rw [← Real.rpow_add hinv_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one, ← sq] at hmul
    exact hmul
  have hinv_sq : α ^ (-2 : ℤ) ≤ Real.log n := by
    rw [zpow_neg, zpow_two, ← sq, inv_le_comm₀ (pow_pos hα_pos 2) hlog_pos]
    simpa [one_div] using hsq
  have hreal_nonneg : 0 ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
    have hz : 0 ≤ α ^ (-2 : ℤ) := zpow_nonneg hα_pos.le _
    exact mul_nonneg (mul_nonneg constC_pos.le hz) hlog_pos.le
  have ht_le : (t : ℝ) ≤ constC * (Real.log n) ^ 2 := by
    rw [ht]
    calc (⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ : ℝ)
        ≤ constC * α ^ (-2 : ℤ) * Real.log n := Nat.floor_le hreal_nonneg
      _ ≤ constC * Real.log n * Real.log n := by
          gcongr
          exact constC_pos.le
      _ = constC * (Real.log n) ^ 2 := by ring
  exact ⟨hinv_sq, ht_le⟩

/-- Small-$s$ binomial lower bound: for $n \ge 1$, $s \le c \log n$, and $0 \le j \le s$,
$$\frac{\binom{s}{j}}{2^s} \ge n^{-1/5}.$$ -/
theorem choose_div_two_pow_ge_of_le_constC_log {n s j : ℕ} (hn : 1 ≤ n)
    (hs : (s : ℝ) ≤ constC * Real.log n) (hj : j ≤ s) :
    (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (s.choose j : ℝ) / (2 : ℝ) ^ s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hch : (1 : ℝ) ≤ (s.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h1 : (2 : ℝ) ^ (-(s : ℝ)) ≤ (s.choose j : ℝ) / (2 : ℝ) ^ s := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div]
    exact div_le_div_of_nonneg_right hch (by positivity)
  have h2 : (2 : ℝ) ^ (-(constC * Real.log n)) ≤ (2 : ℝ) ^ (-(s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hs)
  have h3 : (2 : ℝ) ^ (-(constC * Real.log n)) = (n : ℝ) ^ (-(1 / 100 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos]
    congr 1
    calc Real.log 2 * -(constC * Real.log n)
        = -(constC * Real.log 2) * Real.log n := by ring
      _ = -(1 / 100 : ℝ) * Real.log n := by rw [constC_mul_log_two]
      _ = Real.log n * -(1 / 100 : ℝ) := by ring
  have h4 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge (by norm_num)
  linarith

/-- Lower bound $\binom{s - 1}{j - 1} / 2^s \ge n^{-1/5}$ for all pairs $(s, j)$ satisfying
$(1')$ or $(2')$ (with the standing bound $j \le s$) once $n \ge n_1$. -/
theorem claim7_1_binomial_lower :
    ∃ n₁ : ℕ, ∀ ⦃n t s j : ℕ⦄ ⦃ε α : ℝ⦄,
      0 < ε → n₁ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α → α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      ((1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧ 1 ≤ j ∧ j ≤ s) ∨
        (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
          (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ) ∧ j ≤ s)) →
      (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s := by
  have ho : (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 / 25 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop,
      2 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 25 : ℝ) := by
    have hbound := ho.bound (show (0 : ℝ) < 1 / (2 * constC) by
      exact div_pos zero_lt_one (mul_pos two_pos constC_pos))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound,
      Filter.eventually_ge_atTop 3] with n hn_o hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn_o
    have hsq : (Real.log n) ^ (2 : ℝ) = (Real.log n) ^ (2 : ℕ) := Real.rpow_two _
    rw [hsq] at hn_o
    have hmul := mul_le_mul_of_nonneg_left hn_o (mul_nonneg zero_le_two constC_pos.le)
    have hcancel : 2 * constC * (1 / (2 * constC) * (n : ℝ) ^ (1 / 25 : ℝ)) =
        (n : ℝ) ^ (1 / 25 : ℝ) := by
      field_simp [constC_pos.ne']
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N 3, fun n t s j ε α hε hn hα₁ _ht_le_half ht hrange ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_gt : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : (0 : ℝ) < Real.log n := by linarith
  rcases hrange with ⟨hs1, hs_le, hj1, hj_le⟩ | ⟨hs_ge, hst, hj_lo, hj_hi, hj_le⟩
  · have hch : (1 : ℝ) ≤ ((s - 1).choose (j - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j - 1 ≤ s - 1)
    have h1 : (2 : ℝ) ^ (-(s : ℝ)) ≤ ((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div]
      exact div_le_div_of_nonneg_right hch (by positivity)
    have h2 : (2 : ℝ) ^ (-(constC * Real.log n)) ≤ (2 : ℝ) ^ (-(s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hs_le)
    have h3 : (2 : ℝ) ^ (-(constC * Real.log n)) = (n : ℝ) ^ (-(1 / 100 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos]
      congr 1
      calc Real.log 2 * -(constC * Real.log n)
          = -(constC * Real.log 2) * Real.log n := by ring
        _ = -(1 / 100 : ℝ) * Real.log n := by rw [constC_mul_log_two]
        _ = Real.log n * -(1 / 100 : ℝ) := by ring
    have h4 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge (by norm_num)
    linarith
  · have hs_pos_r : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (mul_pos constC_pos hlog_pos) hs_ge
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      subst hs_eq
      simp at hs_pos_r
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have hj_eq : j = 0 := by omega
      subst hj_eq
      simp at hj_lo
      linarith
    have hratio : ((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s =
        ((j : ℝ) / (s : ℝ)) * ((s.choose j : ℝ) / (2 : ℝ) ^ s) := by
      have hch : (s : ℝ) * ((s - 1).choose (j - 1) : ℝ) = (j : ℝ) * (s.choose j : ℝ) := by
        exact_mod_cast mul_choose_pred_eq hs1 hj1
      field_simp [hs_pos_r.ne']
      linarith
    set β : ℝ := (j : ℝ) / (s : ℝ) - 1 / 2
    have hβ_eq : (j : ℝ) / (s : ℝ) = 1 / 2 + β := by dsimp [β]; ring
    have hβ0 : 0 ≤ β := by
      dsimp [β]
      rw [sub_nonneg, le_div_iff₀ hs_pos_r]
      linarith
    have hβ1 : β ≤ 1 / 2 := by
      dsimp [β]
      have hjs : (j : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs_pos_r).mpr (by exact_mod_cast hj_le)
      linarith
    have hβ_α : β ≤ 2 * α := by
      dsimp [β]
      have hdiv : (j : ℝ) / (s : ℝ) ≤ 1 / 2 + 2 * α := (div_le_iff₀ hs_pos_r).mpr hj_hi
      linarith
    have hα_pos : 0 < α :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos zero_lt_one hlog_pos) _) hα₁
    have ht_real_le : (t : ℝ) ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
      rw [ht]
      exact Nat.floor_le (mul_nonneg (mul_nonneg constC_pos.le (zpow_nonneg hα_pos.le _))
        hlog_pos.le)
    have hparam := t_le_constC_log_sq hn3 hε hα₁ ht
    have hs1_le_t : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hst
    have h4β2s : 4 * β ^ 2 * (s : ℝ) ≤ 16 * constC * Real.log n := by
      have hβsq : 4 * β ^ 2 ≤ 16 * α ^ 2 := by nlinarith
      calc 4 * β ^ 2 * (s : ℝ)
          ≤ (16 * α ^ 2) * (t : ℝ) := by
            have hs_lt_t : (s : ℝ) ≤ (t : ℝ) := by linarith
            exact mul_le_mul hβsq hs_lt_t hs_pos_r.le (by positivity)
        _ ≤ (16 * α ^ 2) * (constC * α ^ (-2 : ℤ) * Real.log n) :=
            mul_le_mul_of_nonneg_left ht_real_le (by positivity)
        _ = 16 * constC * Real.log n * (α ^ 2 * α ^ (-2 : ℤ)) := by ring
        _ = 16 * constC * Real.log n := by
            rw [zpow_neg, zpow_two, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hα_pos.ne'), mul_one]
    have h2pow_ge : (n : ℝ) ^ (-(4 / 25 : ℝ)) ≤ (2 : ℝ) ^ ((s : ℝ) * (-4 * β ^ 2)) := by
      have hexp : -(16 * constC * Real.log n) ≤ (s : ℝ) * (-4 * β ^ 2) := by linarith
      have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      have heq : (2 : ℝ) ^ (-(16 * constC * Real.log n)) = (n : ℝ) ^ (-(4 / 25 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos]
        congr 1
        calc Real.log 2 * -(16 * constC * Real.log n)
            = -(16 * (constC * Real.log 2)) * Real.log n := by ring
          _ = -(16 * (1 / 100 : ℝ)) * Real.log n := by rw [constC_mul_log_two]
          _ = Real.log n * -(4 / 25 : ℝ) := by ring
      linarith
    have hstep1 : (1 / 2 : ℝ) * ((1 / ((s : ℝ) + 1)) * (n : ℝ) ^ (-(4 / 25 : ℝ))) ≤
        ((s - 1).choose (j - 1) : ℝ) / (2 : ℝ) ^ s := by
      rw [hratio]
      have hf73 := fact7_3_choose_entropy hs1 hj_le
      have hf74 := fact7_4_binEntropy_sub_one_ge hβ0 hβ1
      have hpow_ent : (2 : ℝ) ^ ((s : ℝ) * (-4 * β ^ 2)) ≤
          (2 : ℝ) ^ ((s : ℝ) * (Real.binEntropy ((j : ℝ) / (s : ℝ)) / Real.log 2 - 1)) := by
        rw [hβ_eq]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (mul_le_mul_of_nonneg_left hf74 hs_pos_r.le)
      have hch_ge : (1 / ((s : ℝ) + 1)) * (n : ℝ) ^ (-(4 / 25 : ℝ)) ≤
          (s.choose j : ℝ) / (2 : ℝ) ^ s := by
        calc (1 / ((s : ℝ) + 1)) * (n : ℝ) ^ (-(4 / 25 : ℝ))
            ≤ (1 / ((s : ℝ) + 1)) * (2 : ℝ) ^ ((s : ℝ) * (-4 * β ^ 2)) :=
              mul_le_mul_of_nonneg_left h2pow_ge (by positivity)
          _ ≤ (1 / ((s : ℝ) + 1)) *
                (2 : ℝ) ^ ((s : ℝ) * (Real.binEntropy ((j : ℝ) / (s : ℝ)) / Real.log 2 - 1)) :=
              mul_le_mul_of_nonneg_left hpow_ent (by positivity)
          _ ≤ (s.choose j : ℝ) / (2 : ℝ) ^ s := hf73
      have hjs_ge : (1 / 2 : ℝ) ≤ (j : ℝ) / (s : ℝ) := by linarith
      exact mul_le_mul hjs_ge hch_ge (by positivity) (by positivity)
    have h2s1_le : 2 * ((s : ℝ) + 1) ≤ (n : ℝ) ^ (1 / 25 : ℝ) := by
      have hN_n := hN n hnN
      linarith [hparam.2]
    have hfinal : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        (1 / 2 : ℝ) * ((1 / ((s : ℝ) + 1)) * (n : ℝ) ^ (-(4 / 25 : ℝ))) := by
      have hsplit : (n : ℝ) ^ (-(1 / 5 : ℝ)) =
          (n : ℝ) ^ (-(1 / 25 : ℝ)) * (n : ℝ) ^ (-(4 / 25 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        norm_num
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
      have hrhs : (1 / 2 : ℝ) * (1 / ((s : ℝ) + 1)) = (2 * ((s : ℝ) + 1))⁻¹ := by
        rw [one_div, one_div, ← mul_inv]
      rw [Real.rpow_neg hn_pos.le, hrhs]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn_pos _) (by positivity)).mpr h2s1_le
    exact le_trans hfinal hstep1

/-- General asymptotic union-bound inequality for Proposition 7.2: for any fixed $c_0 > 0$,
eventually for all $n$ and all $t \le c \log^2 n$,
$$t^3 \binom{n}{t} \cdot 2 \exp(-c_0 n^{2/5}) \le \tfrac{1}{2} \exp(-n^{1/5}).$$ -/
theorem eventually_union_bound_exp {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ n₀ : ℕ, ∀ ⦃n t : ℕ⦄, n₀ ≤ n → (t : ℝ) ≤ constC * (Real.log n) ^ 2 →
      (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-c₀ * (n : ℝ) ^ (2 / 5 : ℝ)) ≤
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
  have ho_log3 : (fun x : ℝ ↦ (Real.log x) ^ (3 : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x ^ (2 / 5 : ℝ)) := isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num)
  have ho_log2 : (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x ^ (1 : ℝ)) := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num)
  have ho_log1 : (fun x : ℝ ↦ (Real.log x) ^ (1 : ℝ)) =o[atTop]
      (fun x : ℝ ↦ x ^ (2 / 5 : ℝ)) := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num)
  have htend_15 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have htend_25 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
  have hev_t_le_n : ∀ᶠ n : ℕ in atTop, constC * (Real.log n) ^ 2 ≤ (n : ℝ) := by
    have hb := ho_log2.bound (show (0 : ℝ) < 1 / constC by exact div_pos zero_lt_one constC_pos)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.rpow_two, Real.rpow_one] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn constC_pos.le
    have hcancel : constC * (1 / constC * (n : ℝ)) = (n : ℝ) := by
      field_simp [constC_pos.ne']
    linarith
  have hev_1 : ∀ᶠ n : ℕ in atTop,
      constC * (Real.log n) ^ 3 ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) := by
    have hb := ho_log3.bound (div_pos hc₀ (mul_pos (by norm_num : (0 : ℝ) < 4) constC_pos))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbn
    have hcube : (Real.log n) ^ (3 : ℝ) = (Real.log n) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log n) 3
    rw [hcube] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn constC_pos.le
    have hcancel : constC * (c₀ / (4 * constC) * (n : ℝ) ^ (2 / 5 : ℝ)) =
        (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) := by
      field_simp [constC_pos.ne']
    linarith
  have hev_2 : ∀ᶠ n : ℕ in atTop,
      3 * Real.log n ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) := by
    have hb := ho_log1.bound (show (0 : ℝ) < c₀ / 12 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_one] at hbn
    linarith
  have hev_3 : ∀ᶠ n : ℕ in atTop,
      Real.log 4 ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) := by
    filter_upwards [htend_25.eventually_ge_atTop (4 * Real.log 4 / c₀)] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ c₀ / 4 by positivity)
    have hcancel : c₀ / 4 * (4 * Real.log 4 / c₀) = Real.log 4 := by
      field_simp [hc₀.ne']
    linarith
  have hev_4 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 5 : ℝ) ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) := by
    filter_upwards [htend_15.eventually_ge_atTop (4 / c₀),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsplit : (n : ℝ) ^ (2 / 5 : ℝ) = (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      norm_num
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn_pos.le (1 / 5 : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ c₀ / 4 by positivity)
    have hcancel : c₀ / 4 * (4 / c₀ * (n : ℝ) ^ (1 / 5 : ℝ)) = (n : ℝ) ^ (1 / 5 : ℝ) := by
      field_simp [hc₀.ne']
    linarith
  have hall : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ constC * (Real.log n) ^ 2 ≤ (n : ℝ) ∧
      constC * (Real.log n) ^ 3 ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) ∧
      3 * Real.log n ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) ∧
      Real.log 4 ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) ∧
      (n : ℝ) ^ (1 / 5 : ℝ) ≤ (c₀ / 4) * (n : ℝ) ^ (2 / 5 : ℝ) :=
    (Filter.eventually_ge_atTop 3).and
      (hev_t_le_n.and (hev_1.and (hev_2.and (hev_3.and hev_4))))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hall
  refine ⟨n₀, fun n t hn ht ↦ ?_⟩
  obtain ⟨hn3, ht_n, h1, h2, h3, h4⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) := le_trans ht ht_n
  have hch_le : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  have hpow_eq : (n : ℝ) ^ 3 * (n : ℝ) ^ t = Real.exp (((t : ℝ) + 3) * Real.log n) := by
    rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]
    congr 1
    push_cast
    ring
  have hpre : (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 ≤
      (1 / 2 : ℝ) * Real.exp (Real.log 4 + ((t : ℝ) + 3) * Real.log n) := by
    have h4eq : (1 / 2 : ℝ) * Real.exp (Real.log 4) = 2 := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [Real.exp_add, ← mul_assoc, h4eq, ← hpow_eq]
    have ht3 : (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_n 3
    have hmul : (t : ℝ) ^ 3 * (n.choose t : ℝ) ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ t :=
      mul_le_mul ht3 hch_le (Nat.cast_nonneg _) (by positivity)
    linarith
  have htlog : (t : ℝ) * Real.log n ≤ constC * (Real.log n) ^ 3 := by
    calc (t : ℝ) * Real.log n
        ≤ (constC * (Real.log n) ^ 2) * Real.log n := mul_le_mul_of_nonneg_right ht hlog_pos.le
      _ = constC * (Real.log n) ^ 3 := by ring
  have hexp_le : Real.log 4 + ((t : ℝ) + 3) * Real.log n - c₀ * (n : ℝ) ^ (2 / 5 : ℝ) ≤
      -(n : ℝ) ^ (1 / 5 : ℝ) := by
    linarith
  calc (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-c₀ * (n : ℝ) ^ (2 / 5 : ℝ))
      ≤ ((1 / 2 : ℝ) * Real.exp (Real.log 4 + ((t : ℝ) + 3) * Real.log n)) *
          Real.exp (-c₀ * (n : ℝ) ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) *
          Real.exp (Real.log 4 + ((t : ℝ) + 3) * Real.log n - c₀ * (n : ℝ) ^ (2 / 5 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- Asymptotic union-bound helper for Proposition 7.2: eventually for all $n$ and all
$t \le c \log^2 n$,
$$t^3 \binom{n}{t} \cdot 2 \exp(-n^{2/5} / 2) \le \tfrac{1}{2} \exp(-n^{1/5}).$$ -/
theorem eventually_union_bound_prop7_2 :
    ∃ n₀ : ℕ, ∀ ⦃n t : ℕ⦄, n₀ ≤ n → (t : ℝ) ≤ constC * (Real.log n) ^ 2 →
      (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-((n : ℝ) ^ (2 / 5 : ℝ)) / 2) ≤
        (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_union_bound_exp (c₀ := 1 / 2) (by norm_num)
  refine ⟨n₀, fun n t hn ht ↦ ?_⟩
  have h := hn₀ hn ht
  convert h using 3
  ring

end Papers.arxiv_2403_01563
