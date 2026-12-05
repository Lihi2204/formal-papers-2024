module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyang Xie, Yuan Zhang, Sheng Zhong, Qun
   Li, "Privacy-Preserving Quantum Annealing for Quadratic Unconstrained Binary Optimization
   (QUBO) Problems", arXiv:2409.18601, https://arxiv.org/abs/2409.18601. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Privacy-Preserving QUBO Protocol: Efficiency and Complexity Analysis

Formalization of the communication, round, computation, and storage overhead bounds in
`arXiv:2409.18601` (`main.tex` §4.3, Table I, L356–376), together with the linear-communication
versus exponential-privacy trade-off in $k$ (`main.tex` L375).

## Main definitions

- `communicationCost`: Total scalar entries exchanged in the single communication round
  ($k n^2 + k n$).
- `roundCount`: Number of communication rounds (`1`).
- `clientWorkLinearScan`, `clientWorkWithSort`: Client computation cost with linear-scan
  minimum selection (`argminQubo`) or explicit $O(t \log t)$ sorting.
- `serverWork`: Server oracle call count ($k$, counting each QUBO solve as $O(1)$).
- `clientStorage`, `serverStorage`: Client ($k n^2 + t n + t$) and server ($k n^2 + k n$) storage.

## Main results

- `communicationCost_le`, `communicationCost_isBigO`: Communication is $O(k n^2)$.
- `clientWorkLinearScan_le`, `clientWorkLinearScan_isBigO`, `clientWorkWithSort_le`:
  Client computation is $O(k n^2 + t n^2)$ (and with sorting when $\lceil \log_2 t \rceil \le n^2$).
- `clientStorage_le`, `clientStorage_isBigO`: Client storage is $O(k n^2 + t n)$.
- `serverStorage_le`, `serverStorage_isBigO`: Server storage is $O(k n^2)$.
- `communicationCost_linear_in_k`, `privacyDenom_exp_lower_bound`,
  `privacyDenom_dominates_exp`: Linear growth of communication in $k$ versus exponential (and
  super-exponential) growth of the inverse recovery probability $\alpha^{k-1} k! n!$ in $k$.
-/

public section

namespace Papers.arxiv_2409_18601

open Filter Asymptotics

section CostDefinitions

/-- Total communication cost (`main.tex` §4.3, L371, Table I): client sends $k$ $n \times n$
matrices ($k n^2$) and server returns $k$ $n$-dimensional binary vectors ($k n$). -/
def communicationCost (k n : ℕ) : ℕ :=
  k * n ^ 2 + k * n

/-- Number of client-server communication rounds (`main.tex` §3.1 L181, §4.3 Table I). -/
def roundCount : ℕ := 1

/-- Client computational work with linear-scan minimum selection (`main.tex` §4.3, L371):
normalization ($n^2$), digit extraction and permutation ($2 k n^2$), unpermutation and weighted
average ($2 k n$), sampling $t$ candidate vectors ($t n$), evaluating $t$ quadratic forms
($t n^2$), and finding the minimum ($t$). -/
def clientWorkLinearScan (k n t : ℕ) : ℕ :=
  (n ^ 2 + 2 * k * n ^ 2) + 2 * k * n + (t * n + t * n ^ 2) + t

/-- Client computational work when selecting the minimum via $O(t \log t)$ sorting
(`main.tex` §4.3, L371). -/
def clientWorkWithSort (k n t : ℕ) : ℕ :=
  clientWorkLinearScan k n t + t * Nat.clog 2 t

/-- Server computational work counting each QUBO solve as $O(1)$ (`main.tex` §4.3, Table I). -/
def serverWork (k : ℕ) : ℕ := k

/-- Client storage overhead (`main.tex` §4.3, L373, Table I): $k$ $n \times n$ matrices ($k n^2$),
$t$ $n$-dimensional candidate vectors ($t n$), and their $t$ objective values ($t$). -/
def clientStorage (k n t : ℕ) : ℕ :=
  k * n ^ 2 + t * n + t

/-- Server storage overhead (`main.tex` §4.3, L373, Table I): $k$ $n \times n$ matrices ($k n^2$)
and $k$ $n$-dimensional solution vectors ($k n$). -/
def serverStorage (k n : ℕ) : ℕ :=
  k * n ^ 2 + k * n

end CostDefinitions

section FiniteAndAsymptoticBounds

/-- Explicit finite bound: for $n \ge 1$, communication cost satisfies
$\mathrm{comm}(k, n) \le 2 k n^2$ (`main.tex` §4.3, Table I). -/
theorem communicationCost_le {k n : ℕ} (hn : 1 ≤ n) :
    communicationCost k n ≤ 2 * (k * n ^ 2) := by
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hkn : k * n ≤ k * n ^ 2 := Nat.mul_le_mul_left k hn2
  unfold communicationCost
  omega

/-- Asymptotic communication bound: $\mathrm{comm}(k, n) = O(k n^2)$ as $k, n \to \infty$
(`main.tex` §4.3, Table I). -/
theorem communicationCost_isBigO :
    (fun p : ℕ × ℕ ↦ (communicationCost p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 ^ 2 : ℕ) : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial,
       fun n ↦ 1 ≤ n, Filter.eventually_ge_atTop 1, fun {_} _ {_} h ↦ h⟩
  refine hev.mono fun p hp ↦ ?_
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : (communicationCost p.1 p.2 : ℝ) ≤ (2 * (p.1 * p.2 ^ 2) : ℕ) :=
    Nat.cast_le.mpr (communicationCost_le hp)
  simpa [Nat.cast_mul] using hle

/-- Explicit finite bound: for $k \ge 1, n \ge 1$, linear-scan client work satisfies
$\mathrm{work}(k, n, t) \le 5 (k n^2 + t n^2)$ (`main.tex` §4.3, Table I). -/
theorem clientWorkLinearScan_le {k n t : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    clientWorkLinearScan k n t ≤ 5 * (k * n ^ 2 + t * n ^ 2) := by
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hkn : k * n ≤ k * n ^ 2 := Nat.mul_le_mul_left k hn2
  have hn2k : n ^ 2 ≤ k * n ^ 2 := by nlinarith
  have htn : t * n ≤ t * n ^ 2 := Nat.mul_le_mul_left t hn2
  have ht1 : t ≤ t * n ^ 2 := by nlinarith
  unfold clientWorkLinearScan
  linarith

/-- Explicit finite bound with $O(t \log t)$ sorting (`main.tex` §4.3, L371): when
$k \ge 1$, $n \ge 1$, and $\lceil \log_2 t \rceil \le n^2$ (so $t \log t$ is subsumed by $t n^2$),
client work satisfies $\mathrm{work}_{\mathrm{sort}}(k, n, t) \le 5 (k n^2 + t n^2)$. -/
theorem clientWorkWithSort_le {k n t : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hsub : Nat.clog 2 t ≤ n ^ 2) :
    clientWorkWithSort k n t ≤ 5 * (k * n ^ 2 + t * n ^ 2) := by
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hkn : k * n ≤ k * n ^ 2 := Nat.mul_le_mul_left k hn2
  have hn2k : n ^ 2 ≤ k * n ^ 2 := by nlinarith
  have htn : t * n ≤ t * n ^ 2 := Nat.mul_le_mul_left t hn2
  have ht1 : t ≤ t * n ^ 2 := by nlinarith
  have hlog : t * Nat.clog 2 t ≤ t * n ^ 2 := Nat.mul_le_mul_left t hsub
  unfold clientWorkWithSort clientWorkLinearScan
  linarith

/-- Asymptotic client computation bound: $\mathrm{work}(k, n, t) = O(k n^2 + t n^2)$ as
$k, n, t \to \infty$ (`main.tex` §4.3, Table I). -/
theorem clientWorkLinearScan_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (clientWorkLinearScan p.1 p.2.1 p.2.2 : ℝ))
      =O[atTop ×ˢ (atTop ×ˢ atTop)]
      fun p : ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 ^ 2 + p.2.2 * p.2.1 ^ 2 : ℕ) : ℝ) := by
  refine IsBigO.of_bound 5 ?_
  have hev2 : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ q.1 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun n ↦ 1 ≤ n, Filter.eventually_ge_atTop 1,
       fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial, fun {_} h {_} _ ↦ h⟩
  have hev : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ (atTop ×ˢ atTop), 1 ≤ p.1 ∧ 1 ≤ p.2.1 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun k ↦ 1 ≤ k, Filter.eventually_ge_atTop 1,
       fun q : ℕ × ℕ ↦ 1 ≤ q.1, hev2, fun {_} h1 {_} h2 ↦ ⟨h1, h2⟩⟩
  refine hev.mono fun p ⟨hk, hn⟩ ↦ ?_
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : (clientWorkLinearScan p.1 p.2.1 p.2.2 : ℝ) ≤
      (5 * (p.1 * p.2.1 ^ 2 + p.2.2 * p.2.1 ^ 2) : ℕ) :=
    Nat.cast_le.mpr (clientWorkLinearScan_le hk hn)
  simpa [Nat.cast_mul] using hle

/-- Explicit finite bound: for $n \ge 1$, client storage satisfies
$\mathrm{storage}_{\mathrm{client}}(k, n, t) \le 2 (k n^2 + t n)$ (`main.tex` §4.3, Table I). -/
theorem clientStorage_le {k n t : ℕ} (hn : 1 ≤ n) :
    clientStorage k n t ≤ 2 * (k * n ^ 2 + t * n) := by
  have ht : t ≤ t * n := by nlinarith
  unfold clientStorage
  omega

/-- Asymptotic client storage bound: $\mathrm{storage}_{\mathrm{client}}(k, n, t) = O(k n^2 + t n)$
as $k, n, t \to \infty$ (`main.tex` §4.3, Table I). -/
theorem clientStorage_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (clientStorage p.1 p.2.1 p.2.2 : ℝ))
      =O[atTop ×ˢ (atTop ×ˢ atTop)]
      fun p : ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 ^ 2 + p.2.2 * p.2.1 : ℕ) : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  have hev2 : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ q.1 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun n ↦ 1 ≤ n, Filter.eventually_ge_atTop 1,
       fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial, fun {_} h {_} _ ↦ h⟩
  have hev : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ (atTop ×ˢ atTop), 1 ≤ p.2.1 :=
    Filter.eventually_prod_iff.mpr
      ⟨fun _ ↦ True, Filter.Eventually.of_forall fun _ ↦ trivial,
       fun q : ℕ × ℕ ↦ 1 ≤ q.1, hev2, fun {_} _ {_} h ↦ h⟩
  refine hev.mono fun p hp ↦ ?_
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : (clientStorage p.1 p.2.1 p.2.2 : ℝ) ≤
      (2 * (p.1 * p.2.1 ^ 2 + p.2.2 * p.2.1) : ℕ) :=
    Nat.cast_le.mpr (clientStorage_le hp)
  simpa [Nat.cast_mul] using hle

/-- Explicit finite bound: for $n \ge 1$, server storage satisfies
$\mathrm{storage}_{\mathrm{server}}(k, n) \le 2 k n^2$ (`main.tex` §4.3, Table I). -/
theorem serverStorage_le {k n : ℕ} (hn : 1 ≤ n) :
    serverStorage k n ≤ 2 * (k * n ^ 2) :=
  communicationCost_le hn

/-- Asymptotic server storage bound: $\mathrm{storage}_{\mathrm{server}}(k, n) = O(k n^2)$
(`main.tex` §4.3, Table I). -/
theorem serverStorage_isBigO :
    (fun p : ℕ × ℕ ↦ (serverStorage p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 ^ 2 : ℕ) : ℝ) :=
  communicationCost_isBigO

end FiniteAndAsymptoticBounds

section LinearVsExponentialTradeoff

/-- Communication overhead grows linearly in the number of matrices $k$ for fixed $n$
(`main.tex` §4.3, L375). -/
theorem communicationCost_linear_in_k (k n : ℕ) :
    communicationCost k n = k * (n ^ 2 + n) := by
  unfold communicationCost
  ring

private theorem two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => absurd hk (by omega)
  | 1, _ => by norm_num [Nat.factorial]
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hfac : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    have hmul : 2 * 2 ^ k ≤ (k + 2) * (k + 1).factorial :=
      Nat.mul_le_mul (by omega) (by simpa using ih)
    simpa [hpow, hfac] using hmul

/-- Exponential lower bound on the inverse privacy recovery probability (`main.tex` §4.3, L375):
for any $\alpha \ge 1$ and $k \ge 1$, the denominator $\alpha^{k-1} k! n!$ grows at least
exponentially as $(2\alpha)^{k-1} n!$. -/
theorem privacyDenom_exp_lower_bound {α k n : ℕ} (hk : 1 ≤ k) :
    (2 * α) ^ (k - 1) * n.factorial ≤ α ^ (k - 1) * k.factorial * n.factorial := by
  rw [mul_pow, mul_comm (2 ^ (k - 1)) (α ^ (k - 1))]
  have hle : α ^ (k - 1) * 2 ^ (k - 1) ≤ α ^ (k - 1) * k.factorial :=
    Nat.mul_le_mul_left _ (two_pow_pred_le_factorial k hk)
  exact Nat.mul_le_mul_right _ hle

/-- Super-exponential dominance: for any exponential base $c \in \mathbb{N}$ and $\alpha \ge 1$,
$\alpha^{k-1} k! n!$ eventually exceeds $c^k$ for all sufficiently large $k$ (`main.tex` §4.3,
L375). -/
theorem privacyDenom_dominates_exp {α n : ℕ} (hα : 1 ≤ α) (c : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, c ^ k ≤ α ^ (k - 1) * k.factorial * n.factorial := by
  refine ⟨2 * c + 2 * c ^ 2 + 1, fun k hk ↦ ?_⟩
  have h1 : 1 ≤ α ^ (k - 1) := Nat.one_le_pow _ _ hα
  have h2 : 1 ≤ n.factorial := Nat.factorial_pos n
  have hfac_ge : c ^ k ≤ k.factorial := by
    have hsplit : ∀ m : ℕ, (2 * c) ^ m ≤ (2 * c + m).factorial := by
      intro m
      induction m with
      | zero => exact Nat.factorial_pos _
      | succ m ih =>
        rw [pow_succ', Nat.add_succ, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) ih
    have hm : k = 2 * c + (k - 2 * c) := by omega
    have hbase := hsplit (k - 2 * c)
    rw [← hm] at hbase
    have hc_le_pow : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have hc_pow : c ^ (2 * c) ≤ 2 ^ (2 * c ^ 2) := by
      calc
        c ^ (2 * c) ≤ (2 ^ c) ^ (2 * c) := Nat.pow_le_pow_left hc_le_pow _
        _ = 2 ^ (c * (2 * c)) := (pow_mul 2 c (2 * c)).symm
        _ = 2 ^ (2 * c ^ 2) := by congr 1; ring
    have h2pow : 2 ^ (2 * c ^ 2) ≤ 2 ^ (k - 2 * c) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      c ^ k = c ^ (2 * c) * c ^ (k - 2 * c) := by rw [← pow_add, ← hm]
      _ ≤ 2 ^ (k - 2 * c) * c ^ (k - 2 * c) := Nat.mul_le_mul_right _ (le_trans hc_pow h2pow)
      _ = (2 * c) ^ (k - 2 * c) := (mul_pow 2 c (k - 2 * c)).symm
      _ ≤ k.factorial := hbase
  calc
    c ^ k = 1 * c ^ k * 1 := by ring
    _ ≤ α ^ (k - 1) * k.factorial * n.factorial :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 hfac_ge) h2

end LinearVsExponentialTradeoff

end Papers.arxiv_2409_18601
