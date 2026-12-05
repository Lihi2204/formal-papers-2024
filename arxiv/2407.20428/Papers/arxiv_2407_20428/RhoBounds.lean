module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

import Mathlib.Tactic.SplitIfs

/-!
# Regularity bound functions for $\mathrm{FI}^m$-modules

This module defines the recursive integer-valued regularity bound functions $\rho_m(d, r)$,
$\rho'_m(d, r)$, and $\rho''_m(d, r)$ for integers $m \ge 1$ and $d, r \ge -1$, and proves
their codomain lower bounds, monotonicity in $d$, and the strict comparison
$\rho'_m(d, r) < \rho''_m(d, r)$, all in Lean with standard axioms.

## Main declarations

* `rho`, `rhoPrime`, `rhoDoublePrime`: the recursive bound $\rho_m(d, r)$ and its auxiliary
  parameters $\rho'_m(d, r)$ and $\rho''_m(d, r)$.
* `rho_one`, `rho_neg_one`, `rhoPrime_def`, `rhoDoublePrime_def`, `rho_of_ge_two`:
  defining and unfolding equations for the recursion.
* `neg_one_le_rho`, `zero_le_rhoPrime`, `neg_one_le_rhoPrime`, `zero_le_rhoDoublePrime`,
  `neg_one_le_rhoDoublePrime`: codomain lower bounds on $\mathbb{Z}$.
* `add_rho_sub_le_rho`, `rho_mono_left`, `lt_rho_of_lt`: linear growth and monotonicity in $d$.
* `le_rho_self`: lower bound $d \le \rho_m(d, r)$.
* `rhoPrime_lt_rhoDoublePrime`: strict inequality $\rho'_m(d, r) < \rho''_m(d, r)$.

## Source correspondence

Formalizes the following items from `gt-v2_4.tex`
(`arXiv:2407.20428`):
* `\label{def:rho}`: `rho`, `rhoPrime`, `rhoDoublePrime`, `rho_one`, `rho_neg_one`,
  `rhoPrime_def`, `rhoDoublePrime_def`, `rho_of_ge_two`, `neg_one_le_rho`,
  `zero_le_rhoPrime`, `neg_one_le_rhoPrime`, `zero_le_rhoDoublePrime`,
  `neg_one_le_rhoDoublePrime`.
* `\label{lem:rho increasing in d}`: `add_rho_sub_le_rho`, `rho_mono_left`, `lt_rho_of_lt`.
* `\label{lem:rho at least d}`: `le_rho_self`.
* `\label{lem:compare rho' rho''}`: `rhoPrime_lt_rhoDoublePrime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_20428

/-- Recursive regularity bound $\rho_m(d, r)$ for $\mathrm{FI}^m$-modules. For $m \ge 1$ and
$d, r \ge -1$, it evaluates to $\max\{d, d + r - 1\}$ when $m = 1$, $-1$ when $m \ge 2$ and
$d = -1$, and $\max\{\rho_{m-1}(\rho'_m(d, r), \rho''_m(d, r)), 1 + \rho_m(d - 1, r)\}$ when
$m \ge 2$ and $d \ge 0$ (extended totally to $\mathbb{Z}^3$ by clamping $m \le 1$ and
$d \le -1$). -/
def rho (m d r : ℤ) : ℤ :=
  if m ≤ 1 then
    max d (d + r - 1)
  else if d ≤ -1 then
    -1
  else
    let prev := rho m (d - 1) r
    let rhoP := max (2 + prev) r
    let rhoPP := max (3 + prev) (4 + rho 1 d r + rho (m - 1) d r)
    max (rho (m - 1) rhoP rhoPP) (1 + prev)
termination_by (m.toNat, (d + 1).toNat)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- Auxiliary first-degree regularity parameter
$\rho'_m(d, r) = \max\{2 + \rho_m(d - 1, r), r\}$ for $m, d, r \in \mathbb{Z}$. -/
def rhoPrime (m d r : ℤ) : ℤ :=
  max (2 + rho m (d - 1) r) r

/-- Auxiliary second-degree regularity parameter
$\rho''_m(d, r) = \max\{3 + \rho_m(d - 1, r), 4 + \rho_1(d, r) + \rho_{m-1}(d, r)\}$ for
$m, d, r \in \mathbb{Z}$. -/
def rhoDoublePrime (m d r : ℤ) : ℤ :=
  max (3 + rho m (d - 1) r) (4 + rho 1 d r + rho (m - 1) d r)

/-- Evaluation of $\rho_1(d, r)$ for all $d, r \in \mathbb{Z}$. -/
@[simp, grind =]
theorem rho_one (d r : ℤ) : rho 1 d r = max d (d + r - 1) := by
  rw [rho]
  split_ifs <;> omega

/-- Base case $\rho_m(-1, r) = -1$ for $m \ge 2$ and $r \in \mathbb{Z}$. -/
@[simp, grind =]
theorem rho_neg_one {m : ℤ} (hm : 2 ≤ m) (r : ℤ) : rho m (-1) r = -1 := by
  rw [rho]
  split_ifs <;> omega

/-- Defining equation for $\rho'_m(d, r)$. -/
theorem rhoPrime_def (m d r : ℤ) :
    rhoPrime m d r = max (2 + rho m (d - 1) r) r := by
  rfl

/-- Defining equation for $\rho''_m(d, r)$. -/
theorem rhoDoublePrime_def (m d r : ℤ) :
    rhoDoublePrime m d r = max (3 + rho m (d - 1) r) (4 + rho 1 d r + rho (m - 1) d r) := by
  rfl

/-- Recursive unfolding of $\rho_m(d, r)$ for $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$. -/
theorem rho_of_ge_two {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    rho m d r =
      max (rho (m - 1) (rhoPrime m d r) (rhoDoublePrime m d r)) (1 + rho m (d - 1) r) := by
  rw [rho]
  split_ifs
  · omega
  · omega
  · rfl

/-- One-step increment inequality $1 + \rho_m(c - 1, r) \le \rho_m(c, r)$ for $m \ge 1$,
$c \ge 0$, and $r \in \mathbb{Z}$. -/
theorem one_add_rho_sub_one_le {m c r : ℤ} (hm : 1 ≤ m) (hc : 0 ≤ c) :
    1 + rho m (c - 1) r ≤ rho m c r := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [rho_one, rho_one]
    omega
  · rw [rho_of_ge_two (by omega) hc]
    omega

/-- For integers $m \ge 1$ and $d, r \in \mathbb{Z}$, and any $x \in \mathbb{N}$ with $x \le d + 1$,
we have $x + \rho_m(d - x, r) \le \rho_m(d, r)$. -/
theorem add_rho_sub_le_rho {m d r : ℤ} (hm : 1 ≤ m) {x : ℕ} (hx : (x : ℤ) ≤ d + 1) :
    (x : ℤ) + rho m (d - x) r ≤ rho m d r := by
  induction x generalizing d with
  | zero => simp
  | succ x ih =>
    have hd0 : 0 ≤ d := by omega
    have hstep : 1 + rho m (d - 1) r ≤ rho m d r := one_add_rho_sub_one_le hm hd0
    have hih : (x : ℤ) + rho m ((d - 1) - x) r ≤ rho m (d - 1) r :=
      ih (d := d - 1) (by omega)
    have hsub : d - ((x + 1 : ℕ) : ℤ) = (d - 1) - (x : ℤ) := by omega
    rw [hsub]
    omega

/-- Monotonicity of $\rho_m(d, r)$ in $d$ for $m \ge 1$, $-1 \le d_1 \le d_2$, and
$r \in \mathbb{Z}$. -/
theorem rho_mono_left {m d₁ d₂ r : ℤ} (hm : 1 ≤ m) (hd₁ : -1 ≤ d₁) (hd : d₁ ≤ d₂) :
    rho m d₁ r ≤ rho m d₂ r := by
  have hx : ((d₂ - d₁).toNat : ℤ) ≤ d₂ + 1 := by omega
  have h := add_rho_sub_le_rho (r := r) hm hx
  have hsub : d₂ - ((d₂ - d₁).toNat : ℤ) = d₁ := by omega
  rw [hsub] at h
  omega

/-- Strict monotonicity of $\rho_m(d, r)$ in $d$ for $m \ge 1$, $-1 \le d_1 < d_2$, and
$r \in \mathbb{Z}$. -/
theorem lt_rho_of_lt {m d₁ d₂ r : ℤ} (hm : 1 ≤ m) (hd₁ : -1 ≤ d₁) (hd : d₁ < d₂) :
    rho m d₁ r < rho m d₂ r := by
  have hx : ((d₂ - d₁).toNat : ℤ) ≤ d₂ + 1 := by omega
  have h := add_rho_sub_le_rho (r := r) hm hx
  have hsub : d₂ - ((d₂ - d₁).toNat : ℤ) = d₁ := by omega
  rw [hsub] at h
  omega

private theorem neg_one_le_rho_neg_one {m : ℤ} (hm : 1 ≤ m) (r : ℤ) :
    -1 ≤ rho m (-1) r := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [rho_one]
    omega
  · rw [rho_neg_one (by omega)]
    omega

/-- For integers $m \ge 1$, $d \ge -1$, and $r \in \mathbb{Z}$, we have
$d \le \rho_m(d, r)$. -/
theorem le_rho_self {m d r : ℤ} (hm : 1 ≤ m) (hd : -1 ≤ d) :
    d ≤ rho m d r := by
  have hx : ((d + 1).toNat : ℤ) ≤ d + 1 := by omega
  have h := add_rho_sub_le_rho (r := r) hm hx
  have hsub : d - ((d + 1).toNat : ℤ) = -1 := by omega
  rw [hsub] at h
  have hbase := neg_one_le_rho_neg_one hm r
  omega

/-- Codomain preservation: for integers $m \ge 1$, $d \ge -1$, and $r \in \mathbb{Z}$, we have
$-1 \le \rho_m(d, r)$. -/
theorem neg_one_le_rho {m d r : ℤ} (hm : 1 ≤ m) (hd : -1 ≤ d) :
    -1 ≤ rho m d r := by
  have h := le_rho_self hm hd (r := r)
  omega

/-- For integers $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$, we have
$0 \le \rho'_m(d, r)$. -/
theorem zero_le_rhoPrime {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    0 ≤ rhoPrime m d r := by
  rw [rhoPrime_def]
  have h := neg_one_le_rho (by omega : 1 ≤ m) (by omega : -1 ≤ d - 1) (r := r)
  omega

/-- Codomain preservation for $\rho'_m$: for integers $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$,
we have $-1 \le \rho'_m(d, r)$. -/
theorem neg_one_le_rhoPrime {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    -1 ≤ rhoPrime m d r := by
  have h := zero_le_rhoPrime hm hd (r := r)
  omega

/-- For integers $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$, we have
$0 \le \rho''_m(d, r)$. -/
theorem zero_le_rhoDoublePrime {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    0 ≤ rhoDoublePrime m d r := by
  rw [rhoDoublePrime_def]
  have h := neg_one_le_rho (by omega : 1 ≤ m) (by omega : -1 ≤ d - 1) (r := r)
  omega

/-- Codomain preservation for $\rho''_m$: for integers $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$,
we have $-1 \le \rho''_m(d, r)$. -/
theorem neg_one_le_rhoDoublePrime {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    -1 ≤ rhoDoublePrime m d r := by
  have h := zero_le_rhoDoublePrime hm hd (r := r)
  omega

/-- For integers $m \ge 2$, $d \ge 0$, and $r \in \mathbb{Z}$, we have
$\rho'_m(d, r) < \rho''_m(d, r)$. -/
theorem rhoPrime_lt_rhoDoublePrime {m d r : ℤ} (hm : 2 ≤ m) (hd : 0 ≤ d) :
    rhoPrime m d r < rhoDoublePrime m d r := by
  rw [rhoPrime_def, rhoDoublePrime_def]
  have h1 : rho 1 d r = max d (d + r - 1) := rho_one d r
  have hm1 : -1 ≤ rho (m - 1) d r :=
    neg_one_le_rho (by omega : 1 ≤ m - 1) (by omega : -1 ≤ d)
  omega

/-- Benchmark evaluation: $\rho_1(0, 0) = 0$. -/
theorem rho_one_zero_zero : rho 1 0 0 = 0 := by
  rw [rho_one]
  omega

/-- Benchmark evaluation at the minimal boundary: $\rho_1(-1, -1) = -1$. -/
theorem rho_one_neg_one_neg_one : rho 1 (-1) (-1) = -1 := by
  rw [rho_one]
  omega

/-- Benchmark evaluation at the negative degree boundary: $\rho_1(-1, 5) = 3$. -/
theorem rho_one_neg_one_five : rho 1 (-1) 5 = 3 := by
  rw [rho_one]
  omega

/-- Benchmark evaluation: $\rho'_2(0, 0) = 1$. -/
theorem rhoPrime_two_zero_zero : rhoPrime 2 0 0 = 1 := by
  rw [rhoPrime_def, show (0 : ℤ) - 1 = -1 by omega, rho_neg_one (by omega)]
  omega

/-- Benchmark evaluation: $\rho''_2(0, 0) = 4$. -/
theorem rhoDoublePrime_two_zero_zero : rhoDoublePrime 2 0 0 = 4 := by
  rw [rhoDoublePrime_def, show (0 : ℤ) - 1 = -1 by omega, rho_neg_one (by omega)]
  rw [show (2 : ℤ) - 1 = 1 by omega, rho_one]
  omega

/-- Benchmark evaluation: $\rho_2(0, 0) = 4$. -/
theorem rho_two_zero_zero : rho 2 0 0 = 4 := by
  rw [rho_of_ge_two (by omega) (by omega), rhoPrime_two_zero_zero, rhoDoublePrime_two_zero_zero]
  rw [show (2 : ℤ) - 1 = 1 by omega, show (0 : ℤ) - 1 = -1 by omega]
  rw [rho_neg_one (by omega), rho_one]
  omega

/-- Benchmark evaluation: $\rho_2(1, 0) = 12$. -/
theorem rho_two_one_zero : rho 2 1 0 = 12 := by
  rw [rho_of_ge_two (by omega) (by omega), rhoPrime_def, rhoDoublePrime_def]
  rw [show (1 : ℤ) - 1 = 0 by omega, show (2 : ℤ) - 1 = 1 by omega]
  rw [rho_two_zero_zero, rho_one, rho_one]
  omega

end Papers.arxiv_2407_20428

end
