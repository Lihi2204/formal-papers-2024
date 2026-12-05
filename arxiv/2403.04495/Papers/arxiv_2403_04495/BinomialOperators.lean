module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "High order congruences for
   $M$-ary partitions", arXiv:2403.04495, https://arxiv.org/abs/2403.04495. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown

import TauCeti.NumberTheory.LcmUpto

/-!
# Arithmetic Quotients, Atkin-Type $U_m$ Operators, and Rødseth–Sellers Coefficients

This module develops the arithmetic modulus quotients, formal power series $U_m$ operators,
rational-pole generating series $h_r(X) = X (1 - X)^{-(r+1)}$, and Rødseth–Sellers binomial
expansion coefficients $\alpha_{m, r}(i)$ from Sections 1–2 of Błażej Żmija,
*High order congruences for $M$-ary partitions* (arXiv:2403.04495v1), in namespace
`Papers.arxiv_2403_04495`.

## Main declarations

- `gcdQuot`: the arithmetic quotient $\mu(a, b) = a / \gcd(a, b)$, together with coprimality,
  multiplicative divisibility $\mu(a, r) \mid \mu(ai, r)$, and integer linear-equation divisibility
  (`gcdQuot_dvd_of_mul_eq_mul`).
- `lcmGcdQuot`: the modulus factor
  $\mathcal{M}(m, r) = m / \gcd(m, \mathrm{lcm}(1, \dots, r))$ using Mathlib's `Nat.lcmUpto`,
  together with `gcd_Icc_gcdQuot_eq_lcmGcdQuot`, antitonicity in $r$, small-$r$ specializations,
  and the large-prime-factor simplification `lcmGcdQuot_eq_self_of_forall_prime_dvd`.
- `atkinU`: the $R$-linear decimation operator
  $U_m : R\llbracket X \rrbracket \to R\llbracket X \rrbracket$ sending $\sum_{n \ge 0} a(n) X^n$
  to $\sum_{n \ge 0} a(mn) X^n$, its action on $X f(X)$ (`atkinU_X_mul`,
  `coeff_atkinU_X_mul_eq_extend`), and the projection formula
  $U_m(f(X) g(X^m)) = U_m(f(X)) g(X)$ (`atkinU_mul_expand`).
- `binomialPoleSeries`: the series $h_r(X) = X (1 - X)^{-(r+1)}$, its binomial
  coefficient expansion, shift relation $(1 - X)^{-1} h_r = h_{r+1}$, and $U_m$-invariance at
  $r = 0$.
- `rodsethAlpha`: the Rødseth–Sellers integers $\alpha_{m, r}(i)$, the operator expansion
  $U_m h_r = \sum_{i=1}^r \alpha_{m, r}(i) h_i$ (`atkinU_binomialPoleSeries`),
  existence and uniqueness in the binomial expansion (`rodsethAlpha_choose_eq`,
  `existsUnique_rodsethAlpha`), closed forms for $\alpha_{m, r}(r)$, $\alpha_{m, r}(r - 1)$,
  and $r \le 3$, and the divisibility $\mu(mi, r) \mid \alpha_{m, r}(i)$
  (`gcdQuot_mul_dvd_rodsethAlpha`, `gcdQuot_dvd_rodsethAlpha`).

## Source correspondence

- Arithmetic quotients $\mu(a, b)$ and $\mathcal{M}(m, r)$ (Section 1, lines 236–240, 264–271;
  Section 2, lines 507, 604–607): `gcdQuot`, `lcmGcdQuot`, `gcd_Icc_gcdQuot_eq_lcmGcdQuot`,
  `lcmGcdQuot_two_right`, `lcmGcdQuot_three_right`, `lcmGcdQuot_eq_self_of_forall_prime_dvd`.
- `HCongLem0` (Section 2, lines 292–305): `rodsethAlpha`, `rodsethAlpha_choose_eq`,
  `existsUnique_rodsethAlpha`, `rodsethAlpha_self`, `rodsethAlpha_pred`.
- `HCongLem1` (Section 2, lines 317–339): `atkinU`,
  `coeff_atkinU_X_mul_of_pos`, `atkinU_X_mul`,
  `coeff_atkinU_X_mul_eq_extend`, `atkinU_X_mul_eq_mk_extend`,
  `atkinU_mul_expand`.
- `HCongLem2` (Section 2, lines 344–357): `binomialPoleSeries`,
  `atkinU_binomialPoleSeries`, `atkinU_binomialPoleSeries_eq_sum_Icc_zero`.
- `HCongDivAlpha` (Section 2, lines 509–544): `mul_rodsethAlpha_eq_sum_Icc`,
  `gcdQuot_mul_dvd_rodsethAlpha`, `gcdQuot_dvd_rodsethAlpha`.

## Formalization Notes

- Statement formalization notes:
  1. In `HCongLem0` (lines 292–296), the informal wording quantifies $n \ge 1$ alongside $m \ge 2$
     and $r \ge 1$ before `∃!`; as confirmed by the notation $\alpha_{m, r}(i)$ and `HCongLem2`,
     the coefficients depend only on $(m, r, i)$ and uniqueness holds uniformly across all $n \ge 1$
     (`existsUnique_rodsethAlpha`).
  2. In `HCongLem1`(1) (lines 327–330), the index $mn - 1$ equals $-1$ at $n = 0$ under the
     convention $a(-1) = 0$; we state both the guarded positive-index formula
     `coeff_atkinU_X_mul_of_pos` and the zero-extended integer-index formula
     `coeff_atkinU_X_mul_eq_extend`.
  3. In `HCongLem2` (lines 348–353), the sum $\sum_{i=1}^r \alpha_{m, r}(i) h_i$ implicitly assumes
     $r \ge 1$ (and $m \ge 1$, matching $m \ge 2$ from line 317), because at $r = 0$ we have
     $U_m h_0 = h_0 \ne 0$ whereas $\sum_{i=1}^0$ is empty. Both `atkinU_binomialPoleSeries`
     ($r \ge 1$) and `atkinU_binomialPoleSeries_eq_sum_Icc_zero` (all $r \ge 0$, starting at
     $i = 0$ with $\alpha_{m, 0}(0) = 1$) are proved.
-/

public section

namespace Papers.arxiv_2403_04495

open PowerSeries

/-! ### Arithmetic quotients $\mu(a, b)$ and $\mathcal{M}(m, r)$ -/

/-- For natural numbers $a$ and $b$, `gcdQuot a b` is the quotient
$\mu(a, b) = a / \gcd(a, b)$. -/
def gcdQuot (a b : ℕ) : ℕ :=
  a / Nat.gcd a b

/-- Unfolded definition of `gcdQuot`. -/
theorem gcdQuot_def (a b : ℕ) : gcdQuot a b = a / Nat.gcd a b := by
  rfl

@[simp, grind =]
theorem gcdQuot_zero_left (b : ℕ) : gcdQuot 0 b = 0 := by
  simp [gcdQuot]

@[simp, grind =]
theorem gcdQuot_one_right (a : ℕ) : gcdQuot a 1 = a := by
  simp [gcdQuot]

@[simp, grind =]
theorem gcdQuot_self {a : ℕ} (ha : 0 < a) : gcdQuot a a = 1 := by
  rw [gcdQuot, Nat.gcd_self, Nat.div_self ha]

/-- Product identity $\mu(a, b) \gcd(a, b) = a$. -/
theorem gcdQuot_mul_gcd (a b : ℕ) : gcdQuot a b * Nat.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

/-- Commuted product identity $\gcd(a, b) \mu(a, b) = a$. -/
theorem gcd_mul_gcdQuot (a b : ℕ) : Nat.gcd a b * gcdQuot a b = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)

/-- Every quotient $\mu(a, b)$ divides $a$. -/
theorem gcdQuot_dvd_self (a b : ℕ) : gcdQuot a b ∣ a :=
  ⟨Nat.gcd a b, (gcdQuot_mul_gcd a b).symm⟩

/-- Integer-cast form of $\mu(a, b) \mid a$. -/
theorem natCast_gcdQuot_dvd_self (a b : ℕ) : (gcdQuot a b : ℤ) ∣ (a : ℤ) :=
  Int.ofNat_dvd.mpr (gcdQuot_dvd_self a b)

/-- Positivity of $\mu(a, b)$ when $a > 0$. -/
theorem gcdQuot_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < gcdQuot a b := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have hmul := gcdQuot_mul_gcd a b
  rw [h, zero_mul] at hmul
  exact ha.ne hmul

/-- Coprimality of $\mu(a, b) = a / \gcd(a, b)$ and $\mu(b, a) = b / \gcd(a, b)$ when
$\gcd(a, b) > 0$. -/
theorem coprime_gcdQuot_gcdQuot {a b : ℕ} (h : 0 < Nat.gcd a b) :
    Nat.Coprime (gcdQuot a b) (gcdQuot b a) := by
  rw [gcdQuot, gcdQuot, Nat.gcd_comm b a]
  exact Nat.coprime_div_gcd_div_gcd h

/-- If $b_1 \mid b_2$, then $\mu(m, b_2) \mid \mu(m, b_1)$. -/
theorem gcdQuot_dvd_gcdQuot_of_dvd_right (m : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ∣ b₂) :
    gcdQuot m b₂ ∣ gcdQuot m b₁ :=
  Nat.div_dvd_div_left (Nat.gcd_dvd_left m b₂)
    (Nat.dvd_gcd (Nat.gcd_dvd_left m b₁) ((Nat.gcd_dvd_right m b₁).trans hb))

/-- Multiplicative divisibility $\mu(a, r) \mid \mu(ai, r)$ for all $a, i, r \in \mathbb{N}$. -/
theorem gcdQuot_dvd_gcdQuot_mul_right (a i r : ℕ) :
    gcdQuot a r ∣ gcdQuot (a * i) r := by
  rcases (Nat.gcd (a * i) r).eq_zero_or_pos with hd0 | hd
  · have hai : a * i = 0 := Nat.eq_zero_of_gcd_eq_zero_left hd0
    simp [hai]
  · have hdvd : Nat.gcd (a * i) r ∣ Nat.gcd a r * i := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left (a * i) r)
        ((Nat.gcd_dvd_right (a * i) r).trans (dvd_mul_right r i))
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      gcdQuot (a * i) r * Nat.gcd (a * i) r = a * i := gcdQuot_mul_gcd (a * i) r
      _ = gcdQuot a r * Nat.gcd a r * i := by rw [gcdQuot_mul_gcd]
      _ = gcdQuot a r * (Nat.gcd a r * i) := by rw [mul_assoc]
      _ = gcdQuot a r * k * Nat.gcd (a * i) r := by rw [hk]; ring

/-- Multiplicative divisibility $\mu(a, r) \mid \mu(ia, r)$ for all $a, i, r \in \mathbb{N}$. -/
theorem gcdQuot_dvd_gcdQuot_mul_left (a i r : ℕ) :
    gcdQuot a r ∣ gcdQuot (i * a) r := by
  rw [mul_comm i a]
  exact gcdQuot_dvd_gcdQuot_mul_right a i r

/-- Integer-cast form of $\mu(a, r) \mid \mu(ai, r)$. -/
theorem natCast_gcdQuot_dvd_gcdQuot_mul_right (a i r : ℕ) :
    (gcdQuot a r : ℤ) ∣ (gcdQuot (a * i) r : ℤ) :=
  Int.ofNat_dvd.mpr (gcdQuot_dvd_gcdQuot_mul_right a i r)

/-- Integer divisibility criterion: if $r x = a y$ in $\mathbb{Z}$ with $r > 0$, then
$\mu(a, r) \mid x$ in $\mathbb{Z}$. -/
theorem gcdQuot_dvd_of_mul_eq_mul {a r : ℕ} (hr : 0 < r) {x y : ℤ}
    (h : (r : ℤ) * x = (a : ℤ) * y) : (gcdQuot a r : ℤ) ∣ x := by
  have hg : 0 < Nat.gcd a r := Nat.gcd_pos_of_pos_right a hr
  have hcop : IsCoprime (gcdQuot a r : ℤ) (gcdQuot r a : ℤ) :=
    (coprime_gcdQuot_gcdQuot hg).isCoprime
  have hcancel : (gcdQuot r a : ℤ) * x = (gcdQuot a r : ℤ) * y := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg.ne')
    have ha : (a : ℤ) = (Nat.gcd a r : ℤ) * (gcdQuot a r : ℤ) := by
      exact_mod_cast (gcd_mul_gcdQuot a r).symm
    have hr' : (r : ℤ) = (Nat.gcd a r : ℤ) * (gcdQuot r a : ℤ) := by
      rw [Nat.gcd_comm]
      exact_mod_cast (gcd_mul_gcdQuot r a).symm
    calc
      (Nat.gcd a r : ℤ) * ((gcdQuot r a : ℤ) * x) = (r : ℤ) * x := by rw [hr']; ring
      _ = (a : ℤ) * y := h
      _ = (Nat.gcd a r : ℤ) * ((gcdQuot a r : ℤ) * y) := by rw [ha]; ring
  exact hcop.dvd_of_dvd_mul_left ⟨y, hcancel⟩

private lemma lcmUpto_three : Nat.lcmUpto 3 = 6 := by decide

private lemma lcmUpto_four : Nat.lcmUpto 4 = 12 := by decide

/-- For natural numbers $m$ and $r$, `lcmGcdQuot m r` is the arithmetic modulus factor
$\mathcal{M}(m, r) = m / \gcd(m, \mathrm{lcm}(1, \dots, r))$. -/
def lcmGcdQuot (m r : ℕ) : ℕ :=
  m / Nat.gcd m (Nat.lcmUpto r)

/-- Unfolded definition of `lcmGcdQuot`. -/
theorem lcmGcdQuot_def (m r : ℕ) : lcmGcdQuot m r = m / Nat.gcd m (Nat.lcmUpto r) := by
  rfl

/-- `lcmGcdQuot m r` expressed in terms of `gcdQuot` and `Nat.lcmUpto`. -/
theorem lcmGcdQuot_eq_gcdQuot (m r : ℕ) : lcmGcdQuot m r = gcdQuot m (Nat.lcmUpto r) := by
  rfl

@[simp, grind =]
theorem lcmGcdQuot_zero_left (r : ℕ) : lcmGcdQuot 0 r = 0 := by
  simp [lcmGcdQuot]

@[simp, grind =]
theorem lcmGcdQuot_zero_right (m : ℕ) : lcmGcdQuot m 0 = m := by
  rw [lcmGcdQuot_eq_gcdQuot, Nat.lcmUpto_zero, gcdQuot_one_right]

@[simp, grind =]
theorem lcmGcdQuot_one_right (m : ℕ) : lcmGcdQuot m 1 = m := by
  rw [lcmGcdQuot_eq_gcdQuot, Nat.lcmUpto_one, gcdQuot_one_right]

/-- Evaluation $\mathcal{M}(m, 2) = m / \gcd(m, 2)$. -/
theorem lcmGcdQuot_two_right (m : ℕ) : lcmGcdQuot m 2 = m / Nat.gcd m 2 := by
  rw [lcmGcdQuot_def, Nat.lcmUpto_two]

/-- Evaluation $\mathcal{M}(m, 3) = m / \gcd(m, 6)$. -/
theorem lcmGcdQuot_three_right (m : ℕ) : lcmGcdQuot m 3 = m / Nat.gcd m 6 := by
  rw [lcmGcdQuot_def, lcmUpto_three]

/-- Evaluation $\mathcal{M}(m, 4) = m / \gcd(m, 12)$. -/
theorem lcmGcdQuot_four_right (m : ℕ) : lcmGcdQuot m 4 = m / Nat.gcd m 12 := by
  rw [lcmGcdQuot_def, lcmUpto_four]

/-- Positivity of $\mathcal{M}(m, r)$ when $m > 0$. -/
theorem lcmGcdQuot_pos {m : ℕ} (hm : 0 < m) (r : ℕ) : 0 < lcmGcdQuot m r :=
  gcdQuot_pos hm (Nat.lcmUpto r)

/-- Divisibility $\mathcal{M}(m, r) \mid m$. -/
theorem lcmGcdQuot_dvd_self (m r : ℕ) : lcmGcdQuot m r ∣ m :=
  gcdQuot_dvd_self m (Nat.lcmUpto r)

/-- Integer-cast form of $\mathcal{M}(m, r) \mid m$. -/
theorem natCast_lcmGcdQuot_dvd_self (m r : ℕ) : (lcmGcdQuot m r : ℤ) ∣ (m : ℤ) :=
  Int.ofNat_dvd.mpr (lcmGcdQuot_dvd_self m r)

/-- For $1 \le j \le r$, $\mathcal{M}(m, r) \mid \mu(m, j)$. -/
theorem lcmGcdQuot_dvd_gcdQuot {m j r : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    lcmGcdQuot m r ∣ gcdQuot m j :=
  gcdQuot_dvd_gcdQuot_of_dvd_right m (Nat.dvd_lcmUpto hj1 hjr)

/-- Integer-cast form of $\mathcal{M}(m, r) \mid \mu(m, j)$ for $1 \le j \le r$. -/
theorem natCast_lcmGcdQuot_dvd_gcdQuot {m j r : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    (lcmGcdQuot m r : ℤ) ∣ (gcdQuot m j : ℤ) :=
  Int.ofNat_dvd.mpr (lcmGcdQuot_dvd_gcdQuot hj1 hjr)

/-- Special case $\mathcal{M}(m, r) \mid \mu(m, r)$ for $r \ge 1$. -/
theorem lcmGcdQuot_dvd_gcdQuot_self {m r : ℕ} (hr : 1 ≤ r) :
    lcmGcdQuot m r ∣ gcdQuot m r :=
  lcmGcdQuot_dvd_gcdQuot hr le_rfl

/-- Antitonicity of $\mathcal{M}(m, r)$ with respect to divisibility: if $r_1 \le r_2$, then
$\mathcal{M}(m, r_2) \mid \mathcal{M}(m, r_1)$. -/
theorem lcmGcdQuot_anti_dvd {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    lcmGcdQuot m r₂ ∣ lcmGcdQuot m r₁ :=
  gcdQuot_dvd_gcdQuot_of_dvd_right m (Nat.lcmUpto_dvd_lcmUpto h)

/-- Integer-cast form of $\mathcal{M}(m, r_2) \mid \mathcal{M}(m, r_1)$ for $r_1 \le r_2$. -/
theorem natCast_lcmGcdQuot_anti_dvd {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (lcmGcdQuot m r₂ : ℤ) ∣ (lcmGcdQuot m r₁ : ℤ) :=
  Int.ofNat_dvd.mpr (lcmGcdQuot_anti_dvd h)

private lemma gcd_gcdQuot (m a b : ℕ) :
    Nat.gcd (gcdQuot m a) (gcdQuot m b) = gcdQuot m (Nat.lcm a b) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  rcases a.eq_zero_or_pos with rfl | ha
  · simp [gcdQuot, Nat.div_self hm]
  rcases b.eq_zero_or_pos with rfl | hb
  · simp [gcdQuot, Nat.div_self hm]
  have hqa : gcdQuot m a ≠ 0 := (gcdQuot_pos hm a).ne'
  have hqb : gcdQuot m b ≠ 0 := (gcdQuot_pos hm b).ne'
  have hql : gcdQuot m (Nat.lcm a b) ≠ 0 := (gcdQuot_pos hm (Nat.lcm a b)).ne'
  have hga : Nat.gcd m a ≠ 0 := (Nat.gcd_pos_of_pos_left a hm).ne'
  have hgb : Nat.gcd m b ≠ 0 := (Nat.gcd_pos_of_pos_left b hm).ne'
  have hlab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have hgl : Nat.gcd m (Nat.lcm a b) ≠ 0 := (Nat.gcd_pos_of_pos_left (Nat.lcm a b) hm).ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (gcdQuot_pos hm a)).ne' hql
  intro p
  rw [Nat.factorization_gcd hqa hqb, gcdQuot_def, gcdQuot_def, gcdQuot_def,
    Nat.factorization_div (Nat.gcd_dvd_left m a),
    Nat.factorization_div (Nat.gcd_dvd_left m b),
    Nat.factorization_div (Nat.gcd_dvd_left m (Nat.lcm a b)),
    Nat.factorization_gcd hm.ne' ha.ne',
    Nat.factorization_gcd hm.ne' hb.ne',
    Nat.factorization_gcd hm.ne' hlab,
    Nat.factorization_lcm ha.ne' hb.ne']
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, Finsupp.tsub_apply]
  omega

private lemma finset_gcd_gcdQuot {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (m : ℕ)
    (f : ι → ℕ) : s.gcd (fun j ↦ gcdQuot m (f j)) = gcdQuot m (s.lcm f) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [Finset.gcd_singleton, Finset.lcm_singleton]
  | cons a t hat _ ih =>
    rw [Finset.cons_eq_insert, Finset.gcd_insert, Finset.lcm_insert, ih]
    exact gcd_gcdQuot m (f a) (t.lcm f)

/-- Identity $\gcd_{1 \le j \le r} \mu(m, j) = \mathcal{M}(m, r)$ for $r \ge 1$. -/
theorem gcd_Icc_gcdQuot_eq_lcmGcdQuot {m r : ℕ} (hr : 1 ≤ r) :
    (Finset.Icc 1 r).gcd (fun j ↦ gcdQuot m j) = lcmGcdQuot m r :=
  finset_gcd_gcdQuot (Finset.nonempty_Icc.mpr hr) m id

/-- If every prime divisor of $m$ strictly exceeds $r$, then $\mathcal{M}(m, r) = m$. -/
theorem lcmGcdQuot_eq_self_of_forall_prime_dvd {m r : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ m → r < p) : lcmGcdQuot m r = m := by
  have hcop : Nat.gcd m (Nat.lcmUpto r) = 1 := by
    by_contra hg1
    have hp : (Nat.gcd m (Nat.lcmUpto r)).minFac.Prime := Nat.minFac_prime hg1
    have hpdvd : (Nat.gcd m (Nat.lcmUpto r)).minFac ∣ Nat.gcd m (Nat.lcmUpto r) :=
      Nat.minFac_dvd (Nat.gcd m (Nat.lcmUpto r))
    have hpm : (Nat.gcd m (Nat.lcmUpto r)).minFac ∣ m :=
      hpdvd.trans (Nat.gcd_dvd_left m (Nat.lcmUpto r))
    have hplcm : (Nat.gcd m (Nat.lcmUpto r)).minFac ∣ Nat.lcmUpto r :=
      hpdvd.trans (Nat.gcd_dvd_right m (Nat.lcmUpto r))
    have hple : (Nat.gcd m (Nat.lcmUpto r)).minFac ≤ r :=
      (Nat.Prime.dvd_lcmUpto_iff hp).mp hplcm
    have hlt : r < (Nat.gcd m (Nat.lcmUpto r)).minFac := h _ hp hpm
    omega
  rw [lcmGcdQuot_def, hcop, Nat.div_one]

/-! ### Atkin-type decimation operator $U_m$ and pole series $h_r(X)$ -/

/-- For a semiring $R$ and $m \in \mathbb{N}$, `atkinU R m` is the $R$-linear
decimation operator $U_m : R\llbracket X \rrbracket \to R\llbracket X \rrbracket$ sending
$\sum_{n \ge 0} a(n) X^n$ to $\sum_{n \ge 0} a(mn) X^n$. -/
noncomputable def atkinU (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun f := mk fun n ↦ coeff (m * n) f
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

/-- Unfolded evaluation of `atkinU`. -/
theorem atkinU_def (R : Type*) [Semiring R] (m : ℕ) (f : R⟦X⟧) :
    atkinU R m f = mk fun n ↦ coeff (m * n) f := by
  rfl

/-- Bundled linear-map composition rule $U_{m_2} \circ U_{m_1} = U_{m_1 m_2}$. -/
theorem atkinU_comp (R : Type*) [Semiring R] (m₁ m₂ : ℕ) :
    (atkinU R m₂).comp (atkinU R m₁) = atkinU R (m₁ * m₂) := by
  ext f n
  simp [atkinU, mul_assoc]

section Semiring

variable {R : Type*} [Semiring R]

@[simp, grind =]
theorem coeff_atkinU (m n : ℕ) (f : R⟦X⟧) : coeff n (atkinU R m f) = coeff (m * n) f := by
  simp [atkinU]

@[simp, grind =]
theorem constantCoeff_atkinU (m : ℕ) (f : R⟦X⟧) :
    constantCoeff (atkinU R m f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_atkinU, mul_zero, coeff_zero_eq_constantCoeff]

@[simp, grind =]
theorem atkinU_one_left (f : R⟦X⟧) : atkinU R 1 f = f := by
  ext n
  simp

/-- Action of $U_m$ on constant power series for $m \ge 1$. -/
theorem atkinU_C {m : ℕ} (hm : 1 ≤ m) (c : R) : atkinU R m (C c) = C c := by
  ext (_ | n)
  · simp
  · have hmn : m * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero n)
    simp [coeff_C, hmn]

/-- Action of $U_m$ on $1 \in R\llbracket X \rrbracket$ for $m \ge 1$. -/
theorem atkinU_one {m : ℕ} (hm : 1 ≤ m) : atkinU R m 1 = 1 := by
  simpa using atkinU_C (R := R) hm 1

@[simp, grind =]
theorem atkinU_C_mul (m : ℕ) (c : R) (f : R⟦X⟧) :
    atkinU R m (C c * f) = C c * atkinU R m f := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]

/-- Composition rule $U_{m_2}(U_{m_1} f) = U_{m_1 m_2} f$. -/
theorem atkinU_comp_atkinU (m₁ m₂ : ℕ) (f : R⟦X⟧) :
    atkinU R m₂ (atkinU R m₁ f) = atkinU R (m₁ * m₂) f := by
  ext n
  simp [mul_assoc]

/-- Compatibility of `atkinU` with `PowerSeries.map` along a ring homomorphism. -/
theorem map_atkinU {S : Type*} [Semiring S] (φ : R →+* S) (m : ℕ) (f : R⟦X⟧) :
    map φ (atkinU R m f) = atkinU S m (map φ f) := by
  ext n
  simp

/-- The constant term of $U_m(X f)$ vanishes. -/
theorem constantCoeff_atkinU_X_mul (m : ℕ) (f : R⟦X⟧) :
    constantCoeff (atkinU R m (X * f)) = 0 := by
  simp

/-- The degree-$0$ coefficient of $U_m(X f)$ vanishes. -/
theorem coeff_zero_atkinU_X_mul (m : ℕ) (f : R⟦X⟧) :
    coeff 0 (atkinU R m (X * f)) = 0 := by
  simp

/-- For $m \ge 1$ and $n \ge 1$, the $n$-th coefficient of $U_m(X f)$ equals
`coeff (m * n - 1) f`. -/
theorem coeff_atkinU_X_mul_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : R⟦X⟧) :
    coeff n (atkinU R m (X * f)) = coeff (m * n - 1) f := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  conv_lhs => rw [coeff_atkinU, ← Nat.sub_add_cancel hmn, coeff_succ_X_mul]

/-- Series-level expansion of $U_m(X f)$ for $m \ge 1$. -/
theorem atkinU_X_mul {m : ℕ} (hm : 1 ≤ m) (f : R⟦X⟧) :
    atkinU R m (X * f) = mk fun n ↦ if n = 0 then 0 else coeff (m * n - 1) f := by
  ext (_ | n)
  · simp
  · simp [coeff_atkinU_X_mul_of_pos hm (Nat.succ_pos n)]

/-- Integer-indexed coefficient formula for $U_m(X f)$, where extending `k ↦ coeff k f` by $0$
outside $\mathbb{N}$ makes $a(mn - 1) = a(-1) = 0$ at $n = 0$ manifest. -/
theorem coeff_atkinU_X_mul_eq_extend (m n : ℕ) (f : R⟦X⟧) :
    coeff n (atkinU R m (X * f)) =
      Function.extend (Nat.cast : ℕ → ℤ) (fun k ↦ coeff k f) 0 ((m : ℤ) * (n : ℤ) - 1) := by
  rcases (m * n).eq_zero_or_pos with h0 | hpos
  · have hcast : (m : ℤ) * (n : ℤ) = 0 := by exact_mod_cast h0
    rw [coeff_atkinU, h0, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, hcast,
      zero_sub]
    symm
    apply Function.extend_apply'
    rintro ⟨k, hk⟩
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hcast : (m : ℤ) * (n : ℤ) - 1 = (k : ℤ) := by
      have hk' : (m : ℤ) * (n : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hk
      omega
    rw [coeff_atkinU, hk, coeff_succ_X_mul, hcast, Nat.cast_injective.extend_apply]

/-- Series-level expansion of $U_m(X f)$ using zero-extension of coefficients from $\mathbb{N}$
to $\mathbb{Z}$, valid for all $m \in \mathbb{N}$. -/
theorem atkinU_X_mul_eq_mk_extend (m : ℕ) (f : R⟦X⟧) :
    atkinU R m (X * f) =
      mk fun n ↦
        Function.extend (Nat.cast : ℕ → ℤ) (fun k ↦ coeff k f) 0 ((m : ℤ) * (n : ℤ) - 1) := by
  ext n
  rw [coeff_atkinU_X_mul_eq_extend, coeff_mk]

end Semiring

/-- For a commutative ring $R$ and $r \in \mathbb{N}$, `binomialPoleSeries R r` is
the formal power series $h_r(X) = X (1 - X)^{-(r+1)} \in R\llbracket X \rrbracket$. -/
noncomputable def binomialPoleSeries (R : Type*) [CommRing R] (r : ℕ) : R⟦X⟧ :=
  X * (invOneSubPow R (r + 1)).val

/-- Unfolded definition of `binomialPoleSeries`. -/
theorem binomialPoleSeries_def (R : Type*) [CommRing R] (r : ℕ) :
    binomialPoleSeries R r = X * (invOneSubPow R (r + 1)).val := by
  rfl

section CommRing

variable {R : Type*} [CommRing R]

/-- Projection formula $U_m(f(X) g(X^m)) = U_m(f(X)) g(X)$ for $m \ne 0$. -/
theorem atkinU_mul_expand {m : ℕ} (hm : m ≠ 0) (f g : R⟦X⟧) :
    atkinU R m (f * expand m hm g) = atkinU R m f * g := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  ext n
  rw [coeff_atkinU, coeff_mul, coeff_mul]
  let φ : ℕ × ℕ → ℕ × ℕ := fun q ↦ (m * q.1, m * q.2)
  have hsub : (Finset.antidiagonal n).image φ ⊆ Finset.antidiagonal (m * n) := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_antidiagonal, φ] at hp ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
    rw [← mul_add, hab]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [φ, coeff_atkinU, coeff_expand_mul]
    · intro q₁ _ q₂ _ h
      simp only [φ, Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hmpos h.1)
        (Nat.eq_of_mul_eq_mul_left hmpos h.2)
  · intro p hp hpnot
    have hndvd : ¬ m ∣ p.2 := by
      rintro ⟨b, hb⟩
      apply hpnot
      simp only [Finset.mem_antidiagonal] at hp
      have hbn : b ≤ n := by
        have hmb : m * b ≤ m * n := by omega
        exact Nat.le_of_mul_le_mul_left hmb hmpos
      have hp1 : p.1 = m * (n - b) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      simp only [Finset.mem_image, Finset.mem_antidiagonal, φ]
      exact ⟨(n - b, b), by omega, Prod.ext hp1.symm hb.symm⟩
    rw [coeff_expand_of_not_dvd m hm g hndvd, mul_zero]

/-- Commuted projection formula $U_m(g(X^m) f(X)) = g(X) U_m(f(X))$ for $m \ne 0$. -/
theorem atkinU_expand_mul {m : ℕ} (hm : m ≠ 0) (g f : R⟦X⟧) :
    atkinU R m (expand m hm g * f) = g * atkinU R m f := by
  rw [mul_comm, atkinU_mul_expand, mul_comm]

@[simp, grind =]
theorem constantCoeff_binomialPoleSeries (r : ℕ) :
    constantCoeff (binomialPoleSeries R r) = 0 := by
  simp [binomialPoleSeries]

/-- The degree-$0$ coefficient of $h_r(X)$ vanishes. -/
theorem coeff_zero_binomialPoleSeries (r : ℕ) :
    coeff 0 (binomialPoleSeries R r) = 0 := by
  simp

@[simp, grind =]
theorem coeff_succ_binomialPoleSeries (n r : ℕ) :
    coeff (n + 1) (binomialPoleSeries R r) = ((n + r).choose r : R) := by
  rw [binomialPoleSeries, coeff_succ_X_mul, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
    add_comm r n]

/-- For $n \ge 1$, the $n$-th coefficient of $h_r(X)$ is $\binom{n + r - 1}{r}$. -/
theorem coeff_binomialPoleSeries_of_pos {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    coeff n (binomialPoleSeries R r) = ((n + r - 1).choose r : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_succ_binomialPoleSeries, Nat.add_right_comm k 1 r, Nat.add_sub_cancel]

/-- Clearing the pole of $h_r(X)$: $h_r(X) (1 - X)^{r+1} = X$. -/
theorem binomialPoleSeries_mul_one_sub_pow (r : ℕ) :
    binomialPoleSeries R r * (1 - X) ^ (r + 1) = X := by
  rw [binomialPoleSeries, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, mul_one]

/-- Shift relation $(1 - X)^{-1} h_r(X) = h_{r+1}(X)$. -/
theorem invOneSubPow_one_mul_binomialPoleSeries (r : ℕ) :
    (invOneSubPow R 1).val * binomialPoleSeries R r = binomialPoleSeries R (r + 1) := by
  rw [binomialPoleSeries, binomialPoleSeries, ← mul_assoc, mul_comm (invOneSubPow R 1).val X,
    mul_assoc, ← Units.val_mul, ← invOneSubPow_add, add_comm 1 (r + 1)]

/-- Right-multiplied shift relation $h_r(X) (1 - X)^{-1} = h_{r+1}(X)$. -/
theorem binomialPoleSeries_mul_invOneSubPow_one (r : ℕ) :
    binomialPoleSeries R r * (invOneSubPow R 1).val = binomialPoleSeries R (r + 1) := by
  rw [mul_comm, invOneSubPow_one_mul_binomialPoleSeries]

@[simp, grind =]
theorem map_binomialPoleSeries {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) :
    map φ (binomialPoleSeries R r) = binomialPoleSeries S r := by
  ext (_ | n) <;> simp

/-- Fixed-point identity $U_m(h_0) = h_0$, i.e. $U_m(X / (1 - X)) = X / (1 - X)$, for $m \ge 1$. -/
theorem atkinU_binomialPoleSeries_zero {m : ℕ} (hm : 1 ≤ m) :
    atkinU R m (binomialPoleSeries R 0) = binomialPoleSeries R 0 := by
  ext (_ | n)
  · simp
  · have hmn : 1 ≤ m * (n + 1) := Nat.mul_pos hm (Nat.succ_pos n)
    rw [coeff_atkinU, coeff_binomialPoleSeries_of_pos hmn, coeff_succ_binomialPoleSeries]
    simp

end CommRing

/-! ### Rødseth–Sellers binomial expansion coefficients $\alpha_{m, r}(i)$ -/

private noncomputable def rodsethPoly (m r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range r,
    Polynomial.C (((∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ j) ^ (r + 1)).coeff
      (m * (k + 1) - 1)) * Polynomial.X ^ k

private lemma one_sub_X_mul_geom_sum (m : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) * (∑ j ∈ Finset.range m, Polynomial.X ^ j) =
      1 - Polynomial.X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma coeff_geom_sum_pow_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∀ {d k : ℕ}, d * (m - 1) < k →
      (((∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ j) ^ d).coeff k) = 0
  | 0, k, hk => by
    have hk0 : k ≠ 0 := by omega
    rw [pow_zero, Polynomial.coeff_one]
    simp [hk0]
  | d + 1, k, hk => by
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_antidiagonal] at hp
    by_cases h1 : d * (m - 1) < p.1
    · rw [coeff_geom_sum_pow_eq_zero hm h1, zero_mul]
    · have hp2 : m ≤ p.2 := by
        have hle : d * (m - 1) + (m - 1) < p.1 + p.2 := by
          rw [hp]
          simpa [Nat.succ_mul] using hk
        omega
      have h0 : (∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ j).coeff p.2 = 0 := by
        rw [Polynomial.finsetSum_coeff]
        simp [Polynomial.coeff_X_pow, show p.2 ∉ Finset.range m by simp [hp2]]
      rw [h0, mul_zero]

private lemma coeff_one_sub_X_pow_eq_zero :
    ∀ {d k : ℕ}, d < k → ((1 - Polynomial.X : Polynomial ℤ) ^ d).coeff k = 0
  | 0, k, hk => by
    have hk0 : k ≠ 0 := by omega
    rw [pow_zero, Polynomial.coeff_one]
    simp [hk0]
  | d + 1, k, hk => by
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_antidiagonal] at hp
    by_cases h1 : d < p.1
    · rw [coeff_one_sub_X_pow_eq_zero h1, zero_mul]
    · have hp2 : 2 ≤ p.2 := by omega
      have h0 : (1 - Polynomial.X : Polynomial ℤ).coeff p.2 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
        omega
      rw [h0, mul_zero]

private lemma coeff_rodsethPoly (m r k : ℕ) :
    (rodsethPoly m r).coeff k =
      if k < r then
        (((∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ j) ^ (r + 1)).coeff
          (m * (k + 1) - 1))
      else 0 := by
  rw [rodsethPoly, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow]

/-- For natural numbers $m, r, i$, `rodsethAlpha m r i` is the integer coefficient
$\alpha_{m, r}(i)$ in the Rødseth–Sellers binomial identity
$\binom{mn + r - 1}{r} = \sum_{i=1}^r \alpha_{m, r}(i) \binom{n + i - 1}{i}$, extended by the
boundary values $\alpha_{m, 0}(0) = 1$, $\alpha_{m, r}(0) = 0$ for $r \ge 1$, and
$\alpha_{m, r}(i) = 0$ for $i > r$. -/
noncomputable def rodsethAlpha (m r i : ℕ) : ℤ :=
  if r = 0 then
    if i = 0 then 1 else 0
  else if 1 ≤ i ∧ i ≤ r then
    ((rodsethPoly m r).comp (1 - Polynomial.X)).coeff (r - i)
  else
    0

/-- Unfolded definition of `rodsethAlpha`. -/
theorem rodsethAlpha_def (m r i : ℕ) :
    rodsethAlpha m r i =
      if r = 0 then
        if i = 0 then 1 else 0
      else if 1 ≤ i ∧ i ≤ r then
        ((∑ k ∈ Finset.range r,
            Polynomial.C
                (((∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ j) ^ (r + 1)).coeff
                  (m * (k + 1) - 1)) *
              Polynomial.X ^ k).comp
          (1 - Polynomial.X)).coeff (r - i)
      else
        0 := by
  rfl

/-- Unfolded characterization of `rodsethAlpha` at $r = 0$. -/
@[simp, grind =]
theorem rodsethAlpha_zero_left_r (m i : ℕ) :
    rodsethAlpha m 0 i = if i = 0 then 1 else 0 := by
  simp [rodsethAlpha]

@[simp, grind =]
theorem rodsethAlpha_succ_zero (m r : ℕ) : rodsethAlpha m (r + 1) 0 = 0 := by
  simp [rodsethAlpha]

/-- For $r \ge 1$, $\alpha_{m, r}(0) = 0$. -/
theorem rodsethAlpha_zero_of_pos {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : rodsethAlpha m r 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact rodsethAlpha_succ_zero m k

/-- For $i > r$, $\alpha_{m, r}(i) = 0$. -/
@[simp, grind =]
theorem rodsethAlpha_eq_zero_of_lt {m r i : ℕ} (h : r < i) : rodsethAlpha m r i = 0 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · have hi : i ≠ 0 := by omega
    simp [rodsethAlpha, hi]
  · have hnot : ¬ (1 ≤ i ∧ i ≤ r) := by omega
    simp [rodsethAlpha, hr.ne', hnot]

private lemma rodsethPoly_eq_sum_Icc (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    rodsethPoly m r =
      ∑ i ∈ Finset.Icc 1 r,
        Polynomial.C (rodsethAlpha m r i) * (1 - Polynomial.X) ^ (r - i) := by
  have hr0 : r ≠ 0 := by omega
  let Q : Polynomial ℤ := (rodsethPoly m r).comp (1 - Polynomial.X)
  have hQ_eq : rodsethPoly m r =
      ∑ k ∈ Finset.range r, Polynomial.C ((rodsethPoly m r).coeff k) * Polynomial.X ^ k := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    rw [coeff_rodsethPoly]
    split_ifs <;> rfl
  have hQ_sum : Q =
      ∑ k ∈ Finset.range r,
        Polynomial.C ((rodsethPoly m r).coeff k) * (1 - Polynomial.X) ^ k := by
    dsimp only [Q]
    conv_lhs => rw [hQ_eq]
    simp [Polynomial.sum_comp, Polynomial.X_comp]
  have hQ_high : ∀ d : ℕ, r ≤ d → Q.coeff d = 0 := by
    intro d hd
    rw [hQ_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, coeff_one_sub_X_pow_eq_zero (by omega), mul_zero]
  have hQ_trunc : Q = ∑ d ∈ Finset.range r, Polynomial.C (Q.coeff d) * Polynomial.X ^ d := by
    ext d
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hd
    · rfl
    · exact hQ_high d (by omega)
  have hinv : Q.comp (1 - Polynomial.X) = rodsethPoly m r := by
    dsimp only [Q]
    rw [Polynomial.comp_assoc]
    simp
  rw [← hinv]
  conv_lhs => rw [hQ_trunc]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp]
  refine Finset.sum_nbij' (fun d ↦ r - d) (fun i ↦ r - i) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.mem_Icc]
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro d hd
    rw [Finset.mem_range] at hd
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro d hd
    rw [Finset.mem_range] at hd
    have hmem : 1 ≤ r - d ∧ r - d ≤ r := by omega
    have hsub : r - (r - d) = d := by omega
    have hcoeff_eq : Q.coeff d = rodsethAlpha m r (r - d) := by
      simp [rodsethAlpha, hr0, hmem, hsub, Q]
    rw [hcoeff_eq, hsub]

private lemma atkinU_binomialPoleSeries_int {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    atkinU ℤ m (binomialPoleSeries ℤ r) =
      ∑ i ∈ Finset.Icc 1 r, rodsethAlpha m r i • binomialPoleSeries ℤ i := by
  have hm0 : m ≠ 0 := by omega
  let G : Polynomial ℤ := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hG_poly : ((1 - Polynomial.X) * G) ^ (r + 1) = (1 - Polynomial.X ^ m) ^ (r + 1) := by
    rw [one_sub_X_mul_geom_sum]
  have hG_ps : (1 - X : ℤ⟦X⟧) ^ (r + 1) * ((G ^ (r + 1) : Polynomial ℤ) : ℤ⟦X⟧) =
      expand m hm0 ((1 - X : ℤ⟦X⟧) ^ (r + 1)) := by
    have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hG_poly
    rw [mul_pow] at hcoe
    simpa [map_pow, map_mul, map_sub, map_one, expand_X] using hcoe
  have hmul_exp :
      binomialPoleSeries ℤ r * expand m hm0 ((1 - X : ℤ⟦X⟧) ^ (r + 1)) =
        X * ((G ^ (r + 1) : Polynomial ℤ) : ℤ⟦X⟧) := by
    rw [← hG_ps, ← mul_assoc, binomialPoleSeries_mul_one_sub_pow]
  have hU_lhs :
      atkinU ℤ m (binomialPoleSeries ℤ r) * (1 - X : ℤ⟦X⟧) ^ (r + 1) =
        atkinU ℤ m (X * ((G ^ (r + 1) : Polynomial ℤ) : ℤ⟦X⟧)) := by
    rw [← atkinU_mul_expand hm0, hmul_exp]
  have hU_rhs :
      atkinU ℤ m (X * ((G ^ (r + 1) : Polynomial ℤ) : ℤ⟦X⟧)) =
        X * ((rodsethPoly m r : Polynomial ℤ) : ℤ⟦X⟧) := by
    ext (_ | k)
    · simp
    · rw [coeff_atkinU_X_mul_of_pos hm (Nat.add_one_pos k), coeff_succ_X_mul, Polynomial.coeff_coe,
        Polynomial.coeff_coe, coeff_rodsethPoly]
      split_ifs with hkr
      · rfl
      · apply coeff_geom_sum_pow_eq_zero hm
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [Nat.add_sub_cancel]
        have hle : (m' + 1) * (r + 1) ≤ (m' + 1) * (k + 1) :=
          Nat.mul_le_mul_left (m' + 1) (by omega)
        have hid : (r + 1) * m' + (r + 1) = (m' + 1) * (r + 1) := by ring
        omega
  have hclear :
      atkinU ℤ m (binomialPoleSeries ℤ r) * (1 - X : ℤ⟦X⟧) ^ (r + 1) =
        X * ((rodsethPoly m r : Polynomial ℤ) : ℤ⟦X⟧) :=
    hU_lhs.trans hU_rhs
  have hmul_inv := congrArg (· * (invOneSubPow ℤ (r + 1)).val) hclear
  have hlhs_simp :
      atkinU ℤ m (binomialPoleSeries ℤ r) * (1 - X : ℤ⟦X⟧) ^ (r + 1) *
          (invOneSubPow ℤ (r + 1)).val =
        atkinU ℤ m (binomialPoleSeries ℤ r) := by
    rw [mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, mul_one]
  rw [hlhs_simp, rodsethPoly_eq_sum_Icc m hr] at hmul_inv
  rw [hmul_inv, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
  have hadd : i + 1 + (r - i) = r + 1 := by omega
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X]
  rw [← smul_eq_C_mul]
  calc
    X * (rodsethAlpha m r i • (1 - X : ℤ⟦X⟧) ^ (r - i)) * (invOneSubPow ℤ (r + 1)).val =
        rodsethAlpha m r i •
          (X * ((1 - X : ℤ⟦X⟧) ^ (r - i) * (invOneSubPow ℤ (i + 1 + (r - i))).val)) := by
      rw [hadd, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = rodsethAlpha m r i • binomialPoleSeries ℤ i := by
      rw [one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val, binomialPoleSeries]

/-- Action of $U_m$ on $h_r$ for $m \ge 1$ and $r \ge 1$:
$U_m h_r = \sum_{i=1}^r \alpha_{m, r}(i) h_i$. -/
theorem atkinU_binomialPoleSeries {R : Type*} [CommRing R] {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    atkinU R m (binomialPoleSeries R r) =
      ∑ i ∈ Finset.Icc 1 r, rodsethAlpha m r i • binomialPoleSeries R i := by
  have hint := congrArg (map (Int.castRingHom R)) (atkinU_binomialPoleSeries_int hm hr)
  simpa [map_atkinU, map_sum, map_zsmul] using hint

/-- Unified expansion $U_m h_r = \sum_{i=0}^r \alpha_{m, r}(i) h_i$ valid for all $r \ge 0$
(including $r = 0$, where $\alpha_{m, 0}(0) = 1$ gives $U_m h_0 = h_0$). -/
theorem atkinU_binomialPoleSeries_eq_sum_Icc_zero {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (r : ℕ) :
    atkinU R m (binomialPoleSeries R r) =
      ∑ i ∈ Finset.Icc 0 r, rodsethAlpha m r i • binomialPoleSeries R i := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [atkinU_binomialPoleSeries_zero hm]
  · have hsplit : Finset.Icc 0 r = insert 0 (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), rodsethAlpha_zero_of_pos hr m, zero_smul, zero_add,
      atkinU_binomialPoleSeries hm hr]

/-- Generalized Rødseth–Sellers binomial expansion for $m \ge 1$, $r \ge 1$, and all
$n \in \mathbb{N}$:
$\binom{mn + r - 1}{r} = \sum_{i=1}^r \alpha_{m, r}(i) \binom{n + i - 1}{i}$. -/
theorem rodsethAlpha_choose_eq_of_one_le {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (n : ℕ) :
    ((m * n + r - 1).choose r : ℤ) =
      ∑ i ∈ Finset.Icc 1 r, rodsethAlpha m r i * ((n + i - 1).choose i : ℤ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hlhs : (m * 0 + r - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hlhs, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hrhs : (i - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [zero_add, hrhs, Nat.cast_zero, mul_zero]
  · have hps :=
      congrArg (PowerSeries.coeff n) (atkinU_binomialPoleSeries (R := ℤ) hm hr)
    have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
    rw [coeff_atkinU, coeff_binomialPoleSeries_of_pos hmn, map_sum] at hps
    rw [hps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coeff_binomialPoleSeries_of_pos hn]

/-- Rødseth–Sellers binomial expansion for $m \ge 2$, $r \ge 1$, and all $n \in \mathbb{N}$:
$\binom{mn + r - 1}{r} = \sum_{i=1}^r \alpha_{m, r}(i) \binom{n + i - 1}{i}$. -/
theorem rodsethAlpha_choose_eq {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (n : ℕ) :
    ((m * n + r - 1).choose r : ℤ) =
      ∑ i ∈ Finset.Icc 1 r, rodsethAlpha m r i * ((n + i - 1).choose i : ℤ) :=
  rodsethAlpha_choose_eq_of_one_le (by omega) hr n

/-- Linear independence of the shifted binomial basis $\{\binom{n + i - 1}{i}\}_{1 \le i \le r}$
across $n \ge 1$: any two coefficient families $\alpha, \beta$ with equal binomial sums for all
$n \ge 1$ agree on $\{1, \dots, r\}$. -/
theorem eq_of_forall_choose_sum_eq {r : ℕ} {α β : ℕ → ℤ}
    (h : ∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 1 r, α i * ((n + i - 1).choose i : ℤ) =
        ∑ i ∈ Finset.Icc 1 r, β i * ((n + i - 1).choose i : ℤ))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 r) : α i = β i := by
  have hps :
      (∑ j ∈ Finset.Icc 1 r, α j • binomialPoleSeries ℤ j) =
        ∑ j ∈ Finset.Icc 1 r, β j • binomialPoleSeries ℤ j := by
    ext (_ | k)
    · simp [map_sum]
    · simp only [map_sum, map_zsmul,
        coeff_binomialPoleSeries_of_pos (Nat.add_one_pos k), smul_eq_mul]
      exact h (k + 1) (Nat.add_one_pos k)
  have hclear : ∀ γ : ℕ → ℤ,
      (∑ j ∈ Finset.Icc 1 r, γ j • binomialPoleSeries ℤ j) *
          (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1) =
        PowerSeries.X *
          (((∑ j ∈ Finset.Icc 1 r,
              Polynomial.C (γ j) * (1 - Polynomial.X : Polynomial ℤ) ^ (r - j)) :
            Polynomial ℤ) : PowerSeries ℤ) := by
    intro γ
    rw [Finset.sum_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hjr⟩ := Finset.mem_Icc.mp hj
    have hexp : r + 1 = (j + 1) + (r - j) := by omega
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
    have hC : PowerSeries.C (γ j) = (γ j : PowerSeries ℤ) :=
      map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) (γ j)
    rw [hexp, pow_add, zsmul_eq_mul, hC]
    calc
      (γ j : PowerSeries ℤ) * binomialPoleSeries ℤ j *
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ (j + 1) * (1 - PowerSeries.X) ^ (r - j)) =
        (γ j : PowerSeries ℤ) *
          (binomialPoleSeries ℤ j * (1 - PowerSeries.X) ^ (j + 1)) *
            (1 - PowerSeries.X) ^ (r - j) := by ring
      _ = PowerSeries.X * ((γ j : PowerSeries ℤ) * (1 - PowerSeries.X) ^ (r - j)) := by
        rw [binomialPoleSeries_mul_one_sub_pow]
        ring
  have hmul := congrArg (· * (1 - PowerSeries.X : PowerSeries ℤ) ^ (r + 1)) hps
  rw [hclear α, hclear β] at hmul
  have hpoly :
      (∑ j ∈ Finset.Icc 1 r,
          Polynomial.C (α j) * (1 - Polynomial.X : Polynomial ℤ) ^ (r - j)) =
        ∑ j ∈ Finset.Icc 1 r,
          Polynomial.C (β j) * (1 - Polynomial.X : Polynomial ℤ) ^ (r - j) := by
    ext k
    have hk := congrArg (PowerSeries.coeff (k + 1)) hmul
    simpa [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe] using hk
  have hcomp := congrArg (fun P : Polynomial ℤ ↦ P.comp (1 - Polynomial.X)) hpoly
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel] at hcomp
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff (r - i)) hcomp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at hcoeff
  obtain ⟨hi1, hir⟩ := Finset.mem_Icc.mp hi
  have hlhs :
      (∑ x ∈ Finset.Icc 1 r, if r - i = r - x then α x else 0) = α i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      obtain ⟨_, hjr⟩ := Finset.mem_Icc.mp hj
      have hne : r - i ≠ r - j := by omega
      simp [hne]
    · intro hnot
      exact absurd hi hnot
  have hrhs :
      (∑ x ∈ Finset.Icc 1 r, if r - i = r - x then β x else 0) = β i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      obtain ⟨_, hjr⟩ := Finset.mem_Icc.mp hj
      have hne : r - i ≠ r - j := by omega
      simp [hne]
    · intro hnot
      exact absurd hi hnot
  omega

/-- Uniqueness characterization of `rodsethAlpha`: any function
$\alpha : \mathbb{N} \to \mathbb{Z}$ satisfying
$\binom{mn + r - 1}{r} = \sum_{i=1}^r \alpha(i) \binom{n + i - 1}{i}$ for all $n \ge 1$
agrees with `rodsethAlpha m r` on $\{1, \dots, r\}$. -/
theorem eq_rodsethAlpha_of_forall_choose_eq {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) {α : ℕ → ℤ}
    (hα : ∀ n : ℕ, 1 ≤ n →
      ((m * n + r - 1).choose r : ℤ) =
        ∑ i ∈ Finset.Icc 1 r, α i * ((n + i - 1).choose i : ℤ))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 r) : α i = rodsethAlpha m r i := by
  refine eq_of_forall_choose_sum_eq (fun n hn ↦ ?_) hi
  rw [← hα n hn, rodsethAlpha_choose_eq_of_one_le hm hr n]

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 r, f i = ∑ i : Fin r, f (i.1 + 1) := by
  symm
  refine Finset.sum_bij (fun (i : Fin r) _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc]
    exact ⟨Nat.add_one_pos i.1, i.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro b hb
    obtain ⟨hb1, hbr⟩ := Finset.mem_Icc.mp hb
    exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intros
    rfl

/-- Existence and uniqueness of the Rødseth–Sellers coefficients $\alpha_{m, r}(i)$ for $m \ge 2$
and $r \ge 1$. -/
theorem existsUnique_rodsethAlpha {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    ∃! α : Fin r → ℤ, ∀ n : ℕ, 1 ≤ n →
      ((m * n + r - 1).choose r : ℤ) =
        ∑ i : Fin r, α i * ((n + i.1).choose (i.1 + 1) : ℤ) := by
  refine ⟨fun i ↦ rodsethAlpha m r (i.1 + 1), ?_, ?_⟩
  · intro n _
    rw [rodsethAlpha_choose_eq hm hr n, sum_Icc_one_eq_sum_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni : n + (i.1 + 1) - 1 = n + i.1 := by omega
    rw [hni]
  · intro α hα
    funext i
    let α' : ℕ → ℤ := fun j ↦ if h : 1 ≤ j ∧ j ≤ r then α ⟨j - 1, by omega⟩ else 0
    have hα' : ∀ n : ℕ, 1 ≤ n →
        ((m * n + r - 1).choose r : ℤ) =
          ∑ j ∈ Finset.Icc 1 r, α' j * ((n + j - 1).choose j : ℤ) := by
      intro n hn
      rw [hα n hn, sum_Icc_one_eq_sum_fin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ r := ⟨Nat.add_one_pos k.1, k.2⟩
      have hnk : n + (k.1 + 1) - 1 = n + k.1 := by omega
      simp [α', hk, hnk]
    have heq := eq_rodsethAlpha_of_forall_choose_eq (by omega) hr hα'
      (Finset.mem_Icc.mpr ⟨Nat.add_one_pos i.1, i.2⟩)
    have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ r := ⟨Nat.add_one_pos i.1, i.2⟩
    simpa [α', hi] using heq

/-- Evaluation $\alpha_{m, 1}(1) = m$ for $m \ge 1$. -/
theorem rodsethAlpha_one_one {m : ℕ} (hm : 1 ≤ m) : rodsethAlpha m 1 1 = (m : ℤ) := by
  have h := rodsethAlpha_choose_eq_of_one_le hm le_rfl 1
  simp at h
  exact h.symm

/-- Two-term recurrence for the Rødseth–Sellers coefficients: for $m \ge 1$, $r \ge 1$, and all
$i \in \mathbb{N}$,
$r \alpha_{m, r}(i) = mi \alpha_{m, r-1}(i-1) - (mi - r + 1) \alpha_{m, r-1}(i)$. -/
theorem mul_rodsethAlpha_recurrence {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (i : ℕ) :
    (r : ℤ) * rodsethAlpha m r i =
      (m * i : ℤ) * rodsethAlpha m (r - 1) (i - 1) -
        ((m * i : ℤ) - (r : ℤ) + 1) * rodsethAlpha m (r - 1) i := by
  rcases i.eq_zero_or_pos with rfl | hi0
  · rw [rodsethAlpha_zero_of_pos hr m]
    rcases eq_or_lt_of_le hr with rfl | hr2
    · simp
    · simp [rodsethAlpha_zero_of_pos (by omega : 1 ≤ r - 1) m]
  rcases Nat.lt_or_ge r i with hri | hir
  · rw [rodsethAlpha_eq_zero_of_lt hri, rodsethAlpha_eq_zero_of_lt (by omega),
      rodsethAlpha_eq_zero_of_lt (by omega)]
    ring
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hi1 : i = 1 := by omega
    subst hi1
    simp [rodsethAlpha_one_one hm]
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr2
    have hr' : 1 ≤ r' + 1 := Nat.add_one_pos r'
    change ((r' + 2 : ℕ) : ℤ) * rodsethAlpha m (r' + 2) i =
      (m * i : ℤ) * rodsethAlpha m (r' + 1) (i - 1) -
        ((m * i : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) i
    refine eq_of_forall_choose_sum_eq (r := r' + 2)
      (α := fun j ↦ ((r' + 2 : ℕ) : ℤ) * rodsethAlpha m (r' + 2) j)
      (β := fun j ↦ (m * j : ℤ) * rodsethAlpha m (r' + 1) (j - 1) -
        ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j)
      (fun n hn ↦ ?_) (Finset.mem_Icc.mpr ⟨hi0, hir⟩)
    let K : ℕ := m * n + r'
    have hK_choose :
        ((r' + 2 : ℕ) : ℤ) * ((K + 1).choose (r' + 2) : ℤ) =
          ((K + 1 : ℕ) : ℤ) * (K.choose (r' + 1) : ℤ) := by
      have hnat := Nat.add_one_mul_choose_eq K (r' + 1)
      have hcast : ((K + 1 : ℕ) : ℤ) * (K.choose (r' + 1) : ℤ) =
          ((K + 1).choose (r' + 2) : ℤ) * ((r' + 2 : ℕ) : ℤ) := by exact_mod_cast hnat
      linarith
    have hlhs :
        ∑ j ∈ Finset.Icc 1 (r' + 2),
            ((r' + 2 : ℕ) : ℤ) * rodsethAlpha m (r' + 2) j * ((n + j - 1).choose j : ℤ) =
          ((r' + 2 : ℕ) : ℤ) * ((K + 1).choose (r' + 2) : ℤ) := by
      have hexp := rodsethAlpha_choose_eq_of_one_le hm (Nat.add_one_pos (r' + 1)) n
      have hK1 : m * n + (r' + 2) - 1 = K + 1 := by omega
      rw [hK1] at hexp
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hK_choose]
    have hexp' := rodsethAlpha_choose_eq_of_one_le hm hr' n
    have hK0 : m * n + (r' + 1) - 1 = K := by omega
    rw [hK0] at hexp'
    rw [hexp', Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 (r' + 1),
        ((K + 1 : ℕ) : ℤ) * (rodsethAlpha m (r' + 1) j * ((n + j - 1).choose j : ℤ)) =
          (m * (j + 1) : ℤ) * rodsethAlpha m (r' + 1) j * ((n + j).choose (j + 1) : ℤ) -
            ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j *
              ((n + j - 1).choose j : ℤ) := by
      intro j _
      have hj_id :
          ((n + j : ℕ) : ℤ) * ((n + j - 1).choose j : ℤ) =
            ((j + 1 : ℕ) : ℤ) * ((n + j).choose (j + 1) : ℤ) := by
        have hnj : n + j - 1 + 1 = n + j := by omega
        have hnat := Nat.add_one_mul_choose_eq (n + j - 1) j
        rw [hnj] at hnat
        have hcast : ((n + j : ℕ) : ℤ) * ((n + j - 1).choose j : ℤ) =
            ((n + j).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
        linarith
      have hK_split :
          ((K + 1 : ℕ) : ℤ) =
            (m : ℤ) * ((n + j : ℕ) : ℤ) - ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) := by
        dsimp only [K]
        push_cast
        ring
      calc
        ((K + 1 : ℕ) : ℤ) * (rodsethAlpha m (r' + 1) j * ((n + j - 1).choose j : ℤ)) =
            rodsethAlpha m (r' + 1) j *
                ((m : ℤ) * (((n + j : ℕ) : ℤ) * ((n + j - 1).choose j : ℤ))) -
              ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j *
                ((n + j - 1).choose j : ℤ) := by
          rw [hK_split]
          ring
        _ = (m * (j + 1) : ℤ) * rodsethAlpha m (r' + 1) j * ((n + j).choose (j + 1) : ℤ) -
              ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j *
                ((n + j - 1).choose j : ℤ) := by
          rw [hj_id]
          push_cast
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ j ∈ Finset.Icc 1 (r' + 1),
            (m * (j + 1) : ℤ) * rodsethAlpha m (r' + 1) j * ((n + j).choose (j + 1) : ℤ)) =
          ∑ j ∈ Finset.Icc 1 (r' + 2),
            (m * j : ℤ) * rodsethAlpha m (r' + 1) (j - 1) * ((n + j - 1).choose j : ℤ) := by
      have hsplit : Finset.Icc 1 (r' + 2) = insert 1 (Finset.Icc 2 (r' + 2)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, rodsethAlpha_zero_of_pos hr' m,
        mul_zero, zero_mul, zero_add]
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j _
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        omega
      · intro j _
        have hnj : n + (j + 1) - 1 = n + j := by omega
        rw [Nat.add_sub_cancel, hnj]
        push_cast
        ring
    have hsum2 :
        (∑ j ∈ Finset.Icc 1 (r' + 1),
            ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j *
              ((n + j - 1).choose j : ℤ)) =
          ∑ j ∈ Finset.Icc 1 (r' + 2),
            ((m * j : ℤ) - ((r' + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (r' + 1) j *
              ((n + j - 1).choose j : ℤ) := by
      have hsplit : Finset.Icc 1 (r' + 2) = insert (r' + 2) (Finset.Icc 1 (r' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), rodsethAlpha_eq_zero_of_lt (Nat.lt_succ_self _),
        mul_zero, zero_mul, zero_add]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Difference form of the recurrence for `rodsethAlpha`:
$r \alpha_{m, r}(i) - (r - 1) \alpha_{m, r-1}(i) =
mi (\alpha_{m, r-1}(i-1) - \alpha_{m, r-1}(i))$. -/
theorem mul_rodsethAlpha_sub_mul_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (i : ℕ) :
    (r : ℤ) * rodsethAlpha m r i - ((r : ℤ) - 1) * rodsethAlpha m (r - 1) i =
      (m * i : ℤ) * (rodsethAlpha m (r - 1) (i - 1) - rodsethAlpha m (r - 1) i) := by
  rw [mul_rodsethAlpha_recurrence hm hr i]
  ring

/-- Telescoping identity for `rodsethAlpha`:
$r \alpha_{m, r}(i) = mi \sum_{s=1}^r (\alpha_{m, s-1}(i-1) - \alpha_{m, s-1}(i))$. -/
theorem mul_rodsethAlpha_eq_sum_Icc {m : ℕ} (hm : 1 ≤ m) (r i : ℕ) :
    (r : ℤ) * rodsethAlpha m r i =
      (m * i : ℤ) *
        ∑ s ∈ Finset.Icc 1 r, (rodsethAlpha m (s - 1) (i - 1) - rodsethAlpha m (s - 1) i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hstep := mul_rodsethAlpha_sub_mul_pred hm (Nat.add_one_pos r) i
    rw [Nat.add_sub_cancel] at hstep
    rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel, mul_add, ← ih]
    push_cast at hstep ⊢
    linarith

/-- Divisibility $\mu(mi, r) \mid \alpha_{m, r}(i)$ for $m \ge 1$ and $r \ge 1$. -/
theorem gcdQuot_mul_dvd_rodsethAlpha {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (i : ℕ) :
    (gcdQuot (m * i) r : ℤ) ∣ rodsethAlpha m r i :=
  gcdQuot_dvd_of_mul_eq_mul hr (mul_rodsethAlpha_eq_sum_Icc hm r i)

/-- Divisibility $\mu(m, r) \mid \alpha_{m, r}(i)$ for $m \ge 1$ and $r \ge 1$. -/
theorem gcdQuot_dvd_rodsethAlpha {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (i : ℕ) :
    (gcdQuot m r : ℤ) ∣ rodsethAlpha m r i :=
  (natCast_gcdQuot_dvd_gcdQuot_mul_right m i r).trans (gcdQuot_mul_dvd_rodsethAlpha hm hr i)

/-- Divisibility $\mathcal{M}(m, r) \mid \alpha_{m, r}(i)$ for $m \ge 1$ and $r \ge 1$. -/
theorem lcmGcdQuot_dvd_rodsethAlpha {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (i : ℕ) :
    (lcmGcdQuot m r : ℤ) ∣ rodsethAlpha m r i :=
  (natCast_lcmGcdQuot_dvd_gcdQuot hr le_rfl).trans (gcdQuot_dvd_rodsethAlpha hm hr i)

/-- Closed form $\alpha_{m, r}(r) = m^r$ for $m \ge 1$ and all $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem rodsethAlpha_self {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    rodsethAlpha m r r = (m : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := mul_rodsethAlpha_recurrence hm (Nat.add_one_pos r) (r + 1)
    rw [Nat.add_sub_cancel, ih, rodsethAlpha_eq_zero_of_lt (Nat.lt_succ_self r), mul_zero,
      sub_zero] at hrec
    have hr0 : ((r + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr0
    rw [hrec]
    push_cast
    ring

/-- Doubled closed form $2 \alpha_{m, r}(r - 1) = -(r - 1)(m - 1) m^{r - 1}$ for $m \ge 1$ and
$r \ge 1$. -/
theorem two_mul_rodsethAlpha_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    2 * rodsethAlpha m r (r - 1) = -((r : ℤ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := mul_rodsethAlpha_recurrence hm (Nat.add_one_pos (k + 1)) (k + 1)
    have hk_ih := ih (Nat.add_one_pos k)
    change ((k + 2 : ℕ) : ℤ) * rodsethAlpha m (k + 2) (k + 1) =
      (m * (k + 1) : ℤ) * rodsethAlpha m (k + 1) k -
        ((m * (k + 1) : ℤ) - ((k + 2 : ℕ) : ℤ) + 1) * rodsethAlpha m (k + 1) (k + 1) at hrec
    change 2 * rodsethAlpha m (k + 1) k =
      -((k + 1 : ℕ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ k at hk_ih
    change 2 * rodsethAlpha m (k + 2) (k + 1) =
      -((k + 2 : ℕ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ (k + 1)
    rw [rodsethAlpha_self hm (k + 1)] at hrec
    apply mul_left_cancel₀ (by positivity : ((k + 2 : ℕ) : ℤ) ≠ 0)
    rw [pow_succ (m : ℤ) k] at hrec ⊢
    push_cast at hrec hk_ih ⊢
    linear_combination 2 * hrec + (m : ℤ) * ((k : ℤ) + 1) * hk_ih

/-- Closed form $\alpha_{m, r}(r - 1) = -((r - 1)(m - 1) m^{r - 1}) / 2$ for $m \ge 1$ and
$r \ge 1$. -/
theorem rodsethAlpha_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    rodsethAlpha m r (r - 1) =
      (-((r : ℤ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ (r - 1)) / 2 := by
  rw [← two_mul_rodsethAlpha_pred hm hr,
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- Divisibility $(m^{r-1} / \gcd(m, 2)) \mid \alpha_{m, r}(r - 1)$ for $m \ge 1$ and
$r \ge 2$. -/
theorem pow_div_gcd_two_dvd_rodsethAlpha_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    ((m ^ (r - 1) / Nat.gcd m 2 : ℕ) : ℤ) ∣ rodsethAlpha m r (r - 1) := by
  have hgcd : Nat.gcd (m ^ (r - 1)) 2 = Nat.gcd m 2 := by
    by_cases h2 : 2 ∣ m
    · have h2p : 2 ∣ m ^ (r - 1) := dvd_pow h2 (by omega)
      rw [Nat.gcd_eq_right h2p, Nat.gcd_eq_right h2]
    · have hcop : Nat.Coprime m 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |> Nat.Coprime.symm
      rw [(hcop.pow_left (r - 1)).gcd_eq_one, hcop.gcd_eq_one]
  have heq :
      (2 : ℤ) * rodsethAlpha m r (r - 1) =
        ((m ^ (r - 1) : ℕ) : ℤ) * (-((r : ℤ) - 1) * ((m : ℤ) - 1)) := by
    rw [two_mul_rodsethAlpha_pred hm (by omega), Nat.cast_pow]
    ring
  rw [← hgcd, ← gcdQuot_def]
  exact gcdQuot_dvd_of_mul_eq_mul (by decide : 0 < 2) heq

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast
    ring

private lemma six_mul_choose_three_int (m : ℕ) :
    6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ih]
    have h2 := two_mul_choose_two_int m
    push_cast
    linear_combination 3 * h2

/-- Evaluation $\alpha_{m, 2}(2) = m^2$ for $m \ge 1$. -/
theorem rodsethAlpha_two_two {m : ℕ} (hm : 1 ≤ m) : rodsethAlpha m 2 2 = (m : ℤ) ^ 2 :=
  rodsethAlpha_self hm 2

/-- Evaluation $\alpha_{m, 2}(1) = -\binom{m}{2}$ for $m \ge 1$. -/
theorem rodsethAlpha_two_one {m : ℕ} (hm : 1 ≤ m) : rodsethAlpha m 2 1 = -(m.choose 2 : ℤ) := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  have h1 := two_mul_rodsethAlpha_pred hm (by decide : 1 ≤ 2)
  have h2 := two_mul_choose_two_int m
  change 2 * rodsethAlpha m 2 1 = 2 * -(m.choose 2 : ℤ)
  change 2 * rodsethAlpha m 2 1 = -((2 : ℤ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ 1 at h1
  linear_combination h1 + h2

/-- Evaluation $\alpha_{m, 3}(3) = m^3$ for $m \ge 1$. -/
theorem rodsethAlpha_three_three {m : ℕ} (hm : 1 ≤ m) : rodsethAlpha m 3 3 = (m : ℤ) ^ 3 :=
  rodsethAlpha_self hm 3

/-- Evaluation $\alpha_{m, 3}(2) = -m^2 (m - 1)$ for $m \ge 1$. -/
theorem rodsethAlpha_three_two {m : ℕ} (hm : 1 ≤ m) :
    rodsethAlpha m 3 2 = -(m : ℤ) ^ 2 * ((m : ℤ) - 1) := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  have h1 := two_mul_rodsethAlpha_pred hm (by decide : 1 ≤ 3)
  change 2 * rodsethAlpha m 3 2 = -((3 : ℤ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ 2 at h1
  linear_combination h1

/-- Evaluation $\alpha_{m, 3}(1) = \binom{m}{3}$ for $m \ge 1$. -/
theorem rodsethAlpha_three_one {m : ℕ} (hm : 1 ≤ m) : rodsethAlpha m 3 1 = (m.choose 3 : ℤ) := by
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have hrec := mul_rodsethAlpha_recurrence hm (by decide : 1 ≤ 3) 1
  change (3 : ℤ) * rodsethAlpha m 3 1 =
    (m * 1 : ℤ) * rodsethAlpha m 2 0 - ((m * 1 : ℤ) - (3 : ℤ) + 1) * rodsethAlpha m 2 1 at hrec
  rw [rodsethAlpha_zero_of_pos (by decide : 1 ≤ 2) m, mul_zero, zero_sub] at hrec
  have h2 := two_mul_rodsethAlpha_pred hm (by decide : 1 ≤ 2)
  change 2 * rodsethAlpha m 2 1 = -((2 : ℤ) - 1) * ((m : ℤ) - 1) * (m : ℤ) ^ 1 at h2
  have h6 := six_mul_choose_three_int m
  linear_combination 2 * hrec - ((m : ℤ) - 2) * h2 - h6

end Papers.arxiv_2403_04495
