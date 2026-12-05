module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Notes on $2D$
   $\mathbb F_p$-Selberg integrals", arXiv:2409.08442 (v1), https://arxiv.org/abs/2409.08442.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Morris
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.Basic
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.HigherDim

import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.BetaIntegral
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Recursion for $2D$ $\mathbb{F}_p$-Selberg Integrals

This module formalizes Sections 1, 2, 3.1, and 3.2 of Alexander Varchenko,
*Notes on $2D$ $\mathbb{F}_p$-Selberg integrals* (`arXiv:2409.08442v1`), proved under standard Lean
axioms:

1. **Section 1 (Introduction)**: `thm_nd` specializes the $n$-dimensional $\mathbb{F}_p$-Selberg
   integral formula over $[1, \dots, 1]_p$ (`MvPolynomial.fpSelbergIntegral₁_eq`), valid for
   every prime $p$ (including $p = 2$) under $p - 1 \le a + b + (n - 1)c$ and
   $a + b + (2n - 2)c < 2p - 1$.
2. **Section 2 (Preliminary remarks)**:
   - `thm_L`, `thm_L_divMod`, `thm_L_zmod`: Lucas' theorem modulo a prime $p$, stated both for
     explicit base-$p$ expansions and via digit quotients/remainders;
   - `lem_ca`, `lem_ga`, `lem_ga_eq`: Wilson-type factorial complement and shifted binomial
     cancellation identities in $\mathbb{F}_p$;
   - `lem_St`: Stokes-like vanishing of $\mathbb{F}_p$-integrals of partial derivatives for
     polynomials with coefficients in an arbitrary $\mathbb{F}_p$-module $M$;
   - `bf1`, `bf2`: closed-form evaluation and vanishing of the univariate $\mathbb{F}_p$-Beta
     integral;
   - `thm_Mid_rat`, `thm_Mid`, `thm_Mim`: Morris' constant term identity indexed over
     $j \in \{1, \dots, n\}$ and its shifted Vandermonde-type form.
3. **Section 3.1 (Definition)**: `selbergMasterPoly2D`, `selbergInt2D`, `fpSelberg2D`, and their
   symmetry under $(l_1, l_2) \leftrightarrow (l_2, l_1)$ and agreement with
   `MvPolynomial.fpSelbergIntegral`.
4. **Section 3.2 (Recursion)**: `fpSelberg2D₁`, `fpSelberg2D₂`, Aomoto-type recursion identities
   `Ao1`, `Ao2`, `Ao3`, `Ao4`, parameter-shift corollaries `Ar1`, `Ar2` (for odd prime $p$), and
   iterated downward/upward shift formulas `fpSelberg2D_step_down_a`, `fpSelberg2D_step_up_a`,
   `fpSelberg2D_step_down_b`, `fpSelberg2D_step_up_b`.

## Main declarations

* `thm_nd`
* `thm_L`, `thm_L_divMod`, `thm_L_zmod`
* `lem_ca`, `lem_ga`, `lem_ga_eq`
* `lem_St`, `lem_St_ring`
* `bf1`, `bf2`
* `thm_Mid_rat`, `thm_Mid`, `thm_Mim`
* `selbergMasterPoly2D`, `selbergMasterPoly2D_def`, `selbergMasterPoly2D_eq`,
  `selbergMasterPoly2D_swap`, `map_selbergMasterPoly2D`
* `selbergInt2D`, `selbergInt2D_def`, `selbergInt2D_swap`
* `fpSelberg2D`, `fpSelberg2D_def`, `fpSelberg2D_eq_fpIntegral`,
  `fpSelberg2D_eq_fpSelbergIntegral`, `fpSelberg2D_one_one`, `fpSelberg2D_swap`
* `fpSelberg2D₁`, `fpSelberg2D₁_def`, `fpSelberg2D₂`, `fpSelberg2D₂_def`,
  `fpSelberg2D₁_add_fpSelberg2D₂`
* `Ao1`, `Ao2`, `Ao3`, `Ao4`, `fpSelberg2D_rec_a_mul`, `fpSelberg2D_rec_b_mul`
* `Ar1`, `Ar2`, `fpSelberg2D_step_down_a`, `fpSelberg2D_step_up_a`,
  `fpSelberg2D_step_down_b`, `fpSelberg2D_step_up_b`

## Source correspondence

* `main.tex`:
  - Section 1: `thm_nd`.
  - Section 2.1: `thm_L`, `thm_L_divMod`, `thm_L_zmod`.
  - Section 2.2: `lem_ca`,
    `lem_ga`, `lem_ga_eq`.
  - Section 2.3: `lem_St`, `lem_St_ring`.
  - Section 2.4: `bf1`, `bf2`.
  - Section 2.5: `thm_Mid_rat`, `thm_Mid`, `thm_Mim`.
  - Section 3.1: `selbergMasterPoly2D`, `selbergInt2D`, `fpSelberg2D`,
    `fpSelberg2D_eq_fpSelbergIntegral`, `selbergInt2D_swap`, `fpSelberg2D_swap`.
  - Section 3.2 (`\label{thm Ao}`, `\label{Ao1}`–`\label{Ao4}`):
    `fpSelberg2D₁`, `fpSelberg2D₂`, `Ao1`, `Ao2`, `Ao3`, `Ao4`, `Ar1`, `Ar2`,
    `fpSelberg2D_step_down_a`, `fpSelberg2D_step_up_a`, `fpSelberg2D_step_down_b`,
    `fpSelberg2D_step_up_b`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_08442

@[expose] public section

open scoped Nat
open PaperLib

section Introduction

/-- Closed-form evaluation of the $n$-dimensional $\mathbb{F}_p$-Selberg integral over
$[1, \dots, 1]_p$ for any prime $p$ (including $p = 2$) and non-negative integers $a, b, c$
satisfying $p - 1 \le a + b + (n - 1)c$ and $a + b + (2n - 2)c < 2p - 1$. -/
theorem thm_nd (p n a b c : ℕ) [hp : Fact p.Prime]
    (hlo : p - 1 ≤ a + b + (n - 1) * c)
    (hhi : a + b + (2 * n - 2) * c < 2 * p - 1) :
    MvPolynomial.fpSelbergIntegral₁ p n a b c =
      (-1 : ZMod p) ^ n *
        ∏ j ∈ Finset.Icc 1 n,
          ((((j * c)! / c ! : ℕ) : ZMod p) *
            (((a + (j - 1) * c)! : ZMod p) * ((b + (j - 1) * c)! : ZMod p) /
              (((a + b + (n + j - 2) * c + 1 - p)! : ZMod p)))) :=
  MvPolynomial.fpSelbergIntegral₁_eq p n a b c hlo hhi

end Introduction

section Preliminaries

private lemma sum_digits_lt_pow {p : ℕ} (hp : 1 ≤ p) :
    ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < p) → (∑ i ∈ Finset.range k, d i * p ^ i) < p ^ k
  | 0, _, _ => by simp
  | k + 1, d, hd => by
    rw [Finset.sum_range_succ, pow_succ']
    have hlt := sum_digits_lt_pow hp k d fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)
    have hdk : d k + 1 ≤ p := hd k (Nat.lt_succ_self k)
    calc
      ∑ i ∈ Finset.range k, d i * p ^ i + d k * p ^ k
        < p ^ k + d k * p ^ k := Nat.add_lt_add_right hlt _
      _ = (d k + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hdk

private lemma sum_digits_div_pow_mod {p : ℕ} (hp : 0 < p) :
    ∀ (j k : ℕ) (d : ℕ → ℕ), j < k → (∀ i < k, d i < p) →
      (∑ i ∈ Finset.range k, d i * p ^ i) / p ^ j % p = d j
  | 0, k, d, hk, hd => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hsum : ∑ i ∈ Finset.range k', d (i + 1) * p ^ (i + 1) =
        p * ∑ i ∈ Finset.range k', d (i + 1) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hd 0 hk)]
  | j + 1, k, d, hj, hd => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.range k', d (i + 1) * p ^ (i + 1) =
        p * ∑ i ∈ Finset.range k', d (i + 1) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    have hd0 : d 0 < p := hd 0 (Nat.succ_pos k')
    rw [hsum, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hp,
      Nat.div_eq_of_lt hd0, add_zero]
    exact sum_digits_div_pow_mod hp j k' (fun i ↦ d (i + 1)) (by omega)
      (fun i hi ↦ hd (i + 1) (by omega))

/-- Lucas' theorem modulo a prime $p$ for explicit base-$p$ expansions of length $b + 1$. -/
theorem thm_L (p n m b : ℕ) [hp : Fact p.Prime] (n_d m_d : ℕ → ℕ)
    (hn_lt : ∀ i ≤ b, n_d i < p) (hm_lt : ∀ i ≤ b, m_d i < p)
    (hn : n = ∑ i ∈ Finset.range (b + 1), n_d i * p ^ i)
    (hm : m = ∑ i ∈ Finset.range (b + 1), m_d i * p ^ i) :
    n.choose m ≡ ∏ i ∈ Finset.range (b + 1), (n_d i).choose (m_d i) [MOD p] := by
  have hp_pos : 0 < p := hp.out.pos
  have hn_lt' : ∀ i < b + 1, n_d i < p := fun i hi ↦ hn_lt i (Nat.lt_succ_iff.mp hi)
  have hm_lt' : ∀ i < b + 1, m_d i < p := fun i hi ↦ hm_lt i (Nat.lt_succ_iff.mp hi)
  have hn_bound : n < p ^ (b + 1) := hn ▸ sum_digits_lt_pow hp_pos (b + 1) n_d hn_lt'
  have hm_bound : m < p ^ (b + 1) := hm ▸ sum_digits_lt_pow hp_pos (b + 1) m_d hm_lt'
  refine (Choose.choose_modEq_prod_range_choose_nat hn_bound hm_bound).trans ?_
  have heq : ∏ i ∈ Finset.range (b + 1), (n / p ^ i % p).choose (m / p ^ i % p) =
      ∏ i ∈ Finset.range (b + 1), (n_d i).choose (m_d i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hn, hm, sum_digits_div_pow_mod hp_pos i (b + 1) n_d hi hn_lt',
      sum_digits_div_pow_mod hp_pos i (b + 1) m_d hi hm_lt']
  rw [heq]

/-- Lucas' theorem modulo a prime $p$ via base-$p$ digit extraction `n / p ^ i % p`. -/
theorem thm_L_divMod (p n m l : ℕ) [hp : Fact p.Prime] (hn : n < p ^ l) (hm : m < p ^ l) :
    n.choose m ≡ ∏ i ∈ Finset.range l, (n / p ^ i % p).choose (m / p ^ i % p) [MOD p] :=
  Choose.choose_modEq_prod_range_choose_nat hn hm

/-- Lucas' theorem in $\mathbb{F}_p = \mathrm{ZMod}\;p$. -/
theorem thm_L_zmod (p n m l : ℕ) [hp : Fact p.Prime] (hn : n < p ^ l) (hm : m < p ^ l) :
    ((n.choose m : ℕ) : ZMod p) =
      ∏ i ∈ Finset.range l, (((n / p ^ i % p).choose (m / p ^ i % p) : ℕ) : ZMod p) := by
  rw [← Nat.cast_prod, ZMod.natCast_eq_natCast_iff]
  exact thm_L_divMod p n m l hn hm

/-- Wilson-type factorial complement identity: if $p$ is prime and $a + b = p - 1$, then
$a!\,b! = (-1)^{a + 1}$ in $\mathbb{F}_p$. -/
theorem lem_ca (p a b : ℕ) [hp : Fact p.Prime] (hab : a + b = p - 1) :
    ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ (a + 1) :=
  ZMod.factorial_mul_factorial_eq_neg_one_pow hab

/-- Shifted binomial-factorial cancellation in $\mathbb{F}_p$: for prime $p$ and positive integers
$a, b < p$ with $p \le a + b$,
$b \binom{b - 1}{a + b - p} = b \binom{b - 1}{p - a - 1} =
  (-1)^{a+1} \frac{a!\,b!}{(a + b - p)!}$. -/
theorem lem_ga (p a b : ℕ) [hp : Fact p.Prime] (ha0 : 1 ≤ a) (hb0 : 1 ≤ b)
    (ha : a < p) (hb : b < p) (hab : p ≤ a + b) :
    (b : ZMod p) * (((b - 1).choose (a + b - p) : ℕ) : ZMod p) =
        (b : ZMod p) * (((b - 1).choose (p - a - 1) : ℕ) : ZMod p) ∧
      (b : ZMod p) * (((b - 1).choose (p - a - 1) : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a + 1) * ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) /
          (((a + b - p)! : ℕ) : ZMod p) := by
  have h1 := ZMod.mul_choose_eq_factorial_div (p := p) ha0 ha hb0 hb hab
  have h2 := ZMod.mul_choose_sub_eq_factorial_div (p := p) ha0 ha hb0 hb hab
  have hsub : p - a - 1 = p - 1 - a := by omega
  rw [hsub]
  exact ⟨h1.trans h2.symm, h2⟩

/-- Direct equality form of `lem_ga`. -/
theorem lem_ga_eq (p a b : ℕ) [hp : Fact p.Prime] (ha0 : 1 ≤ a) (hb0 : 1 ≤ b)
    (ha : a < p) (hb : b < p) (hab : p ≤ a + b) :
    (b : ZMod p) * (((b - 1).choose (a + b - p) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (a + 1) * ((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) /
        (((a + b - p)! : ℕ) : ZMod p) :=
  ZMod.mul_choose_eq_factorial_div ha0 ha hb0 hb hab

/-- Stokes-like vanishing for multivariate $\mathbb{F}_p$-integrals of polynomials with
coefficients in an arbitrary $\mathbb{F}_p$-module $M$: for $1 \le p$, positive multiplicities
$l_j \ge 1$, and any variable $i$,
$\int_{[l_0, \dots, l_{k-1}]_p} \frac{\partial P}{\partial x_i}\,dx = 0$. -/
theorem lem_St (p k : ℕ) {M : Type*} [AddCommMonoid M] [Module (ZMod p) M] (hp : 1 ≤ p)
    (l : Fin k → ℕ) (hl : ∀ j, 1 ≤ l j) (i : Fin k) (P : (Fin k →₀ ℕ) →₀ M) :
    Finsupp.fpIntegral p l (Finsupp.polyPDeriv i P) = 0 :=
  Finsupp.fpIntegral_polyPDeriv_eq_zero p hp i (hl i) P

/-- Commutative-ring specialization of `lem_St` for `MvPolynomial (Fin k) M` when `CharP M p`. -/
theorem lem_St_ring {M : Type*} [CommSemiring M] (p k : ℕ) [CharP M p] (hp : 1 ≤ p)
    (l : Fin k → ℕ) (hl : ∀ j, 1 ≤ l j) (i : Fin k) (P : MvPolynomial (Fin k) M) :
    MvPolynomial.fpIntegral p l (MvPolynomial.pderiv i P) = 0 :=
  MvPolynomial.fpIntegral_pderiv_eq_zero p hp i (hl i) P

/-- Closed-form univariate $\mathbb{F}_p$-Beta integral for prime $p$, $a, b < p$, and
$p - 1 \le a + b$:
$\int_{[1]_p} x^a (1 - x)^b\,dx = -\frac{a!\,b!}{(a + b + 1 - p)!}$ in $\mathbb{F}_p$. -/
theorem bf1 (p a b : ℕ) [hp : Fact p.Prime] (ha : a < p) (hb : b < p) (hab : p - 1 ≤ a + b) :
    Polynomial.fpIntegral p 1
        (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) =
      -(((a ! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) /
        (((a + b + 1 - p)! : ℕ) : ZMod p) := by
  rw [← Polynomial.fpBetaIntegral_def]
  exact Polynomial.fpBetaIntegral_eq p a b ha hb hab

/-- Vanishing of the univariate $\mathbb{F}_p$-Beta integral when $a + b < p - 1$. -/
theorem bf2 (p a b : ℕ) (hab : a + b < p - 1) :
    Polynomial.fpIntegral p 1
        (Polynomial.X ^ a * (1 - Polynomial.X : Polynomial (ZMod p)) ^ b) = 0 := by
  rw [← Polynomial.fpBetaIntegral_def]
  exact Polynomial.fpBetaIntegral_eq_zero_of_add_lt p a b hab

/-- Morris' constant term identity in $\mathbb{Q}$, indexed over $j \in \{1, \dots, n\}$. -/
theorem thm_Mid_rat (n α β γ : ℕ) :
    ((MvLaurentPolynomial.morrisPoly n α β γ).constantTerm : ℚ) =
      ∏ j ∈ Finset.Icc 1 n,
        ((((j * γ)! : ℚ) / (γ ! : ℚ)) *
          (((α + β + (j - 1) * γ)! : ℚ) /
            (((α + (j - 1) * γ)! : ℚ) * ((β + (j - 1) * γ)! : ℚ)))) := by
  rw [MvLaurentPolynomial.constantTerm_morrisPoly_rat]
  refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  · intro k₁ _ k₂ _ heq
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rw [Nat.add_sub_cancel]

/-- Morris' constant term identity in $\mathbb{Z}$ as an exact natural-number factorial quotient
indexed over $j \in \{1, \dots, n\}$. -/
theorem thm_Mid (n α β γ : ℕ) :
    (MvLaurentPolynomial.morrisPoly n α β γ).constantTerm =
      (((∏ j ∈ Finset.Icc 1 n, (j * γ)! * (α + β + (j - 1) * γ)!) /
        (∏ j ∈ Finset.Icc 1 n, γ ! * (α + (j - 1) * γ)! * (β + (j - 1) * γ)!) : ℕ) : ℤ) := by
  rw [MvLaurentPolynomial.constantTerm_morrisPoly]
  congr 2
  · refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rw [Nat.add_sub_cancel]
  · refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rw [Nat.add_sub_cancel]

/-- Equality of constant terms between the standard Morris Laurent polynomial and its shifted
Vandermonde-type form. -/
theorem thm_Mim (n α β γ : ℕ) :
    (MvLaurentPolynomial.morrisPoly n α β γ).constantTerm =
      (MvLaurentPolynomial.morrisPolyShift n α β γ).constantTerm := by
  rw [MvLaurentPolynomial.morrisPoly_eq_morrisPolyShift]

end Preliminaries

section TwoDimDefinition

/-- The $2$-dimensional Selberg master polynomial
$\Phi(x_1, x_2; a, b, c) = (x_1 - x_2)^{2c} \prod_{i=1}^2 x_i^a (1 - x_i)^b$ over $\mathbb{Z}$.
-/
noncomputable def selbergMasterPoly2D (a b c : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.selbergMasterPoly 2 a b c

/-- Definitional unfolding of `selbergMasterPoly2D`. -/
theorem selbergMasterPoly2D_def (a b c : ℕ) :
    selbergMasterPoly2D a b c = MvPolynomial.selbergMasterPoly 2 a b c :=
  rfl

/-- Expanded product formula for `selbergMasterPoly2D`. -/
theorem selbergMasterPoly2D_eq (a b c : ℕ) :
    selbergMasterPoly2D a b c =
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * c) *
        ((MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0) ^ b) *
          (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b)) :=
  MvPolynomial.selbergMasterPoly_two a b c

/-- Variable-swap invariance of `selbergMasterPoly2D`. -/
theorem selbergMasterPoly2D_swap (a b c : ℕ) :
    MvPolynomial.renameEquiv ℤ (Equiv.swap 0 1) (selbergMasterPoly2D a b c) =
      selbergMasterPoly2D a b c :=
  MvPolynomial.selbergMasterPoly_finTwo_swap a b c

/-- Base-change compatibility of `selbergMasterPoly2D` to any commutative ring `R`. -/
theorem map_selbergMasterPoly2D (R : Type*) [CommRing R] (a b c : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (selbergMasterPoly2D a b c) =
      MvPolynomial.selbergMasterPoly 2 a b c :=
  MvPolynomial.map_selbergMasterPoly (Int.castRingHom R) 2 a b c

/-- The integer $2$-dimensional Selberg integral $S(a, b, c; l_1, l_2)$, defined as the
coefficient of $x_1^{l_1 p - 1} x_2^{l_2 p - 1}$ in
$\Phi(x_1, x_2; a, b, c) \in \mathbb{Z}[x_1, x_2]$. -/
noncomputable def selbergInt2D (p a b c l₁ l₂ : ℕ) : ℤ :=
  MvPolynomial.fpIntegral p ![l₁, l₂] (selbergMasterPoly2D a b c)

/-- Definitional unfolding of `selbergInt2D`. -/
theorem selbergInt2D_def (p a b c l₁ l₂ : ℕ) :
    selbergInt2D p a b c l₁ l₂ =
      MvPolynomial.fpIntegral p ![l₁, l₂] (selbergMasterPoly2D a b c) :=
  rfl

/-- Symmetry of $S(a, b, c; l_1, l_2)$ under exchanging the cycle parameters $l_1$ and $l_2$. -/
theorem selbergInt2D_swap (p a b c l₁ l₂ : ℕ) :
    selbergInt2D p a b c l₁ l₂ = selbergInt2D p a b c l₂ l₁ := by
  rw [selbergInt2D_def, selbergInt2D_def, ← MvPolynomial.fpIntegral_finTwo_swap,
    selbergMasterPoly2D_swap]

/-- The $2$-dimensional $\mathbb{F}_p$-Selberg integral $\bar S(a, b, c; l_1, l_2)$, defined as the
reduction modulo $p$ of $S(a, b, c; l_1, l_2)$. -/
noncomputable def fpSelberg2D (p a b c l₁ l₂ : ℕ) : ZMod p :=
  (selbergInt2D p a b c l₁ l₂ : ZMod p)

/-- Definitional unfolding of `fpSelberg2D`. -/
theorem fpSelberg2D_def (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D p a b c l₁ l₂ = (selbergInt2D p a b c l₁ l₂ : ZMod p) :=
  rfl

/-- Characterization of `fpSelberg2D` as the $\mathbb{F}_p$-integral of
`MvPolynomial.selbergMasterPoly 2 a b c` over `ZMod p`. -/
theorem fpSelberg2D_eq_fpIntegral (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D p a b c l₁ l₂ =
      MvPolynomial.fpIntegral p ![l₁, l₂]
        (MvPolynomial.selbergMasterPoly 2 a b c : MvPolynomial (Fin 2) (ZMod p)) := by
  rw [fpSelberg2D_def, selbergInt2D_def]
  change (Int.castRingHom (ZMod p))
      (MvPolynomial.fpIntegral p ![l₁, l₂] (selbergMasterPoly2D a b c)) = _
  rw [MvPolynomial.map_fpIntegral, map_selbergMasterPoly2D]

/-- Identification of `fpSelberg2D` with `MvPolynomial.fpSelbergIntegral p 2 a b c ![l₁, l₂]`. -/
theorem fpSelberg2D_eq_fpSelbergIntegral (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D p a b c l₁ l₂ = MvPolynomial.fpSelbergIntegral p 2 a b c ![l₁, l₂] := by
  rw [fpSelberg2D_eq_fpIntegral, MvPolynomial.fpSelbergIntegral_def]

/-- Over the unit cycle $[1, 1]_p$, `fpSelberg2D` coincides with `MvPolynomial.fpSelbergIntegral₁`.
-/
theorem fpSelberg2D_one_one (p a b c : ℕ) :
    fpSelberg2D p a b c 1 1 = MvPolynomial.fpSelbergIntegral₁ p 2 a b c := by
  rw [fpSelberg2D_eq_fpSelbergIntegral, MvPolynomial.fpSelbergIntegral₁_def]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Symmetry of $\bar S(a, b, c; l_1, l_2)$ in the cycle parameters $l_1$ and $l_2$. -/
theorem fpSelberg2D_swap (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D p a b c l₁ l₂ = fpSelberg2D p a b c l₂ l₁ := by
  rw [fpSelberg2D_def, fpSelberg2D_def, selbergInt2D_swap]

end TwoDimDefinition

section Recursion

/-- Auxiliary integral
$\bar S_1(a, b, c; l_1, l_2) = \int_{[l_1, l_2]_p} (x_1 + x_2)\Phi\,dx_1 dx_2$
in $\mathbb{F}_p$. -/
noncomputable def fpSelberg2D₁ (p a b c l₁ l₂ : ℕ) : ZMod p :=
  MvPolynomial.fpIntegral p ![l₁, l₂]
    ((MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.selbergMasterPoly 2 a b c)

/-- Definitional unfolding of `fpSelberg2D₁`. -/
theorem fpSelberg2D₁_def (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D₁ p a b c l₁ l₂ =
      MvPolynomial.fpIntegral p ![l₁, l₂]
        ((MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.selbergMasterPoly 2 a b c) :=
  rfl

/-- Auxiliary integral
$\bar S_2(a, b, c; l_1, l_2) = \int_{[l_1, l_2]_p} ((1 - x_1) + (1 - x_2))\Phi\,dx_1 dx_2$
in $\mathbb{F}_p$. -/
noncomputable def fpSelberg2D₂ (p a b c l₁ l₂ : ℕ) : ZMod p :=
  MvPolynomial.fpIntegral p ![l₁, l₂]
    (((1 - MvPolynomial.X 0) + (1 - MvPolynomial.X 1)) * MvPolynomial.selbergMasterPoly 2 a b c)

/-- Definitional unfolding of `fpSelberg2D₂`. -/
theorem fpSelberg2D₂_def (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D₂ p a b c l₁ l₂ =
      MvPolynomial.fpIntegral p ![l₁, l₂]
        (((1 - MvPolynomial.X 0) + (1 - MvPolynomial.X 1)) *
          MvPolynomial.selbergMasterPoly 2 a b c) :=
  rfl

/-- Relation $\bar S_1 + \bar S_2 = 2 \bar S$ in $\mathbb{F}_p$. -/
theorem fpSelberg2D₁_add_fpSelberg2D₂ (p a b c l₁ l₂ : ℕ) :
    fpSelberg2D₁ p a b c l₁ l₂ + fpSelberg2D₂ p a b c l₁ l₂ =
      2 * fpSelberg2D p a b c l₁ l₂ := by
  rw [fpSelberg2D₁_def, fpSelberg2D₂_def, fpSelberg2D_eq_fpIntegral, ← MvPolynomial.fpIntegral_add]
  have hpoly :
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.selbergMasterPoly 2 a b c +
        ((1 - MvPolynomial.X 0) + (1 - MvPolynomial.X 1)) *
          MvPolynomial.selbergMasterPoly 2 a b c =
        MvPolynomial.C (2 : ZMod p) * MvPolynomial.selbergMasterPoly 2 a b c := by
    rw [map_ofNat]
    ring
  rw [hpoly, MvPolynomial.fpIntegral_C_mul]

private lemma pderiv_X_pow_succ_mul_one_sub {R : Type*} [CommRing R] (i : Fin 2) (a b : ℕ) :
    MvPolynomial.pderiv i
        (MvPolynomial.X i ^ (a + 1) * (1 - MvPolynomial.X i : MvPolynomial (Fin 2) R) ^ (b + 1)) =
      (((a + 1 : ℕ) : MvPolynomial (Fin 2) R) * (1 - MvPolynomial.X i) -
        ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X i) *
        (MvPolynomial.X i ^ a * (1 - MvPolynomial.X i) ^ b) := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_self,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  push_cast
  ring

private lemma pderiv_X_pow_mul_one_sub_of_ne {R : Type*} [CommRing R] {i j : Fin 2} (hij : j ≠ i)
    (a b : ℕ) :
    MvPolynomial.pderiv i
        (MvPolynomial.X j ^ a * (1 - MvPolynomial.X j : MvPolynomial (Fin 2) R) ^ b) = 0 := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, map_sub,
    MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_of_ne hij]
  ring

private lemma pderiv_comb_selbergMasterPoly {R : Type*} [CommRing R] (a b c : ℕ)
    (A B Q : MvPolynomial (Fin 2) R) (hA : MvPolynomial.pderiv 0 A = 0)
    (hB : MvPolynomial.pderiv 1 B = 0)
    (hQ : A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 -
        B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 =
      (MvPolynomial.X 0 - MvPolynomial.X 1) * Q) :
    MvPolynomial.pderiv 0
        (A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.selbergMasterPoly 2 a b c) +
      MvPolynomial.pderiv 1
        (B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.selbergMasterPoly 2 a b c) =
      ((((a + 1 : ℕ) : MvPolynomial (Fin 2) R) *
            (A * (1 - MvPolynomial.X 0) + B * (1 - MvPolynomial.X 1)) -
          ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * (A * MvPolynomial.X 0 + B * MvPolynomial.X 1)) +
        ((2 * c : ℕ) : MvPolynomial (Fin 2) R) * Q) * MvPolynomial.selbergMasterPoly 2 a b c := by
  let V : MvPolynomial (Fin 2) R := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * c)
  let P₀ : MvPolynomial (Fin 2) R := MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0) ^ b
  let P₁ : MvPolynomial (Fin 2) R := MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b
  have hΦ : MvPolynomial.selbergMasterPoly 2 a b c = V * (P₀ * P₁) :=
    MvPolynomial.selbergMasterPoly_two a b c
  have hmul0 :
      A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * (V * (P₀ * P₁)) =
        (A * (V * P₁)) * (MvPolynomial.X 0 ^ (a + 1) * (1 - MvPolynomial.X 0) ^ (b + 1)) := by
    dsimp only [P₀]
    rw [pow_succ', pow_succ']
    ring
  have hmul1 :
      B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * (V * (P₀ * P₁)) =
        (B * (V * P₀)) * (MvPolynomial.X 1 ^ (a + 1) * (1 - MvPolynomial.X 1) ^ (b + 1)) := by
    dsimp only [P₁]
    rw [pow_succ', pow_succ']
    ring
  have hP₁ : MvPolynomial.pderiv 0 P₁ = 0 := pderiv_X_pow_mul_one_sub_of_ne (by decide) a b
  have hP₀ : MvPolynomial.pderiv 1 P₀ = 0 := pderiv_X_pow_mul_one_sub_of_ne (by decide) a b
  have hd0 :
      MvPolynomial.pderiv 0
          (A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.selbergMasterPoly 2 a b c) =
        A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.pderiv 0 V * (P₀ * P₁) +
          (((a + 1 : ℕ) : MvPolynomial (Fin 2) R) * (1 - MvPolynomial.X 0) -
            ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X 0) * A * (V * (P₀ * P₁)) := by
    rw [hΦ, hmul0, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hA, zero_mul, zero_add,
      MvPolynomial.pderiv_mul, hP₁, mul_zero, add_zero, pderiv_X_pow_succ_mul_one_sub]
    dsimp only [P₀]
    rw [pow_succ', pow_succ']
    ring
  have hd1 :
      MvPolynomial.pderiv 1
          (B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.selbergMasterPoly 2 a b c) =
        B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.pderiv 1 V * (P₀ * P₁) +
          (((a + 1 : ℕ) : MvPolynomial (Fin 2) R) * (1 - MvPolynomial.X 1) -
            ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X 1) * B * (V * (P₀ * P₁)) := by
    rw [hΦ, hmul1, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hB, zero_mul, zero_add,
      MvPolynomial.pderiv_mul, hP₀, mul_zero, add_zero, pderiv_X_pow_succ_mul_one_sub]
    dsimp only [P₁]
    rw [pow_succ', pow_succ']
    ring
  have hVsum :
      A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.pderiv 0 V +
        B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.pderiv 1 V =
        ((2 * c : ℕ) : MvPolynomial (Fin 2) R) * Q * V := by
    rcases c with _ | c
    · simp [V]
    · have h0 : MvPolynomial.pderiv 0 V =
          ((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1) := by
        dsimp only [V]
        rw [MvPolynomial.pderiv_pow, map_sub, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide), sub_zero, mul_one]
      have h1 : MvPolynomial.pderiv 1 V =
          -(((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1)) := by
        dsimp only [V]
        rw [MvPolynomial.pderiv_pow, map_sub, MvPolynomial.pderiv_X_of_ne (by decide),
          MvPolynomial.pderiv_X_self, zero_sub]
        ring
      have hpow : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1) = V := by
        dsimp only [V]
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h0, h1]
      calc
        A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
              (((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) *
                (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1)) +
            B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
              (-(((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) *
                (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1)))
          = ((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) *
              (A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 -
                B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1) *
              (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1) := by ring
        _ = ((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) * Q *
              ((MvPolynomial.X 0 - MvPolynomial.X 1) *
                (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * (c + 1) - 1)) := by
            rw [hQ]; ring
        _ = ((2 * (c + 1) : ℕ) : MvPolynomial (Fin 2) R) * Q * V := by rw [hpow]
  rw [hd0, hd1, hΦ]
  calc
    (A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.pderiv 0 V * (P₀ * P₁) +
        (((a + 1 : ℕ) : MvPolynomial (Fin 2) R) * (1 - MvPolynomial.X 0) -
          ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X 0) * A * (V * (P₀ * P₁))) +
      (B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.pderiv 1 V * (P₀ * P₁) +
        (((a + 1 : ℕ) : MvPolynomial (Fin 2) R) * (1 - MvPolynomial.X 1) -
          ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) * MvPolynomial.X 1) * B * (V * (P₀ * P₁)))
      = (A * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 * MvPolynomial.pderiv 0 V +
          B * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 * MvPolynomial.pderiv 1 V) * (P₀ * P₁) +
        ((((a + 1 : ℕ) : MvPolynomial (Fin 2) R) *
            (A * (1 - MvPolynomial.X 0) + B * (1 - MvPolynomial.X 1)) -
          ((b + 1 : ℕ) : MvPolynomial (Fin 2) R) *
            (A * MvPolynomial.X 0 + B * MvPolynomial.X 1))) * (V * (P₀ * P₁)) := by ring
    _ = (((2 * c : ℕ) : MvPolynomial (Fin 2) R) * Q * V) * (P₀ * P₁) + _ := by rw [hVsum]
    _ = _ := by ring

private lemma selbergMasterPoly_two_succ_left {R : Type*} [CommRing R] (a b c : ℕ) :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) *
        MvPolynomial.selbergMasterPoly 2 a b c =
      MvPolynomial.selbergMasterPoly 2 (a + 1) b c := by
  rw [MvPolynomial.selbergMasterPoly_two, MvPolynomial.selbergMasterPoly_two,
    pow_succ' (MvPolynomial.X 0) a, pow_succ' (MvPolynomial.X 1) a]
  ring

private lemma selbergMasterPoly_two_succ_right {R : Type*} [CommRing R] (a b c : ℕ) :
    ((1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) : MvPolynomial (Fin 2) R) *
        MvPolynomial.selbergMasterPoly 2 a b c =
      MvPolynomial.selbergMasterPoly 2 a (b + 1) c := by
  rw [MvPolynomial.selbergMasterPoly_two, MvPolynomial.selbergMasterPoly_two,
    pow_succ' (1 - MvPolynomial.X 0) b, pow_succ' (1 - MvPolynomial.X 1) b]
  ring

/-- First Aomoto-type recursion identity for $2D$ $\mathbb{F}_p$-Selberg integrals:
$(a + 1)\,\bar S_1(a, b, c; l_1, l_2) = 2(a + b + c + 2)\,\bar S(a + 1, b, c; l_1, l_2)$. -/
theorem Ao1 (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    ((a + 1 : ℕ) : ZMod p) * fpSelberg2D₁ p a b c l₁ l₂ =
      2 * ((a + b + c + 2 : ℕ) : ZMod p) * fpSelberg2D p (a + 1) b c l₁ l₂ := by
  have hst0 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 0 (by simpa using hl₁)
    (MvPolynomial.X 1 * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hst1 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 1 (by simpa using hl₂)
    (MvPolynomial.X 0 * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hcomb := pderiv_comb_selbergMasterPoly (R := ZMod p) a b c
    (MvPolynomial.X 1) (MvPolynomial.X 0) (-(MvPolynomial.X 0 * MvPolynomial.X 1))
    (MvPolynomial.pderiv_X_of_ne (by decide)) (MvPolynomial.pderiv_X_of_ne (by decide)) (by ring)
  have hid :
      MvPolynomial.pderiv 0
          (MvPolynomial.X 1 * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
            MvPolynomial.selbergMasterPoly 2 a b c) +
        MvPolynomial.pderiv 1
          (MvPolynomial.X 0 * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
            MvPolynomial.selbergMasterPoly 2 a b c) =
        MvPolynomial.C ((a + 1 : ℕ) : ZMod p) *
            ((MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.selbergMasterPoly 2 a b c) -
          MvPolynomial.C (2 * ((a + b + c + 2 : ℕ) : ZMod p)) *
            MvPolynomial.selbergMasterPoly 2 (a + 1) b c := by
    rw [hcomb, ← selbergMasterPoly_two_succ_left]
    simp only [MvPolynomial.C_eq_natCast, map_mul, map_ofNat]
    push_cast
    ring
  have hint := congrArg (MvPolynomial.fpIntegral p ![l₁, l₂]) hid
  rw [MvPolynomial.fpIntegral_add, hst0, hst1, zero_add, MvPolynomial.fpIntegral_sub,
    MvPolynomial.fpIntegral_C_mul, MvPolynomial.fpIntegral_C_mul, ← fpSelberg2D₁_def,
    ← fpSelberg2D_eq_fpIntegral] at hint
  exact sub_eq_zero.mp hint.symm

/-- Second Aomoto-type recursion identity for $2D$ $\mathbb{F}_p$-Selberg integrals:
$2(a + c + 1)\,\bar S(a, b, c; l_1, l_2) = (a + b + 2c + 2)\,\bar S_1(a, b, c; l_1, l_2)$. -/
theorem Ao2 (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    2 * ((a + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂ =
      ((a + b + 2 * c + 2 : ℕ) : ZMod p) * fpSelberg2D₁ p a b c l₁ l₂ := by
  have hst0 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 0 (by simpa using hl₁)
    (1 * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hst1 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 1 (by simpa using hl₂)
    (1 * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hcomb := pderiv_comb_selbergMasterPoly (R := ZMod p) a b c
    1 1 (1 - MvPolynomial.X 0 - MvPolynomial.X 1)
    MvPolynomial.pderiv_one MvPolynomial.pderiv_one (by ring)
  have hid :
      MvPolynomial.pderiv 0
          (1 * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
            MvPolynomial.selbergMasterPoly 2 a b c) +
        MvPolynomial.pderiv 1
          (1 * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
            MvPolynomial.selbergMasterPoly 2 a b c) =
        MvPolynomial.C (2 * ((a + c + 1 : ℕ) : ZMod p)) *
            MvPolynomial.selbergMasterPoly 2 a b c -
          MvPolynomial.C ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
            ((MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.selbergMasterPoly 2 a b c) := by
    rw [hcomb]
    simp only [MvPolynomial.C_eq_natCast, map_mul, map_ofNat]
    push_cast
    ring
  have hint := congrArg (MvPolynomial.fpIntegral p ![l₁, l₂]) hid
  rw [MvPolynomial.fpIntegral_add, hst0, hst1, zero_add, MvPolynomial.fpIntegral_sub,
    MvPolynomial.fpIntegral_C_mul, MvPolynomial.fpIntegral_C_mul, ← fpSelberg2D₁_def,
    ← fpSelberg2D_eq_fpIntegral] at hint
  exact sub_eq_zero.mp hint.symm

/-- Third Aomoto-type recursion identity for $2D$ $\mathbb{F}_p$-Selberg integrals:
$(b + 1)\,\bar S_2(a, b, c; l_1, l_2) = 2(a + b + c + 2)\,\bar S(a, b + 1, c; l_1, l_2)$. -/
theorem Ao3 (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    ((b + 1 : ℕ) : ZMod p) * fpSelberg2D₂ p a b c l₁ l₂ =
      2 * ((a + b + c + 2 : ℕ) : ZMod p) * fpSelberg2D p a (b + 1) c l₁ l₂ := by
  have hst0 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 0 (by simpa using hl₁)
    ((1 - MvPolynomial.X 1) * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hst1 := MvPolynomial.fpIntegral_pderiv_eq_zero (R := ZMod p) p hp
    (l := ![l₁, l₂]) 1 (by simpa using hl₂)
    ((1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
      MvPolynomial.selbergMasterPoly 2 a b c)
  have hA :
      MvPolynomial.pderiv (0 : Fin 2)
        (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
    rw [map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_of_ne (by decide), sub_zero]
  have hB :
      MvPolynomial.pderiv (1 : Fin 2)
        (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
    rw [map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_of_ne (by decide), sub_zero]
  have hcomb := pderiv_comb_selbergMasterPoly (R := ZMod p) a b c
    (1 - MvPolynomial.X 1) (1 - MvPolynomial.X 0) ((1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1))
    hA hB (by ring)
  have hid :
      MvPolynomial.pderiv 0
          ((1 - MvPolynomial.X 1) * (1 - MvPolynomial.X 0) * MvPolynomial.X 0 *
            MvPolynomial.selbergMasterPoly 2 a b c) +
        MvPolynomial.pderiv 1
          ((1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) * MvPolynomial.X 1 *
            MvPolynomial.selbergMasterPoly 2 a b c) =
        MvPolynomial.C (2 * ((a + b + c + 2 : ℕ) : ZMod p)) *
            MvPolynomial.selbergMasterPoly 2 a (b + 1) c -
          MvPolynomial.C ((b + 1 : ℕ) : ZMod p) *
            (((1 - MvPolynomial.X 0) + (1 - MvPolynomial.X 1)) *
              MvPolynomial.selbergMasterPoly 2 a b c) := by
    rw [hcomb, ← selbergMasterPoly_two_succ_right]
    simp only [MvPolynomial.C_eq_natCast, map_mul, map_ofNat]
    push_cast
    ring
  have hint := congrArg (MvPolynomial.fpIntegral p ![l₁, l₂]) hid
  rw [MvPolynomial.fpIntegral_add, hst0, hst1, zero_add, MvPolynomial.fpIntegral_sub,
    MvPolynomial.fpIntegral_C_mul, MvPolynomial.fpIntegral_C_mul, ← fpSelberg2D₂_def,
    ← fpSelberg2D_eq_fpIntegral] at hint
  exact (sub_eq_zero.mp hint.symm).symm

/-- Fourth Aomoto-type recursion identity for $2D$ $\mathbb{F}_p$-Selberg integrals:
$2(b + c + 1)\,\bar S(a, b, c; l_1, l_2) = (a + b + 2c + 2)\,\bar S_2(a, b, c; l_1, l_2)$. -/
theorem Ao4 (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    2 * ((b + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂ =
      ((a + b + 2 * c + 2 : ℕ) : ZMod p) * fpSelberg2D₂ p a b c l₁ l₂ := by
  have h2 := Ao2 p a b c l₁ l₂ hp hl₁ hl₂
  have hsum := fpSelberg2D₁_add_fpSelberg2D₂ p a b c l₁ l₂
  have hS1 : fpSelberg2D₁ p a b c l₁ l₂ =
      2 * fpSelberg2D p a b c l₁ l₂ - fpSelberg2D₂ p a b c l₁ l₂ := by
    linear_combination hsum
  rw [hS1] at h2
  push_cast at h2 ⊢
  linear_combination -h2

/-- Cleared-denominator step-up recursion in $a$ for $2D$ $\mathbb{F}_p$-Selberg integrals, valid
for all primes (and all $1 \le p$). -/
theorem fpSelberg2D_rec_a_mul (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    2 * ((a + 1 : ℕ) : ZMod p) * ((a + c + 1 : ℕ) : ZMod p) *
        fpSelberg2D p a b c l₁ l₂ =
      2 * ((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
        fpSelberg2D p (a + 1) b c l₁ l₂ := by
  have h1 := Ao1 p a b c l₁ l₂ hp hl₁ hl₂
  have h2 := Ao2 p a b c l₁ l₂ hp hl₁ hl₂
  calc
    2 * ((a + 1 : ℕ) : ZMod p) * ((a + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂
      = ((a + 1 : ℕ) : ZMod p) * (2 * ((a + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂) := by
        ring
    _ = ((a + 1 : ℕ) : ZMod p) * (((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          fpSelberg2D₁ p a b c l₁ l₂) := by rw [h2]
    _ = ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          (((a + 1 : ℕ) : ZMod p) * fpSelberg2D₁ p a b c l₁ l₂) := by ring
    _ = ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          (2 * ((a + b + c + 2 : ℕ) : ZMod p) * fpSelberg2D p (a + 1) b c l₁ l₂) := by rw [h1]
    _ = 2 * ((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          fpSelberg2D p (a + 1) b c l₁ l₂ := by ring

/-- Cleared-denominator step-up recursion in $b$ for $2D$ $\mathbb{F}_p$-Selberg integrals, valid
for all primes (and all $1 \le p$). -/
theorem fpSelberg2D_rec_b_mul (p a b c l₁ l₂ : ℕ) (hp : 1 ≤ p) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) :
    2 * ((b + 1 : ℕ) : ZMod p) * ((b + c + 1 : ℕ) : ZMod p) *
        fpSelberg2D p a b c l₁ l₂ =
      2 * ((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
        fpSelberg2D p a (b + 1) c l₁ l₂ := by
  have h3 := Ao3 p a b c l₁ l₂ hp hl₁ hl₂
  have h4 := Ao4 p a b c l₁ l₂ hp hl₁ hl₂
  calc
    2 * ((b + 1 : ℕ) : ZMod p) * ((b + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂
      = ((b + 1 : ℕ) : ZMod p) * (2 * ((b + c + 1 : ℕ) : ZMod p) * fpSelberg2D p a b c l₁ l₂) := by
        ring
    _ = ((b + 1 : ℕ) : ZMod p) * (((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          fpSelberg2D₂ p a b c l₁ l₂) := by rw [h4]
    _ = ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          (((b + 1 : ℕ) : ZMod p) * fpSelberg2D₂ p a b c l₁ l₂) := by ring
    _ = ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          (2 * ((a + b + c + 2 : ℕ) : ZMod p) * fpSelberg2D p a (b + 1) c l₁ l₂) := by rw [h3]
    _ = 2 * ((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p) *
          fpSelberg2D p a (b + 1) c l₁ l₂ := by ring

private lemma zmod_two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hp_odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)

/-- Parameter-$a$ shift recursion in $\mathbb{F}_p$ for odd prime $p$:
$\bar S(a, b, c; l_1, l_2) = \bar S(a - 1, b, c; l_1, l_2)
  \frac{a(a + c)}{(a + b + c + 1)(a + b + 2c + 1)}$
when $1 \le a$ and the denominator is nonzero in $\mathbb{F}_p$. -/
theorem Ar1 (p a b c l₁ l₂ : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (ha : 1 ≤ a)
    (hden : (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p (a - 1) b c l₁ l₂ *
        (((a : ZMod p) * ((a + c : ℕ) : ZMod p)) /
          (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p))) := by
  have hrec := fpSelberg2D_rec_a_mul p (a - 1) b c l₁ l₂ hp.out.pos hl₁ hl₂
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp_odd
  have hcancel :
      (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p)) *
          fpSelberg2D p a b c l₁ l₂ =
        fpSelberg2D p (a - 1) b c l₁ l₂ * ((a : ZMod p) * ((a + c : ℕ) : ZMod p)) := by
    apply mul_left_cancel₀ h2
    have hab1 : a - 1 + b + c + 2 = a + b + c + 1 := by omega
    have hab2 : a - 1 + b + 2 * c + 2 = a + b + 2 * c + 1 := by omega
    have hac : a - 1 + c + 1 = a + c := by omega
    rw [ha1, hab1, hab2, hac] at hrec
    linear_combination -hrec
  rw [← mul_div_assoc, eq_div_iff hden, mul_comm]
  exact hcancel

/-- Parameter-$b$ shift recursion in $\mathbb{F}_p$ for odd prime $p$:
$\bar S(a, b, c; l_1, l_2) = \bar S(a, b - 1, c; l_1, l_2)
  \frac{b(b + c)}{(a + b + c + 1)(a + b + 2c + 1)}$
when $1 \le b$ and the denominator is nonzero in $\mathbb{F}_p$. -/
theorem Ar2 (p a b c l₁ l₂ : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hb : 1 ≤ b)
    (hden : (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p a (b - 1) c l₁ l₂ *
        (((b : ZMod p) * ((b + c : ℕ) : ZMod p)) /
          (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p))) := by
  have hrec := fpSelberg2D_rec_b_mul p a (b - 1) c l₁ l₂ hp.out.pos hl₁ hl₂
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp_odd
  have hcancel :
      (((a + b + c + 1 : ℕ) : ZMod p) * ((a + b + 2 * c + 1 : ℕ) : ZMod p)) *
          fpSelberg2D p a b c l₁ l₂ =
        fpSelberg2D p a (b - 1) c l₁ l₂ * ((b : ZMod p) * ((b + c : ℕ) : ZMod p)) := by
    apply mul_left_cancel₀ h2
    have hab1 : a + (b - 1) + c + 2 = a + b + c + 1 := by omega
    have hab2 : a + (b - 1) + 2 * c + 2 = a + b + 2 * c + 1 := by omega
    have hbc : b - 1 + c + 1 = b + c := by omega
    rw [hb1, hab1, hab2, hbc] at hrec
    linear_combination -hrec
  rw [← mul_div_assoc, eq_div_iff hden, mul_comm]
  exact hcancel

private lemma prod_Icc_succ {p : ℕ} (f : ℕ → ZMod p) (d : ℕ) :
    ∏ i ∈ Finset.Icc 1 (d + 1), f i = f 1 * ∏ i ∈ Finset.Icc 1 d, f (i + 1) := by
  have hbij : ∏ i ∈ Finset.Icc 2 (d + 1), f i = ∏ i ∈ Finset.Icc 1 d, f (i + 1) := by
    refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel (by omega)]
  have hsplit : Finset.Icc 1 (d + 1) = insert 1 (Finset.Icc 2 (d + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.prod_insert (by simp [Finset.mem_Icc]), hbij]

/-- Iterated downward shift in $a$ over $d$ steps, expressing $\bar S(a, b, c; l_1, l_2)$ in terms
of $\bar S(a - d, b, c; l_1, l_2)$. -/
theorem fpSelberg2D_step_down_a (p a b c l₁ l₂ d : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hd : d ≤ a)
    (hden : ∀ i ∈ Finset.Icc 1 d,
      (((a + b + c + 2 - i : ℕ) : ZMod p) *
        ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p (a - d) b c l₁ l₂ *
        ∏ i ∈ Finset.Icc 1 d,
          (((a + 1 - i : ℕ) : ZMod p) * ((a + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) := by
  induction d generalizing a with
  | zero => rw [Nat.sub_zero, Finset.Icc_eq_empty (by decide), Finset.prod_empty, mul_one]
  | succ d ih =>
    have ha1 : 1 ≤ a := by omega
    have hden1 := hden 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos d⟩)
    have h1 : a + b + c + 2 - 1 = a + b + c + 1 := by omega
    have h2 : a + b + 2 * c + 2 - 1 = a + b + 2 * c + 1 := by omega
    rw [h1, h2] at hden1
    have hstep := Ar1 p a b c l₁ l₂ hp_odd hl₁ hl₂ ha1 hden1
    have hden_rest : ∀ i ∈ Finset.Icc 1 d,
        ((((a - 1) + b + c + 2 - i : ℕ) : ZMod p) *
          (((a - 1) + b + 2 * c + 2 - i : ℕ) : ZMod p)) ≠ 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hsub1 : a - 1 + b + c + 2 - i = a + b + c + 2 - (i + 1) := by omega
      have hsub2 : a - 1 + b + 2 * c + 2 - i = a + b + 2 * c + 2 - (i + 1) := by omega
      rw [hsub1, hsub2]
      exact hden (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hih := ih (a - 1) (by omega) hden_rest
    rw [hih] at hstep
    have ha_sub : a - 1 - d = a - (d + 1) := by omega
    rw [ha_sub, mul_assoc] at hstep
    rw [hstep, prod_Icc_succ]
    congr 1
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have s1 : a - 1 + 1 - i = a + 1 - (i + 1) := by omega
      have s2 : a - 1 + c + 1 - i = a + c + 1 - (i + 1) := by omega
      have s3 : a - 1 + b + c + 2 - i = a + b + c + 2 - (i + 1) := by omega
      have s4 : a - 1 + b + 2 * c + 2 - i = a + b + 2 * c + 2 - (i + 1) := by omega
      rw [s1, s2, s3, s4]

/-- Iterated upward shift in $a$ over $d$ steps, expressing $\bar S(a, b, c; l_1, l_2)$ in terms
of $\bar S(a + d, b, c; l_1, l_2)$ without requiring the numerator factors to be nonzero. -/
theorem fpSelberg2D_step_up_a (p a b c l₁ l₂ d : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hden : ∀ i ∈ Finset.Icc 1 d,
      (((a + i : ℕ) : ZMod p) * ((a + c + i : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p (a + d) b c l₁ l₂ *
        ∏ i ∈ Finset.Icc 1 d,
          (((a + b + c + 1 + i : ℕ) : ZMod p) *
            ((a + b + 2 * c + 1 + i : ℕ) : ZMod p)) /
            (((a + i : ℕ) : ZMod p) * ((a + c + i : ℕ) : ZMod p)) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have hden1 := hden 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos d⟩)
    have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp_odd
    have hrec := fpSelberg2D_rec_a_mul p a b c l₁ l₂ hp.out.pos hl₁ hl₂
    have hcancel :
        (((a + 1 : ℕ) : ZMod p) * ((a + c + 1 : ℕ) : ZMod p)) * fpSelberg2D p a b c l₁ l₂ =
          fpSelberg2D p (a + 1) b c l₁ l₂ *
            (((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p)) := by
      apply mul_left_cancel₀ h2
      linear_combination hrec
    have hstep :
        fpSelberg2D p a b c l₁ l₂ =
          fpSelberg2D p (a + 1) b c l₁ l₂ *
            ((((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p)) /
              (((a + 1 : ℕ) : ZMod p) * ((a + c + 1 : ℕ) : ZMod p))) := by
      rw [← mul_div_assoc, eq_div_iff hden1, mul_comm]
      exact hcancel
    have hden_rest : ∀ i ∈ Finset.Icc 1 d,
        ((((a + 1) + i : ℕ) : ZMod p) * (((a + 1) + c + i : ℕ) : ZMod p)) ≠ 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have s1 : a + 1 + i = a + (i + 1) := by omega
      have s2 : a + 1 + c + i = a + c + (i + 1) := by omega
      rw [s1, s2]
      exact hden (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hih := ih (a + 1) hden_rest
    rw [hih] at hstep
    have ha_add : a + 1 + d = a + (d + 1) := by omega
    rw [ha_add, mul_assoc] at hstep
    rw [hstep, prod_Icc_succ]
    congr 1
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have s1 : a + 1 + b + c + 1 + i = a + b + c + 1 + (i + 1) := by omega
      have s2 : a + 1 + b + 2 * c + 1 + i = a + b + 2 * c + 1 + (i + 1) := by omega
      have s3 : a + 1 + i = a + (i + 1) := by omega
      have s4 : a + 1 + c + i = a + c + (i + 1) := by omega
      rw [s1, s2, s3, s4]

/-- Iterated downward shift in $b$ over $d$ steps, expressing $\bar S(a, b, c; l_1, l_2)$ in terms
of $\bar S(a, b - d, c; l_1, l_2)$. -/
theorem fpSelberg2D_step_down_b (p a b c l₁ l₂ d : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hd : d ≤ b)
    (hden : ∀ i ∈ Finset.Icc 1 d,
      (((a + b + c + 2 - i : ℕ) : ZMod p) *
        ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p a (b - d) c l₁ l₂ *
        ∏ i ∈ Finset.Icc 1 d,
          (((b + 1 - i : ℕ) : ZMod p) * ((b + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) := by
  induction d generalizing b with
  | zero => rw [Nat.sub_zero, Finset.Icc_eq_empty (by decide), Finset.prod_empty, mul_one]
  | succ d ih =>
    have hb1 : 1 ≤ b := by omega
    have hden1 := hden 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos d⟩)
    have h1 : a + b + c + 2 - 1 = a + b + c + 1 := by omega
    have h2 : a + b + 2 * c + 2 - 1 = a + b + 2 * c + 1 := by omega
    rw [h1, h2] at hden1
    have hstep := Ar2 p a b c l₁ l₂ hp_odd hl₁ hl₂ hb1 hden1
    have hden_rest : ∀ i ∈ Finset.Icc 1 d,
        (((a + (b - 1) + c + 2 - i : ℕ) : ZMod p) *
          ((a + (b - 1) + 2 * c + 2 - i : ℕ) : ZMod p)) ≠ 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hsub1 : a + (b - 1) + c + 2 - i = a + b + c + 2 - (i + 1) := by omega
      have hsub2 : a + (b - 1) + 2 * c + 2 - i = a + b + 2 * c + 2 - (i + 1) := by omega
      rw [hsub1, hsub2]
      exact hden (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hih := ih (b - 1) (by omega) hden_rest
    rw [hih] at hstep
    have hb_sub : b - 1 - d = b - (d + 1) := by omega
    rw [hb_sub, mul_assoc] at hstep
    rw [hstep, prod_Icc_succ]
    congr 1
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have s1 : b - 1 + 1 - i = b + 1 - (i + 1) := by omega
      have s2 : b - 1 + c + 1 - i = b + c + 1 - (i + 1) := by omega
      have s3 : a + (b - 1) + c + 2 - i = a + b + c + 2 - (i + 1) := by omega
      have s4 : a + (b - 1) + 2 * c + 2 - i = a + b + 2 * c + 2 - (i + 1) := by omega
      rw [s1, s2, s3, s4]

/-- Iterated upward shift in $b$ over $d$ steps, expressing $\bar S(a, b, c; l_1, l_2)$ in terms
of $\bar S(a, b + d, c; l_1, l_2)$ without requiring the numerator factors to be nonzero. -/
theorem fpSelberg2D_step_up_b (p a b c l₁ l₂ d : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hden : ∀ i ∈ Finset.Icc 1 d,
      (((b + i : ℕ) : ZMod p) * ((b + c + i : ℕ) : ZMod p)) ≠ 0) :
    fpSelberg2D p a b c l₁ l₂ =
      fpSelberg2D p a (b + d) c l₁ l₂ *
        ∏ i ∈ Finset.Icc 1 d,
          (((a + b + c + 1 + i : ℕ) : ZMod p) *
            ((a + b + 2 * c + 1 + i : ℕ) : ZMod p)) /
            (((b + i : ℕ) : ZMod p) * ((b + c + i : ℕ) : ZMod p)) := by
  induction d generalizing b with
  | zero => simp
  | succ d ih =>
    have hden1 := hden 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos d⟩)
    have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero p hp_odd
    have hrec := fpSelberg2D_rec_b_mul p a b c l₁ l₂ hp.out.pos hl₁ hl₂
    have hcancel :
        (((b + 1 : ℕ) : ZMod p) * ((b + c + 1 : ℕ) : ZMod p)) * fpSelberg2D p a b c l₁ l₂ =
          fpSelberg2D p a (b + 1) c l₁ l₂ *
            (((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p)) := by
      apply mul_left_cancel₀ h2
      linear_combination hrec
    have hstep :
        fpSelberg2D p a b c l₁ l₂ =
          fpSelberg2D p a (b + 1) c l₁ l₂ *
            ((((a + b + c + 2 : ℕ) : ZMod p) * ((a + b + 2 * c + 2 : ℕ) : ZMod p)) /
              (((b + 1 : ℕ) : ZMod p) * ((b + c + 1 : ℕ) : ZMod p))) := by
      rw [← mul_div_assoc, eq_div_iff hden1, mul_comm]
      exact hcancel
    have hden_rest : ∀ i ∈ Finset.Icc 1 d,
        ((((b + 1) + i : ℕ) : ZMod p) * (((b + 1) + c + i : ℕ) : ZMod p)) ≠ 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have s1 : b + 1 + i = b + (i + 1) := by omega
      have s2 : b + 1 + c + i = b + c + (i + 1) := by omega
      rw [s1, s2]
      exact hden (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hih := ih (b + 1) hden_rest
    rw [hih] at hstep
    have hb_add : b + 1 + d = b + (d + 1) := by omega
    rw [hb_add, mul_assoc] at hstep
    rw [hstep, prod_Icc_succ]
    congr 1
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have s1 : a + (b + 1) + c + 1 + i = a + b + c + 1 + (i + 1) := by omega
      have s2 : a + (b + 1) + 2 * c + 1 + i = a + b + 2 * c + 1 + (i + 1) := by omega
      have s3 : b + 1 + i = b + (i + 1) := by omega
      have s4 : b + 1 + c + i = b + c + (i + 1) := by omega
      rw [s1, s2, s3, s4]

end Recursion

section Examples

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 1 2 1 1 1 = 3 := by
  intro _
  rw [fpSelberg2D_one_one, MvPolynomial.fpSelbergIntegral₁_two_eq 5 1 2 1 (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 2 2 1 1 1 =
      fpSelberg2D 5 1 2 1 1 1 * (((2 : ZMod 5) * 3) / ((6 : ZMod 5) * 7)) := by
  intro _
  exact Ar1 5 2 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

example (P : (Fin 2 →₀ ℕ) →₀ (Fin 2 →₀ ZMod 5)) :
    Finsupp.fpIntegral 5 ![1, 2] (Finsupp.polyPDeriv 0 P) = 0 :=
  lem_St 5 2 (by decide) ![1, 2] (fun j ↦ by fin_cases j <;> decide) 0 P

example (P : (Fin 2 →₀ ℕ) →₀ (ZMod 5 →ₗ[ZMod 5] (ZMod 5 × ZMod 5))) :
    Finsupp.fpIntegral 5 ![1, 2] (Finsupp.polyPDeriv 1 P) = 0 :=
  lem_St 5 2 (by decide) ![1, 2] (fun j ↦ by fin_cases j <;> decide) 1 P

end Examples

end

end Papers.arxiv_2409_08442
