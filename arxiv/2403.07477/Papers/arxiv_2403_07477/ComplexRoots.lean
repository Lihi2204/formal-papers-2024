module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.RingTheory.Multiplicity
public import Papers.arxiv_2403_07477.Basic

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Data.Nat.Digits

/-!
# $m$-ary Partition Polynomials: Complex Roots and Reduced Polynomials

This module formalizes Section 4 of Błażej Żmija, "$M$-ary partition polynomials"
(`arXiv:2403.07477`): the unit-circle clustering conjecture for complex roots, the inductive
norm-ratio estimate on $p_m(n, t) - t p_m(n - 1, t)$, the root bounds $|t| < 4^{1/m}$ and
$|t| < 2$, and the reduced polynomials $\widetilde{p_m}(n, t) \in \mathbb{N}_0[t^{m-1}]$ and
$P_m(n, q) \in \mathbb{N}_0[q]$.

## Main declarations

- `Papers.«arxiv-2403.07477».complexRootsSet`, `Papers.«arxiv-2403.07477».complexRootsUnion`,
  `Papers.«arxiv-2403.07477».conjComplexRoots`: nonzero complex root sets $Z_{m,n}$, unions
  $Z_m^{(N)}$, and the complex roots conjecture.
- `Papers.«arxiv-2403.07477».norm_mryPoly_sub_X_mul_lt`: norm-ratio bound
  $\|p_m(n, t) - t p_m(n - 1, t)\| < \varepsilon \|t p_m(n - 1, t)\|$ for large $|t|$.
- `Papers.«arxiv-2403.07477».mryPoly_aeval_lower_bound`,
  `Papers.«arxiv-2403.07477».norm_lt_rpow_of_mryPoly_aeval_eq_zero`,
  `Papers.«arxiv-2403.07477».norm_lt_two_of_mryPoly_aeval_eq_zero`: lower bound for
  $|t| > 4^{1/m}$ and root bounds $|t| < 4^{1/m}$ and $|t| < 2$.
- `Papers.«arxiv-2403.07477».mryPolyReduced`, `Papers.«arxiv-2403.07477».mryPolyTilde`,
  `Papers.«arxiv-2403.07477».X_pow_sum_digits_mul_mryPolyTilde`,
  `Papers.«arxiv-2403.07477».mryPolyReduced_lt`, `Papers.«arxiv-2403.07477».mryPolyReduced_rec`:
  reduced polynomials $P_m(n, q) \in \mathbb{N}[q]$ and
  $\widetilde{p_m}(n, t) \in \mathbb{N}[t^{m-1}]$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section 4):

- `\label{ConjComplexRoots}`: `complexRootsSet`, `complexRootsUnion`, `conjComplexRoots`.
- `\label{LemComplexRoots}`: `norm_mryPoly_sub_X_mul_lt`.
- `\label{ThmComplexRoots}`: `mryPoly_aeval_lower_bound`,
  `norm_lt_rpow_of_mryPoly_aeval_eq_zero`.
- Unlabelled radius-$2$ corollary: `norm_lt_two_of_mryPoly_aeval_eq_zero`.
- `\label{ThmPolynomialP}`: `mryPolyReduced`, `mryPolyTilde`,
  `X_pow_sum_digits_mul_mryPolyTilde`, `mryPolyTilde_eq_map_comp`, `mryPolyTilde_mul`,
  `mryPolyReduced_lt`, `mryPolyReduced_rec`.
-/

public section

namespace Papers.arxiv_2403_07477

open scoped Topology

/-! ### Complex Roots Conjecture -/

/-- The set $Z_{m, n} = \{z \in \mathbb{C} \mid p_m(n, z) = 0\} \setminus \{0\}$ of nonzero
complex roots of $p_m(n, t)$. -/
def complexRootsSet (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : Set ℂ :=
  {z : ℂ | Polynomial.aeval z (mryPoly m hm n) = 0} \ {0}

/-- Definitional unfolding of `complexRootsSet`. -/
theorem complexRootsSet_def (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    complexRootsSet m hm n = {z : ℂ | Polynomial.aeval z (mryPoly m hm n) = 0} \ {0} :=
  (rfl)

/-- Membership in `complexRootsSet m hm n`. -/
@[simp, grind =]
theorem mem_complexRootsSet_iff (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {z : ℂ} :
    z ∈ complexRootsSet m hm n ↔ Polynomial.aeval z (mryPoly m hm n) = 0 ∧ z ≠ 0 :=
  Iff.rfl

/-- The union $Z_m^{(N)} = \bigcup_{n > N} Z_{m, n}$ of nonzero complex roots of $p_m(n, t)$ for
indices $n > N$. -/
def complexRootsUnion (m : ℕ) (hm : 2 ≤ m) (N : ℕ) : Set ℂ :=
  ⋃ n > N, complexRootsSet m hm n

/-- Definitional unfolding of `complexRootsUnion`. -/
theorem complexRootsUnion_def (m : ℕ) (hm : 2 ≤ m) (N : ℕ) :
    complexRootsUnion m hm N = ⋃ n > N, complexRootsSet m hm n :=
  (rfl)

/-- Membership in `complexRootsUnion m hm N`. -/
@[simp, grind =]
theorem mem_complexRootsUnion_iff (m : ℕ) (hm : 2 ≤ m) (N : ℕ) {z : ℂ} :
    z ∈ complexRootsUnion m hm N ↔ ∃ n > N, z ∈ complexRootsSet m hm n := by
  simp only [complexRootsUnion_def, Set.mem_iUnion, mem_complexRootsSet_iff, exists_prop]

/-- Conjecture stating that for every $m \ge 2$:
1. for every $\varepsilon > 0$, there exists $N$ such that $Z_m^{(N)}$ lies inside the annulus
   $\{z \in \mathbb{C} \mid 1 - \varepsilon < |z| < 1 + \varepsilon\}$; and
2. $Z_m^{(0)}$ has infinitely many elements with $|z| > 1$ and infinitely many with $|z| < 1$. -/
def conjComplexRoots : Prop :=
  (∀ (m : ℕ) (hm : 2 ≤ m) (ε : ℝ), 0 < ε →
    ∃ N : ℕ, complexRootsUnion m hm N ⊆ {z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}) ∧
  (∀ (m : ℕ) (hm : 2 ≤ m),
    (complexRootsUnion m hm 0 ∩ {z : ℂ | 1 < ‖z‖}).Infinite ∧
    (complexRootsUnion m hm 0 ∩ {z : ℂ | ‖z‖ < 1}).Infinite)

/-- Definitional unfolding of `conjComplexRoots`. -/
theorem conjComplexRoots_def :
    conjComplexRoots ↔
      (∀ (m : ℕ) (hm : 2 ≤ m) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, complexRootsUnion m hm N ⊆ {z : ℂ | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}) ∧
      (∀ (m : ℕ) (hm : 2 ≤ m),
        (complexRootsUnion m hm 0 ∩ {z : ℂ | 1 < ‖z‖}).Infinite ∧
        (complexRootsUnion m hm 0 ∩ {z : ℂ | ‖z‖ < 1}).Infinite) :=
  Iff.rfl

/-! ### Inductive Estimate and Radius Bounds for Complex Roots -/

private theorem ht_bounds_of_max_lt {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {t : ℂ}
    (ht : max (ε ^ (-(1 : ℝ) / ((m : ℝ) - 1))) ((ε * (1 - ε)) ^ (-(1 : ℝ) / (m : ℝ))) < ‖t‖) :
    1 < ‖t‖ ∧ 1 < ε * ‖t‖ ^ (m - 1) ∧ 1 < ε * (1 - ε) * ‖t‖ ^ m := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlt1 : ε ^ (-(1 : ℝ) / ((m : ℝ) - 1)) < ‖t‖ := lt_of_le_of_lt (le_max_left _ _) ht
  have hlt2 : (ε * (1 - ε)) ^ (-(1 : ℝ) / (m : ℝ)) < ‖t‖ :=
    lt_of_le_of_lt (le_max_right _ _) ht
  have hgt1 : 1 < ‖t‖ := by
    have h1 : (1 : ℝ) < ε ^ (-(1 : ℝ) / ((m : ℝ) - 1)) := by
      simpa using Real.rpow_lt_rpow_of_neg hε.1 hε.2 (div_neg_of_neg_of_pos (by norm_num) hm1)
    exact lt_trans h1 hlt1
  have hpow1 : 1 < ε * ‖t‖ ^ (m - 1) := by
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hε.1.le _) hlt1 hm1
    rw [← Real.rpow_mul hε.1.le, div_mul_cancel₀ _ hm1.ne', Real.rpow_neg_one,
      show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
      Real.rpow_natCast] at hp
    have hmul := mul_lt_mul_of_pos_left hp hε.1
    rwa [mul_inv_cancel₀ hε.1.ne'] at hmul
  have hpow2 : 1 < ε * (1 - ε) * ‖t‖ ^ m := by
    have hpos : 0 < ε * (1 - ε) := mul_pos hε.1 (sub_pos.mpr hε.2)
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hpos.le _) hlt2 hm0
    rw [← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hm0.ne', Real.rpow_neg_one,
      Real.rpow_natCast] at hp
    have hmul := mul_lt_mul_of_pos_left hp hpos
    rwa [mul_inv_cancel₀ hpos.ne'] at hmul
  exact ⟨hgt1, hpow1, hpow2⟩

private theorem lower_of_norm_sub_lt {a b : ℂ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h : ‖a - b‖ < ε * ‖b‖) : (1 - ε) * ‖b‖ < ‖a‖ ∧ 0 < ‖b‖ := by
  have hbnz : 0 < ‖b‖ := by
    have hnonneg : 0 ≤ ‖a - b‖ := norm_nonneg _
    nlinarith [hε.1]
  have htri : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    calc
      ‖b‖ = ‖a - (a - b)‖ := by ring_nf
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le a (a - b)
  exact ⟨by linarith, hbnz⟩

private theorem norm_mryPoly_mul_sub_X_mul_lt (m : ℕ) (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {t : ℂ}
    (ht : max (ε ^ (-(1 : ℝ) / ((m : ℝ) - 1))) ((ε * (1 - ε)) ^ (-(1 : ℝ) / (m : ℝ))) < ‖t‖) :
    ∀ n : ℕ, 1 ≤ n →
      ‖Polynomial.aeval t (mryPoly m hm (m * n)) -
          t * Polynomial.aeval t (mryPoly m hm (m * n - 1))‖ <
        ε * ‖t * Polynomial.aeval t (mryPoly m hm (m * n - 1))‖ := by
  obtain ⟨ht_gt_one, hpow_sub, hpow_m⟩ := ht_bounds_of_max_lt hm hε ht
  have ht_pos : 0 < ‖t‖ := lt_trans zero_lt_one ht_gt_one
  have h_eps_pow : 1 < ε * ‖t‖ ^ m := by
    have hpos : 0 < ε * ‖t‖ ^ m := mul_pos hε.1 (pow_pos ht_pos m)
    nlinarith [hε.1, hε.2]
  have h_C_gt : 1 < (1 - ε) * ‖t‖ ^ m := by
    have hpos : 0 < (1 - ε) * ‖t‖ ^ m := mul_pos (sub_pos.mpr hε.2) (pow_pos ht_pos m)
    nlinarith [hε.2]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [mryPoly_mul m hm le_rfl, mul_one]
      have hsub : m - 1 < m := Nat.sub_lt (by omega) Nat.one_pos
      rw [mryPoly_of_lt m hm hsub, map_add, map_mul, Polynomial.aeval_X, add_sub_cancel_left,
        mryPoly_one, Polynomial.aeval_X, map_pow, Polynomial.aeval_X, ← pow_succ',
        show m - 1 + 1 = m by omega, norm_pow]
      have hmul := mul_lt_mul_of_pos_left hpow_sub ht_pos
      rw [mul_one, ← mul_assoc, mul_comm ‖t‖ ε, mul_assoc, ← pow_succ',
        show m - 1 + 1 = m by omega] at hmul
      exact hmul
    · have ih_prev := ih (n - 1) (by omega) (by omega)
      have hprev_pos : 0 < ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖ := by
        obtain ⟨hl, hb⟩ := lower_of_norm_sub_lt hε ih_prev
        exact lt_trans (mul_pos (sub_pos.mpr hε.2) hb) hl
      have hstep : ∀ k : ℕ, k < n - 1 →
          (1 - ε) * ‖t‖ ^ m * ‖Polynomial.aeval t (mryPoly m hm (m * k))‖ <
            ‖Polynomial.aeval t (mryPoly m hm (m * (k + 1)))‖ := by
        intro k hk
        obtain ⟨hl, _⟩ := lower_of_norm_sub_lt hε (ih (k + 1) (by omega) (Nat.succ_pos k))
        have hsub : m * (k + 1) - 1 = m * k + (m - 1) := by rw [Nat.mul_succ]; omega
        rw [hsub, mryPoly_mul_add_eq_pow_mul m hm k (Nat.sub_lt (by omega) Nat.one_pos),
          map_mul, map_pow, Polynomial.aeval_X, ← mul_assoc, ← pow_succ',
          show m - 1 + 1 = m by omega, norm_mul, norm_pow] at hl
        simpa [mul_assoc] using hl
      have hiter : ∀ d j : ℕ, j + d ≤ n - 1 →
          ((1 - ε) * ‖t‖ ^ m) ^ d * ‖Polynomial.aeval t (mryPoly m hm (m * j))‖ ≤
            ‖Polynomial.aeval t (mryPoly m hm (m * (j + d)))‖ := by
        intro d
        induction d with
        | zero => intro j _; simp
        | succ d ihd =>
          intro j hjd
          have hC_pos : 0 < (1 - ε) * ‖t‖ ^ m := lt_trans zero_lt_one h_C_gt
          rw [pow_succ', mul_assoc, ← add_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (ihd j (by omega)) hC_pos.le)
            (hstep (j + d) (by omega)).le
      have hLHS :
          Polynomial.aeval t (mryPoly m hm (m * n)) -
              t * Polynomial.aeval t (mryPoly m hm (m * n - 1)) =
            Polynomial.aeval t (mryPoly m hm n) := by
        rw [mryPoly_mul m hm hn, map_add, map_mul, Polynomial.aeval_X, add_sub_cancel_left]
      have hRHS_eq :
          t * Polynomial.aeval t (mryPoly m hm (m * n - 1)) =
            t ^ m * Polynomial.aeval t (mryPoly m hm (m * (n - 1))) := by
        have hsub : m * n - 1 = m * (n - 1) + (m - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          rw [Nat.mul_succ, Nat.succ_sub_one]
          omega
        rw [hsub, mryPoly_mul_add_eq_pow_mul m hm (n - 1) (Nat.sub_lt (by omega) Nat.one_pos),
          map_mul, map_pow, Polynomial.aeval_X, ← mul_assoc, ← pow_succ',
          show m - 1 + 1 = m by omega]
      rw [hLHS, hRHS_eq, norm_mul, norm_pow]
      set n' := n / m
      set r := n % m
      have hdiv_mod : m * n' + r = n := Nat.div_add_mod n m
      have hr : r < m := Nat.mod_lt n (by omega)
      have hn'_le : n' ≤ n - 1 := by
        have : 2 * n' ≤ m * n' := Nat.mul_le_mul_right n' hm
        omega
      have hsplit : ‖Polynomial.aeval t (mryPoly m hm n)‖ =
          ‖t‖ ^ r * ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ := by
        conv_lhs => rw [← hdiv_mod]
        rw [mryPoly_mul_add_eq_pow_mul m hm n' hr, map_mul, map_pow, Polynomial.aeval_X,
          norm_mul, norm_pow]
      rw [hsplit]
      by_cases hd0 : n - 1 - n' = 0
      · have hn'_eq : n' = n - 1 := by omega
        have hr0 : r = 0 := by
          have : 2 * n' ≤ m * n' := Nat.mul_le_mul_right n' hm
          omega
        rw [hn'_eq, hr0, pow_zero, one_mul]
        calc
          ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖ =
              1 * ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖ := (one_mul _).symm
          _ < (ε * ‖t‖ ^ m) * ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖ :=
            mul_lt_mul_of_pos_right h_eps_pow hprev_pos
          _ = ε * (‖t‖ ^ m * ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖) := by ring
      · have hchain := hiter (n - 1 - n') n' (by omega)
        rw [show n' + (n - 1 - n') = n - 1 by omega] at hchain
        set C : ℝ := (1 - ε) * ‖t‖ ^ m
        have heps_C : 1 < ε * C ^ (n - 1 - n') := by
          have hmul : ε * C ≤ ε * C ^ (n - 1 - n') :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ h_C_gt.le hd0) hε.1.le
          have h1 : 1 < ε * C := by simpa [C, mul_assoc] using hpow_m
          exact lt_of_lt_of_le h1 hmul
        have hr_lt_m : ‖t‖ ^ r < ‖t‖ ^ m := pow_lt_pow_right₀ ht_gt_one hr
        by_cases hz : ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ = 0
        · rw [hz, mul_zero]
          exact mul_pos hε.1 (mul_pos (pow_pos ht_pos m) hprev_pos)
        · have hz_pos : 0 < ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          have h1 := mul_lt_mul_of_pos_right hr_lt_m hz_pos
          have h2 : ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ ≤
              ε * C ^ (n - 1 - n') * ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ := by
            simpa using mul_le_mul_of_nonneg_right heps_C.le hz_pos.le
          calc
            ‖t‖ ^ r * ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ <
                ‖t‖ ^ m * ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖ := h1
            _ ≤ ‖t‖ ^ m * (ε * C ^ (n - 1 - n') *
                  ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg ht_pos.le m)
            _ = ε * (‖t‖ ^ m * (C ^ (n - 1 - n') *
                  ‖Polynomial.aeval t (mryPoly m hm (m * n'))‖)) := by ring
            _ ≤ ε * (‖t‖ ^ m * ‖Polynomial.aeval t (mryPoly m hm (m * (n - 1)))‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hchain (pow_nonneg ht_pos.le m)) hε.1.le

private theorem mryPoly_aeval_ne_zero_of_ht (m : ℕ) (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {t : ℂ}
    (ht : max (ε ^ (-(1 : ℝ) / ((m : ℝ) - 1))) ((ε * (1 - ε)) ^ (-(1 : ℝ) / (m : ℝ))) < ‖t‖) :
    ∀ k : ℕ, Polynomial.aeval t (mryPoly m hm k) ≠ 0 := by
  have ht_pos : 0 < ‖t‖ := lt_trans zero_lt_one (ht_bounds_of_max_lt hm hε ht).1
  have ht_ne : t ≠ 0 := norm_ne_zero_iff.mp ht_pos.ne'
  intro k
  rw [← Nat.div_add_mod k m, mryPoly_mul_add_eq_pow_mul m hm (k / m) (Nat.mod_lt k (by omega)),
    map_mul, map_pow, Polynomial.aeval_X]
  refine mul_ne_zero (pow_ne_zero _ ht_ne) ?_
  by_cases hq : k / m = 0
  · rw [hq, mul_zero, mryPoly_zero, map_one]
    exact one_ne_zero
  · have hmul := norm_mryPoly_mul_sub_X_mul_lt m hm hε ht (k / m) (Nat.pos_of_ne_zero hq)
    obtain ⟨hl, hb⟩ := lower_of_norm_sub_lt hε hmul
    exact norm_ne_zero_iff.mp (lt_trans (mul_pos (sub_pos.mpr hε.2) hb) hl).ne'

/-- **Lemma 4.2** (`\label{LemComplexRoots}`): for `m ≥ 2`, `n ≥ 1`, `ε ∈ (0, 1)`, and any
`t : ℂ` with `‖t‖ > max (ε ^ (-(1 : ℝ) / (m - 1))) ((ε * (1 - ε)) ^ (-(1 : ℝ) / m))`,
`‖p_m(n, t) - t * p_m(n - 1, t)‖ < ε * ‖t * p_m(n - 1, t)‖`. -/
theorem norm_mryPoly_sub_X_mul_lt (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {t : ℂ}
    (ht : max (ε ^ (-(1 : ℝ) / ((m : ℝ) - 1))) ((ε * (1 - ε)) ^ (-(1 : ℝ) / (m : ℝ))) < ‖t‖) :
    ‖Polynomial.aeval t (mryPoly m hm n) -
        t * Polynomial.aeval t (mryPoly m hm (n - 1))‖ <
      ε * ‖t * Polynomial.aeval t (mryPoly m hm (n - 1))‖ := by
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : 1 ≤ k := by
      cases k with
      | zero => simp at hn
      | succ _ => exact Nat.succ_pos _
    exact norm_mryPoly_mul_sub_X_mul_lt m hm hε ht k hk
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [mryPoly_succ_of_not_dvd m hm hdvd, map_mul, Polynomial.aeval_X, Nat.succ_sub_one,
      sub_self, norm_zero]
    have ht_ne : t ≠ 0 :=
      norm_ne_zero_iff.mp (lt_trans zero_lt_one (ht_bounds_of_max_lt hm hε ht).1).ne'
    have hne : Polynomial.aeval t (mryPoly m hm n') ≠ 0 :=
      mryPoly_aeval_ne_zero_of_ht m hm hε ht n'
    exact mul_pos hε.1 (norm_pos_iff.mpr (mul_ne_zero ht_ne hne))

private theorem max_rpow_half_eq (m : ℕ) (hm : 2 ≤ m) :
    max ((1 / 2 : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) - 1)))
        (((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-(1 : ℝ) / (m : ℝ))) =
      (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
  have h1 : (1 / 2 : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) - 1)) = (2 : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have h2 : ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-(1 : ℝ) / (m : ℝ)) =
      (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    have hq : (1 / 2 : ℝ) * (1 - 1 / 2) = (4 : ℝ)⁻¹ := by norm_num
    rw [hq, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) = (2 : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hexp : (1 : ℝ) / ((m : ℝ) - 1) ≤ (2 : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ hm1 hm0]
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    nlinarith
  rw [h1, h2]
  exact max_eq_right (h4 ▸ (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr hexp)

/-- Explicit exponential lower bound on `‖p_m(n, t)‖` for `‖t‖ > 4 ^ (1 / m)` and `n ≥ 1`. -/
theorem mryPoly_aeval_lower_bound (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < ‖t‖) :
    (2 : ℝ) ^ (((2 : ℝ) / (m : ℝ) - 1) * (n : ℝ)) <
      ‖Polynomial.aeval t (mryPoly m hm n)‖ := by
  have ht_max :
      max ((1 / 2 : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) - 1)))
          (((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-(1 : ℝ) / (m : ℝ))) < ‖t‖ := by
    rwa [max_rpow_half_eq m hm]
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstep : ∀ k : ℕ, (‖t‖ / 2) ^ k ≤ ‖Polynomial.aeval t (mryPoly m hm k)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlem := norm_mryPoly_sub_X_mul_lt m hm (by omega : 1 ≤ k + 1) hε ht_max
      obtain ⟨hl, _⟩ := lower_of_norm_sub_lt hε hlem
      rw [Nat.add_sub_cancel] at hl
      have hcoef : (1 - (1 / 2 : ℝ)) * ‖t * Polynomial.aeval t (mryPoly m hm k)‖ =
          (‖t‖ / 2) * ‖Polynomial.aeval t (mryPoly m hm k)‖ := by
        rw [norm_mul]
        ring
      rw [hcoef] at hl
      have ht_pos : 0 ≤ ‖t‖ / 2 := div_nonneg (norm_nonneg t) (by norm_num)
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih ht_pos) hl.le
  have hpow4 : (2 : ℝ) ^ (((2 : ℝ) / (m : ℝ) - 1) * (n : ℝ)) =
      ((4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) ^ n := by
    have h42 : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) = (2 : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_sub (by norm_num),
      Real.rpow_one, h42]
  have hbase_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2 :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have hbase_lt : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2 < ‖t‖ / 2 :=
    div_lt_div_of_pos_right ht (by norm_num)
  have hlt_pow : ((4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) / 2) ^ n < (‖t‖ / 2) ^ n :=
    pow_lt_pow_left₀ hbase_lt hbase_pos.le (by omega)
  rw [hpow4]
  exact lt_of_lt_of_le hlt_pow (hstep n)

/-- **Theorem 4.3** (`\label{ThmComplexRoots}`): every complex root $t$ of $p_m(n, t)$ satisfies
$|t| < 4^{1/m}$. -/
theorem norm_lt_rpow_of_mryPoly_aeval_eq_zero (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {t : ℂ}
    (ht : Polynomial.aeval t (mryPoly m hm n) = 0) :
    ‖t‖ < (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
  by_contra hle
  push Not at hle
  cases n with
  | zero =>
    rw [mryPoly_zero, map_one] at ht
    exact one_ne_zero ht
  | succ n =>
    let u : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * t
    have h4_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hbound : ∀ k : ℕ,
        (2 : ℝ) ^ (((2 : ℝ) / (m : ℝ) - 1) * ((n + 1 : ℕ) : ℝ)) ≤
          ‖Polynomial.aeval (u k) (mryPoly m hm (n + 1))‖ := by
      intro k
      have hk1 : 1 < 1 + 1 / ((k : ℝ) + 1) := by
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hnorm : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < ‖u k‖ := by
        have hpos_coef : 0 ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
        rw [show u k = ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * t from rfl, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hpos_coef]
        have hlt1 : ‖t‖ < (1 + 1 / ((k : ℝ) + 1)) * ‖t‖ :=
          lt_mul_of_one_lt_left (lt_of_lt_of_le h4_pos hle) hk1
        exact lt_of_le_of_lt hle hlt1
      exact (mryPoly_aeval_lower_bound m hm (Nat.succ_pos n) hnorm).le
    have hlim_coef :
        Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have hlim_u : Filter.Tendsto u Filter.atTop (𝓝 t) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ))
          Filter.atTop (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_coef)
      simpa [u] using h1.mul_const t
    have hlim_norm :
        Filter.Tendsto (fun k : ℕ ↦ ‖Polynomial.aeval (u k) (mryPoly m hm (n + 1))‖)
          Filter.atTop (𝓝 ‖Polynomial.aeval t (mryPoly m hm (n + 1))‖) :=
      (Polynomial.continuous_aeval (p := mryPoly m hm (n + 1))).norm.continuousAt.tendsto.comp
        hlim_u
    have hge := ge_of_tendsto hlim_norm (Filter.Eventually.of_forall hbound)
    rw [ht, norm_zero] at hge
    have hpos : 0 < (2 : ℝ) ^ (((2 : ℝ) / (m : ℝ) - 1) * ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    linarith

/-- **Corollary**: for all $m \ge 2$, every complex root $t$ of $p_m(n, t)$ satisfies
$|t| < 2$. -/
theorem norm_lt_two_of_mryPoly_aeval_eq_zero (m : ℕ) (hm : 2 ≤ m) (n : ℕ) {t : ℂ}
    (ht : Polynomial.aeval t (mryPoly m hm n) = 0) : ‖t‖ < 2 := by
  have hlt := norm_lt_rpow_of_mryPoly_aeval_eq_zero m hm n ht
  have hexp : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    exact one_div_le_one_div_of_le (by norm_num) hm_real
  have hle : (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp
  have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

/-! ### Reduced Polynomials $\widetilde{p_m}(n, t)$ and $P_m(n, q)$ -/

/-- The reduced $m$-ary partition polynomial $P_m(n, q) \in \mathbb{N}[q]$, defined by
$P_m(0, q) = 1$ and $P_m(n, q) = q^{1 + \nu_m(n)} P_m(n - 1, q) + P_m(\lfloor n / m \rfloor, q)$
for $n \ge 1$. -/
noncomputable def mryPolyReduced (m : ℕ) (hm : 2 ≤ m) : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 =>
    have hdiv_lt : (n + 1) / m < n + 1 := Nat.div_lt_self (Nat.succ_pos n) hm
    Polynomial.X ^ (1 + multiplicity m (n + 1)) * mryPolyReduced m hm n +
      mryPolyReduced m hm ((n + 1) / m)
termination_by n => n

/-- Base case $P_m(0, q) = 1$. -/
@[simp]
theorem mryPolyReduced_zero (m : ℕ) (hm : 2 ≤ m) : mryPolyReduced m hm 0 = 1 := by
  rw [mryPolyReduced]

/-- Successor recurrence for `mryPolyReduced`. -/
theorem mryPolyReduced_succ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPolyReduced m hm (n + 1) =
      Polynomial.X ^ (1 + multiplicity m (n + 1)) * mryPolyReduced m hm n +
        mryPolyReduced m hm ((n + 1) / m) := by
  conv_lhs => rw [mryPolyReduced]

/-- Recurrence relation for $P_m(n, q)$ for all $n \ge 1$ (and in particular $n \ge 2$):
$P_m(n, q) = q^{1 + \nu_m(n)} P_m(n - 1, q) + P_m(\lfloor n / m \rfloor, q)$. -/
theorem mryPolyReduced_rec (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    mryPolyReduced m hm n =
      Polynomial.X ^ (1 + multiplicity m n) * mryPolyReduced m hm (n - 1) +
        mryPolyReduced m hm (n / m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [mryPolyReduced_succ, Nat.succ_sub_one]

/-- Recurrence relation for $P_m(n, q)$ for all $n \ge 2$. -/
theorem mryPolyReduced_rec_of_two_le (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    mryPolyReduced m hm n =
      Polynomial.X ^ (1 + multiplicity m n) * mryPolyReduced m hm (n - 1) +
        mryPolyReduced m hm (n / m) :=
  mryPolyReduced_rec m hm (by omega)

/-- Small-index formula for `mryPolyReduced`: for $k < m$, $P_m(k, q) = [k + 1]_q$. -/
theorem mryPolyReduced_lt (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    mryPolyReduced m hm k = QAnalogue.polyQInt ℕ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mryPolyReduced_succ]
    have hndvd : ¬ m ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
    have hmult : multiplicity m (k + 1) = 0 := multiplicity_eq_zero_of_not_dvd hndvd
    have hdiv : (k + 1) / m = 0 := Nat.div_eq_of_lt hk
    rw [hmult, add_zero, pow_one, hdiv, mryPolyReduced_zero, ih (by omega),
      QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, add_comm]
    exact (QAnalogue.qInt_succ' _ _).symm

/-- Cleared-denominator form of the small-index formula: for $k < m$,
$(q - 1) P_m(k, q) = q^{k + 1} - 1$ in $\mathbb{Z}[q]$. -/
theorem mryPolyReduced_lt_mul_sub_one (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k < m) :
    (Polynomial.X - 1) * ((mryPolyReduced m hm k).map (Nat.castRingHom ℤ)) =
      Polynomial.X ^ (k + 1) - 1 := by
  rw [mryPolyReduced_lt m hm hk, QAnalogue.map_polyQInt, QAnalogue.polyQInt_def, mul_comm,
    QAnalogue.qInt_mul_sub_one]

/-- The reduced polynomial
$\widetilde{p_m}(n, t) = t^{-s_m(n)} p_m(n, t) \in \mathbb{N}_0[t^{m-1}]$, defined via
$P_m(\lfloor n / m \rfloor, t^{m - 1})$. -/
noncomputable def mryPolyTilde (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : Polynomial ℤ :=
  ((mryPolyReduced m hm (n / m)).map (Nat.castRingHom ℤ)).comp (Polynomial.X ^ (m - 1))

/-- Definitional expression of `mryPolyTilde` as $P_m(\lfloor n / m \rfloor, t^{m - 1})$. -/
theorem mryPolyTilde_eq_map_comp (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPolyTilde m hm n =
      ((mryPolyReduced m hm (n / m)).map (Nat.castRingHom ℤ)).comp (Polynomial.X ^ (m - 1)) :=
  (rfl)

/-- Base case $\widetilde{p_m}(0, t) = 1$. -/
@[simp]
theorem mryPolyTilde_zero (m : ℕ) (hm : 2 ≤ m) : mryPolyTilde m hm 0 = 1 := by
  simp [mryPolyTilde_eq_map_comp]

/-- Witness form of $\widetilde{p_m}(n, t) \in \mathbb{N}_0[t^{m-1}]$. -/
theorem exists_mryPolyTilde_eq_map_comp (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    ∃ Q : Polynomial ℕ,
      mryPolyTilde m hm n = (Q.map (Nat.castRingHom ℤ)).comp (Polynomial.X ^ (m - 1)) :=
  ⟨mryPolyReduced m hm (n / m), (rfl)⟩

/-- Relation $\widetilde{p_m}(m n, t) = P_m(n, t^{m - 1})$. -/
theorem mryPolyTilde_mul (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPolyTilde m hm (m * n) =
      ((mryPolyReduced m hm n).map (Nat.castRingHom ℤ)).comp (Polynomial.X ^ (m - 1)) := by
  rw [mryPolyTilde_eq_map_comp, Nat.mul_div_cancel_left n (by omega : 0 < m)]

private theorem multiplicity_mul_self_left {m q : ℕ} (hm : 2 ≤ m) (hq : q ≠ 0) :
    multiplicity m (m * q) = multiplicity m q + 1 := by
  have hm1 : m ≠ 1 := by omega
  have hpos : 0 < m := by omega
  have hmq : m * q ≠ 0 := Nat.mul_ne_zero hpos.ne' hq
  apply le_antisymm
  · have hdvd : m ^ multiplicity m (m * q) ∣ m * q := pow_multiplicity_dvd m (m * q)
    have h1 : 1 ≤ multiplicity m (m * q) := by
      rcases (multiplicity_dvd_iff_of_ne_one hm1 1 (m * q)).mp (by simp) with h | hle
      · exact absurd h hmq
      · exact hle
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : multiplicity m (m * q) ≠ 0)
    rw [ha, pow_succ', Nat.mul_dvd_mul_iff_left hpos] at hdvd
    have ha_le : a ≤ multiplicity m q := by
      rcases (multiplicity_dvd_iff_of_ne_one hm1 a q).mp hdvd with rfl | hle
      · exact absurd rfl hq
      · exact hle
    omega
  · have hdvd : m ^ (multiplicity m q + 1) ∣ m * q := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left m (pow_multiplicity_dvd m q)
    rcases (multiplicity_dvd_iff_of_ne_one hm1 (multiplicity m q + 1) (m * q)).mp hdvd with
        h | hle
    · exact absurd h hmq
    · exact hle

private theorem sum_digits_add_mul_multiplicity (m : ℕ) (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 ≤ k →
      (Nat.digits m k).sum + (m - 1) * multiplicity m k = (Nat.digits m (k - 1)).sum + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hdvd : m ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : 1 ≤ q := by
        cases q with
        | zero => simp at hk
        | succ _ => exact Nat.succ_pos _
      have hq_lt : q < m * q := by
        have h2 : 2 * q ≤ m * q := Nat.mul_le_mul_right q hm
        omega
      have ihq := ih q hq_lt hq
      have hs1 : (Nat.digits m (m * q)).sum = (Nat.digits m q).sum := by
        simpa using Nat.sum_digits_add_mul (Nat.zero_lt_of_lt hm) q
      have hs2 : (Nat.digits m (m * q - 1)).sum = (m - 1) + (Nat.digits m (q - 1)).sum := by
        have hsub : m * q - 1 = (m - 1) + m * (q - 1) := by
          obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          rw [Nat.mul_succ, Nat.succ_sub_one]
          omega
        rw [hsub]
        exact Nat.sum_digits_add_mul (Nat.sub_lt (by omega) Nat.one_pos) (q - 1)
      rw [hs1, hs2, multiplicity_mul_self_left hm (by omega : q ≠ 0), mul_add, mul_one,
        ← add_assoc, ihq]
      omega
    · have hmult : multiplicity m k = 0 := multiplicity_eq_zero_of_not_dvd hdvd
      have hrem_pos : 1 ≤ k % m := by
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      have hrem_lt : k % m < m := Nat.mod_lt k (by omega)
      have hs1 : (Nat.digits m k).sum = k % m + (Nat.digits m (k / m)).sum := by
        conv_lhs => rw [← Nat.div_add_mod k m, add_comm]
        exact Nat.sum_digits_add_mul hrem_lt (k / m)
      have hs2 : (Nat.digits m (k - 1)).sum = (k % m - 1) + (Nat.digits m (k / m)).sum := by
        have hsub : k - 1 = (k % m - 1) + m * (k / m) := by
          have := Nat.div_add_mod k m
          omega
        rw [hsub]
        exact Nat.sum_digits_add_mul (by omega) (k / m)
      rw [hmult, mul_zero, add_zero, hs1, hs2]
      omega

private noncomputable def evalReduced (m : ℕ) (P : Polynomial ℕ) : Polynomial ℤ :=
  (P.map (Nat.castRingHom ℤ)).comp (Polynomial.X ^ (m - 1))

private theorem evalReduced_add (m : ℕ) (P Q : Polynomial ℕ) :
    evalReduced m (P + Q) = evalReduced m P + evalReduced m Q := by
  simp [evalReduced, Polynomial.map_add, Polynomial.add_comp]

private theorem evalReduced_mul (m : ℕ) (P Q : Polynomial ℕ) :
    evalReduced m (P * Q) = evalReduced m P * evalReduced m Q := by
  simp [evalReduced, Polynomial.map_mul, Polynomial.mul_comp]

private theorem evalReduced_X_pow (m k : ℕ) :
    evalReduced m (Polynomial.X ^ k) = Polynomial.X ^ ((m - 1) * k) := by
  simp [evalReduced, Polynomial.map_pow, ← pow_mul]

/-- **Theorem 4.5** (`\label{ThmPolynomialP}`): for every $m \ge 2$ and $n \in \mathbb{N}$,
$t^{s_m(n)} \widetilde{p_m}(n, t) = p_m(n, t)$. -/
theorem X_pow_sum_digits_mul_mryPolyTilde (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    Polynomial.X ^ (Nat.digits m n).sum * mryPolyTilde m hm n = mryPoly m hm n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hr0 : n % m = 0
    · have hdvd : m ∣ n := Nat.dvd_of_mod_eq_zero hr0
      obtain ⟨k, rfl⟩ := hdvd
      cases k with
      | zero => simp
      | succ k =>
        have hk : 1 ≤ k + 1 := Nat.succ_pos k
        have hk_lt : k + 1 < m * (k + 1) := by
          have h2 : 2 * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right (k + 1) hm
          omega
        have hmk_lt : m * k < m * (k + 1) := by
          rw [Nat.mul_succ]
          omega
        have ih_k := ih (k + 1) hk_lt
        have ih_mk := ih (m * k) hmk_lt
        have hs_mk : (Nat.digits m (m * k)).sum = (Nat.digits m k).sum := by
          simpa using Nat.sum_digits_add_mul (Nat.zero_lt_of_lt hm) k
        have hs_m_succ : (Nat.digits m (m * (k + 1))).sum = (Nat.digits m (k + 1)).sum := by
          simpa using Nat.sum_digits_add_mul (Nat.zero_lt_of_lt hm) (k + 1)
        rw [mryPolyTilde_mul m hm (k + 1), hs_m_succ]
        change Polynomial.X ^ (Nat.digits m (k + 1)).sum *
            evalReduced m (mryPolyReduced m hm (k + 1)) =
          mryPoly m hm (m * (k + 1))
        rw [mryPolyReduced_succ, evalReduced_add, evalReduced_mul, evalReduced_X_pow, mul_add]
        have hexp :
            (Nat.digits m (k + 1)).sum + (m - 1) * (1 + multiplicity m (k + 1)) =
              m + (Nat.digits m k).sum := by
          have hs := sum_digits_add_mul_multiplicity m hm (k + 1) hk
          rw [Nat.succ_sub_one] at hs
          have h1 : 1 ≤ m := by omega
          zify [h1] at hs ⊢
          linarith
        have hterm1 :
            Polynomial.X ^ (Nat.digits m (k + 1)).sum *
                (Polynomial.X ^ ((m - 1) * (1 + multiplicity m (k + 1))) *
                  evalReduced m (mryPolyReduced m hm k)) =
              Polynomial.X ^ m * mryPoly m hm (m * k) := by
          rw [← mul_assoc, ← pow_add, hexp, pow_add, mul_assoc]
          congr 1
          simpa [evalReduced, mryPolyTilde_mul m hm k, hs_mk] using ih_mk
        have hterm2 :
            Polynomial.X ^ (Nat.digits m (k + 1)).sum *
                evalReduced m (mryPolyReduced m hm ((k + 1) / m)) =
              mryPoly m hm (k + 1) := by
          simpa [evalReduced, mryPolyTilde_eq_map_comp] using ih_k
        rw [hterm1, hterm2, ← mryPoly_mul_succ m hm k]
    · have hlt : m * (n / m) < n := by
        have := Nat.div_add_mod n m
        omega
      have ih_mul := ih (m * (n / m)) hlt
      have hs_n : (Nat.digits m n).sum = n % m + (Nat.digits m (n / m)).sum := by
        conv_lhs => rw [← Nat.div_add_mod n m, add_comm]
        exact Nat.sum_digits_add_mul (Nat.mod_lt n (by omega)) (n / m)
      have hs_mk : (Nat.digits m (m * (n / m))).sum = (Nat.digits m (n / m)).sum := by
        simpa using Nat.sum_digits_add_mul (Nat.zero_lt_of_lt hm) (n / m)
      rw [mryPolyTilde_eq_map_comp]
      calc
        Polynomial.X ^ (Nat.digits m n).sum *
            ((mryPolyReduced m hm (n / m)).map (Nat.castRingHom ℤ)).comp
              (Polynomial.X ^ (m - 1)) =
            Polynomial.X ^ (n % m) *
              (Polynomial.X ^ (Nat.digits m (m * (n / m))).sum *
                mryPolyTilde m hm (m * (n / m))) := by
          rw [hs_n, pow_add, mul_assoc, hs_mk, mryPolyTilde_mul]
        _ = Polynomial.X ^ (n % m) * mryPoly m hm (m * (n / m)) := by rw [ih_mul]
        _ = mryPoly m hm (m * (n / m) + n % m) :=
          (mryPoly_mul_add_eq_pow_mul m hm (n / m) (Nat.mod_lt n (by omega))).symm
        _ = mryPoly m hm n := by rw [Nat.div_add_mod]

/-- Evaluation identity connecting $P_m(n, q)$ and $\widetilde{p_m}(mn, t)$ when $q = t^{m - 1}$
in any commutative ring `A`. -/
theorem aeval_mryPolyReduced_eq_aeval_mryPolyTilde {A : Type*} [CommRing A] (m : ℕ) (hm : 2 ≤ m)
    (n : ℕ) (t : A) :
    Polynomial.aeval (t ^ (m - 1)) (mryPolyReduced m hm n) =
      Polynomial.aeval t (mryPolyTilde m hm (m * n)) := by
  rw [mryPolyTilde_mul, Polynomial.aeval_comp, Polynomial.aeval_X_pow,
    show Nat.castRingHom ℤ = algebraMap ℕ ℤ from rfl, Polynomial.aeval_map_algebraMap]

/-- Evaluation of $t^{s_m(n)} \widetilde{p_m}(n, t) = p_m(n, t)$ at any point `t : A` in a
commutative ring `A`. -/
theorem pow_sum_digits_mul_aeval_mryPolyTilde {A : Type*} [CommRing A] (m : ℕ) (hm : 2 ≤ m)
    (n : ℕ) (t : A) :
    t ^ (Nat.digits m n).sum * Polynomial.aeval t (mryPolyTilde m hm n) =
      Polynomial.aeval t (mryPoly m hm n) := by
  have h := congrArg (Polynomial.aeval t) (X_pow_sum_digits_mul_mryPolyTilde m hm n)
  simpa [map_mul, map_pow, Polynomial.aeval_X] using h

/-! ### Concrete Non-Vacuity Checks -/

private theorem mryPolyReduced_one_eq (m : ℕ) (hm : 2 ≤ m) :
    mryPolyReduced m hm 1 = Polynomial.X + 1 := by
  rw [mryPolyReduced_lt m hm (by omega), QAnalogue.polyQInt_def, QAnalogue.qInt_succ',
    QAnalogue.qInt_one_right, mul_one, add_comm]

/-- Explicit evaluation $P_2(2, q) = q^3 + q^2 + q + 1$. -/
theorem mryPolyReduced_two_two :
    mryPolyReduced 2 le_rfl 2 =
      Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hmult2 : multiplicity 2 2 = 1 := Nat.Prime.multiplicity_self
  rw [mryPolyReduced_rec 2 le_rfl (by decide), hmult2, show 2 - 1 = 1 by decide,
    show 2 / 2 = 1 by decide, mryPolyReduced_one_eq]
  ring

/-- Explicit evaluation $P_2(3, q) = q^4 + q^3 + q^2 + 2 q + 1$. -/
theorem mryPolyReduced_two_three :
    mryPolyReduced 2 le_rfl 3 =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  have hmult3 : multiplicity 2 3 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [mryPolyReduced_rec 2 le_rfl (by decide), hmult3, show 3 - 1 = 2 by decide,
    show 3 / 2 = 1 by decide, mryPolyReduced_two_two, mryPolyReduced_one_eq]
  ring

/-- Explicit evaluation $\widetilde{p_2}(6, t) = t^4 + t^3 + t^2 + 2 t + 1$. -/
theorem mryPolyTilde_two_six :
    mryPolyTilde 2 le_rfl 6 =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, mryPolyTilde_mul 2 le_rfl 3, mryPolyReduced_two_three]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- Explicit evaluation $P_3(3, q) = q^4 + q^3 + q^2 + q + 1$. -/
theorem mryPolyReduced_three_three :
    mryPolyReduced 3 (by decide) 3 =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have h2 : mryPolyReduced 3 (by decide) 2 = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [mryPolyReduced_lt 3 (by decide) (by decide), QAnalogue.polyQInt_def,
      QAnalogue.qInt_succ, QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]
    ring
  have hmult3 : multiplicity 3 3 = 1 := Nat.Prime.multiplicity_self
  rw [mryPolyReduced_rec 3 (by decide) (by decide), hmult3, show 3 - 1 = 2 by decide,
    show 3 / 3 = 1 by decide, h2, mryPolyReduced_one_eq]
  ring

end Papers.arxiv_2403_07477
