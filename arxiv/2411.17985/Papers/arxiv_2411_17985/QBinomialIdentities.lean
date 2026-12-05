module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GrassmannIncidence
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generalized Real Gaussian Binomials, Cauchy $q$-Binomial Identities, and Spectral Inequalities

Proved unconditionally under standard Lean axioms: the real-top Gaussian $q$-binomial machinery,
Cauchy finite and formal $q$-binomial identities, alternating $q$-Vandermonde convolution,
$q$-Kneser eigenvalue comparison chain, and Appendix elimination identities and inequalities from
Shan–Zhou, *"$d$-Degree Erdős–Ko–Rado theorem for finite vector spaces"* (`arXiv:2411.17985v1`):

1. **Generalized real Gaussian binomials**: `qBinomReal`, `qBinomReal_natCast`, `qBinomReal_nat`,
   `qBinomReal_pos_of_le`, `qBinomReal_strictMonoOn`, `qBinomReal_continuous`, `qBinomReal_pascal`,
   `qBinomReal_pascal_dual`, and `qBinomReal_add_nat_eq_sum`.
2. **Cauchy & $q$-Vandermonde identities**: `qPochhammer_prod_eq_sum`,
   `qPochhammer_powerSeries_mul_eq_one`, `inv_qPochhammer_powerSeries_eq`,
   `inv_qPochhammer_summable`, `inv_qPochhammer_eq_tsum`, and `sum_qBinom_e11`.
3. **Eigenvalue chain & Appendix inequalities**: `lemma_l200_chain`,
   `lemma_l200_sharpness_d_zero`, `shanA`, `shanB`, `shanC`, `shanF`, `shanG`, `fallingQ`, `seqS`,
   `seqT`, `shanA_one_neg`, `shanB_one_neg`, `lemma_c1_elim`, `lemma_c2_elim`, `lemma_c3_ineq`,
   and `lemma_c4_ineq`.

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`):
- Section 1 (`main.tex:102–104`): `qBinomReal` and its positivity, monotonicity, and continuity.
- Section 2, `\ref{l10}` (`main.tex:167–176`): `qPochhammer_prod_eq_sum`,
  `qPochhammer_powerSeries_mul_eq_one`, `inv_qPochhammer_powerSeries_eq`,
  `inv_qPochhammer_summable`, `inv_qPochhammer_eq_tsum`.
- Section 2, `\eqref{e11}` (`main.tex:378–395`): `sum_qBinom_e11`.
- Section 3, `\eqref{a}`, `\eqref{b}`, `\eqref{cf}` (`main.tex:498–509`): `shanA`, `shanB`,
  `shanC`, `shanF`, `shanG`, `shanA_one_neg`, `shanB_one_neg`.
- Appendix, `\ref{l200}` (`main.tex:563–589`): `lemma_l200_chain`.
- Appendix, `\ref{c1}`–`\ref{c4}` (`main.tex:596–795`): `lemma_c1_elim`, `lemma_c2_elim`,
  `fallingQ`, `seqS`, `seqT`, `lemma_c3_ineq`, `lemma_c4_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17985

open Finset

/-! ### 1. Generalized real Gaussian binomial coefficients -/

section RealQBinom

/-- Generalized real Gaussian $q$-binomial coefficient $\binom{m}{k}_q$ for $q, m \in \mathbb{R}$
and $k \in \mathbb{Z}$, equal to $\prod_{i=0}^{k-1} \frac{q^{m-i} - 1}{q^{k-i} - 1}$ for
$k \ge 0$ and $0$ for $k < 0$. -/
noncomputable def qBinomReal (q m : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then
    ∏ i ∈ Finset.range k.toNat,
      ((q ^ (m - (i : ℝ)) - 1) / (q ^ ((k.toNat - i : ℕ) : ℝ) - 1))
  else 0

/-- Definitional unfolding of `qBinomReal`. -/
theorem qBinomReal_def (q m : ℝ) (k : ℤ) : qBinomReal q m k = if 0 ≤ k then
    ∏ i ∈ Finset.range k.toNat, ((q ^ (m - (i : ℝ)) - 1) / (q ^ ((k.toNat - i : ℕ) : ℝ) - 1))
  else 0 := rfl

/-- At $k = 0$, `qBinomReal q m 0 = 1`. -/
@[simp, grind =]
theorem qBinomReal_zero (q m : ℝ) : qBinomReal q m 0 = 1 := by simp [qBinomReal_def]

/-- For negative integer $k < 0$, `qBinomReal q m k = 0`. -/
@[simp, grind =]
theorem qBinomReal_of_neg (q m : ℝ) {k : ℤ} (hk : k < 0) : qBinomReal q m k = 0 := by
  simp [qBinomReal_def, not_le.mpr hk]

private lemma qBinomReal_of_nat (q m : ℝ) (k : ℕ) :
    qBinomReal q m (k : ℤ) =
      ∏ i ∈ Finset.range k, ((q ^ (m - (i : ℝ)) - 1) / (q ^ (k - i) - 1)) := by
  rw [qBinomReal_def]
  split_ifs with h
  · rw [Int.toNat_natCast]; exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_natCast]
  · exact absurd (Int.natCast_nonneg k) h

private lemma qBinomReal_eq_prod_div_prod (q m : ℝ) (k : ℕ) :
    qBinomReal q m (k : ℤ) =
      (∏ i ∈ Finset.range k, (q ^ (m - (i : ℝ)) - 1)) /
        ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) := by
  rw [qBinomReal_of_nat, Finset.prod_div_distrib]

private lemma prod_pow_sub_one_pos {q : ℝ} (hq : 1 < q) (k : ℕ) :
    0 < ∏ i ∈ Finset.range k, (q ^ (k - i) - 1) :=
  Finset.prod_pos fun i hi ↦
    sub_pos.mpr (one_lt_pow₀ hq (by have := Finset.mem_range.mp hi; omega))

private lemma prod_pow_sub_one_reflect (q : ℝ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (q ^ (k - i) - 1)) = ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) :=
  calc
    _ = ∏ j ∈ Finset.range k, (q ^ (k - (k - 1 - j)) - 1) := by
        simpa using (Finset.prod_range_reflect (fun i ↦ q ^ (k - i) - 1) k).symm
    _ = _ := Finset.prod_congr rfl fun j hj ↦ by
        have hjk : j < k := Finset.mem_range.mp hj; congr 2; omega

/-- For $1 < q$ and $m, k \in \mathbb{N}$, `qBinomReal q (m : ℝ) (k : ℤ) = (qBinom q m k : ℝ)`. -/
theorem qBinomReal_natCast {q : ℝ} (hq : 1 < q) (m k : ℕ) :
    qBinomReal q (m : ℝ) (k : ℤ) = (qBinom q m k : ℝ) := by
  rcases le_or_gt k m with hkm | hmk
  · rw [qBinomReal_eq_prod_div_prod, qBinom_eq_prod_div_prod hq hkm, prod_pow_sub_one_reflect]
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [← Nat.cast_sub (hik.le.trans hkm), Real.rpow_natCast]
  · rw [qBinomReal_eq_prod_div_prod, qBinom_eq_zero_of_lt q hmk,
      Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (by simp), zero_div]

/-- Natural-number cast bridge for `qBinomReal`: for $q \ge 2$ and $m, k \in \mathbb{N}$,
`qBinomReal (q : ℝ) (m : ℝ) (k : ℤ) = (qBinom q m k : ℝ)`. -/
theorem qBinomReal_nat {q : ℕ} (hq : 2 ≤ q) (m k : ℕ) :
    qBinomReal (q : ℝ) (m : ℝ) (k : ℤ) = (qBinom q m k : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [qBinomReal_natCast hq1, ← qBinom_natCast]

/-- For $1 < q$, $k \ge 0$, and $m \ge k$, `qBinomReal q m k` is strictly positive. -/
theorem qBinomReal_pos_of_le {q : ℝ} (hq : 1 < q) {m : ℝ} {k : ℤ} (hk : 0 ≤ k)
    (hkm : (k : ℝ) ≤ m) : 0 < qBinomReal q m k := by
  lift k to ℕ using hk; rw [qBinomReal_of_nat]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  exact div_pos
    (sub_pos.mpr (Real.one_lt_rpow hq (sub_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hik) hkm))))
    (sub_pos.mpr (one_lt_pow₀ hq (by omega)))

/-- For $1 < q$ and $k \ge 1$, $m \mapsto \binom{m}{k}_q$ is strictly increasing on
$\{m \in \mathbb{R} \mid m \ge k\}$. -/
theorem qBinomReal_strictMonoOn {q : ℝ} (hq : 1 < q) {k : ℤ} (hk : 1 ≤ k) :
    StrictMonoOn (fun m ↦ qBinomReal q m k) (Set.Ici (k : ℝ)) := by
  lift k to ℕ using (le_trans (by decide) hk)
  have hk1 : 1 ≤ k := Int.ofNat_le.mp hk
  intro m₁ hm₁ m₂ hm₂ hm; dsimp only; rw [qBinomReal_of_nat, qBinomReal_of_nat]
  refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ (Finset.nonempty_range_iff.mpr (by omega))
  · intro i hi; have hik : i < k := Finset.mem_range.mp hi
    exact div_pos (sub_pos.mpr (Real.one_lt_rpow hq
      (sub_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hik) hm₁))))
      (sub_pos.mpr (one_lt_pow₀ hq (by omega)))
  · intro i hi; have hik : i < k := Finset.mem_range.mp hi
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (Real.strictMono_rpow_of_base_gt_one hq (sub_lt_sub_right hm _)) 1)
      (sub_pos.mpr (one_lt_pow₀ hq (by omega)))

private lemma continuous_range_prod (k : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun m ↦ ∏ i ∈ Finset.range k, f i m := by
  induction k with
  | zero => simp [continuous_const]
  | succ k ih => simp only [Finset.prod_range_succ]; exact ih.mul (hf k)

/-- For $1 < q$ and fixed $k \in \mathbb{Z}$, $m \mapsto \binom{m}{k}_q$ is continuous on
$\mathbb{R}$. -/
theorem qBinomReal_continuous {q : ℝ} (hq : 1 < q) (k : ℤ) :
    Continuous (fun m ↦ qBinomReal q m k) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hfun : (fun m ↦ qBinomReal q m (k : ℤ)) = fun m ↦ ∏ i ∈ Finset.range k,
        ((Real.exp (Real.log q * (m - (i : ℝ))) - 1) / (q ^ (k - i) - 1)) := by
      ext m; rw [qBinomReal_of_nat]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    rw [hfun]
    exact continuous_range_prod k _ fun i ↦ ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).sub
      continuous_const).div_const _
  · rw [show (fun m ↦ qBinomReal q m k) = fun _ ↦ 0 from
      funext fun m ↦ qBinomReal_of_neg q m (not_le.mp hk)]
    exact continuous_const

private lemma qBinomReal_pascal_aux {q : ℝ} (hq : 1 < q) (m : ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, (q ^ (n - i) - 1)) ≠ 0 ∧ q ^ (n + 1) - 1 ≠ 0 ∧
    ∏ i ∈ Finset.range (n + 1), (q ^ (m + 1 - (i : ℝ)) - 1) =
      (q ^ (m + 1) - 1) * ∏ i ∈ Finset.range n, (q ^ (m - (i : ℝ)) - 1) ∧
    ∏ i ∈ Finset.range (n + 1), (q ^ (n + 1 - i) - 1) =
      (q ^ (n + 1) - 1) * ∏ i ∈ Finset.range n, (q ^ (n - i) - 1) := by
  refine ⟨(prod_pow_sub_one_pos hq n).ne',
    (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero n))).ne', ?_, ?_⟩
  · rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring_nf)
  · rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ_eq_sub])

/-- Primary real-top $q$-Pascal recurrence:
$\binom{m + 1}{k}_q = q^k \binom{m}{k}_q + \binom{m}{k - 1}_q$. -/
theorem qBinomReal_pascal {q : ℝ} (hq : 1 < q) (m : ℝ) (k : ℤ) :
    qBinomReal q (m + 1) k = q ^ k * qBinomReal q m k + qBinomReal q m (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [qBinomReal_of_neg _ _ hk, qBinomReal_of_neg _ _ (by omega : k - 1 < 0)]
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, qBinomReal_eq_prod_div_prod,
      qBinomReal_eq_prod_div_prod, qBinomReal_eq_prod_div_prod]
    obtain ⟨hD, hq_sub, hnum1, hden⟩ := qBinomReal_pascal_aux hq m n
    have hnum2 := Finset.prod_range_succ (fun i ↦ q ^ (m - (i : ℝ)) - 1) n
    have hexp : q * q ^ n * q ^ (m - (n : ℝ)) = q ^ (m + 1) := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans hq)]
      congr 1; push_cast; ring
    rw [hnum1, hnum2, hden, zpow_natCast]; field_simp [hD, hq_sub]
    linear_combination -(∏ i ∈ Finset.range n, (q ^ (m - (i : ℝ)) - 1)) * hexp

/-- Dual real-top $q$-Pascal recurrence:
$\binom{m + 1}{k}_q = q^{m + 1 - k} \binom{m}{k - 1}_q + \binom{m}{k}_q$. -/
theorem qBinomReal_pascal_dual {q : ℝ} (hq : 1 < q) (m : ℝ) (k : ℤ) :
    qBinomReal q (m + 1) k =
      q ^ (m + 1 - (k : ℝ)) * qBinomReal q m (k - 1) + qBinomReal q m k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [qBinomReal_of_neg _ _ hk, qBinomReal_of_neg _ _ (by omega : k - 1 < 0)]
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, qBinomReal_eq_prod_div_prod,
      qBinomReal_eq_prod_div_prod, qBinomReal_eq_prod_div_prod]
    obtain ⟨hD, hq_sub, hnum1, hden⟩ := qBinomReal_pascal_aux hq m n
    have hnum2 := Finset.prod_range_succ (fun i ↦ q ^ (m - (i : ℝ)) - 1) n
    have hexp1 : m + 1 - (((n + 1 : ℕ) : ℤ) : ℝ) = m - (n : ℝ) := by push_cast; ring
    have hexp2 : q ^ (m - (n : ℝ)) * (q * q ^ n) = q ^ (m + 1) := by
      rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans hq)]
      congr 1; push_cast; ring
    rw [hnum1, hnum2, hden, hexp1]; field_simp [hD, hq_sub]
    linear_combination -(∏ i ∈ Finset.range n, (q ^ (m - (i : ℝ)) - 1)) * hexp2

/-- Real/integer-top $q$-Vandermonde convolution:
$\binom{a + u}{c}_q = \sum_{i=0}^u q^{(a - c + i) i} \binom{a}{c - i}_q \binom{u}{i}_q$. -/
theorem qBinomReal_add_nat_eq_sum {q : ℝ} (hq : 1 < q) (a : ℝ) (u : ℕ) (c : ℤ) :
    qBinomReal q (a + (u : ℝ)) c = ∑ i ∈ Finset.range (u + 1),
      q ^ ((a - (c : ℝ) + (i : ℝ)) * (i : ℝ)) * qBinomReal q a (c - (i : ℤ)) * qBinom q u i := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  induction u generalizing c with
  | zero => simp
  | succ u ih =>
    rw [show a + ((u + 1 : ℕ) : ℝ) = (a + (u : ℝ)) + 1 by push_cast; ring,
      qBinomReal_pascal_dual hq (a + (u : ℝ)) c, ih (c - 1), ih c, Finset.mul_sum]
    have hsum1 : (∑ i ∈ Finset.range (u + 1), q ^ (a + (u : ℝ) + 1 - (c : ℝ)) *
        (q ^ ((a - ((c - 1 : ℤ) : ℝ) + (i : ℝ)) * (i : ℝ)) *
          qBinomReal q a (c - 1 - (i : ℤ)) * qBinom q u i)) =
        ∑ i ∈ Finset.range (u + 1),
          q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) *
            qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * (q ^ (u - i) * qBinom q u i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiu : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : q ^ (a + (u : ℝ) + 1 - (c : ℝ)) *
            q ^ ((a - ((c - 1 : ℤ) : ℝ) + (i : ℝ)) * (i : ℝ)) =
          q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) * q ^ (u - i) := by
        rw [← Real.rpow_natCast q (u - i), ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1; rw [Nat.cast_sub hiu]; push_cast; ring
      rw [show c - 1 - (i : ℤ) = c - ((i + 1 : ℕ) : ℤ) by omega]
      calc _ = (q ^ (a + (u : ℝ) + 1 - (c : ℝ)) * q ^ ((a - ((c - 1 : ℤ) : ℝ) + (i : ℝ)) * i)) *
              qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * qBinom q u i := by ring
        _ = _ := by rw [hpow]; ring
    have hsplit_tail : (∑ i ∈ Finset.range (u + 1),
        q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) *
          qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * qBinom q (u + 1) (i + 1)) =
        (∑ i ∈ Finset.range (u + 1), q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) *
          qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * (q ^ (u - i) * qBinom q u i)) +
          ∑ i ∈ Finset.range (u + 1), q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) *
            qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * qBinom q u (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [qBinom_succ_succ_dual q u i, mul_add]
    have hshift2 : (∑ i ∈ Finset.range (u + 1), q ^ ((a - (c : ℝ) + (i : ℝ)) * (i : ℝ)) *
        qBinomReal q a (c - (i : ℤ)) * qBinom q u i) =
        q ^ ((a - (c : ℝ) + ((0 : ℕ) : ℝ)) * ((0 : ℕ) : ℝ)) *
          qBinomReal q a (c - ((0 : ℕ) : ℤ)) * qBinom q u 0 +
          ∑ i ∈ Finset.range (u + 1), q ^ ((a - (c : ℝ) + ((i + 1 : ℕ) : ℝ)) * ((i + 1 : ℕ) : ℝ)) *
            qBinomReal q a (c - ((i + 1 : ℕ) : ℤ)) * qBinom q u (i + 1) := by
      rw [Finset.sum_range_succ' _ u, Finset.sum_range_succ _ u,
        qBinom_eq_zero_of_lt q (Nat.lt_succ_self u), mul_zero, add_zero, add_comm]
    rw [hsum1, Finset.sum_range_succ' _ (u + 1), hshift2, hsplit_tail,
      show qBinom q (u + 1) 0 = qBinom q u 0 by simp]; ring

end RealQBinom

/-! ### 2. Cauchy $q$-binomial identities -/

section CauchyQBinomialPowerSeries

open scoped PowerSeries

/-- Cauchy finite $q$-binomial identity in product form over any commutative ring $R$. -/
theorem qPochhammer_prod_eq_sum {R : Type*} [CommRing R] (q z : R) (m : ℕ) :
    (∏ i ∈ Finset.range m, (1 - q ^ i * z)) =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * q ^ (j.choose 2) * qBinom q m j * z ^ j := by
  rw [← prod_one_sub_mul_pow_eq_sum_qBinom z q m]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

private lemma coeff_qPochhammer_powerSeries {R : Type*} [CommRing R] (q : R) (m s : ℕ) :
    PowerSeries.coeff s (∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X)) =
      (-1 : R) ^ s * q ^ (s.choose 2) * qBinom q m s := by
  have hprod : (∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X)) =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.C ((-1 : R) ^ j * q ^ (j.choose 2) * qBinom q m j) *
          (PowerSeries.X : R⟦X⟧) ^ j := by
    have h := qPochhammer_prod_eq_sum (PowerSeries.C q) (PowerSeries.X : R⟦X⟧) m
    have h1 : (∏ i ∈ Finset.range m, (1 - (PowerSeries.C q) ^ i * (PowerSeries.X : R⟦X⟧))) =
        ∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [map_pow]
    have h2 : (∑ j ∈ Finset.range (m + 1), (-1 : R⟦X⟧) ^ j * (PowerSeries.C q) ^ (j.choose 2) *
          qBinom (PowerSeries.C q) m j * (PowerSeries.X : R⟦X⟧) ^ j) =
        ∑ j ∈ Finset.range (m + 1),
          PowerSeries.C ((-1 : R) ^ j * q ^ (j.choose 2) * qBinom q m j) *
            (PowerSeries.X : R⟦X⟧) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_pow (PowerSeries.C : R →+* R⟦X⟧) q (j.choose 2),
        ← RingHom.map_qBinom PowerSeries.C q m j, ← map_one (PowerSeries.C : R →+* R⟦X⟧),
        ← map_neg (PowerSeries.C : R →+* R⟦X⟧) (1 : R),
        ← map_pow (PowerSeries.C : R →+* R⟦X⟧) (-1 : R) j, ← map_mul, ← map_mul]
    exact h1.symm.trans (h.trans h2)
  rw [hprod, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hs
  · rfl
  · rw [qBinom_eq_zero_of_lt q (by omega), mul_zero]

private lemma one_sub_C_mul_X_mul_qBinom_series {R : Type*} [CommRing R] (q : R) {m : ℕ}
    (_hm : 1 ≤ m) :
    (1 - PowerSeries.C (q ^ m) * PowerSeries.X) * PowerSeries.mk (fun j ↦ qBinom q (m + j) j) =
      PowerSeries.mk (fun j ↦ qBinom q (m + j - 1) j) := by
  ext j; cases j with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, add_zero,
      qBinom_zero_right, qBinom_zero_right]
  | succ j =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hdual := qBinom_succ_succ_dual q (m + j) j
    rw [show m + j - j = m by omega, show m + j + 1 = m + (j + 1) by omega] at hdual
    rw [show m + (j + 1) - 1 = m + j by omega, hdual]; ring

/-- Formal power-series Cauchy identity over any commutative ring $R$: for $1 \le m$,
$\bigl(\prod_{i=0}^{m-1} (1 - q^i X)\bigr) \cdot
\sum_{j=0}^{\infty} \binom{m + j - 1}{j}_q X^j = 1$. -/
theorem qPochhammer_powerSeries_mul_eq_one {R : Type*} [CommRing R] (q : R) {m : ℕ}
    (hm : 1 ≤ m) :
    (∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X)) *
        PowerSeries.mk (fun j ↦ qBinom q (m + j - 1) j) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, pow_zero, map_one, one_mul]
    ext j; cases j with
    | zero =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, sub_zero,
        PowerSeries.coeff_one, ite_eq_left rfl, qBinom_zero_right]
    | succ j =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero j)]
      simp only [Nat.add_sub_cancel_left, qBinom_self, sub_self]
  | succ k ih =>
    have hm' : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, Finset.prod_range_succ, mul_assoc]
    have heq : PowerSeries.mk (fun j ↦ qBinom q (k + 1 + j) j) =
        PowerSeries.mk (fun j ↦ qBinom q (k + 1 + 1 + j - 1) j) := by
      ext j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, show k + 1 + 1 + j - 1 = k + 1 + j by omega]
    rw [← heq, one_sub_C_mul_X_mul_qBinom_series q hm']; exact ih hm'

/-- Formal power-series inverse identity over any field $K$: for $1 \le m$,
$\bigl(\prod_{i=0}^{m-1} (1 - q^i X)\bigr)^{-1} =
\sum_{j=0}^{\infty} \binom{m + j - 1}{j}_q X^j$. -/
theorem inv_qPochhammer_powerSeries_eq {K : Type*} [Field K] (q : K) {m : ℕ} (hm : 1 ≤ m) :
    (∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X))⁻¹ =
      PowerSeries.mk (fun j ↦ qBinom q (m + j - 1) j) := by
  have hconst : PowerSeries.constantCoeff
      (∏ i ∈ Finset.range m, (1 - PowerSeries.C (q ^ i) * PowerSeries.X)) ≠ 0 := by
    rw [map_prod]; simp [PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]
  exact (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr
    (by rw [mul_comm]; exact qPochhammer_powerSeries_mul_eq_one q hm)

private lemma coeff_qBinom_series_succ {q : ℝ} {m n : ℕ} (hm : 1 ≤ m) :
    qBinom q (m + n) n =
      ∑ kl ∈ Finset.antidiagonal n, qBinom q (m + kl.1 - 1) kl.1 * (q ^ m) ^ kl.2 := by
  have h1 : (1 - PowerSeries.C (q ^ m) * PowerSeries.X) *
      PowerSeries.mk (fun k ↦ (q ^ m) ^ k) = (1 : ℝ⟦X⟧) := by
    ext k; cases k with
    | zero =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, pow_zero, PowerSeries.coeff_one,
        ite_eq_left rfl]
    | succ k =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k), pow_succ', sub_self]
  have hmul : PowerSeries.mk (fun j ↦ qBinom q (m + j) j) =
      PowerSeries.mk (fun j ↦ qBinom q (m + j - 1) j) * PowerSeries.mk (fun k ↦ (q ^ m) ^ k) :=
    calc _ = PowerSeries.mk (fun j ↦ qBinom q (m + j) j) * ((1 - PowerSeries.C (q ^ m) *
          PowerSeries.X) * PowerSeries.mk (fun k ↦ (q ^ m) ^ k)) := by rw [h1, mul_one]
      _ = ((1 - PowerSeries.C (q ^ m) * PowerSeries.X) *
            PowerSeries.mk (fun j ↦ qBinom q (m + j) j)) *
          PowerSeries.mk (fun k ↦ (q ^ m) ^ k) := by ring
      _ = _ := by rw [one_sub_C_mul_X_mul_qBinom_series q hm]
  have hc := congr_arg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hc
  simpa only [PowerSeries.coeff_mk] using hc

private lemma inv_qPochhammer_summable_and_tsum {q z : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hz : ∀ i < m, |q ^ i * z| < 1) :
    Summable (fun j : ℕ ↦ ‖(qBinom q (m + j - 1) j : ℝ) * z ^ j‖) ∧
      (∏ i ∈ Finset.range m, (1 - q ^ i * z))⁻¹ =
        ∑' j : ℕ, (qBinom q (m + j - 1) j : ℝ) * z ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    have hz0 : |z| < 1 := by simpa using hz 0 (by omega)
    have hnorm : Summable (fun j : ℕ ↦ ‖z ^ j‖) := by
      simpa only [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg z) hz0
    refine ⟨hnorm.congr fun j ↦ by simp, ?_⟩
    simpa only [zero_add, Finset.range_one, Finset.prod_singleton, pow_zero, one_mul,
      Nat.add_sub_cancel_left, qBinom_self] using (tsum_geometric_of_abs_lt_one hz0).symm
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    obtain ⟨ih_norm, ih_tsum⟩ := ih hk1 fun i hi ↦ hz i (by omega)
    have hqz : |q ^ (k + 1) * z| < 1 := hz (k + 1) (by omega)
    have hgeom_norm : Summable (fun j : ℕ ↦ ‖(q ^ (k + 1) * z) ^ j‖) := by
      simpa only [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg _) hqz
    have hconv_eq : ∀ n : ℕ, (∑ kl ∈ Finset.antidiagonal n,
        (qBinom q (k + 1 + kl.1 - 1) kl.1 * z ^ kl.1) * (q ^ (k + 1) * z) ^ kl.2) =
        qBinom q (k + 1 + 1 + n - 1) n * z ^ n := fun n ↦ by
      rw [show k + 1 + 1 + n - 1 = k + 1 + n by omega, coeff_qBinom_series_succ hk1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
      rw [mul_pow, ← hadd, pow_add]; ring
    refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm ih_norm hgeom_norm).congr
      fun n ↦ by rw [hconv_eq n], ?_⟩
    rw [Finset.prod_range_succ, mul_inv, ih_tsum, (tsum_geometric_of_abs_lt_one hqz).symm,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_norm hgeom_norm]
    exact tsum_congr hconv_eq

/-- Absolute and ordinary summability of the analytic inverse $q$-Pochhammer series over `ℝ`. -/
theorem inv_qPochhammer_summable {q z : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hz : ∀ i < m, |q ^ i * z| < 1) :
    Summable fun j : ℕ ↦ (qBinom q (m + j - 1) j : ℝ) * z ^ j :=
  (inv_qPochhammer_summable_and_tsum hm hz).1.of_norm

/-- Analytic inverse $q$-Pochhammer identity over `ℝ`: for `1 ≤ m` and `∀ i < m, |q ^ i * z| < 1`,
$(\prod_{i=0}^{m-1} (1 - q^i z))^{-1} = \sum_{j=0}^{\infty} \binom{m + j - 1}{j}_q z^j$. -/
theorem inv_qPochhammer_eq_tsum {q z : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hz : ∀ i < m, |q ^ i * z| < 1) :
    (∏ i ∈ Finset.range m, (1 - q ^ i * z))⁻¹ =
      ∑' j : ℕ, (qBinom q (m + j - 1) j : ℝ) * z ^ j :=
  (inv_qPochhammer_summable_and_tsum hm hz).2

end CauchyQBinomialPowerSeries

/-! ### 3. Alternating $q$-Vandermonde identity -/

section AlternatingQVandermonde

open scoped PowerSeries

private lemma rescale_C_eq_C {R : Type*} [CommRing R] (r a : R) :
    PowerSeries.rescale r (PowerSeries.C a) = PowerSeries.C a := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma rescale_qPochhammer {R : Type*} [CommRing R] (q r : R) (m : ℕ) :
    PowerSeries.rescale r
        (∏ j ∈ Finset.range m, (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) =
      ∏ j ∈ Finset.range m, (1 - PowerSeries.C (q ^ j * r) * PowerSeries.X) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [map_sub, map_one, map_mul, rescale_C_eq_C, PowerSeries.rescale_X, ← mul_assoc, ← map_mul]

private theorem sum_qBinom_e11_ring {R : Type*} [CommRing R] (q : R) {r d n : ℕ}
    (hrd : r ≤ d) (hdn : 2 * d ≤ n + 1) :
    ∑ i ∈ Finset.Icc r d,
        (-1 : R) ^ (i - r) * q ^ ((i - r).choose 2) * qBinom q (d - r) (i - r) *
          qBinom q (n - i - r) (d - i) =
      q ^ ((d - r) ^ 2) * qBinom q (n - d - r) (d - r) := by
  rcases eq_or_lt_of_le hrd with rfl | hlt
  · simp
  · set a := d - r; set b := n - d - r
    have ha : 1 ≤ a := by omega
    have hab : a ≤ b + 1 := by omega
    let P : ℕ → R⟦X⟧ := fun m ↦ ∏ s ∈ Finset.range m, (1 - PowerSeries.C (q ^ s) * PowerSeries.X)
    let F : ℕ → R⟦X⟧ := fun m ↦ PowerSeries.mk (fun t ↦ qBinom q (m + t - 1) t)
    have hcoeff_eq : PowerSeries.coeff a (P a * F (b + 1)) = q ^ (a ^ 2) * qBinom q b a := by
      rcases eq_or_lt_of_le hab with hEq | hlt_ab
      · have hmul1 : P a * F (b + 1) = 1 := by
          rw [← hEq]; exact qPochhammer_powerSeries_mul_eq_one q ha
        rw [hmul1, PowerSeries.coeff_one, ite_eq_right (by omega : a ≠ 0),
          qBinom_eq_zero_of_lt q (by omega : b < a), mul_zero]
      · set m := b + 1 - a
        have hm : 1 ≤ m := by omega
        have hsplit : P (b + 1) = P a * PowerSeries.rescale (q ^ a) (P m) := by
          dsimp only [P]
          rw [rescale_qPochhammer, show b + 1 = a + m by omega, Finset.prod_range_add]
          exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [pow_add, mul_comm (q ^ a)])
        have hPm : PowerSeries.rescale (q ^ a) (P m) * PowerSeries.rescale (q ^ a) (F m) = 1 := by
          rw [← map_mul, qPochhammer_powerSeries_mul_eq_one q hm, map_one]
        have hmaster : P a * F (b + 1) = PowerSeries.rescale (q ^ a) (F m) := calc
          _ = (P a * F (b + 1)) * (PowerSeries.rescale (q ^ a) (P m) *
                PowerSeries.rescale (q ^ a) (F m)) := by rw [hPm, mul_one]
          _ = (P (b + 1) * F (b + 1)) * PowerSeries.rescale (q ^ a) (F m) := by rw [hsplit]; ring
          _ = _ := by rw [qPochhammer_powerSeries_mul_eq_one q (Nat.succ_pos b), one_mul]
        have hc := congr_arg (PowerSeries.coeff a) hmaster
        rwa [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, ← pow_mul, ← sq a,
          show m + a - 1 = b by omega] at hc
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff_eq
    have hreidx : (∑ s ∈ Finset.range (a + 1), PowerSeries.coeff s (P a) *
          PowerSeries.coeff (a - s) (F (b + 1))) = ∑ i ∈ Finset.Icc r d,
        (-1 : R) ^ (i - r) * q ^ ((i - r).choose 2) * qBinom q (d - r) (i - r) *
          qBinom q (n - i - r) (d - i) := by
      refine Finset.sum_bij (fun s _ ↦ r + s) ?_ (fun _ _ _ _ h ↦ by omega) ?_ ?_
      · intro s hs; rw [Finset.mem_Icc]
        have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        have hsa : s ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hF : PowerSeries.coeff (a - s) (F (b + 1)) = qBinom q (b + (a - s)) (a - s) := by
          dsimp only [F]; rw [PowerSeries.coeff_mk]; congr 1; omega
        rw [coeff_qPochhammer_powerSeries q a s, hF, show r + s - r = s by omega,
          show d - (r + s) = a - s by omega]
        rcases eq_or_lt_of_le hsa with rfl | hs_lt
        · simp [a]
        · rw [show b + (a - s) = n - (r + s) - r by omega, mul_assoc]
    rwa [← hreidx]

/-- Alternating $q$-Vandermonde identity: for `2 ≤ q`, `r ≤ d`, and `2 * d ≤ n + 1`,
$\sum_{i=r}^d (-1)^{i-r} q^{\binom{i-r}{2}} \binom{d-r}{i-r}_q \binom{n-i-r}{d-i}_q =
q^{(d-r)^2} \binom{n-d-r}{d-r}_q$. -/
theorem sum_qBinom_e11 {q r d n : ℕ} (hq : 2 ≤ q) (hrd : r ≤ d) (hdn : 2 * d ≤ n + 1) :
    ∑ i ∈ Finset.Icc r d,
        (-1 : ℝ) ^ (i - r) * (q : ℝ) ^ ((i - r).choose 2) *
          (qBinom q (d - r) (i - r) : ℝ) * (qBinom q (n - i - r) (d - i) : ℝ) =
      (q : ℝ) ^ ((d - r) ^ 2) * (qBinom q (n - d - r) (d - r) : ℝ) := by
  have _ := hq
  simpa only [qBinom_natCast] using sum_qBinom_e11_ring (q : ℝ) hrd hdn

end AlternatingQVandermonde

/-! ### 4. Eigenvalue comparison chain -/

section EigenvalueComparison

private lemma qEigenMag_step_le {q k n j : ℕ} (hq : 2 ≤ q) (hjk : j < k) (hkn : 2 * k ≤ n) :
    q ^ (k * (k - (j + 1)) + (j + 1).choose 2) * qBinom q (n - k - (j + 1)) (k - (j + 1)) ≤
      q ^ (k * (k - j) + j.choose 2) * qBinom q (n - k - j) (k - j) := by
  have hch : (j + 1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hmul : k * (k - j) = k * (k - (j + 1)) + k := by
    rw [show k - j = (k - (j + 1)) + 1 by omega, mul_add_one]
  have hqb : qBinom q (n - k - (j + 1)) (k - (j + 1)) ≤ qBinom q (n - k - j) (k - j) := by
    rw [show n - k - j = (n - k - (j + 1)) + 1 by omega, show k - j = (k - (j + 1)) + 1 by omega]
    exact qBinom_le_succ_succ q _ _
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hqb

private lemma qEigenMag_le_of_le {q k n d i : ℕ} (hq : 2 ≤ q) (hdi : d ≤ i) (hik : i ≤ k)
    (hkn : 2 * k ≤ n) :
    q ^ (k * (k - i) + i.choose 2) * qBinom q (n - k - i) (k - i) ≤
      q ^ (k * (k - d) + d.choose 2) * qBinom q (n - k - d) (k - d) := by
  suffices h : ∀ m, d + m ≤ k →
      q ^ (k * (k - (d + m)) + (d + m).choose 2) * qBinom q (n - k - (d + m)) (k - (d + m)) ≤
        q ^ (k * (k - d) + d.choose 2) * qBinom q (n - k - d) (k - d) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdi; exact h m hik
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    exact (qEigenMag_step_le hq (j := d + m) (n := n) (by omega) hkn).trans (ih (by omega))

private lemma qBinom_step_real {q a b : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (qBinom q a b : ℝ) * ((q : ℝ) ^ b - 1) =
      (qBinom q (a - 1) (b - 1) : ℝ) * ((q : ℝ) ^ a - 1) := by
  have h := qBinom_succ_succ_mul_pow_sub_one q (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h
  have hnat : ((qBinom q a b * (q ^ b - 1) : ℕ) : ℝ) =
      ((qBinom q (a - 1) (b - 1) * (q ^ a - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.one_le_pow _ q (by omega)] at hnat
  simpa only [qBinom_natCast] using hnat

private lemma qBinom_prod_shift_eq {q : ℕ} (hq : 2 ≤ q) {k n d : ℕ} (hdk : d + 1 ≤ k)
    (hkn : 2 * k + 1 ≤ n) :
    (qBinom q (n - k) k : ℝ) * ∏ j ∈ Finset.range (d + 1), ((q : ℝ) ^ (k - j) - 1) =
      (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) *
        ∏ j ∈ Finset.range (d + 1), ((q : ℝ) ^ (n - k - j) - 1) := by
  induction d with
  | zero =>
    simpa only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.sub_zero] using
      qBinom_step_real hq (by omega) (by omega)
  | succ d ih =>
    rw [Finset.prod_range_succ _ (d + 1), Finset.prod_range_succ _ (d + 1), ← mul_assoc,
      ih (by omega)]
    have hstep := qBinom_step_real (q := q) (a := n - k - d - 1) (b := k - d - 1) hq
      (by omega) (by omega)
    rw [show n - k - d - 1 - 1 = n - k - (d + 1) - 1 by omega,
      show k - d - 1 - 1 = k - (d + 1) - 1 by omega,
      show k - d - 1 = k - (d + 1) by omega, show n - k - d - 1 = n - k - (d + 1) by omega] at hstep
    linear_combination (∏ j ∈ Finset.range (d + 1), ((q : ℝ) ^ (n - k - j) - 1)) * hstep

/-- Eigenvalue comparison chain for `2 ≤ q`, `1 ≤ d`, `d + 1 ≤ i ≤ k`, and `2 * k + 1 ≤ n`. -/
theorem lemma_l200_chain {q d i k n : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdi : d + 1 ≤ i)
    (hik : i ≤ k) (hkn : 2 * k + 1 ≤ n) :
    (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (qBinom q (n - k - i) (k - i) : ℝ) ≤
        (q : ℝ) ^ (((d + 1).choose 2 : ℤ) - (k : ℤ) * (d + 1)) *
          (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) ∧
      (q : ℝ) ^ (((d + 1).choose 2 : ℤ) - (k : ℤ) * (d + 1)) *
          (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) <
        (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) *
          (qBinom q (n - k) k : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hle_real : ((q ^ (k * (k - i) + i.choose 2) * qBinom q (n - k - i) (k - i) : ℕ) : ℝ) ≤
      ((q ^ (k * (k - (d + 1)) + (d + 1).choose 2) *
        qBinom q (n - k - (d + 1)) (k - (d + 1)) : ℕ) : ℝ) := by
    exact_mod_cast qEigenMag_le_of_le hq hdi hik (n := n) (by omega)
  push_cast at hle_real; simp only [qBinom_natCast] at hle_real
  have hz_le : (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (qBinom q (n - k - i) (k - i) : ℝ) ≤
      (q : ℝ) ^ (((d + 1).choose 2 : ℤ) - (k : ℤ) * (d + 1)) *
        (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hle_real (zpow_nonneg hqpos.le (-((k * k : ℕ) : ℤ)))
    have hL : (q : ℝ) ^ (-((k * k : ℕ) : ℤ)) *
        ((q : ℝ) ^ (k * (k - i) + i.choose 2) * (qBinom q (n - k - i) (k - i) : ℝ)) =
        (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (qBinom q (n - k - i) (k - i) : ℝ) := by
      rw [← mul_assoc, ← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne']; congr 2; zify [hik]; ring
    have hR : (q : ℝ) ^ (-((k * k : ℕ) : ℤ)) *
        ((q : ℝ) ^ (k * (k - (d + 1)) + (d + 1).choose 2) *
          (qBinom q (n - k - (d + 1)) (k - (d + 1)) : ℝ)) =
        (q : ℝ) ^ (((d + 1).choose 2 : ℤ) - (k : ℤ) * (d + 1)) *
          (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) := by
      have hk_mul : (k : ℤ) * ((k - (d + 1) : ℕ) : ℤ) = (k : ℤ) * k - (k : ℤ) * (d + 1) := by
        zify [(by omega : d + 1 ≤ k)]; ring
      rw [← mul_assoc, ← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne',
        show n - k - (d + 1) = n - k - d - 1 by omega,
        show qBinom (q : ℝ) (n - k - d - 1) (k - (d + 1)) =
          qBinom (q : ℝ) (n - k - d - 1) (k - d - 1) by rw [show k - (d + 1) = k - d - 1 by omega]]
      congr 2; push_cast; rw [hk_mul]; ring
    rwa [hL, hR] at hmul
  have hshift := qBinom_prod_shift_eq hq (by omega : d + 1 ≤ k) hkn
  have hden_pos : 0 < ∏ j ∈ Finset.range (d + 1), ((q : ℝ) ^ (k - j) - 1) := Finset.prod_pos
    fun j hj ↦ sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega))
  have hden_split := Finset.prod_range_succ (fun j ↦ (q : ℝ) ^ (k - j) - 1) d
  have hnum_split : ∏ j ∈ Finset.range (d + 1), ((q : ℝ) ^ (n - k - j) - 1) =
      ((q : ℝ) ^ (n - k) - 1) * ∏ j ∈ Finset.range d, ((q : ℝ) ^ (n - k - 1 - j) - 1) := by
    rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
      rw [show n - k - (j + 1) = n - k - 1 - j by omega])
  have hden_d_pos : 0 < ∏ j ∈ Finset.range d, ((q : ℝ) ^ (k - j) - 1) := Finset.prod_pos
    fun j hj ↦ sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega))
  have hprod_ge_one : (1 : ℝ) ≤ (∏ j ∈ Finset.range d, ((q : ℝ) ^ (n - k - 1 - j) - 1)) /
      ∏ j ∈ Finset.range d, ((q : ℝ) ^ (k - j) - 1) := by
    rw [le_div_iff₀ hden_d_pos, one_mul]
    refine Finset.prod_le_prod₀
      (fun j hj ↦ (sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega))).le)
      (fun j hj ↦ by have hjd := Finset.mem_range.mp hj
                     linarith [pow_right_mono₀ hq1.le (by omega : k - j ≤ n - k - 1 - j)])
  have hqkd_ne : (q : ℝ) ^ (k - d) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hqnk_ne : (q : ℝ) ^ (n - k) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hfac1 : (q : ℝ) ^ k - (q : ℝ) ^ d = (q : ℝ) ^ d * ((q : ℝ) ^ (k - d) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show d + (k - d) = k by omega]
  have hfac2 : (q : ℝ) ^ n - (q : ℝ) ^ k = (q : ℝ) ^ k * ((q : ℝ) ^ (n - k) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show k + (n - k) = n by omega]
  have hrhs_eq : (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) *
        (qBinom q (n - k) k : ℝ) = (q : ℝ) ^ ((d : ℤ) - (k : ℤ)) *
          ((∏ j ∈ Finset.range d, ((q : ℝ) ^ (n - k - 1 - j) - 1)) /
            ∏ j ∈ Finset.range d, ((q : ℝ) ^ (k - j) - 1)) *
          (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) := by
    have hqbin : (qBinom q (n - k) k : ℝ) = (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) *
        (((q : ℝ) ^ (n - k) - 1) * ∏ j ∈ Finset.range d, ((q : ℝ) ^ (n - k - 1 - j) - 1)) /
        ((∏ j ∈ Finset.range d, ((q : ℝ) ^ (k - j) - 1)) * ((q : ℝ) ^ (k - d) - 1)) := by
      rw [eq_div_iff (by rw [← hden_split]; exact hden_pos.ne'), ← hden_split, ← hnum_split]
      exact hshift
    rw [hqbin, hfac1, hfac2, show (q : ℝ) ^ ((d : ℤ) - (k : ℤ)) = (q : ℝ) ^ d / (q : ℝ) ^ k by
      rw [zpow_sub₀ hqpos.ne', zpow_natCast, zpow_natCast]]
    field_simp [hqpos.ne', hqkd_ne, hqnk_ne, hden_d_pos.ne']
  have hqb_pos : (0 : ℝ) < (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) := by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q (by omega : k - d - 1 ≤ n - k - d - 1)
  have hexp_lt : ((d + 1).choose 2 : ℤ) - (k : ℤ) * (d + 1) < (d : ℤ) - (k : ℤ) := by
    have hch2 : 2 * (d + 1).choose 2 = d * (d + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (d + 1) d,
        Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd]
    have hdiff : (d : ℤ) * (2 * (k : ℤ) - d + 1) > 0 := mul_pos (by omega) (by omega)
    have hch2' : 2 * ((d + 1).choose 2 : ℤ) = (d : ℤ) * (d + 1) := by exact_mod_cast hch2
    linarith
  have hge_mid : (q : ℝ) ^ ((d : ℤ) - (k : ℤ)) * (qBinom q (n - k - d - 1) (k - d - 1) : ℝ) ≤
      (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) := by
    rw [hrhs_eq]
    have h1 := mul_le_mul_of_nonneg_left hprod_ge_one (zpow_nonneg hqpos.le ((d : ℤ) - k))
    rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 hqb_pos.le
  exact ⟨hz_le,
    (mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ hq1 hexp_lt) hqb_pos).trans_le hge_mid⟩

/-- Sharpness witness for `lemma_l200_chain` at `d = 0, i = 1, k = 1, n = 3, q = 2`. -/
theorem lemma_l200_sharpness_d_zero :
    (2 : ℝ) ^ (((0 + 1).choose 2 : ℤ) - (1 : ℤ) * (0 + 1)) *
        (qBinom 2 (3 - 1 - 0 - 1) (1 - 0 - 1) : ℝ) =
      (((2 : ℝ) ^ 1 - (2 : ℝ) ^ 0) / ((2 : ℝ) ^ 3 - (2 : ℝ) ^ 1)) *
        (qBinom 2 (3 - 1) 1 : ℝ) := by
  have h1 : qBinom (2 : ℝ) 1 0 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← qBinom_natCast]; norm_num
  have h2 : qBinom (2 : ℝ) 2 1 = 3 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← qBinom_natCast,
      show qBinom 2 2 1 = 3 by decide]; norm_num
  norm_num [h1, h2]

end EigenvalueComparison

/-! ### 5. Elimination parameters and Appendix inequalities -/

section AppendixInequalities

/-- Spectral-elimination coefficient $a_i(q, n, k, d) = c + \lambda_i$. -/
noncomputable def shanA (q n k d i : ℕ) : ℝ :=
  (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) +
    (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (qBinom q (n - k - i) (k - i) : ℝ)

/-- Definitional unfolding of `shanA`. -/
theorem shanA_def (q n k d i : ℕ) : shanA q n k d i =
    (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) +
      (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        (qBinom q (n - k - i) (k - i) : ℝ) := rfl

/-- Degree-squared elimination coefficient $b_i(q, n, k, d)$ multiplying $\|\vec{h}_i\|^2$. -/
noncomputable def shanB (q n k d i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (q : ℝ) ^ ((k : ℤ) * i + ((d : ℤ) - i) ^ 2 - ((i + 1).choose 2 : ℤ)) *
    (qBinom q (k - i) (d - i) : ℝ) * (qBinom q (n - d - i) (d - i) : ℝ) *
    (qBinom q (n - d - i) (k - d) : ℝ)

/-- Definitional unfolding of `shanB`. -/
theorem shanB_def (q n k d i : ℕ) : shanB q n k d i =
    (-1 : ℝ) ^ i * (q : ℝ) ^ ((k : ℤ) * i + ((d : ℤ) - i) ^ 2 - ((i + 1).choose 2 : ℤ)) *
      (qBinom q (k - i) (d - i) : ℝ) * (qBinom q (n - d - i) (d - i) : ℝ) *
      (qBinom q (n - d - i) (k - d) : ℝ) := rfl

/-- Hoffman-bound family-size multiplier $c(q, n, k, d)$. -/
noncomputable def shanC (q n k d : ℕ) : ℝ :=
  (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ)

/-- Definitional unfolding of `shanC`. -/
theorem shanC_def (q n k d : ℕ) : shanC q n k d =
    (((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) := rfl

/-- Linear family-size coefficient $f(q, n, k, d)$ in the degree-squared quadratic form. -/
noncomputable def shanF (q n k d : ℕ) : ℝ :=
  2 * (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
    (qBinom q (n - d - 1) (k - d - 1) : ℝ)

/-- Definitional unfolding of `shanF`. -/
theorem shanF_def (q n k d : ℕ) : shanF q n k d =
    2 * (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
      (qBinom q (n - d - 1) (k - d - 1) : ℝ) := rfl

/-- Constant term $g(q, n, k, d)$ in the degree-squared quadratic form. -/
noncomputable def shanG (q n k d : ℕ) : ℝ :=
  (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) *
    (qBinom q (n - d - 1) (k - d - 1) : ℝ) ^ 2

/-- Definitional unfolding of `shanG`. -/
theorem shanG_def (q n k d : ℕ) : shanG q n k d =
    (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) *
      (qBinom q (n - d - 1) (k - d - 1) : ℝ) ^ 2 := rfl

/-- $q$-falling factorial $[x]_i := \prod_{j=0}^{i-1} (q^{x - j} - 1)$ in `ℝ`. -/
noncomputable def fallingQ (q x i : ℕ) : ℝ := ∏ j ∈ Finset.range i, ((q : ℝ) ^ (x - j) - 1)

/-- Definitional unfolding of `fallingQ`. -/
theorem fallingQ_def (q x i : ℕ) :
    fallingQ q x i = ∏ j ∈ Finset.range i, ((q : ℝ) ^ (x - j) - 1) := rfl

/-- Ratio sequence $S_i(n) = q^{\binom{i}{2} - k i + k} [k - 1]_{i - 1} / [n - k - 1]_{i - 1}$. -/
noncomputable def seqS (q n k i : ℕ) : ℝ := (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) *
    fallingQ q (k - 1) (i - 1) / fallingQ q (n - k - 1) (i - 1)

/-- Definitional unfolding of `seqS`. -/
theorem seqS_def (q n k i : ℕ) : seqS q n k i = (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) *
    fallingQ q (k - 1) (i - 1) / fallingQ q (n - k - 1) (i - 1) := rfl

/-- Ratio sequence $T_i(n)$ for the degree-squared mode comparison. -/
noncomputable def seqT (q n k d i : ℕ) : ℝ :=
  (q : ℝ) ^ (((k : ℤ) - 2 * d) * ((i : ℤ) - 1) + (i.choose 2 : ℤ)) *
    fallingQ q (d - 1) (i - 1) ^ 2 * fallingQ q (n - k - 1) (i - 1) /
    (fallingQ q (k - 1) (i - 1) * fallingQ q (n - d - 1) (i - 1) ^ 2)

/-- Definitional unfolding of `seqT`. -/
theorem seqT_def (q n k d i : ℕ) : seqT q n k d i =
    (q : ℝ) ^ (((k : ℤ) - 2 * d) * ((i : ℤ) - 1) + (i.choose 2 : ℤ)) *
      fallingQ q (d - 1) (i - 1) ^ 2 * fallingQ q (n - k - 1) (i - 1) /
      (fallingQ q (k - 1) (i - 1) * fallingQ q (n - d - 1) (i - 1) ^ 2) := rfl

private lemma fallingQ_zero (q x : ℕ) : fallingQ q x 0 = 1 := by simp [fallingQ_def]

private lemma fallingQ_succ (q x i : ℕ) :
    fallingQ q x (i + 1) = fallingQ q x i * ((q : ℝ) ^ (x - i) - 1) := by
  rw [fallingQ_def, fallingQ_def, Finset.prod_range_succ]

private lemma fallingQ_succ' (q x i : ℕ) (_hx : 1 ≤ x) :
    fallingQ q x (i + 1) = ((q : ℝ) ^ x - 1) * fallingQ q (x - 1) i := by
  rw [fallingQ_def, fallingQ_def, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by rw [show x - (j + 1) = x - 1 - j by omega])

private lemma fallingQ_pos {q x i : ℕ} (hq : 2 ≤ q) (hix : i ≤ x) : 0 < fallingQ q x i := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [fallingQ_def]
  exact Finset.prod_pos fun j hj ↦
    sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega))

private lemma fallingQ_strictMono_left {q i x y : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hix : i ≤ x)
    (hxy : x < y) : fallingQ q x i < fallingQ q y i := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [fallingQ_def, fallingQ_def]
  refine Finset.prod_lt_prod_of_nonempty₀
    (fun j hj ↦ sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega)))
    (fun j hj ↦ sub_lt_sub_right
      (pow_lt_pow_right₀ hq1 (by have := Finset.mem_range.mp hj; omega)) 1)
    (Finset.nonempty_range_iff.mpr (by omega))

private lemma pow_mul_fallingQ_lt {q i x y : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hix : i ≤ x)
    (hxy : x < y) : (q : ℝ) ^ ((y - x) * i) * fallingQ q x i < fallingQ q y i := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  rw [fallingQ_def, fallingQ_def, show (q : ℝ) ^ ((y - x) * i) = ∏ _j ∈ Finset.range i,
      (q : ℝ) ^ (y - x) by rw [Finset.prod_const, Finset.card_range, ← pow_mul],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_lt_prod_of_nonempty₀
    (fun j hj ↦ mul_pos (pow_pos hqpos _)
      (sub_pos.mpr (one_lt_pow₀ hq1 (by have := Finset.mem_range.mp hj; omega))))
    (fun j hj ↦ by
      have hji := Finset.mem_range.mp hj
      rw [mul_sub, mul_one, ← pow_add, show y - x + (x - j) = y - j by omega]
      exact sub_lt_sub_left (one_lt_pow₀ hq1 (by omega)) _)
    (Finset.nonempty_range_iff.mpr (by omega))

private lemma qBinom_mul_fallingQ_eq {q m r i : ℕ} (hq : 2 ≤ q) (hrm : r ≤ m) (hir : i ≤ r) :
    (qBinom q m r : ℝ) * fallingQ q r i = (qBinom q (m - i) (r - i) : ℝ) * fallingQ q m i := by
  induction i with
  | zero => simp [fallingQ_zero]
  | succ i ih =>
    rw [fallingQ_succ, fallingQ_succ, ← mul_assoc, ih (Nat.le_of_succ_le hir)]
    have hstep := qBinom_step_real (q := q) (a := m - i) (b := r - i) hq (by omega) (by omega)
    rw [show m - i - 1 = m - (i + 1) by omega, show r - i - 1 = r - (i + 1) by omega] at hstep
    linear_combination fallingQ q m i * hstep

private lemma qBinom_mul_fallingQ_sub_eq {q m s i : ℕ} (hq : 2 ≤ q) (hsm : s ≤ m)
    (hims : i ≤ m - s) :
    (qBinom q m s : ℝ) * fallingQ q (m - s) i = (qBinom q (m - i) s : ℝ) * fallingQ q m i := by
  have h1 := qBinom_mul_fallingQ_eq (q := q) (m := m) (r := m - s) (i := i) hq
    (Nat.sub_le m s) hims
  rw [← qBinom_natCast (R := ℝ) q m (m - s), qBinom_symm q hsm, qBinom_natCast,
    ← qBinom_natCast (R := ℝ) q (m - i) (m - s - i), show m - s - i = (m - i) - s by omega,
    qBinom_symm q (by omega : s ≤ m - i), qBinom_natCast] at h1
  exact h1

private lemma qBinom_pred_eq_mul_div {q m r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrm : r ≤ m) :
    (qBinom q (m - 1) (r - 1) : ℝ) =
      (qBinom q m r : ℝ) * (((q : ℝ) ^ r - 1) / ((q : ℝ) ^ m - 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h := qBinom_mul_fallingQ_eq hq hrm hr
  simp only [fallingQ_def, Finset.range_one, Finset.prod_singleton, Nat.sub_zero] at h
  rw [mul_div_assoc', eq_div_iff (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne']; exact h.symm

private lemma qBinom_pred_sub_eq_mul_div {q m s : ℕ} (hq : 2 ≤ q) (hsm : s < m) :
    (qBinom q (m - 1) s : ℝ) =
      (qBinom q m s : ℝ) * (((q : ℝ) ^ (m - s) - 1) / ((q : ℝ) ^ m - 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h := qBinom_mul_fallingQ_sub_eq hq hsm.le (by omega : 1 ≤ m - s)
  simp only [fallingQ_def, Finset.range_one, Finset.prod_singleton, Nat.sub_zero] at h
  rw [mul_div_assoc', eq_div_iff (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne']; exact h.symm

private lemma qBinom_succ_bottom_eq_mul_div {q m s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hsm : s ≤ m) :
    (qBinom q m s : ℝ) =
      (qBinom q m (s - 1) : ℝ) * (((q : ℝ) ^ (m - s + 1) - 1) / ((q : ℝ) ^ s - 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have h := qBinom_mul_pow_sub_one q m (s - 1)
  rw [show s - 1 + 1 = s by omega, show m - (s - 1) = m - s + 1 by omega] at h
  have hnat : ((qBinom q m s * (q ^ s - 1) : ℕ) : ℝ) =
      ((qBinom q m (s - 1) * (q ^ (m - s + 1) - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.one_le_pow _ q (by omega)] at hnat; simp only [qBinom_natCast] at hnat
  rw [mul_div_assoc', eq_div_iff (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne']; exact hnat

private lemma shanA_zero_eq {q n k d : ℕ} (hq : 2 ≤ q) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanA q n k d 0 = (((q : ℝ) ^ n - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) *
      (qBinom q (n - k) k : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hden := (sub_pos.mpr (pow_lt_pow_right₀ hq1 (by omega : k < n))).ne'
  have hc0 : Nat.choose 0 2 = 0 := rfl
  rw [shanA_def]
  simp only [pow_zero, hc0, Nat.cast_zero, mul_zero, sub_zero, zpow_zero, one_mul, Nat.sub_zero]
  field_simp [hden]; ring

private lemma shanA_one_eq {q n k d : ℕ} (hq : 2 ≤ q) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanA q n k d 1 =
      ((1 - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hstep := qBinom_pred_eq_mul_div (q := q) (m := n - k) (r := k) hq (by omega) (by omega)
  have hfac : (q : ℝ) ^ n - (q : ℝ) ^ k = (q : ℝ) ^ k * ((q : ℝ) ^ (n - k) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show k + (n - k) = n by omega]
  have hc1 : Nat.choose 1 2 = 0 := rfl
  rw [shanA_def]
  simp only [pow_one, hc1, Nat.cast_zero, Nat.cast_one, mul_one, zero_sub, zpow_neg, zpow_natCast]
  rw [hstep, hfac]
  field_simp [hqpos.ne', (sub_pos.mpr (one_lt_pow₀ hq1 (by omega : n - k ≠ 0))).ne']; ring

/-- Sign lemma: for `2 ≤ q`, `1 ≤ d < k`, and `2 * k ≤ n`, `shanA q n k d 1 < 0`. -/
theorem shanA_one_neg {q n k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanA q n k d 1 < 0 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [shanA_one_eq hq hdk hkn]
  have hqb : (0 : ℝ) < (qBinom q (n - k) k : ℝ) := by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q (by omega : k ≤ n - k)
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr (one_lt_pow₀ hq1 (by omega)))
    (sub_pos.mpr (pow_lt_pow_right₀ hq1 (by omega)))) hqb

private lemma shanB_zero_eq (q n k d : ℕ) :
    shanB q n k d 0 = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
      (qBinom q (n - d) (k - d) : ℝ) := by
  have hc1 : Nat.choose 1 2 = 0 := rfl
  rw [shanB_def]
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, zero_add, hc1, Nat.sub_zero]
  rw [show ((d : ℤ) ^ 2 : ℤ) = ((d ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

private lemma shanB_one_eq {q n k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    shanB q n k d 1 = -((q : ℝ) ^ (k + (d - 1) ^ 2 - 1) * (qBinom q (k - 1) (d - 1) : ℝ) *
      (qBinom q (n - d - 1) (d - 1) : ℝ) * (qBinom q (n - d - 1) (k - d) : ℝ)) := by
  have hc2 : Nat.choose 2 2 = 1 := rfl
  have hexp : (k : ℤ) * 1 + ((d : ℤ) - 1) ^ 2 - (Nat.choose 2 2 : ℤ) =
      ((k + (d - 1) ^ 2 - 1 : ℕ) : ℤ) := by
    rw [hc2]; zify [hd, (by omega : 1 ≤ k + (d - 1) ^ 2)]; ring
  rw [shanB_def]; simp only [pow_one, Nat.cast_one]; rw [hexp, zpow_natCast]; ring

/-- Sign lemma: for `2 ≤ q`, `1 ≤ d < k`, and `2 * k ≤ n`, `shanB q n k d 1 < 0`. -/
theorem shanB_one_neg {q n k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanB q n k d 1 < 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqb : ∀ a b, b ≤ a → (0 : ℝ) < (qBinom q a b : ℝ) := fun a b hab ↦ by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q hab
  rw [shanB_one_eq hd (by omega)]
  linarith [mul_pos (mul_pos (mul_pos (pow_pos hqpos (k + (d - 1) ^ 2 - 1))
    (hqb _ _ (by omega : d - 1 ≤ k - 1))) (hqb _ _ (by omega : d - 1 ≤ n - d - 1)))
    (hqb _ _ (by omega : k - d ≤ n - d - 1))]

private lemma c_elim_pow_id {q n k d : ℕ} (_hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k)
    (hkn : 2 * k ≤ n) :
    (q : ℝ) ^ (k + (d - 1) ^ 2 - 1) * (q : ℝ) ^ d = (q : ℝ) ^ (d ^ 2) * (q : ℝ) ^ (k - d) ∧
    (q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1) =
      (q : ℝ) ^ n - (q : ℝ) ^ k - (q : ℝ) ^ (n - d) + (q : ℝ) ^ (k - d) := by
  refine ⟨?_, ?_⟩
  · rw [← pow_add, ← pow_add]; congr 1
    zify [hdk.le, hd, (by omega : 1 ≤ k + (d - 1) ^ 2)]; ring
  · have h1 : (q : ℝ) ^ (k - d) * (q : ℝ) ^ d = (q : ℝ) ^ k := by
      rw [← pow_add, show k - d + d = k by omega]
    have h2 : (q : ℝ) ^ k * (q : ℝ) ^ (n - k) = (q : ℝ) ^ n := by
      rw [← pow_add, show k + (n - k) = n by omega]
    have h3 : (q : ℝ) ^ (k - d) * (q : ℝ) ^ (n - k) = (q : ℝ) ^ (n - d) := by
      rw [← pow_add, show k - d + (n - k) = n - d by omega]
    calc _ = ((q : ℝ) ^ k - (q : ℝ) ^ (k - d)) * ((q : ℝ) ^ (n - k) - 1) := by rw [← h1]; ring
      _ = _ := by rw [← h2, ← h3]; ring

private lemma shan_c_ne {q n k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k ≤ n) :
    (1 : ℝ) < (q : ℝ) ∧ (q : ℝ) ^ d - 1 ≠ 0 ∧ (q : ℝ) ^ k - 1 ≠ 0 ∧
      (q : ℝ) ^ (n - d) - 1 ≠ 0 ∧ (q : ℝ) ^ n - (q : ℝ) ^ k ≠ 0 ∧
      (qBinom q (n - k) k : ℝ) ≠ 0 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  refine ⟨hq1, (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne',
    (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne',
    (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne',
    (sub_pos.mpr (pow_lt_pow_right₀ hq1 (by omega))).ne', ?_⟩
  rw [← qBinom_natCast]; exact (Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))).ne'

/-- Spectral elimination identity for $b_0 - a_0 b_1 / a_1$ when `2 ≤ q`, `1 ≤ d < k`, and
`2 * k ≤ n`. -/
theorem lemma_c1_elim {q n k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1 =
      (q : ℝ) ^ (d ^ 2) * (((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1)) /
        (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
        (qBinom q k d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) * (qBinom q (n - d) d : ℝ) := by
  obtain ⟨_, hqd_ne, hqk_ne, hqnd_ne, hqnk_ne, hqb_nk_ne⟩ := shan_c_ne hq hd hdk hkn
  have ha_div : shanA q n k d 0 / shanA q n k d 1 =
      -(((q : ℝ) ^ n - (q : ℝ) ^ d) / ((q : ℝ) ^ d - 1)) := by
    rw [shanA_zero_eq hq hdk hkn, shanA_one_eq hq hdk hkn,
      show (1 : ℝ) - (q : ℝ) ^ d = -((q : ℝ) ^ d - 1) by ring]
    field_simp [hqnk_ne, hqb_nk_ne, hqd_ne]
  have hb1_rel : shanB q n k d 1 = -((q : ℝ) ^ (k + (d - 1) ^ 2 - 1) *
      (((q : ℝ) ^ d - 1) / ((q : ℝ) ^ k - 1)) * (((q : ℝ) ^ d - 1) / ((q : ℝ) ^ (n - d) - 1)) *
      (((q : ℝ) ^ (n - k) - 1) / ((q : ℝ) ^ (n - d) - 1)) *
      ((qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) * (qBinom q (n - d) (k - d) : ℝ))) := by
    rw [shanB_one_eq hd (by omega), qBinom_pred_eq_mul_div hq hd hdk.le,
      qBinom_pred_eq_mul_div hq hd (by omega),
      qBinom_pred_sub_eq_mul_div hq (by omega : k - d < n - d),
      show n - d - (k - d) = n - k by omega]; ring
  obtain ⟨hpow_b, hpow_n1⟩ := c_elim_pow_id hq hd hdk hkn
  have hpow_nd : (q : ℝ) ^ n - (q : ℝ) ^ d = (q : ℝ) ^ d * ((q : ℝ) ^ (n - d) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show d + (n - d) = n by omega]
  have hpow_n3 : (q : ℝ) ^ (k - d) * (q : ℝ) ^ n = (q : ℝ) ^ k * (q : ℝ) ^ (n - d) := by
    rw [← pow_add, ← pow_add, show k - d + n = k + (n - d) by omega]
  have hsub_term : shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1 =
      (q : ℝ) ^ (d ^ 2) * ((q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
        (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
        (qBinom q k d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) * (qBinom q (n - d) d : ℝ) := by
    rw [mul_div_right_comm, ha_div, hb1_rel, hpow_nd]
    calc
      _ = ((q : ℝ) ^ (k + (d - 1) ^ 2 - 1) * (q : ℝ) ^ d) *
          (((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
          (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
          (qBinom q k d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) *
          (qBinom q (n - d) d : ℝ) := by field_simp [hqd_ne, hqk_ne, hqnd_ne]
      _ = _ := by rw [hpow_b]; ring
  have hnum_eq : ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) -
      (q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1) =
      ((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1) := by rw [hpow_n1]; linear_combination -hpow_n3
  rw [shanB_zero_eq, hsub_term]
  calc
    _ = (q : ℝ) ^ (d ^ 2) * (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) -
          (q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
          (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
          (qBinom q k d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) *
          (qBinom q (n - d) d : ℝ) := by field_simp [hqk_ne, hqnd_ne]
    _ = _ := by rw [hnum_eq]

/-- Spectral elimination identity for $f - c b_1 / a_1$ when `2 ≤ q`, `1 ≤ d < k`, and
`2 * k ≤ n`. -/
theorem lemma_c2_elim {q n k d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k ≤ n) :
    shanF q n k d - shanC q n k d * shanB q n k d 1 / shanA q n k d 1 =
      (q : ℝ) ^ (d ^ 2) * (2 * (q : ℝ) ^ (k + n - d) - (q : ℝ) ^ n - (q : ℝ) ^ (n - d) -
          (q : ℝ) ^ k - (q : ℝ) ^ (k - d) + 2) /
        (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
        (qBinom q k d : ℝ) * (qBinom q (n - d - 1) (k - d - 1) : ℝ) * (qBinom q (n - d) d : ℝ) := by
  obtain ⟨hq1, hqd_ne, hqk_ne, hqnd_ne, hqnk_ne, hqb_nk_ne⟩ := shan_c_ne hq hd hdk hkn
  have hqkd_ne : (q : ℝ) ^ (k - d) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hc_div : shanC q n k d / shanA q n k d 1 =
      -(((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ d - 1)) := by
    rw [shanC_def, shanA_one_eq hq hdk hkn,
      show (1 : ℝ) - (q : ℝ) ^ d = -((q : ℝ) ^ d - 1) by ring]
    field_simp [hqnk_ne, hqb_nk_ne, hqd_ne]
  have hb1_rel : shanB q n k d 1 = -((q : ℝ) ^ (k + (d - 1) ^ 2 - 1) *
      (((q : ℝ) ^ d - 1) / ((q : ℝ) ^ k - 1)) * (((q : ℝ) ^ d - 1) / ((q : ℝ) ^ (n - d) - 1)) *
      (((q : ℝ) ^ (n - k) - 1) / ((q : ℝ) ^ (k - d) - 1)) *
      ((qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
        (qBinom q (n - d - 1) (k - d - 1) : ℝ))) := by
    rw [shanB_one_eq hd (by omega), qBinom_pred_eq_mul_div hq hd hdk.le,
      qBinom_pred_eq_mul_div hq hd (by omega),
      qBinom_succ_bottom_eq_mul_div hq (by omega : 1 ≤ k - d) (by omega : k - d ≤ n - d - 1),
      show n - d - 1 - (k - d) + 1 = n - k by omega]; ring
  obtain ⟨hpow_b, hpow_n1⟩ := c_elim_pow_id hq hd hdk hkn
  have hpow_kd : (q : ℝ) ^ k - (q : ℝ) ^ d = (q : ℝ) ^ d * ((q : ℝ) ^ (k - d) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, show d + (k - d) = k by omega]
  have hpow_n2 : (q : ℝ) ^ k * (q : ℝ) ^ (n - d) = (q : ℝ) ^ (k + n - d) := by
    rw [← pow_add, show k + (n - d) = k + n - d by omega]
  have hsub_term : shanC q n k d * shanB q n k d 1 / shanA q n k d 1 =
      (q : ℝ) ^ (d ^ 2) * ((q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
        (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
        (qBinom q k d : ℝ) * (qBinom q (n - d - 1) (k - d - 1) : ℝ) *
        (qBinom q (n - d) d : ℝ) := by
    rw [mul_div_right_comm, hc_div, hb1_rel, hpow_kd]
    calc _ = ((q : ℝ) ^ (k + (d - 1) ^ 2 - 1) * (q : ℝ) ^ d) *
          (((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
          (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
          (qBinom q k d : ℝ) * (qBinom q (n - d - 1) (k - d - 1) : ℝ) *
          (qBinom q (n - d) d : ℝ) := by field_simp [hqd_ne, hqk_ne, hqnd_ne, hqkd_ne]
      _ = _ := by rw [hpow_b]; ring
  have hnum_eq : 2 * ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) -
      (q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1) =
      2 * (q : ℝ) ^ (k + n - d) - (q : ℝ) ^ n - (q : ℝ) ^ (n - d) - (q : ℝ) ^ k -
        (q : ℝ) ^ (k - d) + 2 := by rw [hpow_n1]; linear_combination 2 * hpow_n2
  rw [shanF_def, hsub_term]
  calc _ = (q : ℝ) ^ (d ^ 2) * (2 * ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) -
          (q : ℝ) ^ (k - d) * ((q : ℝ) ^ d - 1) * ((q : ℝ) ^ (n - k) - 1)) /
          (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) *
          (qBinom q k d : ℝ) * (qBinom q (n - d - 1) (k - d - 1) : ℝ) *
          (qBinom q (n - d) d : ℝ) := by field_simp [hqk_ne, hqnd_ne]
    _ = _ := by rw [hnum_eq]

private noncomputable def seqRatio (q n r i : ℕ) : ℝ :=
  (q : ℝ) ^ ((i.choose 2 : ℤ) - (r : ℤ) * i + r) *
    fallingQ q (r - 1) (i - 1) / fallingQ q (n - r - 1) (i - 1)

private lemma seqRatio_eq_seqS (q n k i : ℕ) : seqRatio q n k i = seqS q n k i := rfl

private lemma seqRatio_pos {q n r i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hir : i ≤ r)
    (hrn : 2 * r < n + 1) : 0 < seqRatio q n r i := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [seqRatio]
  exact div_pos (mul_pos (zpow_pos hqpos _) (fallingQ_pos hq (by omega : i - 1 ≤ r - 1)))
    (fallingQ_pos hq (by omega : i - 1 ≤ n - r - 1))

private lemma seqT_eq_sq_div {q n k d i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hid : i ≤ d)
    (hdk : d < k) (hkn : 2 * k ≤ n) :
    seqT q n k d i = seqRatio q n d i ^ 2 / seqRatio q n k i := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfk : fallingQ q (k - 1) (i - 1) ≠ 0 := (fallingQ_pos hq (by omega)).ne'
  have hfnk : fallingQ q (n - k - 1) (i - 1) ≠ 0 := (fallingQ_pos hq (by omega)).ne'
  have hfnd : fallingQ q (n - d - 1) (i - 1) ≠ 0 := (fallingQ_pos hq (by omega)).ne'
  have hzpow : (q : ℝ) ^ (((k : ℤ) - 2 * d) * ((i : ℤ) - 1) + (i.choose 2 : ℤ)) *
      (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) =
      ((q : ℝ) ^ ((i.choose 2 : ℤ) - (d : ℤ) * i + d)) ^ 2 := by
    rw [← zpow_add₀ hqpos.ne', ← zpow_ofNat, ← zpow_mul]; congr 1; ring
  rw [seqT_def, seqRatio, seqRatio]; field_simp [hfk, hfnk, hfnd]
  linear_combination fallingQ q (d - 1) (i - 1) ^ 2 * hzpow

private lemma seqRatio_step_eq {q n r j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjr : j < r)
    (hrn : 2 * r < n + 1) : seqRatio q n r (j + 1) =
      ((1 - (q : ℝ) ^ ((j : ℤ) - r)) / ((q : ℝ) ^ (n - r - j) - 1)) * seqRatio q n r j := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hj' : j - 1 + 1 = j := by omega
  have hch : (j + 1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hz1 : (q : ℝ) ^ (((j + 1).choose 2 : ℤ) - (r : ℤ) * (j + 1 : ℕ) + r) =
      (q : ℝ) ^ ((j : ℤ) - r) * (q : ℝ) ^ ((j.choose 2 : ℤ) - (r : ℤ) * j + r) := by
    rw [← zpow_add₀ hqpos.ne', hch]; congr 1; push_cast; ring
  have hz2 : (q : ℝ) ^ ((j : ℤ) - r) * ((q : ℝ) ^ (r - j) - 1) = 1 - (q : ℝ) ^ ((j : ℤ) - r) := by
    rw [mul_sub, mul_one, ← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne',
      Nat.cast_sub (by omega : j ≤ r), show (j : ℤ) - r + ((r : ℤ) - j) = 0 by ring, zpow_zero]
  rw [seqRatio, seqRatio, Nat.add_sub_cancel]
  conv_lhs =>
    rw [show j = (j - 1) + 1 by omega, fallingQ_succ q (r - 1) (j - 1),
      fallingQ_succ q (n - r - 1) (j - 1), show r - 1 - (j - 1) = r - j by omega,
      show n - r - 1 - (j - 1) = n - r - j by omega, hj']
  rw [hz1, div_mul_div_comm]
  calc _ = ((q : ℝ) ^ ((j.choose 2 : ℤ) - (r : ℤ) * j + r) * fallingQ q (r - 1) (j - 1) *
          ((q : ℝ) ^ ((j : ℤ) - r) * ((q : ℝ) ^ (r - j) - 1))) /
          (fallingQ q (n - r - 1) (j - 1) * ((q : ℝ) ^ (n - r - j) - 1)) := by ring
    _ = ((q : ℝ) ^ ((j.choose 2 : ℤ) - (r : ℤ) * j + r) * fallingQ q (r - 1) (j - 1) *
          (1 - (q : ℝ) ^ ((j : ℤ) - r))) /
          (fallingQ q (n - r - 1) (j - 1) * ((q : ℝ) ^ (n - r - j) - 1)) := by rw [hz2]
    _ = _ := by ring

private lemma seqRatio_diff_eq {q n r j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjr : j < r)
    (hrn : 2 * r < n + 1) : seqRatio q n r j - seqRatio q n r (j + 1) =
      ((q : ℝ) ^ ((j.choose 2 : ℤ) - (r : ℤ) * j + r) * fallingQ q (r - 1) (j - 1) *
        ((q : ℝ) ^ (n - r - j) + (q : ℝ) ^ ((j : ℤ) - r) - 2)) / fallingQ q (n - r - 1) j := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hfnrj_ne : fallingQ q (n - r - 1) (j - 1) ≠ 0 := (fallingQ_pos hq (by omega)).ne'
  have hden_pos : 0 < (q : ℝ) ^ (n - r - j) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hfnr_split : fallingQ q (n - r - 1) j =
      fallingQ q (n - r - 1) (j - 1) * ((q : ℝ) ^ (n - r - j) - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [fallingQ_succ, show n - r - 1 - (j - 1) = n - r - j by omega]
  rw [seqRatio_step_eq hq hj hjr hrn, seqRatio, hfnr_split]
  field_simp [hfnrj_ne, hden_pos.ne']; ring

private lemma seqS_succ_lt {q n k d j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjd : j < d) (hdk : d < k)
    (hkn : 2 * k ≤ n) : seqRatio q n k (j + 1) < seqRatio q n k j := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hSj : 0 < seqRatio q n k j := seqRatio_pos hq hj (by omega) (by omega)
  have hden_pos : 0 < (q : ℝ) ^ (n - k - j) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hpow2 : (4 : ℝ) ≤ (q : ℝ) ^ (n - k - j) := by
    have : (2 : ℝ) ^ 2 ≤ (q : ℝ) ^ (n - k - j) :=
      le_trans (pow_right_mono₀ (by norm_num) (by omega : 2 ≤ n - k - j))
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _)
    linarith
  rw [seqRatio_step_eq (n := n) (r := k) hq hj (by omega) (by omega)]
  exact mul_lt_of_lt_one_left hSj
    ((div_lt_one hden_pos).mpr (by linarith [zpow_pos hqpos ((j : ℤ) - k)]))

private lemma seqBeta_div_seqS_succ_lt {q n k d j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjd : j < d)
    (hdk : d < k) (hkn : 2 * k ≤ n) :
    seqRatio q n d (j + 1) / seqRatio q n k (j + 1) < seqRatio q n d j / seqRatio q n k j := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hratio_pos := div_pos (seqRatio_pos (n := n) (r := d) hq hj hjd.le (by omega))
    (seqRatio_pos (n := n) (r := k) hq hj (by omega) (by omega))
  have hden_k_pos : 0 < 1 - (q : ℝ) ^ ((j : ℤ) - k) :=
    sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega))
  have hden_nd_pos : 0 < (q : ℝ) ^ (n - d - j) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hnum2_pos : 0 < (q : ℝ) ^ (n - k - j) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hfrac1 : (1 - (q : ℝ) ^ ((j : ℤ) - d)) / (1 - (q : ℝ) ^ ((j : ℤ) - k)) < 1 :=
    (div_lt_one hden_k_pos).mpr
      (by linarith [zpow_lt_zpow_right₀ hq1 (by omega : (j : ℤ) - k < (j : ℤ) - d)])
  have hfrac2 : ((q : ℝ) ^ (n - k - j) - 1) / ((q : ℝ) ^ (n - d - j) - 1) ≤ 1 :=
    ((div_lt_one hden_nd_pos).mpr (sub_lt_sub_right (pow_lt_pow_right₀ hq1 (by omega)) 1)).le
  have ha0 : 0 ≤ (1 - (q : ℝ) ^ ((j : ℤ) - d)) / (1 - (q : ℝ) ^ ((j : ℤ) - k)) :=
    div_nonneg (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega))).le hden_k_pos.le
  rw [seqRatio_step_eq hq hj hjd (by omega), seqRatio_step_eq hq hj (by omega) (by omega),
    show ((1 - (q : ℝ) ^ ((j : ℤ) - d)) / ((q : ℝ) ^ (n - d - j) - 1) * seqRatio q n d j) /
        ((1 - (q : ℝ) ^ ((j : ℤ) - k)) / ((q : ℝ) ^ (n - k - j) - 1) * seqRatio q n k j) =
      (((1 - (q : ℝ) ^ ((j : ℤ) - d)) / (1 - (q : ℝ) ^ ((j : ℤ) - k))) *
        (((q : ℝ) ^ (n - k - j) - 1) / ((q : ℝ) ^ (n - d - j) - 1))) *
        (seqRatio q n d j / seqRatio q n k j) by
      field_simp [hden_k_pos.ne', hden_nd_pos.ne', hnum2_pos.ne']]
  exact mul_lt_of_lt_one_left hratio_pos ((mul_le_of_le_one_right ha0 hfrac2).trans_lt hfrac1)

private lemma seqS_sub_seqBeta_pos {q n k d i : ℕ} (hq : 2 ≤ q) (hi : 2 ≤ i) (hid : i ≤ d)
    (hdk : d < k) (hkn : 2 * k ≤ n) : seqRatio q n d i < seqRatio q n k i := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have h1 : (q : ℝ) ^ ((k - d) * (i - 1)) * fallingQ q (d - 1) (i - 1) <
      fallingQ q (k - 1) (i - 1) := by
    have h := pow_mul_fallingQ_lt hq (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ d - 1)
      (by omega : d - 1 < k - 1)
    rwa [show k - 1 - (d - 1) = k - d by omega] at h
  have h2 := fallingQ_strictMono_left hq (by omega : 1 ≤ i - 1) (by omega : i - 1 ≤ n - k - 1)
    (by omega : n - k - 1 < n - d - 1)
  have hnum_lt : (q : ℝ) ^ ((i.choose 2 : ℤ) - (d : ℤ) * i + d) * fallingQ q (d - 1) (i - 1) <
      (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) * fallingQ q (k - 1) (i - 1) := by
    rw [show (q : ℝ) ^ ((i.choose 2 : ℤ) - (d : ℤ) * i + d) =
        (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) * (q : ℝ) ^ ((k - d) * (i - 1)) by
      rw [← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne']
      congr 1; rw [Nat.cast_mul, Nat.cast_sub hdk.le, Nat.cast_sub (by omega : 1 ≤ i)]; ring,
      mul_assoc]
    exact mul_lt_mul_of_pos_left h1 (zpow_pos hqpos _)
  rw [seqRatio, seqRatio]
  exact (div_lt_div_of_pos_right hnum_lt (fallingQ_pos hq (by omega))).trans
    (div_lt_div_of_pos_left (mul_pos (zpow_pos hqpos _) (fallingQ_pos hq (by omega)))
      (fallingQ_pos hq (by omega)) h2)

private lemma seqS_sub_seqBeta_succ_lt {q n k d j : ℕ} (hq : 2 ≤ q) (hj : 3 ≤ j) (hjd : j < d)
    (hdk : d < k) (hkn : 2 * k ≤ n) :
    seqRatio q n k (j + 1) - seqRatio q n d (j + 1) < seqRatio q n k j - seqRatio q n d j := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hk_num : (q : ℝ) ^ ((j.choose 2 : ℤ) - (d : ℤ) * j + d) * fallingQ q (d - 1) (j - 1) <
      (q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * fallingQ q (k - 1) (j - 1) := by
    have h1 := pow_mul_fallingQ_lt hq (by omega : 1 ≤ j - 1) (by omega : j - 1 ≤ d - 1)
      (by omega : d - 1 < k - 1)
    rw [show k - 1 - (d - 1) = k - d by omega] at h1
    rw [show (q : ℝ) ^ ((j.choose 2 : ℤ) - (d : ℤ) * j + d) =
        (q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * (q : ℝ) ^ ((k - d) * (j - 1)) by
      rw [← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne']
      congr 1; rw [Nat.cast_mul, Nat.cast_sub hdk.le, Nat.cast_sub (by omega : 1 ≤ j)]; ring,
      mul_assoc]
    exact mul_lt_mul_of_pos_left h1 (zpow_pos hqpos _)
  have hnd_lt : (q : ℝ) ^ ((k - d) * j) * fallingQ q (n - k - 1) j < fallingQ q (n - d - 1) j := by
    have h := pow_mul_fallingQ_lt hq (by omega : 1 ≤ j) (by omega : j ≤ n - k - 1)
      (by omega : n - k - 1 < n - d - 1)
    rwa [show n - d - 1 - (n - k - 1) = k - d by omega] at h
  have hfactor_lt : (q : ℝ) ^ (n - d - j) + (q : ℝ) ^ ((j : ℤ) - d) - 2 <
      ((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2) * (q : ℝ) ^ ((k - d) * j) := by
    set A : ℝ := (q : ℝ) ^ (n - k - j); set B : ℝ := (q : ℝ) ^ (k - d)
    set C : ℝ := (q : ℝ) ^ ((k - d) * (j - 1))
    have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hkd1 : 1 ≤ k - d := by omega
    have hj1 : 2 ≤ j - 1 := by omega
    have hA4 : 4 ≤ A := le_trans (by norm_num) (le_trans (pow_right_mono₀ (by norm_num)
      (by omega : 2 ≤ n - k - j)) (pow_le_pow_left₀ (by norm_num) hq_ge _))
    have hB2 : 2 ≤ B := le_trans (by norm_num) (le_trans (pow_right_mono₀ (by norm_num) hkd1)
      (pow_le_pow_left₀ (by norm_num) hq_ge _))
    have hC4 : 4 ≤ C := le_trans (by norm_num) (le_trans (pow_right_mono₀ (by norm_num)
      (by nlinarith : 2 ≤ (k - d) * (j - 1))) (pow_le_pow_left₀ (by norm_num) hq_ge _))
    have hBC : B * C = (q : ℝ) ^ ((k - d) * j) := by
      dsimp only [B, C]; rw [← pow_add, show (k - d) + (k - d) * (j - 1) = (k - d) * j by
        rw [← mul_one_add, show 1 + (j - 1) = j by omega]]
    have hAB : A * B = (q : ℝ) ^ (n - d - j) := by
      dsimp only [A, B]; rw [← pow_add, show n - k - j + (k - d) = n - d - j by omega]
    have hqjk : (q : ℝ) ^ ((j : ℤ) - k) * (B * C) = (q : ℝ) ^ ((j : ℤ) - d) * C := by
      rw [hBC]; dsimp only [C]; rw [← zpow_natCast (q : ℝ), ← zpow_natCast (q : ℝ),
        ← zpow_add₀ hqpos.ne', ← zpow_add₀ hqpos.ne']
      congr 1; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdk.le, Nat.cast_sub (by omega : 1 ≤ j)]
      ring
    have hgap : 0 < B * ((A - 4) * (C - 1) + 2 * (C - 2)) :=
      mul_pos (by linarith) (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
        (by linarith))
    have hpart2 := lt_mul_of_one_lt_right (zpow_pos hqpos ((j : ℤ) - d)) (by linarith : 1 < C)
    rw [← hqjk] at hpart2; rw [← hBC, ← hAB]; linarith
  have hmid_pos : 0 < (q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2 := by
    have : (2 : ℝ) ^ 2 ≤ (q : ℝ) ^ (n - k - j) := le_trans (pow_right_mono₀ (by norm_num)
      (by omega : 2 ≤ n - k - j)) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _)
    linarith [zpow_pos hqpos ((j : ℤ) - k)]
  have hnum_diff_lt := calc
    _ < ((q : ℝ) ^ ((j.choose 2 : ℤ) - (d : ℤ) * j + d) * fallingQ q (d - 1) (j - 1)) *
          (((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2) * (q : ℝ) ^ ((k - d) * j)) :=
        mul_lt_mul_of_pos_left hfactor_lt (mul_pos (zpow_pos hqpos _)
          (fallingQ_pos (q := q) hq (by omega : j - 1 ≤ d - 1)))
    _ < ((q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * fallingQ q (k - 1) (j - 1)) *
          (((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2) * (q : ℝ) ^ ((k - d) * j)) :=
        mul_lt_mul_of_pos_right hk_num (mul_pos hmid_pos (pow_pos hqpos _))
    _ = ((q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * fallingQ q (k - 1) (j - 1)) *
          ((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2) * (q : ℝ) ^ ((k - d) * j) := by ring
  have hden_nk_pos := fallingQ_pos (q := q) hq (by omega : j ≤ n - k - 1)
  have hqpow_pos : 0 < (q : ℝ) ^ ((k - d) * j) := pow_pos hqpos _
  have hdiv_lt :
      seqRatio q n d j - seqRatio q n d (j + 1) < seqRatio q n k j - seqRatio q n k (j + 1) := by
    rw [seqRatio_diff_eq (n := n) (r := d) hq (by omega) hjd (by omega),
      seqRatio_diff_eq (n := n) (r := k) hq (by omega) (by omega) (by omega)]
    have hnum_pos := mul_pos (mul_pos (mul_pos (zpow_pos hqpos
      ((j.choose 2 : ℤ) - (k : ℤ) * j + k)) (fallingQ_pos hq (by omega : j - 1 ≤ k - 1)))
      hmid_pos) hqpow_pos
    have hfrac1 := lt_trans (div_lt_div_of_pos_right hnum_diff_lt
      (fallingQ_pos (q := q) hq (by omega : j ≤ n - d - 1)))
      (div_lt_div_of_pos_left hnum_pos (mul_pos hqpow_pos hden_nk_pos) hnd_lt)
    rwa [show ((q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * fallingQ q (k - 1) (j - 1) *
        ((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2) * (q : ℝ) ^ ((k - d) * j)) /
        ((q : ℝ) ^ ((k - d) * j) * fallingQ q (n - k - 1) j) =
      ((q : ℝ) ^ ((j.choose 2 : ℤ) - (k : ℤ) * j + k) * fallingQ q (k - 1) (j - 1) *
        ((q : ℝ) ^ (n - k - j) + (q : ℝ) ^ ((j : ℤ) - k) - 2)) /
        fallingQ q (n - k - 1) j by field_simp [hqpow_pos.ne', hden_nk_pos.ne']] at hfrac1
  linarith

private noncomputable def c3Expr (q n k d m : ℕ) : ℝ :=
  ((q : ℝ) ^ k - 1) * seqS q n k m - ((q : ℝ) ^ d - 1) * seqT q n k d m

private lemma c3Expr_eq {q n k d m : ℕ} (hq : 2 ≤ q) (hm2 : 2 ≤ m) (hmd : m ≤ d) (hdk : d < k)
    (hkn : 2 * k ≤ n) : c3Expr q n k d m = ((q : ℝ) ^ k - (q : ℝ) ^ d) * seqRatio q n k m +
      ((q : ℝ) ^ d - 1) * (seqRatio q n k m - seqRatio q n d m) *
        (1 + seqRatio q n d m / seqRatio q n k m) := by
  have hSpos : 0 < seqRatio q n k m := seqRatio_pos hq (by omega) (by omega) (by omega)
  rw [c3Expr, ← seqRatio_eq_seqS, seqT_eq_sq_div hq (by omega) hmd hdk hkn]
  field_simp [hSpos.ne']; ring

private lemma c3Expr_succ_lt {q n k d m : ℕ} (hq : 2 ≤ q) (hm3 : 3 ≤ m) (hmd : m < d)
    (hdk : d < k) (hkn : 2 * k ≤ n) : c3Expr q n k d (m + 1) < c3Expr q n k d m := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hS_lt := seqS_succ_lt hq (by omega) hmd hdk hkn
  have hdiv_lt := seqBeta_div_seqS_succ_lt hq (by omega) hmd hdk hkn
  have hsub_lt := seqS_sub_seqBeta_succ_lt hq hm3 hmd hdk hkn
  have hsub_pos := sub_pos.mpr (seqS_sub_seqBeta_pos hq (by omega) hmd.le hdk hkn)
  have h1add_pos : 0 < 1 + seqRatio q n d (m + 1) / seqRatio q n k (m + 1) := by
    have h1 := seqRatio_pos (n := n) (r := d) hq (by omega : 1 ≤ m + 1) (by omega) (by omega)
    have h2 := seqRatio_pos (n := n) (r := k) hq (by omega : 1 ≤ m + 1) (by omega) (by omega)
    positivity
  have hqd1 : (0 : ℝ) < (q : ℝ) ^ d - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hqkd : (0 : ℝ) < (q : ℝ) ^ k - (q : ℝ) ^ d := sub_pos.mpr (pow_lt_pow_right₀ hq1 hdk)
  have hprod_lt := mul_lt_mul' (mul_le_mul_of_nonneg_left hsub_lt.le hqd1.le)
    (by linarith : 1 + seqRatio q n d (m + 1) / seqRatio q n k (m + 1) <
      1 + seqRatio q n d m / seqRatio q n k m) h1add_pos.le (mul_pos hqd1 hsub_pos)
  rw [c3Expr_eq hq (by omega) (by omega) hdk hkn, c3Expr_eq hq (by omega) hmd.le hdk hkn]
  linarith [mul_lt_mul_of_pos_left hS_lt hqkd]

/-- Odd-mode ratio inequality: $(q^k - 1) S_i(n) - (q^d - 1) T_i(n) < q^k - q^d$ for
`2 ≤ q`, `3 ≤ i ≤ d < k`, and `2 * k ≤ n`. -/
theorem lemma_c3_ineq {q n k d i : ℕ} (hq : 2 ≤ q) (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hkn : 2 * k ≤ n) : ((q : ℝ) ^ k - 1) * seqS q n k i -
      ((q : ℝ) ^ d - 1) * seqT q n k d i < (q : ℝ) ^ k - (q : ℝ) ^ d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hstep_le : ∀ m, 3 ≤ m → m ≤ d → c3Expr q n k d m ≤ c3Expr q n k d 3 := by
    intro m hm3 hmd; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm3
    induction t with
    | zero => simp
    | succ t ih =>
      have h3t : 3 + t < d := by omega
      rw [← add_assoc]
      exact (c3Expr_succ_lt hq (by omega) h3t hdk hkn).le.trans (ih (by omega) h3t.le)
  have h3_lt : c3Expr q n k d 3 < (q : ℝ) ^ k - (q : ℝ) ^ d := by
    have hT3_pos : 0 < seqT q n k d 3 := by
      rw [seqT_eq_sq_div hq (by omega) (by omega : 3 ≤ d) hdk hkn]
      exact div_pos (sq_pos_of_pos (seqRatio_pos (n := n) (r := d) hq (by omega) (by omega)
        (by omega))) (seqRatio_pos (n := n) (r := k) hq (by omega) (by omega) (by omega))
    have hqd1 : (0 : ℝ) < (q : ℝ) ^ d - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    have hqk1 : (0 : ℝ) < (q : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    have hexpr3_lt : c3Expr q n k d 3 < ((q : ℝ) ^ k - 1) * seqS q n k 3 := by
      rw [c3Expr]; linarith [mul_pos hqd1 hT3_pos]
    have hfk_le : fallingQ q (k - 1) 2 ≤ fallingQ q (n - k - 1) 2 := by
      rcases eq_or_lt_of_le (by omega : k - 1 ≤ n - k - 1) with heq | hlt
      · rw [heq]
      · exact (fallingQ_strictMono_left hq (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 1) hlt).le
    have hfnk2_pos := fallingQ_pos (q := q) hq (by omega : 2 ≤ n - k - 1)
    have hS3_le : seqS q n k 3 ≤ (q : ℝ) ^ ((3 : ℤ) - 2 * k) := by
      rw [seqS_def, show (3 - 1 : ℕ) = 2 by rfl,
        show ((Nat.choose 3 2 : ℤ) - (k : ℤ) * (3 : ℕ) + k) = 3 - 2 * k by
          rw [show Nat.choose 3 2 = 3 by rfl]; push_cast; ring]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfk_le (zpow_nonneg hqpos.le _)) hfnk2_pos.le).trans_eq
        (by field_simp [hfnk2_pos.ne'])
    have hbound1 := mul_le_mul_of_nonneg_left hS3_le hqk1.le
    rw [mul_comm ((q : ℝ) ^ k - 1)] at hbound1
    have hq3k : (q : ℝ) ^ ((3 : ℤ) - 2 * k) * ((q : ℝ) ^ k - 1) < (q : ℝ) ^ ((3 : ℤ) - k) := by
      rw [mul_sub, mul_one, ← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne',
        show (3 : ℤ) - 2 * k + k = 3 - k by ring]
      linarith [zpow_pos hqpos ((3 : ℤ) - 2 * k)]
    have h1_lt : 1 < (q : ℝ) ^ k - (q : ℝ) ^ d := by
      have hpow_ge : (2 : ℝ) ^ 3 ≤ (q : ℝ) ^ d :=
        le_trans (pow_right_mono₀ (by norm_num) (by omega : 3 ≤ d))
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _)
      have hkd_ge : (q : ℝ) ^ (d + 1) ≤ (q : ℝ) ^ k := pow_right_mono₀ hq1.le (by omega)
      have hq2' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      rw [pow_succ] at hkd_ge; nlinarith
    linarith [zpow_lt_one_of_neg₀ hq1 (by omega : (3 : ℤ) - k < 0)]
  exact (hstep_le i hi hid).trans_lt h3_lt

/-- Higher-mode elimination inequality: $b_i < \frac{a_i b_1}{a_1}$ for `2 ≤ q`, `2 ≤ i ≤ d < k`,
and `2 * k ≤ n`. -/
theorem lemma_c4_ineq {q n k d i : ℕ} (hq : 2 ≤ q) (hi : 2 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hkn : 2 * k ≤ n) :
    shanB q n k d i < shanA q n k d i * shanB q n k d 1 / shanA q n k d 1 := by
  obtain ⟨hq1, _, _, _, hqnk_ne, hqb_nkk_ne⟩ := shan_c_ne hq (by omega) hdk hkn
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have ha1_neg := shanA_one_neg hq (by omega) hdk hkn
  have hb1_neg := shanB_one_neg hq (by omega) hdk hkn
  have hqd1_pos : 0 < (q : ℝ) ^ d - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hfk_ne := (fallingQ_pos (q := q) hq (by omega : i - 1 ≤ k - 1)).ne'
  have hfnk_ne := (fallingQ_pos (q := q) hq (by omega : i - 1 ≤ n - k - 1)).ne'
  have hfnd_ne := (fallingQ_pos (q := q) hq (by omega : i - 1 ≤ n - d - 1)).ne'
  have hqb_ne : ∀ a b, b ≤ a → (qBinom q a b : ℝ) ≠ 0 := fun a b hab ↦ by
    rw [← qBinom_natCast]; exact (Nat.cast_pos.mpr (Nat.qBinom_pos q hab)).ne'
  have hb_ratio : shanB q n k d i / (-shanB q n k d 1) = (-1 : ℝ) ^ i * seqT q n k d i := by
    have hstep1 := qBinom_mul_fallingQ_eq hq (by omega : d - 1 ≤ k - 1) (by omega : i - 1 ≤ d - 1)
    have hstep2 := qBinom_mul_fallingQ_eq hq (by omega : d - 1 ≤ n - d - 1)
      (by omega : i - 1 ≤ d - 1)
    have hstep3 := qBinom_mul_fallingQ_sub_eq hq (by omega : k - d ≤ n - d - 1)
      (by omega : i - 1 ≤ n - d - 1 - (k - d))
    rw [show k - 1 - (i - 1) = k - i by omega, show d - 1 - (i - 1) = d - i by omega] at hstep1
    rw [show n - d - 1 - (i - 1) = n - d - i by omega,
      show d - 1 - (i - 1) = d - i by omega] at hstep2
    rw [show n - d - 1 - (k - d) = n - k - 1 by omega,
      show n - d - 1 - (i - 1) = n - d - i by omega] at hstep3
    have hzpow : (q : ℝ) ^ ((k : ℤ) * i + ((d : ℤ) - i) ^ 2 - ((i + 1).choose 2 : ℤ)) =
        (q : ℝ) ^ (((k : ℤ) - 2 * d) * ((i : ℤ) - 1) + (i.choose 2 : ℤ)) *
          (q : ℝ) ^ (k + (d - 1) ^ 2 - 1) := by
      have hch2 : 2 * i.choose 2 = i * (i - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd]
      have hch : (i + 1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne', hch]
      congr 1; zify [(by omega : 1 ≤ i), (by omega : 1 ≤ d),
        (by omega : 1 ≤ k + (d - 1) ^ 2)] at hch2 ⊢; linarith
    rw [shanB_def, shanB_one_eq (by omega) (by omega), neg_neg, seqT_def, hzpow]
    field_simp [(pow_pos hqpos (k + (d - 1) ^ 2 - 1)).ne', hqb_ne _ _ (by omega : d - 1 ≤ k - 1),
      hqb_ne _ _ (by omega : d - 1 ≤ n - d - 1),
      hqb_ne _ _ (by omega : k - d ≤ n - d - 1), hfk_ne, hfnd_ne]
    calc _ = ((qBinom q (k - i) (d - i) : ℝ) * fallingQ q (k - 1) (i - 1)) *
            ((qBinom q (n - d - i) (d - i) : ℝ) * fallingQ q (n - d - 1) (i - 1)) *
            ((qBinom q (n - d - i) (k - d) : ℝ) * fallingQ q (n - d - 1) (i - 1)) := by ring
      _ = _ := by rw [← hstep1, ← hstep2, ← hstep3]; ring
  have ha_ratio : shanA q n k d i / (-shanA q n k d 1) =
      (((q : ℝ) ^ k - (q : ℝ) ^ d) + (-1 : ℝ) ^ i * ((q : ℝ) ^ k - 1) * seqS q n k i) /
        ((q : ℝ) ^ d - 1) := by
    have hstep := qBinom_mul_fallingQ_eq hq (by omega : k ≤ n - k) (by omega : i ≤ k)
    have hfk_split : fallingQ q k i = ((q : ℝ) ^ k - 1) * fallingQ q (k - 1) (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]; exact fallingQ_succ' q k (i - 1) (by omega)
    have hfnk_split : fallingQ q (n - k) i =
        ((q : ℝ) ^ (n - k) - 1) * fallingQ q (n - k - 1) (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact fallingQ_succ' q (n - k) (i - 1) (by omega)
    have hfac : (q : ℝ) ^ n - (q : ℝ) ^ k = (q : ℝ) ^ k * ((q : ℝ) ^ (n - k) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, show k + (n - k) = n by omega]
    have hpow_z : (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (q : ℝ) ^ k =
        (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) := by
      rw [← zpow_natCast (q : ℝ), ← zpow_add₀ hqpos.ne']
    have hterm : (qBinom q (n - k - i) (k - i) : ℝ) * fallingQ q (n - k - 1) (i - 1) *
          ((q : ℝ) ^ n - (q : ℝ) ^ k) * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) =
        (qBinom q (n - k) k : ℝ) * ((q : ℝ) ^ k - 1) * fallingQ q (k - 1) (i - 1) *
          (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i + k) := calc
      _ = ((qBinom q (n - k - i) (k - i) : ℝ) * fallingQ q (n - k) i) *
            ((q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) * (q : ℝ) ^ k) := by
          rw [hfnk_split, hfac]; ring
      _ = _ := by rw [← hstep, hpow_z, hfk_split]; ring
    rw [shanA_def, shanA_one_eq hq hdk hkn, seqS_def,
      show -(((1 - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ)) =
        (((q : ℝ) ^ d - 1) / ((q : ℝ) ^ n - (q : ℝ) ^ k)) * (qBinom q (n - k) k : ℝ) by ring]
    field_simp [hqnk_ne, hqb_nkk_ne, hqd1_pos.ne', hfnk_ne]
    calc _ = ((q : ℝ) ^ k - (q : ℝ) ^ d) * (qBinom q (n - k) k : ℝ) *
            fallingQ q (n - k - 1) (i - 1) +
          (-1 : ℝ) ^ i * ((qBinom q (n - k - i) (k - i) : ℝ) * fallingQ q (n - k - 1) (i - 1) *
            ((q : ℝ) ^ n - (q : ℝ) ^ k) * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i)) := by ring
      _ = _ := by rw [hterm]; ring
  have h1 : shanB q n k d i < shanA q n k d i * shanB q n k d 1 / shanA q n k d 1 ↔
      shanB q n k d i / (-shanB q n k d 1) < shanA q n k d i / (-shanA q n k d 1) := by
    rw [div_lt_div_iff₀ (neg_pos.mpr hb1_neg) (neg_pos.mpr ha1_neg)]
    constructor
    · intro h; have hm := mul_lt_mul_of_pos_right h (neg_pos.mpr ha1_neg)
      rwa [show shanA q n k d i * shanB q n k d 1 / shanA q n k d 1 * (-shanA q n k d 1) =
          shanA q n k d i * (-shanB q n k d 1) by field_simp [ha1_neg.ne]] at hm
    · intro h; rw [lt_div_iff_of_neg ha1_neg]; linarith
  rw [h1, hb_ratio, ha_ratio, lt_div_iff₀ hqd1_pos]
  suffices h : (-1 : ℝ) ^ i * (((q : ℝ) ^ d - 1) * seqT q n k d i -
      ((q : ℝ) ^ k - 1) * seqS q n k i) < (q : ℝ) ^ k - (q : ℝ) ^ d by linarith
  rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (-1 : ℝ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; norm_num, one_mul]
    have hS_pos := seqRatio_pos (n := n) (r := k) hq (by omega : 1 ≤ m + m) (by omega) (by omega)
    have hT_eq := seqT_eq_sq_div hq (by omega : 1 ≤ m + m) hid hdk hkn
    have hβ_pos := seqRatio_pos (n := n) (r := d) hq (by omega : 1 ≤ m + m) hid (by omega)
    have hβ_lt := seqS_sub_seqBeta_pos hq hi hid hdk hkn
    have hT_lt_S : seqT q n k d (m + m) < seqS q n k (m + m) := by
      rw [hT_eq, ← seqRatio_eq_seqS, div_lt_iff₀ hS_pos]; nlinarith
    rw [seqRatio_eq_seqS] at hS_pos
    have hdk_pow := sub_lt_sub_right (pow_lt_pow_right₀ hq1 hdk) (1 : ℝ)
    have hqkd : (0 : ℝ) < (q : ℝ) ^ k - (q : ℝ) ^ d := sub_pos.mpr (pow_lt_pow_right₀ hq1 hdk)
    nlinarith
  · rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul, neg_sub]
    exact lemma_c3_ineq hq (by omega : 3 ≤ 2 * m + 1) hid hdk hkn

end AppendixInequalities

end Papers.arxiv_2411_17985

end
