module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Inequalities for $k$-regular partitions", arXiv:2406.10987,
   https://arxiv.org/abs/2406.10987v1, DOI: https://doi.org/10.1007/s40993-025-00684-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10987.GrowthBounds

import Papers.arxiv_2406_10987.PrefixExceptions

/-!
# Inductive Proof of the $k$-Regular Bessenrodt--Ono Inequality and Exception Classifications

This module completes the Euler-recurrence $L + R_1 + R_2 + R_3$ lower-bound assembly and strong
induction on $n = a + b$ for the $k$-regular partition functions $p_k(n)$ (`regularCount k`),
establishing Bessenrodt--Ono positivity above the sum thresholds for $k \ge 4$, $k = 3$, and
$k = 2$, and deduces the complete Bessenrodt--Ono exception classifications for $k$-regular
partitions ($k \ge 2$), ordinary partitions $p(n) = p_\infty(n)$, the $k \ge 10$ stabilization
equivalence, and the $2 \le k \le 6$ threshold table, proved under standard Lean axioms.

## Main declarations
- Right-sum block bounds and discriminant lower bounds for $k \ge 4$:
  `regularRightSum1_gt`, `regularRightSum2_nonneg`, `regularRightSum2_pos`,
  `regularBessenrodtOnoDiscr_gt_sub_one`, `regularBessenrodtOnoDiscr_gt_final`,
  `final_rhs_pos_of_ge_1470`, `satisfiesBessenrodtOno_regularCount_of_ge_four`.
- Direct inductive Bessenrodt--Ono positivity for $k = 3$ and $k = 2$:
  `satisfiesBessenrodtOno_regularCount_three`, `satisfiesBessenrodtOno_regularCount_two`.
- Complete $k$-regular Bessenrodt--Ono classification for $k \ge 2$:
  `regularEqSet_eq_regularEqTable`, `regularLtSet_eq_regularLtTable`,
  `satisfiesBessenrodtOno_regularCount_iff`, `satisfiesBessenrodtOno_regularCount_symm_iff`.
- Ordinary partition Bessenrodt--Ono classification and $k \ge 10$ stabilization:
  `partitionEqSet_eq_partitionEqTable`, `partitionLtSet_eq_partitionLtTable`,
  `satisfiesBessenrodtOno_partitionCount_iff`, `regularEqSet_eq_partitionEqSet_of_ge_ten`,
  `regularLtSet_eq_partitionLtSet_of_ge_ten`, `regularEqSet_and_regularLtSet_eq_partition_iff`.
- Small-modulus $2 \le k \le 6$ classification, $(n_k, m_k)$ thresholds, and domain witnesses:
  `satisfiesBessenrodtOno_beckwith_bessenrodt_iff`,
  `satisfiesBessenrodtOno_of_ge_beckwithBessenrodt`,
  `regularBessenrodtOno_domain_witnesses`.

## Source correspondence
- Source file: `main.tex`, `arXiv:2406.10987v1`:
  - Section 1, Theorem (Bessenrodt, Ono 2016, lines 211--219):
    `partitionEqSet_eq_partitionEqTable`, `partitionLtSet_eq_partitionLtTable`,
    `satisfiesBessenrodtOno_partitionCount_iff`.
  - Section 2, Theorem (Beckwith, Bessenrodt 2016, Table `\label{ausnahmetabelle}`,
    lines 402--426): `satisfiesBessenrodtOno_beckwith_bessenrodt_iff`,
    `satisfiesBessenrodtOno_of_ge_beckwithBessenrodt`.
  - Abstract (line 144) and Section 2, Theorem (`\label{Hauptresultat}`,
    Table `\label{ausnahmetabelle7-10}`, lines 472--495):
    `regularEqSet_eq_regularEqTable`, `regularLtSet_eq_regularLtTable`,
    `satisfiesBessenrodtOno_regularCount_iff`, `satisfiesBessenrodtOno_regularCount_symm_iff`,
    `regularEqSet_eq_partitionEqSet_of_ge_ten`, `regularLtSet_eq_partitionLtSet_of_ge_ten`,
    `regularEqSet_and_regularLtSet_eq_partition_iff`.
  - Section 3.1, right-sum bounds $R_1, R_2$, Equation `\label{final}`, and induction for $k > 3$
    (lines 590--796): `regularRightSum1_gt`, `regularRightSum2_nonneg`, `regularRightSum2_pos`,
    `regularBessenrodtOnoDiscr_gt_sub_one`, `regularBessenrodtOnoDiscr_gt_final`,
    `final_rhs_pos_of_ge_1470`, `satisfiesBessenrodtOno_regularCount_of_ge_four`.
  - Section 3.1, unnumbered Remark on direct inductive proofs for $k \in \{2, 3\}$
    (lines 799--814): `satisfiesBessenrodtOno_regularCount_three`,
    `satisfiesBessenrodtOno_regularCount_two`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_10987

open Combinatorics Nat.Partition
open scoped BigOperators Finset

/-! ### 1. Right-sum bounds $R_1$, $R_2$, discriminant assembly, and induction for $k \ge 4$ -/

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {u v w : ℕ}
    (huv : u ≤ v + 1) (hvw : v ≤ w) :
    ∑ l ∈ Finset.Icc u w, f l =
      (∑ l ∈ Finset.Icc u v, f l) + ∑ l ∈ Finset.Icc (v + 1) w, f l := by
  have heq : Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc u v) (Finset.Icc (v + 1) w) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [heq, Finset.sum_union hdisj]

private lemma one_add_log_two_mul_pos {a : ℕ} (ha : 1 ≤ a) :
    0 < 1 + Real.log (2 * (a : ℝ)) := by
  have hge : (1 : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * a)
  linarith [Real.log_nonneg hge]

private lemma one_add_log_le_two_mul {m a : ℕ} (hm1 : 1 ≤ m) (hma : m ≤ 2 * a) :
    1 + Real.log (m : ℝ) ≤ 1 + Real.log (2 * (a : ℝ)) := by
  have hle : (m : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hma
  linarith [Real.log_le_log (Nat.cast_pos.mpr hm1) hle]

private lemma regularRightTerm_nonneg {k a b l : ℕ} (hl1 : 1 ≤ l) (hla : l ≤ a)
    (hbo : SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    0 ≤ regularRightTerm k a b l := by
  rw [regularRightTerm_def]
  rw [satisfiesBessenrodtOno_iff, show a - l + b = a + b - l by omega] at hbo
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hl1.trans hla)
  have hdiv_le : (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) ≤
      (regularDivisorSum k l : ℝ) / (a : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos
      (Nat.cast_le.mpr (Nat.le_add_right a b))
  have hp_le : (regularCount k (a + b - l) : ℝ) ≤
      (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) := by
    exact_mod_cast le_of_lt hbo
  have hmul := mul_le_mul hdiv_le hp_le (Nat.cast_nonneg _) (by positivity)
  linarith

private lemma regularRightTerm_pos {k a b l : ℕ} (hk : 2 ≤ k) (hl1 : 1 ≤ l) (hla : l ≤ a)
    (hbo : SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    0 < regularRightTerm k a b l := by
  rw [regularRightTerm_def]
  rw [satisfiesBessenrodtOno_iff, show a - l + b = a + b - l by omega] at hbo
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hl1.trans hla)
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_pos : (0 : ℝ) < (regularDivisorSum k l : ℝ) :=
    Nat.cast_pos.mpr (one_le_regularDivisorSum hk hl1)
  have hdiv_le : (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) ≤
      (regularDivisorSum k l : ℝ) / (a : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hg_pos) ha_pos
      (Nat.cast_le.mpr (Nat.le_add_right a b))
  have hp_lt : (regularCount k (a + b - l) : ℝ) <
      (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) := by
    exact_mod_cast hbo
  have hlt1 := mul_lt_mul_of_pos_left hp_lt (div_pos hg_pos hab_pos)
  have hle2 := mul_le_mul_of_nonneg_right hdiv_le
    (show 0 ≤ (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) by positivity)
  linarith

/-- Lower bound on the first right-sum block $R_1$: for $k \ge 2$, $2 \le b \le a$, and
$p_k(a - 1 + b) < p_k(a - 1)\,p_k(b)$,
$\frac{b}{2a^2}\,p_k(a - 1)\,p_k(b) < R_1$. -/
theorem regularRightSum1_gt {k a b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (hba : b ≤ a)
    (hbo : SatisfiesBessenrodtOno (regularCount k) (a - 1) b) :
    (b : ℝ) / (2 * (a : ℝ) ^ 2) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) <
      regularRightSum1 k a b := by
  have ha : 2 ≤ a := hb.trans hba
  rw [regularRightSum1_def, Finset.Icc_self, Finset.sum_singleton, regularRightTerm_def,
    regularDivisorSum_one hk, Nat.cast_one]
  rw [satisfiesBessenrodtOno_iff, show a - 1 + b = a + b - 1 by omega] at hbo
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_lt : (regularCount k (a + b - 1) : ℝ) <
      (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) := by
    exact_mod_cast hbo
  have hsub_lt : 1 / ((a + b : ℕ) : ℝ) * (regularCount k (a + b - 1) : ℝ) <
      1 / ((a + b : ℕ) : ℝ) * ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ)) :=
    mul_lt_mul_of_pos_left hp_lt (by positivity)
  have hdiff_eq : 1 / (a : ℝ) - 1 / ((a + b : ℕ) : ℝ) =
      (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) := by
    rw [div_sub_div 1 1 (ne_of_gt ha_pos) (ne_of_gt hab_pos)]; push_cast; ring
  have hdiff_mul : 1 / (a : ℝ) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) -
        1 / ((a + b : ℕ) : ℝ) * ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ)) =
      (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) *
        ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ)) := by
    calc 1 / (a : ℝ) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) -
          1 / ((a + b : ℕ) : ℝ) * ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ))
        = (1 / (a : ℝ) - 1 / ((a + b : ℕ) : ℝ)) *
            ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ)) := by ring
      _ = (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) *
            ((regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ)) := by rw [hdiff_eq]
  have hdenom_le : (a : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
    have hbaR : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
    push_cast; nlinarith
  have hdiv_le : (b : ℝ) / (2 * (a : ℝ) ^ 2) ≤ (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg b) (mul_pos ha_pos hab_pos) hdenom_le
  have hprod_le := mul_le_mul_of_nonneg_right hdiv_le
    (show 0 ≤ (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) by positivity)
  rw [mul_assoc]
  linarith

/-- Nonnegativity of the second right-sum block $R_2$ whenever the Bessenrodt--Ono inequality holds
at $(a - \ell, b)$ for all $\ell \in [2, \ell_0 - 1]$. -/
theorem regularRightSum2_nonneg {k a b : ℕ}
    (hbo : ∀ l ∈ Finset.Icc 2 (regularRightCut a b - 1),
      SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    0 ≤ regularRightSum2 k a b := by
  rw [regularRightSum2_def]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  have hl_mem := hl
  rw [Finset.mem_Icc, regularRightCut_def] at hl_mem
  exact regularRightTerm_nonneg (by omega) (by omega) (hbo l hl)

/-- Strict positivity of the second right-sum block $R_2$ for $k \ge 2$, $a \ge 10$, and $b \ge 2$,
when the Bessenrodt--Ono inequality holds at $(a - \ell, b)$ for all $\ell \in [2, \ell_0 - 1]$. -/
theorem regularRightSum2_pos {k a b : ℕ} (hk : 2 ≤ k) (ha : 10 ≤ a) (hb : 2 ≤ b)
    (hbo : ∀ l ∈ Finset.Icc 2 (regularRightCut a b - 1),
      SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    0 < regularRightSum2 k a b := by
  rw [regularRightSum2_def]
  have hne : (Finset.Icc 2 (regularRightCut a b - 1)).Nonempty :=
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by rw [regularRightCut_def]; omega⟩⟩
  refine Finset.sum_pos (fun l hl ↦ ?_) hne
  have hl_mem := hl
  rw [Finset.mem_Icc, regularRightCut_def] at hl_mem
  exact regularRightTerm_pos hk (by omega) (by omega) (hbo l hl)

/-- Intermediate discriminant lower bound for $k \ge 4$, $a \ge 9$, and $2 \le b \le a$ in terms
of $p_k(a - 1)$, under the inductive Bessenrodt--Ono hypotheses at $(a - 1, b)$ and on
$[2, \ell_0 - 1]$. -/
theorem regularBessenrodtOnoDiscr_gt_sub_one {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 9 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a)
    (hbo1 : SatisfiesBessenrodtOno (regularCount k) (a - 1) b)
    (hbo2 : ∀ l ∈ Finset.Icc 2 (regularRightCut a b - 1),
      SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
        (-48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) + (regularCount k (a - 1) : ℝ)) <
      (regularBessenrodtOnoDiscr k a b : ℝ) := by
  rw [realCast_regularBessenrodtOnoDiscr_eq_add (by omega) (by omega) (by omega),
    regularRightSum_eq_add ha hb k]
  have hL := regularLeftSum_gt (by omega : 2 ≤ k) (by omega : 1 ≤ a) hb
  have hR1 := regularRightSum1_gt (by omega : 2 ≤ k) hb hba hbo1
  have hR2 := regularRightSum2_nonneg hbo2
  have hR3 := regularRightSum3_gt hk ha hb
  have hlog := one_add_log_le_two_mul (by omega : 1 ≤ a + b) (by omega : a + b ≤ 2 * a)
  have hbpb_nn : 0 ≤ 24 * (b : ℝ) * (regularCount k b : ℝ) := by positivity
  have hlog_mul := mul_le_mul_of_nonneg_left hlog hbpb_nn
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have halg : (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
        (-48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) + (regularCount k (a - 1) : ℝ)) =
      -(24 * (b : ℝ) * (regularCount k b : ℝ) * (1 + Real.log (2 * (a : ℝ)))) +
        (b : ℝ) / (2 * (a : ℝ) ^ 2) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) := by
    field_simp [ha_ne]; ring
  linarith

/-- Exponential discriminant lower bound for $k \ge 4$, $a \ge 9$, and $2 \le b \le a$: under the
inductive Bessenrodt--Ono hypotheses at $(a - 1, b)$ and on $[2, \ell_0 - 1]$,
$\frac{b\,p_k(b)}{2a^2}\bigl(-48\,a^2\,(1 + \ln(2a)) + 2^{\sqrt{2(a - 1)/3 + 1/4} - 3/2}\bigr) <
\Delta_k(a, b)$. -/
theorem regularBessenrodtOnoDiscr_gt_final {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 9 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a)
    (hbo1 : SatisfiesBessenrodtOno (regularCount k) (a - 1) b)
    (hbo2 : ∀ l ∈ Finset.Icc 2 (regularRightCut a b - 1),
      SatisfiesBessenrodtOno (regularCount k) (a - l) b) :
    (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
        (-48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) +
          (2 : ℝ) ^ (Real.sqrt (2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4) - 3 / 2)) <
      (regularBessenrodtOnoDiscr k a b : ℝ) := by
  have hsub := regularBessenrodtOnoDiscr_gt_sub_one hk ha hb hba hbo1 hbo2
  have hexp := two_rpow_sqrt_lt_regularCount (by omega : 2 ≤ k) (a - 1)
  have hfac_pos : 0 < (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (regularCount_pos (by omega) b)))
      (mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr (by omega)) 2))
  exact (mul_lt_mul_of_pos_left (by linarith) hfac_pos).trans hsub

/-- Strict positivity of the asymptotic lower-bound expression for all $k \ge 2$, $a \ge 1470$,
and $b \ge 1$. -/
theorem final_rhs_pos_of_ge_1470 {k a b : ℕ} (hk : 2 ≤ k) (ha : 1470 ≤ a) (hb : 1 ≤ b) :
    0 < (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
      (-48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) +
        (2 : ℝ) ^ (Real.sqrt (2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4) - 3 / 2)) := by
  have hfac_pos : 0 < (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr (regularCount_pos hk b)))
      (mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr (by omega)) 2))
  have hinner := forty_eight_mul_sq_mul_one_add_log_lt_two_rpow ha
  exact mul_pos hfac_pos (by linarith)

private lemma satisfiesBessenrodtOno_of_discr_gt {k a b : ℕ} {C : ℝ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdiscr : -C * (b : ℝ) * (regularCount k b : ℝ) * (1 + Real.log (2 * (a : ℝ))) +
        (b : ℝ) / (2 * (a : ℝ) ^ 2) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) <
      (regularBessenrodtOnoDiscr k a b : ℝ))
    (hpa : 2 * C * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) ≤
      (regularCount k (a - 1) : ℝ)) :
    SatisfiesBessenrodtOno (regularCount k) a b := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ha)
  have hfac_nn : 0 ≤ (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg b)
      (Nat.cast_nonneg (regularCount k b))) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpa hfac_nn
  have hlhs : (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
        (2 * C * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) =
      C * (b : ℝ) * (regularCount k b : ℝ) * (1 + Real.log (2 * (a : ℝ))) := by
    field_simp [ha_ne]
  have hrhs : (b : ℝ) * (regularCount k b : ℝ) / (2 * (a : ℝ) ^ 2) *
        (regularCount k (a - 1) : ℝ) =
      (b : ℝ) / (2 * (a : ℝ) ^ 2) * (regularCount k (a - 1) : ℝ) * (regularCount k b : ℝ) := by
    ring
  have hposR : (0 : ℝ) < (regularBessenrodtOnoDiscr k a b : ℝ) := by
    have := regularCount_pos hk b
    linarith
  have hposZ : 0 < regularBessenrodtOnoDiscr k a b := Int.cast_pos.mp hposR
  rwa [satisfiesBessenrodtOno_iff_discr_pos, ← regularBessenrodtOnoDiscr_def]

private lemma regularLeftSum_gt_two_mul {k x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hxy : y ≤ x) :
    -(y : ℝ) * (regularCount k y : ℝ) * (1 + Real.log (2 * (x : ℝ))) <
      regularLeftSum k x y := by
  have hL := regularLeftSum_gt hk hx hy
  have hlog := one_add_log_le_two_mul (by omega : 1 ≤ x + y) (by omega : x + y ≤ 2 * x)
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (y : ℝ) * (regularCount k y : ℝ) by positivity)
  linarith

private lemma regularRightSum32_gt_two_mul {k x y : ℕ} (hk : 2 ≤ k) (hx : 2 ≤ x) (hy : 1 ≤ y) :
    -(regularCount k y : ℝ) * (1 + Real.log (2 * (x : ℝ))) <
      regularRightSum32 k x y := by
  have h32 := regularRightSum32_gt hk hx hy
  have hlog := one_add_log_le_two_mul (by omega : 1 ≤ x) (by omega : x ≤ 2 * x)
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (regularCount k y))
  linarith

/-- For every modulus $k \ge 4$ and integers $a, b \ge 2$ with $a + b \ge 10$, the $k$-regular
partition function satisfies the Bessenrodt--Ono inequality $p_k(a + b) < p_k(a)\,p_k(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_of_ge_four {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : 10 ≤ a + b) :
    SatisfiesBessenrodtOno (regularCount k) a b := by
  have hmain : ∀ n : ℕ, ∀ x y : ℕ, x + y = n → 2 ≤ x → 2 ≤ y → 10 ≤ n →
      SatisfiesBessenrodtOno (regularCount k) x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hxy hx hy hn10
      wlog hxy_le : y ≤ x generalizing x y
      · exact (this y x (by omega) hy hx (by omega)).symm
      by_cases hn114 : n ≤ 114
      · exact satisfiesBessenrodtOno_regularCount_of_sum_Icc_ge_four hk hx hy
          (hxy ▸ hn10) (hxy ▸ hn114)
      · have hx58 : 58 ≤ x := by omega
        have hbo1 : SatisfiesBessenrodtOno (regularCount k) (x - 1) y :=
          ih (x - 1 + y) (by omega) (x - 1) y rfl (by omega) hy (by omega)
        have hbo2 : ∀ l ∈ Finset.Icc 2 (regularRightCut x y - 1),
            SatisfiesBessenrodtOno (regularCount k) (x - l) y := by
          intro l hl
          rw [Finset.mem_Icc, regularRightCut_def] at hl
          exact ih (x - l + y) (by omega) (x - l) y rfl (by omega) hy (by omega)
        by_cases hx107 : x ≤ 107
        · have hy8 : 8 ≤ y := by omega
          have hcut : regularRightCut x y = x - 1 := by rw [regularRightCut_def]; omega
          have h31_zero : regularRightSum31 k x y = 0 := by
            rw [regularRightSum31_def, hcut,
              Finset.Icc_eq_empty (by omega : ¬ x - 1 ≤ x - 2), Finset.sum_empty]
          have hdecomp : (regularBessenrodtOnoDiscr k x y : ℝ) =
              regularLeftSum k x y + (regularRightSum1 k x y + regularRightSum2 k x y +
                (0 + regularRightSum32 k x y + regularRightSum33 k x y)) := by
            rw [realCast_regularBessenrodtOnoDiscr_eq_add (by omega) (by omega) (by omega),
              regularRightSum_eq_add (by omega) hy k,
              regularRightSum3_eq_add (by omega) hy k, h31_zero]
          have hL := regularLeftSum_gt_two_mul (by omega : 2 ≤ k) (by omega : 1 ≤ x) hy hxy_le
          have hR1 := regularRightSum1_gt (by omega : 2 ≤ k) hy hxy_le hbo1
          have hR2 := regularRightSum2_nonneg hbo2
          have h32 := regularRightSum32_gt_two_mul (by omega : 2 ≤ k) (by omega : 2 ≤ x)
            (by omega : 1 ≤ y)
          have h33 := regularRightSum33_nonneg k x y
          have hlog_pos := one_add_log_two_mul_pos (by omega : 1 ≤ x)
          have hyR : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr (by omega)
          have hcoef := mul_le_mul_of_nonneg_right
            (show (y : ℝ) + 1 ≤ 2 * (y : ℝ) by linarith)
            (show 0 ≤ (regularCount k y : ℝ) * (1 + Real.log (2 * (x : ℝ))) by positivity)
          have hdiscr : -2 * (y : ℝ) * (regularCount k y : ℝ) * (1 + Real.log (2 * (x : ℝ))) +
              (y : ℝ) / (2 * (x : ℝ) ^ 2) * (regularCount k (x - 1) : ℝ) *
                (regularCount k y : ℝ) < (regularBessenrodtOnoDiscr k x y : ℝ) := by
            rw [hdecomp]; linarith
          have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
          have hquad : 40 * (x : ℝ) ^ 2 < (regularCount k (x - 1) : ℝ) := by
            exact_mod_cast forty_mul_sq_lt_regularCount_of_ge_four hk hx58 hx107
          refine satisfiesBessenrodtOno_of_discr_gt (C := 2) (by omega) (by omega) (by omega)
            hdiscr ?_
          have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        · by_cases hx1469 : x ≤ 1469
          · have hsub := regularBessenrodtOnoDiscr_gt_sub_one hk (by omega) hy hxy_le hbo1 hbo2
            have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
            have hquad : 480 * (x : ℝ) ^ 2 < (regularCount k (x - 1) : ℝ) := by
              exact_mod_cast four_eighty_mul_sq_lt_regularCount_of_ge_four hk
                (by omega) (by omega)
            have hfac_pos : 0 < (y : ℝ) * (regularCount k y : ℝ) / (2 * (x : ℝ) ^ 2) :=
              div_pos (mul_pos (Nat.cast_pos.mpr (by omega))
                (Nat.cast_pos.mpr (regularCount_pos (by omega) y)))
                (mul_pos zero_lt_two (pow_pos (Nat.cast_pos.mpr (by omega)) 2))
            have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
            have hposR : (0 : ℝ) < (regularBessenrodtOnoDiscr k x y : ℝ) :=
              (mul_pos hfac_pos (by nlinarith)).trans hsub
            have hposZ : 0 < regularBessenrodtOnoDiscr k x y := Int.cast_pos.mp hposR
            rwa [satisfiesBessenrodtOno_iff_discr_pos, ← regularBessenrodtOnoDiscr_def]
          · have hfin := regularBessenrodtOnoDiscr_gt_final hk (by omega) hy hxy_le hbo1 hbo2
            have hrhs := final_rhs_pos_of_ge_1470 (k := k) (a := x) (b := y) (by omega)
              (by omega) (by omega)
            have hposZ : 0 < regularBessenrodtOnoDiscr k x y :=
              Int.cast_pos.mp (hrhs.trans hfin)
            rwa [satisfiesBessenrodtOno_iff_discr_pos, ← regularBessenrodtOnoDiscr_def]
  exact hmain (a + b) a b rfl ha hb hsum

/-! ### 2. Direct inductive proofs of Bessenrodt--Ono positivity for $k = 3$ and $k = 2$ -/

private lemma regularRightTerm_ge_neg {k a b l M : ℕ} (hl1 : 1 ≤ l) (hla : l ≤ a)
    (hM : regularCount k (a + b - l) ≤ M) :
    -(M : ℝ) * (1 + Real.log (2 * (a : ℝ))) ≤ regularRightTerm k a b l := by
  rw [regularRightTerm_def]
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfirst_nn : 0 ≤ (regularDivisorSum k l : ℝ) / (a : ℝ) *
      (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) := by positivity
  have hg_le := regularDivisorSum_le_mul_one_add_log k hl1
  have hlog_l_nn : 0 ≤ 1 + Real.log (l : ℝ) := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr hl1)]
  have hlog_le := one_add_log_le_two_mul hl1 (by omega : l ≤ 2 * a)
  have hlog_2a_pos := one_add_log_two_mul_pos (hl1.trans hla)
  have hl_le_ab : (l : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hdiv_le : (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) ≤
      1 + Real.log (2 * (a : ℝ)) := by
    rw [div_le_iff₀ hab_pos]
    have h1 := mul_le_mul hl_le_ab hlog_le hlog_l_nn (le_of_lt hab_pos)
    linarith
  have hp_le : (regularCount k (a + b - l) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
  have hprod_le := mul_le_mul hdiv_le hp_le (Nat.cast_nonneg _) (le_of_lt hlog_2a_pos)
  linarith

private lemma sum_regularRightTerm_ge_neg {k a b u v N M : ℕ}
    (ha1 : 1 ≤ a) (hu : 1 ≤ u) (hv : v ≤ a) (hcard : v + 1 - u ≤ N)
    (hM : ∀ l ∈ Finset.Icc u v, regularCount k (a + b - l) ≤ M) :
    -((N : ℝ) * (M : ℝ)) * (1 + Real.log (2 * (a : ℝ))) ≤
      ∑ l ∈ Finset.Icc u v, regularRightTerm k a b l := by
  have hlog_pos := one_add_log_two_mul_pos ha1
  have hterm : ∀ l ∈ Finset.Icc u v,
      -(M : ℝ) * (1 + Real.log (2 * (a : ℝ))) ≤ regularRightTerm k a b l := fun l hl ↦ by
    have hl_mem := Finset.mem_Icc.mp hl
    exact regularRightTerm_ge_neg (hu.trans hl_mem.1) (hl_mem.2.trans hv) (hM l hl)
  have hcardR : (#(Finset.Icc u v) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast hcard
  have hneg : -(M : ℝ) * (1 + Real.log (2 * (a : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg M)) (le_of_lt hlog_pos)
  calc -((N : ℝ) * (M : ℝ)) * (1 + Real.log (2 * (a : ℝ)))
      = (N : ℝ) * (-(M : ℝ) * (1 + Real.log (2 * (a : ℝ)))) := by ring
    _ ≤ (#(Finset.Icc u v) : ℝ) * (-(M : ℝ) * (1 + Real.log (2 * (a : ℝ)))) :=
        mul_le_mul_of_nonpos_right hcardR hneg
    _ = ∑ _l ∈ Finset.Icc u v, -(M : ℝ) * (1 + Real.log (2 * (a : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ Finset.Icc u v, regularRightTerm k a b l := Finset.sum_le_sum hterm

/-- For all integers $a, b \ge 2$ with $a + b \ge 17$, the $3$-regular partition function satisfies
the Bessenrodt--Ono inequality $p_3(a + b) < p_3(a)\,p_3(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_three {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : 17 ≤ a + b) :
    SatisfiesBessenrodtOno (regularCount 3) a b := by
  have hmain : ∀ n : ℕ, ∀ x y : ℕ, x + y = n → 2 ≤ x → 2 ≤ y → 17 ≤ n →
      SatisfiesBessenrodtOno (regularCount 3) x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hxy hx hy hn17
      wlog hxy_le : y ≤ x generalizing x y
      · exact (this y x (by omega) hy hx (by omega)).symm
      by_cases hn144 : n ≤ 144
      · exact satisfiesBessenrodtOno_regularCount_three_of_sum_Icc hx hy
          (hxy ▸ hn17) (hxy ▸ hn144)
      · have hx73 : 73 ≤ x := by omega
        let l₀ := x - max (16 - y) 1
        have hl₀_ge2 : 2 ≤ l₀ := by dsimp [l₀]; omega
        have hl₀_le : l₀ ≤ x - 1 := by dsimp [l₀]; omega
        have hsplit : regularRightSum 3 x y =
            regularRightSum1 3 x y +
              (∑ l ∈ Finset.Icc 2 (l₀ - 1), regularRightTerm 3 x y l) +
              (∑ l ∈ Finset.Icc l₀ (x - 2), regularRightTerm 3 x y l) +
              regularRightSum32 3 x y + regularRightSum33 3 x y := by
          rw [regularRightSum_def, regularRightSum1_def, regularRightSum32_def,
            regularRightSum33_def,
            sum_Icc_split _ (by decide : 1 ≤ 1 + 1) (by omega : 1 ≤ x),
            sum_Icc_split _ (by omega : 2 ≤ (l₀ - 1) + 1) (by omega : l₀ - 1 ≤ x),
            show l₀ - 1 + 1 = l₀ by omega,
            sum_Icc_split _ (by omega : l₀ ≤ (x - 2) + 1) (by omega : x - 2 ≤ x),
            show x - 2 + 1 = x - 1 by omega,
            sum_Icc_split _ (by omega : x - 1 ≤ (x - 1) + 1) (by omega : x - 1 ≤ x),
            show x - 1 + 1 = x by omega]
          ring
        have hbo1 : SatisfiesBessenrodtOno (regularCount 3) (x - 1) y :=
          ih (x - 1 + y) (by omega) (x - 1) y rfl (by omega) hy (by omega)
        have hR2_nn : 0 ≤ ∑ l ∈ Finset.Icc 2 (l₀ - 1), regularRightTerm 3 x y l := by
          refine Finset.sum_nonneg fun l hl ↦ ?_
          have hl_mem := Finset.mem_Icc.mp hl
          have hbo_l : SatisfiesBessenrodtOno (regularCount 3) (x - l) y :=
            ih (x - l + y) (by dsimp [l₀] at hl_mem; omega) (x - l) y rfl
              (by dsimp [l₀] at hl_mem; omega) hy (by dsimp [l₀] at hl_mem; omega)
          exact regularRightTerm_nonneg (by omega) (by omega) hbo_l
        have hL := regularLeftSum_gt_two_mul (by decide : 2 ≤ 3) (by omega : 1 ≤ x) hy hxy_le
        have hR1 := regularRightSum1_gt (by decide : 2 ≤ 3) hy hxy_le hbo1
        have h32 := regularRightSum32_gt_two_mul (by decide : 2 ≤ 3) (by omega : 2 ≤ x)
          (by omega : 1 ≤ y)
        have h33 := regularRightSum33_nonneg 3 x y
        have hlog_pos := one_add_log_two_mul_pos (by omega : 1 ≤ x)
        by_cases hx130 : x ≤ 130
        · have hy15 : 15 ≤ y := by omega
          have hl₀_eq : l₀ = x - 1 := by dsimp [l₀]; omega
          have hmid_zero : (∑ l ∈ Finset.Icc l₀ (x - 2), regularRightTerm 3 x y l) = 0 := by
            rw [hl₀_eq, Finset.Icc_eq_empty (by omega : ¬ x - 1 ≤ x - 2), Finset.sum_empty]
          have hyR : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr (by omega)
          have hcoef := mul_le_mul_of_nonneg_right
            (show (y : ℝ) + 1 ≤ 2 * (y : ℝ) by linarith)
            (show 0 ≤ (regularCount 3 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) by positivity)
          have hdiscr : -2 * (y : ℝ) * (regularCount 3 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) +
              (y : ℝ) / (2 * (x : ℝ) ^ 2) * (regularCount 3 (x - 1) : ℝ) *
                (regularCount 3 y : ℝ) < (regularBessenrodtOnoDiscr 3 x y : ℝ) := by
            rw [realCast_regularBessenrodtOnoDiscr_eq_add (by decide) (by omega) (by omega),
              hsplit, hmid_zero]
            linarith
          have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
          have hquad : 40 * (x : ℝ) ^ 2 < (regularCount 3 (x - 1) : ℝ) := by
            exact_mod_cast forty_mul_sq_lt_regularCount_three hx73 hx130
          refine satisfiesBessenrodtOno_of_discr_gt (C := 2) (by decide) (by omega) (by omega)
            hdiscr ?_
          have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        · have hmid_ge : -((13 : ℝ) * (89 : ℝ)) * (1 + Real.log (2 * (x : ℝ))) ≤
              ∑ l ∈ Finset.Icc l₀ (x - 2), regularRightTerm 3 x y l := by
            refine sum_regularRightTerm_ge_neg (by omega) (by omega) (by omega)
              (by dsimp [l₀]; omega) fun l hl ↦ ?_
            have hl_mem := Finset.mem_Icc.mp hl
            have habl : x + y - l ≤ 16 := by dsimp [l₀] at hl_mem; omega
            exact (monotone_regularCount (by decide : 2 ≤ 3) habl).trans_eq regularCount_three_16
          have hp3_two : regularCount 3 2 = 2 := by
            rw [regularCount_two (by decide : 2 ≤ 3), ite_eq_right (by decide : ¬ 3 = 2)]
          have hpb_ge2 : (2 : ℝ) ≤ (regularCount 3 y : ℝ) := by
            exact_mod_cast hp3_two.symm.trans_le (monotone_regularCount (by decide : 2 ≤ 3) hy)
          have hy_ge2 : (2 : ℝ) ≤ (y : ℝ) := Nat.ofNat_le_cast.mpr hy
          have hcoef := mul_le_mul_of_nonneg_right
            (show (13 : ℝ) * 89 + (y : ℝ) * (regularCount 3 y : ℝ) +
              (regularCount 3 y : ℝ) ≤ 292 * (y : ℝ) * (regularCount 3 y : ℝ) by nlinarith)
            (le_of_lt hlog_pos)
          have hdiscr : -292 * (y : ℝ) * (regularCount 3 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) +
              (y : ℝ) / (2 * (x : ℝ) ^ 2) * (regularCount 3 (x - 1) : ℝ) *
                (regularCount 3 y : ℝ) < (regularBessenrodtOnoDiscr 3 x y : ℝ) := by
            rw [realCast_regularBessenrodtOnoDiscr_eq_add (by decide) (by omega) (by omega),
              hsplit]
            linarith
          refine satisfiesBessenrodtOno_of_discr_gt (C := 292) (by decide) (by omega) (by omega)
            hdiscr ?_
          by_cases hx1999 : x ≤ 1999
          · have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
            have hquad : 5840 * (x : ℝ) ^ 2 < (regularCount 3 (x - 1) : ℝ) := by
              exact_mod_cast five_eighty_four_ten_mul_sq_lt_regularCount_three
                (by omega) (by omega)
            have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
            nlinarith
          · have hexp1 := five_eighty_four_mul_sq_mul_one_add_log_lt_two_rpow
              (by omega : 2000 ≤ x)
            have hexp2 := two_rpow_sqrt_lt_regularCount (by decide : 2 ≤ 3) (x - 1)
            linarith
  exact hmain (a + b) a b rfl ha hb hsum

private lemma regularRightTerm_two_sub_two_gt {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) :
    -3 * (regularCount 2 b : ℝ) * (1 + Real.log (2 * (a : ℝ))) <
      regularRightTerm 2 a b (a - 2) := by
  rw [regularRightTerm_def, show a - (a - 2) = 2 by omega, show a + b - (a - 2) = b + 2 by omega]
  have hp2_2 : regularCount 2 2 = 1 := by
    rw [regularCount_two (le_refl 2), ite_eq_left rfl]
  rw [hp2_2, Nat.cast_one, mul_one]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_pos : (0 : ℝ) < (regularDivisorSum 2 (a - 2) : ℝ) :=
    Nat.cast_pos.mpr (one_le_regularDivisorSum (le_refl 2) (by omega))
  have hpb_pos : (0 : ℝ) < (regularCount 2 b : ℝ) :=
    Nat.cast_pos.mpr (regularCount_pos (le_refl 2) b)
  have hfour : (regularCount 2 (b + 2) : ℝ) ≤ 4 * (regularCount 2 b : ℝ) := by
    exact_mod_cast regularCount_add_two_le_four_mul (le_refl 2) hb
  have hdiv_lt : (regularDivisorSum 2 (a - 2) : ℝ) / ((a + b : ℕ) : ℝ) <
      (regularDivisorSum 2 (a - 2) : ℝ) / (a : ℝ) :=
    div_lt_div_of_pos_left hg_pos ha_pos (Nat.cast_lt.mpr (by omega : a < a + b))
  have hsub_lt : (regularDivisorSum 2 (a - 2) : ℝ) / ((a + b : ℕ) : ℝ) *
        (regularCount 2 (b + 2) : ℝ) <
      (regularDivisorSum 2 (a - 2) : ℝ) / (a : ℝ) * (4 * (regularCount 2 b : ℝ)) :=
    (mul_le_mul_of_nonneg_left hfour (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hdiv_lt (by positivity))
  have hg_le := regularDivisorSum_le_mul_one_add_log 2 (by omega : 1 ≤ a - 2)
  have hlog_nn : 0 ≤ 1 + Real.log ((a - 2 : ℕ) : ℝ) := by
    linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ a - 2))]
  have hlog_le := one_add_log_le_two_mul (by omega : 1 ≤ a - 2) (by omega : a - 2 ≤ 2 * a)
  have hg_div_le : (regularDivisorSum 2 (a - 2) : ℝ) / (a : ℝ) ≤
      1 + Real.log (2 * (a : ℝ)) := by
    rw [div_le_iff₀ ha_pos]
    have h1 := mul_le_mul (Nat.cast_le.mpr (by omega : a - 2 ≤ a)) hlog_le hlog_nn
      (le_of_lt ha_pos)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hg_div_le (show 0 ≤ 3 * (regularCount 2 b : ℝ) by
    positivity)
  linarith

/-- For all integers $a, b \ge 3$ with $a + b \ge 22$, the $2$-regular partition function satisfies
the Bessenrodt--Ono inequality $p_2(a + b) < p_2(a)\,p_2(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_two {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hsum : 22 ≤ a + b) :
    SatisfiesBessenrodtOno (regularCount 2) a b := by
  have hp2_3 : regularCount 2 3 = 2 := by
    rw [regularCount_eq_weightedPartitionCompute]; decide
  have hmain : ∀ n : ℕ, ∀ x y : ℕ, x + y = n → 3 ≤ x → 3 ≤ y → 22 ≤ n →
      SatisfiesBessenrodtOno (regularCount 2) x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hxy hx hy hn22
      wlog hxy_le : y ≤ x generalizing x y
      · exact (this y x (by omega) hy hx (by omega)).symm
      by_cases hn212 : n ≤ 212
      · exact satisfiesBessenrodtOno_regularCount_two_of_sum_Icc hx hy
          (hxy ▸ hn22) (hxy ▸ hn212)
      · have hx107 : 107 ≤ x := by omega
        let l₀ := x - max (21 - y) 2
        have hl₀_ge2 : 2 ≤ l₀ := by dsimp [l₀]; omega
        have hl₀_le : l₀ ≤ x - 2 := by dsimp [l₀]; omega
        have hsplit : regularRightSum 2 x y =
            regularRightSum1 2 x y +
              (∑ l ∈ Finset.Icc 2 (l₀ - 1), regularRightTerm 2 x y l) +
              (∑ l ∈ Finset.Icc l₀ (x - 3), regularRightTerm 2 x y l) +
              regularRightTerm 2 x y (x - 2) +
              regularRightSum32 2 x y + regularRightSum33 2 x y := by
          rw [regularRightSum_def,
            sum_Icc_split _ (by decide : 1 ≤ 1 + 1) (by omega : 1 ≤ x),
            sum_Icc_split _ (by omega : 2 ≤ (l₀ - 1) + 1) (by omega : l₀ - 1 ≤ x),
            show l₀ - 1 + 1 = l₀ by omega,
            sum_Icc_split _ (by omega : l₀ ≤ (x - 3) + 1) (by omega : x - 3 ≤ x),
            show x - 3 + 1 = x - 2 by omega,
            sum_Icc_split _ (by omega : x - 2 ≤ (x - 2) + 1) (by omega : x - 2 ≤ x),
            Finset.Icc_self (x - 2), Finset.sum_singleton,
            show x - 2 + 1 = x - 1 by omega,
            sum_Icc_split _ (by omega : x - 1 ≤ (x - 1) + 1) (by omega : x - 1 ≤ x),
            show x - 1 + 1 = x by omega,
            ← regularRightSum1_def, ← regularRightSum32_def, ← regularRightSum33_def]
          ring
        have hbo1 : SatisfiesBessenrodtOno (regularCount 2) (x - 1) y :=
          ih (x - 1 + y) (by omega) (x - 1) y rfl (by omega) hy (by omega)
        have hR2_nn : 0 ≤ ∑ l ∈ Finset.Icc 2 (l₀ - 1), regularRightTerm 2 x y l := by
          refine Finset.sum_nonneg fun l hl ↦ ?_
          have hl_mem := Finset.mem_Icc.mp hl
          have hbo_l : SatisfiesBessenrodtOno (regularCount 2) (x - l) y :=
            ih (x - l + y) (by dsimp [l₀] at hl_mem; omega) (x - l) y rfl
              (by dsimp [l₀] at hl_mem; omega) hy (by dsimp [l₀] at hl_mem; omega)
          exact regularRightTerm_nonneg (by omega) (by omega) hbo_l
        have hL := regularLeftSum_gt_two_mul (le_refl 2) (by omega : 1 ≤ x)
          (by omega : 2 ≤ y) hxy_le
        have hR1 := regularRightSum1_gt (le_refl 2) (by omega : 2 ≤ y) hxy_le hbo1
        have hx2_gt := regularRightTerm_two_sub_two_gt hx (by omega : 1 ≤ y)
        have h32 := regularRightSum32_gt_two_mul (le_refl 2) (by omega : 2 ≤ x) (by omega : 1 ≤ y)
        have h33 := regularRightSum33_nonneg 2 x y
        have hlog_pos := one_add_log_two_mul_pos (by omega : 1 ≤ x)
        by_cases hx193 : x ≤ 193
        · have hy20 : 20 ≤ y := by omega
          have hl₀_eq : l₀ = x - 2 := by dsimp [l₀]; omega
          have hmid_zero : (∑ l ∈ Finset.Icc l₀ (x - 3), regularRightTerm 2 x y l) = 0 := by
            rw [hl₀_eq, Finset.Icc_eq_empty (by omega : ¬ x - 2 ≤ x - 3), Finset.sum_empty]
          have hyR : (2 : ℝ) ≤ (y : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
          have hcoef := mul_le_mul_of_nonneg_right
            (show (y : ℝ) + 4 ≤ 3 * (y : ℝ) by linarith)
            (show 0 ≤ (regularCount 2 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) by positivity)
          have hdiscr : -3 * (y : ℝ) * (regularCount 2 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) +
              (y : ℝ) / (2 * (x : ℝ) ^ 2) * (regularCount 2 (x - 1) : ℝ) *
                (regularCount 2 y : ℝ) < (regularBessenrodtOnoDiscr 2 x y : ℝ) := by
            rw [realCast_regularBessenrodtOnoDiscr_eq_add (by decide) (by omega) (by omega),
              hsplit, hmid_zero]
            linarith
          have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
          have hquad : 60 * (x : ℝ) ^ 2 < (regularCount 2 (x - 1) : ℝ) := by
            exact_mod_cast sixty_mul_sq_lt_regularCount_two hx107 hx193
          refine satisfiesBessenrodtOno_of_discr_gt (C := 3) (le_refl 2) (by omega) (by omega)
            hdiscr ?_
          have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        · have hmid_ge : -((16 : ℝ) * (76 : ℝ)) * (1 + Real.log (2 * (x : ℝ))) ≤
              ∑ l ∈ Finset.Icc l₀ (x - 3), regularRightTerm 2 x y l := by
            refine sum_regularRightTerm_ge_neg (by omega) (by omega) (by omega)
              (by dsimp [l₀]; omega) fun l hl ↦ ?_
            have hl_mem := Finset.mem_Icc.mp hl
            have habl : x + y - l ≤ 21 := by dsimp [l₀] at hl_mem; omega
            exact (monotone_regularCount (le_refl 2) habl).trans_eq regularCount_two_21
          have hpb_ge2 : (2 : ℝ) ≤ (regularCount 2 y : ℝ) := by
            exact_mod_cast hp2_3.symm.trans_le (monotone_regularCount (le_refl 2) hy)
          have hy_ge3 : (3 : ℝ) ≤ (y : ℝ) := Nat.ofNat_le_cast.mpr hy
          have hcoef := mul_le_mul_of_nonneg_right
            (show (16 : ℝ) * 76 + (y : ℝ) * (regularCount 2 y : ℝ) +
              4 * (regularCount 2 y : ℝ) ≤ 231 * (y : ℝ) * (regularCount 2 y : ℝ) by nlinarith)
            (le_of_lt hlog_pos)
          have hdiscr : -231 * (y : ℝ) * (regularCount 2 y : ℝ) * (1 + Real.log (2 * (x : ℝ))) +
              (y : ℝ) / (2 * (x : ℝ) ^ 2) * (regularCount 2 (x - 1) : ℝ) *
                (regularCount 2 y : ℝ) < (regularBessenrodtOnoDiscr 2 x y : ℝ) := by
            rw [realCast_regularBessenrodtOnoDiscr_eq_add (by decide) (by omega) (by omega),
              hsplit]
            linarith
          refine satisfiesBessenrodtOno_of_discr_gt (C := 231) (le_refl 2) (by omega) (by omega)
            hdiscr ?_
          by_cases hx1999 : x ≤ 1999
          · have hlog10 := one_add_log_two_mul_lt_ten (by omega : 1 ≤ x) (by omega : x ≤ 2500)
            have hquad : 4620 * (x : ℝ) ^ 2 < (regularCount 2 (x - 1) : ℝ) := by
              exact_mod_cast four_sixty_two_ten_mul_sq_lt_regularCount_two
                (by omega) (by omega)
            have hx_sq : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
            nlinarith
          · have hexp1 := five_eighty_four_mul_sq_mul_one_add_log_lt_two_rpow
              (by omega : 2000 ≤ x)
            have hexp2 := two_rpow_sqrt_lt_regularCount (le_refl 2) (x - 1)
            have hx_sq_log : 0 ≤ (x : ℝ) ^ 2 * (1 + Real.log (2 * (x : ℝ))) :=
              mul_nonneg (sq_nonneg _) (le_of_lt hlog_pos)
            nlinarith
  exact hmain (a + b) a b rfl ha hb hsum

/-! ### 3. Complete $k$-regular Bessenrodt--Ono classification for $k \ge 2$ -/

private lemma mem_regularEqTable_bounds {k : ℕ} (p : ℕ × ℕ) (hk : 2 ≤ k)
    (h : p ∈ regularEqTable k) :
    1 < p.1 ∧ p.1 ≤ p.2 ∧
      (k = 2 → 3 ≤ p.1 ∧ p.1 + p.2 ≤ 21) ∧
      (k = 3 → p.1 + p.2 ≤ 16) ∧
      (4 ≤ k → p.1 + p.2 ≤ 9) := by
  rcases p with ⟨a, b⟩
  by_cases hk10 : 10 ≤ k
  · rw [regularEqTable_of_ge_ten hk10, mem_partitionEqTable] at h
    simp only [Prod.mk.injEq] at h; omega
  · interval_cases k
    · simp only [regularEqTable_two, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_three, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_four, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_five, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_six, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_seven, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_eight, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega
    · simp only [regularEqTable_nine, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq] at h; omega

private lemma mem_regularLtTable_bounds {k : ℕ} (p : ℕ × ℕ) (hk : 2 ≤ k)
    (h : p ∈ regularLtTable k) :
    1 < p.1 ∧ p.1 ≤ p.2 ∧
      (k = 2 → p.1 ≠ 2 → 3 ≤ p.1 ∧ p.1 + p.2 ≤ 21) ∧
      (k = 3 → p.1 + p.2 ≤ 16) ∧
      (4 ≤ k → p.1 + p.2 ≤ 9) := by
  rcases p with ⟨a, b⟩
  by_cases hk10 : 10 ≤ k
  · rw [regularLtTable_of_ge_ten hk10, mem_partitionLtTable] at h
    simp only [Prod.mk.injEq] at h; omega
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · simp only [regularLtTable_two, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq] at h
      omega
    · interval_cases k
      · simp only [regularLtTable_three, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_four, Set.mem_singleton_iff, Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_five, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_six, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_seven, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_eight, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega
      · simp only [regularLtTable_nine, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega

/-- Complete classification of the $k$-regular Bessenrodt--Ono equality exception set: for every
modulus $k \ge 2$, `regularEqSet k = regularEqTable k`. -/
theorem regularEqSet_eq_regularEqTable {k : ℕ} (hk : 2 ≤ k) :
    regularEqSet k = regularEqTable k := by
  ext ⟨a, b⟩
  by_cases hdom : 1 < a ∧ a ≤ b
  · obtain ⟨ha, hab⟩ := hdom
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with ha2 | ha3
      · subst ha2
        exact iff_of_false (two_pair_notMem_regularEqSet_two b) fun htab ↦ by
          have hbnd := (mem_regularEqTable_bounds (2, b) (le_refl 2) htab).2.2.1 rfl; omega
      · by_cases hsum : a + b ≤ 21
        · exact mem_regularEqSet_two_iff_table_of_add_le_21 ha3 hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_two ha3
            ((Nat.succ_le_of_lt ha3).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularEqSet 2 := by
            rw [regularEqSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).1
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularEqTable_bounds (a, b) (le_refl 2) htab).2.2.1 rfl; omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
      · by_cases hsum : a + b ≤ 16
        · exact mem_regularEqSet_three_iff_table_of_add_le_16 ha hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_three ha
            ((Nat.succ_le_of_lt ha).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularEqSet 3 := by
            rw [regularEqSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).1
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularEqTable_bounds (a, b) (by decide : 2 ≤ 3) htab).2.2.2.1 rfl
            omega
      · have hk4' : 4 ≤ k := Nat.succ_le_of_lt hk4
        by_cases hsum : a + b ≤ 9
        · exact mem_regularEqSet_iff_table_of_add_le_nine hk4' ha hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_of_ge_four hk4' ha
            ((Nat.succ_le_of_lt ha).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularEqSet k := by
            rw [regularEqSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).1
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularEqTable_bounds (a, b) hk htab).2.2.2.2 hk4'; omega
  · refine iff_of_false (fun hset ↦ hdom ⟨(mem_regularEqSet.mp hset).1,
      (mem_regularEqSet.mp hset).2.1⟩) (fun htab ↦ ?_)
    have hbnd := mem_regularEqTable_bounds (a, b) hk htab
    exact hdom ⟨hbnd.1, hbnd.2.1⟩

/-- Complete classification of the $k$-regular Bessenrodt--Ono strict-reverse exception set: for
every modulus $k \ge 2$, `regularLtSet k = regularLtTable k`. -/
theorem regularLtSet_eq_regularLtTable {k : ℕ} (hk : 2 ≤ k) :
    regularLtSet k = regularLtTable k := by
  ext ⟨a, b⟩
  by_cases hdom : 1 < a ∧ a ≤ b
  · obtain ⟨ha, hab⟩ := hdom
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with ha2 | ha3
      · subst ha2
        refine iff_of_true (two_pair_mem_regularLtSet_two hab) ?_
        rw [regularLtTable_two]; exact Or.inl ⟨rfl, hab⟩
      · by_cases hsum : a + b ≤ 21
        · exact mem_regularLtSet_two_iff_table_of_add_le_21 ha3 hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_two ha3
            ((Nat.succ_le_of_lt ha3).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularLtSet 2 := by
            rw [regularLtSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).2
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularLtTable_bounds (a, b) (le_refl 2) htab).2.2.1 rfl (by omega)
            omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
      · by_cases hsum : a + b ≤ 16
        · exact mem_regularLtSet_three_iff_table_of_add_le_16 ha hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_three ha
            ((Nat.succ_le_of_lt ha).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularLtSet 3 := by
            rw [regularLtSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).2
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularLtTable_bounds (a, b) (by decide : 2 ≤ 3) htab).2.2.2.1 rfl
            omega
      · have hk4' : 4 ≤ k := Nat.succ_le_of_lt hk4
        by_cases hsum : a + b ≤ 9
        · exact mem_regularLtSet_iff_table_of_add_le_nine hk4' ha hab hsum
        · have hbo := satisfiesBessenrodtOno_regularCount_of_ge_four hk4' ha
            ((Nat.succ_le_of_lt ha).trans hab) (by omega)
          have hnot_set : (a, b) ∉ regularLtSet k := by
            rw [regularLtSet_def]; exact ((satisfiesBessenrodtOno_iff_notMem ha hab).mp hbo).2
          exact iff_of_false hnot_set fun htab ↦ by
            have hbnd := (mem_regularLtTable_bounds (a, b) hk htab).2.2.2.2 hk4'; omega
  · refine iff_of_false (fun hset ↦ hdom ⟨(mem_regularLtSet.mp hset).1,
      (mem_regularLtSet.mp hset).2.1⟩) (fun htab ↦ ?_)
    have hbnd := mem_regularLtTable_bounds (a, b) hk htab
    exact hdom ⟨hbnd.1, hbnd.2.1⟩

/-- Complete ordered characterization of the Bessenrodt--Ono inequality for $k$-regular partitions:
for $k \ge 2$ and $1 < a \le b$, $p_k(a + b) < p_k(a)\,p_k(b)$ holds if and only if $(a, b)$ lies
in neither `regularEqTable k` nor `regularLtTable k`. -/
theorem satisfiesBessenrodtOno_regularCount_iff {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 < a) (hab : a ≤ b) :
    SatisfiesBessenrodtOno (regularCount k) a b ↔
      (a, b) ∉ regularEqTable k ∧ (a, b) ∉ regularLtTable k := by
  rw [satisfiesBessenrodtOno_iff_notMem ha hab, ← regularEqSet_def, ← regularLtSet_def,
    regularEqSet_eq_regularEqTable hk, regularLtSet_eq_regularLtTable hk]

/-- Symmetric characterization of the Bessenrodt--Ono inequality for $k$-regular partitions: for
$k \ge 2$ and $a, b \ge 2$, $p_k(a + b) < p_k(a)\,p_k(b)$ holds if and only if
$(\min(a, b), \max(a, b))$ lies in neither `regularEqTable k` nor `regularLtTable k`. -/
theorem satisfiesBessenrodtOno_regularCount_symm_iff {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    SatisfiesBessenrodtOno (regularCount k) a b ↔
      (min a b, max a b) ∉ regularEqTable k ∧ (min a b, max a b) ∉ regularLtTable k := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact satisfiesBessenrodtOno_regularCount_iff hk ha hab
  · rw [min_eq_right hba, max_eq_left hba, satisfiesBessenrodtOno_comm]
    exact satisfiesBessenrodtOno_regularCount_iff hk hb hba

/-! ### 4. Ordinary partition Bessenrodt--Ono classification and $k \ge 10$ stabilization -/

/-- Exact equality exception set for the ordinary partition function $p(n) = p_\infty(n)$:
`partitionEqSet = {(2, 6), (2, 7), (3, 4)}`. -/
theorem partitionEqSet_eq_partitionEqTable : partitionEqSet = partitionEqTable := by
  ext ⟨a, b⟩
  let k := max 10 (a + b + 1)
  have hk10 : 10 ≤ k := le_max_left 10 (a + b + 1)
  have hlt : a + b < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + b)) (le_max_right 10 _)
  rw [mem_partitionEqSet_iff_discr,
    ← regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt,
    ← mem_regularEqSet_iff_discr, regularEqSet_eq_regularEqTable (by omega),
    regularEqTable_of_ge_ten hk10]

/-- Exact strict-reverse exception set for the ordinary partition function $p(n) = p_\infty(n)$:
`partitionLtSet = {(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)}`. -/
theorem partitionLtSet_eq_partitionLtTable : partitionLtSet = partitionLtTable := by
  ext ⟨a, b⟩
  let k := max 10 (a + b + 1)
  have hk10 : 10 ≤ k := le_max_left 10 (a + b + 1)
  have hlt : a + b < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + b)) (le_max_right 10 _)
  rw [mem_partitionLtSet_iff_discr,
    ← regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt,
    ← mem_regularLtSet_iff_discr, regularLtSet_eq_regularLtTable (by omega),
    regularLtTable_of_ge_ten hk10]

/-- Characterization of the Bessenrodt--Ono inequality for the ordinary partition function
$p(n) = p_\infty(n)$: for $1 < a \le b$, $p(a + b) < p(a)\,p(b)$ holds if and only if $(a, b)$ lies
in neither `partitionEqTable` nor `partitionLtTable`. -/
theorem satisfiesBessenrodtOno_partitionCount_iff {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    SatisfiesBessenrodtOno partitionCount a b ↔
      (a, b) ∉ partitionEqTable ∧ (a, b) ∉ partitionLtTable := by
  rw [satisfiesBessenrodtOno_iff_notMem ha hab, ← partitionEqSet_def, ← partitionLtSet_def,
    partitionEqSet_eq_partitionEqTable, partitionLtSet_eq_partitionLtTable]

/-- For every modulus $k \ge 10$, the $k$-regular equality exception set stabilizes to the ordinary
partition equality exception set: $E_k = E_\infty$. -/
theorem regularEqSet_eq_partitionEqSet_of_ge_ten {k : ℕ} (hk : 10 ≤ k) :
    regularEqSet k = partitionEqSet := by
  rw [regularEqSet_eq_regularEqTable (by omega), regularEqTable_of_ge_ten hk,
    partitionEqSet_eq_partitionEqTable]

/-- For every modulus $k \ge 10$, the $k$-regular strict-reverse exception set stabilizes to the
ordinary partition strict-reverse exception set: $F_k = F_\infty$. -/
theorem regularLtSet_eq_partitionLtSet_of_ge_ten {k : ℕ} (hk : 10 ≤ k) :
    regularLtSet k = partitionLtSet := by
  rw [regularLtSet_eq_regularLtTable (by omega), regularLtTable_of_ge_ten hk,
    partitionLtSet_eq_partitionLtTable]

/-- Bidirectional stabilization characterization: for $k \ge 2$, the $k$-regular Bessenrodt--Ono
exception sets satisfy $E_k = E_\infty$ and $F_k = F_\infty$ if and only if $k \ge 10$. -/
theorem regularEqSet_and_regularLtSet_eq_partition_iff {k : ℕ} (hk : 2 ≤ k) :
    regularEqSet k = partitionEqSet ∧ regularLtSet k = partitionLtSet ↔ 10 ≤ k := by
  constructor
  · rintro ⟨heq, _⟩
    rw [regularEqSet_eq_regularEqTable hk, partitionEqSet_eq_partitionEqTable] at heq
    by_contra hlt
    have hk9 : k ≤ 9 := by omega
    have h26 : (2, 6) ∈ partitionEqTable := by simp
    have h27 : (2, 7) ∈ partitionEqTable := by simp
    rw [← heq] at h26 h27
    interval_cases k <;> simp at h26 h27
  · exact fun hk10 ↦
      ⟨regularEqSet_eq_partitionEqSet_of_ge_ten hk10,
        regularLtSet_eq_partitionLtSet_of_ge_ten hk10⟩

/-! ### 5. Small-modulus $2 \le k \le 6$ classification, $(n_k, m_k)$ thresholds, and witnesses -/

/-- Bessenrodt--Ono classification for $k$-regular partitions in the small-modulus range
$2 \le k \le 6$: for $1 < a \le b$, $p_k(a + b) < p_k(a)\,p_k(b)$ holds if and only if $(a, b)$
lies in neither `regularEqTable k` nor `regularLtTable k`. -/
theorem satisfiesBessenrodtOno_beckwith_bessenrodt_iff {k a b : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (ha : 1 < a) (hab : a ≤ b) :
    SatisfiesBessenrodtOno (regularCount k) a b ↔
      (a, b) ∉ regularEqTable k ∧ (a, b) ∉ regularLtTable k := by
  interval_cases k <;> exact satisfiesBessenrodtOno_regularCount_iff (by decide) ha hab

/-- Threshold sufficiency for the $k$-regular Bessenrodt--Ono inequality in the small-modulus range
$2 \le k \le 6$: whenever $a, b \ge n_k$ (`beckwithBessenrodtN k`) and $a + b \ge m_k$
(`beckwithBessenrodtM k`), $p_k(a + b) < p_k(a)\,p_k(b)$ holds. -/
theorem satisfiesBessenrodtOno_of_ge_beckwithBessenrodt {k a b : ℕ}
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (ha : beckwithBessenrodtN k ≤ a) (hb : beckwithBessenrodtN k ≤ b)
    (hsum : beckwithBessenrodtM k ≤ a + b) :
    SatisfiesBessenrodtOno (regularCount k) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (by omega) (by omega)).symm
  have ha1 : 1 < a := by rw [beckwithBessenrodtN_def] at ha; split_ifs at ha <;> omega
  rw [satisfiesBessenrodtOno_beckwith_bessenrodt_iff hk2 hk6 ha1 hab]
  interval_cases k
  · simp only [beckwithBessenrodtN_two, beckwithBessenrodtM_two] at ha hsum
    exact ⟨fun h ↦ by
        have hbnd := (mem_regularEqTable_bounds (a, b) (le_refl 2) h).2.2.1 rfl; omega,
      fun h ↦ by
        have hbnd := (mem_regularLtTable_bounds (a, b) (le_refl 2) h).2.2.1 rfl (by omega); omega⟩
  · simp only [beckwithBessenrodtM_three] at hsum
    exact ⟨fun h ↦ by
        have hbnd := (mem_regularEqTable_bounds (a, b) (by decide) h).2.2.2.1 rfl; omega,
      fun h ↦ by have hbnd := (mem_regularLtTable_bounds (a, b) (by decide) h).2.2.2.1 rfl; omega⟩
  · simp only [beckwithBessenrodtM_four] at hsum
    exact ⟨fun h ↦ by
        simp only [regularEqTable_four, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega,
      fun h ↦ by simp only [regularLtTable_four, Set.mem_singleton_iff, Prod.mk.injEq] at h; omega⟩
  · simp only [beckwithBessenrodtM_five] at hsum
    exact ⟨fun h ↦ by
        simp only [regularEqTable_five, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega,
      fun h ↦ by
        simp only [regularLtTable_five, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega⟩
  · simp only [beckwithBessenrodtM_six] at hsum
    exact ⟨fun h ↦ by
        simp only [regularEqTable_six, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega,
      fun h ↦ by
        simp only [regularLtTable_six, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at h; omega⟩

/-- Concrete intended-domain witnesses across the Bessenrodt--Ono exception sets and sharp
positivity thresholds: $(4, 17) \in E_2$, $(2, 100) \in F_2$, $(2, 7) \in E_\infty \setminus E_9$
(and $(2, 7) \in E_7$, showing sharpness of $k \le 6$ for $m_k = 9$), $(3, 5) \in F_\infty$, and
strict Bessenrodt--Ono positivity at the threshold pairs for $k = 2, 3, 4, 10$ and $p_\infty$. -/
theorem regularBessenrodtOno_domain_witnesses :
    (4, 17) ∈ regularEqSet 2 ∧
      (2, 100) ∈ regularLtSet 2 ∧
      ((2, 7) ∈ partitionEqSet ∧ (2, 7) ∉ regularEqSet 9 ∧ (2, 7) ∈ regularEqSet 7) ∧
      (3, 5) ∈ partitionLtSet ∧
      SatisfiesBessenrodtOno (regularCount 2) 3 19 ∧
      SatisfiesBessenrodtOno (regularCount 3) 2 15 ∧
      (SatisfiesBessenrodtOno (regularCount 4) 2 8 ∧
        SatisfiesBessenrodtOno (regularCount 10) 2 8 ∧
        SatisfiesBessenrodtOno partitionCount 2 8) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [regularEqSet_eq_regularEqTable (le_refl 2)]; simp
  · exact two_pair_mem_regularLtSet_two (by decide)
  · rw [partitionEqSet_eq_partitionEqTable]; simp
  · rw [regularEqSet_eq_regularEqTable (by decide)]; simp
  · rw [regularEqSet_eq_regularEqTable (by decide)]; simp
  · rw [partitionLtSet_eq_partitionLtTable]; simp
  · exact satisfiesBessenrodtOno_regularCount_two (le_refl 3) (by decide) (by decide)
  · exact satisfiesBessenrodtOno_regularCount_three (le_refl 2) (by decide) (by decide)
  · exact satisfiesBessenrodtOno_regularCount_of_ge_four (le_refl 4) (le_refl 2) (by decide)
      (by decide)
  · exact satisfiesBessenrodtOno_regularCount_of_ge_four (by decide) (le_refl 2) (by decide)
      (by decide)
  · rw [satisfiesBessenrodtOno_partitionCount_iff (by decide) (by decide)]; simp

end Papers.arxiv_2406_10987
