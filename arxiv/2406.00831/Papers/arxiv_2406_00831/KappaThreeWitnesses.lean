module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaThreeContraction
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Numerical Witnesses and Table Errata for $\kappa = 3$

This module provides concrete numerical witnesses for Theorem 4.5 of
`arXiv:2406.00831v2`:

1. Two counterexamples to published table rows claiming $E_{i,j} < 1$:
   - Table 5 at $\lambda = 5$, $p_{-1} = p_1 = 0.35$;
   - Table 7 at $d = 5$, $p_{-1} = p_1 = 0.34$.
2. A positive intended-domain non-vacuity witness for `thm_kappa3`: the $10$-regular tree
   ($\chi = \delta_{10}$) at $(p_{-1}, p_0, p_1) = (0.35, 0.30, 0.35)$, where every $E_{i,j} < 1$
   and hence $d_{i,j} = 0$ for all $i, j \in \{1, 2\}$.

## Main declarations

- `Papers.arxiv_2406_00831.kappa3_poisson_5_35_E_gt_one`
- `Papers.arxiv_2406_00831.kappa3_dirac_5_34_E_gt_one`
- `Papers.arxiv_2406_00831.kappa3_dirac_10_35_drawProb_zero`

## Source correspondence

- `arXiv:2406.00831v2` §5.1 (Table 5 and Table 7).

## Formalization Notes

See `README.md#formalization-notes` (Item 3) regarding the numerical $E_{i,j}$ values in §5.1
(`kappa3_poisson_5_35_E_gt_one` and `kappa3_dirac_5_34_E_gt_one`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Generic 4-entry `kappa3E` bounding helpers and PGF derivative bounds -/

section Helpers

private lemma kappa3E_term_le {a b c c' d d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcc' : c ≤ c') (hd : 0 ≤ d) (hdd' : d ≤ d') :
    a * (b * c) * d ≤ a * (b * c') * d' :=
  mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc' hb) ha)
    hdd' hd (mul_nonneg ha (mul_nonneg hb (hc.trans hcc')))

private lemma kappa3E_gt_one_of_bounds (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {lo11 lo12 lo21 lo22 lg10 lg20 lg11 lg21 : ℝ}
    (hlo11 : 0 ≤ lo11) (hlo12 : 0 ≤ lo12) (hlo21 : 0 ≤ lo21) (hlo22 : 0 ≤ lo22)
    (hlg10 : 0 ≤ lg10) (hlg20 : 0 ≤ lg20) (hlg11 : 0 ≤ lg11) (hlg21 : 0 ≤ lg21)
    (ho11 : lo11 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)))
    (ho12 : lo12 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)))
    (ho21 : lo21 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)))
    (ho22 : lo22 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)))
    (hg10 : lg10 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1))
    (hg20 : lg20 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1))
    (hg11 : lg11 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1))
    (hg21 : lg21 ≤ derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1))
    (hE00 : 1 < p0 * (p0 * lg10) * lo11 + p0 * (pm1 * lg20) * lo12 +
      pm1 * (p0 * lg10) * lo21 + pm1 * (pm1 * lg20) * lo22)
    (hE01 : 1 < p0 * (p1 * lg10) * lo11 + p0 * (p0 * lg20) * lo12 +
      pm1 * (p1 * lg10) * lo21 + pm1 * (p0 * lg20) * lo22)
    (hE10 : 1 < p1 * (p0 * lg11) * lo11 + p1 * (pm1 * lg21) * lo12 +
      p0 * (p0 * lg11) * lo21 + p0 * (pm1 * lg21) * lo22)
    (hE11 : 1 < p1 * (p1 * lg11) * lo11 + p1 * (p0 * lg21) * lo12 +
      p0 * (p1 * lg11) * lo21 + p0 * (p0 * lg21) * lo22) :
    ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      1 < kappa3E χ pm1 p0 p1 i j := by
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 0
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Nat.zero_add,
      ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact hE00.trans_le (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp0 hp0 hlg10 hg10 hlo11 ho11)
        (kappa3E_term_le hp0 hpm1 hlg20 hg20 hlo12 ho12))
      (kappa3E_term_le hpm1 hp0 hlg10 hg10 hlo21 ho21))
      (kappa3E_term_le hpm1 hpm1 hlg20 hg20 hlo22 ho22))
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 1
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.zero_add, Nat.reduceAdd, ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact hE01.trans_le (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp0 hp1 hlg10 hg10 hlo11 ho11)
        (kappa3E_term_le hp0 hp0 hlg20 hg20 hlo12 ho12))
      (kappa3E_term_le hpm1 hp1 hlg10 hg10 hlo21 ho21))
      (kappa3E_term_le hpm1 hp0 hlg20 hg20 hlo22 ho22))
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 0
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.zero_add, Nat.reduceAdd, ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact hE10.trans_le (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp1 hp0 hlg11 hg11 hlo11 ho11)
        (kappa3E_term_le hp1 hpm1 hlg21 hg21 hlo12 ho12))
      (kappa3E_term_le hp0 hp0 hlg11 hg11 hlo21 ho21))
      (kappa3E_term_le hp0 hpm1 hlg21 hg21 hlo22 ho22))
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 1
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_one, Nat.reduceAdd,
      ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact hE11.trans_le (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp1 hp1 hlg11 hg11 hlo11 ho11)
        (kappa3E_term_le hp1 hp0 hlg21 hg21 hlo12 ho12))
      (kappa3E_term_le hp0 hp1 hlg11 hg11 hlo21 ho21))
      (kappa3E_term_le hp0 hp0 hlg21 hg21 hlo22 ho22))

private lemma kappa3E_lt_one_of_bounds (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    (hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {hi11 hi12 hi21 hi22 hg10 hg20 hg11 hg21 : ℝ}
    (ho11_mem : 1 - p1 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      p0 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1)
    (ho12_mem : 1 - p1 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      p0 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1)
    (ho21_mem : p0 + pm1 - p0 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      pm1 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1)
    (ho22_mem : p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
      pm1 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1) ∈ Icc (0 : ℝ) 1)
    (hg10_mem : 1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1)
    (hg20_mem : p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1 ∈ Icc (0 : ℝ) 1)
    (hg11_mem : 1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1)
    (hg21_mem : p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1 ∈ Icc (0 : ℝ) 1)
    (ho11 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) ≤ hi11)
    (ho12 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        p0 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) ≤ hi12)
    (ho21 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f1 χ p0 p1 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f1 χ p0 p1 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) ≤ hi21)
    (ho22 : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3f2 χ pm1 p0 (kappa3B21 χ p1) (kappa3B22 χ p1) -
        pm1 * kappa3f2 χ pm1 p0 (kappa3B11 χ pm1 p1) (kappa3B12 χ p1)) ≤ hi22)
    (hg10_le : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3A12 χ pm1 - p0 * kappa3A11 χ pm1) ≤ hg10)
    (hg20_le : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3A12 χ pm1 - pm1 * kappa3A11 χ pm1) ≤ hg20)
    (hg11_le : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (1 - p1 * kappa3A22 χ pm1 p1 - p0 * kappa3A21 χ pm1) ≤ hg11)
    (hg21_le : derivWithin (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1)
      (p0 + pm1 - p0 * kappa3A22 χ pm1 p1 - pm1 * kappa3A21 χ pm1) ≤ hg21)
    (hE00 : p0 * (p0 * hg10) * hi11 + p0 * (pm1 * hg20) * hi12 +
      pm1 * (p0 * hg10) * hi21 + pm1 * (pm1 * hg20) * hi22 < 1)
    (hE01 : p0 * (p1 * hg10) * hi11 + p0 * (p0 * hg20) * hi12 +
      pm1 * (p1 * hg10) * hi21 + pm1 * (p0 * hg20) * hi22 < 1)
    (hE10 : p1 * (p0 * hg11) * hi11 + p1 * (pm1 * hg21) * hi12 +
      p0 * (p0 * hg11) * hi21 + p0 * (pm1 * hg21) * hi22 < 1)
    (hE11 : p1 * (p1 * hg11) * hi11 + p1 * (p0 * hg21) * hi12 +
      p0 * (p1 * hg11) * hi21 + p0 * (p0 * hg21) * hi22 < 1) :
    ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      kappa3E χ pm1 p0 p1 i j < 1 := by
  have ho11_0 := derivWithin_pgf_Icc_nonneg χ hG ho11_mem
  have ho12_0 := derivWithin_pgf_Icc_nonneg χ hG ho12_mem
  have ho21_0 := derivWithin_pgf_Icc_nonneg χ hG ho21_mem
  have ho22_0 := derivWithin_pgf_Icc_nonneg χ hG ho22_mem
  have hg10_0 := derivWithin_pgf_Icc_nonneg χ hG hg10_mem
  have hg20_0 := derivWithin_pgf_Icc_nonneg χ hG hg20_mem
  have hg11_0 := derivWithin_pgf_Icc_nonneg χ hG hg11_mem
  have hg21_0 := derivWithin_pgf_Icc_nonneg χ hG hg21_mem
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 0
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Nat.zero_add,
      ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp0 hp0 hg10_0 hg10_le ho11_0 ho11)
        (kappa3E_term_le hp0 hpm1 hg20_0 hg20_le ho12_0 ho12))
      (kappa3E_term_le hpm1 hp0 hg10_0 hg10_le ho21_0 ho21))
      (kappa3E_term_le hpm1 hpm1 hg20_0 hg20_le ho22_0 ho22)).trans_lt hE00
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 0 1
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.zero_add, Nat.reduceAdd, ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp0 hp1 hg10_0 hg10_le ho11_0 ho11)
        (kappa3E_term_le hp0 hp0 hg20_0 hg20_le ho12_0 ho12))
      (kappa3E_term_le hpm1 hp1 hg10_0 hg10_le ho21_0 ho21))
      (kappa3E_term_le hpm1 hp0 hg20_0 hg20_le ho22_0 ho22)).trans_lt hE01
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 0
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Nat.zero_add, Nat.reduceAdd, ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp1 hp0 hg11_0 hg11_le ho11_0 ho11)
        (kappa3E_term_le hp1 hpm1 hg21_0 hg21_le ho12_0 ho12))
      (kappa3E_term_le hp0 hp0 hg11_0 hg11_le ho21_0 ho21))
      (kappa3E_term_le hp0 hpm1 hg21_0 hg21_le ho22_0 ho22)).trans_lt hE10
  · have hE := kappa3E_eq_sum_nonneg χ hpm1 hp0 hp1 hsum hG 1 1
    simp only [kappa3A_mat_apply, kappa3B_mat_apply, Fin.isValue, Fin.val_one, Nat.reduceAdd,
      ↓reduceIte, one_ne_zero] at hE
    rw [hE]
    exact (add_le_add (add_le_add
      (add_le_add (kappa3E_term_le hp1 hp1 hg11_0 hg11_le ho11_0 ho11)
        (kappa3E_term_le hp1 hp0 hg21_0 hg21_le ho12_0 ho12))
      (kappa3E_term_le hp0 hp1 hg11_0 hg11_le ho21_0 ho21))
      (kappa3E_term_le hp0 hp0 hg21_0 hg21_le ho22_0 ho22)).trans_lt hE11

private lemma derivWithin_pgf_Icc_poisson (r : ℝ≥0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure r))
      (Icc (0 : ℝ) 1) t = (r : ℝ) * Real.exp ((r : ℝ) * (t - 1)) := by
  have heq : TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure r) =
      fun x : ℝ ↦ Real.exp ((r : ℝ) * (x - 1)) :=
    funext (TauCeti.Probability.pgf_poissonMeasure r)
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp ((r : ℝ) * (x - 1)))
      ((r : ℝ) * Real.exp ((r : ℝ) * (t - 1))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).sub_const 1).const_mul (r : ℝ)).exp
  rw [heq]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma derivWithin_pgf_Icc_dirac (d : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (TauCeti.Probability.pgf id (Measure.dirac d)) (Icc (0 : ℝ) 1) t =
      (d : ℝ) * t ^ (d - 1) := by
  have heq : TauCeti.Probability.pgf id (Measure.dirac d) = fun x : ℝ ↦ x ^ d := by
    funext x; simp [TauCeti.Probability.pgf_def]
  rw [heq]
  exact (hasDerivAt_pow d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma exp_sub_one_pow5_ge {t t0 s0 lo : ℝ} (ht0 : 0 ≤ t0) (ht1 : t0 ≤ t) (ht2 : t ≤ 1)
    (hs0 : 0 ≤ s0)
    (hsum : s0 ≤ (∑ m ∈ Finset.range 6, (t0 - 1) ^ m / m.factorial) -
      |t0 - 1| ^ 6 * 7 / (Nat.factorial 6 * 6))
    (hlo : lo ≤ s0 ^ 5) :
    lo ≤ Real.exp (5 * (t - 1)) := by
  have hz : |t0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd := (abs_sub_le_iff.mp (Real.exp_bound hz (by decide : 0 < 6))).2
  have hs_le : s0 ≤ Real.exp (t0 - 1) := by
    refine hsum.trans ?_
    have hdiv : |t0 - 1| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) =
        |t0 - 1| ^ 6 * 7 / (Nat.factorial 6 * 6) := by norm_num; ring
    linarith [hbd, hdiv]
  have hp : lo ≤ Real.exp (t0 - 1) ^ 5 := hlo.trans (pow_le_pow_left₀ hs0 hs_le 5)
  rw [← Real.exp_nat_mul] at hp
  exact hp.trans (Real.exp_le_exp.mpr (by norm_num; linarith))

private lemma exp_sub_one_pow5_le {t t0 s0 hi : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ t0) (ht2 : t0 ≤ 1)
    (_hs0 : 0 ≤ s0)
    (hsum : (∑ m ∈ Finset.range 6, (t0 - 1) ^ m / m.factorial) +
      |t0 - 1| ^ 6 * 7 / (Nat.factorial 6 * 6) ≤ s0)
    (hhi : s0 ^ 5 ≤ hi) :
    Real.exp (5 * (t - 1)) ≤ hi := by
  have hz : |t0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd := (abs_sub_le_iff.mp (Real.exp_bound hz (by decide : 0 < 6))).1
  have hs_ge : Real.exp (t0 - 1) ≤ s0 := by
    have hdiv : |t0 - 1| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) =
        |t0 - 1| ^ 6 * 7 / (Nat.factorial 6 * 6) := by norm_num; ring
    linarith [hbd, hdiv, hsum]
  have hp : Real.exp (t0 - 1) ^ 5 ≤ hi :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hs_ge 5).trans hhi
  rw [← Real.exp_nat_mul] at hp
  exact (Real.exp_le_exp.mpr (by norm_num; linarith)).trans hp

private lemma dirac_deriv_ge {d : ℕ} {a : ℝ} (lo : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hlo0 : 0 ≤ lo)
    (hle : lo ≤ a) :
    (d : ℝ) * lo ^ (d - 1) ≤
      derivWithin (TauCeti.Probability.pgf id (Measure.dirac d)) (Icc (0 : ℝ) 1) a := by
  rw [derivWithin_pgf_Icc_dirac d ha]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo0 hle (d - 1)) (Nat.cast_nonneg d)

private lemma dirac_deriv_le {d : ℕ} {a : ℝ} (hi : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hle : a ≤ hi) :
    derivWithin (TauCeti.Probability.pgf id (Measure.dirac d)) (Icc (0 : ℝ) 1) a ≤
      (d : ℝ) * hi ^ (d - 1) := by
  rw [derivWithin_pgf_Icc_dirac d ha]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hle (d - 1)) (Nat.cast_nonneg d)

private lemma icc_comb1 (p0 p1 : ℝ) {x1 x2 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hs : p0 + p1 ≤ 1)
    (hx1 : x1 ∈ Icc (0 : ℝ) 1) (hx2 : x2 ∈ Icc (0 : ℝ) 1) :
    1 - p1 * x2 - p0 * x1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hx1.2, hx2.2], by nlinarith [hx1.1, hx2.1]⟩

private lemma icc_comb2 (pm1 p0 : ℝ) {x1 x2 : ℝ} (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hs : pm1 + p0 ≤ 1)
    (hx1 : x1 ∈ Icc (0 : ℝ) 1) (hx2 : x2 ∈ Icc (0 : ℝ) 1) :
    p0 + pm1 - p0 * x2 - pm1 * x1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hx1.2, hx2.2], by nlinarith [hx1.1, hx2.1]⟩

private lemma poisson5_deriv_ge {a t0 s0 lo : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (ht0 : 0 ≤ t0) (ht1 : t0 ≤ a) (hs0 : 0 ≤ s0)
    (hsum : s0 ≤ (∑ m ∈ Finset.range 6, (t0 - 1) ^ m / m.factorial) -
      |t0 - 1| ^ 6 * 7 / (Nat.factorial 6 * 6))
    (hlo : lo ≤ s0 ^ 5) :
    5 * lo ≤ derivWithin (TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure 5))
      (Icc (0 : ℝ) 1) a := by
  rw [derivWithin_pgf_Icc_poisson 5 ha]
  exact mul_le_mul_of_nonneg_left (exp_sub_one_pow5_ge ht0 ht1 ha.2 hs0 hsum hlo) (by norm_num)

end Helpers

/-! ### 2. Table errata (`Poisson(5)` and `Dirac(5)`) -/

section TableErrata

private lemma poisson5_box_bounds :
    let χ := ProbabilityTheory.poissonMeasure (5 : ℝ≥0)
    kappa3A11 χ (7 / 20) ≤ 1 / 25 ∧
    kappa3A12 χ (7 / 20) ≤ 1 / 25 ∧
    kappa3A21 χ (7 / 20) ≤ 1 / 100 ∧
    kappa3A22 χ (7 / 20) (7 / 20) ≤ 53 / 500 ∧
    kappa3f1 χ (3 / 10) (7 / 20) (kappa3B11 χ (7 / 20) (7 / 20)) (kappa3B12 χ (7 / 20)) ≤
      13 / 100 ∧
    kappa3f2 χ (7 / 20) (3 / 10) (kappa3B11 χ (7 / 20) (7 / 20)) (kappa3B12 χ (7 / 20)) ≤
      13 / 500 ∧
    kappa3f1 χ (3 / 10) (7 / 20) (kappa3B21 χ (7 / 20)) (kappa3B22 χ (7 / 20)) ≤ 289 / 500 ∧
    kappa3f2 χ (7 / 20) (3 / 10) (kappa3B21 χ (7 / 20)) (kappa3B22 χ (7 / 20)) ≤ 51 / 500 := by
  intro χ
  have hmem := kappa3A_B_mem_Icc χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA11_mem := hmem.1; have hB11_mem := hmem.2.2.2.2.1
  have hB12_mem := hmem.2.2.2.2.2.1; have hB21_mem := hmem.2.2.2.2.2.2.1
  have hGp : ∀ t : ℝ, TauCeti.Probability.pgf id χ t = Real.exp (5 * (t - 1)) :=
    TauCeti.Probability.pgf_poissonMeasure (5 : ℝ≥0)
  have hA11_lo : (19 : ℝ) / 500 ≤ kappa3A11 χ (7 / 20) := by
    rw [kappa3A11_def, hGp]
    exact exp_sub_one_pow5_ge (t0 := 7 / 20) (s0 := 13 / 25) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hA11_hi : kappa3A11 χ (7 / 20) ≤ 1 / 25 := by
    rw [kappa3A11_def, hGp]
    exact exp_sub_one_pow5_le (t0 := 7 / 20) (s0 := 131 / 250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hA12_hi : kappa3A12 χ (7 / 20) ≤ 1 / 25 := by
    rw [kappa3A12_def, ← kappa3A11_def χ (7 / 20)]; exact hA11_hi
  have hB21_lo : (43 : ℝ) / 250 ≤ kappa3B21 χ (7 / 20) := by
    rw [kappa3B21_def, hGp]
    exact exp_sub_one_pow5_ge (t0 := 13 / 20) (s0 := 88 / 125) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hB21_hi : kappa3B21 χ (7 / 20) ≤ 22 / 125 := by
    rw [kappa3B21_def, hGp]
    exact exp_sub_one_pow5_le (t0 := 13 / 20) (s0 := 353 / 500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg1mA_lo : (407 : ℝ) / 500 ≤ TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (7 / 20)) := by
    rw [hGp]
    exact exp_sub_one_pow5_ge (t0 := 24 / 25) (s0 := 24 / 25) (by norm_num) (by linarith [hA11_hi])
      (by linarith [hA11_mem.1]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg1mA_hi : TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (7 / 20)) ≤ 421 / 500 := by
    rw [hGp]
    exact exp_sub_one_pow5_le (t0 := 193 / 200) (s0 := 483 / 500) (by linarith [hA11_mem.2])
      (by linarith [hA11_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg1m65A_lo : (429 : ℝ) / 500 ≤
      TauCeti.Probability.pgf id χ (1 - (1 - 7 / 20) * kappa3A11 χ (7 / 20)) := by
    rw [hGp]
    exact exp_sub_one_pow5_ge (t0 := 97 / 100) (s0 := 97 / 100) (by norm_num)
      (by linarith [hA11_hi]) (by linarith [hA11_mem.1]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg65_1mA_lo : (73 : ℝ) / 500 ≤
      TauCeti.Probability.pgf id χ ((1 - 7 / 20) * (1 - kappa3A11 χ (7 / 20))) := by
    rw [hGp]
    exact exp_sub_one_pow5_ge (t0 := 31 / 50) (s0 := 341 / 500) (by norm_num)
      (by linarith [hA11_hi]) (by linarith [hA11_mem.1]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg1mB_hi : TauCeti.Probability.pgf id χ (1 - kappa3B21 χ (7 / 20)) ≤ 43 / 100 := by
    rw [hGp]
    exact exp_sub_one_pow5_le (t0 := 83 / 100) (s0 := 211 / 250) (by linarith [hB21_mem.2])
      (by linarith [hB21_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg35_1mB_lo : (13 : ℝ) / 500 ≤
      TauCeti.Probability.pgf id χ ((7 / 20) * (1 - kappa3B21 χ (7 / 20))) := by
    rw [hGp]
    exact exp_sub_one_pow5_ge (t0 := 57 / 200) (s0 := 61 / 125) (by norm_num)
      (by linarith [hB21_hi]) (by linarith [hB21_mem.1]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hg65_1mB_hi :
      TauCeti.Probability.pgf id χ ((1 - 7 / 20) * (1 - kappa3B21 χ (7 / 20))) ≤ 51 / 500 := by
    rw [hGp]
    exact exp_sub_one_pow5_le (t0 := 27 / 50) (s0 := 79 / 125) (by linarith [hB21_mem.2])
      (by linarith [hB21_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hA21_hi : kappa3A21 χ (7 / 20) ≤ 1 / 100 := by
    rw [kappa3A21_def, ← kappa3A11_def χ (7 / 20)]
    have h1 := mapsTo_pgf_Icc χ (x := 1 - (1 - 7 / 20) * kappa3A11 χ (7 / 20))
      ⟨by linarith [hA11_mem.2], by linarith [hA11_mem.1]⟩
    rw [hGp ((7 / 20) * _)]
    exact exp_sub_one_pow5_le (t0 := 1 / 20) (s0 := 97 / 250) (by linarith [h1.2])
      (by linarith [hg1m65A_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hA22_hi : kappa3A22 χ (7 / 20) (7 / 20) ≤ 53 / 500 := by
    rw [kappa3A22_def, ← kappa3A11_def χ (7 / 20), ← kappa3B21_def χ (7 / 20)]
    have hm1 := mapsTo_pgf_Icc χ (x := 1 - kappa3A11 χ (7 / 20))
      ⟨by linarith [hA11_mem.2], by linarith [hA11_mem.1]⟩
    have hm2 := mapsTo_pgf_Icc χ (x := (1 - 7 / 20) * (1 - kappa3A11 χ (7 / 20)))
      ⟨by linarith [hA11_mem.2], by linarith [hA11_mem.1]⟩
    have ht1 : TauCeti.Probability.pgf id χ
        ((7 / 20) * (1 - TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (7 / 20)))) ≤ 1 / 100 := by
      rw [hGp ((7 / 20) * _)]
      exact exp_sub_one_pow5_le (t0 := 7 / 100) (s0 := 99 / 250) (by linarith [hm1.2])
        (by linarith [hg1mA_lo]) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    let u3 : ℝ := (7 / 20) * (1 - kappa3B21 χ (7 / 20) -
      TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (7 / 20)) +
      TauCeti.Probability.pgf id χ ((1 - 7 / 20) * (1 - kappa3A11 χ (7 / 20))))
    have ht3 : (3 : ℝ) / 500 ≤ TauCeti.Probability.pgf id χ u3 := by
      rw [hGp u3]
      exact exp_sub_one_pow5_ge (t0 := 1 / 25) (s0 := 19 / 50) (by norm_num)
        (by dsimp only [u3]; linarith [hB21_hi, hg1mA_hi, hg65_1mA_lo])
        (by dsimp only [u3]; linarith [hB21_mem.1, hm1.1, hm2.2])
        (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    change _ + _ - TauCeti.Probability.pgf id χ u3 ≤ _
    linarith [ht1, hg65_1mB_hi, ht3]
  have hB11_lo : (211 : ℝ) / 500 ≤ kappa3B11 χ (7 / 20) (7 / 20) := by
    rw [kappa3B11_eq, ← kappa3A11_def χ (7 / 20), ← kappa3B21_def χ (7 / 20)]
    let t : ℝ := (1 - 7 / 20) * (1 - kappa3A11 χ (7 / 20)) + 7 / 20 -
      (7 / 20) * TauCeti.Probability.pgf id χ (1 - kappa3B21 χ (7 / 20)) +
      (7 / 20) * TauCeti.Probability.pgf id χ ((7 / 20) * (1 - kappa3B21 χ (7 / 20)))
    have ha_le1 : t ≤ 1 := by
      have hm_le := monotoneOn_pgf_Icc χ
        ⟨by linarith [hB21_mem.2], by linarith [hB21_mem.1]⟩
        ⟨by linarith [hB21_mem.2], by linarith [hB21_mem.1]⟩
        (show (7 / 20) * (1 - kappa3B21 χ (7 / 20)) ≤ 1 - kappa3B21 χ (7 / 20) by
          linarith [hB21_mem.2])
      dsimp only [t]; linarith [hA11_mem.1, hm_le]
    have ha_ge0 : (83 : ℝ) / 100 ≤ t := by
      dsimp only [t]; linarith [hA11_hi, hg1mB_hi, hg35_1mB_lo]
    change (211 : ℝ) / 500 ≤ TauCeti.Probability.pgf id χ t
    rw [hGp t]
    exact exp_sub_one_pow5_ge (t0 := 83 / 100) (s0 := 421 / 500) (by norm_num) ha_ge0 ha_le1
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hB12_lo : (407 : ℝ) / 500 ≤ kappa3B12 χ (7 / 20) := by
    rw [kappa3B12_def, ← kappa3B21_def χ (7 / 20)]
    have hm1 := mapsTo_pgf_Icc χ (x := (1 - 7 / 20) * (1 - kappa3B21 χ (7 / 20)))
      ⟨by linarith [hB21_mem.2], by linarith [hB21_mem.1]⟩
    rw [hGp (1 - (7 / 20) * _)]
    exact exp_sub_one_pow5_ge (t0 := 24 / 25) (s0 := 24 / 25) (by norm_num)
      (by linarith [hg65_1mB_hi]) (by linarith [hm1.1])
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hf1B1_hi :
      kappa3f1 χ (3 / 10) (7 / 20) (kappa3B11 χ (7 / 20) (7 / 20)) (kappa3B12 χ (7 / 20)) ≤
        13 / 100 := by
    rw [kappa3f1_def, hGp]
    exact exp_sub_one_pow5_le (t0 := 59 / 100) (s0 := 83 / 125)
      (by linarith [hB11_mem.2, hB12_mem.2]) (by linarith [hB11_lo, hB12_lo]) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hf2B1_hi :
      kappa3f2 χ (7 / 20) (3 / 10) (kappa3B11 χ (7 / 20) (7 / 20)) (kappa3B12 χ (7 / 20)) ≤
        13 / 500 := by
    rw [kappa3f2_def, hGp]
    exact exp_sub_one_pow5_le (t0 := 13 / 50) (s0 := 239 / 500)
      (by linarith [hB11_mem.2, hB12_mem.2]) (by linarith [hB11_lo, hB12_lo]) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hf1B2_hi :
      kappa3f1 χ (3 / 10) (7 / 20) (kappa3B21 χ (7 / 20)) (kappa3B22 χ (7 / 20)) ≤ 289 / 500 := by
    rw [kappa3f1_def, kappa3B22_def, ← kappa3B21_def χ (7 / 20), hGp]
    exact exp_sub_one_pow5_le (t0 := 89 / 100) (s0 := 112 / 125) (by linarith [hB21_mem.2])
      (by linarith [hB21_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hf2B2_hi :
      kappa3f2 χ (7 / 20) (3 / 10) (kappa3B21 χ (7 / 20)) (kappa3B22 χ (7 / 20)) ≤ 51 / 500 := by
    rw [kappa3f2_def, kappa3B22_def, ← kappa3B21_def χ (7 / 20), hGp]
    exact exp_sub_one_pow5_le (t0 := 27 / 50) (s0 := 79 / 125) (by linarith [hB21_mem.2])
      (by linarith [hB21_lo]) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  exact ⟨hA11_hi, hA12_hi, hA21_hi, hA22_hi, hf1B1_hi, hf2B1_hi, hf1B2_hi, hf2B2_hi⟩

/-- **Erratum witness for Table 5**: for $\chi = \mathrm{Poisson}(5)$ and
$(p_{-1}, p_0, p_1) = (0.35, 0.30, 0.35)$, every entry $E_{i,j}$ satisfies $1 < E_{i,j}$ (refuting
the published values $0.68, 0.773, 0.749, 0.851 < 1$). -/
theorem kappa3_poisson_5_35_E_gt_one :
    ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      1 < kappa3E (ProbabilityTheory.poissonMeasure 5) (7 / 20) (3 / 10) (7 / 20) i j := by
  let χ := ProbabilityTheory.poissonMeasure (5 : ℝ≥0)
  have hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) :=
    differentiableOn_pgf_Icc_of_integrable χ
      ((TauCeti.Probability.integrable_natCast_rpow_poissonMeasure 5 zero_le_one).congr
        (Filter.Eventually.of_forall fun k ↦ by simp))
  have hmem := kappa3A_B_mem_Icc χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA11_mem := hmem.1; have hA12_mem := hmem.2.1; have hA21_mem := hmem.2.2.1
  have hA22_mem := hmem.2.2.2.1; have hB11_mem := hmem.2.2.2.2.1; have hB12_mem := hmem.2.2.2.2.2.1
  have hB21_mem := hmem.2.2.2.2.2.2.1; have hB22_mem := hmem.2.2.2.2.2.2.2
  obtain ⟨hA11_hi, hA12_hi, hA21_hi, hA22_hi, hf1B1_hi, hf2B1_hi, hf1B2_hi, hf2B2_hi⟩ :=
    poisson5_box_bounds
  have hf1B1_0 : kappa3f1 χ (3 / 10) (7 / 20) (kappa3B11 χ (7 / 20) (7 / 20))
      (kappa3B12 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf2B1_0 : kappa3f2 χ (7 / 20) (3 / 10) (kappa3B11 χ (7 / 20) (7 / 20))
      (kappa3B12 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf1B2_0 : kappa3f1 χ (3 / 10) (7 / 20) (kappa3B21 χ (7 / 20))
      (kappa3B22 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  have hf2B2_0 : kappa3f2 χ (7 / 20) (3 / 10) (kappa3B21 χ (7 / 20))
      (kappa3B22 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  exact kappa3E_gt_one_of_bounds χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
    (lo11 := 5 * (73 / 250)) (lo12 := 5 * (79 / 100))
    (lo21 := 5 * (7 / 125)) (lo22 := 5 * (7 / 50))
    (lg10 := 5 * (429 / 500)) (lg20 := 5 * (73 / 500))
    (lg11 := 5 * (79 / 100)) (lg21 := 5 * (7 / 50))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (poisson5_deriv_ge (t0 := 151 / 200) (s0 := 391 / 500)
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0)
      (by norm_num) (by linarith [hf1B2_hi, hf1B1_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 191 / 200) (s0 := 477 / 500)
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0)
      (by norm_num) (by linarith [hf2B2_hi, hf2B1_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 43 / 100) (s0 := 141 / 250)
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0)
      (by norm_num) (by linarith [hf1B2_hi, hf1B1_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 61 / 100) (s0 := 169 / 250)
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0)
      (by norm_num) (by linarith [hf2B2_hi, hf2B1_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 97 / 100) (s0 := 97 / 100)
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem)
      (by norm_num) (by linarith [hA12_hi, hA11_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 31 / 50) (s0 := 341 / 500)
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem)
      (by norm_num) (by linarith [hA12_hi, hA11_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 191 / 200) (s0 := 477 / 500)
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem)
      (by norm_num) (by linarith [hA21_hi, hA22_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (poisson5_deriv_ge (t0 := 61 / 100) (s0 := 169 / 250)
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem)
      (by norm_num) (by linarith [hA21_hi, hA22_hi]) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Erratum witness for Table 7**: for $\chi = \delta_5$ and
$(p_{-1}, p_0, p_1) = (0.34, 0.32, 0.34)$, every entry $E_{i,j}$ satisfies $1 < E_{i,j}$ (refuting
the published values $0.901, 0.950, 0.884, 0.932 < 1$). -/
theorem kappa3_dirac_5_34_E_gt_one :
    ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      1 < kappa3E (Measure.dirac 5) (17 / 50) (8 / 25) (17 / 50) i j := by
  let χ : Measure ℕ := Measure.dirac 5
  have hGp : ∀ t : ℝ, TauCeti.Probability.pgf id χ t = t ^ 5 := fun t ↦ by
    simp [χ, TauCeti.Probability.pgf_def]
  have hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
    rw [show TauCeti.Probability.pgf id χ = fun t : ℝ ↦ t ^ 5 from funext hGp]
    exact (differentiable_pow 5).differentiableOn
  have hmem := kappa3A_B_mem_Icc χ (pm1 := 17 / 50) (p0 := 8 / 25) (p1 := 17 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA11_mem := hmem.1; have hA12_mem := hmem.2.1; have hA21_mem := hmem.2.2.1
  have hA22_mem := hmem.2.2.2.1; have hB11_mem := hmem.2.2.2.2.1; have hB12_mem := hmem.2.2.2.2.2.1
  have hB21_mem := hmem.2.2.2.2.2.2.1; have hB22_mem := hmem.2.2.2.2.2.2.2
  have hA11_lo : (1 : ℝ) / 250 ≤ kappa3A11 χ (17 / 50) := by rw [kappa3A11_def, hGp]; norm_num
  have hA11_hi : kappa3A11 χ (17 / 50) ≤ 1 / 200 := by rw [kappa3A11_def, hGp]; norm_num
  have hA12_hi : kappa3A12 χ (17 / 50) ≤ 1 / 200 := by
    rw [kappa3A12_def, ← kappa3A11_def χ (17 / 50)]; exact hA11_hi
  have hB21_lo : (1 : ℝ) / 8 ≤ kappa3B21 χ (17 / 50) := by rw [kappa3B21_def, hGp]; norm_num
  have hB21_hi : kappa3B21 χ (17 / 50) ≤ 13 / 100 := by rw [kappa3B21_def, hGp]; norm_num
  have hg1mA_lo : (39 : ℝ) / 40 ≤ TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (17 / 50)) := by
    rw [hGp]; exact le_trans (by norm_num : (39 : ℝ) / 40 ≤ (199 / 200 : ℝ) ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hA11_hi]) 5)
  have hg1mA_hi : TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (17 / 50)) ≤ 491 / 500 := by
    rw [hGp]; exact (pow_le_pow_left₀ (by linarith [hA11_mem.2])
      (show 1 - kappa3A11 χ (17 / 50) ≤ 249 / 250 by linarith [hA11_lo]) 5).trans (by norm_num)
  have hg1m65A_lo : (49 : ℝ) / 50 ≤
      TauCeti.Probability.pgf id χ (1 - (1 - 17 / 50) * kappa3A11 χ (17 / 50)) := by
    rw [hGp]; exact le_trans (by norm_num : (49 : ℝ) / 50 ≤ (9967 / 10000 : ℝ) ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hA11_hi]) 5)
  have hg65_1mA_lo : (3 : ℝ) / 25 ≤
      TauCeti.Probability.pgf id χ ((1 - 17 / 50) * (1 - kappa3A11 χ (17 / 50))) := by
    rw [hGp]; exact le_trans (by norm_num : (3 : ℝ) / 25 ≤ (6567 / 10000 : ℝ) ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hA11_hi]) 5)
  have hg1mB_hi : TauCeti.Probability.pgf id χ (1 - kappa3B21 χ (17 / 50)) ≤ 103 / 200 := by
    rw [hGp]; exact (pow_le_pow_left₀ (by linarith [hB21_mem.2])
      (show 1 - kappa3B21 χ (17 / 50) ≤ 7 / 8 by linarith [hB21_lo]) 5).trans (by norm_num)
  have hg35_1mB_lo : (0 : ℝ) ≤
      TauCeti.Probability.pgf id χ ((17 / 50) * (1 - kappa3B21 χ (17 / 50))) := by
    rw [hGp]; exact pow_nonneg (by linarith [hB21_mem.2]) 5
  have hg65_1mB_hi :
      TauCeti.Probability.pgf id χ ((1 - 17 / 50) * (1 - kappa3B21 χ (17 / 50))) ≤ 13 / 200 := by
    rw [hGp]; exact (pow_le_pow_left₀ (by linarith [hB21_mem.2])
      (show (1 - 17 / 50) * (1 - kappa3B21 χ (17 / 50)) ≤ 231 / 400 by linarith [hB21_lo])
      5).trans (by norm_num)
  have hA21_hi : kappa3A21 χ (17 / 50) ≤ 1 / 200 := by
    rw [kappa3A21_def, ← kappa3A11_def χ (17 / 50)]
    have h1 := mapsTo_pgf_Icc χ (x := 1 - (1 - 17 / 50) * kappa3A11 χ (17 / 50))
      ⟨by linarith [hA11_mem.2], by linarith [hA11_mem.1]⟩
    rw [hGp ((17 / 50) * _)]
    exact (pow_le_pow_left₀ (by linarith [h1.2])
      (show (17 / 50) * (1 - TauCeti.Probability.pgf id χ
        (1 - (1 - 17 / 50) * kappa3A11 χ (17 / 50))) ≤ 17 / 2500 by
        linarith [hg1m65A_lo]) 5).trans (by norm_num)
  have hA22_hi : kappa3A22 χ (17 / 50) (17 / 50) ≤ 7 / 100 := by
    rw [kappa3A22_def, ← kappa3A11_def χ (17 / 50), ← kappa3B21_def χ (17 / 50)]
    have hm1 := mapsTo_pgf_Icc χ (x := 1 - kappa3A11 χ (17 / 50))
      ⟨by linarith [hA11_mem.2], by linarith [hA11_mem.1]⟩
    have ht1 : TauCeti.Probability.pgf id χ
        ((17 / 50) * (1 - TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (17 / 50)))) ≤ 1 / 200 := by
      rw [hGp ((17 / 50) * _)]
      exact (pow_le_pow_left₀ (by linarith [hm1.2])
        (show (17 / 50) * (1 - TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (17 / 50))) ≤
          17 / 2000 by linarith [hg1mA_lo]) 5).trans (by norm_num)
    let u3 : ℝ := (17 / 50) * (1 - kappa3B21 χ (17 / 50) -
      TauCeti.Probability.pgf id χ (1 - kappa3A11 χ (17 / 50)) +
      TauCeti.Probability.pgf id χ ((1 - 17 / 50) * (1 - kappa3A11 χ (17 / 50))))
    have ht3 : (0 : ℝ) ≤ TauCeti.Probability.pgf id χ u3 := by
      rw [hGp u3]
      exact pow_nonneg (by dsimp only [u3]; linarith [hB21_hi, hg1mA_hi, hg65_1mA_lo]) 5
    change _ + _ - TauCeti.Probability.pgf id χ u3 ≤ _
    linarith [ht1, hg65_1mB_hi, ht3]
  have hB11_lo : (37 : ℝ) / 100 ≤ kappa3B11 χ (17 / 50) (17 / 50) := by
    rw [kappa3B11_eq, ← kappa3A11_def χ (17 / 50), ← kappa3B21_def χ (17 / 50)]
    let t : ℝ := (1 - 17 / 50) * (1 - kappa3A11 χ (17 / 50)) + 17 / 50 -
      (17 / 50) * TauCeti.Probability.pgf id χ (1 - kappa3B21 χ (17 / 50)) +
      (17 / 50) * TauCeti.Probability.pgf id χ ((17 / 50) * (1 - kappa3B21 χ (17 / 50)))
    change (37 : ℝ) / 100 ≤ TauCeti.Probability.pgf id χ t
    rw [hGp t]
    exact le_trans (by norm_num : (37 : ℝ) / 100 ≤ (1027 / 1250 : ℝ) ^ 5) (pow_le_pow_left₀
      (by norm_num) (by dsimp only [t]; linarith [hA11_hi, hg1mB_hi, hg35_1mB_lo]) 5)
  have hB12_lo : (89 : ℝ) / 100 ≤ kappa3B12 χ (17 / 50) := by
    rw [kappa3B12_def, ← kappa3B21_def χ (17 / 50), hGp (1 - (17 / 50) * _)]
    exact le_trans (by norm_num : (89 : ℝ) / 100 ≤ (9779 / 10000 : ℝ) ^ 5) (pow_le_pow_left₀
      (by norm_num) (by linarith [hg65_1mB_hi]) 5)
  have hf1B1_hi :
      kappa3f1 χ (8 / 25) (17 / 50) (kappa3B11 χ (17 / 50) (17 / 50)) (kappa3B12 χ (17 / 50)) ≤
        7 / 100 := by
    rw [kappa3f1_def, hGp]
    exact (pow_le_pow_left₀ (by linarith [hB11_mem.2, hB12_mem.2])
      (show 1 - (17 / 50) * kappa3B12 χ (17 / 50) - (8 / 25) * kappa3B11 χ (17 / 50) (17 / 50) ≤
        1 - (17 / 50) * (89 / 100) - (8 / 25) * (37 / 100) by linarith [hB11_lo, hB12_lo])
      5).trans (by norm_num)
  have hf2B1_hi :
      kappa3f2 χ (17 / 50) (8 / 25) (kappa3B11 χ (17 / 50) (17 / 50)) (kappa3B12 χ (17 / 50)) ≤
        1 / 200 := by
    rw [kappa3f2_def, hGp]
    exact (pow_le_pow_left₀ (by linarith [hB11_mem.2, hB12_mem.2])
      (show (8 / 25) + (17 / 50) - (8 / 25) * kappa3B12 χ (17 / 50) -
          (17 / 50) * kappa3B11 χ (17 / 50) (17 / 50) ≤
        (8 / 25) + (17 / 50) - (8 / 25) * (89 / 100) - (17 / 50) * (37 / 100) by
        linarith [hB11_lo, hB12_lo]) 5).trans (by norm_num)
  have hf1B2_hi :
      kappa3f1 χ (8 / 25) (17 / 50) (kappa3B21 χ (17 / 50)) (kappa3B22 χ (17 / 50)) ≤
        131 / 200 := by
    rw [kappa3f1_def, kappa3B22_def, ← kappa3B21_def χ (17 / 50), hGp]
    exact (pow_le_pow_left₀ (by linarith [hB21_mem.2])
      (show 1 - (17 / 50) * kappa3B21 χ (17 / 50) - (8 / 25) * kappa3B21 χ (17 / 50) ≤
        1 - (17 / 50) * (1 / 8) - (8 / 25) * (1 / 8) by linarith [hB21_lo]) 5).trans (by norm_num)
  have hf2B2_hi :
      kappa3f2 χ (17 / 50) (8 / 25) (kappa3B21 χ (17 / 50)) (kappa3B22 χ (17 / 50)) ≤
        13 / 200 := by
    rw [kappa3f2_def, kappa3B22_def, ← kappa3B21_def χ (17 / 50), hGp]
    exact (pow_le_pow_left₀ (by linarith [hB21_mem.2])
      (show (8 / 25) + (17 / 50) - (8 / 25) * kappa3B21 χ (17 / 50) -
          (17 / 50) * kappa3B21 χ (17 / 50) ≤
        (8 / 25) + (17 / 50) - (8 / 25) * (1 / 8) - (17 / 50) * (1 / 8) by
        linarith [hB21_lo]) 5).trans (by norm_num)
  have hf1B1_0 : kappa3f1 χ (8 / 25) (17 / 50) (kappa3B11 χ (17 / 50) (17 / 50))
      (kappa3B12 χ (17 / 50)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf2B1_0 : kappa3f2 χ (17 / 50) (8 / 25) (kappa3B11 χ (17 / 50) (17 / 50))
      (kappa3B12 χ (17 / 50)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf1B2_0 : kappa3f1 χ (8 / 25) (17 / 50) (kappa3B21 χ (17 / 50))
      (kappa3B22 χ (17 / 50)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  have hf2B2_0 : kappa3f2 χ (17 / 50) (8 / 25) (kappa3B21 χ (17 / 50))
      (kappa3B22 χ (17 / 50)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  exact kappa3E_gt_one_of_bounds χ (pm1 := 17 / 50) (p0 := 8 / 25) (p1 := 17 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
    (lo11 := (5 : ℕ) * (3 / 4 : ℝ) ^ (5 - 1)) (lo12 := (5 : ℕ) * (19 / 20 : ℝ) ^ (5 - 1))
    (lo21 := (5 : ℕ) * (2 / 5 : ℝ) ^ (5 - 1)) (lo22 := (5 : ℕ) * (3 / 5 : ℝ) ^ (5 - 1))
    (lg10 := (5 : ℕ) * (99 / 100 : ℝ) ^ (5 - 1)) (lg20 := (5 : ℕ) * (13 / 20 : ℝ) ^ (5 - 1))
    (lg11 := (5 : ℕ) * (19 / 20 : ℝ) ^ (5 - 1)) (lg21 := (5 : ℕ) * (3 / 5 : ℝ) ^ (5 - 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dirac_deriv_ge (3 / 4)
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0)
      (by norm_num) (by linarith [hf1B2_hi, hf1B1_hi]))
    (dirac_deriv_ge (19 / 20)
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0)
      (by norm_num) (by linarith [hf2B2_hi, hf2B1_hi]))
    (dirac_deriv_ge (2 / 5)
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0)
      (by norm_num) (by linarith [hf1B2_hi, hf1B1_hi]))
    (dirac_deriv_ge (3 / 5)
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0)
      (by norm_num) (by linarith [hf2B2_hi, hf2B1_hi]))
    (dirac_deriv_ge (99 / 100)
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem)
      (by norm_num) (by linarith [hA12_hi, hA11_hi]))
    (dirac_deriv_ge (13 / 20)
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem)
      (by norm_num) (by linarith [hA12_hi, hA11_hi]))
    (dirac_deriv_ge (19 / 20)
      (icc_comb1 (8 / 25) (17 / 50) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem)
      (by norm_num) (by linarith [hA21_hi, hA22_hi]))
    (dirac_deriv_ge (3 / 5)
      (icc_comb2 (17 / 50) (8 / 25) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem)
      (by norm_num) (by linarith [hA21_hi, hA22_hi]))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TableErrata

/-! ### 3. Positive non-vacuity witness for Theorem 4.5 (`Dirac(10)`) -/

section NonVacuityWitness

/-- Positive intended-domain non-vacuity witness for Theorem 4.5: for the
$10$-regular tree ($\chi = \delta_{10}$) and $(p_{-1}, p_0, p_1) = (0.35, 0.30, 0.35)$, every
$E_{i,j} < 1$ and consequently `drawProb (Measure.dirac 10) (7/20) (3/10) (7/20) 3 i j = 0` for
all $i, j \in \{1, 2\}$. -/
theorem kappa3_dirac_10_35_drawProb_zero :
    (∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      kappa3E (Measure.dirac 10) (7 / 20) (3 / 10) (7 / 20) i j < 1) ∧
    (∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      drawProb (Measure.dirac 10) (7 / 20) (3 / 10) (7 / 20) 3 i j = 0) := by
  let χ : Measure ℕ := Measure.dirac 10
  have hGp : ∀ t : ℝ, TauCeti.Probability.pgf id χ t = t ^ 10 := fun t ↦ by
    simp [χ, TauCeti.Probability.pgf_def]
  have hG : DifferentiableOn ℝ (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) := by
    rw [show TauCeti.Probability.pgf id χ = fun t : ℝ ↦ t ^ 10 from funext hGp]
    exact (differentiable_pow 10).differentiableOn
  have hmem := kappa3A_B_mem_Icc χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA11_mem := hmem.1; have hA12_mem := hmem.2.1; have hA21_mem := hmem.2.2.1
  have hA22_mem := hmem.2.2.2.1; have hB11_mem := hmem.2.2.2.2.1; have hB12_mem := hmem.2.2.2.2.2.1
  have hB21_mem := hmem.2.2.2.2.2.2.1; have hB22_mem := hmem.2.2.2.2.2.2.2
  have hB21_hi : kappa3B21 χ (7 / 20) ≤ 1 / 65 := by rw [kappa3B21_def, hGp]; norm_num
  have hf1B2_lo : (9 : ℝ) / 10 ≤
      kappa3f1 χ (3 / 10) (7 / 20) (kappa3B21 χ (7 / 20)) (kappa3B22 χ (7 / 20)) := by
    rw [kappa3f1_def, kappa3B22_def, ← kappa3B21_def χ (7 / 20), hGp]
    refine le_trans (by norm_num : (9 : ℝ) / 10 ≤ (99 / 100 : ℝ) ^ 10) (pow_le_pow_left₀
      (by norm_num) (show (99 : ℝ) / 100 ≤ 1 - (7 / 20) * kappa3B21 χ (7 / 20) -
        (3 / 10) * kappa3B21 χ (7 / 20) by linarith [hB21_hi]) 10)
  have hf1B1_0 : kappa3f1 χ (3 / 10) (7 / 20) (kappa3B11 χ (7 / 20) (7 / 20))
      (kappa3B12 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf2B1_0 : kappa3f2 χ (7 / 20) (3 / 10) (kappa3B11 χ (7 / 20) (7 / 20))
      (kappa3B12 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hB11_mem hB12_mem)
  have hf1B2_0 : kappa3f1 χ (3 / 10) (7 / 20) (kappa3B21 χ (7 / 20))
      (kappa3B22 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f1_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  have hf2B2_0 : kappa3f2 χ (7 / 20) (3 / 10) (kappa3B21 χ (7 / 20))
      (kappa3B22 χ (7 / 20)) ∈ Icc (0 : ℝ) 1 := by
    rw [kappa3f2_def]
    exact mapsTo_pgf_Icc χ
      (icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hB21_mem hB22_mem)
  have ho11_mem :=
    icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0
  have ho12_mem :=
    icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0
  have ho21_mem :=
    icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hf1B1_0 hf1B2_0
  have ho22_mem :=
    icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hf2B1_0 hf2B2_0
  have hg10_mem :=
    icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem
  have hg20_mem :=
    icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hA11_mem hA12_mem
  have hg11_mem :=
    icc_comb1 (3 / 10) (7 / 20) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem
  have hg21_mem :=
    icc_comb2 (7 / 20) (3 / 10) (by norm_num) (by norm_num) (by norm_num) hA21_mem hA22_mem
  have hE_lt : ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      kappa3E χ (7 / 20) (3 / 10) (7 / 20) i j < 1 :=
    kappa3E_lt_one_of_bounds χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
      ho11_mem ho12_mem ho21_mem ho22_mem hg10_mem hg20_mem hg11_mem hg21_mem
      (dirac_deriv_le (137 / 200) ho11_mem (by linarith [hf1B2_lo, hf1B1_0.1]))
      (dirac_deriv_le 1 ho12_mem ho12_mem.2)
      (dirac_deriv_le (13 / 20) ho21_mem (by linarith [hf1B2_0.1, hf1B1_0.1]))
      (dirac_deriv_le (13 / 20) ho22_mem (by linarith [hf2B2_0.1, hf2B1_0.1]))
      (dirac_deriv_le 1 hg10_mem hg10_mem.2)
      (dirac_deriv_le (13 / 20) hg20_mem (by linarith [hA12_mem.1, hA11_mem.1]))
      (dirac_deriv_le 1 hg11_mem hg11_mem.2)
      (dirac_deriv_le (13 / 20) hg21_mem (by linarith [hA21_mem.1, hA22_mem.1]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hE_enn_lt : ∀ i ∈ ({1, 2} : Finset ℕ), ∀ j ∈ ({1, 2} : Finset ℕ),
      kappa3EENNReal χ (7 / 20) (3 / 10) (7 / 20) i j < 1 := by
    have hE_eq := kappa3EENNReal_eq_ofReal_kappa3E χ (pm1 := 7 / 20) (p0 := 3 / 10) (p1 := 7 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · have h00 := hE_eq 0 0
      simp only [Fin.val_zero, Nat.zero_add] at h00
      exact h00 ▸ ENNReal.ofReal_lt_one.mpr (hE_lt 1 (by decide) 1 (by decide))
    · have h01 := hE_eq 0 1
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd] at h01
      exact h01 ▸ ENNReal.ofReal_lt_one.mpr (hE_lt 1 (by decide) 2 (by decide))
    · have h10 := hE_eq 1 0
      simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd] at h10
      exact h10 ▸ ENNReal.ofReal_lt_one.mpr (hE_lt 2 (by decide) 1 (by decide))
    · have h11 := hE_eq 1 1
      simp only [Fin.val_one, Nat.reduceAdd] at h11
      exact h11 ▸ ENNReal.ofReal_lt_one.mpr (hE_lt 2 (by decide) 2 (by decide))
  exact ⟨hE_lt, (thm_kappa3 χ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_enn_lt).2⟩

end NonVacuityWitness

end Papers.arxiv_2406_00831
