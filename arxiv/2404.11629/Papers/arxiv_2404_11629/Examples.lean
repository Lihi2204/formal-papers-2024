module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, "Rules and Algorithms for
   Objective Construction of Fuzzy Sets", arXiv:2404.11629 (v1),
   https://arxiv.org/abs/2404.11629. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11629.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 4 Numerical Examples for Objective Construction of Fuzzy Sets

Complete formalization of the four numerical examples in Section 4 of `arXiv:2404.11629v1`
(*Rules and Algorithms for Objective Construction of Fuzzy Sets* by Lei Zhou):

1. **Example 1 (Superstructure membership calculation)**: Evaluates `superstructureMem` on
   three nested superstructure elements over a 4-point fuzzy set $\tilde{A}$ and proves verified
   decimal enclosures via rational power bounds (noting that the second nested product equals
   $(2^{2^{0.3}-1}-1)(2^{2^{0.5}-1}-1) \approx 0.0578$, correcting a decimal slip in the source).
2. **Example 2 (Power-set fuzzy set and scalar cardinality)**: Evaluates `powerSetFuzzySet` on
   all $8$ subsets of a 3-point universe and verifies $\mathrm{card}(\tilde{B}) = 2 =
   2^{\mathrm{card}(\tilde{A})}$.
3. **Example 3 (Membership recovery from binary sequences)**: Evaluates `cardSeries` for
   $\mathbf{a} = (10|01)$ and $\mathbf{b} = (|01001)$ and proves existence of roots
   $u_a \in (0.322, 0.323)$ and $u_b \in (0.508, 0.509)$ via the intermediate value theorem.
4. **Example 4 (Initial greedy index selection)**: Verifies the sign changes of
   $u_k(w) + w - 1$ at $k \in \{-5, -4\}$ for $w_a = 0.3$ and $k \in \{8, 9\}$ for $w_b = 0.8$.

## Main declarations

- `Papers.arxiv_2404_11629.example1A`, `example1Y₁`, `example1Y₂`, `example1Y₃`,
  `example1_mem_Y₁`, `example1_mem_Y₂`, `example1_mem_Y₃`, `example1_mem_Y₁_bounds`,
  `example1_mem_Y₂_bounds`, `example1_mem_Y₃_bounds`.
- `Papers.arxiv_2404_11629.example2A`, `example2_scalarCard_A`,
  `example2_powerSet_empty`, `example2_powerSet_zero`, `example2_powerSet_one`,
  `example2_powerSet_two`, `example2_powerSet_zero_one`, `example2_powerSet_one_two`,
  `example2_powerSet_zero_two`, `example2_powerSet_univ`, `example2_scalarCard_powerSet`,
  `example2_scalarCard_powerSet_eq_two_pow`.
- `Papers.arxiv_2404_11629.example3SeqA`, `example3SeqB`, `example3_cardSeries_A`,
  `example3_cardSeries_B`, `example3_exists_root_A`, `example3_exists_root_B`.
- `Papers.arxiv_2404_11629.example4_wa_initial_step`, `example4_wb_initial_step`.
-/

public section

namespace Papers.arxiv_2404_11629

open unitInterval

section RationalBounds

private lemma expTwoSubOne_strictMono : StrictMono expTwoSubOne := by
  intro x y hxy
  simp only [expTwoSubOne_def]
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hxy]

private lemma logTwoAddOne_strictMonoOn : StrictMonoOn logTwoAddOne (Set.Ioi (-1 : ℝ)) := by
  intro x hx y hy hxy
  simp only [logTwoAddOne_def, Set.mem_Ioi] at hx hy ⊢
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

private lemma expTwoSubOne_gt_neg_one (x : ℝ) : -1 < expTwoSubOne x := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  linarith [expTwoSubOne_def x]

private lemma nonneg_logTwoAddOne_iterate :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → 0 ≤ logTwoAddOne^[n] t
  | 0, _, ht => ht
  | n + 1, t, ht => by
      rw [Function.iterate_succ_apply', logTwoAddOne_def]
      exact Real.logb_nonneg (by norm_num) (by linarith [nonneg_logTwoAddOne_iterate n ht])

private lemma neg_one_lt_logTwoAddOne_iterate (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    -1 < logTwoAddOne^[n] t := by
  linarith [nonneg_logTwoAddOne_iterate n ht]

private lemma rat_lt_rpow_two (p q : ℕ) {a : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (h : a ^ q < (2 : ℝ) ^ p) : a < (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow : a ^ (q : ℝ) < (2 : ℝ) ^ (p : ℝ) := by
    simpa [Real.rpow_natCast] using h
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg ha _) hpow (one_div_pos.mpr hq')
  have hl : (a ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel (ne_of_gt hq'), Real.rpow_one]
  have hr : ((2 : ℝ) ^ (p : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) = (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num), mul_one_div]
  rwa [hl, hr] at hrpow

private lemma rpow_two_lt_rat (p q : ℕ) {b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (h : (2 : ℝ) ^ p < b ^ q) : (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) < b := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpow : (2 : ℝ) ^ (p : ℝ) < b ^ (q : ℝ) := by
    simpa [Real.rpow_natCast] using h
  have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hpow (one_div_pos.mpr hq')
  have hl : ((2 : ℝ) ^ (p : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) = (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num), mul_one_div]
  have hr : (b ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) = b := by
    rw [← Real.rpow_mul hb, mul_one_div_cancel (ne_of_gt hq'), Real.rpow_one]
  rwa [hl, hr] at hrpow

private lemma rat_lt_expTwoSubOne (p q : ℕ) {x a : ℝ} (hq : 0 < q) (ha : -1 ≤ a)
    (hx : x = (p : ℝ) / (q : ℝ)) (h : (a + 1) ^ q < (2 : ℝ) ^ p) :
    a < expTwoSubOne x := by
  rw [hx]
  have h1 := rat_lt_rpow_two p q hq (by linarith) h
  linarith [expTwoSubOne_def ((p : ℝ) / (q : ℝ))]

private lemma expTwoSubOne_lt_rat (p q : ℕ) {x b : ℝ} (hq : 0 < q) (hb : -1 ≤ b)
    (hx : x = (p : ℝ) / (q : ℝ)) (h : (2 : ℝ) ^ p < (b + 1) ^ q) :
    expTwoSubOne x < b := by
  rw [hx]
  have h1 := rpow_two_lt_rat p q hq (by linarith) h
  linarith [expTwoSubOne_def ((p : ℝ) / (q : ℝ))]

private lemma rat_lt_logTwoAddOne (p q : ℕ) {t r : ℝ} (hq : 0 < q) (ht : -1 < t)
    (hr : r = (p : ℝ) / (q : ℝ)) (h : (2 : ℝ) ^ p < (t + 1) ^ q) :
    r < logTwoAddOne t := by
  rw [hr]
  have hexp : expTwoSubOne ((p : ℝ) / (q : ℝ)) < t :=
    expTwoSubOne_lt_rat p q hq (le_of_lt ht) rfl h
  have hmono := logTwoAddOne_strictMonoOn (expTwoSubOne_gt_neg_one _) ht hexp
  rwa [logTwoAddOne_expTwoSubOne] at hmono

private lemma logTwoAddOne_lt_rat (p q : ℕ) {t r : ℝ} (hq : 0 < q) (ht : -1 < t)
    (hr : r = (p : ℝ) / (q : ℝ)) (h : (t + 1) ^ q < (2 : ℝ) ^ p) :
    logTwoAddOne t < r := by
  rw [hr]
  have hexp : t < expTwoSubOne ((p : ℝ) / (q : ℝ)) :=
    rat_lt_expTwoSubOne p q hq (le_of_lt ht) rfl h
  have hmono := logTwoAddOne_strictMonoOn ht (expTwoSubOne_gt_neg_one _) hexp
  rwa [logTwoAddOne_expTwoSubOne] at hmono

private lemma expTwoSubOne_lt_of_lt {x a b : ℝ} (hxa : x < a) (hab : expTwoSubOne a < b) :
    expTwoSubOne x < b :=
  lt_trans (expTwoSubOne_strictMono hxa) hab

private lemma lt_expTwoSubOne_of_lt {x a b : ℝ} (hax : a < x) (hba : b < expTwoSubOne a) :
    b < expTwoSubOne x :=
  lt_trans hba (expTwoSubOne_strictMono hax)

private lemma logTwoAddOne_lt_of_lt {x a b : ℝ} (hx : -1 < x) (hxa : x < a)
    (hab : logTwoAddOne a < b) : logTwoAddOne x < b :=
  lt_trans (logTwoAddOne_strictMonoOn hx (lt_trans hx hxa) hxa) hab

private lemma lt_logTwoAddOne_of_lt {x a b : ℝ} (ha : -1 < a) (hax : a < x)
    (hba : b < logTwoAddOne a) : b < logTwoAddOne x :=
  lt_trans hba (logTwoAddOne_strictMonoOn ha (lt_trans ha hax) hax)

end RationalBounds

section Example1

/-- The fuzzy set $\tilde{A} = \frac{0.2}{x_1} + \frac{0.3}{x_2} + \frac{0.5}{x_3} +
\frac{1}{x_4}$ on `Fin 4` from Section 4, Example 1. -/
@[expose] noncomputable def example1A : Fin 4 → I
  | 0 => ⟨(1 / 5 : ℝ), by norm_num⟩
  | 1 => ⟨(3 / 10 : ℝ), by norm_num⟩
  | 2 => ⟨(1 / 2 : ℝ), by norm_num⟩
  | 3 => 1

/-- The first superstructure element $\{\varnothing, x_1\}$ in Example 1. -/
noncomputable def example1Y₁ : Superstructure (Fin 4) := by
  classical exact .set {.set ∅, .atom 0}

/-- The second superstructure element $\{\{x_2\}, \{x_3\}\}$ in Example 1. -/
noncomputable def example1Y₂ : Superstructure (Fin 4) := by
  classical exact .set {.set {.atom 1}, .set {.atom 2}}

/-- The third superstructure element $\{x_1, \{x_2, \{x_3, \{x_4\}\}\}\}$ in Example 1. -/
noncomputable def example1Y₃ : Superstructure (Fin 4) := by
  classical exact .set {.atom 0, .set {.atom 1, .set {.atom 2, .set {.atom 3}}}}

/-- Exact symbolic membership value $\mu_{\tilde{B}}(\{\varnothing, x_1\}) = 2^{0.2} - 1$
in Example 1. -/
theorem example1_mem_Y₁ :
    (superstructureMem example1A example1Y₁ : ℝ) = (2 : ℝ) ^ (0.2 : ℝ) - 1 := by
  classical
  rw [example1Y₁, coe_superstructureMem_set, Finset.prod_pair (Superstructure.set_ne_atom ∅ 0)]
  simp only [superstructureMem_empty, Set.Icc.coe_one, Real.rpow_one, superstructureMem_atom]
  norm_num [example1A]

/-- Exact symbolic membership value
$\mu_{\tilde{B}}(\{\{x_2\}, \{x_3\}\}) = (2^{2^{0.3}-1} - 1)(2^{2^{0.5}-1} - 1)$
in Example 1. -/
theorem example1_mem_Y₂ :
    (superstructureMem example1A example1Y₂ : ℝ) =
      ((2 : ℝ) ^ ((2 : ℝ) ^ (0.3 : ℝ) - 1) - 1) *
        ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1) := by
  classical
  have h12 : (Superstructure.set {.atom (1 : Fin 4)} : Superstructure (Fin 4)) ≠
      Superstructure.set {.atom 2} := by
    intro h
    rw [Superstructure.set_eq_iff, Finset.singleton_inj, Superstructure.atom_eq_iff] at h
    exact absurd h (by decide)
  rw [example1Y₂, coe_superstructureMem_set, Finset.prod_pair h12]
  simp only [coe_superstructureMem_set, Finset.prod_singleton, superstructureMem_atom]
  norm_num [example1A]

/-- Exact symbolic membership value
$\mu_{\tilde{B}}(\{x_1, \{x_2, \{x_3, \{x_4\}\}\}\}) =
(2^{0.2} - 1)(2^{(2^{0.3}-1)(2^{2^{0.5}-1}-1)} - 1)$ in Example 1. -/
theorem example1_mem_Y₃ :
    (superstructureMem example1A example1Y₃ : ℝ) =
      ((2 : ℝ) ^ (0.2 : ℝ) - 1) *
        ((2 : ℝ) ^ (((2 : ℝ) ^ (0.3 : ℝ) - 1) *
          ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1)) - 1) := by
  classical
  rw [example1Y₃, coe_superstructureMem_set, Finset.prod_pair (Superstructure.atom_ne_set _ _),
    coe_superstructureMem_set, Finset.prod_pair (Superstructure.atom_ne_set _ _),
    coe_superstructureMem_set, Finset.prod_pair (Superstructure.atom_ne_set _ _),
    coe_superstructureMem_set, Finset.prod_singleton]
  simp only [superstructureMem_atom]
  norm_num [example1A]

private lemma ex1_p02_bounds :
    (0.1486 : ℝ) < (2 : ℝ) ^ (0.2 : ℝ) - 1 ∧ (2 : ℝ) ^ (0.2 : ℝ) - 1 < 0.1488 := by
  rw [← expTwoSubOne_def]
  exact ⟨rat_lt_expTwoSubOne 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expTwoSubOne_lt_rat 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma ex1_p03_bounds :
    (3 : ℝ) / 13 < (2 : ℝ) ^ (0.3 : ℝ) - 1 ∧ (2 : ℝ) ^ (0.3 : ℝ) - 1 < 7 / 30 := by
  rw [← expTwoSubOne_def]
  exact ⟨rat_lt_expTwoSubOne 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expTwoSubOne_lt_rat 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma ex1_p05_bounds :
    (7 : ℝ) / 17 < (2 : ℝ) ^ (0.5 : ℝ) - 1 ∧ (2 : ℝ) ^ (0.5 : ℝ) - 1 < 5 / 12 := by
  rw [← expTwoSubOne_def]
  exact ⟨rat_lt_expTwoSubOne 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    expTwoSubOne_lt_rat 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

private lemma ex1_iter03_bounds :
    (0.173 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ (0.3 : ℝ) - 1) - 1 ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ (0.3 : ℝ) - 1) - 1 < 0.176 := by
  rw [← expTwoSubOne_def]
  refine ⟨lt_expTwoSubOne_of_lt ex1_p03_bounds.1 ?_, expTwoSubOne_lt_of_lt ex1_p03_bounds.2 ?_⟩
  · exact rat_lt_expTwoSubOne 3 13 (by norm_num) (by norm_num) rfl (by norm_num)
  · exact expTwoSubOne_lt_rat 7 30 (by norm_num) (by norm_num) rfl (by norm_num)

private lemma ex1_iter05_bounds :
    (0.330 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1 ∧
      (2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1 < 0.335 := by
  rw [← expTwoSubOne_def]
  refine ⟨lt_expTwoSubOne_of_lt ex1_p05_bounds.1 ?_, expTwoSubOne_lt_of_lt ex1_p05_bounds.2 ?_⟩
  · exact rat_lt_expTwoSubOne 7 17 (by norm_num) (by norm_num) rfl (by norm_num)
  · exact expTwoSubOne_lt_rat 5 12 (by norm_num) (by norm_num) rfl (by norm_num)

/-- Verified decimal enclosure $0.148 < \mu_{\tilde{B}}(\{\varnothing, x_1\}) < 0.149$
(source reports $\approx 0.1487$). -/
theorem example1_mem_Y₁_bounds :
    0.148 < (superstructureMem example1A example1Y₁ : ℝ) ∧
      (superstructureMem example1A example1Y₁ : ℝ) < 0.149 := by
  rw [example1_mem_Y₁]
  exact ⟨by linarith [ex1_p02_bounds.1], by linarith [ex1_p02_bounds.2]⟩

/-- Verified decimal enclosure $0.057 < \mu_{\tilde{B}}(\{\{x_2\}, \{x_3\}\}) < 0.059$
(true numerical value $\approx 0.0578$). -/
theorem example1_mem_Y₂_bounds :
    0.057 < (superstructureMem example1A example1Y₂ : ℝ) ∧
      (superstructureMem example1A example1Y₂ : ℝ) < 0.059 := by
  rw [example1_mem_Y₂]
  obtain ⟨h1l, h1u⟩ := ex1_iter03_bounds
  obtain ⟨h2l, h2u⟩ := ex1_iter05_bounds
  refine ⟨?_, ?_⟩
  · calc (0.057 : ℝ) < 0.173 * 0.330 := by norm_num
      _ < _ := mul_lt_mul'' h1l h2l (by norm_num) (by norm_num)
  · calc ((2 : ℝ) ^ ((2 : ℝ) ^ (0.3 : ℝ) - 1) - 1) *
          ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1) < 0.176 * 0.335 :=
        mul_lt_mul'' h1u h2u (by linarith) (by linarith)
      _ < 0.059 := by norm_num

/-- Verified decimal enclosure
$0.008 < \mu_{\tilde{B}}(\{x_1, \{x_2, \{x_3, \{x_4\}\}\}\}) < 0.009$
(source reports $\approx 0.0081$). -/
theorem example1_mem_Y₃_bounds :
    0.008 < (superstructureMem example1A example1Y₃ : ℝ) ∧
      (superstructureMem example1A example1Y₃ : ℝ) < 0.009 := by
  rw [example1_mem_Y₃]
  obtain ⟨ha, hb⟩ := ex1_p02_bounds
  obtain ⟨hc, hd⟩ := ex1_p03_bounds
  obtain ⟨he, hf⟩ := ex1_iter05_bounds
  have hexp_lo : (19 : ℝ) / 250 <
      ((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1) := by
    calc (19 : ℝ) / 250 < (3 / 13) * 0.330 := by norm_num
      _ < _ := mul_lt_mul'' hc he (by norm_num) (by norm_num)
  have hexp_hi :
      ((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1) < 1 / 12 := by
    calc ((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1) <
          (7 / 30) * 0.335 := mul_lt_mul'' hd hf (by linarith) (by linarith)
      _ < 1 / 12 := by norm_num
  have hmid_lo : (0.054 : ℝ) <
      (2 : ℝ) ^ (((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1)) - 1 := by
    rw [← expTwoSubOne_def]
    exact lt_expTwoSubOne_of_lt hexp_lo
      (rat_lt_expTwoSubOne 19 250 (by norm_num) (by norm_num) rfl (by norm_num))
  have hmid_hi :
      (2 : ℝ) ^ (((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1)) - 1 <
        0.0595 := by
    rw [← expTwoSubOne_def]
    have h12 : expTwoSubOne ((1 : ℝ) / 12) < 0.0595 :=
      expTwoSubOne_lt_rat 1 12 (by norm_num) (by norm_num) (by simp) (by norm_num)
    exact expTwoSubOne_lt_of_lt hexp_hi h12
  refine ⟨?_, ?_⟩
  · calc (0.008 : ℝ) < 0.1486 * 0.054 := by norm_num
      _ < _ := mul_lt_mul'' ha hmid_lo (by norm_num) (by norm_num)
  · calc ((2 : ℝ) ^ (0.2 : ℝ) - 1) *
          ((2 : ℝ) ^ (((2 : ℝ) ^ (0.3 : ℝ) - 1) *
            ((2 : ℝ) ^ ((2 : ℝ) ^ (0.5 : ℝ) - 1) - 1)) - 1) < 0.1488 * 0.0595 :=
        mul_lt_mul'' hb hmid_hi (by linarith) (by linarith)
      _ < 0.009 := by norm_num

end Example1

section Example2

/-- The fuzzy set $\tilde{A} = \frac{0.2}{x_1} + \frac{0.3}{x_2} + \frac{0.5}{x_3}$ on
`Fin 3` from Section 4, Example 2. -/
@[expose] noncomputable def example2A : Fin 3 → I
  | 0 => ⟨(1 / 5 : ℝ), by norm_num⟩
  | 1 => ⟨(3 / 10 : ℝ), by norm_num⟩
  | 2 => ⟨(1 / 2 : ℝ), by norm_num⟩

/-- Scalar cardinality $\mathrm{card}(\tilde{A}) = 0.2 + 0.3 + 0.5 = 1$ in Example 2. -/
theorem example2_scalarCard_A : scalarCard example2A = 1 := by
  simp only [scalarCard_def, Fin.sum_univ_three]
  norm_num [example2A]

/-- Power-set membership at $\varnothing$ in Example 2. -/
theorem example2_powerSet_empty :
    (powerSetFuzzySet (Fin 3) example2A ∅ : ℝ) = 1 := by
  simp

/-- Power-set membership at $\{x_1\}$ in Example 2. -/
theorem example2_powerSet_zero :
    (powerSetFuzzySet (Fin 3) example2A {0} : ℝ) = (2 : ℝ) ^ (0.2 : ℝ) - 1 := by
  simp only [coe_powerSetFuzzySet_apply, Finset.prod_singleton]
  norm_num [example2A]

/-- Power-set membership at $\{x_2\}$ in Example 2. -/
theorem example2_powerSet_one :
    (powerSetFuzzySet (Fin 3) example2A {1} : ℝ) = (2 : ℝ) ^ (0.3 : ℝ) - 1 := by
  simp only [coe_powerSetFuzzySet_apply, Finset.prod_singleton]
  norm_num [example2A]

/-- Power-set membership at $\{x_3\}$ in Example 2. -/
theorem example2_powerSet_two :
    (powerSetFuzzySet (Fin 3) example2A {2} : ℝ) = (2 : ℝ) ^ (0.5 : ℝ) - 1 := by
  simp only [coe_powerSetFuzzySet_apply, Finset.prod_singleton]
  norm_num [example2A]

/-- Power-set membership at $\{x_1, x_2\}$ in Example 2. -/
theorem example2_powerSet_zero_one :
    (powerSetFuzzySet (Fin 3) example2A {0, 1} : ℝ) =
      (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.3 : ℝ) - (2 : ℝ) ^ (0.2 : ℝ) + 1 := by
  rw [coe_powerSetFuzzySet_apply, Finset.prod_pair (by decide)]
  have h0 : (example2A 0 : ℝ) = 0.2 := by norm_num [example2A]
  have h1 : (example2A 1 : ℝ) = 0.3 := by norm_num [example2A]
  have hadd : (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.3 : ℝ) = (2 : ℝ) ^ (0.5 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [h0, h1]
  linarith [show ((2 : ℝ) ^ (0.2 : ℝ) - 1) * ((2 : ℝ) ^ (0.3 : ℝ) - 1) =
    (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.3 : ℝ) - (2 : ℝ) ^ (0.3 : ℝ) -
      (2 : ℝ) ^ (0.2 : ℝ) + 1 by ring]

/-- Power-set membership at $\{x_2, x_3\}$ in Example 2. -/
theorem example2_powerSet_one_two :
    (powerSetFuzzySet (Fin 3) example2A {1, 2} : ℝ) =
      (2 : ℝ) ^ (0.8 : ℝ) - (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.3 : ℝ) + 1 := by
  rw [coe_powerSetFuzzySet_apply, Finset.prod_pair (by decide)]
  have h1 : (example2A 1 : ℝ) = 0.3 := by norm_num [example2A]
  have h2 : (example2A 2 : ℝ) = 0.5 := by norm_num [example2A]
  have hadd : (2 : ℝ) ^ (0.3 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) = (2 : ℝ) ^ (0.8 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [h1, h2]
  linarith [show ((2 : ℝ) ^ (0.3 : ℝ) - 1) * ((2 : ℝ) ^ (0.5 : ℝ) - 1) =
    (2 : ℝ) ^ (0.3 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.5 : ℝ) -
      (2 : ℝ) ^ (0.3 : ℝ) + 1 by ring]

/-- Power-set membership at $\{x_1, x_3\}$ in Example 2. -/
theorem example2_powerSet_zero_two :
    (powerSetFuzzySet (Fin 3) example2A {0, 2} : ℝ) =
      (2 : ℝ) ^ (0.7 : ℝ) - (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.2 : ℝ) + 1 := by
  rw [coe_powerSetFuzzySet_apply, Finset.prod_pair (by decide)]
  have h0 : (example2A 0 : ℝ) = 0.2 := by norm_num [example2A]
  have h2 : (example2A 2 : ℝ) = 0.5 := by norm_num [example2A]
  have hadd : (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) = (2 : ℝ) ^ (0.7 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [h0, h2]
  linarith [show ((2 : ℝ) ^ (0.2 : ℝ) - 1) * ((2 : ℝ) ^ (0.5 : ℝ) - 1) =
    (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.5 : ℝ) -
      (2 : ℝ) ^ (0.2 : ℝ) + 1 by ring]

/-- Power-set membership at $\{x_1, x_2, x_3\}$ in Example 2. -/
theorem example2_powerSet_univ :
    (powerSetFuzzySet (Fin 3) example2A {0, 1, 2} : ℝ) =
      1 + (2 : ℝ) ^ (0.2 : ℝ) + (2 : ℝ) ^ (0.3 : ℝ) -
        (2 : ℝ) ^ (0.7 : ℝ) - (2 : ℝ) ^ (0.8 : ℝ) := by
  have hins : ({0, 1, 2} : Finset (Fin 3)) = insert 0 {1, 2} := rfl
  rw [hins, coe_powerSetFuzzySet_apply, Finset.prod_insert (by decide),
    ← coe_powerSetFuzzySet_apply, example2_powerSet_one_two]
  have h0 : (example2A 0 : ℝ) = 0.2 := by norm_num [example2A]
  have h28 : (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.8 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h25 : (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) = (2 : ℝ) ^ (0.7 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have h23 : (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.3 : ℝ) = (2 : ℝ) ^ (0.5 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [h0]
  linarith [show ((2 : ℝ) ^ (0.2 : ℝ) - 1) *
    ((2 : ℝ) ^ (0.8 : ℝ) - (2 : ℝ) ^ (0.5 : ℝ) - (2 : ℝ) ^ (0.3 : ℝ) + 1) =
    (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.8 : ℝ) - (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.5 : ℝ) -
      (2 : ℝ) ^ (0.2 : ℝ) * (2 : ℝ) ^ (0.3 : ℝ) + (2 : ℝ) ^ (0.2 : ℝ) -
      (2 : ℝ) ^ (0.8 : ℝ) + (2 : ℝ) ^ (0.5 : ℝ) + (2 : ℝ) ^ (0.3 : ℝ) - 1 by ring]

/-- Scalar cardinality $\mathrm{card}(\tilde{B}) = 2$ of the power-set fuzzy set in Example 2. -/
theorem example2_scalarCard_powerSet :
    scalarCard (powerSetFuzzySet (Fin 3) example2A) = 2 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by decide
  rw [scalarCard_def, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, example2_powerSet_empty, example2_powerSet_zero,
    example2_powerSet_one, example2_powerSet_two, example2_powerSet_zero_one,
    example2_powerSet_one_two, example2_powerSet_zero_two, example2_powerSet_univ]
  ring

/-- Verification of Theorem 1 on Example 2:
$\mathrm{card}(\tilde{B}) = 2^{\mathrm{card}(\tilde{A})}$. -/
theorem example2_scalarCard_powerSet_eq_two_pow :
    scalarCard (powerSetFuzzySet (Fin 3) example2A) =
      (2 : ℝ) ^ scalarCard example2A := by
  rw [example2_scalarCard_powerSet, example2_scalarCard_A]
  norm_num

end Example2

section Example3

/-- The finite binary sequence $\mathbf{a} = (10|01)$ ($m^* = -2$, nonzero at $-2, 0, 2$)
from Section 4, Example 3. -/
@[expose] def example3SeqA : BinarySeq where
  mStar := -2
  mStar_le_zero := by norm_num
  coeff k := decide (k = -2 ∨ k = 0 ∨ k = 2)
  coeff_mStar := rfl
  coeff_zero := rfl
  coeff_of_lt {k} hk := by
    simp only [decide_eq_false_iff_not, not_or]
    omega

/-- The finite binary sequence $\mathbf{b} = (|01001)$ ($m^* = 0$, nonzero at $0, 2, 5$)
from Section 4, Example 3. -/
@[expose] def example3SeqB : BinarySeq where
  mStar := 0
  mStar_le_zero := le_rfl
  coeff k := decide (k = 0 ∨ k = 2 ∨ k = 5)
  coeff_mStar := rfl
  coeff_zero := rfl
  coeff_of_lt {k} hk := by
    simp only [decide_eq_false_iff_not, not_or]
    omega

/-- Exact finite-sum formula for $G_{\mathbf{a}}(t)$ in Example 3. -/
theorem example3_cardSeries_A (t : ℝ) :
    cardSeries example3SeqA t =
      logTwoAddOne (logTwoAddOne t) + t + expTwoSubOne (expTwoSubOne t) := by
  rw [cardSeries_def, tsum_eq_sum (s := ({-2, 0, 2} : Finset ℤ))]
  · repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hc1 : example3SeqA.coeff (-2) = true := rfl
    have hc2 : example3SeqA.coeff 0 = true := rfl
    have hc3 : example3SeqA.coeff 2 = true := rfl
    have hm2 : (-2 : ℤ) = Int.negSucc 1 := rfl
    rw [hc1, hc2, hc3, hm2]
    have hn2 : (2 : ℤ) = (2 : ℕ) := rfl
    simp only [↓reduceIte, hn2, nestedBraceMem_negSucc, nestedBraceMem_zero,
      nestedBraceMem_natCast, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, add_assoc]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [example3SeqA, hk]

/-- Exact finite-sum formula for $G_{\mathbf{b}}(t)$ in Example 3. -/
theorem example3_cardSeries_B (t : ℝ) :
    cardSeries example3SeqB t =
      t + expTwoSubOne^[2] t + expTwoSubOne^[5] t := by
  rw [cardSeries_def, tsum_eq_sum (s := ({0, 2, 5} : Finset ℤ))]
  · repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    have hc1 : example3SeqB.coeff 0 = true := rfl
    have hc2 : example3SeqB.coeff 2 = true := rfl
    have hc3 : example3SeqB.coeff 5 = true := rfl
    rw [hc1, hc2, hc3]
    have hn2 : (2 : ℤ) = (2 : ℕ) := rfl
    have hn5 : (5 : ℤ) = (5 : ℕ) := rfl
    simp only [↓reduceIte, hn2, hn5, nestedBraceMem_zero, nestedBraceMem_natCast, add_assoc]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [example3SeqB, hk]

private lemma ex3A_at_0322 : cardSeries example3SeqA (0.322 : ℝ) < 1 := by
  rw [example3_cardSeries_A]
  have h1 : logTwoAddOne (0.322 : ℝ) < (29 : ℝ) / 72 :=
    logTwoAddOne_lt_rat 29 72 (by norm_num) (by norm_num) rfl (by norm_num)
  have h2 : logTwoAddOne (logTwoAddOne (0.322 : ℝ)) < (21 : ℝ) / 43 :=
    logTwoAddOne_lt_of_lt (neg_one_lt_logTwoAddOne_iterate 1 (by norm_num)) h1
      (logTwoAddOne_lt_rat 21 43 (by norm_num) (by norm_num) rfl (by norm_num))
  have h3 : expTwoSubOne (0.322 : ℝ) < (209 : ℝ) / 835 := by
    refine expTwoSubOne_lt_rat 161 500 (by norm_num) (by norm_num) (by norm_num) ?_
    have hpow : (2 : ℝ) ^ (161 : ℕ) < (((209 : ℝ) / 835 + 1) ^ (250 : ℕ)) ^ (2 : ℕ) := by norm_num
    simpa [← pow_mul] using hpow
  have h4 : expTwoSubOne (expTwoSubOne (0.322 : ℝ)) < (18 : ℝ) / 95 := by
    refine expTwoSubOne_lt_of_lt h3
      (expTwoSubOne_lt_rat 209 835 (by norm_num) (by norm_num) rfl ?_)
    have hpow : (2 : ℝ) ^ (209 : ℕ) < (((18 : ℝ) / 95 + 1) ^ (167 : ℕ)) ^ (5 : ℕ) := by norm_num
    simpa [← pow_mul] using hpow
  linarith

private lemma ex3A_at_0323 : (1 : ℝ) < cardSeries example3SeqA (0.323 : ℝ) := by
  rw [example3_cardSeries_A]
  have h1 : (23 : ℝ) / 57 < logTwoAddOne (0.323 : ℝ) :=
    rat_lt_logTwoAddOne 23 57 (by norm_num) (by norm_num) rfl (by norm_num)
  have h2 : (22 : ℝ) / 45 < logTwoAddOne (logTwoAddOne (0.323 : ℝ)) :=
    lt_logTwoAddOne_of_lt (by norm_num) h1
      (rat_lt_logTwoAddOne 22 45 (by norm_num) (by norm_num) rfl (by norm_num))
  have h3 : (68 : ℝ) / 271 < expTwoSubOne (0.323 : ℝ) := by
    refine rat_lt_expTwoSubOne 323 1000 (by norm_num) (by norm_num) (by norm_num) ?_
    have hpow : (((68 : ℝ) / 271 + 1) ^ (250 : ℕ)) ^ (4 : ℕ) <
        ((2 : ℝ) ^ (161 : ℕ)) ^ (2 : ℕ) * (2 : ℝ) := by norm_num
    simpa [← pow_mul, ← pow_succ] using hpow
  have h4 : (7 : ℝ) / 37 < expTwoSubOne (expTwoSubOne (0.323 : ℝ)) := by
    refine lt_expTwoSubOne_of_lt h3
      (rat_lt_expTwoSubOne 68 271 (by norm_num) (by norm_num) rfl ?_)
    have hpow : (((7 : ℝ) / 37 + 1) ^ (135 : ℕ)) ^ (2 : ℕ) * ((7 : ℝ) / 37 + 1) <
        (2 : ℝ) ^ (68 : ℕ) := by norm_num
    simpa [← pow_mul, ← pow_succ] using hpow
  linarith

private lemma ex3B_at_0508 : cardSeries example3SeqB (0.508 : ℝ) < 1 := by
  rw [example3_cardSeries_B]
  have h1 : expTwoSubOne (0.508 : ℝ) < (65 : ℝ) / 154 :=
    expTwoSubOne_lt_rat 127 250 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : expTwoSubOne^[2] (0.508 : ℝ) < (17 : ℝ) / 50 :=
    expTwoSubOne_lt_of_lt h1
      (expTwoSubOne_lt_rat 65 154 (by norm_num) (by norm_num) rfl (by norm_num))
  have h3 : expTwoSubOne^[3] (0.508 : ℝ) < (21 : ℝ) / 79 :=
    expTwoSubOne_lt_of_lt h2
      (expTwoSubOne_lt_rat 17 50 (by norm_num) (by norm_num) rfl (by norm_num))
  have h4 : expTwoSubOne^[4] (0.508 : ℝ) < (17 : ℝ) / 84 :=
    expTwoSubOne_lt_of_lt h3
      (expTwoSubOne_lt_rat 21 79 (by norm_num) (by norm_num) rfl (by norm_num))
  have h5 : expTwoSubOne^[5] (0.508 : ℝ) < (5 : ℝ) / 33 :=
    expTwoSubOne_lt_of_lt h4
      (expTwoSubOne_lt_rat 17 84 (by norm_num) (by norm_num) rfl (by norm_num))
  linarith

private lemma ex3B_at_0509 : (1 : ℝ) < cardSeries example3SeqB (0.509 : ℝ) := by
  rw [example3_cardSeries_B]
  have h1 : (217 : ℝ) / 513 < expTwoSubOne (0.509 : ℝ) := by
    refine rat_lt_expTwoSubOne 509 1000 (by norm_num) (by norm_num) (by norm_num) ?_
    have hpow : (((217 : ℝ) / 513 + 1) ^ (250 : ℕ)) ^ (4 : ℕ) <
        ((2 : ℝ) ^ (254 : ℕ)) ^ (2 : ℕ) * (2 : ℝ) := by norm_num
    simpa [← pow_mul, ← pow_succ] using hpow
  have h2 : (77 : ℝ) / 226 < expTwoSubOne^[2] (0.509 : ℝ) := by
    refine lt_expTwoSubOne_of_lt h1
      (rat_lt_expTwoSubOne 217 513 (by norm_num) (by norm_num) rfl ?_)
    have hpow : (((77 : ℝ) / 226 + 1) ^ (171 : ℕ)) ^ (3 : ℕ) <
        (2 : ℝ) ^ (217 : ℕ) := by norm_num
    simpa [← pow_mul] using hpow
  have h3 : (49 : ℝ) / 184 < expTwoSubOne^[3] (0.509 : ℝ) :=
    lt_expTwoSubOne_of_lt h2
      (rat_lt_expTwoSubOne 77 226 (by norm_num) (by norm_num) rfl (by norm_num))
  have h4 : (15 : ℝ) / 74 < expTwoSubOne^[4] (0.509 : ℝ) :=
    lt_expTwoSubOne_of_lt h3
      (rat_lt_expTwoSubOne 49 184 (by norm_num) (by norm_num) rfl (by norm_num))
  have h5 : (11 : ℝ) / 73 < expTwoSubOne^[5] (0.509 : ℝ) :=
    lt_expTwoSubOne_of_lt h4
      (rat_lt_expTwoSubOne 15 74 (by norm_num) (by norm_num) rfl (by norm_num))
  linarith

private lemma continuous_expTwoSubOne : Continuous expTwoSubOne := by
  have heq : expTwoSubOne = fun t : ℝ ↦ (2 : ℝ) ^ t - 1 := funext expTwoSubOne_def
  rw [heq]
  exact (Real.continuous_const_rpow (by norm_num)).sub continuous_const

private lemma continuousOn_logTwoAddOne : ContinuousOn logTwoAddOne (Set.Ici (0 : ℝ)) := by
  intro t ht
  simp only [Set.mem_Ici] at ht
  have hadd : ContinuousWithinAt (fun x : ℝ ↦ x + 1) (Set.Ici 0) t :=
    (continuous_id.add continuous_const).continuousWithinAt
  have hne : t + 1 ≠ 0 := by linarith
  have hlog : ContinuousAt (Real.logb 2) (t + 1) := Real.continuousAt_logb hne
  exact ContinuousAt.comp_continuousWithinAt (g := Real.logb 2) (f := fun x : ℝ ↦ x + 1) hlog hadd

/-- Existence of the root $u_a \in (0.322, 0.323)$ solving $G_{\mathbf{a}}(u_a) = 1$
in Example 3 (paper: $u_a \approx 0.3222$). -/
theorem example3_exists_root_A :
    ∃ u_a ∈ Set.Ioo (0.322 : ℝ) 0.323, cardSeries example3SeqA u_a = 1 := by
  have hcont : ContinuousOn (cardSeries example3SeqA) (Set.Icc (0.322 : ℝ) 0.323) := by
    have heq : cardSeries example3SeqA =
        fun t ↦ logTwoAddOne (logTwoAddOne t) + t + expTwoSubOne (expTwoSubOne t) :=
      funext example3_cardSeries_A
    rw [heq]
    have hsub : Set.Icc (0.322 : ℝ) 0.323 ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ by
      simp only [Set.mem_Icc] at ht
      simp only [Set.mem_Ici]
      linarith [ht.1]
    have hlog1 : ContinuousOn logTwoAddOne (Set.Icc (0.322 : ℝ) 0.323) :=
      continuousOn_logTwoAddOne.mono hsub
    have hmaps : Set.MapsTo logTwoAddOne (Set.Icc (0.322 : ℝ) 0.323) (Set.Ici (0 : ℝ)) := by
      intro t ht
      simp only [Set.mem_Icc] at ht
      exact (logTwoAddOne_mem_unitInterval ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have hlog2 : ContinuousOn (fun t ↦ logTwoAddOne (logTwoAddOne t))
        (Set.Icc (0.322 : ℝ) 0.323) :=
      continuousOn_logTwoAddOne.comp hlog1 hmaps
    have hexp2 : ContinuousOn (fun t ↦ expTwoSubOne (expTwoSubOne t))
        (Set.Icc (0.322 : ℝ) 0.323) :=
      (continuous_expTwoSubOne.comp continuous_expTwoSubOne).continuousOn
    exact (hlog2.add continuousOn_id).add hexp2
  exact intermediate_value_Ioo (by norm_num) hcont ⟨ex3A_at_0322, ex3A_at_0323⟩

/-- Existence of the root $u_b \in (0.508, 0.509)$ solving $G_{\mathbf{b}}(u_b) = 1$
in Example 3 (paper: $u_b \approx 0.5087$). -/
theorem example3_exists_root_B :
    ∃ u_b ∈ Set.Ioo (0.508 : ℝ) 0.509, cardSeries example3SeqB u_b = 1 := by
  have hcont : ContinuousOn (cardSeries example3SeqB) (Set.Icc (0.508 : ℝ) 0.509) := by
    have heq : cardSeries example3SeqB =
        fun t ↦ t + expTwoSubOne^[2] t + expTwoSubOne^[5] t :=
      funext example3_cardSeries_B
    rw [heq]
    have h2 : Continuous (expTwoSubOne^[2]) :=
      continuous_expTwoSubOne.comp continuous_expTwoSubOne
    have h5 : Continuous (expTwoSubOne^[5]) :=
      continuous_expTwoSubOne.comp (continuous_expTwoSubOne.comp (continuous_expTwoSubOne.comp h2))
    exact ((continuous_id.add h2).add h5).continuousOn
  exact intermediate_value_Ioo (by norm_num) hcont ⟨ex3B_at_0508, ex3B_at_0509⟩

end Example3

section Example4

/-- Initial greedy sign change for $w_a = 0.3$ in Example 4:
$u_{-5}(0.3) + 0.3 - 1 > 0$ and $u_{-4}(0.3) + 0.3 - 1 < 0$, selecting $a_{-4}$ as the
initial nonzero term. -/
theorem example4_wa_initial_step :
    0 < nestedBraceMem (-5) (0.3 : ℝ) + 0.3 - 1 ∧
      nestedBraceMem (-4) (0.3 : ℝ) + 0.3 - 1 < 0 := by
  have hm5 : (-5 : ℤ) = Int.negSucc 4 := rfl
  have hm4 : (-4 : ℤ) = Int.negSucc 3 := rfl
  rw [hm5, hm4, nestedBraceMem_negSucc, nestedBraceMem_negSucc]
  refine ⟨?_, ?_⟩
  · have h1 : (81 : ℝ) / 214 < logTwoAddOne (0.3 : ℝ) :=
      rat_lt_logTwoAddOne 81 214 (by norm_num) (by norm_num) rfl (by norm_num)
    have h2 : (69 : ℝ) / 149 < logTwoAddOne^[2] (0.3 : ℝ) := by
      rw [Function.iterate_succ_apply']
      exact lt_logTwoAddOne_of_lt (by norm_num) h1
        (rat_lt_logTwoAddOne 69 149 (by norm_num) (by norm_num) rfl (by norm_num))
    have h3 : (101 : ℝ) / 184 < logTwoAddOne^[3] (0.3 : ℝ) := by
      rw [Function.iterate_succ_apply']
      exact lt_logTwoAddOne_of_lt (by norm_num) h2
        (rat_lt_logTwoAddOne 101 184 (by norm_num) (by norm_num) rfl (by norm_num))
    have h4 : (63 : ℝ) / 100 < logTwoAddOne^[4] (0.3 : ℝ) := by
      rw [Function.iterate_succ_apply']
      exact lt_logTwoAddOne_of_lt (by norm_num) h3
        (rat_lt_logTwoAddOne 63 100 (by norm_num) (by norm_num) rfl (by norm_num))
    have h5 : (7 : ℝ) / 10 < logTwoAddOne^[5] (0.3 : ℝ) := by
      rw [Function.iterate_succ_apply']
      exact lt_logTwoAddOne_of_lt (by norm_num) h4
        (rat_lt_logTwoAddOne 7 10 (by norm_num) (by norm_num) rfl (by norm_num))
    linarith
  · have h1 : logTwoAddOne (0.3 : ℝ) < (25 : ℝ) / 66 :=
      logTwoAddOne_lt_rat 25 66 (by norm_num) (by norm_num) rfl (by norm_num)
    have h2 : logTwoAddOne^[2] (0.3 : ℝ) < (19 : ℝ) / 41 := by
      rw [Function.iterate_succ_apply']
      exact logTwoAddOne_lt_of_lt (neg_one_lt_logTwoAddOne_iterate 1 (by norm_num)) h1
        (logTwoAddOne_lt_rat 19 41 (by norm_num) (by norm_num) rfl (by norm_num))
    have h3 : logTwoAddOne^[3] (0.3 : ℝ) < (11 : ℝ) / 20 := by
      rw [Function.iterate_succ_apply']
      exact logTwoAddOne_lt_of_lt (neg_one_lt_logTwoAddOne_iterate 2 (by norm_num)) h2
        (logTwoAddOne_lt_rat 11 20 (by norm_num) (by norm_num) rfl (by norm_num))
    have h4 : logTwoAddOne^[4] (0.3 : ℝ) < (7 : ℝ) / 10 := by
      rw [Function.iterate_succ_apply']
      exact logTwoAddOne_lt_of_lt (neg_one_lt_logTwoAddOne_iterate 3 (by norm_num)) h3
        (logTwoAddOne_lt_rat 7 10 (by norm_num) (by norm_num) rfl (by norm_num))
    linarith

/-- Initial greedy sign change for $w_b = 0.8$ in Example 4:
$u_8(0.8) + 0.8 - 1 > 0$ and $u_9(0.8) + 0.8 - 1 < 0$, selecting $b_9$ as the
initial nonzero term. -/
theorem example4_wb_initial_step :
    0 < nestedBraceMem 8 (0.8 : ℝ) + 0.8 - 1 ∧
      nestedBraceMem 9 (0.8 : ℝ) + 0.8 - 1 < 0 := by
  have hn8 : (8 : ℤ) = (8 : ℕ) := rfl
  have hn9 : (9 : ℤ) = (9 : ℕ) := rfl
  rw [hn8, hn9, nestedBraceMem_natCast, nestedBraceMem_natCast]
  refine ⟨?_, ?_⟩
  · have h1 : (83 : ℝ) / 112 < expTwoSubOne (0.8 : ℝ) :=
      rat_lt_expTwoSubOne 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (49 : ℝ) / 73 < expTwoSubOne^[2] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h1
        (rat_lt_expTwoSubOne 83 112 (by norm_num) (by norm_num) rfl (by norm_num))
    have h3 : (45 : ℝ) / 76 < expTwoSubOne^[3] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h2
        (rat_lt_expTwoSubOne 49 73 (by norm_num) (by norm_num) rfl (by norm_num))
    have h4 : (35 : ℝ) / 69 < expTwoSubOne^[4] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h3
        (rat_lt_expTwoSubOne 45 76 (by norm_num) (by norm_num) rfl (by norm_num))
    have h5 : (8 : ℝ) / 19 < expTwoSubOne^[5] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h4
        (rat_lt_expTwoSubOne 35 69 (by norm_num) (by norm_num) rfl (by norm_num))
    have h6 : (21 : ℝ) / 62 < expTwoSubOne^[6] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h5
        (rat_lt_expTwoSubOne 8 19 (by norm_num) (by norm_num) rfl (by norm_num))
    have h7 : (14 : ℝ) / 53 < expTwoSubOne^[7] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h6
        (rat_lt_expTwoSubOne 21 62 (by norm_num) (by norm_num) rfl (by norm_num))
    have h8 : (1 : ℝ) / 5 < expTwoSubOne^[8] (0.8 : ℝ) :=
      lt_expTwoSubOne_of_lt h7
        (rat_lt_expTwoSubOne 14 53 (by norm_num) (by norm_num) rfl (by norm_num))
    linarith
  · have h1 : expTwoSubOne (0.8 : ℝ) < (23 : ℝ) / 31 :=
      expTwoSubOne_lt_rat 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : expTwoSubOne^[2] (0.8 : ℝ) < (31 : ℝ) / 46 :=
      expTwoSubOne_lt_of_lt h1
        (expTwoSubOne_lt_rat 23 31 (by norm_num) (by norm_num) rfl (by norm_num))
    have h3 : expTwoSubOne^[3] (0.8 : ℝ) < (28 : ℝ) / 47 :=
      expTwoSubOne_lt_of_lt h2
        (expTwoSubOne_lt_rat 31 46 (by norm_num) (by norm_num) rfl (by norm_num))
    have h4 : expTwoSubOne^[4] (0.8 : ℝ) < (20 : ℝ) / 39 :=
      expTwoSubOne_lt_of_lt h3
        (expTwoSubOne_lt_rat 28 47 (by norm_num) (by norm_num) rfl (by norm_num))
    have h5 : expTwoSubOne^[5] (0.8 : ℝ) < (3 : ℝ) / 7 :=
      expTwoSubOne_lt_of_lt h4
        (expTwoSubOne_lt_rat 20 39 (by norm_num) (by norm_num) rfl (by norm_num))
    have h6 : expTwoSubOne^[6] (0.8 : ℝ) < (8 : ℝ) / 23 :=
      expTwoSubOne_lt_of_lt h5
        (expTwoSubOne_lt_rat 3 7 (by norm_num) (by norm_num) rfl (by norm_num))
    have h7 : expTwoSubOne^[7] (0.8 : ℝ) < (3 : ℝ) / 11 :=
      expTwoSubOne_lt_of_lt h6
        (expTwoSubOne_lt_rat 8 23 (by norm_num) (by norm_num) rfl (by norm_num))
    have h8 : expTwoSubOne^[8] (0.8 : ℝ) < (5 : ℝ) / 24 :=
      expTwoSubOne_lt_of_lt h7
        (expTwoSubOne_lt_rat 3 11 (by norm_num) (by norm_num) rfl (by norm_num))
    have h9 : expTwoSubOne^[9] (0.8 : ℝ) < (1 : ℝ) / 5 :=
      expTwoSubOne_lt_of_lt h8
        (expTwoSubOne_lt_rat 5 24 (by norm_num) (by norm_num) rfl (by norm_num))
    linarith

end Example4

end Papers.arxiv_2404_11629
