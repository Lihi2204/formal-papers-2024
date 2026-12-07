module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Closed-Form Expectation Reductions and Asymptotic Limits for Balanced Quasi-Arcs

This module establishes the binomial-ratio identities, harmonic-to-closed-form expectation
reductions, geometric-series finite-$x$ upper bounds, `limsup` bounds, and exact asymptotic limits
for balanced quasi-arc constructions (both with distinct fundamental points and with repeated
fundamental points of multiplicity $y$) in Section 4 of Anina Gruica, Maria
Montanucci, and Ferdinando Zullo, *The Geometry of Codes for Random Access in DNA Storage*
(`arXiv:2411.08924v2`).

## Main declarations

* `Papers.arxiv_2411_08924.choose_div_choose_eq_prod_range`,
  `Papers.arxiv_2411_08924.choose_div_choose_sub_one`,
  `Papers.arxiv_2411_08924.sum_range_choose_div_choose`: product, linear-ratio, and hockey-stick
  ratio sum identities for binomial coefficients.
* `Papers.arxiv_2411_08924.distinctQuasiArcExpectationFormula`,
  `Papers.arxiv_2411_08924.distinctQuasiArcExpectationFormula_eq_harmonic_sub_sum`:
  closed-form formula for $\mathbb{E}[\tau_F(\mathcal{G}_x)]$ and its reduction from Lemma 2.6.
* `Papers.arxiv_2411_08924.distinctQuasiArcUpperBound`,
  `Papers.arxiv_2411_08924.distinctQuasiArcExpectationFormula_le_upperBound`,
  `Papers.arxiv_2411_08924.tendsto_distinctQuasiArcUpperBound`,
  `Papers.arxiv_2411_08924.tendsto_distinctQuasiArcExpectationFormula`,
  `Papers.arxiv_2411_08924.limsup_distinctQuasiArcExpectationFormula_le`: finite-$x$ geometric
  upper bound, `limsup` bound, and exact limit $3 - 1 / 6$ as $x \to \infty$.
* `Papers.arxiv_2411_08924.multQuasiArcExpectationFormula`,
  `Papers.arxiv_2411_08924.multQuasiArcExpectationFormula_eq_harmonic_sub_sum`:
  closed-form formula for $\mathbb{E}[\tau_F(\mathcal{G}_{x, y})]$ and its reduction from
  Lemma 2.6.
* `Papers.arxiv_2411_08924.sum_choose_div_choose_six_mul_sub_one`,
  `Papers.arxiv_2411_08924.tendsto_claim_maria`,
  `Papers.arxiv_2411_08924.isEquivalent_claim_maria`: closed-form rational evaluation and
  $8 / 225$ asymptotic limit of the secondary binomial sum.
* `Papers.arxiv_2411_08924.equalMultQuasiArcUpperBound`,
  `Papers.arxiv_2411_08924.multQuasiArcExpectationFormula_self_le_upperBound`,
  `Papers.arxiv_2411_08924.tendsto_equalMultQuasiArcUpperBound`,
  `Papers.arxiv_2411_08924.tendsto_multQuasiArcExpectationFormula_self`,
  `Papers.arxiv_2411_08924.limsup_multQuasiArcExpectationFormula_self_le`: finite-$x$ geometric
  upper bound, `limsup` bound, and exact limit $3 - 53 / 150$ for equal multiplicity $y = x$.

## Source correspondence

* Section 4.1: Corollary 4.3 (`\label{cor:expconstr}`, `main.tex:469-500`),
  Theorem 4.5 (`main.tex:513-539`).
* Section 4.2: Corollary 4.7 (`\label{cor:expconstrm}`, `main.tex:572-599`),
  Theorem 4.8 (`main.tex:603-680`), Claim A (`\label{cl:maria}`, `main.tex:627-654`).
-/

public section

namespace Papers.arxiv_2411_08924

private lemma choose_succ_right_real (a s : ℕ) :
    (Nat.choose a (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
      (Nat.choose a s : ℝ) * ((a : ℝ) - (s : ℝ)) := by
  by_cases hsa : s ≤ a
  · have hcast : ((Nat.choose a (s + 1) * (s + 1) : ℕ) : ℝ) =
        ((Nat.choose a s * (a - s) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq a s
    simpa [Nat.cast_mul, Nat.cast_sub hsa] using hcast
  · have hlt : a < s := Nat.lt_of_not_ge hsa
    simp [Nat.choose_eq_zero_of_lt (by omega : a < s + 1), Nat.choose_eq_zero_of_lt hlt]

private lemma choose_mul_factorial_eq_prod_range (a s : ℕ) :
    (Nat.choose a s : ℝ) * (Nat.factorial s : ℝ) =
      ∏ i ∈ Finset.range s, ((a : ℝ) - (i : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih]
    linear_combination (Nat.factorial s : ℝ) * choose_succ_right_real a s

/-- For $s \le b$, the real ratio of two binomial coefficients with the same lower index $s$
equals the product of shifted linear ratios $\prod_{i=0}^{s-1} (a - i) / (b - i)$. -/
theorem choose_div_choose_eq_prod_range (a b s : ℕ) (hsb : s ≤ b) :
    (Nat.choose a s : ℝ) / (Nat.choose b s : ℝ) =
      ∏ i ∈ Finset.range s, ((a : ℝ) - (i : ℝ)) / ((b : ℝ) - (i : ℝ)) := by
  have hfac : (Nat.factorial s : ℝ) ≠ 0 := by positivity
  have hchoose : (Nat.choose b s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsb).ne'
  rw [Finset.prod_div_distrib, ← choose_mul_factorial_eq_prod_range a s,
    ← choose_mul_factorial_eq_prod_range b s, div_eq_div_iff hchoose (mul_ne_zero hchoose hfac)]
  ring

/-- For $s < a$, the ratio $\binom{a}{s} / \binom{a - 1}{s}$ in $\mathbb{R}$ simplifies to
$a / (a - s)$. -/
theorem choose_div_choose_sub_one (a s : ℕ) (hsa : s < a) :
    (Nat.choose a s : ℝ) / (Nat.choose (a - 1) s : ℝ) = (a : ℝ) / ((a - s : ℕ) : ℝ) := by
  have hle : s ≤ a - 1 := by omega
  have hmul : Nat.choose a s * (a - s) = a * Nat.choose (a - 1) s := by
    have hsymm1 : Nat.choose a s = Nat.choose a (a - s) := (Nat.choose_symm (by omega)).symm
    have hsymm2 : Nat.choose (a - 1) s = Nat.choose (a - 1) (a - 1 - s) :=
      (Nat.choose_symm hle).symm
    have hsucc := Nat.add_one_mul_choose_eq (a - 1) (a - 1 - s)
    have ha1 : a - 1 + 1 = a := by omega
    have hs1 : a - 1 - s + 1 = a - s := by omega
    rw [hsymm1, hsymm2]
    linarith [ha1 ▸ hs1 ▸ hsucc]
  have hchoose_pos : (Nat.choose (a - 1) s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hsub_pos : ((a - s : ℕ) : ℝ) ≠ 0 := by
    have : 0 < a - s := by omega
    exact_mod_cast this.ne'
  rw [div_eq_div_iff hchoose_pos hsub_pos]
  exact_mod_cast hmul

private lemma sum_choose_add_self (M m : ℕ) :
    ∑ T ∈ Finset.range (m + 1), Nat.choose (M + T) T = Nat.choose (M + m + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : M + (m + 1) = M + m + 1 := by omega
    rw [h1, Nat.choose_succ_succ (M + m + 1) m]

/-- Hockey-stick evaluation of a full binomial-ratio sum: for $a \le b$,
$\sum_{s=0}^{a} \binom{a}{s} / \binom{b}{s} = (b + 1) / (b + 1 - a)$. -/
theorem sum_range_choose_div_choose (a b : ℕ) (hab : a ≤ b) :
    ∑ s ∈ Finset.range (a + 1), (Nat.choose a s : ℝ) / (Nat.choose b s : ℝ) =
      ((b + 1 : ℕ) : ℝ) / ((b + 1 - a : ℕ) : ℝ) := by
  have hba_ne : (Nat.choose b a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hab).ne'
  have hterm (s : ℕ) (hs : s ∈ Finset.range (a + 1)) :
      (Nat.choose a s : ℝ) / (Nat.choose b s : ℝ) =
        (Nat.choose (b - s) (a - s) : ℝ) / (Nat.choose b a : ℝ) := by
    rw [Finset.mem_range] at hs
    have hsa : s ≤ a := by omega
    have hmul : (Nat.choose b a : ℝ) * (Nat.choose a s : ℝ) =
        (Nat.choose b s : ℝ) * (Nat.choose (b - s) (a - s) : ℝ) := by
      exact_mod_cast Nat.choose_mul hsa (n := b)
    have hbs_ne : (Nat.choose b s : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (hsa.trans hab)).ne'
    rw [div_eq_div_iff hbs_ne hba_ne]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_range_reflect]
  have hsum :
      ∑ j ∈ Finset.range (a + 1), (Nat.choose (b - (a + 1 - 1 - j)) (a - (a + 1 - 1 - j)) : ℝ) =
        (Nat.choose (b + 1) a : ℝ) := by
    have hcongr :
        ∑ j ∈ Finset.range (a + 1), Nat.choose (b - (a + 1 - 1 - j)) (a - (a + 1 - 1 - j)) =
          ∑ j ∈ Finset.range (a + 1), Nat.choose (b - a + j) j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : b - (a + 1 - 1 - j) = b - a + j := by omega
      have h2 : a - (a + 1 - 1 - j) = j := by omega
      rw [h1, h2]
    have hval := sum_choose_add_self (b - a) a
    have hb1 : b - a + a + 1 = b + 1 := by omega
    rw [hb1] at hval
    exact_mod_cast hcongr.trans hval
  rw [hsum]
  simpa using choose_div_choose_sub_one (b + 1) a (by omega)

/-- Closed-form expression for the expected random access cost of a balanced quasi-arc of weight $x$
with distinct fundamental points. -/
noncomputable def distinctQuasiArcExpectationFormula (x : ℕ) : ℝ :=
  3 + 2 / (3 * (x : ℝ) + 1) -
    2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
      ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
    ∑ s ∈ Finset.Icc 3 (x + 2),
      ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ))

theorem distinctQuasiArcExpectationFormula_def (x : ℕ) :
    distinctQuasiArcExpectationFormula x =
      3 + 2 / (3 * (x : ℝ) + 1) -
        2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
        ∑ s ∈ Finset.Icc 3 (x + 2),
          ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ)) := by
  rfl

private lemma harmonic_mul_sub_sum_choose_div (N : ℕ) (hN : 3 ≤ N) :
    (N : ℝ) * (harmonic N : ℝ) -
      ∑ s ∈ Finset.Icc 3 (N - 1), (Nat.choose N s : ℝ) / (Nat.choose (N - 1) s : ℝ) =
    (N : ℝ) / ((N - 2 : ℕ) : ℝ) + (N : ℝ) / ((N - 1 : ℕ) : ℝ) + 1 := by
  have hsum :
      ∑ s ∈ Finset.Icc 3 (N - 1), (Nat.choose N s : ℝ) / (Nat.choose (N - 1) s : ℝ) =
        ∑ i ∈ Finset.range (N - 3), (N : ℝ) * (((i + 1 : ℕ) : ℝ))⁻¹ := by
    have hIcc : Finset.Icc 3 (N - 1) = Finset.Ico 3 N := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hcongr :
        ∑ s ∈ Finset.Icc 3 (N - 1), (Nat.choose N s : ℝ) / (Nat.choose (N - 1) s : ℝ) =
          ∑ s ∈ Finset.Ico 3 N, (N : ℝ) / ((N - s : ℕ) : ℝ) := by
      rw [hIcc]
      exact Finset.sum_congr rfl fun s hs ↦ choose_div_choose_sub_one N s (Finset.mem_Ico.mp hs).2
    rw [hcongr, Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hsub : N - (3 + (N - 3 - 1 - i)) = i + 1 := by omega
    rw [hsub, div_eq_mul_inv]
  have hharm :
      (N : ℝ) * (harmonic N : ℝ) =
        (∑ i ∈ Finset.range (N - 3), (N : ℝ) * (((i + 1 : ℕ) : ℝ))⁻¹) +
          (N : ℝ) / ((N - 2 : ℕ) : ℝ) + (N : ℝ) / ((N - 1 : ℕ) : ℝ) + 1 := by
    have hNdecomp : N = (N - 3) + 1 + 1 + 1 := by omega
    conv_lhs => rw [hNdecomp, harmonic]
    simp only [Finset.sum_range_succ, Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [← hNdecomp, mul_add, mul_add, mul_add, Finset.mul_sum]
    have h1 : (N - 3 + 1 : ℕ) = N - 2 := by omega
    have h2 : (N - 3 + 1 + 1 : ℕ) = N - 1 := by omega
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < N).ne'
    rw [h2, h1, mul_inv_cancel₀ hN0]
    ring
  rw [hharm, hsum]
  ring

private lemma choose_two_cast_real (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  have hcast : (Nat.choose n 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- Algebraic reduction of the harmonic expectation sum to `distinctQuasiArcExpectationFormula x`
when `alphaF` takes the distinct-point balanced quasi-arc values. -/
theorem distinctQuasiArcExpectationFormula_eq_harmonic_sub_sum (x : ℕ) (alphaF : ℕ → ℕ)
    (h1 : alphaF 1 = 1) (h2 : alphaF 2 = 2 * Nat.choose (x + 2) 2 + x)
    (hs : ∀ s ∈ Finset.Icc 3 (3 * x + 2),
      alphaF s = Nat.choose (3 * x + 3) s - Nat.choose (x + 2) s) :
    ((3 * x + 3 : ℕ) : ℝ) * (harmonic (3 * x + 3) : ℝ) -
      ∑ s ∈ Finset.Ico 1 (3 * x + 3), (alphaF s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) =
    distinctQuasiArcExpectationFormula x := by
  have hsplit :
      ∑ s ∈ Finset.Ico 1 (3 * x + 3), (alphaF s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) =
        (alphaF 1 : ℝ) / (Nat.choose (3 * x + 2) 1 : ℝ) +
          (alphaF 2 : ℝ) / (Nat.choose (3 * x + 2) 2 : ℝ) +
          ∑ s ∈ Finset.Icc 3 (3 * x + 2), (alphaF s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) := by
    have hIco1 : Finset.Ico 1 (3 * x + 3) = insert 1 (Finset.Ico 2 (3 * x + 3)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIco2 : Finset.Ico 2 (3 * x + 3) = insert 2 (Finset.Icc 3 (3 * x + 2)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIco1, Finset.sum_insert (by simp), hIco2, Finset.sum_insert (by simp), add_assoc]
  have htail :
      ∑ s ∈ Finset.Icc 3 (3 * x + 2), (alphaF s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) =
        (∑ s ∈ Finset.Icc 3 (3 * x + 2),
          (Nat.choose (3 * x + 3) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ)) -
        ∑ s ∈ Finset.Icc 3 (x + 2),
          ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ)) := by
    have hdiff :
        ∑ s ∈ Finset.Icc 3 (3 * x + 2), (alphaF s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) =
          (∑ s ∈ Finset.Icc 3 (3 * x + 2),
            (Nat.choose (3 * x + 3) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ)) -
          ∑ s ∈ Finset.Icc 3 (3 * x + 2),
            (Nat.choose (x + 2) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hsmem ↦ ?_
      rw [hs s hsmem, Nat.cast_sub (Nat.choose_le_choose s (by omega)), sub_div]
    have htrunc :
        ∑ s ∈ Finset.Icc 3 (3 * x + 2),
          (Nat.choose (x + 2) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) =
        ∑ s ∈ Finset.Icc 3 (x + 2),
          ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ)) := by
      have hsub : Finset.Icc 3 (x + 2) ⊆ Finset.Icc 3 (3 * x + 2) :=
        Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        simpa [add_assoc] using choose_div_choose_eq_prod_range (x + 2) (3 * x + 2) s (by omega)
      · intro s hs1 hs2
        rw [Finset.mem_Icc] at hs1 hs2
        simp [Nat.choose_eq_zero_of_lt (by omega : x + 2 < s)]
    rw [hdiff, htrunc]
  have hharm := harmonic_mul_sub_sum_choose_div (3 * x + 3) (by omega)
  have h1val : (alphaF 1 : ℝ) / (Nat.choose (3 * x + 2) 1 : ℝ) = 1 / (3 * (x : ℝ) + 2) := by
    rw [h1]; push_cast; simp
  have h2val :
      (alphaF 2 : ℝ) / (Nat.choose (3 * x + 2) 2 : ℝ) =
        2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) := by
    rw [h2, Nat.cast_add, Nat.cast_mul, choose_two_cast_real (x + 2),
      choose_two_cast_real (3 * x + 2)]
    have hx1 : ((x + 2 - 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by
      exact_mod_cast (by omega : x + 2 - 1 = x + 1)
    have hx2 : ((3 * x + 2 - 1 : ℕ) : ℝ) = 3 * (x : ℝ) + 1 := by
      exact_mod_cast (by omega : 3 * x + 2 - 1 = 3 * x + 1)
    rw [hx1, hx2]; push_cast; field_simp
  rw [hsplit, htail, h1val, h2val, distinctQuasiArcExpectationFormula_def]
  have hN1 : (3 * x + 3 - 1 : ℕ) = 3 * x + 2 := by omega
  have hN2 : (3 * x + 3 - 2 : ℕ) = 3 * x + 1 := by omega
  rw [hN1, hN2] at hharm
  have hlin :
      ((3 * x + 3 : ℕ) : ℝ) * (harmonic (3 * x + 3) : ℝ) -
        ∑ s ∈ Finset.Icc 3 (3 * x + 2),
          (Nat.choose (3 * x + 3) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) -
        1 / (3 * (x : ℝ) + 2) =
      3 + 2 / (3 * (x : ℝ) + 1) := by
    rw [hharm]; push_cast; field_simp; ring
  linarith

/-- Explicit finite-$x$ upper bound sequence for `distinctQuasiArcExpectationFormula x`, obtained by
bounding $(x + 2 - i) / (3x + 2 - i) \le 1 / 3$ for $i \ge 2$ and summing the geometric series. -/
noncomputable def distinctQuasiArcUpperBound (x : ℕ) : ℝ :=
  3 + 2 / (3 * (x : ℝ) + 1) -
    2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
      ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
    (((x : ℝ) + 2) * ((x : ℝ) + 1)) / ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) *
      (1 / 2 - (1 / 2) * (1 / 3 : ℝ) ^ x)

theorem distinctQuasiArcUpperBound_def (x : ℕ) :
    distinctQuasiArcUpperBound x =
      3 + 2 / (3 * (x : ℝ) + 1) -
        2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
        (((x : ℝ) + 2) * ((x : ℝ) + 1)) / ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) *
          (1 / 2 - (1 / 2) * (1 / 3 : ℝ) ^ x) := by
  rfl

private lemma sum_Icc_one_third_pow (x : ℕ) :
    ∑ s ∈ Finset.Icc 3 (x + 2), (1 / 3 : ℝ) ^ (s - 2) = 1 / 2 - (1 / 2) * (1 / 3 : ℝ) ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hIcc : Finset.Icc 3 (x + 1 + 2) = insert (x + 3) (Finset.Icc 3 (x + 2)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hsub : x + 3 - 2 = x + 1 := by omega
    rw [hsub, pow_succ]; ring

/-- For every $x \in \mathbb{N}$, `distinctQuasiArcExpectationFormula x` is bounded above by
`distinctQuasiArcUpperBound x`. -/
theorem distinctQuasiArcExpectationFormula_le_upperBound (x : ℕ) :
    distinctQuasiArcExpectationFormula x ≤ distinctQuasiArcUpperBound x := by
  rw [distinctQuasiArcExpectationFormula_def, distinctQuasiArcUpperBound_def,
    ← sum_Icc_one_third_pow x, Finset.mul_sum]
  gcongr with s hs
  rw [Finset.mem_Icc] at hs
  have hrange : Finset.range s = insert 0 (insert 1 (Finset.Ico 2 s)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
  have h01 :
      (((x : ℝ) + 2 - (0 : ℕ)) / (3 * (x : ℝ) + 2 - (0 : ℕ))) *
        (((x : ℝ) + 2 - (1 : ℕ)) / (3 * (x : ℝ) + 2 - (1 : ℕ))) =
      (((x : ℝ) + 2) * ((x : ℝ) + 1)) / ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) := by
    push_cast; rw [div_mul_div_comm]; ring
  rw [← mul_assoc, h01]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpow : (1 / 3 : ℝ) ^ (s - 2) = ∏ _i ∈ Finset.Ico 2 s, (3 : ℝ)⁻¹ := by
    simp [Finset.prod_const, Nat.card_Ico]
  rw [hpow]
  gcongr with i hi
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have hnum : 0 ≤ (x : ℝ) + 2 - (i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ x + 2))
    have hden : 0 < 3 * (x : ℝ) + 2 - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : i < 3 * x + 2))
    exact div_nonneg hnum hden.le
  · rw [Finset.mem_Ico] at hi
    have hden : 0 < 3 * (x : ℝ) + 2 - (i : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : i < 3 * x + 2))
    rw [div_le_iff₀ hden]
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    linarith

private lemma tendsto_linear_div_linear (a b c d : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℕ ↦ (a * (x : ℝ) + b) / (c * (x : ℝ) + d))
      Filter.atTop (nhds (a / c)) := by
  have hatTop : Filter.Tendsto (fun x : ℕ ↦ c * (x : ℝ) + d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop d
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  have hcomb :
      Filter.Tendsto (fun x : ℕ ↦ a / c + (b - a * d / c) * (c * (x : ℝ) + d)⁻¹)
        Filter.atTop (nhds (a / c + (b - a * d / c) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hatTop))
  rw [mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hatTop.eventually_gt_atTop 0] with x hx
  have hne : c * (x : ℝ) + d ≠ 0 := hx.ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp; ring

/-- The finite-$x$ upper bound `distinctQuasiArcUpperBound x` converges to $3 - 1 / 6$ as
$x \to \infty$. -/
theorem tendsto_distinctQuasiArcUpperBound :
    Filter.Tendsto distinctQuasiArcUpperBound Filter.atTop (nhds (3 - 1 / 6 : ℝ)) := by
  have h1 := tendsto_linear_div_linear 0 2 3 1 (by norm_num)
  have h2a := tendsto_linear_div_linear 1 2 3 2 (by norm_num)
  have h2b := tendsto_linear_div_linear 1 1 3 1 (by norm_num)
  have h2c := tendsto_linear_div_linear 1 0 3 2 (by norm_num)
  have h2d := tendsto_linear_div_linear 0 1 3 1 (by norm_num)
  have hpow : Filter.Tendsto (fun x : ℕ ↦ (1 / 3 : ℝ) ^ x) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgeom : Filter.Tendsto (fun x : ℕ ↦ (1 / 2 : ℝ) - (1 / 2) * (1 / 3 : ℝ) ^ x)
      Filter.atTop (nhds (1 / 2 - (1 / 2) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  have hcomb :=
    ((tendsto_const_nhds (x := (3 : ℝ))).add h1).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ((h2a.mul h2b).add (h2c.mul h2d))) |>.add
      ((h2a.mul h2b).mul hgeom)
  have hlim :
      (3 : ℝ) + 0 / 3 - 2 * (1 / 3 * (1 / 3) + 1 / 3 * (0 / 3)) +
        1 / 3 * (1 / 3) * (1 / 2 - 1 / 2 * 0) = 3 - 1 / 6 := by norm_num
  rw [hlim] at hcomb
  refine hcomb.congr fun x ↦ ?_
  rw [distinctQuasiArcUpperBound_def]
  have hden1 : (3 * (x : ℝ) + 2) ≠ 0 := by positivity
  have hden2 : (3 * (x : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

private lemma sum_Icc_three_choose_div_choose (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ s ∈ Finset.Icc 3 a, (Nat.choose a s : ℝ) / (Nat.choose b s : ℝ) =
      ((b + 1 : ℕ) : ℝ) / ((b + 1 - a : ℕ) : ℝ) - 1 - (a : ℝ) / (b : ℝ) -
        ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
  have hfull := sum_range_choose_div_choose a b hab
  have hrange : Finset.range (a + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 a))) := by
    ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)] at hfull
  have hs0 : (Nat.choose a 0 : ℝ) / (Nat.choose b 0 : ℝ) = 1 := by simp
  have hs1 : (Nat.choose a 1 : ℝ) / (Nat.choose b 1 : ℝ) = (a : ℝ) / (b : ℝ) := by simp
  have hs2 :
      (Nat.choose a 2 : ℝ) / (Nat.choose b 2 : ℝ) =
        ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
    rw [choose_two_cast_real a, choose_two_cast_real b]
    have hb2 : 2 ≤ b := ha.trans hab
    have hden : (b : ℝ) * ((b - 1 : ℕ) : ℝ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by omega : 0 < b).ne')
        (by exact_mod_cast (by omega : 0 < b - 1).ne')
    field_simp
  rw [hs0, hs1, hs2] at hfull
  linarith

/-- Exact limit `distinctQuasiArcExpectationFormula x → 3 - 1 / 6` as $x \to \infty$. -/
theorem tendsto_distinctQuasiArcExpectationFormula :
    Filter.Tendsto distinctQuasiArcExpectationFormula Filter.atTop (nhds (3 - 1 / 6 : ℝ)) := by
  have h1 := tendsto_linear_div_linear 0 2 3 1 (by norm_num)
  have h2a := tendsto_linear_div_linear 1 2 3 2 (by norm_num)
  have h2b := tendsto_linear_div_linear 1 1 3 1 (by norm_num)
  have h2c := tendsto_linear_div_linear 1 0 3 2 (by norm_num)
  have h2d := tendsto_linear_div_linear 0 1 3 1 (by norm_num)
  have h3 := tendsto_linear_div_linear 3 3 2 1 (by norm_num)
  have hcomb :=
    ((tendsto_const_nhds (x := (3 : ℝ))).add h1).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul ((h2a.mul h2b).add (h2c.mul h2d))) |>.add
      (((h3.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub h2a).sub (h2a.mul h2b))
  have hlim :
      (3 : ℝ) + 0 / 3 - 2 * (1 / 3 * (1 / 3) + 1 / 3 * (0 / 3)) +
        (3 / 2 - 1 - 1 / 3 - 1 / 3 * (1 / 3)) = 3 - 1 / 6 := by norm_num
  rw [hlim] at hcomb
  refine hcomb.congr fun x ↦ ?_
  rw [distinctQuasiArcExpectationFormula_def]
  have hprod_sum :
      ∑ s ∈ Finset.Icc 3 (x + 2),
        ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ)) =
      ∑ s ∈ Finset.Icc 3 (x + 2), (Nat.choose (x + 2) s : ℝ) / (Nat.choose (3 * x + 2) s : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    simpa [add_assoc] using
      (choose_div_choose_eq_prod_range (x + 2) (3 * x + 2) s (by omega)).symm
  rw [hprod_sum, sum_Icc_three_choose_div_choose (x + 2) (3 * x + 2) (by omega) (by omega)]
  have hsub1 : (3 * x + 2 + 1 - (x + 2) : ℕ) = 2 * x + 1 := by omega
  have hsub2 : (x + 2 - 1 : ℕ) = x + 1 := by omega
  have hsub3 : (3 * x + 2 - 1 : ℕ) = 3 * x + 1 := by omega
  rw [hsub1, hsub2, hsub3]
  push_cast
  have hden1 : (3 * (x : ℝ) + 2) ≠ 0 := by positivity
  have hden2 : (3 * (x : ℝ) + 1) ≠ 0 := by positivity
  have hden3 : (2 * (x : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

private lemma eventually_le_add_of_le_of_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hle : ∀ᶠ x in Filter.atTop, u x ≤ v x) (hv : Filter.Tendsto v Filter.atTop (nhds L))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, u x ≤ L + ε := by
  have hlt : L < L + ε := by linarith
  filter_upwards [hle, hv.eventually (Iic_mem_nhds hlt)] with x hx1 hx2
  exact hx1.trans hx2

private lemma limsup_le_of_le_of_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (h0 : ∀ᶠ x in Filter.atTop, 0 ≤ u x)
    (hle : ∀ᶠ x in Filter.atTop, u x ≤ v x) (hv : Filter.Tendsto v Filter.atTop (nhds L)) :
    Filter.limsup u Filter.atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop h0)
    (eventually_le_add_of_le_of_tendsto hle hv ε hε)

/-- For every $\varepsilon > 0$, `distinctQuasiArcExpectationFormula x ≤ 3 - 1 / 6 + ε` holds
eventually as $x \to \infty$. -/
theorem eventually_distinctQuasiArcExpectationFormula_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, distinctQuasiArcExpectationFormula x ≤ 3 - 1 / 6 + ε :=
  eventually_le_add_of_le_of_tendsto
    (Filter.Eventually.of_forall distinctQuasiArcExpectationFormula_le_upperBound)
    tendsto_distinctQuasiArcUpperBound ε hε

/-- Boundedness above of `distinctQuasiArcExpectationFormula` along `Filter.atTop`. -/
theorem isBoundedUnder_le_distinctQuasiArcExpectationFormula :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop distinctQuasiArcExpectationFormula :=
  ⟨3 - 1 / 6 + 1, eventually_distinctQuasiArcExpectationFormula_le 1 zero_lt_one⟩

/-- The asymptotic upper bound
$\limsup_{x \to \infty} \mathrm{distinctQuasiArcExpectationFormula}(x) \le 3 - 1 / 6$. -/
theorem limsup_distinctQuasiArcExpectationFormula_le :
    Filter.limsup distinctQuasiArcExpectationFormula Filter.atTop ≤ 3 - 1 / 6 := by
  refine limsup_le_of_le_of_tendsto ?_
    (Filter.Eventually.of_forall distinctQuasiArcExpectationFormula_le_upperBound)
    tendsto_distinctQuasiArcUpperBound
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [distinctQuasiArcExpectationFormula_def]
  have hsub :
      2 * (((x : ℝ) + 2) * ((x : ℝ) + 1) + (x : ℝ)) /
        ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hdiv : 0 ≤ 2 / (3 * (x : ℝ) + 1) := by positivity
  have hsum :
      0 ≤ ∑ s ∈ Finset.Icc 3 (x + 2),
        ∏ i ∈ Finset.range s, ((x : ℝ) + 2 - (i : ℝ)) / (3 * (x : ℝ) + 2 - (i : ℝ)) := by
    refine Finset.sum_nonneg fun s hs ↦ Finset.prod_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hs; rw [Finset.mem_range] at hi
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ x + 2)))
      (sub_pos.mpr (by exact_mod_cast (by omega : i < 3 * x + 2))).le
  linarith

/-- Closed-form expression for the expected random access cost of a balanced quasi-arc of weight $x$
with fundamental points of multiplicity $y$. -/
noncomputable def multQuasiArcExpectationFormula (x y : ℕ) : ℝ :=
  3 + 2 / (3 * (x : ℝ) + 3 * (y : ℝ) - 2) -
    ((y : ℝ) - 1) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) -
    (2 * ((x : ℝ) * (y : ℝ) + (Nat.choose x 2 : ℝ)) +
      (y : ℝ) * (3 * (x : ℝ) + 2 * (y : ℝ)) + (y : ℝ) * ((y : ℝ) - 1) / 2) /
      (Nat.choose (3 * x + 3 * y - 1) 2 : ℝ) +
    ∑ s ∈ Finset.Icc 3 (x + 2 * y),
      ∏ i ∈ Finset.range s,
        ((x : ℝ) + 2 * (y : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - (i : ℝ) - 1) +
    ∑ s ∈ Finset.Icc 3 (y + 1),
      (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ)

theorem multQuasiArcExpectationFormula_def (x y : ℕ) :
    multQuasiArcExpectationFormula x y =
      3 + 2 / (3 * (x : ℝ) + 3 * (y : ℝ) - 2) -
        ((y : ℝ) - 1) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) -
        (2 * ((x : ℝ) * (y : ℝ) + (Nat.choose x 2 : ℝ)) +
          (y : ℝ) * (3 * (x : ℝ) + 2 * (y : ℝ)) + (y : ℝ) * ((y : ℝ) - 1) / 2) /
          (Nat.choose (3 * x + 3 * y - 1) 2 : ℝ) +
        ∑ s ∈ Finset.Icc 3 (x + 2 * y),
          ∏ i ∈ Finset.range s,
            ((x : ℝ) + 2 * (y : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - (i : ℝ) - 1) +
        ∑ s ∈ Finset.Icc 3 (y + 1),
          (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) := by
  rfl

private lemma choose_add_mul_le_choose_add (b a s : ℕ) (hs : 1 ≤ s) :
    Nat.choose a s + Nat.choose a (s - 1) * b ≤ Nat.choose (a + b) s := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hs_eq : s = s - 1 + 1 := by omega
    have hstep : Nat.choose (a + (b + 1)) s =
        Nat.choose (a + b) (s - 1) + Nat.choose (a + b) s := by
      rw [← add_assoc]
      conv_lhs => rw [hs_eq]
      simpa [← hs_eq] using Nat.choose_succ_succ (a + b) (s - 1)
    have hmono : Nat.choose a (s - 1) ≤ Nat.choose (a + b) (s - 1) :=
      Nat.choose_le_choose (s - 1) (by omega)
    rw [Nat.mul_succ, ← add_assoc, hstep]; omega

private lemma choose_mult_sub_le (x y s : ℕ) (hs : 1 ≤ s) :
    Nat.choose (x + 2 * y) s + 2 * Nat.choose y (s - 1) * x ≤
      Nat.choose (3 * x + 3 * y) s := by
  have h1 : 2 * Nat.choose y (s - 1) * x ≤ Nat.choose (x + 2 * y) (s - 1) * (2 * x + y) := by
    calc
      2 * Nat.choose y (s - 1) * x = Nat.choose y (s - 1) * (2 * x) := by ring
      _ ≤ Nat.choose (x + 2 * y) (s - 1) * (2 * x + y) :=
        Nat.mul_le_mul (Nat.choose_le_choose (s - 1) (by omega)) (by omega)
  have h2 := choose_add_mul_le_choose_add (2 * x + y) (x + 2 * y) s hs
  have h3 : x + 2 * y + (2 * x + y) = 3 * x + 3 * y := by omega
  rw [h3] at h2; omega

/-- Algebraic reduction of the harmonic expectation sum to `multQuasiArcExpectationFormula x y`
when `alphaF` takes the multiplicity-$y$ balanced quasi-arc values. -/
theorem multQuasiArcExpectationFormula_eq_harmonic_sub_sum (x y : ℕ) (hy : 1 ≤ y)
    (alphaF : ℕ → ℕ) (h1 : alphaF 1 = y)
    (h2 : alphaF 2 = 2 * (x * y + Nat.choose x 2) + y * (3 * x + 2 * y) + y * (y - 1) / 2)
    (hs : ∀ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
      alphaF s = Nat.choose (3 * x + 3 * y) s - Nat.choose (x + 2 * y) s -
        2 * Nat.choose y (s - 1) * x) :
    ((3 * x + 3 * y : ℕ) : ℝ) * (harmonic (3 * x + 3 * y) : ℝ) -
      ∑ s ∈ Finset.Ico 1 (3 * x + 3 * y),
        (alphaF s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
    multQuasiArcExpectationFormula x y := by
  have hsplit :
      ∑ s ∈ Finset.Ico 1 (3 * x + 3 * y),
        (alphaF s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
        (alphaF 1 : ℝ) / (Nat.choose (3 * x + 3 * y - 1) 1 : ℝ) +
          (alphaF 2 : ℝ) / (Nat.choose (3 * x + 3 * y - 1) 2 : ℝ) +
          ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
            (alphaF s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) := by
    have hIco1 : Finset.Ico 1 (3 * x + 3 * y) = insert 1 (Finset.Ico 2 (3 * x + 3 * y)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hIco2 : Finset.Ico 2 (3 * x + 3 * y) =
        insert 2 (Finset.Icc 3 (3 * x + 3 * y - 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIco1, Finset.sum_insert (by simp), hIco2, Finset.sum_insert (by simp), add_assoc]
  have htail :
      ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
        (alphaF s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
        (∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
          (Nat.choose (3 * x + 3 * y) s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ)) -
        (∑ s ∈ Finset.Icc 3 (x + 2 * y),
          ∏ i ∈ Finset.range s,
            ((x : ℝ) + 2 * (y : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - (i : ℝ) - 1)) -
        ∑ s ∈ Finset.Icc 3 (y + 1),
          (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) := by
    have hdiff :
        ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
          (alphaF s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
          (∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
            (Nat.choose (3 * x + 3 * y) s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ)) -
          (∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
            (Nat.choose (x + 2 * y) s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ)) -
          ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
            (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) /
              (Nat.choose (3 * x + 3 * y - 1) s : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hsmem ↦ ?_
      have hle := choose_mult_sub_le x y s (by rw [Finset.mem_Icc] at hsmem; omega)
      rw [hs s hsmem, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have htrunc1 :
        ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
          (Nat.choose (x + 2 * y) s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
        ∑ s ∈ Finset.Icc 3 (x + 2 * y),
          ∏ i ∈ Finset.range s,
            ((x : ℝ) + 2 * (y : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - (i : ℝ) - 1) := by
      have hsub : Finset.Icc 3 (x + 2 * y) ⊆ Finset.Icc 3 (3 * x + 3 * y - 1) :=
        Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        rw [choose_div_choose_eq_prod_range (x + 2 * y) (3 * x + 3 * y - 1) s (by omega)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * x + 3 * y)]; push_cast; ring
      · intro s hs1 hs2
        rw [Finset.mem_Icc] at hs1 hs2
        simp [Nat.choose_eq_zero_of_lt (by omega : x + 2 * y < s)]
    have htrunc2 :
        ∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
          (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) /
            (Nat.choose (3 * x + 3 * y - 1) s : ℝ) =
        ∑ s ∈ Finset.Icc 3 (y + 1),
          (2 * (Nat.choose y (s - 1) : ℝ) * (x : ℝ)) /
            (Nat.choose (3 * x + 3 * y - 1) s : ℝ) := by
      have hsub : Finset.Icc 3 (y + 1) ⊆ Finset.Icc 3 (3 * x + 3 * y - 1) :=
        Finset.Icc_subset_Icc_right (by omega)
      rw [← Finset.sum_subset hsub]
      intro s hs1 hs2
      rw [Finset.mem_Icc] at hs1 hs2
      simp [Nat.choose_eq_zero_of_lt (by omega : y < s - 1)]
    rw [hdiff, htrunc1, htrunc2]
  have hharm := harmonic_mul_sub_sum_choose_div (3 * x + 3 * y) (by omega)
  have h1val :
      (alphaF 1 : ℝ) / (Nat.choose (3 * x + 3 * y - 1) 1 : ℝ) =
        (y : ℝ) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) := by
    rw [h1, Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ 3 * x + 3 * y)]
    push_cast; ring
  have h2val :
      (alphaF 2 : ℝ) =
        2 * ((x : ℝ) * (y : ℝ) + (Nat.choose x 2 : ℝ)) +
          (y : ℝ) * (3 * (x : ℝ) + 2 * (y : ℝ)) + (y : ℝ) * ((y : ℝ) - 1) / 2 := by
    rw [h2, ← Nat.choose_two_right y]; push_cast
    rw [choose_two_cast_real y, Nat.cast_sub hy]; push_cast; ring
  rw [hsplit, htail, h1val, h2val, multQuasiArcExpectationFormula_def]
  have hlin :
      ((3 * x + 3 * y : ℕ) : ℝ) * (harmonic (3 * x + 3 * y) : ℝ) -
        (∑ s ∈ Finset.Icc 3 (3 * x + 3 * y - 1),
          (Nat.choose (3 * x + 3 * y) s : ℝ) / (Nat.choose (3 * x + 3 * y - 1) s : ℝ)) -
        (y : ℝ) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) =
      3 + 2 / (3 * (x : ℝ) + 3 * (y : ℝ) - 2) -
        ((y : ℝ) - 1) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) := by
    rw [hharm, Nat.cast_sub (by omega : 1 ≤ 3 * x + 3 * y),
      Nat.cast_sub (by omega : 2 ≤ 3 * x + 3 * y)]
    push_cast
    have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have hden1 : 3 * (x : ℝ) + 3 * (y : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : 3 * (x : ℝ) + 3 * (y : ℝ) - 2 ≠ 0 := by linarith
    have hq2 : (3 * (x : ℝ) + 3 * (y : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - 2) =
        1 + 2 / (3 * (x : ℝ) + 3 * (y : ℝ) - 2) := by rw [one_add_div hden2]; ring
    have hq1 : (3 * (x : ℝ) + 3 * (y : ℝ)) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) -
        (y : ℝ) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) =
        1 - ((y : ℝ) - 1) / (3 * (x : ℝ) + 3 * (y : ℝ) - 1) := by
      rw [← sub_div, one_sub_div hden1]; ring
    linarith
  linarith

private lemma mul_sum_mul_choose_add_self (M m : ℕ) :
    (M + 2) * ∑ T ∈ Finset.range (m + 1), T * Nat.choose (M + T) T =
      (M + 1) * m * Nat.choose (M + m + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have h1 : M + (m + 1) = M + m + 1 := by omega
    rw [h1, Nat.choose_succ_succ (M + m + 1) m]
    have habs : (m + 1) * Nat.choose (M + m + 1) (m + 1) =
        (M + 1) * Nat.choose (M + m + 1) m := by
      have hsucc := Nat.choose_succ_right_eq (M + m + 1) m
      have hsub : M + m + 1 - m = M + 1 := by omega
      rw [hsub] at hsucc; linarith
    calc
      (M + 1) * m * Nat.choose (M + m + 1) m +
          (M + 2) * ((m + 1) * Nat.choose (M + m + 1) (m + 1)) =
        (M + 1) * m * Nat.choose (M + m + 1) m +
          (M + 2) * ((M + 1) * Nat.choose (M + m + 1) m) := by rw [habs]
      _ = (M + 1) * (m + 1) * Nat.choose (M + m + 1) m +
          (M + 1) * ((M + 1) * Nat.choose (M + m + 1) m) := by ring
      _ = (M + 1) * (m + 1) * Nat.choose (M + m + 1) m +
          (M + 1) * ((m + 1) * Nat.choose (M + m + 1) (m + 1)) := by rw [← habs]
      _ = (M + 1) * (m + 1) *
          (Nat.choose (M + m + 1) m + Nat.choose (M + m + 1) (m + 1)) := by ring

/-- Exact closed-form evaluation of the secondary binomial sum
$\sum_{s=3}^{x+1} 2 \binom{x}{s-1} x / \binom{6x-1}{s}$ for $x \ge 1$. -/
theorem sum_choose_div_choose_six_mul_sub_one (x : ℕ) (hx : 1 ≤ x) :
    ∑ s ∈ Finset.Icc 3 (x + 1),
      (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ) =
    (2 * (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) + 1) * (x : ℝ) * (16 * (x : ℝ) - 2)) /
      (((x : ℝ) + 1) * (6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2) *
        (5 * (x : ℝ)) * (5 * (x : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hx with rfl | hx2
  · simp
  · have hterm (s : ℕ) (hs : s ∈ Finset.Icc 3 (x + 1)) :
        (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ) =
          (2 * (x : ℝ)) / (((x : ℝ) + 1) * (Nat.choose (6 * x - 1) (x + 1) : ℝ)) *
            ((s : ℝ) * (Nat.choose (6 * x - 1 - s) (x + 1 - s) : ℝ)) := by
      rw [Finset.mem_Icc] at hs
      have habs : (x + 1) * Nat.choose x (s - 1) = s * Nat.choose (x + 1) s := by
        have h := Nat.add_one_mul_choose_eq x (s - 1)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at h; linarith
      have hmul :
          Nat.choose (6 * x - 1) (x + 1) * Nat.choose (x + 1) s =
            Nat.choose (6 * x - 1) s * Nat.choose (6 * x - 1 - s) (x + 1 - s) :=
        Nat.choose_mul hs.2
      have hcomb :
          (x + 1) * Nat.choose (6 * x - 1) (x + 1) * Nat.choose x (s - 1) =
            Nat.choose (6 * x - 1) s * (s * Nat.choose (6 * x - 1 - s) (x + 1 - s)) := by
        linear_combination (Nat.choose (6 * x - 1) (x + 1)) * habs + s * hmul
      have hcomb_real :
          (((x : ℝ) + 1) * (Nat.choose (6 * x - 1) (x + 1) : ℝ)) * (Nat.choose x (s - 1) : ℝ) =
            (Nat.choose (6 * x - 1) s : ℝ) *
              ((s : ℝ) * (Nat.choose (6 * x - 1 - s) (x + 1 - s) : ℝ)) := by
        exact_mod_cast hcomb
      have hden_s : (Nat.choose (6 * x - 1) s : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : s ≤ 6 * x - 1)).ne'
      have hden_x1 : (Nat.choose (6 * x - 1) (x + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : x + 1 ≤ 6 * x - 1)).ne'
      have hx1_ne : (x : ℝ) + 1 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff hden_s (mul_ne_zero hx1_ne hden_x1)]
      linear_combination 2 * (x : ℝ) * hcomb_real
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hreindex :
        ∑ s ∈ Finset.Icc 3 (x + 1),
          (s : ℝ) * (Nat.choose (6 * x - 1 - s) (x + 1 - s) : ℝ) =
        ∑ T ∈ Finset.range (x - 2 + 1),
          (((x : ℝ) + 1 - (T : ℝ)) * (Nat.choose (5 * x - 2 + T) T : ℝ)) := by
      have hIcc : Finset.Icc 3 (x + 1) = Finset.Ico 3 (x + 2) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hlen : x + 2 - 3 = x - 2 + 1 := by omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range, hlen, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mem_range] at hT
      have hsT : 3 + (x - 2 + 1 - 1 - T) = x + 1 - T := by omega
      have h1 : 6 * x - 1 - (x + 1 - T) = 5 * x - 2 + T := by omega
      have h2 : x + 1 - (x + 1 - T) = T := by omega
      rw [hsT, h1, h2, Nat.cast_sub (by omega : T ≤ x + 1)]; push_cast; ring
    have hsum1 :
        ∑ T ∈ Finset.range (x - 2 + 1), (Nat.choose (5 * x - 2 + T) T : ℝ) =
          (Nat.choose (6 * x - 3) (x - 2) : ℝ) := by
      have h := sum_choose_add_self (5 * x - 2) (x - 2)
      have hM : 5 * x - 2 + (x - 2) + 1 = 6 * x - 3 := by omega
      rw [hM] at h; exact_mod_cast h
    have hsum2 :
        5 * (x : ℝ) *
          (∑ T ∈ Finset.range (x - 2 + 1), (T : ℝ) * (Nat.choose (5 * x - 2 + T) T : ℝ)) =
        (5 * (x : ℝ) - 1) * ((x : ℝ) - 2) * (Nat.choose (6 * x - 3) (x - 2) : ℝ) := by
      have h := mul_sum_mul_choose_add_self (5 * x - 2) (x - 2)
      have hM1 : 5 * x - 2 + 2 = 5 * x := by omega
      have hM2 : 5 * x - 2 + 1 = 5 * x - 1 := by omega
      have hM3 : 5 * x - 2 + (x - 2) + 1 = 6 * x - 3 := by omega
      rw [hM1, hM2, hM3] at h
      have hcast :
          ((5 * x : ℕ) : ℝ) *
            (∑ T ∈ Finset.range (x - 2 + 1), (T : ℝ) * (Nat.choose (5 * x - 2 + T) T : ℝ)) =
          ((5 * x - 1 : ℕ) : ℝ) * ((x - 2 : ℕ) : ℝ) * (Nat.choose (6 * x - 3) (x - 2) : ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_sub (by omega : 1 ≤ 5 * x), Nat.cast_sub (by omega : 2 ≤ x)] at hcast
      simpa using hcast
    have hsum_eval :
        5 * (x : ℝ) *
          (∑ T ∈ Finset.range (x - 2 + 1),
            (((x : ℝ) + 1 - (T : ℝ)) * (Nat.choose (5 * x - 2 + T) T : ℝ))) =
        (16 * (x : ℝ) - 2) * (Nat.choose (6 * x - 3) (x - 2) : ℝ) := by
      have hsplitT :
          ∑ T ∈ Finset.range (x - 2 + 1),
            (((x : ℝ) + 1 - (T : ℝ)) * (Nat.choose (5 * x - 2 + T) T : ℝ)) =
          ((x : ℝ) + 1) * (∑ T ∈ Finset.range (x - 2 + 1), (Nat.choose (5 * x - 2 + T) T : ℝ)) -
            ∑ T ∈ Finset.range (x - 2 + 1), (T : ℝ) * (Nat.choose (5 * x - 2 + T) T : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsplitT, mul_sub, ← mul_assoc, hsum1, hsum2]; ring
    have hchoose_rel :
        (6 * x - 1) * (6 * x - 2) * (5 * x - 1) * Nat.choose (6 * x - 3) (x - 2) =
          (x + 1) * x * (x - 1) * Nat.choose (6 * x - 1) (x + 1) := by
      have hstep1 : (5 * x - 1) * Nat.choose (6 * x - 3) (x - 2) =
          (x - 1) * Nat.choose (6 * x - 3) (x - 1) := by
        have h := Nat.choose_succ_right_eq (6 * x - 3) (x - 2)
        have ha : x - 2 + 1 = x - 1 := by omega
        have hb : 6 * x - 3 - (x - 2) = 5 * x - 1 := by omega
        rw [ha, hb] at h; linarith
      have hstep2 : (6 * x - 2) * Nat.choose (6 * x - 3) (x - 1) =
          x * Nat.choose (6 * x - 2) x := by
        have h := Nat.add_one_mul_choose_eq (6 * x - 3) (x - 1)
        have ha : 6 * x - 3 + 1 = 6 * x - 2 := by omega
        have hb : x - 1 + 1 = x := by omega
        rw [ha, hb] at h; linarith
      have hstep3 : (6 * x - 1) * Nat.choose (6 * x - 2) x =
          (x + 1) * Nat.choose (6 * x - 1) (x + 1) := by
        have h := Nat.add_one_mul_choose_eq (6 * x - 2) x
        have ha : 6 * x - 2 + 1 = 6 * x - 1 := by omega
        rw [ha] at h; linarith
      calc
        (6 * x - 1) * (6 * x - 2) * (5 * x - 1) * Nat.choose (6 * x - 3) (x - 2) =
            (6 * x - 1) * (6 * x - 2) * ((5 * x - 1) * Nat.choose (6 * x - 3) (x - 2)) := by ring
        _ = (6 * x - 1) * (x - 1) * ((6 * x - 2) * Nat.choose (6 * x - 3) (x - 1)) := by
          rw [hstep1]; ring
        _ = x * (x - 1) * ((6 * x - 1) * Nat.choose (6 * x - 2) x) := by rw [hstep2]; ring
        _ = (x + 1) * x * (x - 1) * Nat.choose (6 * x - 1) (x + 1) := by rw [hstep3]; ring
    have hchoose_rel_real :
        (6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2) * (5 * (x : ℝ) - 1) *
          (Nat.choose (6 * x - 3) (x - 2) : ℝ) =
        ((x : ℝ) + 1) * (x : ℝ) * ((x : ℝ) - 1) * (Nat.choose (6 * x - 1) (x + 1) : ℝ) := by
      have hcast :
          ((6 * x - 1 : ℕ) : ℝ) * ((6 * x - 2 : ℕ) : ℝ) * ((5 * x - 1 : ℕ) : ℝ) *
            (Nat.choose (6 * x - 3) (x - 2) : ℝ) =
          ((x + 1 : ℕ) : ℝ) * (x : ℝ) * ((x - 1 : ℕ) : ℝ) *
            (Nat.choose (6 * x - 1) (x + 1) : ℝ) := by
        exact_mod_cast hchoose_rel
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * x), Nat.cast_sub (by omega : 2 ≤ 6 * x),
        Nat.cast_sub (by omega : 1 ≤ 5 * x), Nat.cast_sub (by omega : 1 ≤ x)] at hcast
      simpa using hcast
    rw [hreindex]
    have hx_pos : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    have hx1_ne : (x : ℝ) + 1 ≠ 0 := by linarith
    have h6x1_ne : 6 * (x : ℝ) - 1 ≠ 0 := by linarith
    have h6x2_ne : 6 * (x : ℝ) - 2 ≠ 0 := by linarith
    have h5x_ne : 5 * (x : ℝ) ≠ 0 := by linarith
    have h5x1_ne : 5 * (x : ℝ) - 1 ≠ 0 := by linarith
    have hden_x1 : (Nat.choose (6 * x - 1) (x + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : x + 1 ≤ 6 * x - 1)).ne'
    rw [div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero hx1_ne hden_x1)
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hx1_ne h6x1_ne) h6x2_ne) h5x_ne) h5x1_ne)]
    linear_combination
      2 * (x : ℝ) * ((x : ℝ) + 1) * (6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2) *
          (5 * (x : ℝ) - 1) * hsum_eval +
        2 * (x : ℝ) * ((x : ℝ) + 1) * (16 * (x : ℝ) - 2) * hchoose_rel_real

/-- The secondary binomial sum $\sum_{s=3}^{x+1} 2 \binom{x}{s-1} x / \binom{6x-1}{s}$ converges to
$8 / 225$ as $x \to \infty$. -/
theorem tendsto_claim_maria :
    Filter.Tendsto
      (fun x : ℕ ↦
        ∑ s ∈ Finset.Icc 3 (x + 1),
          (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ))
      Filter.atTop (nhds (8 / 225 : ℝ)) := by
  have h1 := tendsto_linear_div_linear 1 1 1 1 (by norm_num)
  have h2 := tendsto_linear_div_linear 1 0 6 (-1) (by norm_num)
  have h3 := tendsto_linear_div_linear 1 (-1) 6 (-2) (by norm_num)
  have h4 := tendsto_linear_div_linear 1 0 5 0 (by norm_num)
  have h5 := tendsto_linear_div_linear 16 (-2) 5 (-1) (by norm_num)
  have hcomb :=
    (((((tendsto_const_nhds (x := (2 : ℝ))).mul h1).mul h2).mul h3).mul h4).mul h5
  have hlim : (2 : ℝ) * (1 / 1) * (1 / 6) * (1 / 6) * (1 / 5) * (16 / 5) = 8 / 225 := by norm_num
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  rw [sum_choose_div_choose_six_mul_sub_one x hx]
  have hx_pos : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx1_ne : (x : ℝ) + 1 ≠ 0 := by linarith
  have h6x1_ne : 6 * (x : ℝ) - 1 ≠ 0 := by linarith
  have h6x2_ne : 6 * (x : ℝ) - 2 ≠ 0 := by linarith
  have h5x_ne : 5 * (x : ℝ) ≠ 0 := by linarith
  have h5x1_ne : 5 * (x : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Asymptotic equivalence $\sum_{s=3}^{x+1} 2 \binom{x}{s-1} x / \binom{6x-1}{s} \sim 8 / 225$ as
$x \to \infty$. -/
theorem isEquivalent_claim_maria :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℕ ↦
        ∑ s ∈ Finset.Icc 3 (x + 1),
          (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ))
      (fun _x : ℕ ↦ (8 / 225 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hmul := tendsto_claim_maria.div_const (8 / 225 : ℝ)
    rwa [div_self (by norm_num : (8 / 225 : ℝ) ≠ 0)] at hmul
  · exact Filter.Eventually.of_forall fun _ ↦ by norm_num

/-- Explicit finite-$x$ upper bound sequence for `multQuasiArcExpectationFormula x x`. -/
noncomputable def equalMultQuasiArcUpperBound (x : ℕ) : ℝ :=
  3 + 2 / (6 * (x : ℝ) - 2) - ((x : ℝ) - 1) / (6 * (x : ℝ) - 1) -
    (17 * (x : ℝ) ^ 2 - 3 * (x : ℝ)) / ((6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2)) +
    (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x)) +
    ∑ s ∈ Finset.Icc 3 (x + 1),
      (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ)

theorem equalMultQuasiArcUpperBound_def (x : ℕ) :
    equalMultQuasiArcUpperBound x =
      3 + 2 / (6 * (x : ℝ) - 2) - ((x : ℝ) - 1) / (6 * (x : ℝ) - 1) -
        (17 * (x : ℝ) ^ 2 - 3 * (x : ℝ)) / ((6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2)) +
        (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x)) +
        ∑ s ∈ Finset.Icc 3 (x + 1),
          (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (6 * x - 1) s : ℝ) := by
  rfl

private lemma sum_Icc_one_half_pow (m : ℕ) :
    ∑ s ∈ Finset.Icc 3 (m + 2), (1 / 2 : ℝ) ^ (s - 2) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 3 (m + 1 + 2) = insert (m + 3) (Finset.Icc 3 (m + 2)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hsub : m + 3 - 2 = m + 1 := by omega
    rw [hsub, pow_succ]; ring

private lemma multQuasiArc_s2_term_self (x : ℕ) (hx : 1 ≤ x) :
    (2 * ((x : ℝ) * (x : ℝ) + (Nat.choose x 2 : ℝ)) +
      (x : ℝ) * (3 * (x : ℝ) + 2 * (x : ℝ)) + (x : ℝ) * ((x : ℝ) - 1) / 2) /
      (Nat.choose (3 * x + 3 * x - 1) 2 : ℝ) =
    (17 * (x : ℝ) ^ 2 - 3 * (x : ℝ)) / ((6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2)) := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h3 : 3 * x + 3 * x - 1 = 6 * x - 1 := by omega
  rw [h3, choose_two_cast_real x, choose_two_cast_real (6 * x - 1),
    Nat.cast_sub hx, Nat.cast_sub (by omega : 1 ≤ 6 * x)]
  have hsub2 : ((6 * x - 1 - 1 : ℕ) : ℝ) = 6 * (x : ℝ) - 2 := by
    have : 6 * x - 1 - 1 = 6 * x - 2 := by omega
    rw [this, Nat.cast_sub (by omega : 2 ≤ 6 * x)]; push_cast; ring
  rw [hsub2]; push_cast
  have hden1 : 6 * (x : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : 6 * (x : ℝ) - 2 ≠ 0 := by linarith
  rw [div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero hden1 hden2) (mul_ne_zero hden1 hden2)]
  ring

/-- For every $x \ge 1$, the equal-multiplicity quasi-arc expectation formula
`multQuasiArcExpectationFormula x x` is bounded above by `equalMultQuasiArcUpperBound x`. -/
theorem multQuasiArcExpectationFormula_self_le_upperBound (x : ℕ) (hx : 1 ≤ x) :
    multQuasiArcExpectationFormula x x ≤ equalMultQuasiArcUpperBound x := by
  rw [multQuasiArcExpectationFormula_def, equalMultQuasiArcUpperBound_def,
    multQuasiArc_s2_term_self x hx]
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have h1 : 3 * (x : ℝ) + 3 * (x : ℝ) - 2 = 6 * (x : ℝ) - 2 := by ring
  have h2 : 3 * (x : ℝ) + 3 * (x : ℝ) - 1 = 6 * (x : ℝ) - 1 := by ring
  have h3 : 3 * x + 3 * x - 1 = 6 * x - 1 := by omega
  have h4 : x + 2 * x = 3 * x := by omega
  rw [h1, h2, h3, h4]
  have hprod_le :
      ∑ s ∈ Finset.Icc 3 (3 * x),
        ∏ i ∈ Finset.range s,
          ((x : ℝ) + 2 * (x : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (i : ℝ) - 1) ≤
      (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x)) := by
    have hstep1 :
        ∑ s ∈ Finset.Icc 3 (3 * x),
          ∏ i ∈ Finset.range s,
            ((x : ℝ) + 2 * (x : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (i : ℝ) - 1) ≤
        ∑ s ∈ Finset.Icc 3 (3 * x),
          (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 / 2 : ℝ) ^ (s - 2) := by
      gcongr with s hs
      rw [Finset.mem_Icc] at hs
      have hrange : Finset.range s = insert 0 (insert 1 (Finset.Ico 2 s)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have h01 :
          (((x : ℝ) + 2 * (x : ℝ) - (0 : ℕ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (0 : ℕ) - 1)) *
            (((x : ℝ) + 2 * (x : ℝ) - (1 : ℕ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (1 : ℕ) - 1)) =
          (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) := by
        push_cast
        have h3x1 : 3 * (x : ℝ) - 1 ≠ 0 := by linarith
        have h6x2 : 3 * (x : ℝ) + 3 * (x : ℝ) - 1 - 1 = 2 * (3 * (x : ℝ) - 1) := by ring
        have hnum1 : (x : ℝ) + 2 * (x : ℝ) - 1 = 1 * (3 * (x : ℝ) - 1) := by ring
        rw [h6x2, hnum1, mul_div_mul_right 1 2 h3x1, div_mul_div_comm]; ring
      rw [← mul_assoc, h01]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
      have hpow : (1 / 2 : ℝ) ^ (s - 2) = ∏ _i ∈ Finset.Ico 2 s, (2 : ℝ)⁻¹ := by
        simp [Finset.prod_const, Nat.card_Ico]
      rw [hpow]
      gcongr with i hi
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have hiR : (i : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : i ≤ 3 * x)
        exact div_nonneg (by linarith) (by linarith)
      · rw [Finset.mem_Ico] at hi
        have hiR : (i : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : i ≤ 3 * x)
        have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
        rw [div_le_iff₀ (by linarith)]; linarith
    have hstep2 :
        ∑ s ∈ Finset.Icc 3 (3 * x),
          (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 / 2 : ℝ) ^ (s - 2) =
        (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x - 2)) := by
      rw [← Finset.mul_sum]
      have hm : 3 * x = (3 * x - 2) + 2 := by omega
      conv_lhs => rw [hm]
      rw [sum_Icc_one_half_pow (3 * x - 2)]
    have hstep3 :
        (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x - 2)) ≤
        (3 * (x : ℝ)) / (2 * (6 * (x : ℝ) - 1)) * (1 - (1 / 2 : ℝ) ^ (3 * x)) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
      have hpow : (1 / 2 : ℝ) ^ (3 * x) ≤ (1 / 2 : ℝ) ^ (3 * x - 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    exact hstep1.trans (hstep2.le.trans hstep3)
  linarith

/-- The finite-$x$ upper bound `equalMultQuasiArcUpperBound x` converges to $3 - 53 / 150$ as
$x \to \infty$. -/
theorem tendsto_equalMultQuasiArcUpperBound :
    Filter.Tendsto equalMultQuasiArcUpperBound Filter.atTop (nhds (3 - 53 / 150 : ℝ)) := by
  have h1 := tendsto_linear_div_linear 0 2 6 (-2) (by norm_num)
  have h2 := tendsto_linear_div_linear 1 (-1) 6 (-1) (by norm_num)
  have h3a := tendsto_linear_div_linear 1 0 6 (-1) (by norm_num)
  have h3b := tendsto_linear_div_linear 17 (-3) 6 (-2) (by norm_num)
  have h4a := tendsto_linear_div_linear 3 0 12 (-2) (by norm_num)
  have hpow : Filter.Tendsto (fun x : ℕ ↦ ((1 / 8 : ℝ)) ^ x) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h4b : Filter.Tendsto (fun x : ℕ ↦ (1 : ℝ) - ((1 / 8 : ℝ)) ^ x)
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hpow
  have hcomb :=
    ((((tendsto_const_nhds (x := (3 : ℝ))).add h1).sub h2).sub (h3a.mul h3b)).add
      (h4a.mul h4b) |>.add tendsto_claim_maria
  have hlim :
      (3 : ℝ) + 0 / 6 - 1 / 6 - 1 / 6 * (17 / 6) + 3 / 12 * (1 - 0) + 8 / 225 = 3 - 53 / 150 := by
    norm_num
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x _
  rw [equalMultQuasiArcUpperBound_def]
  have hpow_eq : (1 / 2 : ℝ) ^ (3 * x) = (1 / 8 : ℝ) ^ x := by rw [pow_mul]; norm_num
  have h3eq :
      (1 * (x : ℝ) + 0) / (6 * (x : ℝ) + -1) * ((17 * (x : ℝ) + -3) / (6 * (x : ℝ) + -2)) =
        (17 * (x : ℝ) ^ 2 - 3 * (x : ℝ)) / ((6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2)) := by
    rw [div_mul_div_comm]; ring
  rw [hpow_eq, h3eq]; ring

/-- Exact limit `multQuasiArcExpectationFormula x x → 3 - 53 / 150` as $x \to \infty$. -/
theorem tendsto_multQuasiArcExpectationFormula_self :
    Filter.Tendsto (fun x : ℕ ↦ multQuasiArcExpectationFormula x x)
      Filter.atTop (nhds (3 - 53 / 150 : ℝ)) := by
  have h1 := tendsto_linear_div_linear 0 2 6 (-2) (by norm_num)
  have h2 := tendsto_linear_div_linear 1 (-1) 6 (-1) (by norm_num)
  have h3a := tendsto_linear_div_linear 1 0 6 (-1) (by norm_num)
  have h3b := tendsto_linear_div_linear 17 (-3) 6 (-2) (by norm_num)
  have h4a := tendsto_linear_div_linear 3 0 6 (-1) (by norm_num)
  have h4b := tendsto_linear_div_linear 3 (-1) 6 (-2) (by norm_num)
  have hcomb :=
    ((((tendsto_const_nhds (x := (3 : ℝ))).add h1).sub h2).sub (h3a.mul h3b)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h4a).sub (h4a.mul h4b)) |>.add
      tendsto_claim_maria
  have hlim :
      (3 : ℝ) + 0 / 6 - 1 / 6 - 1 / 6 * (17 / 6) + (1 - 3 / 6 - 3 / 6 * (3 / 6)) + 8 / 225 =
        3 - 53 / 150 := by
    norm_num
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  rw [multQuasiArcExpectationFormula_def, multQuasiArc_s2_term_self x hx]
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hprod_sum :
      ∑ s ∈ Finset.Icc 3 (x + 2 * x),
        ∏ i ∈ Finset.range s,
          ((x : ℝ) + 2 * (x : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (i : ℝ) - 1) =
      ∑ s ∈ Finset.Icc 3 (3 * x), (Nat.choose (3 * x) s : ℝ) / (Nat.choose (6 * x - 1) s : ℝ) := by
    have hx3 : x + 2 * x = 3 * x := by omega
    rw [hx3]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    rw [choose_div_choose_eq_prod_range (3 * x) (6 * x - 1) s (by omega)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * x)]; push_cast; ring
  rw [hprod_sum, sum_Icc_three_choose_div_choose (3 * x) (6 * x - 1) (by omega) (by omega)]
  have hsub1 : (6 * x - 1 + 1 : ℕ) = 6 * x := by omega
  have hsub2 : (6 * x - 3 * x : ℕ) = 3 * x := by omega
  have hsub3 : (6 * x - 1 - 1 : ℕ) = 6 * x - 2 := by omega
  have h3x_eq : (3 * x + 3 * x - 1 : ℕ) = 6 * x - 1 := by omega
  rw [hsub1, hsub2, hsub3, h3x_eq, Nat.cast_sub (by omega : 1 ≤ 6 * x),
    Nat.cast_sub (by omega : 1 ≤ 3 * x), Nat.cast_sub (by omega : 2 ≤ 6 * x)]
  push_cast
  have hx_ne : (x : ℝ) ≠ 0 := by linarith
  have h6x1_ne : 6 * (x : ℝ) - 1 ≠ 0 := by linarith
  have h6x2_ne : 6 * (x : ℝ) - 2 ≠ 0 := by linarith
  field_simp; ring

/-- For every $\varepsilon > 0$, `multQuasiArcExpectationFormula x x ≤ 3 - 53 / 150 + ε` holds
eventually as $x \to \infty$. -/
theorem eventually_multQuasiArcExpectationFormula_self_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, multQuasiArcExpectationFormula x x ≤ 3 - 53 / 150 + ε := by
  refine eventually_le_add_of_le_of_tendsto ?_ tendsto_equalMultQuasiArcUpperBound ε hε
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  exact multQuasiArcExpectationFormula_self_le_upperBound x hx

/-- Boundedness above of `fun x ↦ multQuasiArcExpectationFormula x x` along `Filter.atTop`. -/
theorem isBoundedUnder_le_multQuasiArcExpectationFormula_self :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x ↦ multQuasiArcExpectationFormula x x) :=
  ⟨3 - 53 / 150 + 1, eventually_multQuasiArcExpectationFormula_self_le 1 zero_lt_one⟩

/-- The asymptotic upper bound
$\limsup_{x \to \infty} \mathrm{multQuasiArcExpectationFormula}(x, x) \le 3 - 53 / 150$. -/
theorem limsup_multQuasiArcExpectationFormula_self_le :
    Filter.limsup (fun x ↦ multQuasiArcExpectationFormula x x) Filter.atTop ≤ 3 - 53 / 150 := by
  refine limsup_le_of_le_of_tendsto ?_ ?_ tendsto_equalMultQuasiArcUpperBound
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    rw [multQuasiArcExpectationFormula_def, multQuasiArc_s2_term_self x hx]
    have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h1 : ((x : ℝ) - 1) / (3 * (x : ℝ) + 3 * (x : ℝ) - 1) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : (17 * (x : ℝ) ^ 2 - 3 * (x : ℝ)) / ((6 * (x : ℝ) - 1) * (6 * (x : ℝ) - 2)) ≤ 2 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    have h3 : 0 ≤ 2 / (3 * (x : ℝ) + 3 * (x : ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
    have hsum1 :
        0 ≤ ∑ s ∈ Finset.Icc 3 (x + 2 * x),
          ∏ i ∈ Finset.range s,
            ((x : ℝ) + 2 * (x : ℝ) - (i : ℝ)) / (3 * (x : ℝ) + 3 * (x : ℝ) - (i : ℝ) - 1) := by
      refine Finset.sum_nonneg fun s hs ↦ Finset.prod_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hs; rw [Finset.mem_range] at hi
      have hiR : (i : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast (by omega : i ≤ 3 * x)
      exact div_nonneg (by linarith) (by linarith)
    have hsum2 :
        0 ≤ ∑ s ∈ Finset.Icc 3 (x + 1),
          (2 * (Nat.choose x (s - 1) : ℝ) * (x : ℝ)) / (Nat.choose (3 * x + 3 * x - 1) s : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    exact multQuasiArcExpectationFormula_self_le_upperBound x hx

end Papers.arxiv_2411_08924

end
