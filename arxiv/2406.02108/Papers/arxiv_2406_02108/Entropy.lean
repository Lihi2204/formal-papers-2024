module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02108.UpperBoundsMain
public import Papers.arxiv_2406_02108.FormulaSizeGame
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy and Description Complexity of Unary Structures

Formalizes Section 6 (`sec:entropy`) of Jaakkola, Kuusisto, and Vilander, *Description Complexity
of Unary Structures in First-Order Logic with Links to Entropy* (`arXiv:2406.02108`), connecting
Shannon entropy, Boltzmann entropy, and first-order description complexity (both unrestricted `FO`
and bounded quantifier rank `FO_d`).

## Main declarations

- `boltzmannEntropy_div_le_shannonEntropy`, `shannonEntropy_sub_boltzmannEntropy_div_lt`,
  `shannonEntropy_isEquivalent_boltzmannEntropy_div`: quantitative lower and upper bounds relating
  Shannon entropy `H_S(M)` and normalized Boltzmann entropy `H_B(M) / n`, and their asymptotic
  equivalence `H_S(M_n) ~ H_B(M_n) / n`.
- `descriptionComplexity_gt_and_lt_of_shannonEntropy_gt`,
  `descriptionComplexity_lt_of_shannonEntropy_lt`: global two-sided and low-entropy upper bounds on
  `C(M)` in terms of `H_S(M)`.
- `evenTailMultinomial`, `evenTailMultinomial_eq_multinomial`, `exists_counterexample_d_lower`,
  `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt`,
  `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt_of_le`,
  `dDescriptionComplexity_lt_of_dBoltzmannEntropy_lt`: bounded-rank `FO_d` complexity bounds from
  `H_B^d(M)`, including a counterexample to the unrepaired `thm:d-lower` and its sharp repair.
- `exists_section6_entropy_witnesses`: concrete non-vacuity witnesses confirming joint
  satisfiability of the Section 6 entropy-complexity bounds on non-monochromatic models.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 6 (`sec:entropy`):
  - Theorem `thm:entropy-connection`: `boltzmannEntropy_div_le_shannonEntropy`,
    `shannonEntropy_sub_boltzmannEntropy_div_lt`.
  - Corollary (`H_S(M_n) ~ (1/n) H_B(M_n)`): `shannonEntropy_isEquivalent_boltzmannEntropy_div`.
  - Theorem `thm:entropy-lower-upper`: `descriptionComplexity_gt_and_lt_of_shannonEntropy_gt`.
  - Theorem `thm:entropy-upper`: `descriptionComplexity_lt_of_shannonEntropy_lt`.
  - Theorem `thm:d-lower` (erratum + sharp repair): `evenTailMultinomial`,
    `exists_counterexample_d_lower`,
    `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt`,
    `three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt_of_le`.
  - Theorem `thm:d-upper`: `dDescriptionComplexity_lt_of_dBoltzmannEntropy_lt`.

## Formalization notes

- Theorem `thm:d-lower` (`uusi_arxiv.tex`) omits the feasibility condition `2^|τ| * h ≤ n + 1`
  needed for the tuple `(h, …, h, n - (2^|τ| - 1) h)` to maximize the multinomial coefficient among
  tuples with second largest coordinate at most `h`. For `τ = Unit` (`2^|τ| = 2`), `n = 12`,
  `d = 12`, `h = 11`, the balanced `(6, 6)` model satisfies `H_B^12(M) ≥ log₂ 924 > log₂ 12`, yet
  is defined in `FO_12` by a sentence of size `29 < 30 = 3 * 11 - 3`
  (`exists_counterexample_d_lower`). Under the sharp hypothesis `2^|τ| * h ≤ n + 1` (in particular
  whenever `2^|τ| * h ≤ n`), the theorem holds
  (`three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt`).
-/

public section

namespace Papers.arxiv_2406_02108

open Filter Asymptotics

noncomputable section

section StirlingEntropyConnection

private lemma two_le_two_pow_card (τ : Type*) [Fintype τ] [Nonempty τ] :
    2 ≤ 2 ^ Fintype.card τ :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Fintype.card τ := Nat.pow_le_pow_right (by norm_num) Fintype.card_pos

private lemma card_erase_unaryType_cast {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π₀ : UnaryType τ) :
    ((Finset.univ.erase π₀ : Finset (UnaryType τ)).card : ℝ) =
      (2 : ℝ) ^ Fintype.card τ - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ π₀), Finset.card_univ, Fintype.card_finset,
    Nat.cast_sub Nat.one_le_two_pow]
  simp

private def stirlingRem (m : ℕ) : ℝ :=
  Real.log (m.factorial : ℝ) - ((m : ℝ) * Real.log m - (m : ℝ))

private lemma stirlingRem_zero : stirlingRem 0 = 0 := by simp [stirlingRem]

private lemma stirlingRem_eq_stirlingSeq {m : ℕ} (hm : 1 ≤ m) :
    stirlingRem m =
      Real.log (Real.sqrt (2 * Real.pi * m)) +
        Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact Stirling.stirlingSeq'_pos r
  have hlog_me : Real.log ((m : ℝ) / Real.exp 1) = Real.log m - 1 := by
    rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_sqrt :
      Real.log (Real.sqrt (2 * Real.pi * m)) =
        (1 / 2 : ℝ) * Real.log (2 * (m : ℝ)) + Real.log (Real.sqrt Real.pi) := by
    rw [Real.log_sqrt (by positivity), Real.log_sqrt Real.pi_pos.le,
      show 2 * Real.pi * (m : ℝ) = (2 * (m : ℝ)) * Real.pi by ring,
      Real.log_mul (by positivity) Real.pi_pos.ne']
    ring
  rw [Real.log_div hst_pos.ne' (Real.sqrt_pos.2 Real.pi_pos).ne',
    Stirling.log_stirlingSeq_formula m, hlog_me, hlog_sqrt, stirlingRem]
  ring

private lemma log_sqrt_le_stirlingRem {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Real.sqrt (2 * Real.pi * m)) ≤ stirlingRem m := by
  rw [stirlingRem_eq_stirlingSeq hm]
  linarith [Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hm]

private lemma stirlingRem_le_log_sqrt_add {m : ℕ} (hm : 1 ≤ m) :
    stirlingRem m ≤ Real.log (Real.sqrt (2 * Real.pi * m)) + 1 / (12 * (m : ℝ)) := by
  rw [stirlingRem_eq_stirlingSeq hm]
  linarith [Stirling.log_stirlingSeq_div_sqrt_pi_le hm]

private lemma sum_stirlingRem_of_mono {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M : UnaryModel τ n} {π₀ : UnaryType τ} (hπ₀ : typeCount M π₀ = n) :
    ∑ π : UnaryType τ, stirlingRem (typeCount M π) = stirlingRem n := by
  have hzero : ∀ π : UnaryType τ, π ≠ π₀ → typeCount M π = 0 := fun π hne ↦ by
    have := sum_typeCount M
    have := Finset.add_sum_erase Finset.univ (typeCount M) (Finset.mem_univ π₀)
    have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (typeCount M x))
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ π⟩)
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π₀), hπ₀,
    Finset.sum_eq_zero fun π hπ ↦ by rw [hzero π (Finset.mem_erase.1 hπ).1, stirlingRem_zero],
    add_zero]

private lemma log_multinomial_eq_stirlingRem {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    Real.log (Nat.multinomial Finset.univ (typeCount M) : ℝ) =
      Real.log (n.factorial : ℝ) -
        ∑ π : UnaryType τ, Real.log ((typeCount M π).factorial : ℝ) := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (UnaryType τ)) (typeCount M)
  rw [sum_typeCount M] at hspec
  have hspecR :
      (∏ π : UnaryType τ, ((typeCount M π).factorial : ℝ)) *
          (Nat.multinomial Finset.univ (typeCount M) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hspec
  have hprod_pos : (0 : ℝ) < ∏ π : UnaryType τ, ((typeCount M π).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.2 (Nat.factorial_pos _)
  have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ (typeCount M) : ℝ) :=
    Nat.cast_pos.2 (Nat.multinomial_pos _ _)
  have hlog := congrArg Real.log hspecR
  rw [Real.log_mul hprod_pos.ne' hmult_pos.ne',
    Real.log_prod fun _ _ ↦ (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'] at hlog
  linarith

private lemma shannon_sub_boltzmann_mul_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 1 ≤ n) (M : UnaryModel τ n) :
    (n : ℝ) * Real.log 2 * (shannonEntropy M - boltzmannEntropy M / (n : ℝ)) =
      (∑ π : UnaryType τ, stirlingRem (typeCount M π)) - stirlingRem n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_mul :
      (n : ℝ) * Real.log 2 * shannonEntropy M =
        (n : ℝ) * Real.log n -
          ∑ π : UnaryType τ, (typeCount M π : ℝ) * Real.log (typeCount M π) := by
    rw [shannonEntropy_eq_log_sub hn M, mul_sub, Real.logb, Finset.mul_sum,
      show (n : ℝ) * Real.log 2 * (Real.log n / Real.log 2) = (n : ℝ) * Real.log n by
        field_simp [hlog2_pos.ne']]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ by
      rw [Real.logb]; field_simp [hn_pos.ne', hlog2_pos.ne']
  have hB_mul :
      (n : ℝ) * Real.log 2 * (boltzmannEntropy M / (n : ℝ)) =
        Real.log (Nat.multinomial Finset.univ (typeCount M) : ℝ) := by
    rw [boltzmannEntropy_eq_logb_multinomial M, Real.logb]; field_simp [hn_pos.ne', hlog2_pos.ne']
  have hsum_cast : ∑ π : UnaryType τ, (typeCount M π : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_typeCount M
  rw [mul_sub, hS_mul, hB_mul, log_multinomial_eq_stirlingRem M]
  simp only [stirlingRem, Finset.sum_sub_distrib]; linarith

private lemma stirlingRem_le_sub_of_lt {m n : ℕ} (hn : 2 ≤ n) (hm : m < n) :
    stirlingRem m ≤ Real.log (Real.sqrt (2 * Real.pi * n)) - 4 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hm0 : m = 0
  · subst hm0; rw [stirlingRem_zero]
    have hx_ge : (8 : ℝ) ≤ 2 * Real.pi * n := by nlinarith [Real.two_le_pi]
    have hx_pos : (0 : ℝ) < 2 * Real.pi * n := by linarith
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 hx_pos)
    rw [Real.log_inv] at hinv
    have hinv_le : (2 * Real.pi * n)⁻¹ ≤ 1 / 8 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hx_ge
    rw [Real.log_sqrt hx_pos.le]
    have h4 : 4 / (12 * (n : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
    have hdiff_ge : (1 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast (hm : m + 1 ≤ n)
      linarith
    have hlog_diff :
        Real.log (Real.sqrt (2 * Real.pi * n)) - Real.log (Real.sqrt (2 * Real.pi * m)) =
          -(1 / 2 : ℝ) * Real.log ((m : ℝ) / n) := by
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
        Real.log_div hm_pos.ne' hn_pos.ne',
        Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by positivity) hm_pos.ne']
      ring
    have hlog_mn := Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
    have hlog_ge : ((n : ℝ) - m) / (2 * (n : ℝ)) ≤
        Real.log (Real.sqrt (2 * Real.pi * n)) - Real.log (Real.sqrt (2 * Real.pi * m)) := by
      rw [hlog_diff]
      have hid : (1 / 2 : ℝ) * (1 - (m : ℝ) / n) = ((n : ℝ) - m) / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / (12 * (n : ℝ)) + ((n : ℝ) - m) / (12 * (n : ℝ)) := by
      have hid : 1 / (12 * (m : ℝ)) - 1 / (12 * (n : ℝ)) =
          ((n : ℝ) - m) / (12 * (m : ℝ) * (n : ℝ)) := by field_simp [hm_pos.ne', hn_pos.ne']
      have hle : ((n : ℝ) - m) / (12 * (m : ℝ) * (n : ℝ)) ≤ ((n : ℝ) - m) / (12 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
      linarith
    have h5 : 4 / (12 * (n : ℝ)) ≤
        ((n : ℝ) - m) / (2 * (n : ℝ)) - (1 / (12 * (n : ℝ)) + ((n : ℝ) - m) / (12 * (n : ℝ))) := by
      have hid :
          ((n : ℝ) - m) / (2 * (n : ℝ)) -
              (1 / (12 * (n : ℝ)) + ((n : ℝ) - m) / (12 * (n : ℝ))) =
            (5 * ((n : ℝ) - m) - 1) / (12 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
      rw [hid]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [stirlingRem_le_log_sqrt_add hm1]

private lemma choose_le_choose_of_le_half {n : ℕ} :
    ∀ {a b : ℕ}, a ≤ b → 2 * b ≤ n → n.choose a ≤ n.choose b := by
  intro a b hab h2b
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : n.choose (a + k) ≤ n.choose (a + k + 1) := by
      have hmul := Nat.choose_succ_right_eq n (a + k)
      have h1 : n.choose (a + k) * (a + k + 1) ≤ n.choose (a + k + 1) * (a + k + 1) := by
        rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    exact (ih (by omega) (by omega)).trans hstep

private lemma choose_le_choose_of_le_sub {n h k : ℕ} (hhk : h ≤ k) (hkn : k ≤ n - h) :
    n.choose h ≤ n.choose k := by
  by_cases hhalf : 2 * k ≤ n
  · exact choose_le_choose_of_le_half hhk hhalf
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_le_choose_of_le_half (by omega) (by omega)

private lemma choose_le_multinomial {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ x : α, c x).choose (c a) ≤ Nat.multinomial Finset.univ c := by
  classical
  have hins : insert a (Finset.univ.erase a) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ a)
  have hsum : c a + ∑ x ∈ Finset.univ.erase a, c x = ∑ x : α, c x :=
    Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)
  conv_rhs => rw [← hins]
  rw [Nat.multinomial_insert (Finset.notMem_erase a Finset.univ), hsum]
  exact Nat.le_mul_of_pos_right _ (Nat.multinomial_pos _ _)

private lemma div_pow_le_choose {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (n.choose k : ℝ) := by
  have hprod : n ^ k * k.factorial ≤ k ^ k * n.descFactorial k := by
    have h1 : n ^ k * k.factorial = ∏ j ∈ Finset.range k, (n * (k - j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have h2 : k ^ k * n.descFactorial k = ∏ j ∈ Finset.range k, (k * (n - j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range]
    rw [h1, h2]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.1 hj
    zify [hj_lt.le, hj_lt.le.trans hkn]; nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hnat : n ^ k ≤ k ^ k * n.choose k :=
    Nat.le_of_mul_le_mul_right (by linarith) (Nat.factorial_pos k)
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ k), mul_comm]
  exact_mod_cast hnat

/-- Lower bound between normalized Boltzmann entropy and Shannon entropy:
for every `n ≥ 1` and `M : UnaryModel τ n`, `H_B(M) / n ≤ H_S(M)`. -/
theorem boltzmannEntropy_div_le_shannonEntropy
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (hn : 1 ≤ n) (M : UnaryModel τ n) :
    boltzmannEntropy M / (n : ℝ) ≤ shannonEntropy M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : UnaryType τ → ℝ := fun π ↦ (typeCount M π : ℝ) / n
  have hsum_f : ∑ π : UnaryType τ, f π = 1 := by
    simp only [f, ← Finset.sum_div]
    rw [show (∑ π : UnaryType τ, (typeCount M π : ℝ)) = n by exact_mod_cast sum_typeCount M,
      div_self hn_pos.ne']
  have hexp := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (UnaryType τ)) f n
  rw [hsum_f, one_pow] at hexp
  have hmem : typeCount M ∈ (Finset.univ : Finset (UnaryType τ)).piAntidiag n :=
    Finset.mem_piAntidiag.2 ⟨sum_typeCount M, fun _ _ ↦ Finset.mem_univ _⟩
  have hterm_le :
      (Nat.multinomial Finset.univ (typeCount M) : ℝ) *
          ∏ π : UnaryType τ, f π ^ typeCount M π ≤ 1 := by
    rw [hexp]
    exact Finset.single_le_sum
      (f := fun k ↦ (Nat.multinomial Finset.univ k : ℝ) * ∏ π : UnaryType τ, f π ^ k π)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun π _ ↦ pow_nonneg (by positivity) _)) hmem
  have hfac_pos : ∀ π : UnaryType τ, 0 < f π ^ typeCount M π := fun π ↦ by
    by_cases hc : typeCount M π = 0
    · simp [hc]
    · exact pow_pos (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)) hn_pos) _
  have hprod_pos : (0 : ℝ) < ∏ π : UnaryType τ, f π ^ typeCount M π :=
    Finset.prod_pos fun π _ ↦ hfac_pos π
  have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ (typeCount M) : ℝ) :=
    Nat.cast_pos.2 (Nat.multinomial_pos _ _)
  have hlog_le :
      Real.log ((Nat.multinomial Finset.univ (typeCount M) : ℝ) *
          ∏ π : UnaryType τ, f π ^ typeCount M π) ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log (mul_pos hmult_pos hprod_pos) hterm_le
  rw [Real.log_mul hmult_pos.ne' hprod_pos.ne',
    Real.log_prod fun π _ ↦ (hfac_pos π).ne'] at hlog_le
  have hsum_log :
      ∑ π : UnaryType τ, Real.log (f π ^ typeCount M π) =
        -(n : ℝ) * ∑ π : UnaryType τ, Real.negMulLog (f π) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by
      rw [Real.log_pow, Real.negMulLog]; simp only [f]; field_simp [hn_pos.ne']
  rw [hsum_log] at hlog_le
  rw [boltzmannEntropy_eq_logb_multinomial, Real.logb, shannonEntropy_eq_div_log_two,
    div_div, div_le_div_iff₀ (mul_pos hlog2_pos hn_pos) hlog2_pos]
  nlinarith

/-- Theorem `thm:entropy-connection` (`uusi_arxiv.tex`): quantitative upper bound on the gap
`H_S(M) - H_B(M) / n` in terms of `t = 2^|τ|` and `n ≥ 1`. -/
theorem shannonEntropy_sub_boltzmannEntropy_div_lt
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ} (hn : 1 ≤ n)
    (M : UnaryModel τ n) :
    shannonEntropy M - boltzmannEntropy M / (n : ℝ) <
      (((2 : ℝ) ^ Fintype.card τ - 1) * Real.logb 2 (Real.sqrt (2 * Real.pi * n))) / (n : ℝ) -
        Real.logb 2 (Real.exp 1) / (12 * (n : ℝ) ^ 2) +
        ((2 : ℝ) ^ Fintype.card τ * Real.logb 2 (Real.exp 1)) / (12 * (n : ℝ) ^ 2 + (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
  set t : ℕ := 2 ^ Fintype.card τ
  have ht2 : 2 ≤ t := two_le_two_pow_card τ
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht_cast : (2 : ℝ) ^ Fintype.card τ = (t : ℝ) := by simp [t]
  have hcard : (Fintype.card (UnaryType τ) : ℝ) = (t : ℝ) := by simp [Fintype.card_finset, t]
  have hrhs_mul :
      (n : ℝ) * Real.log 2 *
          ((((t : ℝ) - 1) * Real.logb 2 (Real.sqrt (2 * Real.pi * n))) / (n : ℝ) -
            Real.logb 2 (Real.exp 1) / (12 * (n : ℝ) ^ 2) +
            ((t : ℝ) * Real.logb 2 (Real.exp 1)) / (12 * (n : ℝ) ^ 2 + (n : ℝ))) =
        ((t : ℝ) - 1) * Real.log (Real.sqrt (2 * Real.pi * n)) -
          1 / (12 * (n : ℝ)) + (t : ℝ) / (12 * (n : ℝ) + 1) := by
    have hden1 : 12 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hden2 : 12 * (n : ℝ) ^ 2 + (n : ℝ) ≠ 0 := by positivity
    simp only [Real.logb, Real.log_exp]
    field_simp [hn_pos.ne', hlog2_pos.ne', hden1, hden2]
  rw [ht_cast]
  refine (mul_lt_mul_iff_right₀ hfac_pos).1 ?_
  rw [shannon_sub_boltzmann_mul_eq hn M, hrhs_mul]
  by_cases hmono : ∃ π₀ : UnaryType τ, typeCount M π₀ = n
  · obtain ⟨π₀, hπ₀⟩ := hmono
    rw [sum_stirlingRem_of_mono hπ₀, sub_self]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (Real.sqrt (2 * Real.pi * n)) := by
      rw [Real.log_sqrt (by positivity)]
      exact div_pos (Real.log_pos (by nlinarith [Real.two_le_pi])) (by norm_num)
    have hfrac_pos : 0 < (t : ℝ) / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ)) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith
  · push Not at hmono
    have hlt_all : ∀ π : UnaryType τ, typeCount M π < n := fun π ↦
      Nat.lt_of_le_of_ne (typeCount_le M π) (hmono π)
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h0 : ∑ π : UnaryType τ, typeCount M π = 0 :=
        Finset.sum_eq_zero fun π _ ↦ by have := hlt_all π; omega
      linarith [sum_typeCount M]
    have hsum_le :
        ∑ π : UnaryType τ, stirlingRem (typeCount M π) ≤
          (t : ℝ) * (Real.log (Real.sqrt (2 * Real.pi * n)) - 4 / (12 * (n : ℝ))) := by
      calc ∑ π : UnaryType τ, stirlingRem (typeCount M π)
          ≤ ∑ _π : UnaryType τ,
              (Real.log (Real.sqrt (2 * Real.pi * n)) - 4 / (12 * (n : ℝ))) :=
            Finset.sum_le_sum fun π _ ↦ stirlingRem_le_sub_of_lt hn2 (hlt_all π)
        _ = (t : ℝ) * (Real.log (Real.sqrt (2 * Real.pi * n)) - 4 / (12 * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hgap : 1 / (12 * (n : ℝ)) < (t : ℝ) * (4 / (12 * (n : ℝ))) := by
      calc 1 / (12 * (n : ℝ)) < (4 * (t : ℝ)) / (12 * (n : ℝ)) :=
            div_lt_div_of_pos_right (by linarith) (by positivity)
        _ = (t : ℝ) * (4 / (12 * (n : ℝ))) := by ring
    linarith [log_sqrt_le_stirlingRem hn,
      show (0 : ℝ) < (t : ℝ) / (12 * (n : ℝ) + 1) by positivity]

/-- Corollary following Theorem `thm:entropy-connection` (`uusi_arxiv.tex`): for every sequence
`(M_n)` of `τ`-models with `|M_n| = n`, `H_S(M_n) ~ H_B(M_n) / n` as `n → ∞`. -/
theorem shannonEntropy_isEquivalent_boltzmannEntropy_div
    {τ : Type*} [Fintype τ] [DecidableEq τ] (M : ∀ n : ℕ, UnaryModel τ n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ shannonEntropy (M n))
      (fun n : ℕ ↦ boltzmannEntropy (M n) / (n : ℝ)) := by
  by_cases hτ : IsEmpty τ
  · refine Filter.EventuallyEq.isEquivalent (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have huniv : (Finset.univ : Finset (UnaryType τ)) = {∅} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext x; exact (IsEmpty.false x).elim
    have hcount : typeCount (M n) ∅ = n := by
      have hsum := sum_typeCount (M n)
      rw [huniv, Finset.sum_singleton] at hsum; exact hsum
    have hS : shannonEntropy (M n) = 0 := (shannonEntropy_eq_zero_iff hn (M n)).2 ⟨∅, hcount⟩
    have hB : boltzmannEntropy (M n) = 0 := by
      rw [boltzmannEntropy_eq_logb_multinomial, huniv, Nat.multinomial_singleton]; simp
    simp [hS, hB]
  · rw [not_isEmpty_iff] at hτ
    refine Asymptotics.IsLittleO.isEquivalent (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
    set t : ℕ := 2 ^ Fintype.card τ
    have ht2 : 2 ≤ t := two_le_two_pow_card τ
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    set α : ℝ := Real.log ((t : ℝ) / ((t : ℝ) - 1))
    have hα_pos : 0 < α := Real.log_pos ((one_lt_div ht1_pos).2 (by linarith))
    set A : ℝ := (t : ℝ) / 12 + ((t : ℝ) - 1) / 2 * Real.log (2 * Real.pi)
    set B : ℝ := ((t : ℝ) - 1) / 2
    have hB_pos : 0 < B := by positivity
    set u : ℝ := c * α / (2 * B)
    have hu_pos : 0 < u := by positivity
    set K : ℝ := max (A - B - B * Real.log u) 0
    set N : ℕ := max 2 (Nat.ceil (Real.exp (2 * K / c)) + 1)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hfac_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
    change ‖shannonEntropy (M n) - boltzmannEntropy (M n) / (n : ℝ)‖ ≤
      c * ‖boltzmannEntropy (M n) / (n : ℝ)‖
    rw [Real.norm_of_nonneg (sub_nonneg.2 (boltzmannEntropy_div_le_shannonEntropy hn1 (M n))),
      Real.norm_of_nonneg (div_nonneg (boltzmannEntropy_nonneg (M n)) hn_pos.le)]
    refine (mul_le_mul_iff_right₀ hfac_pos).1 ?_
    rw [shannon_sub_boltzmann_mul_eq hn1 (M n),
      show (n : ℝ) * Real.log 2 * (c * (boltzmannEntropy (M n) / (n : ℝ))) =
          c * Real.log (Nat.multinomial Finset.univ (typeCount (M n)) : ℝ) by
        rw [boltzmannEntropy_eq_logb_multinomial, Real.logb]
        field_simp [hn_pos.ne', hlog2_pos.ne']]
    by_cases hmono : ∃ π₀ : UnaryType τ, typeCount (M n) π₀ = n
    · obtain ⟨π₀, hπ₀⟩ := hmono
      rw [sum_stirlingRem_of_mono hπ₀, sub_self]
      exact mul_nonneg hc.le (Real.log_nonneg (by exact_mod_cast Nat.multinomial_pos _ _))
    · push Not at hmono
      obtain ⟨π₂, hπ₂_max, _⟩ := exists_max_secondMax_types (M n)
      set k : ℕ := typeCount (M n) π₂
      set m₀ : ℕ := n - k
      have hk_lt : k < n := Nat.lt_of_le_of_ne (typeCount_le (M n) π₂) (hmono π₂)
      have hn_le_tk : n ≤ t * k := by
        have hle : ∑ π : UnaryType τ, typeCount (M n) π ≤ ∑ _π : UnaryType τ, k :=
          Finset.sum_le_sum fun π _ ↦ hπ₂_max ▸ typeCount_le_maxTypeCount (M n) π
        simpa [sum_typeCount (M n), Fintype.card_finset, t] using hle
      have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, mul_zero] at hn_le_tk; omega
      have hm₀1 : 1 ≤ m₀ := by omega
      have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.2 hm₀1
      have hterm_max : stirlingRem k - stirlingRem n ≤ 1 / 12 := by
        have hlog_le : Real.log (Real.sqrt (2 * Real.pi * k)) ≤
            Real.log (Real.sqrt (2 * Real.pi * n)) :=
          Real.log_le_log (Real.sqrt_pos.2 (by positivity))
            (Real.sqrt_le_sqrt (by
              have : (k : ℝ) ≤ n := by exact_mod_cast hk_lt.le
              nlinarith [Real.pi_pos]))
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have h12 : 1 / (12 * (k : ℝ)) ≤ 1 / 12 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith [stirlingRem_le_log_sqrt_add hk1, log_sqrt_le_stirlingRem hn1]
      have hsum_erase_eq : ∑ π ∈ Finset.univ.erase π₂, typeCount (M n) π = m₀ := by
        have := Finset.add_sum_erase Finset.univ (typeCount (M n)) (Finset.mem_univ π₂)
        rw [sum_typeCount (M n)] at this; omega
      have hterm_other : ∀ π ∈ Finset.univ.erase π₂,
          stirlingRem (typeCount (M n) π) ≤ Real.log (Real.sqrt (2 * Real.pi * m₀)) + 1 / 12 := by
        intro π hπ
        have hc_le : typeCount (M n) π ≤ m₀ :=
          hsum_erase_eq ▸ Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) hπ
        by_cases hc0 : typeCount (M n) π = 0
        · rw [hc0, stirlingRem_zero]
          have hm1R : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀1
          have hlog_nn : 0 ≤ Real.log (Real.sqrt (2 * Real.pi * m₀)) := by
            rw [Real.log_sqrt (by positivity)]
            exact div_nonneg (Real.log_nonneg (by nlinarith [Real.two_le_pi])) (by norm_num)
          linarith
        · have hc1 : 1 ≤ typeCount (M n) π := Nat.pos_of_ne_zero hc0
          have hlog_le : Real.log (Real.sqrt (2 * Real.pi * (typeCount (M n) π : ℝ))) ≤
              Real.log (Real.sqrt (2 * Real.pi * m₀)) :=
            Real.log_le_log (Real.sqrt_pos.2 (by positivity))
              (Real.sqrt_le_sqrt (by
                have : (typeCount (M n) π : ℝ) ≤ m₀ := by exact_mod_cast hc_le
                nlinarith [Real.pi_pos]))
          have hc1R : (1 : ℝ) ≤ typeCount (M n) π := by exact_mod_cast hc1
          have h12 : 1 / (12 * (typeCount (M n) π : ℝ)) ≤ 1 / 12 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith [stirlingRem_le_log_sqrt_add hc1]
      have hDelta_le :
          (∑ π : UnaryType τ, stirlingRem (typeCount (M n) π)) - stirlingRem n ≤
            A + B * Real.log m₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π₂)]
        have herase_le :
            ∑ π ∈ Finset.univ.erase π₂, stirlingRem (typeCount (M n) π) ≤
              ((t : ℝ) - 1) * (Real.log (Real.sqrt (2 * Real.pi * m₀)) + 1 / 12) := by
          calc ∑ π ∈ Finset.univ.erase π₂, stirlingRem (typeCount (M n) π)
              ≤ ∑ _π ∈ Finset.univ.erase π₂,
                  (Real.log (Real.sqrt (2 * Real.pi * m₀)) + 1 / 12) :=
                Finset.sum_le_sum hterm_other
            _ = ((t : ℝ) - 1) * (Real.log (Real.sqrt (2 * Real.pi * m₀)) + 1 / 12) := by
                rw [Finset.sum_const, nsmul_eq_mul, card_erase_unaryType_cast π₂]; simp [t]
        rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hm₀_pos.ne'] at herase_le
        simp only [A, B]; linarith
      have hchoose_le_mult : n.choose m₀ ≤ Nat.multinomial Finset.univ (typeCount (M n)) := by
        have h1 := choose_le_multinomial (typeCount (M n)) π₂
        rw [sum_typeCount (M n), ← Nat.choose_symm hk_lt.le] at h1; exact h1
      have hlog_n_le :
          Real.log n ≤ Real.log (Nat.multinomial Finset.univ (typeCount (M n)) : ℝ) := by
        have hle_ch : n ≤ n.choose m₀ := by
          simpa using choose_le_choose_of_le_sub (n := n) (h := 1) hm₀1 (by omega)
        exact Real.log_le_log hn_pos (by exact_mod_cast hle_ch.trans hchoose_le_mult)
      have hlog_m0_le :
          α * m₀ ≤ Real.log (Nat.multinomial Finset.univ (typeCount (M n)) : ℝ) := by
        have htm : t * m₀ ≤ (t - 1) * n := by
          have : t * m₀ + t * k = t * n := by rw [← mul_add]; congr 1; omega
          have : (t - 1) * n + n = t * n := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ t)]
          omega
        have hratio : (t : ℝ) / ((t : ℝ) - 1) ≤ (n : ℝ) / m₀ := by
          rw [div_le_div_iff₀ ht1_pos hm₀_pos]
          have htmR : (t : ℝ) * m₀ ≤ ((t - 1 : ℕ) : ℝ) * n := by exact_mod_cast htm
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at htmR; linarith
        have hpow_le : ((t : ℝ) / ((t : ℝ) - 1)) ^ m₀ ≤
            (Nat.multinomial Finset.univ (typeCount (M n)) : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hratio m₀).trans
            ((div_pow_le_choose hm₀1 (by omega)).trans (by exact_mod_cast hchoose_le_mult))
        have hlog := Real.log_le_log (by positivity) hpow_le
        rw [Real.log_pow] at hlog; linarith
      have hlog_um : Real.log m₀ ≤ u * m₀ - 1 - Real.log u := by
        have h1 := Real.log_le_sub_one_of_pos (mul_pos hu_pos hm₀_pos)
        rw [Real.log_mul hu_pos.ne' hm₀_pos.ne'] at h1; linarith
      have hK_le : K ≤ (c / 2) * Real.log n := by
        have hceil : Real.exp (2 * K / c) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by
            have : Nat.ceil (Real.exp (2 * K / c)) + 1 ≤ n := (le_max_right _ _).trans hn
            exact_mod_cast (by omega : Nat.ceil (Real.exp (2 * K / c)) ≤ n))
        have hlog_ge : 2 * K / c ≤ Real.log n := by
          have := Real.log_le_log (Real.exp_pos _) hceil; rwa [Real.log_exp] at this
        have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ c / 2)
        rw [show c / 2 * (2 * K / c) = K by field_simp [hc.ne']] at hmul; exact hmul
      have hAB_le : A + B * Real.log m₀ ≤ K + (c * α / 2) * m₀ := by
        have hBu : B * u = c * α / 2 := by simp only [u]; field_simp [hB_pos.ne']
        have h1 : A + B * Real.log m₀ ≤ (A - B - B * Real.log u) + (B * u) * m₀ := by nlinarith
        rw [hBu] at h1
        linarith [le_max_left (A - B - B * Real.log u) 0]
      nlinarith

end StirlingEntropyConnection

section ShannonComplexityBounds

private def edgeEntropyNat (t s : ℝ) : ℝ :=
  Real.negMulLog s + (t - 1) * Real.negMulLog ((1 - s) / (t - 1))

private lemma edgeEntropyNat_le_inv {t s : ℝ} (ht : 2 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    edgeEntropyNat t s ≤ edgeEntropyNat t (1 / t) := by
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hs0)
    (Set.mem_Ici.2 (div_nonneg (show 0 ≤ 1 - s by linarith) ht1_pos.le))
    (by positivity : (0 : ℝ) ≤ 1 / t) (by positivity : (0 : ℝ) ≤ (t - 1) / t)
    (by field_simp [ht_pos.ne']; ring)
  simp only [smul_eq_mul] at hconc
  rw [show 1 / t * s + (t - 1) / t * ((1 - s) / (t - 1)) = 1 / t by
    field_simp [ht_pos.ne', ht1_pos.ne']; ring] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc ht_pos.le
  have hlhs : t * (1 / t * Real.negMulLog s + (t - 1) / t * Real.negMulLog ((1 - s) / (t - 1))) =
      edgeEntropyNat t s := by rw [edgeEntropyNat]; field_simp [ht_pos.ne']
  have hrhs : t * Real.negMulLog (1 / t) = edgeEntropyNat t (1 / t) := by
    rw [edgeEntropyNat, show (1 - 1 / t) / (t - 1) = 1 / t by field_simp [ht_pos.ne', ht1_pos.ne']]
    ring
  linarith

private lemma edgeEntropyNat_concave {t a b x y : ℝ} (ht : 2 ≤ t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * edgeEntropyNat t x + b * edgeEntropyNat t y ≤ edgeEntropyNat t (a * x + b * y) := by
  have ht1_pos : 0 < t - 1 := by linarith
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hx0) (Set.mem_Ici.2 hy0) ha hb hab
  have h2 := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.2 (div_nonneg (show 0 ≤ 1 - x by linarith) ht1_pos.le))
    (Set.mem_Ici.2 (div_nonneg (show 0 ≤ 1 - y by linarith) ht1_pos.le)) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  rw [show a * ((1 - x) / (t - 1)) + b * ((1 - y) / (t - 1)) =
      (1 - (a * x + b * y)) / (t - 1) by field_simp [ht1_pos.ne']; nlinarith] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 ht1_pos.le
  simp only [edgeEntropyNat]; linarith

private lemma edgeEntropyNat_antitone {t s₁ s₂ : ℝ} (ht : 2 ≤ t)
    (hs₁ : 1 / t ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    edgeEntropyNat t s₂ ≤ edgeEntropyNat t s₁ := by
  by_cases heq : s₂ = 1 / t
  · rw [le_antisymm hs (heq ▸ hs₁)]
  · have hlt : 1 / t < s₂ := lt_of_le_of_ne (hs₁.trans hs) (Ne.symm heq)
    have hden_pos : 0 < s₂ - 1 / t := by linarith
    let θ : ℝ := (s₂ - s₁) / (s₂ - 1 / t)
    have hθ_mul : θ * (s₂ - 1 / t) = s₂ - s₁ := div_mul_cancel₀ _ hden_pos.ne'
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden_pos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : (1 - θ) * (s₂ - 1 / t) = s₁ - 1 / t := by nlinarith
      exact nonneg_of_mul_nonneg_left (by linarith) hden_pos
    have hcomb : θ * (1 / t) + (1 - θ) * s₂ = s₁ := by nlinarith
    have hinv0 : (0 : ℝ) ≤ 1 / t := by positivity
    have hinv1 : (1 : ℝ) / t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hs₂0 : 0 ≤ s₂ := hinv0.trans hlt.le
    have hconc := edgeEntropyNat_concave ht hinv0 hinv1 hs₂0 hs₂ hθ0 hθ1 (by ring)
    rw [hcomb] at hconc
    nlinarith [edgeEntropyNat_le_inv ht hs₂0 hs₂]

private lemma sum_erase_typeFreq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (hn : 1 ≤ n)
    (M : UnaryModel τ n) (π₀ : UnaryType τ) :
    ∑ π ∈ Finset.univ.erase π₀, (typeCount M π : ℝ) / n = 1 - (typeCount M π₀ : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum := Finset.add_sum_erase Finset.univ (fun π ↦ (typeCount M π : ℝ) / n)
    (Finset.mem_univ π₀)
  have htotal : ∑ π : UnaryType τ, (typeCount M π : ℝ) / n = 1 := by
    rw [← Finset.sum_div,
      show (∑ π : UnaryType τ, (typeCount M π : ℝ)) = n by exact_mod_cast sum_typeCount M,
      div_self hn_pos.ne']
  linarith

private lemma shannonEntropy_le_edgeEntropyNat
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ} (hn : 1 ≤ n)
    (M : UnaryModel τ n) :
    shannonEntropy M * Real.log 2 ≤
      edgeEntropyNat ((2 : ℝ) ^ Fintype.card τ) ((maxTypeCount M : ℝ) / n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htR : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card τ := by exact_mod_cast two_le_two_pow_card τ
  have ht1_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card τ - 1 := by linarith
  obtain ⟨π₂, hπ₂_max, _⟩ := exists_max_secondMax_types M
  rw [shannonEntropy_eq_div_log_two, div_mul_cancel₀ _ hlog2_pos.ne', edgeEntropyNat,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ π₂), hπ₂_max]
  refine add_le_add le_rfl ?_
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ.erase π₂)
    (w := fun _ ↦ (1 : ℝ) / ((2 : ℝ) ^ Fintype.card τ - 1))
    (p := fun π ↦ (typeCount M π : ℝ) / n)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_unaryType_cast π₂]; field_simp [ht1_pos.ne'])
    (fun _ _ ↦ Set.mem_Ici.2 (by positivity))
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_erase_typeFreq hn M π₂, hπ₂_max] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen ht1_pos.le
  rw [show ((2 : ℝ) ^ Fintype.card τ - 1) * (1 / ((2 : ℝ) ^ Fintype.card τ - 1) *
        ∑ π ∈ Finset.univ.erase π₂, Real.negMulLog ((typeCount M π : ℝ) / n)) =
      ∑ π ∈ Finset.univ.erase π₂, Real.negMulLog ((typeCount M π : ℝ) / n) by
        field_simp [ht1_pos.ne'],
    show 1 / ((2 : ℝ) ^ Fintype.card τ - 1) * (1 - (maxTypeCount M : ℝ) / n) =
      (1 - (maxTypeCount M : ℝ) / n) / ((2 : ℝ) ^ Fintype.card τ - 1) by ring] at hmul
  exact hmul

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · simp only [Real.negMulLog]
      nlinarith [Real.log_le_log ha_pos (by linarith : a ≤ a + b),
        Real.log_le_log hb_pos (by linarith : b ≤ a + b)]

private lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.negMulLog (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (negMulLog_add_le (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma binaryEntropyNat_le_of_between {p q : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (hpq : p ≤ q) (hqp : q ≤ 1 - p) :
    Real.negMulLog p + Real.negMulLog (1 - p) ≤ Real.negMulLog q + Real.negMulLog (1 - q) := by
  by_cases hp_half : p = 1 / 2
  · rw [show q = 1 / 2 by linarith, hp_half]
  · have hp_lt : p < 1 / 2 := lt_of_le_of_ne hp2 hp_half
    have hden_pos : 0 < 1 - 2 * p := by linarith
    let θ : ℝ := (1 - p - q) / (1 - 2 * p)
    have hθ_mul : θ * (1 - 2 * p) = 1 - p - q := div_mul_cancel₀ _ hden_pos.ne'
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden_pos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have : (1 - θ) * (1 - 2 * p) = q - p := by nlinarith
      exact nonneg_of_mul_nonneg_left (by linarith) hden_pos
    have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 hp0)
      (Set.mem_Ici.2 (by linarith : 0 ≤ 1 - p)) hθ0 hθ1 (by ring)
    have h2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (by linarith : 0 ≤ 1 - p))
      (Set.mem_Ici.2 hp0) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [show θ * p + (1 - θ) * (1 - p) = q by nlinarith] at h1
    rw [show θ * (1 - p) + (1 - θ) * p = 1 - q by nlinarith] at h2
    linarith

private lemma descriptionComplexity_zero_le_two {τ : Type*} (M : UnaryModel τ 0) :
    descriptionComplexity M ≤ 2 := by
  let φ : UnaryFormula τ := .all 0 (.eq 0 0)
  have hdef : DefinesModel M φ := by
    rw [definesModel_def]
    refine ⟨by simp [φ, UnaryFormula.isSentence_def], fun M' ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · exact ⟨unaryIsoOfEquiv (Equiv.refl (Fin 0)) fun _ a ↦ Fin.elim0 a⟩
    · rw [satSentence_def]; intro a; exact Fin.elim0 a
  have := descriptionComplexity_le_of_defines hdef
  have : φ.size = 2 := by simp [φ]
  omega

/-- Theorem `thm:entropy-lower-upper` (`uusi_arxiv.tex`): global two-sided bounds on
description complexity `C(M)` from a Shannon entropy lower bound. -/
theorem descriptionComplexity_gt_and_lt_of_shannonEntropy_gt
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ}
    (M : UnaryModel τ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hpt : p < 1 / (2 : ℝ) ^ Fintype.card τ)
    (hH : (((2 : ℝ) ^ Fintype.card τ - 1) * p - 1) *
        Real.logb 2 (1 - ((2 : ℝ) ^ Fintype.card τ - 1) * p) -
        ((2 : ℝ) ^ Fintype.card τ - 1) * p * Real.logb 2 p < shannonEntropy M) :
    3 * (n : ℝ) * p - 3 < (descriptionComplexity M : ℝ) ∧
      (descriptionComplexity M : ℝ) <
        3 * (n : ℝ) * (1 - ((2 : ℝ) ^ Fintype.card τ - 1) * p) + (cTau τ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := (2 : ℝ) ^ Fintype.card τ
  have htR : (2 : ℝ) ≤ t := by simp only [t]; exact_mod_cast two_le_two_pow_card τ
  have ht1_pos : (0 : ℝ) < t - 1 := by linarith
  set s₀ : ℝ := 1 - (t - 1) * p
  have hs₀_gt : 1 / t < s₀ := by
    have hpt' : p * t < 1 := (lt_div_iff₀ (by linarith : 0 < t)).1 hpt
    have h1 : (t - 1) * p < (t - 1) / t := (lt_div_iff₀ (by linarith : 0 < t)).2 (by nlinarith)
    have h2 : (1 : ℝ) - (t - 1) / t = 1 / t := by field_simp [(by linarith : t ≠ 0)]; ring
    simp only [s₀]; linarith
  have hs₀_le : s₀ ≤ 1 := by simp only [s₀]; nlinarith
  have hs₀_nn : 0 ≤ s₀ := le_trans (by positivity) hs₀_gt.le
  have harg : (1 - s₀) / (t - 1) = p := by simp only [s₀]; field_simp [ht1_pos.ne']; ring
  have hedge_eq :
      edgeEntropyNat t s₀ =
        (((t - 1) * p - 1) * Real.logb 2 s₀ - (t - 1) * p * Real.logb 2 p) * Real.log 2 := by
    rw [edgeEntropyNat, harg, Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
    field_simp [hlog2_pos.ne']; ring
  have hedge_nn : 0 ≤ edgeEntropyNat t s₀ := by
    rw [edgeEntropyNat, harg]
    have hp1 : p ≤ 1 := hpt.le.trans (div_le_one_of_le₀ (by linarith) (by linarith))
    exact add_nonneg (Real.negMulLog_nonneg hs₀_nn hs₀_le)
      (mul_nonneg ht1_pos.le (Real.negMulLog_nonneg hp0 hp1))
  have hH_mul : edgeEntropyNat t s₀ < shannonEntropy M * Real.log 2 := by
    rw [hedge_eq]; exact mul_lt_mul_of_pos_right hH hlog2_pos
  have hn1 : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this
    have hS0 : shannonEntropy M = 0 := by
      rw [shannonEntropy_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hS0, zero_mul] at hH_mul; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hq_le1 : (maxTypeCount M : ℝ) / n ≤ 1 := by
    obtain ⟨π₂, hπ₂_max, _⟩ := exists_max_secondMax_types M
    rw [← hπ₂_max]; exact div_le_one_of_le₀ (by exact_mod_cast typeCount_le M π₂) hn_pos.le
  have hq_lt : (maxTypeCount M : ℝ) / n < s₀ := by
    by_contra hge; push Not at hge
    linarith [edgeEntropyNat_antitone htR hs₀_gt.le hge hq_le1,
      shannonEntropy_le_edgeEntropyNat hn1 M]
  have hmax_lt : (maxTypeCount M : ℝ) < (n : ℝ) * s₀ := by
    have := (div_lt_iff₀ hn_pos).1 hq_lt; linarith
  have hupper : (descriptionComplexity M : ℝ) < 3 * (n : ℝ) * s₀ + (cTau τ : ℝ) := by
    have hleR : (descriptionComplexity M : ℝ) ≤ 3 * (maxTypeCount M : ℝ) + (cTau τ : ℝ) := by
      exact_mod_cast (descriptionComplexity_le_min M).trans (min_le_left _ _)
    linarith
  have hsec_gt : (n : ℝ) * p < (secondMaxTypeCount M : ℝ) := by
    obtain ⟨π₂, hπ₂_max, hsec_eq⟩ := exists_max_secondMax_types M
    have hsum_erase :
        ∑ π ∈ Finset.univ.erase π₂, (typeCount M π : ℝ) = (n : ℝ) - (maxTypeCount M : ℝ) := by
      have herase := Finset.add_sum_erase Finset.univ (fun π ↦ (typeCount M π : ℝ))
        (Finset.mem_univ π₂)
      rw [show (∑ π : UnaryType τ, (typeCount M π : ℝ)) = n by exact_mod_cast sum_typeCount M,
        hπ₂_max] at herase
      linarith
    have hsum_le :
        ∑ π ∈ Finset.univ.erase π₂, (typeCount M π : ℝ) ≤
          (t - 1) * (secondMaxTypeCount M : ℝ) := by
      calc ∑ π ∈ Finset.univ.erase π₂, (typeCount M π : ℝ)
          ≤ ∑ _π ∈ Finset.univ.erase π₂, (secondMaxTypeCount M : ℝ) :=
            Finset.sum_le_sum fun π hπ ↦ by
              exact_mod_cast (hsec_eq ▸ Finset.le_sup (f := typeCount M) hπ)
        _ = (t - 1) * (secondMaxTypeCount M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase_unaryType_cast π₂]
    have : (t - 1) * ((n : ℝ) * p) < (n : ℝ) - (maxTypeCount M : ℝ) := by
      simp only [s₀] at hmax_lt; nlinarith
    nlinarith
  have hlower : 3 * (n : ℝ) * p - 3 < (descriptionComplexity M : ℝ) := by
    have hlb := three_mul_secondLargestTypeCount_sub_three_le_descriptionComplexity M
    rw [secondLargestCount_typeCount_eq_secondMaxTypeCount M] at hlb
    have hlbR : 3 * (secondMaxTypeCount M : ℝ) - 3 ≤ (descriptionComplexity M : ℝ) := by
      exact_mod_cast hlb
    linarith
  exact ⟨hlower, hupper⟩

/-- Theorem `thm:entropy-upper` (`uusi_arxiv.tex`): improved upper bound `C(M) < 6np + c_τ`
for models with Shannon entropy below the binary entropy `h(p)`. -/
theorem descriptionComplexity_lt_of_shannonEntropy_lt
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n : ℕ}
    (M : UnaryModel τ n) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (hH : shannonEntropy M < (p - 1) * Real.logb 2 (1 - p) - p * Real.logb 2 p) :
    (descriptionComplexity M : ℝ) < 6 * (n : ℝ) * p + (cTau τ : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hC2 := descriptionComplexity_zero_le_two M
    have hc30 : 30 ≤ cTau τ := by
      rw [cTau_def]
      nlinarith [Fintype.card_pos (α := τ), two_le_two_pow_card τ]
    have hC_lt : (descriptionComplexity M : ℝ) < (cTau τ : ℝ) := by
      exact_mod_cast (by omega : descriptionComplexity M < cTau τ)
    simpa using hC_lt
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hH_mul :
        shannonEntropy M * Real.log 2 < Real.negMulLog p + Real.negMulLog (1 - p) := by
      rw [show Real.negMulLog p + Real.negMulLog (1 - p) =
          ((p - 1) * Real.logb 2 (1 - p) - p * Real.logb 2 p) * Real.log 2 by
        rw [Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]; field_simp [hlog2_pos.ne']; ring]
      exact mul_lt_mul_of_pos_right hH hlog2_pos
    have hp_pos : 0 < p := by
      rcases eq_or_lt_of_le hp0 with rfl | hpos
      · simp only [Real.negMulLog_zero, sub_zero, Real.negMulLog_one, add_zero] at hH_mul
        nlinarith [shannonEntropy_nonneg M]
      · exact hpos
    have hsec_lt : (secondMaxTypeCount M : ℝ) < (n : ℝ) * p := by
      by_contra hge; push Not at hge
      have hsec_pos : 0 < secondMaxTypeCount M := by
        exact_mod_cast lt_of_lt_of_le (mul_pos hn_pos hp_pos) hge
      obtain ⟨π₁, π₂, _, hπ₁, hπ₂, _, h12⟩ :=
        exists_distinct_types_of_secondMaxTypeCount_pos hsec_pos
      set q₁ : ℝ := (typeCount M π₁ : ℝ) / n
      set q₂ : ℝ := (typeCount M π₂ : ℝ) / n
      have hp_le_q₁ : p ≤ q₁ := by simp only [q₁, hπ₁]; exact (le_div_iff₀ hn_pos).2 (by linarith)
      have hq₁_le_q₂ : q₁ ≤ q₂ := div_le_div_of_nonneg_right (by exact_mod_cast h12) hn_pos.le
      have hq12_le1 : q₁ + q₂ ≤ 1 := by
        have hsumR : (typeCount M π₁ : ℝ) + (typeCount M π₂ : ℝ) ≤ n := by
          rw [hπ₁, hπ₂]; exact_mod_cast secondMaxTypeCount_add_maxTypeCount_le M
        simp only [q₁, q₂, ← add_div]; exact (div_le_one hn_pos).2 hsumR
      have hsub := negMulLog_sum_le (Finset.univ.erase π₂)
        (f := fun π ↦ (typeCount M π : ℝ) / n) (fun _ _ ↦ by positivity)
      rw [sum_erase_typeFreq hn1 M π₂] at hsub
      have hS_ge :
          Real.negMulLog q₂ + Real.negMulLog (1 - q₂) ≤ shannonEntropy M * Real.log 2 := by
        rw [shannonEntropy_eq_div_log_two, div_mul_cancel₀ _ hlog2_pos.ne',
          ← Finset.add_sum_erase _ _ (Finset.mem_univ π₂)]
        exact add_le_add le_rfl hsub
      linarith [binaryEntropyNat_le_of_between hp0 hp2 (hp_le_q₁.trans hq₁_le_q₂) (by linarith)]
    have hleR : (descriptionComplexity M : ℝ) ≤ 6 * (secondMaxTypeCount M : ℝ) + (cTau τ : ℝ) := by
      exact_mod_cast (descriptionComplexity_le_min M).trans (min_le_right _ _)
    linarith

end ShannonComplexityBounds

section BoundedRankBoltzmannBounds

/-- Benchmark multinomial coefficient `binom(n; h, …, h, n - (2^|τ| - 1) h)` appearing in
Theorem `thm:d-lower` of Section 6 (`uusi_arxiv.tex`). -/
def evenTailMultinomial (τ : Type*) [Fintype τ] (n h : ℕ) : ℕ :=
  n.factorial /
    (h.factorial ^ (2 ^ Fintype.card τ - 1) * (n - (2 ^ Fintype.card τ - 1) * h).factorial)

/-- Definitional unfolding of `evenTailMultinomial`. -/
lemma evenTailMultinomial_def (τ : Type*) [Fintype τ] (n h : ℕ) :
    evenTailMultinomial τ n h =
      n.factorial /
        (h.factorial ^ (2 ^ Fintype.card τ - 1) *
          (n - (2 ^ Fintype.card τ - 1) * h).factorial) := by
  rw [evenTailMultinomial]

/-- Whenever `(2^|τ| - 1) * h ≤ n`, `evenTailMultinomial τ n h` equals the `Nat.multinomial`
coefficient of the tuple assigning `n - (2^|τ| - 1) * h` to `π₀` and `h` to all other types. -/
theorem evenTailMultinomial_eq_multinomial {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n h : ℕ} (hle : (2 ^ Fintype.card τ - 1) * h ≤ n) (π₀ : UnaryType τ) :
    evenTailMultinomial τ n h =
      Nat.multinomial Finset.univ
        (fun π : UnaryType τ ↦ if π = π₀ then n - (2 ^ Fintype.card τ - 1) * h else h) := by
  let f : UnaryType τ → ℕ :=
    fun π ↦ if π = π₀ then n - (2 ^ Fintype.card τ - 1) * h else h
  have hcard_er : (Finset.univ.erase π₀ : Finset (UnaryType τ)).card = 2 ^ Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ π₀), Finset.card_univ, Fintype.card_finset]
  have hsum : ∑ π : UnaryType τ, f π = n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π₀)]
    have herase : ∑ π ∈ Finset.univ.erase π₀, f π = (2 ^ Fintype.card τ - 1) * h := by
      calc ∑ π ∈ Finset.univ.erase π₀, f π
          = ∑ _π ∈ Finset.univ.erase π₀, h :=
            Finset.sum_congr rfl fun π hπ ↦
              ite_eq_right fun heq ↦ absurd heq (Finset.mem_erase.1 hπ).1
        _ = (2 ^ Fintype.card τ - 1) * h := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
    rw [herase]; simp only [f, ↓reduceIte]; omega
  have hprod :
      ∏ π : UnaryType τ, (f π).factorial =
        h.factorial ^ (2 ^ Fintype.card τ - 1) * (n - (2 ^ Fintype.card τ - 1) * h).factorial := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ π₀)]
    have herase :
        ∏ π ∈ Finset.univ.erase π₀, (f π).factorial = h.factorial ^ (2 ^ Fintype.card τ - 1) := by
      calc ∏ π ∈ Finset.univ.erase π₀, (f π).factorial
          = ∏ _π ∈ Finset.univ.erase π₀, h.factorial :=
            Finset.prod_congr rfl fun π hπ ↦ by simp [f, (Finset.mem_erase.1 hπ).1]
        _ = h.factorial ^ (2 ^ Fintype.card τ - 1) := by rw [Finset.prod_const, hcard_er]
    rw [herase]; simp only [f, ↓reduceIte, mul_comm]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (UnaryType τ)) f
  rw [hsum, hprod] at hspec
  rw [evenTailMultinomial_def, ← hspec]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos (Nat.factorial_pos h) _)
    (Nat.factorial_pos _))

/-- Positivity of `evenTailMultinomial τ n h` whenever `(2^|τ| - 1) * h ≤ n`. -/
theorem evenTailMultinomial_pos {τ : Type*} [Fintype τ] {n h : ℕ}
    (hle : (2 ^ Fintype.card τ - 1) * h ≤ n) : 0 < evenTailMultinomial τ n h := by
  classical
  rw [evenTailMultinomial_eq_multinomial hle ∅]; exact Nat.multinomial_pos _ _

private lemma unaryType_unit_cases (π : UnaryType Unit) : π = ∅ ∨ π = {()} := by
  by_cases h : () ∈ π
  · right; ext x; cases x; simp [h]
  · left; ext x; cases x; simp [h]

private lemma univ_unaryType_unit : (Finset.univ : Finset (UnaryType Unit)) = {∅, {()}} := by
  ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact unaryType_unit_cases π

private lemma empty_ne_singleton_unit : (∅ : UnaryType Unit) ≠ {()} := by
  intro h; have : () ∈ (∅ : UnaryType Unit) := h ▸ Finset.mem_singleton_self (); simp at this

private lemma multinomial_unit_eq_choose {n : ℕ} (M : UnaryModel Unit n) :
    Nat.multinomial Finset.univ (typeCount M) = n.choose (typeCount M ∅) := by
  have hsum : typeCount M ∅ + typeCount M {()} = n := by
    simpa [univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit] using sum_typeCount M
  rw [univ_unaryType_unit, Nat.binomial_eq_choose empty_ne_singleton_unit, hsum]

private lemma typeCount_unit_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    let M : UnaryModel Unit n := modelOfTypeAssignment fun i : Fin n ↦ if P i then {()} else ∅
    typeCount M {()} = (Finset.univ.filter P).card ∧
      typeCount M ∅ = n - (Finset.univ.filter P).card := by
  dsimp only
  have hc1 : typeCount (modelOfTypeAssignment fun i : Fin n ↦ if P i then {()} else ∅) {()} =
      (Finset.univ.filter P).card := by
    rw [typeCount_modelOfTypeAssignment]
    congr 1; ext a; simp
  have hsum := sum_typeCount (modelOfTypeAssignment fun i : Fin n ↦ if P i then {()} else ∅)
  rw [univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit, hc1] at hsum
  exact ⟨hc1, by omega⟩

@[instance_reducible]
private def sixSixModel : UnaryModel Unit 12 :=
  modelOfTypeAssignment fun i : Fin 12 ↦ if i.1 < 6 then {()} else ∅

private lemma typeCount_sixSixModel :
    typeCount sixSixModel {()} = 6 ∧ typeCount sixSixModel ∅ = 6 := by
  have h := typeCount_unit_ite (fun i : Fin 12 ↦ i.1 < 6)
  have hcard : (Finset.univ.filter (fun i : Fin 12 ↦ i.1 < 6)).card = 6 := by decide
  exact ⟨h.1.trans hcard, by rw [sixSixModel, h.2, hcard]⟩

private def sixSixFormula : UnaryFormula Unit :=
  .and (.ex 0 (.pred () 0))
    (.and (.ex 0 (.npred () 0))
      (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.ex 6
        (.and (.neq 6 1)
          (.and (.neq 6 2)
            (.and (.neq 6 3)
              (.and (.neq 6 4)
                (.and (.neq 6 5)
                  (.or (.and (.pred () 1) (.pred () 6))
                    (.and (.npred () 1) (.npred () 6)))))))))))))))

private lemma sixSixFormula_isSentence : sixSixFormula.IsSentence := by
  rw [UnaryFormula.isSentence_def]
  decide

private lemma realize_neq_iff {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (x y : ℕ) : Realize S s (.neq x y) ↔ ∃ a b, s x = some a ∧ s y = some b ∧ a ≠ b := Iff.rfl

private lemma realize_pred_iff {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (P : τ) (x : ℕ) : Realize S s (.pred P x) ↔ ∃ a, s x = some a ∧ holds S P a := Iff.rfl

private lemma realize_npred_iff {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (P : τ) (x : ℕ) : Realize S s (.npred P x) ↔ ∃ a, s x = some a ∧ ¬ holds S P a := Iff.rfl

private lemma realize_sixSixFormula_iff (M' : UnaryModel Unit 12) :
    SatSentence M' sixSixFormula ↔
      (∃ a : Fin 12, holds M' () a) ∧
        (∃ a : Fin 12, ¬ holds M' () a) ∧
        ∀ a₁ a₂ a₃ a₄ a₅ : Fin 12, ∃ b : Fin 12,
          b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ b ≠ a₄ ∧ b ≠ a₅ ∧
          ((holds M' () a₁ ∧ holds M' () b) ∨ (¬ holds M' () a₁ ∧ ¬ holds M' () b)) := by
  simp [satSentence_def, sixSixFormula, realize_neq_iff, realize_pred_iff, realize_npred_iff]

private lemma six_le_card_of_no_five_cover {S : Finset (Fin 12)} (hne : S.Nonempty)
    (hstep : ∀ a₁ a₂ a₃ a₄ a₅ : Fin 12, a₁ ∈ S →
      ∃ b ∈ S, b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧ b ≠ a₄ ∧ b ≠ a₅) :
    6 ≤ S.card := by
  by_contra hlt
  obtain ⟨a₀, ha₀⟩ := hne
  let L : List (Fin 12) := S.toList
  have hL_len : L.length = S.card := Finset.length_toList S
  have hL_pos : 0 < L.length := by rw [hL_len]; exact Finset.card_pos.2 ⟨a₀, ha₀⟩
  have h0_mem : L.getD 0 a₀ ∈ S := by
    rw [List.getD_eq_getElem _ _ hL_pos]
    exact Finset.mem_toList.1 (List.getElem_mem hL_pos)
  obtain ⟨b, hbS, hb0, hb1, hb2, hb3, hb4⟩ :=
    hstep (L.getD 0 a₀) (L.getD 1 a₀) (L.getD 2 a₀) (L.getD 3 a₀) (L.getD 4 a₀) h0_mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hbS)
  change j < L.length at hj
  have hj5 : j < 5 := by omega
  have hget : L[j] = L.getD j a₀ := (List.getD_eq_getElem L a₀ hj).symm
  interval_cases j
  · exact hb0 hget
  · exact hb1 hget
  · exact hb2 hget
  · exact hb3 hget
  · exact hb4 hget

private lemma definesClass_sixSixFormula : DefinesClass 12 sixSixModel sixSixFormula := by
  rw [definesClass_def]
  refine ⟨sixSixFormula_isSentence, fun M' ↦ ?_⟩
  rw [realize_sixSixFormula_iff]
  let S₁ : Finset (Fin 12) := Finset.univ.filter fun a : Fin 12 ↦ typeOf M' a = {()}
  let S₀ : Finset (Fin 12) := Finset.univ.filter fun a : Fin 12 ↦ typeOf M' a = ∅
  have hmemS₁ : ∀ a : Fin 12, a ∈ S₁ ↔ holds M' () a := fun a ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (mem_typeOf_iff M' a ()).1 (h ▸ Finset.mem_singleton_self ()),
      fun h ↦ by ext x; cases x; simp [mem_typeOf_iff, h]⟩
  have hmemS₀ : ∀ a : Fin 12, a ∈ S₀ ↔ ¬ holds M' () a := fun a ↦ by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h hhold ↦ by
        have : () ∈ (∅ : UnaryType Unit) := h ▸ (mem_typeOf_iff M' a ()).2 hhold; simp at this,
      fun h ↦ by ext x; cases x; simp [mem_typeOf_iff, h]⟩
  have hcardS₁ : S₁.card = typeCount M' {()} := by rw [typeCount_def]
  have hcardS₀ : S₀.card = typeCount M' ∅ := by rw [typeCount_def]
  have hsum : typeCount M' ∅ + typeCount M' {()} = 12 := by
    simpa [univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit] using sum_typeCount M'
  constructor
  · rintro ⟨⟨a₁, ha₁⟩, ⟨a₀, ha₀⟩, hfor⟩
    have hge₁ : 6 ≤ S₁.card := six_le_card_of_no_five_cover ⟨a₁, (hmemS₁ a₁).2 ha₁⟩
      fun x₁ x₂ x₃ x₄ x₅ hx₁ ↦ by
        obtain ⟨b, hb1, hb2, hb3, hb4, hb5, hcase⟩ := hfor x₁ x₂ x₃ x₄ x₅
        have hx₁' := (hmemS₁ x₁).1 hx₁
        exact ⟨b, (hmemS₁ b).2 (by tauto), hb1, hb2, hb3, hb4, hb5⟩
    have hge₀ : 6 ≤ S₀.card := six_le_card_of_no_five_cover ⟨a₀, (hmemS₀ a₀).2 ha₀⟩
      fun x₁ x₂ x₃ x₄ x₅ hx₁ ↦ by
        obtain ⟨b, hb1, hb2, hb3, hb4, hb5, hcase⟩ := hfor x₁ x₂ x₃ x₄ x₅
        have hx₁' := (hmemS₀ x₁).1 hx₁
        exact ⟨b, (hmemS₀ b).2 (by tauto), hb1, hb2, hb3, hb4, hb5⟩
    have h6 := typeCount_sixSixModel
    have hiso : Isomorphic M' sixSixModel := by
      refine (isomorphic_iff_typeCount_eq M' sixSixModel).2 fun π ↦ ?_
      rcases unaryType_unit_cases π with rfl | rfl <;> omega
    exact hiso.equivD 12
  · intro heqv
    have hsym := (equivD_iff_symm 12 M' sixSixModel).1 heqv
    have heq₁ : S₁.card = 6 := by
      have := hsym {()}; rw [typeCount_sixSixModel.1] at this; omega
    have heq₀ : S₀.card = 6 := by
      have := hsym ∅; rw [typeCount_sixSixModel.2] at this; omega
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.1 (by omega : 0 < S₁.card)
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < S₀.card)
    refine ⟨⟨a₁, (hmemS₁ a₁).1 ha₁⟩, ⟨a₀, (hmemS₀ a₀).1 ha₀⟩, fun x₁ x₂ x₃ x₄ x₅ ↦ ?_⟩
    let F : Finset (Fin 12) := {x₁, x₂, x₃, x₄, x₅}
    have hF : F.card ≤ 5 := by
      change ({x₁, x₂, x₃, x₄, x₅} : Finset (Fin 12)).card ≤ 5
      have h1 := Finset.card_insert_le x₁ ({x₂, x₃, x₄, x₅} : Finset (Fin 12))
      have h2 := Finset.card_insert_le x₂ ({x₃, x₄, x₅} : Finset (Fin 12))
      have h3 := Finset.card_insert_le x₃ ({x₄, x₅} : Finset (Fin 12))
      have h4 := Finset.card_insert_le x₄ ({x₅} : Finset (Fin 12))
      simp only [Finset.card_singleton] at h4; omega
    by_cases hx₁ : holds M' () x₁
    · obtain ⟨b, hb⟩ := Finset.card_pos.1
        (show 0 < (S₁ \ F).card by have := Finset.le_card_sdiff F S₁; omega)
      rw [Finset.mem_sdiff] at hb
      have hnotF : b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ b ≠ x₄ ∧ b ≠ x₅ := by simpa [F] using hb.2
      exact ⟨b, hnotF.1, hnotF.2.1, hnotF.2.2.1, hnotF.2.2.2.1, hnotF.2.2.2.2,
        Or.inl ⟨hx₁, (hmemS₁ b).1 hb.1⟩⟩
    · obtain ⟨b, hb⟩ := Finset.card_pos.1
        (show 0 < (S₀ \ F).card by have := Finset.le_card_sdiff F S₀; omega)
      rw [Finset.mem_sdiff] at hb
      have hnotF : b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ b ≠ x₄ ∧ b ≠ x₅ := by simpa [F] using hb.2
      exact ⟨b, hnotF.1, hnotF.2.1, hnotF.2.2.1, hnotF.2.2.2.1, hnotF.2.2.2.2,
        Or.inr ⟨hx₁, (hmemS₀ b).1 hb.1⟩⟩

/-- Counterexample to the unrepaired statement of Theorem `thm:d-lower` (`uusi_arxiv.tex`):
on `τ = Unit` (`2^|τ| = 2`), `n = 12`, `d = 12`, `h = 11`, the balanced `(6, 6)` model satisfies
`1 ≤ h ≤ d - 1`, `(2^|τ| - 1) * h ≤ n`, `d ≤ n`, and `log₂ binom(12; 11, 1) < H_B^12(M)`, yet
`C_12(M) ≤ 29 < 30 = 3 * 11 - 3`. -/
theorem exists_counterexample_d_lower :
    ∃ (n d h : ℕ) (M : UnaryModel Unit n),
      1 ≤ h ∧ h ≤ d - 1 ∧ (2 ^ Fintype.card Unit - 1) * h ≤ n ∧ d ≤ n ∧
        Real.logb 2 (evenTailMultinomial Unit n h) < dBoltzmannEntropy d M ∧
        dDescriptionComplexity d M < 3 * h - 3 := by
  refine ⟨12, 12, 11, sixSixModel, by decide, by decide, by decide, le_rfl, ?_, ?_⟩
  · have heven : evenTailMultinomial Unit 12 11 = 12 := by rw [evenTailMultinomial_def]; decide
    have hmult : Nat.multinomial Finset.univ (typeCount sixSixModel) = 924 := by
      rw [multinomial_unit_eq_choose, typeCount_sixSixModel.2]; decide
    have hlt : Real.logb 2 (evenTailMultinomial Unit 12 11) < boltzmannEntropy sixSixModel := by
      rw [heven, boltzmannEntropy_eq_logb_multinomial, hmult]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_lt_of_le hlt (boltzmannEntropy_le_dBoltzmannEntropy 12 sixSixModel)
  · have hle := dDescriptionComplexity_le_of_defines definesClass_sixSixFormula
      (by simp [sixSixFormula])
    have hsz : sixSixFormula.size = 29 := by simp [sixSixFormula]
    omega

private lemma sum_shift_eq {α : Type*} [Fintype α] [DecidableEq α]
    {c : α → ℕ} {a b : α} (hab : a ≠ b) (hcb : 1 ≤ c b) :
    ∑ x : α, (if x = a then c a + 1 else if x = b then c b - 1 else c x) = ∑ x : α, c x := by
  let c' : α → ℕ := fun x ↦ if x = a then c a + 1 else if x = b then c b - 1 else c x
  have h1 := Finset.add_sum_erase (Finset.univ : Finset α) c' (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) c'
    (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
  have h1' := Finset.add_sum_erase (Finset.univ : Finset α) c (Finset.mem_univ a)
  have h2' := Finset.add_sum_erase (Finset.univ.erase a) c
    (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, c' x =
      ∑ x ∈ (Finset.univ.erase a).erase b, c x :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp [c', (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, (Finset.mem_erase.1 hx).1]
  have hca : c' a = c a + 1 := by simp [c']
  have hcb' : c' b = c b - 1 := by simp [c', hab.symm]
  change ∑ x : α, c' x = ∑ x : α, c x; omega

private lemma multinomial_step_le {α : Type*} [Fintype α] [DecidableEq α]
    {c : α → ℕ} {a b : α} (hab : a ≠ b) (hle : c a + 1 ≤ c b) :
    Nat.multinomial Finset.univ c ≤
      Nat.multinomial Finset.univ
        (fun x ↦ if x = a then c a + 1 else if x = b then c b - 1 else c x) := by
  let c' : α → ℕ := fun x ↦ if x = a then c a + 1 else if x = b then c b - 1 else c x
  have hsum : ∑ x : α, c' x = ∑ x : α, c x := sum_shift_eq hab (by omega)
  have hprod_le : ∏ x : α, (c' x).factorial ≤ ∏ x : α, (c x).factorial := by
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset α) (fun x ↦ (c' x).factorial)
      (Finset.mem_univ a)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase a) (fun x ↦ (c' x).factorial)
      (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
    have h1' := Finset.mul_prod_erase (Finset.univ : Finset α) (fun x ↦ (c x).factorial)
      (Finset.mem_univ a)
    have h2' := Finset.mul_prod_erase (Finset.univ.erase a) (fun x ↦ (c x).factorial)
      (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
    have hrest : ∏ x ∈ (Finset.univ.erase a).erase b, (c' x).factorial =
        ∏ x ∈ (Finset.univ.erase a).erase b, (c x).factorial :=
      Finset.prod_congr rfl fun x hx ↦ by
        simp [c', (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1, (Finset.mem_erase.1 hx).1]
    have hpair : (c' a).factorial * (c' b).factorial ≤ (c a).factorial * (c b).factorial := by
      have hca : c' a = c a + 1 := by simp [c']
      have hcb : c' b = c b - 1 := by simp [c', hab.symm]
      have hbfac : (c b).factorial = c b * (c b - 1).factorial := by
        cases h : c b with | zero => omega | succ k => simp [Nat.factorial_succ]
      rw [hca, hcb, Nat.factorial_succ, hbfac]
      calc (c a + 1) * (c a).factorial * (c b - 1).factorial
          = (c a + 1) * ((c a).factorial * (c b - 1).factorial) := by ring
        _ ≤ c b * ((c a).factorial * (c b - 1).factorial) := Nat.mul_le_mul_right _ hle
        _ = (c a).factorial * (c b * (c b - 1).factorial) := by ring
    rw [← h1, ← h2, ← h1', ← h2', hrest, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hpair
  have hspec := Nat.multinomial_spec (Finset.univ : Finset α) c
  have hspec' := Nat.multinomial_spec (Finset.univ : Finset α) c'
  rw [hsum] at hspec'
  have hmul : (∏ x : α, (c' x).factorial) * Nat.multinomial Finset.univ c ≤
      (∏ x : α, (c' x).factorial) * Nat.multinomial Finset.univ c' :=
    (Nat.mul_le_mul_right _ hprod_le).trans (by rw [hspec, hspec'])
  exact Nat.le_of_mul_le_mul_left hmul (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)

private lemma multinomial_le_evenTailMultinomial
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n h : ℕ}
    (hh1 : 1 ≤ h) (hn : 2 ^ Fintype.card τ * h ≤ n + 1) (π₂ : UnaryType τ) :
    ∀ D : ℕ, ∀ c : UnaryType τ → ℕ,
      ∑ π : UnaryType τ, c π = n →
      (∀ π : UnaryType τ, π ≠ π₂ → c π ≤ h) →
      ∑ π ∈ Finset.univ.erase π₂, (h - c π) = D →
      Nat.multinomial Finset.univ c ≤ evenTailMultinomial τ n h := by
  have hcard_er : (Finset.univ.erase π₂ : Finset (UnaryType τ)).card = 2 ^ Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ π₂), Finset.card_univ, Fintype.card_finset]
  have hmul_split : (2 ^ Fintype.card τ - 1) * h + h = 2 ^ Fintype.card τ * h := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel Nat.one_le_two_pow]
  intro D; induction D with
  | zero =>
    intro c hsum hle hD
    have hother_eq : ∀ π : UnaryType τ, π ≠ π₂ → c π = h := fun π hne ↦ by
      have h0 := (Finset.sum_eq_zero_iff.1 hD) π (Finset.mem_erase.2 ⟨hne, Finset.mem_univ π⟩)
      have := hle π hne; omega
    have hπ₂_eq : c π₂ = n - (2 ^ Fintype.card τ - 1) * h := by
      have herase := Finset.add_sum_erase Finset.univ c (Finset.mem_univ π₂)
      have hsum_er : ∑ π ∈ Finset.univ.erase π₂, c π = (2 ^ Fintype.card τ - 1) * h := by
        calc ∑ π ∈ Finset.univ.erase π₂, c π
            = ∑ _π ∈ Finset.univ.erase π₂, h :=
              Finset.sum_congr rfl fun π hπ ↦ hother_eq π (Finset.mem_erase.1 hπ).1
          _ = (2 ^ Fintype.card τ - 1) * h := by rw [Finset.sum_const, smul_eq_mul, hcard_er]
      omega
    rw [evenTailMultinomial_eq_multinomial (by omega) π₂]
    refine le_of_eq (Nat.multinomial_congr fun π _ ↦ ?_)
    by_cases hpi : π = π₂ <;> simp [hpi, hπ₂_eq, hother_eq]
  | succ D ih =>
    intro c hsum hle hD
    have hex : ∃ π₁ ∈ Finset.univ.erase π₂, 0 < h - c π₁ := by
      by_contra hall; push Not at hall
      have h0 : ∑ π ∈ Finset.univ.erase π₂, (h - c π) = 0 :=
        Finset.sum_eq_zero fun π hπ ↦ Nat.eq_zero_of_le_zero (hall π hπ)
      omega
    obtain ⟨π₁, hπ₁_mem, hπ₁_pos⟩ := hex
    have hne : π₁ ≠ π₂ := (Finset.mem_erase.1 hπ₁_mem).1
    have hsum_erase_add :
        (∑ π ∈ Finset.univ.erase π₂, c π) + (D + 1) = (2 ^ Fintype.card τ - 1) * h := by
      have hcomb : ∑ π ∈ Finset.univ.erase π₂, (c π + (h - c π)) =
          ∑ _π ∈ Finset.univ.erase π₂, h :=
        Finset.sum_congr rfl fun π hπ ↦ Nat.add_sub_of_le (hle π (Finset.mem_erase.1 hπ).1)
      rw [Finset.sum_add_distrib, hD, Finset.sum_const, smul_eq_mul, hcard_er] at hcomb
      exact hcomb
    have herase_eq := Finset.add_sum_erase Finset.univ c (Finset.mem_univ π₂)
    have hstep_le : c π₁ + 1 ≤ c π₂ := by omega
    let c' : UnaryType τ → ℕ :=
      fun π ↦ if π = π₁ then c π₁ + 1 else if π = π₂ then c π₂ - 1 else c π
    have hsum' : ∑ π : UnaryType τ, c' π = n := (sum_shift_eq hne (by omega)).trans hsum
    have hle' : ∀ π : UnaryType τ, π ≠ π₂ → c' π ≤ h := fun π hπ₂ ↦ by
      by_cases hπ₁ : π = π₁
      · subst hπ₁; simp only [c', ↓reduceIte]; omega
      · simp only [c', hπ₁, hπ₂, ↓reduceIte]; exact hle π hπ₂
    have hD' : ∑ π ∈ Finset.univ.erase π₂, (h - c' π) = D := by
      have h1 := Finset.add_sum_erase (Finset.univ.erase π₂) (fun π ↦ h - c' π) hπ₁_mem
      have h1' := Finset.add_sum_erase (Finset.univ.erase π₂) (fun π ↦ h - c π) hπ₁_mem
      have hrest : ∑ π ∈ (Finset.univ.erase π₂).erase π₁, (h - c' π) =
          ∑ π ∈ (Finset.univ.erase π₂).erase π₁, (h - c π) :=
        Finset.sum_congr rfl fun π hπ ↦ by
          simp [c', (Finset.mem_erase.1 hπ).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hπ).2).1]
      have hc1 : c' π₁ = c π₁ + 1 := by simp [c']
      omega
    exact (multinomial_step_le hne hstep_le).trans (ih c' hsum' hle' hD')

/-- Sharp repaired Theorem `thm:d-lower` (`uusi_arxiv.tex`): under the sharp feasibility condition
`2^|τ| * h ≤ n + 1` and `1 ≤ h ≤ d - 1`, `H_B^d(M) > log₂ binom(n; h, …, h, n - (2^|τ| - 1) h)`
implies `C_d(M) > 3h - 3`. -/
theorem three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n d h : ℕ}
    (hh1 : 1 ≤ h) (hhd : h ≤ d - 1) (hn : 2 ^ Fintype.card τ * h ≤ n + 1)
    (M : UnaryModel τ n)
    (hH : Real.logb 2 (evenTailMultinomial τ n h) < dBoltzmannEntropy d M) :
    3 * h - 3 < dDescriptionComplexity d M := by
  have hd : 1 ≤ d := by omega
  have hsec_gt : h + 1 ≤ secondLargestCount (equivDTuple d M) := by
    by_contra hlt
    obtain ⟨π₂, hπ₂_max, _⟩ := exists_max_secondMax_types M
    have hother_le : ∀ π : UnaryType τ, π ≠ π₂ → typeCount M π ≤ h := fun π hne ↦ by
      have hmax : equivDTuple d M π ≤ equivDTuple d M π₂ := by
        have := hπ₂_max ▸ typeCount_le_maxTypeCount M π
        rw [equivDTuple_def, equivDTuple_def]; omega
      have hmin : equivDTuple d M π ≤ secondLargestCount (equivDTuple d M) := by
        rw [secondLargestCount_def]
        calc equivDTuple d M π
            = min (equivDTuple d M π) (equivDTuple d M π₂) := (min_eq_left hmax).symm
          _ ≤ (Finset.univ.erase π).sup (fun b ↦ min (equivDTuple d M π) (equivDTuple d M b)) :=
            Finset.le_sup (f := fun b ↦ min (equivDTuple d M π) (equivDTuple d M b))
              (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ π₂⟩)
          _ ≤ Finset.univ.sup (fun a ↦
                (Finset.univ.erase a).sup fun b ↦ min (equivDTuple d M a) (equivDTuple d M b)) :=
            Finset.le_sup (f := fun a ↦
                (Finset.univ.erase a).sup fun b ↦ min (equivDTuple d M a) (equivDTuple d M b))
              (Finset.mem_univ π)
      have hlt_d : equivDTuple d M π < d := by omega
      rw [equivDTuple_def] at hlt_d hmin; omega
    have heqv_iff : ∀ M' : UnaryModel τ n, equivD d M' M ↔ Isomorphic M' M := fun M' ↦ by
      refine ⟨fun heqv ↦ ?_, fun hiso ↦ hiso.equivD d⟩
      have hsym := (equivD_iff_symm d M' M).1 heqv
      refine (isomorphic_iff_typeCount_eq M' M).2 fun π ↦ ?_
      by_cases hpi : π = π₂
      · subst hpi
        have hsum1 := Finset.add_sum_erase Finset.univ (typeCount M') (Finset.mem_univ π)
        have hsum2 := Finset.add_sum_erase Finset.univ (typeCount M) (Finset.mem_univ π)
        rw [sum_typeCount M'] at hsum1; rw [sum_typeCount M] at hsum2
        have herase : ∑ x ∈ Finset.univ.erase π, typeCount M' x =
            ∑ x ∈ Finset.univ.erase π, typeCount M x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have := hother_le x (Finset.mem_erase.1 hx).1; have := hsym x; omega
        omega
      · have := hother_le π hpi; have := hsym π; omega
    have hcard_eq : equivDClassCard d M = Nat.multinomial Finset.univ (typeCount M) := by
      rw [equivDClassCard_def, ← card_isoClass_eq_multinomial M]
      exact Fintype.card_congr (Equiv.subtypeEquivRight heqv_iff)
    have hmult_le : Nat.multinomial Finset.univ (typeCount M) ≤ evenTailMultinomial τ n h :=
      multinomial_le_evenTailMultinomial hh1 hn π₂ _ (typeCount M) (sum_typeCount M) hother_le rfl
    have hB_le : dBoltzmannEntropy d M ≤ Real.logb 2 (evenTailMultinomial τ n h) := by
      rw [dBoltzmannEntropy_def, hcard_eq]
      exact Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast Nat.multinomial_pos _ _) (by exact_mod_cast hmult_le)
    linarith
  have := three_mul_secondLargestTruncated_sub_three_le_dDescriptionComplexity hd M
  omega

/-- Corollary of the repaired Theorem `thm:d-lower` under the standard condition
`2^|τ| * h ≤ n`. -/
theorem three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt_of_le
    {τ : Type*} [Fintype τ] [DecidableEq τ] {n d h : ℕ}
    (hh1 : 1 ≤ h) (hhd : h ≤ d - 1) (hn : 2 ^ Fintype.card τ * h ≤ n)
    (M : UnaryModel τ n)
    (hH : Real.logb 2 (evenTailMultinomial τ n h) < dBoltzmannEntropy d M) :
    3 * h - 3 < dDescriptionComplexity d M :=
  three_mul_sub_three_lt_dDescriptionComplexity_of_dBoltzmannEntropy_gt
    hh1 hhd (Nat.le_succ_of_le hn) M hH

/-- Theorem `thm:d-upper` (`uusi_arxiv.tex`): for `1 ≤ h ≤ d - 1`, if
`H_B^d(M) < log₂ binom(n; h)`, then `C_d(M) < 6h + c_τ`. -/
theorem dDescriptionComplexity_lt_of_dBoltzmannEntropy_lt
    {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty τ] {n d h : ℕ}
    (hh1 : 1 ≤ h) (hhd : h ≤ d - 1) (M : UnaryModel τ n)
    (hH : dBoltzmannEntropy d M < Real.logb 2 (Nat.choose n h)) :
    dDescriptionComplexity d M < 6 * h + cTau τ := by
  have hd : 1 ≤ d := by omega
  have hsec_lt : secondLargestCount (equivDTuple d M) < h := by
    by_contra hge; push Not at hge
    have hcard : 2 ≤ Fintype.card (UnaryType τ) := by
      rw [Fintype.card_finset]; exact two_le_two_pow_card τ
    obtain ⟨π₁, π₂, hne, hπ₁, h12, _⟩ := exists_pair_secondLargestCount hcard (equivDTuple d M)
    have h1_le : h ≤ typeCount M π₁ := by
      have : equivDTuple d M π₁ ≤ typeCount M π₁ := by rw [equivDTuple_def]; exact min_le_left _ _
      omega
    have h2_le : h ≤ typeCount M π₂ := by
      have : equivDTuple d M π₂ ≤ typeCount M π₂ := by rw [equivDTuple_def]; exact min_le_left _ _
      omega
    have hsum_pair : typeCount M π₁ + typeCount M π₂ ≤ n := by
      have hle := Finset.sum_le_sum_of_subset (f := typeCount M)
        (Finset.subset_univ ({π₁, π₂} : Finset (UnaryType τ)))
      rw [Finset.sum_pair hne, sum_typeCount M] at hle; exact hle
    have hch_mult : n.choose (typeCount M π₁) ≤ Nat.multinomial Finset.univ (typeCount M) := by
      simpa [sum_typeCount M] using choose_le_multinomial (typeCount M) π₁
    have hch_le : n.choose h ≤ equivDClassCard d M :=
      (choose_le_choose_of_le_sub h1_le (by omega)).trans <| hch_mult.trans <|
        (card_isoClass_eq_multinomial M ▸ card_isoClass_le_equivDClassCard d M)
    have hB_ge : Real.logb 2 (Nat.choose n h) ≤ dBoltzmannEntropy d M := by
      rw [dBoltzmannEntropy_def]
      exact Real.logb_le_logb_of_le (by norm_num)
        (by exact_mod_cast Nat.choose_pos (by omega : h ≤ n)) (by exact_mod_cast hch_le)
    linarith
  have hC_le :
      dDescriptionComplexity d M ≤ 6 * secondLargestCount (equivDTuple d M) + cTau τ :=
    dDescriptionComplexity_le_of_secondLargest_lt M (by omega)
  omega

end BoundedRankBoltzmannBounds

section NonVacuityWitnesses

private lemma binary_quarter_entropy_lt_one :
    (((2 : ℝ) ^ Fintype.card Unit - 1) * (1 / 4 : ℝ) - 1) *
        Real.logb 2 (1 - ((2 : ℝ) ^ Fintype.card Unit - 1) * (1 / 4 : ℝ)) -
        ((2 : ℝ) ^ Fintype.card Unit - 1) * (1 / 4 : ℝ) * Real.logb 2 (1 / 4 : ℝ) < 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_cmp : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : (16 : ℝ) < 27)
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at h
    push_cast at h; exact h
  have hlogb3 : (4 / 3 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2_pos]; linarith
  have hlogb4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlogb_34 : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlogb4]
  have hlogb_14 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one, hlogb4]; ring
  rw [show (2 : ℝ) ^ Fintype.card Unit = 2 by simp,
    show (1 : ℝ) - (2 - 1) * (1 / 4 : ℝ) = 3 / 4 by norm_num, hlogb_34, hlogb_14]
  linarith

/-- Non-vacuity check confirming that all four conditional Section 6 entropy-complexity theorems
(`thm:entropy-lower-upper`, `thm:entropy-upper`, repaired `thm:d-lower`, and `thm:d-upper`) are
jointly satisfiable on concrete non-monochromatic `UnaryModel Unit n` structures. -/
theorem exists_section6_entropy_witnesses :
    (∃ (M : UnaryModel Unit 2) (p : ℝ),
      0 ≤ p ∧ p < 1 / (2 : ℝ) ^ Fintype.card Unit ∧
        (((2 : ℝ) ^ Fintype.card Unit - 1) * p - 1) *
            Real.logb 2 (1 - ((2 : ℝ) ^ Fintype.card Unit - 1) * p) -
            ((2 : ℝ) ^ Fintype.card Unit - 1) * p * Real.logb 2 p < shannonEntropy M) ∧
    (∃ (M : UnaryModel Unit 4) (p : ℝ),
      0 ≤ p ∧ p ≤ 1 / 2 ∧
        shannonEntropy M < (p - 1) * Real.logb 2 (1 - p) - p * Real.logb 2 p) ∧
    (∃ (M : UnaryModel Unit 6),
      1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 4 - 1 ∧ 2 ^ Fintype.card Unit * 2 ≤ 6 + 1 ∧
        Real.logb 2 (evenTailMultinomial Unit 6 2) < dBoltzmannEntropy 4 M) ∧
    (∃ (M : UnaryModel Unit 6),
      1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 4 - 1 ∧
        dBoltzmannEntropy 4 M < Real.logb 2 (Nat.choose 6 2)) := by
  have hlog_half : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_one,
      Real.logb_self_eq_one (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · let M : UnaryModel Unit 2 :=
      modelOfTypeAssignment fun i : Fin 2 ↦ if i.1 = 0 then {()} else ∅
    have hc := typeCount_unit_ite (fun i : Fin 2 ↦ i.1 = 0)
    have hcard : (Finset.univ.filter (fun i : Fin 2 ↦ i.1 = 0)).card = 1 := by decide
    have hS : shannonEntropy M = 1 := by
      rw [shannonEntropy_def, univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit,
        hc.1, hc.2, hcard]
      norm_num [hlog_half]
    refine ⟨M, 1 / 4, by norm_num, by simp; norm_num, hS ▸ binary_quarter_entropy_lt_one⟩
  · let M : UnaryModel Unit 4 :=
      modelOfTypeAssignment fun i : Fin 4 ↦ if i.1 = 0 then {()} else ∅
    have hc := typeCount_unit_ite (fun i : Fin 4 ↦ i.1 = 0)
    have hcard : (Finset.univ.filter (fun i : Fin 4 ↦ i.1 = 0)).card = 1 := by decide
    have hS : shannonEntropy M < 1 := by
      rw [shannonEntropy_def, univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit,
        hc.1, hc.2, hcard]
      have hcmp := binary_quarter_entropy_lt_one
      rw [show (2 : ℝ) ^ Fintype.card Unit = 2 by simp,
        show (1 : ℝ) - (2 - 1) * (1 / 4 : ℝ) = 3 / 4 by norm_num] at hcmp
      norm_num at hcmp ⊢; linarith
    refine ⟨M, 1 / 2, by norm_num, le_rfl, ?_⟩
    rw [show ((1 / 2 : ℝ) - 1) * Real.logb 2 (1 - (1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * Real.logb 2 (1 / 2 : ℝ) = 1 by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog_half]; ring]
    exact hS
  · let M : UnaryModel Unit 6 :=
      modelOfTypeAssignment fun i : Fin 6 ↦ if i.1 < 3 then {()} else ∅
    have hc := typeCount_unit_ite (fun i : Fin 6 ↦ i.1 < 3)
    have hcard : (Finset.univ.filter (fun i : Fin 6 ↦ i.1 < 3)).card = 3 := by decide
    refine ⟨M, by decide, by decide, by decide, ?_⟩
    have heven : evenTailMultinomial Unit 6 2 = 15 := by rw [evenTailMultinomial_def]; decide
    have hmult : Nat.multinomial Finset.univ (typeCount M) = 20 := by
      rw [multinomial_unit_eq_choose, hc.2, hcard]; decide
    have hlt : Real.logb 2 (evenTailMultinomial Unit 6 2) < boltzmannEntropy M := by
      rw [heven, boltzmannEntropy_eq_logb_multinomial, hmult]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_lt_of_le hlt (boltzmannEntropy_le_dBoltzmannEntropy 4 M)
  · let M : UnaryModel Unit 6 :=
      modelOfTypeAssignment fun i : Fin 6 ↦ if i.1 = 0 then {()} else ∅
    have hc := typeCount_unit_ite (fun i : Fin 6 ↦ i.1 = 0)
    have hcard : (Finset.univ.filter (fun i : Fin 6 ↦ i.1 = 0)).card = 1 := by decide
    have hc1 : typeCount M {()} = 1 := hc.1.trans hcard
    have hc0 : typeCount M ∅ = 5 := by rw [hc.2, hcard]
    have heqv_iff : ∀ M' : UnaryModel Unit 6, equivD 4 M' M ↔ Isomorphic M' M := fun M' ↦ by
      refine ⟨fun heqv ↦ ?_, fun hiso ↦ hiso.equivD 4⟩
      have hsym := (equivD_iff_symm 4 M' M).1 heqv
      have h1 : typeCount M' {()} = 1 := by have := hsym {()}; omega
      have hsum' := sum_typeCount M'
      rw [univ_unaryType_unit, Finset.sum_pair empty_ne_singleton_unit, h1] at hsum'
      refine (isomorphic_iff_typeCount_eq M' M).2 fun π ↦ ?_
      rcases unaryType_unit_cases π with rfl | rfl <;> omega
    have hcard_cls : equivDClassCard 4 M = 6 := by
      rw [equivDClassCard_def, Fintype.card_congr (Equiv.subtypeEquivRight heqv_iff),
        card_isoClass_eq_multinomial, multinomial_unit_eq_choose, hc0]
      decide
    refine ⟨M, by decide, by decide, ?_⟩
    rw [dBoltzmannEntropy_def, hcard_cls, show Nat.choose 6 2 = 15 by decide]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end NonVacuityWitnesses

end

end Papers.arxiv_2406_02108
