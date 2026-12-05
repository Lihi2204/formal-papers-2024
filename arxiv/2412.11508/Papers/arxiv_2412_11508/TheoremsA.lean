module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Legendre theorems for certain overpartitions and overpartition pairs", arXiv:2412.11508,
   https://arxiv.org/abs/2412.11508. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11508.TheoremFG
public import Papers.arxiv_2412_11508.AndrewsWarnaar
public import PaperLib.Analysis.QCalculus.Basic

import PaperLib.Analysis.QCalculus.ThreePhiTwo
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Proofs of Theorems 2 and 3 (`A'` and `A''`) and Equation `(5.2)` Counterexample

Formalization of Section 4 (`\label{sec proof A'}`, Theorem 2 `\label{thm A'}`), Section 5
(`\label{sec proof A''}`, Theorem 3 `\label{thm A''}`), exact integer coefficient evaluations at
triangular numbers for `A'` and `A''`, and the counterexample witness for the `b/c` misprint in
Equation `(5.2)` of George E. Andrews and Mohamed El Bachraoui, *"Legendre
theorems for certain overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11508.thm_A'_tsum_sq`: `(q^2; q^2)_\infty^3 + 2 \mathcal{A}_1(q^2) =
  \sum_{n \ge 0} (-1)^n q^{n^2 + n}` via Sears's `(III.10)` transformation and Andrews--Warnaar at
  `z = -1`.
- `Papers.arxiv_2412_11508.A'_eq`, `A'_triangular`, `A'_eq_zero_of_forall_ne`: exact integer
  coefficient formulas for `A'(n)` deduced analytically from `thm_A'_tsum_sq` and Jacobi's cube
  identity `(4.1)`.
- `Papers.arxiv_2412_11508.thm_A'_tsum`, `thm_A'_qPochhammer_tsum`: Theorem 2
  over arbitrary complete normed fields with `‖q‖ < 1`.
- `Papers.arxiv_2412_11508.thm_A''_tsum_sq`: `\psi(q^2) + 2 \mathcal{A}_2(q^2) =
  \sum_{n \ge 0} (2n + 1) q^{n(n + 1)}` via Hall's `(III.9)` transformation and Andrews--Warnaar at
  `z = 1`.
- `Papers.arxiv_2412_11508.A''_eq`, `A''_triangular`, `A''_eq_zero_of_forall_ne`: exact integer
  coefficient formulas for `A''(n)` deduced analytically from `thm_A''_tsum_sq` and Gauss's
  `\psi(q)` identity `(5.1)`.
- `thm_A''_tsum`, `thm_A''_qPochhammer_tsum`: Theorem 3 over arbitrary complete normed fields
  with `‖q‖ < 1`.
- `Papers.arxiv_2412_11508.thm_GR2_literal_erratum_witness`: concrete real witness at
  `(a, b, c, d, e, q) = (-2, 1 / 4, -2, -1 / 2, -1 / 2, 1 / 4)` verifying all hypotheses of
  `QCalculus.phi32_hall_transform` and refuting the literal Equation `(5.2)` right-hand side with
  `b / c` in place of `d / c`.

## Source correspondence

Corresponds to Theorems 2–3 (`\label{thm A'}`, `main.tex` lines 166–184),
Section 4 (`\label{sec proof A'}`, `main.tex` lines 516–579), and Section 5
(`\label{sec proof A''}`, `main.tex` lines 580–629) of `main.tex`
(`arXiv:2412.11508v1`).

## Formalization Notes

In `main.tex` (`arXiv:2412.11508v1`), Equation `(5.2)`
(`\label{GR-2}`, line 589) states Hall's transformation `(III.9)` with upper parameter `b / c`
in place of `d / c` on the right-hand side. In the subsequent derivation (line 610), the
authors substitute `d / c = -q` correctly rather than `b / c = -q^{-1}`. Theorem
`thm_GR2_literal_erratum_witness` exhibits a concrete real counterexample refuting the literal
`(5.2)` formula with `b / c`.
-/

public section

namespace Papers.arxiv_2412_11508

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ_left qPochhammer_add qPochhammerInf)
open QCalculus (phi32)

section PrivateHelpers

private lemma norm_sq_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma lt_tri_succ (m : ℕ) : m < (m + 1) * (m + 2) / 2 := by
  have h2 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := two_mul_tri (m + 1)
  have hle : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by nlinarith
  omega

private lemma tri_succ_injective : Function.Injective (fun m : ℕ ↦ (m + 1) * (m + 2) / 2) := by
  intro a b hab
  dsimp only at hab
  have ha := two_mul_tri (a + 1)
  have hb := two_mul_tri (b + 1)
  rw [show a + 1 + 1 = a + 2 by ring] at ha
  rw [show b + 1 + 1 = b + 2 by ring] at hb
  have heq : (a + 1) * (a + 2) = (b + 1) * (b + 2) := by omega
  nlinarith

private lemma summable_phi32_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a₁ a₂ a₃ : 𝕜) {b₁ b₂ q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb₁ : ∀ k : ℕ, b₁ * q ^ k ≠ 1) (hb₂ : ∀ k : ℕ, b₂ * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      (qPochhammer a₁ q k * qPochhammer a₂ q k * qPochhammer a₃ q k /
        (qPochhammer q q k * (qPochhammer b₁ q k * qPochhammer b₂ q k))) * z ^ k := by
  have hb : ∀ j : Fin 2, ∀ k : ℕ, ![b₁, b₂] j * q ^ k ≠ 1 := fun j k ↦ by
    fin_cases j
    · exact hb₁ k
    · exact hb₂ k
  have hs := QCalculus.summable_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl
    ![a₁, a₂, a₃] hq hz hb
  refine hs.congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two]
  have hexp : ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc]

private lemma norm_mul_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {c q : 𝕜} (hc : ‖c‖ ≤ 1)
    (hq : ‖q‖ < 1) (m : ℕ) : c * q ^ (m + 1) * q ^ (0 : ℕ) ≠ 1 := by
  intro h
  have hlt : ‖c * q ^ (m + 1) * q ^ (0 : ℕ)‖ < 1 := by
    rw [pow_zero, mul_one, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hc).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m))
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammerInf_odd_mul_neg_cube_mul_neg_sq {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (1 + q) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
      qPochhammerInf (-q ^ 2) (q ^ 2)) = 1 := by
  have hq2 := norm_sq_lt_one hq
  have hshift : (1 + q) * qPochhammerInf (-q ^ 3) (q ^ 2) = qPochhammerInf (-q) (q ^ 2) := by
    have h := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
    rw [sub_neg_eq_add, show -q * q ^ 2 = -q ^ 3 by ring] at h
    exact h.symm
  have heo : qPochhammerInf (-q) q =
      qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa only [neg_mul, ← sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  have heuler := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  calc (1 + q) * (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
          qPochhammerInf (-q ^ 2) (q ^ 2))
      = (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
          qPochhammerInf q (q ^ 2) := by rw [← hshift]; ring
    _ = qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) := by rw [← heo]
    _ = 1 := heuler

private lemma qPochhammer_sq_mul_neg_eq_shift {𝕜 : Type*} [NormedField 𝕜]
    {w : 𝕜} (hw : ‖w‖ < 1) (m : ℕ) :
    qPochhammer w (w ^ 2) (m + 1) * qPochhammer (-w) w m =
      qPochhammer (w ^ (m + 1)) w (m + 1) := by
  have hwm : qPochhammer w w m ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hw m
  refine mul_left_cancel₀ hwm ?_
  have h1 := QCalculus.qPochhammer_sq_sq w w m
  have h2 := QCalculus.qPochhammer_two_mul_add_one w w m
  have h3 := TauCeti.qPochhammer_add w w m (m + 1)
  have h4 := TauCeti.qPochhammer_succ_left w (w ^ 2) m
  rw [← sq] at h2
  rw [show m + (m + 1) = 2 * m + 1 by omega, ← pow_succ'] at h3
  rw [show w * w ^ 2 = w ^ 3 by ring] at h4
  calc qPochhammer w w m * (qPochhammer w (w ^ 2) (m + 1) * qPochhammer (-w) w m)
      = qPochhammer w (w ^ 2) (m + 1) * (qPochhammer w w m * qPochhammer (-w) w m) := by ring
    _ = ((1 - w) * qPochhammer (w * w ^ 2) (w ^ 2) m) * qPochhammer (w ^ 2) (w ^ 2) m := by
        rw [← h1, h4, show w ^ 3 = w * w ^ 2 by ring]
    _ = (1 - w) * qPochhammer (w ^ 2) (w ^ 2) m * qPochhammer (w * w ^ 2) (w ^ 2) m := by ring
    _ = qPochhammer w w (2 * m + 1) := by rw [← h2]
    _ = qPochhammer w w m * qPochhammer (w ^ (m + 1)) w (m + 1) := h3

private lemma qPochhammerInf_cube_div_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {w : 𝕜} (hw : ‖w‖ < 1) (m : ℕ) :
    qPochhammerInf (w ^ (m + 2)) w ^ 3 * qPochhammer w w (m + 1) ^ 3 =
      qPochhammerInf w w ^ 3 := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hw w (m + 1)
  rw [← pow_succ' w (m + 1)] at hfac
  rw [hfac]
  ring

private lemma summable_norm_linear_mul_sq_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(2 * (n : 𝕜) + 1) * q ^ (n ^ 2 + n)‖ := by
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hq)
  have hs0 : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((hs1.mul_left 2).add hs0)
  rw [norm_mul, norm_pow]
  have hnat : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (k : 𝕜) 1).trans (by simpa using add_le_add_right ih 1)
  have hcoeff : ‖(2 : 𝕜) * (n : 𝕜) + 1‖ ≤ 2 * (n : ℝ) + 1 := by
    calc ‖(2 : 𝕜) * (n : 𝕜) + 1‖
        ≤ ‖(2 : 𝕜) * (n : 𝕜)‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
      _ = ‖((2 : ℕ) : 𝕜)‖ * ‖(n : 𝕜)‖ + 1 := by norm_num [norm_mul]
      _ ≤ 2 * (n : ℝ) + 1 := by
          have h2 : ‖((2 : ℕ) : 𝕜)‖ ≤ 2 := by
            rw [Nat.cast_ofNat, show (2 : 𝕜) = 1 + 1 by norm_num]
            exact (norm_add_le (1 : 𝕜) 1).trans (by norm_num)
          gcongr
  have hpow : ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_left n (n ^ 2))
  calc ‖(2 : 𝕜) * (n : 𝕜) + 1‖ * ‖q‖ ^ (n ^ 2 + n)
      ≤ (2 * (n : ℝ) + 1) * ‖q‖ ^ n := mul_le_mul hcoeff hpow (by positivity) (by positivity)
    _ = 2 * ((n : ℝ) * ‖q‖ ^ n) + ‖q‖ ^ n := by ring

private lemma summable_norm_linear_mul_tri_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2)‖ := by
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hq)
  have hs0 : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs1.add hs0)
  rw [norm_mul, norm_pow]
  have hnat : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (k : 𝕜) 1).trans (by simpa using add_le_add_right ih 1)
  have hcoeff : ‖(n + 1 : 𝕜)‖ ≤ (n : ℝ) + 1 :=
    (norm_add_le (n : 𝕜) 1).trans (by simpa using add_le_add_right hnat 1)
  have hpow : ‖q‖ ^ ((n + 1) * (n + 2) / 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (lt_tri_succ n).le
  calc ‖(n + 1 : 𝕜)‖ * ‖q‖ ^ ((n + 1) * (n + 2) / 2)
      ≤ ((n : ℝ) + 1) * ‖q‖ ^ n := mul_le_mul hcoeff hpow (by positivity) (by positivity)
    _ = (n : ℝ) * ‖q‖ ^ n + ‖q‖ ^ n := by ring

private lemma summable_norm_linear_mul_tri {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) :=
  (summable_norm_linear_mul_tri_norm hq).of_norm

private lemma summable_norm_alt_linear_mul_tri {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) := by
  refine Summable.of_norm ((summable_norm_linear_mul_tri_norm hq).congr fun n ↦ ?_)
  simp only [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

private lemma summable_norm_alt_sq_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2 + n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_left n (n ^ 2))

private lemma summable_abs_A'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(A' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitionPairs_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hcard_univ : (Finset.univ : Finset (DistinctOverpartitionPair n)).card =
      (distinctOverpartitionPairs n).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have h0 : (A₀ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]; exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h1 : (A₁ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]; exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h0_nn : (0 : ℝ) ≤ A₀ n := Nat.cast_nonneg _
  have h1_nn : (0 : ℝ) ≤ A₁ n := Nat.cast_nonneg _
  rw [A'_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma summable_abs_A''_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(A'' n : ℝ)| * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_distinctOverpartitionPairs_mul_pow hr0 hr1)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have hcard_univ : (Finset.univ : Finset (DistinctOverpartitionPair n)).card =
      (distinctOverpartitionPairs n).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  have h2 : (A₂ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]; exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h3 : (A₃ n : ℝ) ≤ (distinctOverpartitionPairs n).card := by
    rw [← hcard_univ]; exact Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))
  have h2_nn : (0 : ℝ) ≤ A₂ n := Nat.cast_nonneg _
  have h3_nn : (0 : ℝ) ≤ A₃ n := Nat.cast_nonneg _
  rw [A''_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  exact ⟨by linarith, by linarith⟩

end PrivateHelpers

/-! ### Section 4: Proof of Theorem 2 -/

/-- Squared-argument intermediate identity in Section 4 (`main.tex` line 568): for any complete
characteristic-zero normed field `𝕜` with `‖q‖ < 1`,
`(q^2; q^2)_\infty^3 + 2 \mathcal{A}_1(q^2) = \sum_{n=0}^\infty (-1)^n q^{n^2 + n}`. -/
theorem thm_A'_tsum_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
        2 * ∑' n : ℕ, (A' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpos : ∀ n : ℕ, n ≠ 0 → n ^ 2 + n ≠ 0 := fun n hn ↦ by
      have := Nat.pos_of_ne_zero hn; positivity
    rw [zero_pow two_ne_zero, TauCeti.qPochhammerInf_zero_right, sub_zero, one_pow]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow (hpos n hn), mul_zero]
  · have hq2 := norm_sq_lt_one hq
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hqb_ne : ∀ k : ℕ, q ^ 2 * (q ^ 2) ^ k ≠ 1 := fun k h ↦ by
      have hlt : ‖q ^ 2 * (q ^ 2) ^ k‖ < 1 := by
        rw [norm_mul, norm_pow (q ^ 2) k]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq2.le)).trans_lt hq2
      rw [h, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hsears := QCalculus.phi32_sears_transform (a := (-1 : 𝕜)) (b := q) (c := -q)
      (d := q ^ 2) (e := q ^ 2) (q := q ^ 2) hq2 (by norm_num) hq0 (neg_ne_zero.mpr hq0) hq2_ne
      hq2_ne (by simpa only [show q ^ 2 * q ^ 2 / (-1 * q * -q) = q ^ 2 by field_simp [hq0]]
        using hq2)
      (by simpa only [show q ^ 2 / (-1 : 𝕜) = -q ^ 2 by ring, norm_neg] using hq2) hq
      hqb_ne hqb_ne
      (fun k ↦ by
        rw [show q ^ 2 * q ^ 2 / (-1 * q) = -q * q ^ 2 by field_simp [hq0],
          show -q * q ^ 2 * (q ^ 2) ^ k = (-q) * (q ^ 2) ^ (k + 1) * (q ^ 2) ^ (0 : ℕ) by
            rw [pow_succ', pow_zero, mul_one]; ring]
        exact norm_mul_pow_lt_one (by rw [norm_neg]; exact hq.le) hq2 k)
      (fun k ↦ by
        rw [show q ^ 2 * q ^ 2 / (q * -q) = -q ^ 2 by field_simp [hq0],
          show -q ^ 2 * (q ^ 2) ^ k = (-1 : 𝕜) * (q ^ 2) ^ (k + 1) * (q ^ 2) ^ (0 : ℕ) by
            rw [pow_succ', pow_zero, mul_one]; ring]
        exact norm_mul_pow_lt_one (by simp) hq2 k)
    have hp1 : q ^ 2 * q ^ 2 / (-1 * q * -q) = q ^ 2 := by field_simp [hq0]
    have hp2 : q ^ 2 * q ^ 2 / (-1 * q) = -q ^ 3 := by field_simp [hq0]
    have hp3 : q ^ 2 * q ^ 2 / (q * -q) = -q ^ 2 := by field_simp [hq0]
    have hp4 : q ^ 2 / q = q := by field_simp [hq0]
    rw [hp1, hp2, hp3, hp4] at hsears
    have hs_lhs : Summable fun k : ℕ ↦
        (qPochhammer (-1 : 𝕜) (q ^ 2) k * qPochhammer q (q ^ 2) k * qPochhammer (-q) (q ^ 2) k /
          (qPochhammer (q ^ 2) (q ^ 2) k *
            (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) k))) * (q ^ 2) ^ k :=
      summable_phi32_of_norm_lt_one (-1) q (-q) hq2 hq2 hqb_ne hqb_ne
    have hsplit : qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
          2 * ∑' n : ℕ, (A' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
        qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 * phi32 (-1) q (-q) (q ^ 2) (q ^ 2) (q ^ 2) (q ^ 2) := by
      rw [(tsum_A' hq2).2, QCalculus.phi32_eq_tsum, hs_lhs.tsum_eq_zero_add]
      simp only [qPochhammer_zero, mul_one, div_one, pow_zero]
      rw [mul_add, mul_one, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      have hqm1 : qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (m + 1)
      have hneg1 : qPochhammer (-1 : 𝕜) (q ^ 2) (m + 1) = 2 * qPochhammer (-q ^ 2) (q ^ 2) m := by
        rw [qPochhammer_succ_left, show (1 : 𝕜) - (-1) = 2 by ring, neg_one_mul]
      have hsq : qPochhammer q (q ^ 2) (m + 1) * qPochhammer (-q) (q ^ 2) (m + 1) =
          qPochhammer (q ^ 2) ((q ^ 2) ^ 2) (m + 1) :=
        (QCalculus.qPochhammer_sq_sq q (q ^ 2) (m + 1)).symm
      have hsh := qPochhammer_sq_mul_neg_eq_shift hq2 m
      have hinf := qPochhammerInf_cube_div_succ hq2 m
      rw [hneg1, mul_assoc (2 * qPochhammer (-q ^ 2) (q ^ 2) m), hsq,
        show 2 * qPochhammer (-q ^ 2) (q ^ 2) m * qPochhammer (q ^ 2) ((q ^ 2) ^ 2) (m + 1) =
          2 * (qPochhammer (q ^ 2) ((q ^ 2) ^ 2) (m + 1) * qPochhammer (-q ^ 2) (q ^ 2) m) by ring,
        hsh, ← hinf]
      field_simp [hqm1]
    have hq2_inf_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hodd := qPochhammerInf_odd_mul_neg_cube_mul_neg_sq hq
    have h1q : 1 + q ≠ 0 := left_ne_zero_of_mul_eq_one hodd
    have hpre_eq : qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 *
        (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
          qPochhammerInf (-q ^ 2) (q ^ 2) /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2))) = (1 + q)⁻¹ := by
      have hinv : qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
          qPochhammerInf (-q ^ 2) (q ^ 2) = (1 + q)⁻¹ := eq_inv_of_mul_eq_one_right hodd
      rw [hinv, show qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
          qPochhammerInf (q ^ 2) (q ^ 2) = qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 by ring]
      field_simp [hq2_inf_ne, h1q]
    have hneg_inf : qPochhammerInf (-q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg])
    rw [hsplit, hsears, ← mul_assoc, hpre_eq, QCalculus.phi32_eq_tsum, ← tsum_mul_left]
    refine (tsum_congr fun k ↦ ?_).trans (tsum_andrews_warnaar_neg_one hq)
    have hq2k : qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
    have hden : qPochhammer (-q) q (2 * k + 1) ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) (2 * k + 1) ▸ hneg_inf)
    have hdup := QCalculus.qPochhammer_two_mul_add_one (-q) q k
    rw [sub_neg_eq_add, show -q * q = -q ^ 2 by ring, show -q * q ^ 2 = -q ^ 3 by ring] at hdup
    have hden' : (1 + q) * qPochhammer (-q ^ 2) (q ^ 2) k * qPochhammer (-q ^ 3) (q ^ 2) k ≠ 0 :=
      hdup ▸ hden
    have hk1 : qPochhammer (-q ^ 2) (q ^ 2) k ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hden')
    have hk2 : qPochhammer (-q ^ 3) (q ^ 2) k ≠ 0 := right_ne_zero_of_mul hden'
    rw [hdup]
    field_simp [h1q, hq2k, hk1, hk2]

private theorem thm_A'_tsum_sq_charZero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (A' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
  have hsq := thm_A'_tsum_sq hq
  have hjac := tsum_jacobi_cube (norm_sq_lt_one hq)
  have hjac_rew :
      (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * (q ^ 2) ^ (n * (n + 1) / 2)) =
        ∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n ^ 2 + n) := by
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, two_mul_tri, show n * (n + 1) = n ^ 2 + n by ring]
  rw [hjac_rew] at hjac
  have hsum1 : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) := by
    refine Summable.of_norm ((summable_norm_alt_sq_pow hq).congr fun n ↦ ?_)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum2 : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n ^ 2 + n) := by
    refine Summable.of_norm ((summable_norm_linear_mul_sq_pow hq).congr fun n ↦ ?_)
    simp only [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hdiff : (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n)) -
      (∑' n : ℕ, (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n ^ 2 + n)) =
      2 * ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
    rw [← hsum1.tsum_sub hsum2]
    have hnat_sum : Summable fun n : ℕ ↦ (-1 : 𝕜) ^ (n + 1) * (n : 𝕜) * q ^ (n ^ 2 + n) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_norm_alt_linear_mul_tri (norm_sq_lt_one hq)).congr fun n ↦ ?_
      rw [← pow_mul, two_mul_tri, show (n + 1) * (n + 2) = (n + 1) ^ 2 + (n + 1) by ring,
        pow_succ (-1 : 𝕜) (n + 1)]
      push_cast; ring
    have hrew : (fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ (n ^ 2 + n) -
          (-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n ^ 2 + n)) =
        fun n : ℕ ↦ 2 * ((-1 : 𝕜) ^ (n + 1) * (n : 𝕜) * q ^ (n ^ 2 + n)) := funext fun n ↦ by
      rw [pow_succ (-1 : 𝕜) n]; ring
    rw [hrew, tsum_mul_left, hnat_sum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, two_mul_tri, show (n + 1) * (n + 2) = (n + 1) ^ 2 + (n + 1) by ring]
    push_cast; ring
  have h2eq : 2 * ∑' n : ℕ, (A' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
      2 * ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
    linear_combination hsq + hjac + hdiff
  exact mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0) h2eq

private def rhsA' (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, if n = (m + 1) * (m + 2) / 2 then (-1 : ℤ) ^ (m + 2) * (m + 1 : ℤ) else 0

private lemma rhsA'_eval (m : ℕ) :
    rhsA' ((m + 1) * (m + 2) / 2) = (-1 : ℤ) ^ (m + 2) * (m + 1 : ℤ) := by
  dsimp only [rhsA']
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    rw [ite_eq_right_iff]; intro heq
    exact (hjm (tri_succ_injective heq).symm).elim
  · intro hm; exact (hm (Finset.mem_range.mpr (lt_tri_succ m))).elim

private lemma rhsA'_eq_zero {n : ℕ} (hn : ∀ m : ℕ, n ≠ (m + 1) * (m + 2) / 2) :
    rhsA' n = 0 :=
  Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn m h).elim

private lemma summable_abs_rhsA'_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsA' n : ℝ)| * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  by_cases h : ∃ m : ℕ, n = (m + 1) * (m + 2) / 2
  · obtain ⟨m, rfl⟩ := h
    have hm_lt : m + 1 ≤ (m + 1) * (m + 2) / 2 := lt_tri_succ m
    rw [rhsA'_eval]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact_mod_cast hm_lt
  · push Not at h
    rw [rhsA'_eq_zero h, Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg n

/-- Closed-form integer coefficient evaluation of `A' n` deduced analytically from Theorem 2. -/
theorem A'_eq (n : ℕ) :
    A' n = ∑ m ∈ Finset.range n,
      if n = (m + 1) * (m + 2) / 2 then (-1 : ℤ) ^ (m + 2) * (m + 1 : ℤ) else 0 := by
  change A' n = rhsA' n
  refine int_eq_of_tsum_real_sq_pow_eq (fun _ ↦ summable_abs_A'_mul_pow)
    (fun _ ↦ summable_abs_rhsA'_mul_pow) (fun r hr0 hr1 ↦ ?_) n
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hsA : Summable fun k : ℕ ↦ (A' k : ℝ) * (r ^ 2) ^ k :=
    Summable.of_norm ((summable_abs_A'_mul_pow hr2_0 hr2_1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hr2_0])
  rw [hsA.tsum_eq_zero_add, A'_zero, Int.cast_zero, zero_mul, zero_add,
    thm_A'_tsum_sq_charZero hr_norm]
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * (m + 2) / 2
  have hbij := tri_succ_injective.tsum_eq (f := fun k : ℕ ↦ (rhsA' k : ℝ) * (r ^ 2) ^ k)
    fun k hk ↦ by_contra fun hnot ↦ hk (by
      dsimp only
      rw [rhsA'_eq_zero (fun m hm ↦ hnot ⟨m, hm.symm⟩), Int.cast_zero, zero_mul])
  change _ = ∑' k : ℕ, (rhsA' k : ℝ) * (r ^ 2) ^ k
  rw [← hbij]
  refine tsum_congr fun m ↦ ?_
  rw [rhsA'_eval]
  push_cast
  rfl

/-- Exact value of `A'` at triangular numbers `m * (m + 1) / 2`. -/
theorem A'_triangular (m : ℕ) :
    A' (m * (m + 1) / 2) = (-1 : ℤ) ^ (m + 1) * (m : ℤ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [A'_eq]
    exact rhsA'_eval k

/-- Vanishing of `A' n` outside triangular numbers. -/
theorem A'_eq_zero_of_forall_ne {n : ℕ} (hn : ∀ m : ℕ, n ≠ m * (m + 1) / 2) :
    A' n = 0 := by
  rw [A'_eq]
  exact rhsA'_eq_zero fun m ↦ hn (m + 1)

/-- Theorem 2: over any complete normed field `𝕜` with `‖q‖ < 1`,
`\sum_{n=1}^\infty A'(n) q^n = \sum_{n=1}^\infty (-1)^{n+1} n q^{n(n+1)/2}`. -/
theorem thm_A'_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (A' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) := by
  have hs := (tsum_A' hq).1
  have hs0 : Summable fun n : ℕ ↦ (A' n : 𝕜) * q ^ n := (summable_nat_add_iff 1).mp hs
  rw [← zero_add (∑' n : ℕ, (A' (n + 1) : 𝕜) * q ^ (n + 1)),
    ← (show (A' 0 : 𝕜) * q ^ 0 = 0 by simp), ← hs0.tsum_eq_zero_add]
  have hbij := tri_succ_injective.tsum_eq (f := fun n : ℕ ↦ (A' n : 𝕜) * q ^ n) fun n hn ↦ by
    by_contra hnot
    cases n with
    | zero => simp at hn
    | succ k =>
      have hne : ∀ m : ℕ, k + 1 ≠ m * (m + 1) / 2 := fun m ↦ by
        cases m with
        | zero => simp
        | succ r => exact fun h ↦ hnot ⟨r, h.symm⟩
      rw [Function.mem_support, A'_eq_zero_of_forall_ne hne, Int.cast_zero, zero_mul] at hn
      exact hn rfl
  rw [← hbij]
  refine tsum_congr fun m ↦ ?_
  have hval := A'_triangular (m + 1)
  rw [show A' ((m + 1) * (m + 2) / 2) = (-1 : ℤ) ^ (m + 2) * (m + 1 : ℤ) from hval]
  push_cast
  rfl

/-- Theorem 2 `q`-Pochhammer series form: over any complete normed field `𝕜`
with `‖q‖ < 1`,
`\sum_{n=1}^\infty q^n (q^{n+1}; q)_\infty^3 (q^n; q)_n =
\sum_{n=1}^\infty (-1)^{n+1} n q^{n(n+1)/2}`. -/
theorem thm_A'_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) * qPochhammerInf (q ^ (n + 2)) q ^ 3 *
        qPochhammer (q ^ (n + 1)) q (n + 1)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ (n + 2) * (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) :=
  (tsum_A' hq).2.symm.trans (thm_A'_tsum hq)

/-! ### Section 5: Proof of Theorem 3 and Equation `(5.2)` Erratum -/

/-- Squared-argument intermediate identity in Section 5 (`main.tex` line 621): for any complete
characteristic-zero normed field `𝕜` with `‖q‖ < 1`,
`\psi(q^2) + 2 \mathcal{A}_2(q^2) = \sum_{n=0}^\infty (2n + 1) q^{n(n+1)}`. -/
theorem thm_A''_tsum_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    gaussPsi (q ^ 2) + 2 * ∑' n : ℕ, (A'' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
      ∑' n : ℕ, (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpos : ∀ n : ℕ, n ≠ 0 → n * (n + 1) ≠ 0 :=
      fun n hn ↦ mul_ne_zero hn (Nat.succ_ne_zero n)
    rw [zero_pow two_ne_zero, gaussPsi_def, neg_zero, TauCeti.qPochhammerInf_zero_right, sub_zero,
      one_pow, one_mul]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow (hpos n hn), mul_zero]
  · have hq2 := norm_sq_lt_one hq
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hneg_q2_ne : ∀ k : ℕ, -q ^ 2 * (q ^ 2) ^ k ≠ 1 := fun k ↦ by
      rw [show -q ^ 2 * (q ^ 2) ^ k = (-1 : 𝕜) * (q ^ 2) ^ (k + 1) * (q ^ 2) ^ (0 : ℕ) by
        rw [pow_succ', pow_zero, mul_one]; ring]
      exact norm_mul_pow_lt_one (by simp) hq2 k
    have hneg_q3_ne : ∀ k : ℕ, -q ^ 3 * (q ^ 2) ^ k ≠ 1 := fun k ↦ by
      rw [show -q ^ 3 * (q ^ 2) ^ k = (-q) * (q ^ 2) ^ (k + 1) * (q ^ 2) ^ (0 : ℕ) by
        rw [pow_succ', pow_zero, mul_one]; ring]
      exact norm_mul_pow_lt_one (by rw [norm_neg]; exact hq.le) hq2 k
    have he_inf : qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by rwa [norm_neg])
    have hhall := QCalculus.phi32_hall_transform (a := -q) (b := (-1 : 𝕜)) (c := q)
      (d := -q ^ 2) (e := -q ^ 2) (q := q ^ 2) hq2 (neg_ne_zero.mpr hq0) (by norm_num) hq0
      (neg_ne_zero.mpr hq2_ne)
      (by simpa only [show -q ^ 2 * -q ^ 2 / (-q * -1 * q) = q ^ 2 by field_simp [hq0]]
        using hq2)
      (by simpa only [show -q ^ 2 / -q = q by field_simp [hq0]] using hq)
      hneg_q2_ne he_inf
      (fun k ↦ by
        rw [show -q ^ 2 * -q ^ 2 / (-1 * q) = -q ^ 3 by field_simp [hq0]]
        exact hneg_q3_ne k)
    have hp1 : -q ^ 2 * -q ^ 2 / (-q * -1 * q) = q ^ 2 := by field_simp [hq0]
    have hp2 : -q ^ 2 / -q = q := by field_simp [hq0]
    have hp3 : -q ^ 2 * -q ^ 2 / (-1 * q) = -q ^ 3 := by field_simp [hq0]
    have hp4 : -q ^ 2 / -1 = q ^ 2 := by ring
    have hp5 : -q ^ 2 / q = -q := by field_simp [hq0]
    rw [hp1, hp2, hp3, hp4, hp5] at hhall
    have hs_lhs : Summable fun k : ℕ ↦
        (qPochhammer (-q) (q ^ 2) k * qPochhammer (-1 : 𝕜) (q ^ 2) k * qPochhammer q (q ^ 2) k /
          (qPochhammer (q ^ 2) (q ^ 2) k *
            (qPochhammer (-q ^ 2) (q ^ 2) k * qPochhammer (-q ^ 2) (q ^ 2) k))) *
          (q ^ 2) ^ k :=
      summable_phi32_of_norm_lt_one (-q) (-1) q hq2 hq2 hneg_q2_ne hneg_q2_ne
    have hsplit : gaussPsi (q ^ 2) + 2 * ∑' n : ℕ, (A'' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
        gaussPsi (q ^ 2) * phi32 (-q) (-1) q (-q ^ 2) (-q ^ 2) (q ^ 2) (q ^ 2) := by
      rw [(tsum_A'' hq2).2, QCalculus.phi32_eq_tsum, hs_lhs.tsum_eq_zero_add]
      simp only [qPochhammer_zero, mul_one, div_one, pow_zero]
      rw [mul_add, mul_one, ← tsum_mul_left, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m ↦ ?_
      have hqm1 : qPochhammer (q ^ 2) (q ^ 2) (m + 1) ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 (m + 1)
      have hnqm1 : qPochhammer (-q ^ 2) (q ^ 2) (m + 1) ≠ 0 :=
        left_ne_zero_of_mul
          (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q ^ 2) (m + 1) ▸ he_inf)
      have hneg1 : qPochhammer (-1 : 𝕜) (q ^ 2) (m + 1) = 2 * qPochhammer (-q ^ 2) (q ^ 2) m := by
        rw [qPochhammer_succ_left, show (1 : 𝕜) - (-1) = 2 by ring, neg_one_mul]
      have hsq : qPochhammer (-q) (q ^ 2) (m + 1) * qPochhammer q (q ^ 2) (m + 1) =
          qPochhammer (q ^ 2) ((q ^ 2) ^ 2) (m + 1) := by
        rw [mul_comm, ← QCalculus.qPochhammer_sq_sq q (q ^ 2) (m + 1)]
      have hsh := qPochhammer_sq_mul_neg_eq_shift hq2 m
      have hfac1 : qPochhammerInf (-q ^ 2) (q ^ 2) =
          qPochhammer (-q ^ 2) (q ^ 2) (m + 1) * qPochhammerInf (-(q ^ 2) ^ (m + 2)) (q ^ 2) := by
        have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q ^ 2) (m + 1)
        rwa [show (-q ^ 2) * (q ^ 2) ^ (m + 1) = -(q ^ 2) ^ (m + 2) by ring] at h
      have hfac2 : qPochhammerInf (q ^ 2) (q ^ 2) =
          qPochhammer (q ^ 2) (q ^ 2) (m + 1) * qPochhammerInf ((q ^ 2) ^ (m + 2)) (q ^ 2) := by
        have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (m + 1)
        rwa [show (q ^ 2) * (q ^ 2) ^ (m + 1) = (q ^ 2) ^ (m + 2) by ring] at h
      rw [gaussPsi_def, hfac1, hfac2, hneg1,
        show qPochhammer (-q) (q ^ 2) (m + 1) * (2 * qPochhammer (-q ^ 2) (q ^ 2) m) *
            qPochhammer q (q ^ 2) (m + 1) =
          2 * (qPochhammer (-q) (q ^ 2) (m + 1) * qPochhammer q (q ^ 2) (m + 1) *
            qPochhammer (-q ^ 2) (q ^ 2) m) by ring,
        hsq, hsh]
      field_simp [hqm1, hnqm1]
    have hq2_inf_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hodd := qPochhammerInf_odd_mul_neg_cube_mul_neg_sq hq
    have h1q : 1 + q ≠ 0 := left_ne_zero_of_mul_eq_one hodd
    have hpre_eq : gaussPsi (q ^ 2) *
        (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) /
          (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2))) = (1 + q)⁻¹ := by
      have hinv : qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
          qPochhammerInf (-q ^ 2) (q ^ 2) = (1 + q)⁻¹ := eq_inv_of_mul_eq_one_right hodd
      rw [gaussPsi_def]
      calc (qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) *
            (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) /
              (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)))
          = qPochhammerInf q (q ^ 2) * qPochhammerInf (-q ^ 3) (q ^ 2) *
              qPochhammerInf (-q ^ 2) (q ^ 2) := by field_simp [he_inf, hq2_inf_ne]
        _ = (1 + q)⁻¹ := hinv
    have hneg_inf : qPochhammerInf (-q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg])
    rw [hsplit, hhall, ← mul_assoc, hpre_eq, QCalculus.phi32_eq_tsum, ← tsum_mul_left]
    refine (tsum_congr fun k ↦ ?_).trans (tsum_andrews_warnaar_one hq)
    have hq2k : qPochhammer (q ^ 2) (q ^ 2) k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 k
    have hden : qPochhammer (-q) q (2 * k + 1) ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) (2 * k + 1) ▸ hneg_inf)
    have hdup := QCalculus.qPochhammer_two_mul_add_one (-q) q k
    rw [sub_neg_eq_add, show -q * q = -q ^ 2 by ring, show -q * q ^ 2 = -q ^ 3 by ring] at hdup
    have hden' : (1 + q) * qPochhammer (-q ^ 2) (q ^ 2) k * qPochhammer (-q ^ 3) (q ^ 2) k ≠ 0 :=
      hdup ▸ hden
    have hk1 : qPochhammer (-q ^ 2) (q ^ 2) k ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hden')
    have hk2 : qPochhammer (-q ^ 3) (q ^ 2) k ≠ 0 := right_ne_zero_of_mul hden'
    rw [hdup]
    field_simp [h1q, hq2k, hk1, hk2]

private theorem thm_A''_tsum_sq_charZero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (A'' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1)) =
      ∑' n : ℕ, (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
  have hsq := thm_A''_tsum_sq hq
  have hpsi := gaussPsi_eq_tsum (norm_sq_lt_one hq)
  have hpsi_rew : (∑' n : ℕ, (q ^ 2) ^ (n * (n + 1) / 2)) = ∑' n : ℕ, q ^ (n * (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, two_mul_tri]
  rw [hpsi_rew] at hpsi
  have hsum1 : Summable fun n : ℕ ↦ (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1)) := by
    refine Summable.of_norm ((summable_norm_linear_mul_sq_pow hq).congr fun n ↦ ?_)
    rw [show n ^ 2 + n = n * (n + 1) by ring]
  have hsum2 : Summable fun n : ℕ ↦ q ^ (n * (n + 1)) := by
    refine Summable.of_norm ((summable_norm_alt_sq_pow hq).congr fun n ↦ ?_)
    rw [show n ^ 2 + n = n * (n + 1) by ring]
  have hdiff : (∑' n : ℕ, (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1))) -
      (∑' n : ℕ, q ^ (n * (n + 1))) =
      2 * ∑' n : ℕ, (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
    rw [← hsum1.tsum_sub hsum2]
    have hnat_sum : Summable fun n : ℕ ↦ (n : 𝕜) * q ^ (n * (n + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_norm_linear_mul_tri (norm_sq_lt_one hq)).congr fun n ↦ ?_
      rw [← pow_mul, two_mul_tri]
      push_cast; rfl
    have hrew : (fun n : ℕ ↦ (2 * (n : 𝕜) + 1) * q ^ (n * (n + 1)) - q ^ (n * (n + 1))) =
        fun n : ℕ ↦ 2 * ((n : 𝕜) * q ^ (n * (n + 1))) := funext fun n ↦ by ring
    rw [hrew, tsum_mul_left, hnat_sum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [← pow_mul, two_mul_tri]
    push_cast; rfl
  have h2eq : 2 * ∑' n : ℕ, (A'' (n + 1) : 𝕜) * (q ^ 2) ^ (n + 1) =
      2 * ∑' n : ℕ, (n + 1 : 𝕜) * (q ^ 2) ^ ((n + 1) * (n + 2) / 2) := by
    linear_combination hsq - hpsi + hdiff
  exact mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0) h2eq

private def rhsA'' (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, if n = (m + 1) * (m + 2) / 2 then (m + 1 : ℤ) else 0

private lemma rhsA''_eval (m : ℕ) :
    rhsA'' ((m + 1) * (m + 2) / 2) = (m + 1 : ℤ) := by
  dsimp only [rhsA'']
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm
    rw [ite_eq_right_iff]; intro heq
    exact (hjm (tri_succ_injective heq).symm).elim
  · intro hm; exact (hm (Finset.mem_range.mpr (lt_tri_succ m))).elim

private lemma rhsA''_eq_zero {n : ℕ} (hn : ∀ m : ℕ, n ≠ (m + 1) * (m + 2) / 2) :
    rhsA'' n = 0 :=
  Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn m h).elim

private lemma summable_abs_rhsA''_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ |(rhsA'' n : ℝ)| * r ^ n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  by_cases h : ∃ m : ℕ, n = (m + 1) * (m + 2) / 2
  · obtain ⟨m, rfl⟩ := h
    have hm_lt : m + 1 ≤ (m + 1) * (m + 2) / 2 := lt_tri_succ m
    rw [rhsA''_eval]
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact_mod_cast hm_lt
  · push Not at h
    rw [rhsA''_eq_zero h, Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg n

/-- Closed-form integer coefficient evaluation of `A'' n` deduced analytically from Theorem 3. -/
theorem A''_eq (n : ℕ) :
    A'' n = ∑ m ∈ Finset.range n,
      if n = (m + 1) * (m + 2) / 2 then (m + 1 : ℤ) else 0 := by
  change A'' n = rhsA'' n
  refine int_eq_of_tsum_real_sq_pow_eq (fun _ ↦ summable_abs_A''_mul_pow)
    (fun _ ↦ summable_abs_rhsA''_mul_pow) (fun r hr0 hr1 ↦ ?_) n
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hsA : Summable fun k : ℕ ↦ (A'' k : ℝ) * (r ^ 2) ^ k :=
    Summable.of_norm ((summable_abs_A''_mul_pow hr2_0 hr2_1).congr fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hr2_0])
  rw [hsA.tsum_eq_zero_add, A''_zero, Int.cast_zero, zero_mul, zero_add,
    thm_A''_tsum_sq_charZero hr_norm]
  have hbij := tri_succ_injective.tsum_eq (f := fun k : ℕ ↦ (rhsA'' k : ℝ) * (r ^ 2) ^ k)
    fun k hk ↦ by_contra fun hnot ↦ hk (by
      dsimp only
      rw [rhsA''_eq_zero (fun m hm ↦ hnot ⟨m, hm.symm⟩), Int.cast_zero, zero_mul])
  change _ = ∑' k : ℕ, (rhsA'' k : ℝ) * (r ^ 2) ^ k
  rw [← hbij]
  refine tsum_congr fun m ↦ ?_
  rw [rhsA''_eval]
  push_cast
  rfl

/-- Exact value of `A''` at triangular numbers `m * (m + 1) / 2`. -/
theorem A''_triangular (m : ℕ) : A'' (m * (m + 1) / 2) = (m : ℤ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [A''_eq]
    exact rhsA''_eval k

/-- Vanishing of `A'' n` outside triangular numbers. -/
theorem A''_eq_zero_of_forall_ne {n : ℕ} (hn : ∀ m : ℕ, n ≠ m * (m + 1) / 2) :
    A'' n = 0 := by
  rw [A''_eq]
  exact rhsA''_eq_zero fun m ↦ hn (m + 1)

/-- Theorem 3: over any complete normed field `𝕜` with `‖q‖ < 1`,
`\sum_{n=1}^\infty A''(n) q^n = \sum_{n=1}^\infty n q^{n(n+1)/2}`. -/
theorem thm_A''_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (A'' (n + 1) : 𝕜) * q ^ (n + 1)) =
      ∑' n : ℕ, (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) := by
  have hs := (tsum_A'' hq).1
  have hs0 : Summable fun n : ℕ ↦ (A'' n : 𝕜) * q ^ n := (summable_nat_add_iff 1).mp hs
  rw [← zero_add (∑' n : ℕ, (A'' (n + 1) : 𝕜) * q ^ (n + 1)),
    ← (show (A'' 0 : 𝕜) * q ^ 0 = 0 by simp), ← hs0.tsum_eq_zero_add]
  have hbij := tri_succ_injective.tsum_eq (f := fun n : ℕ ↦ (A'' n : 𝕜) * q ^ n) fun n hn ↦ by
    by_contra hnot
    cases n with
    | zero => simp at hn
    | succ k =>
      have hne : ∀ m : ℕ, k + 1 ≠ m * (m + 1) / 2 := fun m ↦ by
        cases m with
        | zero => simp
        | succ r => exact fun h ↦ hnot ⟨r, h.symm⟩
      rw [Function.mem_support, A''_eq_zero_of_forall_ne hne, Int.cast_zero, zero_mul] at hn
      exact hn rfl
  rw [← hbij]
  refine tsum_congr fun m ↦ ?_
  have hval := A''_triangular (m + 1)
  rw [show A'' ((m + 1) * (m + 2) / 2) = (m + 1 : ℤ) from hval]
  push_cast
  rfl

/-- Theorem 3 `q`-Pochhammer series form: over any complete normed field `𝕜`
with `‖q‖ < 1`,
`\sum_{n=1}^\infty q^n (-q^{n+1}; q)_\infty^2 (q^{n+1}; q)_\infty (q^n; q)_n =
\sum_{n=1}^\infty n q^{n(n+1)/2}`. -/
theorem thm_A''_qPochhammer_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n + 1) * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
        qPochhammerInf (q ^ (n + 2)) q * qPochhammer (q ^ (n + 1)) q (n + 1)) =
      ∑' n : ℕ, (n + 1 : 𝕜) * q ^ ((n + 1) * (n + 2) / 2) :=
  (tsum_A'' hq).2.symm.trans (thm_A''_tsum hq)

private lemma qPochhammer_real_pos_of_le {a q : ℝ} (ha : a ≤ 1 / 4) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (k : ℕ) : 0 < qPochhammer a q k := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hqj : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hpow0 : 0 ≤ q ^ j := pow_nonneg hq0 j
  nlinarith

private lemma qPochhammer_real_mono_left {a b q : ℝ} (ha : a ≤ 1 / 4) (hab : b ≤ a)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    qPochhammer a q k ≤ qPochhammer b q k := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hqj : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hpow0 : 0 ≤ q ^ k := pow_nonneg hq0 k
    have h0 : 0 ≤ ∏ i ∈ Finset.range k, (1 - b * q ^ i) :=
      Finset.prod_nonneg fun i _ ↦ by
        have hi1 : q ^ i ≤ 1 := pow_le_one₀ hq0 hq1.le
        have hi0 : 0 ≤ q ^ i := pow_nonneg hq0 i
        nlinarith
    exact mul_le_mul ih (by nlinarith) (by nlinarith) h0

/-- Concrete real witness at `(a, b, c, d, e, q) = (-2, 1 / 4, -2, -1 / 2, -1 / 2, 1 / 4)`
verifying all hypotheses of Hall's transformation `(III.9)` and proving that the literal
Equation `(5.2)` right-hand side (with `b / c` in place of `d / c`) is strictly greater than,
and hence unequal to, the left-hand side. -/
theorem thm_GR2_literal_erratum_witness :
    let a : ℝ := -2
    let b : ℝ := 1 / 4
    let c : ℝ := -2
    let d : ℝ := -1 / 2
    let e : ℝ := -1 / 2
    let q : ℝ := 1 / 4
    let pre : ℝ :=
      qPochhammerInf (e / a) q * qPochhammerInf (d * e / (b * c)) q /
        (qPochhammerInf e q * qPochhammerInf (d * e / (a * b * c)) q)
    (‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      ‖d * e / (a * b * c)‖ < 1 ∧ ‖e / a‖ < 1 ∧
      (∀ k : ℕ, d * q ^ k ≠ 1) ∧ qPochhammerInf e q ≠ 0 ∧
      (∀ k : ℕ, d * e / (b * c) * q ^ k ≠ 1)) ∧
    phi32 a b c d e q (d * e / (a * b * c)) =
      pre * phi32 a (d / b) (d / c) d (d * e / (b * c)) q (e / a) ∧
    phi32 a b c d e q (d * e / (a * b * c)) <
      pre * phi32 a (d / b) (b / c) d (d * e / (b * c)) q (e / a) ∧
    phi32 a b c d e q (d * e / (a * b * c)) ≠
      pre * phi32 a (d / b) (b / c) d (d * e / (b * c)) q (e / a) := by
  dsimp only
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hneg_ne : ∀ k : ℕ, (-1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≠ 1 := fun k hk ↦ by
    have hle : (-1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (by norm_num) k)
    linarith
  have he_inf : qPochhammerInf (-1 / 2 : ℝ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq hneg_ne
  have hq_inf : qPochhammerInf (1 / 4 : ℝ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hdebc_ne : ∀ k : ℕ, (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) * (1 / 4 : ℝ) ^ k ≠ 1 := by
    intro k
    simpa only [show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num] using hneg_ne k
  have hhall := QCalculus.phi32_hall_transform (a := (-2 : ℝ)) (b := 1 / 4) (c := -2)
    (d := -1 / 2) (e := -1 / 2) (q := 1 / 4)
    hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hneg_ne he_inf hdebc_ne
  have hpre :
      qPochhammerInf ((-1 / 2 : ℝ) / -2) (1 / 4) *
          qPochhammerInf ((-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2)) (1 / 4) /
        (qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
          qPochhammerInf ((-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4) * -2)) (1 / 4)) = 1 := by
    rw [show (-1 / 2 : ℝ) / -2 = 1 / 4 by norm_num,
      show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num,
      show (-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4) * -2) = 1 / 4 by norm_num,
      mul_comm (qPochhammerInf (1 / 4 : ℝ) (1 / 4))]
    exact div_self (mul_ne_zero he_inf hq_inf)
  let f : ℕ → ℝ := fun k ↦
    (qPochhammer (-2 : ℝ) (1 / 4) k * qPochhammer (-1 / 2 / (1 / 4)) (1 / 4) k *
      qPochhammer (-1 / 2 / -2) (1 / 4) k /
        (qPochhammer (1 / 4) (1 / 4) k *
          (qPochhammer (-1 / 2) (1 / 4) k *
            qPochhammer (-1 / 2 * (-1 / 2) / (1 / 4 * -2)) (1 / 4) k))) *
      (-1 / 2 / -2) ^ k
  let g : ℕ → ℝ := fun k ↦
    (qPochhammer (-2 : ℝ) (1 / 4) k * qPochhammer (-1 / 2 / (1 / 4)) (1 / 4) k *
      qPochhammer (1 / 4 / -2) (1 / 4) k /
        (qPochhammer (1 / 4) (1 / 4) k *
          (qPochhammer (-1 / 2) (1 / 4) k *
            qPochhammer (-1 / 2 * (-1 / 2) / (1 / 4 * -2)) (1 / 4) k))) *
      (-1 / 2 / -2) ^ k
  have hf_sum : Summable f := by
    have hs := summable_phi32_of_norm_lt_one (-2 : ℝ) (-2) (1 / 4) hq hq hneg_ne hneg_ne
    refine hs.congr fun k ↦ ?_
    dsimp only [f]
    rw [show (-1 / 2 : ℝ) / (1 / 4) = -2 by norm_num,
      show (-1 / 2 : ℝ) / -2 = 1 / 4 by norm_num,
      show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num]
  have hg_sum : Summable g := by
    have hs := summable_phi32_of_norm_lt_one (-2 : ℝ) (-2) (-1 / 8) hq hq hneg_ne hneg_ne
    refine hs.congr fun k ↦ ?_
    dsimp only [g]
    rw [show (-1 / 2 : ℝ) / (1 / 4) = -2 by norm_num,
      show (1 / 4 : ℝ) / -2 = -1 / 8 by norm_num,
      show (-1 / 2 : ℝ) / -2 = 1 / 4 by norm_num,
      show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num]
  have hle : ∀ k : ℕ, 0 ≤ g k - f k := fun k ↦ by
    dsimp only [f, g]
    rw [show (-1 / 2 : ℝ) / (1 / 4) = -2 by norm_num,
      show (-1 / 2 : ℝ) / -2 = 1 / 4 by norm_num,
      show (1 / 4 : ℝ) / -2 = -1 / 8 by norm_num,
      show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num,
      sub_nonneg]
    have hnum_pos : 0 < qPochhammer (-2 : ℝ) (1 / 4) k * qPochhammer (-2 : ℝ) (1 / 4) k :=
      mul_pos (qPochhammer_real_pos_of_le (by norm_num) (by norm_num) (by norm_num) k)
        (qPochhammer_real_pos_of_le (by norm_num) (by norm_num) (by norm_num) k)
    have hden_pos : 0 < qPochhammer (1 / 4 : ℝ) (1 / 4) k *
        (qPochhammer (-1 / 2 : ℝ) (1 / 4) k * qPochhammer (-1 / 2 : ℝ) (1 / 4) k) :=
      mul_pos (qPochhammer_real_pos_of_le (by norm_num) (by norm_num) (by norm_num) k)
        (mul_pos (qPochhammer_real_pos_of_le (by norm_num) (by norm_num) (by norm_num) k)
          (qPochhammer_real_pos_of_le (by norm_num) (by norm_num) (by norm_num) k))
    have hpow_pos : 0 < (1 / 4 : ℝ) ^ k := pow_pos (by norm_num) k
    have hmono : qPochhammer (1 / 4 : ℝ) (1 / 4) k ≤ qPochhammer (-1 / 8 : ℝ) (1 / 4) k :=
      qPochhammer_real_mono_left (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hnum_pos.le) hden_pos.le)
      hpow_pos.le
  have h1 : 0 < g 1 - f 1 := by
    dsimp only [f, g]
    norm_num [qPochhammer_one]
  have hdiff_le := (hg_sum.sub hf_sum).sum_le_tsum ({1} : Finset ℕ) (fun k _ ↦ hle k)
  rw [Finset.sum_singleton, hg_sum.tsum_sub hf_sum] at hdiff_le
  have hphi_lt :
      phi32 (-2 : ℝ) (-1 / 2 / (1 / 4)) (-1 / 2 / -2) (-1 / 2) (-1 / 2 * (-1 / 2) / (1 / 4 * -2))
          (1 / 4) (-1 / 2 / -2) <
        phi32 (-2 : ℝ) (-1 / 2 / (1 / 4)) (1 / 4 / -2) (-1 / 2)
          (-1 / 2 * (-1 / 2) / (1 / 4 * -2)) (1 / 4) (-1 / 2 / -2) := by
    rw [QCalculus.phi32_eq_tsum, QCalculus.phi32_eq_tsum]
    change ∑' k : ℕ, f k < ∑' k : ℕ, g k
    linarith
  have hlt :
      phi32 (-2 : ℝ) (1 / 4) (-2) (-1 / 2) (-1 / 2) (1 / 4)
          ((-1 / 2 * (-1 / 2)) / (-2 * (1 / 4) * -2)) <
        (qPochhammerInf ((-1 / 2 : ℝ) / -2) (1 / 4) *
            qPochhammerInf ((-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2)) (1 / 4) /
          (qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
            qPochhammerInf ((-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4) * -2)) (1 / 4))) *
          phi32 (-2 : ℝ) (-1 / 2 / (1 / 4)) (1 / 4 / -2) (-1 / 2)
            (-1 / 2 * (-1 / 2) / (1 / 4 * -2)) (1 / 4) (-1 / 2 / -2) := by
    rw [hhall, hpre, one_mul, one_mul]
    exact hphi_lt
  exact ⟨⟨hq, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hneg_ne, he_inf, hdebc_ne⟩, hhall, hlt, ne_of_lt hlt⟩

end Papers.arxiv_2412_11508
