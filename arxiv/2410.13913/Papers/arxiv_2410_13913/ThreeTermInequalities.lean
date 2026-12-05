/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.SymmetricSlice

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Term Newton-Maclaurin Inequalities

Four-variable sum-of-squares identity, log-concavity, equality characterization, Maclaurin
power-mean chains, and cross-product monotonicity for the three-term symmetric mean operator
$S_k(x) = E_k(x) + (\alpha + \beta) E_{k-1}(x) + \alpha\beta E_{k-2}(x)$ from Shuqi Hu, Changyu
Ren, and Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of elementary
symmetric functions* (`arXiv:2410.13913`), proved under standard Lean axioms.

## Main declarations

* **Four-variable sum-of-squares identity & log-concavity**:
  `Papers.arxiv_2410_13913.threeTermMean_four_identity`,
  `Papers.arxiv_2410_13913.threeTermMean_four_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_four_mul_eq_sq_iff`.
* **General $n$-variable log-concavity, equality characterization & Maclaurin chain**:
  `Papers.arxiv_2410_13913.threeTermMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_ratio_counterexample`,
  `Papers.arxiv_2410_13913.threeTermMean_remark_equal_params_ratio`,
  `Papers.arxiv_2410_13913.threeTermMean_two_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_rpow_le`.
* **Cross-product comparison & non-vacuity**:
  `Papers.arxiv_2410_13913.threeTermMean_mul_ge_of_nonneg`,
  `Papers.arxiv_2410_13913.threeTermMean_cor4_endpoint_sign_counterexample`,
  `Papers.arxiv_2410_13913.threeTermMean_joint_nonvacuity`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* Lemma 2.1 (`\label{lem2.1}`, `\eqref{e2.1}`, `\eqref{equa}`, Section 2, `lines 364–402`):
  `Papers.arxiv_2410_13913.threeTermMean_four_identity`,
  `Papers.arxiv_2410_13913.threeTermMean_four_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_four_mul_eq_sq_iff`.
* Theorem 1 (`\label{th1}`, `\eqref{e1.3}`, `\eqref{e1.4}`, `\eqref{e2.5}`, `\eqref{e1.5}`,
  Section 1 `lines 225–248`, Section 2 `lines 435–596`):
  `Papers.arxiv_2410_13913.threeTermMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_ratio_counterexample`,
  `Papers.arxiv_2410_13913.threeTermMean_two_mul_le_sq`,
  `Papers.arxiv_2410_13913.threeTermMean_rpow_le`.
* Remark 2 (`\label{r2}`, Section 1, `lines 252–256`):
  `Papers.arxiv_2410_13913.threeTermMean_remark_equal_params_ratio`.
* Corollary 4 (`\label{cor4}`, Section 1, `lines 281–290`):
  `Papers.arxiv_2410_13913.threeTermMean_mul_ge_of_nonneg`,
  `Papers.arxiv_2410_13913.threeTermMean_cor4_endpoint_sign_counterexample`.

## Formalization Notes

* **Equality ratio condition in Theorem 1 (`\label{th1}`, `\eqref{e1.4}`) and Lemma 2.1**: In
  `main.tex` (`lines 234–236`,
  `371–373`), the non-constant, nonzero equality case is written as
  $S_k(x)/S_{k-1}(x) = S_{k+1}(x)/S_k(x) = -\alpha = -\beta$. When $\alpha \neq \beta$ and
  $n - 1$ coordinates equal $-\alpha$ (or $-\beta$), equality holds with nonzero sides and
  common ratio $-\alpha$ (or $-\beta$) without $\alpha = \beta$
  (`Papers.arxiv_2410_13913.threeTermMean_eq_ratio_counterexample`). The sharp condition is the
  disjunction of common ratio $-\alpha$ or common ratio $-\beta$
  (`Papers.arxiv_2410_13913.threeTermMean_four_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.threeTermMean_mul_eq_sq_iff`).
* **Endpoint sign condition in Corollary 4**: In
  `main.tex` (`lines 281–290`), assuming $S_q(x) \ge 0$ only for
  $q = l, \dots, k - 1$ allows $S_{l-1}(x) < 0$ and $S_k(x) < 0$ when $k \ge l + 2$, reversing
  the cross-product inequality
  (`Papers.arxiv_2410_13913.threeTermMean_cor4_endpoint_sign_counterexample`). Adding
  $k = l + 1 \lor S_{l-1}(x) \ge 0 \lor S_k(x) \ge 0$ restores validity
  (`Papers.arxiv_2410_13913.threeTermMean_mul_ge_of_nonneg`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_13913

/-! ### 1. Low-dimensional expansions and the four-variable quartic identity -/

private lemma elemSymm_fin3 (t : Fin 3 → ℝ) :
    elemSymm 1 t = t 0 + t 1 + t 2 ∧
    elemSymm 2 t = t 0 * t 1 + t 0 * t 2 + t 1 * t 2 ∧
    elemSymm 3 t = t 0 * t 1 * t 2 := by
  refine ⟨by rw [elemSymm_one, Fin.sum_univ_three], ?_, by rw [elemSymm_self, Fin.prod_univ_three]⟩
  have h := elemSymm_succ_succAbove (n := 2) 1 t 0
  simp only [Fin.succAbove_zero, elemSymm_one, Fin.sum_univ_two, Function.comp_def,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
  have h2 : elemSymm 2 (fun i : Fin 2 ↦ t i.succ) = t 1 * t 2 := by
    rw [elemSymm_self, Fin.prod_univ_two]; rfl
  rw [h, h2]; ring

private lemma elemSymm_fin4 (z : Fin 4 → ℝ) :
    elemSymm 1 z = z 0 + z 1 + z 2 + z 3 ∧
    elemSymm 2 z = z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 ∧
    elemSymm 3 z = z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 ∧
    elemSymm 4 z = z 0 * z 1 * z 2 * z 3 := by
  have ht2 : elemSymm 2 (fun i : Fin 2 ↦ z i.succ.succ) = z 2 * z 3 := by
    rw [elemSymm_self, Fin.prod_univ_two]; rfl
  have ht1 : elemSymm 1 (fun i : Fin 2 ↦ z i.succ.succ) = z 2 + z 3 := by
    rw [elemSymm_one, Fin.sum_univ_two]; rfl
  refine ⟨by rw [elemSymm_one, Fin.sum_univ_four], ?_, ?_,
    by rw [elemSymm_self, Fin.prod_univ_four]⟩
  · have h := elemSymm_pair_tail (n := 2) (k := 2) le_rfl z
    simp only [Nat.sub_self, elemSymm_zero, mul_one] at h; rw [h, ht2, ht1]; ring
  · have h := elemSymm_pair_tail (n := 2) (k := 3) (by omega) z
    simp only [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
      elemSymm_of_gt (by omega : 2 < 3), zero_add] at h
    rw [h, ht2, ht1]; ring

private lemma elemSymmMean_fin4 (z : Fin 4 → ℝ) :
    elemSymmMean 1 z = (z 0 + z 1 + z 2 + z 3) / 4 ∧
    elemSymmMean 2 z = (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) / 6 ∧
    elemSymmMean 3 z = (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) / 4 ∧
    elemSymmMean 4 z = z 0 * z 1 * z 2 * z 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := elemSymm_fin4 z
  have hc1 : (Nat.choose 4 1 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 1 = 4)
  have hc2 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hc3 : (Nat.choose 4 3 : ℝ) = 4 := by exact_mod_cast (by decide : Nat.choose 4 3 = 4)
  exact ⟨by rw [elemSymmMean_def, h1, hc1], by rw [elemSymmMean_def, h2, hc2],
    by rw [elemSymmMean_def, h3, hc3], by rw [elemSymmMean_self, Fin.prod_univ_four]⟩

private abbrev biquarticSos (A₀ A₁ B₀ B₁ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  3 * (
    ((z 0 - z 1) * ((A₀ + A₁ * z 2) * (B₀ + B₁ * z 3) +
      (A₀ + A₁ * z 3) * (B₀ + B₁ * z 2))) ^ 2 +
    ((z 0 - z 2) * ((A₀ + A₁ * z 1) * (B₀ + B₁ * z 3) +
      (A₀ + A₁ * z 3) * (B₀ + B₁ * z 1))) ^ 2 +
    ((z 0 - z 3) * ((A₀ + A₁ * z 1) * (B₀ + B₁ * z 2) +
      (A₀ + A₁ * z 2) * (B₀ + B₁ * z 1))) ^ 2 +
    ((z 1 - z 2) * ((A₀ + A₁ * z 0) * (B₀ + B₁ * z 3) +
      (A₀ + A₁ * z 3) * (B₀ + B₁ * z 0))) ^ 2 +
    ((z 1 - z 3) * ((A₀ + A₁ * z 0) * (B₀ + B₁ * z 2) +
      (A₀ + A₁ * z 2) * (B₀ + B₁ * z 0))) ^ 2 +
    ((z 2 - z 3) * ((A₀ + A₁ * z 0) * (B₀ + B₁ * z 1) +
      (A₀ + A₁ * z 1) * (B₀ + B₁ * z 0))) ^ 2
  ) + 2 * (
    ((z 0 - z 1) * (z 2 - z 3) * (A₀ * B₁ - B₀ * A₁)) ^ 2 +
    ((z 0 - z 2) * (z 1 - z 3) * (A₀ * B₁ - B₀ * A₁)) ^ 2 +
    ((z 0 - z 3) * (z 1 - z 2) * (A₀ * B₁ - B₀ * A₁)) ^ 2
  )

private lemma biquarticSos_nonneg (A₀ A₁ B₀ B₁ : ℝ) (z : Fin 4 → ℝ) :
    0 ≤ biquarticSos A₀ A₁ B₀ B₁ z := by
  dsimp only [biquarticSos]; positivity

private lemma sq_eq_zero_of_add_nonneg {a b : ℝ} (hab : a + b = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

/-- Four-variable sum-of-squares identity `\eqref{equa}` for `threeTermMean α β`:
`576 (S_3(z)^2 - S_2(z) S_4(z))` equals a nonnegative weighted sum of nine squares. -/
theorem threeTermMean_four_identity (α β : ℝ) (z : Fin 4 → ℝ) :
    576 * (threeTermMean α β 3 z ^ 2 - threeTermMean α β 2 z * threeTermMean α β 4 z) =
      3 * (
        ((z 0 - z 1) * (z 2 + α) * (z 3 + β) + (z 0 - z 1) * (z 3 + α) * (z 2 + β)) ^ 2 +
        ((z 0 - z 2) * (z 1 + α) * (z 3 + β) + (z 0 - z 2) * (z 3 + α) * (z 1 + β)) ^ 2 +
        ((z 0 - z 3) * (z 1 + α) * (z 2 + β) + (z 0 - z 3) * (z 2 + α) * (z 1 + β)) ^ 2 +
        ((z 1 - z 2) * (z 0 + α) * (z 3 + β) + (z 1 - z 2) * (z 3 + α) * (z 0 + β)) ^ 2 +
        ((z 1 - z 3) * (z 0 + α) * (z 2 + β) + (z 1 - z 3) * (z 2 + α) * (z 0 + β)) ^ 2 +
        ((z 2 - z 3) * (z 0 + α) * (z 1 + β) + (z 2 - z 3) * (z 1 + α) * (z 0 + β)) ^ 2
      ) + 2 * (
        ((z 0 - z 1) * (z 2 - z 3) * (α - β)) ^ 2 +
        ((z 0 - z 2) * (z 1 - z 3) * (α - β)) ^ 2 +
        ((z 0 - z 3) * (z 1 - z 2) * (α - β)) ^ 2
      ) := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := elemSymmMean_fin4 z
  rw [threeTermMean_of_two_le α β le_rfl, threeTermMean_of_two_le α β (by omega : 2 ≤ 3),
    threeTermMean_of_two_le α β (by omega : 2 ≤ 4)]
  simp only [Nat.sub_self, elemSymmMean_zero, mul_one, show 3 - 1 = 2 by omega,
    show 3 - 2 = 1 by omega, show 4 - 1 = 3 by omega, hm1, hm2, hm3, hm4]; ring

/-- Four-variable Newton-Maclaurin inequality `\eqref{e2.1}`:
`S_2(z) S_4(z) ≤ S_3(z)^2` for all `α, β ∈ ℝ` and `z : Fin 4 → ℝ`. -/
theorem threeTermMean_four_mul_le_sq (α β : ℝ) (z : Fin 4 → ℝ) :
    threeTermMean α β 2 z * threeTermMean α β 4 z ≤ threeTermMean α β 3 z ^ 2 := by
  have hid := threeTermMean_four_identity α β z
  have hnn := biquarticSos_nonneg α 1 β 1 z
  dsimp only [biquarticSos] at hnn; linarith

private lemma biquarticSos_pair_eq_zero {A₀ A₁ B₀ B₁ : ℝ} {z : Fin 4 → ℝ}
    (hsum0 : biquarticSos A₀ A₁ B₀ B₁ z = 0) :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (z a - z b) * ((A₀ + A₁ * z c) * (B₀ + B₁ * z d) +
        (A₀ + A₁ * z d) * (B₀ + B₁ * z c)) = 0 ∧
      (z a - z b) * (z c - z d) * (A₀ * B₁ - B₀ * A₁) = 0 := by
  dsimp only [biquarticSos] at hsum0
  obtain ⟨hA, hB⟩ := sq_eq_zero_of_add_nonneg hsum0 (by positivity) (by positivity)
  have hA' := (mul_eq_zero.mp hA).resolve_left (by norm_num : (3 : ℝ) ≠ 0)
  have hB' := (mul_eq_zero.mp hB).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
  obtain ⟨r1, hs6'⟩ := sq_eq_zero_of_add_nonneg hA' (by positivity) (sq_nonneg _)
  obtain ⟨r2, hs5'⟩ := sq_eq_zero_of_add_nonneg r1 (by positivity) (sq_nonneg _)
  obtain ⟨r3, hs4'⟩ := sq_eq_zero_of_add_nonneg r2 (by positivity) (sq_nonneg _)
  obtain ⟨r4, hs3'⟩ := sq_eq_zero_of_add_nonneg r3 (by positivity) (sq_nonneg _)
  obtain ⟨hs1', hs2'⟩ := sq_eq_zero_of_add_nonneg r4 (sq_nonneg _) (sq_nonneg _)
  obtain ⟨r5, hd3'⟩ := sq_eq_zero_of_add_nonneg hB' (by positivity) (sq_nonneg _)
  obtain ⟨hd1', hd2'⟩ := sq_eq_zero_of_add_nonneg r5 (sq_nonneg _) (sq_nonneg _)
  have hs1 := sq_eq_zero_iff.mp hs1'; have hs2 := sq_eq_zero_iff.mp hs2'
  have hs3 := sq_eq_zero_iff.mp hs3'; have hs4 := sq_eq_zero_iff.mp hs4'
  have hs5 := sq_eq_zero_iff.mp hs5'; have hs6 := sq_eq_zero_iff.mp hs6'
  have hd1 := sq_eq_zero_iff.mp hd1'; have hd2 := sq_eq_zero_iff.mp hd2'
  have hd3 := sq_eq_zero_iff.mp hd3'
  let f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d ↦
    (z a - z b) * ((A₀ + A₁ * z c) * (B₀ + B₁ * z d) + (A₀ + A₁ * z d) * (B₀ + B₁ * z c))
  let g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d ↦
    (z a - z b) * (z c - z d) * (A₀ * B₁ - B₀ * A₁)
  have hord : ∀ a b c d : Fin 4, a < b → c < d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → f a b c d = 0 ∧ g a b c d = 0 := by
    intro a b c d hab hcd hac had hbc hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact absurd hab (by decide) | exact absurd hcd (by decide)
      | exact absurd rfl hac | exact absurd rfl had | exact absurd rfl hbc | exact absurd rfl hbd
      | exact ⟨hs1, hd1⟩ | exact ⟨hs2, hd2⟩ | exact ⟨hs3, hd3⟩
      | exact ⟨hs4, by dsimp [g] at hd3 ⊢; linarith⟩
      | exact ⟨hs5, by dsimp [g] at hd2 ⊢; linarith⟩
      | exact ⟨hs6, by dsimp [g] at hd1 ⊢; linarith⟩
  intro a b c d hab hac had hbc hbd hcd
  change f a b c d = 0 ∧ g a b c d = 0
  rcases lt_or_gt_of_ne hab with hab' | hba' <;> rcases lt_or_gt_of_ne hcd with hcd' | hdc'
  · exact hord a b c d hab' hcd' hac had hbc hbd
  · obtain ⟨hf, hg⟩ := hord a b d c hab' hdc' had hac hbd hbc
    exact ⟨by dsimp [f] at hf ⊢; linear_combination hf,
      by dsimp [g] at hg ⊢; linear_combination -hg⟩
  · obtain ⟨hf, hg⟩ := hord b a c d hba' hcd' hbc hbd hac had
    exact ⟨by dsimp [f] at hf ⊢; linear_combination -hf,
      by dsimp [g] at hg ⊢; linear_combination -hg⟩
  · obtain ⟨hf, hg⟩ := hord b a d c hba' hdc' hbd hbc had hac
    exact ⟨by dsimp [f] at hf ⊢; linear_combination -hf,
      by dsimp [g] at hg ⊢; linear_combination hg⟩

private lemma biquartic_classification {A₀ A₁ B₀ B₁ : ℝ} (hA : A₀ ≠ 0 ∨ A₁ ≠ 0)
    (hB : B₀ ≠ 0 ∨ B₁ ≠ 0) {z : Fin 4 → ℝ} (hnot_const : ¬ ∀ i j : Fin 4, z i = z j)
    (hsum0 : biquarticSos A₀ A₁ B₀ B₁ z = 0) :
    (A₀ * B₁ = B₀ * A₁ ∧ A₁ ≠ 0 ∧
      ∃ σ : Fin 4 ≃ Fin 4, z (σ 2) = -A₀ / A₁ ∧ z (σ 3) = -A₀ / A₁) ∨
    (A₀ * B₁ ≠ B₀ * A₁ ∧
      ∃ σ : Fin 4 ≃ Fin 4,
        (A₁ ≠ 0 ∧ ∀ i ≠ (0 : Fin 4), z (σ i) = -A₀ / A₁) ∨
        (B₁ ≠ 0 ∧ ∀ i ≠ (0 : Fin 4), z (σ i) = -B₀ / B₁)) := by
  have hpair := biquarticSos_pair_eq_zero hsum0
  push Not at hnot_const
  obtain ⟨i₀, j₀, hij₀⟩ := hnot_const
  obtain ⟨e₀, he₀0, he₀1⟩ := exists_equiv_fin_add_two_of_ne (n := 2)
    (fun h ↦ hij₀ (congrArg z h))
  let w : Fin 4 → ℝ := z ∘ e₀
  have hw01 : w 0 ≠ w 1 := by simpa [w, he₀0, he₀1] using hij₀
  have hpair_w : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (w a - w b) * ((A₀ + A₁ * w c) * (B₀ + B₁ * w d) +
        (A₀ + A₁ * w d) * (B₀ + B₁ * w c)) = 0 ∧
      (w a - w b) * (w c - w d) * (A₀ * B₁ - B₀ * A₁) = 0 := fun a b c d hab hac had hbc hbd hcd ↦
    hpair (e₀ a) (e₀ b) (e₀ c) (e₀ d) (e₀.injective.ne hab) (e₀.injective.ne hac)
      (e₀.injective.ne had) (e₀.injective.ne hbc) (e₀.injective.ne hbd) (e₀.injective.ne hcd)
  obtain ⟨h01_lin, h01_det⟩ := hpair_w 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  by_cases hdet : A₀ * B₁ = B₀ * A₁
  · left
    have hAB_rel : ∀ r : Fin 4,
        (A₀ ^ 2 + A₁ ^ 2) * (B₀ + B₁ * w r) = (A₀ * B₀ + A₁ * B₁) * (A₀ + A₁ * w r) := fun r ↦ by
      linear_combination (A₀ * w r - A₁) * hdet
    have hAB_inner : A₀ * B₀ + A₁ * B₁ ≠ 0 := by
      intro h0
      have hB_sq : (A₀ ^ 2 + A₁ ^ 2) * (B₀ ^ 2 + B₁ ^ 2) = 0 := by
        calc
          _ = (A₀ * B₀ + A₁ * B₁) ^ 2 + (A₀ * B₁ - B₀ * A₁) ^ 2 := by ring
          _ = 0 := by rw [h0, hdet]; ring
      rcases mul_eq_zero.mp hB_sq with hA0 | hB0
      · rcases hA with ha | ha <;> linarith [sq_pos_of_ne_zero ha, sq_nonneg A₀, sq_nonneg A₁]
      · rcases hB with hb | hb <;> linarith [sq_pos_of_ne_zero hb, sq_nonneg B₀, sq_nonneg B₁]
    have hAB_prod : ∀ c d : Fin 4,
        (A₀ + A₁ * w c) * (B₀ + B₁ * w d) + (A₀ + A₁ * w d) * (B₀ + B₁ * w c) = 0 →
        (A₀ + A₁ * w c) = 0 ∨ (A₀ + A₁ * w d) = 0 := fun c d hsum ↦ by
      have h1 : (A₀ ^ 2 + A₁ ^ 2) *
          ((A₀ + A₁ * w c) * (B₀ + B₁ * w d) + (A₀ + A₁ * w d) * (B₀ + B₁ * w c)) = 0 := by
        rw [hsum, mul_zero]
      have h2 : 2 * (A₀ * B₀ + A₁ * B₁) * ((A₀ + A₁ * w c) * (A₀ + A₁ * w d)) = 0 := by
        linear_combination h1 - (A₀ + A₁ * w c) * hAB_rel d - (A₀ + A₁ * w d) * hAB_rel c
      exact mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hAB_inner))
    have h23_zero : A₀ + A₁ * w 2 = 0 ∨ A₀ + A₁ * w 3 = 0 :=
      hAB_prod 2 3 ((mul_eq_zero.mp h01_lin).resolve_left (sub_ne_zero.mpr hw01))
    have hA1_ne : A₁ ≠ 0 := fun h1 ↦ by
      rcases hA with ha0 | ha1
      · rcases h23_zero with h | h <;> simp [h1, ha0] at h
      · exact ha1 h1
    have hroot : ∀ r : Fin 4, A₀ + A₁ * w r = 0 → w r = -A₀ / A₁ := fun r hr ↦ by
      rw [eq_div_iff hA1_ne]; linarith
    have hex_pair : ∃ τ : Fin 4 ≃ Fin 4, w (τ 2) = -A₀ / A₁ ∧ w (τ 3) = -A₀ / A₁ := by
      rcases h23_zero with h2 | h3
      · by_cases h3 : A₀ + A₁ * w 3 = 0; · exact ⟨Equiv.refl _, hroot 2 h2, hroot 3 h3⟩
        by_cases h0 : A₀ + A₁ * w 0 = 0
        · exact ⟨Equiv.swap 0 3,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 2 = 2 by decide]; exact hroot 2 h2,
            by rw [show (Equiv.swap (0 : Fin 4) 3) 3 = 0 by decide]; exact hroot 0 h0⟩
        by_cases h1 : A₀ + A₁ * w 1 = 0
        · exact ⟨Equiv.swap 1 3,
            by rw [show (Equiv.swap (1 : Fin 4) 3) 2 = 2 by decide]; exact hroot 2 h2,
            by rw [show (Equiv.swap (1 : Fin 4) 3) 3 = 1 by decide]; exact hroot 1 h1⟩
        have hw12 : w 1 ≠ w 2 := fun h ↦ h1 (by rw [h]; exact h2)
        obtain ⟨h12_lin, _⟩ := hpair_w 1 2 0 3 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        rcases hAB_prod 0 3 ((mul_eq_zero.mp h12_lin).resolve_left (sub_ne_zero.mpr hw12))
          with h | h <;> contradiction
      · by_cases h2 : A₀ + A₁ * w 2 = 0; · exact ⟨Equiv.refl _, hroot 2 h2, hroot 3 h3⟩
        by_cases h0 : A₀ + A₁ * w 0 = 0
        · exact ⟨Equiv.swap 0 2,
            by rw [show (Equiv.swap (0 : Fin 4) 2) 2 = 0 by decide]; exact hroot 0 h0,
            by rw [show (Equiv.swap (0 : Fin 4) 2) 3 = 3 by decide]; exact hroot 3 h3⟩
        by_cases h1 : A₀ + A₁ * w 1 = 0
        · exact ⟨Equiv.swap 1 2,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 2 = 1 by decide]; exact hroot 1 h1,
            by rw [show (Equiv.swap (1 : Fin 4) 2) 3 = 3 by decide]; exact hroot 3 h3⟩
        have hw13 : w 1 ≠ w 3 := fun h ↦ h1 (by rw [h]; exact h3)
        obtain ⟨h13_lin, _⟩ := hpair_w 1 3 0 2 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        rcases hAB_prod 0 2 ((mul_eq_zero.mp h13_lin).resolve_left (sub_ne_zero.mpr hw13))
          with h | h <;> contradiction
    obtain ⟨τ, hτ2, hτ3⟩ := hex_pair
    exact ⟨hdet, hA1_ne, τ.trans e₀, hτ2, hτ3⟩
  · right
    have hw23 : w 2 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp h01_det).resolve_right (sub_ne_zero.mpr hdet))).resolve_left
      (sub_ne_zero.mpr hw01))
    have h2_prod : (A₀ + A₁ * w 2) * (B₀ + B₁ * w 2) = 0 := by
      have h1 := (mul_eq_zero.mp h01_lin).resolve_left (sub_ne_zero.mpr hw01)
      rw [← hw23] at h1; linarith
    have hex_triple : ∃ τ : Fin 4 ≃ Fin 4, ∀ i ≠ (0 : Fin 4), w (τ i) = w 2 := by
      by_cases hw02 : w 0 = w 2
      · refine ⟨Equiv.swap 0 1, fun i hi ↦ ?_⟩
        fin_cases i
        · exact absurd rfl hi
        · simp [hw02]
        · have : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
          simp [this]
        · have : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
          simp [this, hw23]
      · obtain ⟨_, h02_det⟩ := hpair_w 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)
        have h13 : w 1 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp
          ((mul_eq_zero.mp h02_det).resolve_right (sub_ne_zero.mpr hdet))).resolve_left
          (sub_ne_zero.mpr hw02))
        refine ⟨Equiv.refl _, fun i hi ↦ ?_⟩
        fin_cases i
        · exact absurd rfl hi
        · simp [h13, hw23]
        · rfl
        · simp [hw23]
    obtain ⟨τ, hτ⟩ := hex_triple
    refine ⟨hdet, τ.trans e₀, ?_⟩
    rcases mul_eq_zero.mp h2_prod with hA2 | hB2
    · left
      have hA1 : A₁ ≠ 0 := fun h1 ↦ by
        rcases hA with ha0 | ha1; · simp [h1, ha0] at hA2
        exact ha1 h1
      refine ⟨hA1, fun i hi ↦ ?_⟩
      change w (τ i) = -A₀ / A₁; rw [hτ i hi, eq_div_iff hA1]; linarith
    · right
      have hB1 : B₁ ≠ 0 := fun h1 ↦ by
        rcases hB with hb0 | hb1; · simp [h1, hb0] at hB2
        exact hb1 h1
      refine ⟨hB1, fun i hi ↦ ?_⟩
      change w (τ i) = -B₀ / B₁; rw [hτ i hi, eq_div_iff hB1]; linarith

/-- Exact equality characterization for the four-variable inequality `\eqref{e2.1}`:
`S_2(z) S_4(z) = S_3(z)^2` holds if and only if all coordinates of `z` are equal, both sides
vanish simultaneously, or `S_2(z)` and `S_3(z)` are nonzero with common ratio `-α` or `-β`. -/
theorem threeTermMean_four_mul_eq_sq_iff (α β : ℝ) (z : Fin 4 → ℝ) :
    threeTermMean α β 2 z * threeTermMean α β 4 z = threeTermMean α β 3 z ^ 2 ↔
      (∀ i j : Fin 4, z i = z j) ∨
      (threeTermMean α β 3 z = 0 ∧ threeTermMean α β 2 z * threeTermMean α β 4 z = 0) ∨
      (threeTermMean α β 2 z ≠ 0 ∧ threeTermMean α β 3 z ≠ 0 ∧
        ((threeTermMean α β 3 z / threeTermMean α β 2 z = -α ∧
          threeTermMean α β 4 z / threeTermMean α β 3 z = -α) ∨
         (threeTermMean α β 3 z / threeTermMean α β 2 z = -β ∧
          threeTermMean α β 4 z / threeTermMean α β 3 z = -β))) := by
  constructor
  · intro heq
    by_cases hconst : ∀ i j : Fin 4, z i = z j
    · exact Or.inl hconst
    · by_cases hzero : threeTermMean α β 3 z = 0
      · exact Or.inr (Or.inl ⟨hzero, by rw [heq, hzero]; ring⟩)
      · right; right
        have h2_ne : threeTermMean α β 2 z ≠ 0 := fun h0 ↦
          hzero (sq_eq_zero_iff.mp (by rw [← heq, h0, zero_mul]))
        refine ⟨h2_ne, hzero, ?_⟩
        have hid := threeTermMean_four_identity α β z
        rw [heq, sub_self, mul_zero] at hid
        have hsum0 : biquarticSos α 1 β 1 z = 0 := by dsimp only [biquarticSos]; linarith
        rcases biquartic_classification (Or.inr one_ne_zero) (Or.inr one_ne_zero) hconst hsum0
          with ⟨hαβ, _, σ, hσ2, hσ3⟩ | ⟨_, σ, ⟨_, hσ⟩ | ⟨_, hσ⟩⟩
        · left
          have hαeqβ : α = β := by linarith
          subst hαeqβ
          let T : Finset (Fin 4) := {σ 0, σ 1}
          have hT : T.card = 2 := Finset.card_pair (σ.injective.ne (by decide))
          have hcompl : ∀ i ∉ T, z i = -α := fun i hi ↦ by
            obtain ⟨r, rfl⟩ := σ.surjective i
            fin_cases r
            · exact absurd (Finset.mem_insert_self _ _) hi
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hi
            · simpa using hσ2
            · simpa using hσ3
          have hev : ∀ m, 2 ≤ m → m ≤ 4 →
              threeTermMean α α m z =
                (-α) ^ (m - 2) * (∏ i ∈ T, (z i + α)) / (Nat.choose 4 2 : ℝ) := fun m hm2 hm4 ↦ by
            rw [← binomSymmMean_two_eq_threeTermMean]
            exact binomSymmMean_eq_of_compl_eq_neg α hm2 hm4 hT hcompl
          have hev2 := hev 2 le_rfl (by omega)
          have hev3 := hev 3 (by omega) (by omega)
          have hev4 := hev 4 (by omega) le_rfl
          rw [hev2] at h2_ne; rw [hev3] at hzero; rw [hev2, hev3, hev4]
          have hc4 : (Nat.choose 4 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
          simp only [Nat.sub_self, pow_zero, one_mul, show 3 - 2 = 1 by omega,
            show 4 - 2 = 2 by omega] at h2_ne hzero ⊢
          exact ⟨div_eq_of_eq_mul h2_ne (by field_simp [hc4]),
            div_eq_of_eq_mul hzero (by field_simp [hc4])⟩
        · left
          have hσ' : ∀ i ≠ σ 0, z i = -α := fun i hi ↦ by
            obtain ⟨r, rfl⟩ := σ.surjective i; simpa using hσ r (fun h ↦ hi (congrArg σ h))
          have ev2 := threeTermMean_eq_of_single_not_neg_left α β (k := 2) (n := 4) le_rfl
            (by omega) (σ 0) hσ'
          have ev3 := threeTermMean_eq_of_single_not_neg_left α β (k := 3) (n := 4) (by omega)
            (by omega) (σ 0) hσ'
          have ev4 := threeTermMean_eq_of_single_not_neg_left α β (k := 4) (n := 4) (by omega)
            le_rfl (σ 0) hσ'
          simp only [Nat.sub_self, pow_zero, one_mul, show 3 - 2 = 1 by omega,
            show 4 - 2 = 2 by omega, Nat.cast_ofNat] at ev2 ev3 ev4
          rw [ev2] at h2_ne; rw [ev3] at hzero; rw [ev2, ev3, ev4]
          exact ⟨div_eq_of_eq_mul h2_ne (by ring), div_eq_of_eq_mul hzero (by ring)⟩
        · right
          have hσ' : ∀ i ≠ σ 0, z i = -β := fun i hi ↦ by
            obtain ⟨r, rfl⟩ := σ.surjective i; simpa using hσ r (fun h ↦ hi (congrArg σ h))
          have ev2 := threeTermMean_eq_of_single_not_neg_right α β (k := 2) (n := 4) le_rfl
            (by omega) (σ 0) hσ'
          have ev3 := threeTermMean_eq_of_single_not_neg_right α β (k := 3) (n := 4) (by omega)
            (by omega) (σ 0) hσ'
          have ev4 := threeTermMean_eq_of_single_not_neg_right α β (k := 4) (n := 4) (by omega)
            le_rfl (σ 0) hσ'
          simp only [Nat.sub_self, pow_zero, one_mul, show 3 - 2 = 1 by omega,
            show 4 - 2 = 2 by omega, Nat.cast_ofNat] at ev2 ev3 ev4
          rw [ev2] at h2_ne; rw [ev3] at hzero; rw [ev2, ev3, ev4]
          exact ⟨div_eq_of_eq_mul h2_ne (by ring), div_eq_of_eq_mul hzero (by ring)⟩
  · rintro (hconst | ⟨h3, h24⟩ | ⟨h2, h3, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩)
    · have hz : z = fun _ : Fin 4 ↦ z 0 := funext fun i ↦ hconst i 0
      rw [hz, threeTermMean_const α β (by omega : 2 ≤ 2) (by omega : 2 ≤ 4) (z 0),
        threeTermMean_const α β (by omega : 2 ≤ 3) (by omega : 3 ≤ 4) (z 0),
        threeTermMean_const α β (by omega : 2 ≤ 4) (by omega : 4 ≤ 4) (z 0)]; ring
    · rw [h24, h3]; ring
    · rw [(div_eq_iff h3).mp hr2, (div_eq_iff h2).mp hr1]; ring
    · rw [(div_eq_iff h3).mp hr2, (div_eq_iff h2).mp hr1]; ring

/-! ### 2. General $n$-variable log-concavity (`\label{th1}`, `\eqref{e1.3}`) -/

private lemma homogQuartic_identity (α β : ℝ) (z : Fin 4 → ℝ) :
    576 * ((elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z) ^ 2 -
      (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) *
        (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z)) =
      biquarticSos 1 α 1 β z := by
  dsimp only [biquarticSos]
  obtain ⟨h1, h2, h3, h4⟩ := elemSymmMean_fin4 z
  rw [h1, h2, h3, h4]; ring

private lemma sum_powersetCard_compl_mul {d j : ℕ} (hj : j ≤ d) (f g : Fin d → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
      (∏ r ∈ t, f r) * (∏ r ∈ Finset.univ \ t, g r) =
    ∑ s ∈ (Finset.univ : Finset (Fin d)).powersetCard (d - j),
      (∏ r ∈ Finset.univ \ s, f r) * (∏ r ∈ s, g r) := by
  refine Finset.sum_nbij (fun t : Finset (Fin d) ↦ Finset.univ \ t)
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun s hs ↦ ?_) (fun t _ ↦ ?_)
  · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp ht).2]
  · have h1 := congrArg (fun s : Finset (Fin d) ↦ Finset.univ \ s) h
    rwa [sdiff_sdiff_eq_self (Finset.subset_univ t₁),
      sdiff_sdiff_eq_self (Finset.subset_univ t₂)] at h1
  · refine ⟨Finset.univ \ s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      sdiff_sdiff_eq_self (Finset.subset_univ s)⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2]; omega
  · rw [sdiff_sdiff_eq_self (Finset.subset_univ t)]

private lemma elemSymmMean_slice_eq_of_v_ne_zero {p d n : ℕ} (x : Fin n → ℝ)
    (c : ℝ) (u v : Fin d → ℝ) (hv : ∀ r, v r ≠ 0)
    (hcoeff : ∀ j ≤ d,
      (Nat.choose d j : ℝ) *
        (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) =
      c * ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r)) :
    ∀ j ≤ d,
      elemSymmMean (p + j) x =
        elemSymmMean (p + d) x * elemSymmMean (d - j) (fun r ↦ u r / v r) := by
  have hed : elemSymmMean (p + d) x = c * ∏ r : Fin d, v r := by
    have hd := hcoeff d le_rfl
    have hself : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
    rw [← elemSymmMean_eq_esymmSum_div (p + d) x, Nat.choose_self, Nat.cast_one, one_mul,
      hself, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one] at hd
    exact hd
  intro j hj
  let z : Fin d → ℝ := fun r ↦ u r / v r
  have hsum_compl :
      ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) =
      (∏ r : Fin d, v r) * elemSymm (d - j) z := by
    rw [sum_powersetCard_compl_mul hj, elemSymm_def, Finset.esymmSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod_v : ∏ r : Fin d, v r = (∏ r ∈ Finset.univ \ s, v r) * (∏ r ∈ s, v r) :=
      (Finset.prod_sdiff (Finset.subset_univ s)).symm
    have hprod_uv : (∏ r ∈ s, v r) * (∏ r ∈ s, z r) = ∏ r ∈ s, u r := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ mul_div_cancel₀ _ (hv r)
    rw [hprod_v, mul_assoc, hprod_uv]
  have hch_symm : (Nat.choose d (d - j) : ℝ) = (Nat.choose d j : ℝ) := by
    exact_mod_cast Nat.choose_symm hj
  have hch_ne : (Nat.choose d (d - j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  apply mul_left_cancel₀ hch_ne
  calc
    (Nat.choose d (d - j) : ℝ) * elemSymmMean (p + j) x
        = (Nat.choose d j : ℝ) * (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) := by
          rw [hch_symm, elemSymmMean_eq_esymmSum_div (p + j) x]
    _ = c * ((∏ r : Fin d, v r) * elemSymm (d - j) z) := by rw [hcoeff j hj, hsum_compl]
    _ = elemSymmMean (p + d) x * ((Nat.choose d (d - j) : ℝ) * elemSymmMean (d - j) z) := by
          rw [hed, mul_choose_elemSymmMean (by omega : d - j ≤ d) z]; ring
    _ = (Nat.choose d (d - j) : ℝ) * (elemSymmMean (p + d) x * elemSymmMean (d - j) z) := by ring

private lemma exists_quartic_slice_of_succ_ne_zero (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k)
    (hkn : k + 1 ≤ n) {x : Fin n → ℝ} (hne : elemSymmMean (k + 1) x ≠ 0) :
    ∃ z : Fin 4 → ℝ,
      let e₄ := elemSymmMean (k + 1) x
      threeTermMean α β (k - 1) x =
        e₄ * (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) ∧
      threeTermMean α β k x =
        e₄ * (elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z) ∧
      threeTermMean α β (k + 1) x =
        e₄ * (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z) ∧
      ((∀ r₁ r₂ : Fin 4, z r₁ = z r₂) →
        (∀ i j : Fin n, x i = x j) ∨ threeTermMean α β (k - 1) x = 0) := by
  have hsum_ne : Finset.univ.esymmSum (k - 3 + 4) x ≠ 0 := by
    rw [show k - 3 + 4 = k + 1 by omega]
    intro h0; apply hne; rw [elemSymmMean_eq_esymmSum_div, h0, zero_div]
  obtain ⟨c, u, v, _, _, hcoeff, hrig⟩ :=
    exists_projective_roots_of_sliceHomogPoly (p := k - 3) (d := 4) (by omega) ⟨4, le_rfl, hsum_ne⟩
  have hed : elemSymmMean (k + 1) x = c * ∏ r : Fin 4, v r := by
    have hd := hcoeff 4 le_rfl
    have hself : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 4))
    rw [show k - 3 + 4 = k + 1 by omega, ← elemSymmMean_eq_esymmSum_div (k + 1) x,
      Nat.choose_self, Nat.cast_one, one_mul, hself, Finset.sum_singleton, Finset.sdiff_self,
      Finset.prod_empty, mul_one] at hd
    exact hd
  have hv : ∀ r : Fin 4, v r ≠ 0 := fun r hvr ↦ hne (by
    rw [hed, Finset.prod_eq_zero (Finset.mem_univ r) hvr, mul_zero])
  let z : Fin 4 → ℝ := fun r ↦ u r / v r
  let e₄ : ℝ := elemSymmMean (k + 1) x
  have hrel := elemSymmMean_slice_eq_of_v_ne_zero (p := k - 3) (d := 4) x c u v hv hcoeff
  have he_m3 : elemSymmMean (k - 3) x = e₄ * elemSymmMean 4 z := by
    have h := hrel 0 (by omega); rwa [Nat.add_zero, show k - 3 + 4 = k + 1 by omega] at h
  have he_m2 : elemSymmMean (k - 2) x = e₄ * elemSymmMean 3 z := by
    have h := hrel 1 (by omega)
    rwa [show k - 3 + 1 = k - 2 by omega, show k - 3 + 4 = k + 1 by omega] at h
  have he_m1 : elemSymmMean (k - 1) x = e₄ * elemSymmMean 2 z := by
    have h := hrel 2 (by omega)
    rwa [show k - 3 + 2 = k - 1 by omega, show k - 3 + 4 = k + 1 by omega] at h
  have he_0 : elemSymmMean k x = e₄ * elemSymmMean 1 z := by
    have h := hrel 3 (by omega)
    rwa [show k - 3 + 3 = k by omega, show k - 3 + 4 = k + 1 by omega] at h
  refine ⟨z, ?_, ?_, ?_, fun hz_const ↦ ?_⟩
  · rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k - 1),
      show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega,
      he_m1, he_m2, he_m3]; ring
  · rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k), he_0, he_m1, he_m2]; ring
  · rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k + 1),
      Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega, he_0, he_m1]; ring
  · have hcoinc : ∀ r₁ r₂ : Fin 4, v r₁ * u r₂ = v r₂ * u r₁ := fun r₁ r₂ ↦ by
      have hz := hz_const r₁ r₂; dsimp only [z] at hz
      rw [div_eq_div_iff (hv r₁) (hv r₂)] at hz; linarith
    rcases hrig (by omega) hcoinc with hconst | hhi | hlo
    · exact Or.inl hconst
    · exfalso
      have h4 := hhi 4 (by omega) le_rfl
      exact hsum_ne (by simpa [show k - 3 + 4 = k + 1 by omega] using h4)
    · right
      have he_z : ∀ j ≤ 2, elemSymmMean (k - 3 + j) x = 0 := fun j hj ↦ by
        rw [elemSymmMean_eq_esymmSum_div, hlo j (by omega), zero_div]
      have hz0 : elemSymmMean (k - 3) x = 0 := by simpa using he_z 0 (by omega)
      rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k - 1),
        show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega,
        show k - 1 = k - 3 + 2 by omega, show k - 2 = k - 3 + 1 by omega,
        he_z 2 (by omega), he_z 1 (by omega), hz0]; ring

private lemma threeTermMean_mul_le_sq_of_succ_ne_zero (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k)
    (hkn : k + 1 ≤ n) {x : Fin n → ℝ} (hne : elemSymmMean (k + 1) x ≠ 0) :
    threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x ≤ threeTermMean α β k x ^ 2 := by
  obtain ⟨z, hSm1, hS0, hSp1, _⟩ := exists_quartic_slice_of_succ_ne_zero α β hk hkn hne
  set e₄ : ℝ := elemSymmMean (k + 1) x
  have hid := homogQuartic_identity α β z
  have hnn := biquarticSos_nonneg 1 α 1 β z
  have hprod : 0 ≤ e₄ ^ 2 *
      (576 * ((elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z) ^ 2 -
        (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) *
          (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z))) :=
    mul_nonneg (sq_nonneg e₄) (hid ▸ hnn)
  rw [hSm1, hS0, hSp1]
  linarith [show 576 * ((e₄ * (elemSymmMean 1 z + (α + β) * elemSymmMean 2 z +
        α * β * elemSymmMean 3 z)) ^ 2 -
      (e₄ * (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z)) *
        (e₄ * (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z))) =
    e₄ ^ 2 * (576 * ((elemSymmMean 1 z + (α + β) * elemSymmMean 2 z +
        α * β * elemSymmMean 3 z) ^ 2 -
      (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) *
        (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z))) by ring]

private lemma exists_roots_elemSymmMean_eq {m n : ℕ} (hmn : m ≤ n) (x : Fin n → ℝ) :
    ∃ y : Fin m → ℝ, ∀ j ≤ m, elemSymmMean j y = elemSymmMean j x := by
  have h0m : 0 + m ≤ n := by omega
  obtain ⟨c, u, v, _, _, hcoeff, _⟩ :=
    exists_projective_roots_of_sliceHomogPoly (p := 0) (d := m) h0m ⟨0, Nat.zero_le m, by simp⟩
  have h0 := hcoeff 0 (Nat.zero_le m)
  rw [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Finset.esymmSum_zero,
    Nat.choose_zero_right, Nat.cast_one, div_one, Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.prod_empty, one_mul, Finset.sdiff_empty] at h0
  have hu : ∀ r : Fin m, u r ≠ 0 := fun r hur ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hur, mul_zero] at h0; norm_num at h0
  refine ⟨fun r ↦ v r / u r, fun j hj ↦ ?_⟩
  let y : Fin m → ℝ := fun r ↦ v r / u r
  have hsum :
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
        (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) =
      (∏ r : Fin m, u r) * elemSymm j y := by
    rw [elemSymm_def, Finset.esymmSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hprod_u : ∏ r : Fin m, u r = (∏ r ∈ t, u r) * (∏ r ∈ Finset.univ \ t, u r) :=
      (Finset.prod_sdiff (Finset.subset_univ t)).symm.trans (mul_comm _ _)
    have hprod_vy : (∏ r ∈ t, u r) * (∏ r ∈ t, y r) = ∏ r ∈ t, v r := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ mul_div_cancel₀ _ (hu r)
    rw [hprod_u, mul_comm (∏ r ∈ t, u r) (∏ r ∈ Finset.univ \ t, u r), mul_assoc, hprod_vy,
      mul_comm]
  have hch_ne : (Nat.choose m j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  apply mul_left_cancel₀ hch_ne
  have hj' := hcoeff j hj
  rw [Nat.zero_add, hsum, ← mul_assoc c, ← h0, one_mul] at hj'
  rw [mul_choose_elemSymmMean hj y, elemSymmMean_eq_esymmSum_div j x, hj']

private lemma continuous_threeTermMean_perturb (α β : ℝ) (q : ℕ) {m : ℕ} (y : Fin m → ℝ) :
    Continuous (fun ε : ℝ ↦ threeTermMean α β q (fun r ↦ if y r = 0 then ε else y r)) := by
  have helem : ∀ j : ℕ,
      Continuous (fun ε : ℝ ↦ elemSymmMean j (fun r ↦ if y r = 0 then ε else y r)) := fun j ↦ by
    simp only [elemSymmMean_def, elemSymm_def, Finset.esymmSum_def]
    refine Continuous.div_const ?_ _
    induction ((Finset.univ : Finset (Fin m)).powersetCard j) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      clear ha
      induction a using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r t hr iht =>
        simp only [Finset.prod_insert hr]
        refine Continuous.mul ?_ iht
        split_ifs
        · exact continuous_id
        · exact continuous_const
  rw [funext fun ε ↦ threeTermMean_def α β q _]
  split_ifs
  · exact continuous_const
  · exact (helem 1).add continuous_const
  · exact ((helem q).add (continuous_const.mul (helem (q - 1)))).add
      (continuous_const.mul (helem (q - 2)))

/-- Three-term Newton-Maclaurin inequality `\eqref{e1.3}`:
for any `α, β ∈ ℝ`, `3 ≤ k`, `k + 1 ≤ n`, and `x : Fin n → ℝ`,
`S_{k - 1}(x) S_{k + 1}(x) ≤ S_k(x)^2`. -/
theorem threeTermMean_mul_le_sq (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n)
    (x : Fin n → ℝ) :
    threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x ≤ threeTermMean α β k x ^ 2 := by
  by_cases hne : elemSymmMean (k + 1) x ≠ 0
  · exact threeTermMean_mul_le_sq_of_succ_ne_zero α β hk hkn hne
  · obtain ⟨y, hy⟩ := exists_roots_elemSymmMean_eq hkn x
    have hS_eq : ∀ q ≤ k + 1, threeTermMean α β q x = threeTermMean α β q y := fun q hq ↦ by
      rw [threeTermMean_def, threeTermMean_def]
      split_ifs
      · rfl
      · rw [hy 1 (by omega)]
      · rw [hy q hq, hy (q - 1) (by omega), hy (q - 2) (by omega)]
    rw [hS_eq (k - 1) (by omega), hS_eq k (by omega), hS_eq (k + 1) le_rfl]
    let yε : ℝ → Fin (k + 1) → ℝ := fun ε r ↦ if y r = 0 then ε else y r
    have hyε0 : (fun r ↦ if y r = 0 then (0 : ℝ) else y r) = y := funext fun r ↦ by
      split_ifs with h0
      · exact h0.symm
      · rfl
    have h_ev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        threeTermMean α β (k - 1) (yε ε) * threeTermMean α β (k + 1) (yε ε) ≤
          threeTermMean α β k (yε ε) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hne_ε : elemSymmMean (k + 1) (yε ε) ≠ 0 := by
        rw [elemSymmMean_self]
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
        dsimp [yε]; split_ifs with h0; exacts [hε.ne', h0]
      exact threeTermMean_mul_le_sq_of_succ_ne_zero α β hk le_rfl hne_ε
    have hlhs : Filter.Tendsto
        (fun ε : ℝ ↦ threeTermMean α β (k - 1) (yε ε) * threeTermMean α β (k + 1) (yε ε))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (threeTermMean α β (k - 1) y * threeTermMean α β (k + 1) y)) := by
      have hc := ((continuous_threeTermMean_perturb α β (k - 1) y).mul
        (continuous_threeTermMean_perturb α β (k + 1) y)).continuousAt (x := (0 : ℝ)) |>.tendsto
      dsimp only [Pi.mul_apply] at hc; rw [hyε0] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have hrhs : Filter.Tendsto (fun ε : ℝ ↦ threeTermMean α β k (yε ε) ^ 2)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (threeTermMean α β k y ^ 2)) := by
      have hc := ((continuous_threeTermMean_perturb α β k y).pow 2).continuousAt (x := (0 : ℝ))
        |>.tendsto
      dsimp only [Pi.pow_apply] at hc; rw [hyε0] at hc; exact hc.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs h_ev

/-! ### 3. Equality characterization (`\label{th1}`, `\eqref{e1.4}`) and Remark 2 -/

private lemma elemSymm_sub_eq_prod_mul_inv {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, w i ≠ 0)
    {j : ℕ} (hj : j ≤ m) :
    elemSymm (m - j) w = (∏ i : Fin m, w i) * elemSymm j (fun i ↦ (w i)⁻¹) := by
  rw [elemSymm_def, elemSymm_def, Finset.esymmSum_def, Finset.esymmSum_def, Finset.mul_sum]
  have h1 : ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - j), ∏ i ∈ t, w i =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - j),
        (∏ i ∈ t, w i) * (∏ i ∈ Finset.univ \ t, (1 : ℝ)) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [Finset.prod_const_one, mul_one]
  rw [h1, sum_powersetCard_compl_mul (by omega : m - j ≤ m), show m - (m - j) = j by omega]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_const_one, mul_one]
  have hprod_w : ∏ i : Fin m, w i = (∏ i ∈ Finset.univ \ s, w i) * (∏ i ∈ s, w i) :=
    (Finset.prod_sdiff (Finset.subset_univ s)).symm
  have hprod_inv : (∏ i ∈ s, w i) * (∏ i ∈ s, (w i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hw i)
  rw [hprod_w, mul_assoc, hprod_inv, mul_one]

private lemma exists_nonzero_subtuple {d : ℕ} (y : Fin d → ℝ) (hprod0 : ∏ r : Fin d, y r = 0) :
    ∃ (Z : Finset (Fin d)) (w : Fin (d - Z.card) → ℝ),
      1 ≤ Z.card ∧ (∀ i, w i ≠ 0) ∧ (∀ j : ℕ, elemSymm j y = elemSymm j w) := by
  classical
  let Z : Finset (Fin d) := Finset.univ.filter (fun r : Fin d ↦ y r = 0)
  let S : Finset (Fin d) := Finset.univ \ Z
  have hZ_nonempty : Z.Nonempty := by
    obtain ⟨r, _, hr0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩⟩
  have hS_card : S.card = d - Z.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, Fintype.card_fin]
  let e : Fin (d - Z.card) ≃ S := (S.equivFinOfCardEq hS_card).symm
  refine ⟨Z, fun i ↦ y (e i).1, Finset.card_pos.mpr hZ_nonempty, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hiS : (e i).1 ∈ S := (e i).2
    simp only [S, Z, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hiS
    exact hiS
  · have hcompl : ∀ r ∉ S, y r = 0 := fun r hr ↦ by
      by_contra hr0
      exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [Z, hr0]⟩)
    rw [elemSymm_eq_esymmSum_of_compl_eq_zero j S hcompl, elemSymm_def, Finset.esymmSum_def,
      Finset.esymmSum_def]
    let emb : Fin (d - Z.card) ↪ Fin d := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have hemb_apply : ∀ i, emb i = (e i).1 := fun _ ↦ rfl
    have hmap : (Finset.univ : Finset (Fin (d - Z.card))).map emb = S := by
      ext r
      simp only [Finset.mem_map, Finset.mem_univ, true_and, hemb_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hr ↦ ⟨e.symm ⟨r, hr⟩, by simp⟩⟩
    refine (Finset.sum_nbij (fun t : Finset (Fin (d - Z.card)) ↦ t.map emb)
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ Finset.map_injective emb h)
      (fun s hs ↦ ?_) (fun t _ ↦ (Finset.prod_map t emb y).symm)).symm
    · obtain ⟨_, htc⟩ := Finset.mem_powersetCard.mp ht
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, htc]⟩
      rw [← hmap]; exact Finset.map_subset_map.mpr (Finset.subset_univ t)
    · obtain ⟨hsS, hsc⟩ := Finset.mem_powersetCard.mp hs
      rw [← hmap] at hsS
      obtain ⟨t, _, rfl⟩ := Finset.subset_map_iff.mp hsS
      exact ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, by simpa using hsc⟩, rfl⟩

private lemma homogQuartic_roots_ratio {α β γ e₄ S₁ S₂ S₃ : ℝ} {z : Fin 4 → ℝ}
    (hγ : γ ≠ 0) (hγ_mem : γ = α ∨ γ = β) (hz2 : z 2 = -1 / γ) (hz3 : z 3 = -1 / γ)
    (hrel : z 1 = -1 / γ ∨ (α = γ ∧ β = γ)) (hS1 : S₁ ≠ 0) (hS2 : S₂ ≠ 0)
    (he1 : S₁ = e₄ * (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z))
    (he2 : S₂ = e₄ * (elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z))
    (he3 : S₃ = e₄ * (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z)) :
    S₂ / S₁ = -γ ∧ S₃ / S₂ = -γ := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := elemSymmMean_fin4 z
  rcases hrel with hz1 | ⟨rfl, rfl⟩
  · rw [he1, hm2, hm3, hm4, hz1, hz2, hz3] at hS1 ⊢
    rw [he2, hm1, hm2, hm3, hz1, hz2, hz3] at hS2 ⊢
    rw [he3, hm1, hm2, hz1, hz2, hz3]
    rcases hγ_mem with rfl | rfl <;>
      exact ⟨div_eq_of_eq_mul hS1 (by field_simp [hγ]; ring),
        div_eq_of_eq_mul hS2 (by field_simp [hγ]; ring)⟩
  · rw [he1, hm2, hm3, hm4, hz2, hz3] at hS1 ⊢
    rw [he2, hm1, hm2, hm3, hz2, hz3] at hS2 ⊢
    rw [he3, hm1, hm2, hz2, hz3]
    exact ⟨div_eq_of_eq_mul hS1 (by field_simp [hγ]; ring),
      div_eq_of_eq_mul hS2 (by field_simp [hγ]; ring)⟩

private lemma threeTermMean_eq_of_succ_ne_zero (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n)
    {x : Fin n → ℝ} (hne : elemSymmMean (k + 1) x ≠ 0)
    (heq : threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x = threeTermMean α β k x ^ 2)
    (hk0 : threeTermMean α β k x ≠ 0) :
    (∀ i j : Fin n, x i = x j) ∨
      ((threeTermMean α β k x / threeTermMean α β (k - 1) x = -α ∧
        threeTermMean α β (k + 1) x / threeTermMean α β k x = -α) ∨
       (threeTermMean α β k x / threeTermMean α β (k - 1) x = -β ∧
        threeTermMean α β (k + 1) x / threeTermMean α β k x = -β)) := by
  have hkm1_ne : threeTermMean α β (k - 1) x ≠ 0 := fun h0 ↦
    hk0 (sq_eq_zero_iff.mp (by rw [← heq, h0, zero_mul]))
  obtain ⟨z, hSm1, hS0, hSp1, hrig⟩ := exists_quartic_slice_of_succ_ne_zero α β hk hkn hne
  set e₄ : ℝ := elemSymmMean (k + 1) x
  by_cases hz_const : ∀ r₁ r₂ : Fin 4, z r₁ = z r₂
  · exact Or.inl ((hrig hz_const).resolve_right hkm1_ne)
  · right
    have hT_eq : (elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z) ^ 2 -
        (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) *
          (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z) = 0 := by
      have hmul : e₄ ^ 2 *
          ((elemSymmMean 1 z + (α + β) * elemSymmMean 2 z + α * β * elemSymmMean 3 z) ^ 2 -
            (elemSymmMean 2 z + (α + β) * elemSymmMean 3 z + α * β * elemSymmMean 4 z) *
              (1 + (α + β) * elemSymmMean 1 z + α * β * elemSymmMean 2 z)) = 0 := by
        calc
          _ = threeTermMean α β k x ^ 2 -
              threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x := by
            rw [hSm1, hS0, hSp1]; ring
          _ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hne)
    have hid := homogQuartic_identity α β z
    rw [hT_eq, mul_zero] at hid
    have he_perm : ∀ (σ : Fin 4 ≃ Fin 4) (m : ℕ), elemSymmMean m z = elemSymmMean m (z ∘ σ) :=
      fun σ m ↦ (elemSymmMean_comp_equiv m z σ).symm
    rcases biquartic_classification (Or.inl one_ne_zero) (Or.inl one_ne_zero) hz_const hid.symm
      with ⟨hαβ, hα, σ, hσ2, hσ3⟩ | ⟨_, σ, ⟨hα, hσ⟩ | ⟨hβ, hσ⟩⟩
    · left
      have hαeqβ : α = β := by linarith
      rw [he_perm σ 2, he_perm σ 3, he_perm σ 4] at hSm1
      rw [he_perm σ 1, he_perm σ 2, he_perm σ 3] at hS0
      rw [he_perm σ 1, he_perm σ 2] at hSp1
      exact homogQuartic_roots_ratio hα (Or.inl rfl) hσ2 hσ3 (Or.inr ⟨rfl, hαeqβ.symm⟩)
        hkm1_ne hk0 hSm1 hS0 hSp1
    · left
      rw [he_perm σ 2, he_perm σ 3, he_perm σ 4] at hSm1
      rw [he_perm σ 1, he_perm σ 2, he_perm σ 3] at hS0
      rw [he_perm σ 1, he_perm σ 2] at hSp1
      exact homogQuartic_roots_ratio hα (Or.inl rfl) (hσ 2 (by decide)) (hσ 3 (by decide))
        (Or.inl (hσ 1 (by decide))) hkm1_ne hk0 hSm1 hS0 hSp1
    · right
      rw [he_perm σ 2, he_perm σ 3, he_perm σ 4] at hSm1
      rw [he_perm σ 1, he_perm σ 2, he_perm σ 3] at hS0
      rw [he_perm σ 1, he_perm σ 2] at hSp1
      exact homogQuartic_roots_ratio hβ (Or.inr rfl) (hσ 2 (by decide)) (hσ 3 (by decide))
        (Or.inl (hσ 1 (by decide))) hkm1_ne hk0 hSm1 hS0 hSp1

private lemma choose_two_cast (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
  have h1 : Nat.choose n 2 * 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Even.two_dvd (Nat.even_mul_pred_self n))
  have h2 : (Nat.choose n 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

private lemma choose_three_cast (n : ℕ) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 6 := by
  have h1 : (Nat.choose n 3 : ℝ) * 3 = (Nat.choose n 2 : ℝ) * ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  rw [choose_two_cast] at h1; linarith

private lemma choose_four_cast (n : ℕ) :
    (Nat.choose n 4 : ℝ) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) / 24 := by
  have h1 : (Nat.choose n 4 : ℝ) * 4 = (Nat.choose n 3 : ℝ) * ((n - 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 3
  rw [choose_three_cast] at h1; linarith

private lemma binom_ratio_zero_card_two {m : ℕ} (hm : 2 ≤ m) (w : Fin m → ℝ)
    (hw : ∀ i, w i ≠ 0) :
    let u : Fin m → ℝ := fun i ↦ (w i)⁻¹
    let Q : ℝ := 2 * (∏ i : Fin m, w i) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
    elemSymm m w / (Nat.choose (m + 2) m : ℝ) = Q ∧
    elemSymm (m - 1) w / (Nat.choose (m + 2) (m - 1) : ℝ) = Q * (3 * elemSymmMean 1 u) ∧
    elemSymm (m - 2) w / (Nat.choose (m + 2) (m - 2) : ℝ) = Q * (6 * elemSymmMean 2 u) := by
  dsimp only
  set u : Fin m → ℝ := fun i ↦ (w i)⁻¹
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [elemSymm_self, ← Nat.choose_symm (by omega : m ≤ m + 2),
      show m + 2 - m = 2 by omega, choose_two_cast]; simp; field_simp [hp1, hp2]
  · rw [elemSymm_sub_eq_prod_mul_inv hw (by omega), ← mul_choose_elemSymmMean (by omega : 1 ≤ m) u,
      Nat.choose_one_right, ← Nat.choose_symm (by omega : m - 1 ≤ m + 2),
      show m + 2 - (m - 1) = 3 by omega, choose_three_cast]; simp; field_simp [hm0, hp1, hp2]; ring
  · rw [elemSymm_sub_eq_prod_mul_inv hw hm, ← mul_choose_elemSymmMean hm u, choose_two_cast,
      ← Nat.choose_symm (by omega : m - 2 ≤ m + 2), show m + 2 - (m - 2) = 4 by omega,
      choose_four_cast]; simp; field_simp [hm0, hm1, hp1, hp2]; ring

private lemma binom_ratio_zero_card_one {m : ℕ} (hm : 3 ≤ m) (w : Fin m → ℝ)
    (hw : ∀ i, w i ≠ 0) :
    let u : Fin m → ℝ := fun i ↦ (w i)⁻¹
    let R : ℝ := (∏ i : Fin m, w i) / ((m + 1 : ℕ) : ℝ)
    elemSymm m w / (Nat.choose (m + 1) m : ℝ) = R ∧
    elemSymm (m - 1) w / (Nat.choose (m + 1) (m - 1) : ℝ) = R * (2 * elemSymmMean 1 u) ∧
    elemSymm (m - 2) w / (Nat.choose (m + 1) (m - 2) : ℝ) = R * (3 * elemSymmMean 2 u) ∧
    elemSymm (m - 3) w / (Nat.choose (m + 1) (m - 3) : ℝ) = R * (4 * elemSymmMean 3 u) := by
  dsimp only
  set u : Fin m → ℝ := fun i ↦ (w i)⁻¹
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1' : (m : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [elemSymm_self, ← Nat.choose_symm (by omega : m ≤ m + 1),
      show m + 1 - m = 1 by omega, Nat.choose_one_right]
  · rw [elemSymm_sub_eq_prod_mul_inv hw (by omega), ← mul_choose_elemSymmMean (by omega : 1 ≤ m) u,
      Nat.choose_one_right, ← Nat.choose_symm (by omega : m - 1 ≤ m + 1),
      show m + 1 - (m - 1) = 2 by omega, choose_two_cast]; simp; field_simp [hm0, hp1']
  · rw [elemSymm_sub_eq_prod_mul_inv hw (by omega), ← mul_choose_elemSymmMean (by omega : 2 ≤ m) u,
      choose_two_cast, ← Nat.choose_symm (by omega : m - 2 ≤ m + 1),
      show m + 1 - (m - 2) = 3 by omega, choose_three_cast]; simp; field_simp [hm0, hm1, hp1]; ring
  · rw [elemSymm_sub_eq_prod_mul_inv hw hm, ← mul_choose_elemSymmMean hm u, choose_three_cast,
      ← Nat.choose_symm (by omega : m - 3 ≤ m + 1), show m + 1 - (m - 3) = 4 by omega,
      choose_four_cast]; simp; field_simp [hm0, hm1, hm2, hp1]; ring

private lemma cubic_recip_identity (α β : ℝ) (t : Fin 3 → ℝ) :
    let u1 := 2 * elemSymmMean 1 t + 3 * (α + β) * elemSymmMean 2 t + 4 * α * β * elemSymmMean 3 t
    let u2 := 1 + 2 * (α + β) * elemSymmMean 1 t + 3 * α * β * elemSymmMean 2 t
    let u3 := (α + β) + 2 * α * β * elemSymmMean 1 t
    9 * (u2 ^ 2 - u1 * u3) =
      (3 / 4) * (
        ((1 + α * t 1) * (1 + β * t 2) + (1 + α * t 2) * (1 + β * t 1)) ^ 2 +
        ((1 + α * t 0) * (1 + β * t 2) + (1 + α * t 2) * (1 + β * t 0)) ^ 2 +
        ((1 + α * t 0) * (1 + β * t 1) + (1 + α * t 1) * (1 + β * t 0)) ^ 2 +
        ((t 0 - t 1) * (α + β + 2 * α * β * t 2)) ^ 2 +
        ((t 0 - t 2) * (α + β + 2 * α * β * t 1)) ^ 2 +
        ((t 1 - t 2) * (α + β + 2 * α * β * t 0)) ^ 2
      ) + (1 / 2) * (
        ((t 0 - t 1) * (α - β)) ^ 2 +
        ((t 0 - t 2) * (α - β)) ^ 2 +
        ((t 1 - t 2) * (α - β)) ^ 2
      ) := by
  dsimp only
  obtain ⟨h1, h2, h3⟩ := elemSymm_fin3 t
  have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 1 = 3)
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  have hm1 : elemSymmMean 1 t = (t 0 + t 1 + t 2) / 3 := by rw [elemSymmMean_def, h1, hc31]
  have hm2 : elemSymmMean 2 t = (t 0 * t 1 + t 0 * t 2 + t 1 * t 2) / 3 := by
    rw [elemSymmMean_def, h2, hc32]
  have hm3 : elemSymmMean 3 t = t 0 * t 1 * t 2 := by rw [elemSymmMean_self, Fin.prod_univ_three]
  rw [hm1, hm2, hm3]; ring

private lemma threeTermMean_eq_of_succ_eq_zero (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n)
    {x : Fin n → ℝ} (h0 : elemSymmMean (k + 1) x = 0)
    (heq : threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x = threeTermMean α β k x ^ 2)
    (hk0 : threeTermMean α β k x ≠ 0) :
    (threeTermMean α β k x / threeTermMean α β (k - 1) x = -α ∧
      threeTermMean α β (k + 1) x / threeTermMean α β k x = -α) ∨
    (threeTermMean α β k x / threeTermMean α β (k - 1) x = -β ∧
      threeTermMean α β (k + 1) x / threeTermMean α β k x = -β) := by
  have hkm1_ne : threeTermMean α β (k - 1) x ≠ 0 := fun h ↦
    hk0 (sq_eq_zero_iff.mp (by rw [← heq, h, zero_mul]))
  obtain ⟨y, hy⟩ := exists_roots_elemSymmMean_eq hkn x
  have hy_prod0 : ∏ r : Fin (k + 1), y r = 0 := by
    rw [← elemSymmMean_self, hy (k + 1) le_rfl, h0]
  obtain ⟨Z, w, hZ1, hw_ne, hyw⟩ := exists_nonzero_subtuple y hy_prod0
  have he_w : ∀ j ≤ k + 1, elemSymmMean j x = elemSymm j w / (Nat.choose (k + 1) j : ℝ) :=
    fun j hj ↦ by rw [← hy j hj, elemSymmMean_def, hyw j]
  by_cases hZ3 : 3 ≤ Z.card
  · exfalso
    have hzero_e : ∀ j, k - 1 ≤ j → j ≤ k + 1 → elemSymmMean j x = 0 := fun j hj1 hj2 ↦ by
      have hlt : k + 1 - Z.card < j := by omega
      rw [he_w j hj2, elemSymm_of_gt hlt, zero_div]
    have hSp1_0 : threeTermMean α β (k + 1) x = 0 := by
      rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k + 1), Nat.add_sub_cancel,
        show k + 1 - 2 = k - 1 by omega, h0, hzero_e k (by omega) (by omega),
        hzero_e (k - 1) le_rfl (by omega)]; ring
    rw [hSp1_0, mul_zero] at heq
    exact hk0 (sq_eq_zero_iff.mp heq.symm)
  · rcases (show Z.card = 1 ∨ Z.card = 2 by omega) with hZ1_eq | hZ2_eq
    · have hm_eq : k + 1 - Z.card = k := by omega
      let w' : Fin k → ℝ := w ∘ finCongr hm_eq.symm
      have hw'_ne : ∀ i : Fin k, w' i ≠ 0 := fun i ↦ hw_ne _
      have he_w' : ∀ j ≤ k + 1,
          elemSymmMean j x = elemSymm j w' / (Nat.choose (k + 1) j : ℝ) := fun j hj ↦ by
        rw [he_w j hj, elemSymm_comp_equiv]
      let u : Fin k → ℝ := fun i ↦ (w' i)⁻¹
      let R : ℝ := (∏ i : Fin k, w' i) / ((k + 1 : ℕ) : ℝ)
      have hR_ne : R ≠ 0 := div_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw'_ne i) (Nat.cast_ne_zero.mpr (by omega))
      obtain ⟨hr0, hr1, hr2, hr3⟩ := binom_ratio_zero_card_one hk w' hw'_ne
      obtain ⟨t, ht⟩ := exists_roots_elemSymmMean_eq hk u
      let u1 := 2 * elemSymmMean 1 t + 3 * (α + β) * elemSymmMean 2 t + 4 * α * β * elemSymmMean 3 t
      let u2 := 1 + 2 * (α + β) * elemSymmMean 1 t + 3 * α * β * elemSymmMean 2 t
      let u3 := (α + β) + 2 * α * β * elemSymmMean 1 t
      have hS_m1 : threeTermMean α β (k - 1) x = R * u1 := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k - 1),
          show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega,
          he_w' (k - 1) (by omega), he_w' (k - 2) (by omega), he_w' (k - 3) (by omega),
          hr1, hr2, hr3, ← ht 1 (by omega), ← ht 2 (by omega), ← ht 3 le_rfl]
        dsimp only [R, u1]; ring
      have hS_0 : threeTermMean α β k x = R * u2 := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k),
          he_w' k (by omega), he_w' (k - 1) (by omega), he_w' (k - 2) (by omega),
          hr0, hr1, hr2, ← ht 1 (by omega), ← ht 2 (by omega)]
        dsimp only [R, u2]; ring
      have hS_p1 : threeTermMean α β (k + 1) x = R * u3 := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k + 1),
          Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega,
          h0, he_w' k (by omega), he_w' (k - 1) (by omega), hr0, hr1, ← ht 1 (by omega)]
        dsimp only [R, u3]; ring
      have hu_eq : u2 ^ 2 - u1 * u3 = 0 := by
        have hmul : R ^ 2 * (u2 ^ 2 - u1 * u3) = 0 := by
          calc
            R ^ 2 * (u2 ^ 2 - u1 * u3) = (R * u2) ^ 2 - (R * u1) * (R * u3) := by ring
            _ = threeTermMean α β k x ^ 2 -
                threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x := by
              rw [hS_m1, hS_0, hS_p1]
            _ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hR_ne)
      have hcub := cubic_recip_identity α β t
      change 9 * (u2 ^ 2 - u1 * u3) = _ at hcub
      rw [hu_eq, mul_zero] at hcub
      obtain ⟨hA, hB⟩ := sq_eq_zero_of_add_nonneg hcub.symm
        (mul_nonneg (by norm_num) (by positivity)) (mul_nonneg (by norm_num) (by positivity))
      have hA' := (mul_eq_zero.mp hA).resolve_left (by norm_num : (3 / 4 : ℝ) ≠ 0)
      have hB' := (mul_eq_zero.mp hB).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
      obtain ⟨r1, _⟩ := sq_eq_zero_of_add_nonneg hA' (by positivity) (sq_nonneg _)
      obtain ⟨r2, _⟩ := sq_eq_zero_of_add_nonneg r1 (by positivity) (sq_nonneg _)
      obtain ⟨r3, _⟩ := sq_eq_zero_of_add_nonneg r2 (by positivity) (sq_nonneg _)
      obtain ⟨r4, hs01'⟩ := sq_eq_zero_of_add_nonneg r3 (by positivity) (sq_nonneg _)
      obtain ⟨hs12', hs02'⟩ := sq_eq_zero_of_add_nonneg r4 (sq_nonneg _) (sq_nonneg _)
      obtain ⟨r5, hd12'⟩ := sq_eq_zero_of_add_nonneg hB' (by positivity) (sq_nonneg _)
      obtain ⟨hd01', hd02'⟩ := sq_eq_zero_of_add_nonneg r5 (sq_nonneg _) (sq_nonneg _)
      have hs12 := sq_eq_zero_iff.mp hs12'; have hs02 := sq_eq_zero_iff.mp hs02'
      have hs01 := sq_eq_zero_iff.mp hs01'; have hd01 := sq_eq_zero_iff.mp hd01'
      have hd12 := sq_eq_zero_iff.mp hd12'
      by_cases hαβ : α = β
      · left
        subst hαβ
        have hp12 : (1 + α * t 1) * (1 + α * t 2) = 0 := by linarith
        have hp02 : (1 + α * t 0) * (1 + α * t 2) = 0 := by linarith
        have hp01 : (1 + α * t 0) * (1 + α * t 1) = 0 := by linarith
        have hex_pair : ∃ σ : Fin 3 ≃ Fin 3,
            α ≠ 0 ∧ t (σ 1) = -1 / α ∧ t (σ 2) = -1 / α := by
          rcases mul_eq_zero.mp hp12 with h1 | h2
          · have hα : α ≠ 0 := fun h0 ↦ by simp [h0] at h1
            have ht1 : t 1 = -1 / α := by rw [eq_div_iff hα]; linarith
            rcases mul_eq_zero.mp hp02 with h0 | _
            · exact ⟨Equiv.swap 0 2, hα,
                by rw [show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]; exact ht1,
                by simp only [Fin.isValue, Equiv.swap_apply_right]; rw [eq_div_iff hα]; linarith⟩
            · exact ⟨Equiv.refl _, hα, ht1, by dsimp; rw [eq_div_iff hα]; linarith⟩
          · have hα : α ≠ 0 := fun h0 ↦ by simp [h0] at h2
            have ht2 : t 2 = -1 / α := by rw [eq_div_iff hα]; linarith
            rcases mul_eq_zero.mp hp01 with h0 | _
            · exact ⟨Equiv.swap 0 1, hα,
                by simp only [Fin.isValue, Equiv.swap_apply_right]; rw [eq_div_iff hα]; linarith,
                by rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]; exact ht2⟩
            · exact ⟨Equiv.refl _, hα, by dsimp; rw [eq_div_iff hα]; linarith, ht2⟩
        obtain ⟨σ, hα, ht1, ht2⟩ := hex_pair
        let s : Fin 3 → ℝ := t ∘ σ
        have he_s : ∀ m, elemSymmMean m t = elemSymmMean m s := fun m ↦
          (elemSymmMean_comp_equiv m t σ).symm
        obtain ⟨hs_1, hs_2, _⟩ := elemSymm_fin3 s
        have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 1 = 3)
        have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
        have hs1' : s 1 = -1 / α := ht1; have hs2' : s 2 = -1 / α := ht2
        rw [hS_m1] at hkm1_ne; dsimp only [u1] at hkm1_ne
        rw [he_s 1, he_s 2, he_s 3, elemSymmMean_def, elemSymmMean_def, elemSymmMean_self,
          hs_1, hs_2, Fin.prod_univ_three, hc31, hc32, hs1', hs2'] at hkm1_ne
        rw [hS_0] at hk0; dsimp only [u2] at hk0
        rw [he_s 1, he_s 2, elemSymmMean_def, elemSymmMean_def,
          hs_1, hs_2, hc31, hc32, hs1', hs2'] at hk0
        rw [hS_m1, hS_0, hS_p1]; dsimp only [u1, u2, u3]
        rw [he_s 1, he_s 2, he_s 3, elemSymmMean_def, elemSymmMean_def, elemSymmMean_self,
          hs_1, hs_2, Fin.prod_univ_three, hc31, hc32, hs1', hs2']
        refine ⟨div_eq_of_eq_mul hkm1_ne (by field_simp [hα]; ring),
          div_eq_of_eq_mul hk0 (by field_simp [hα]; ring)⟩
      · have ht01 : t 0 = t 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hd01).resolve_right (sub_ne_zero.mpr hαβ))
        have ht12 : t 1 = t 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hd12).resolve_right (sub_ne_zero.mpr hαβ))
        have ht_const : t = fun _ : Fin 3 ↦ t 0 :=
          funext fun r ↦ by fin_cases r <;> simp [ht01, ht12]
        have hprod0 : (1 + α * t 0) * (1 + β * t 0) = 0 := by rw [← ht12, ← ht01] at hs12; linarith
        have hm_c : ∀ m ≤ 3, elemSymmMean m t = (t 0) ^ m := fun m hm ↦ by
          rw [ht_const, elemSymmMean_const hm (t 0)]
        rw [hS_m1, hS_0, hS_p1]; dsimp only [u1, u2, u3]
        rw [hm_c 1 (by omega), hm_c 2 (by omega), hm_c 3 le_rfl]
        rcases mul_eq_zero.mp hprod0 with hA | hB
        · left
          have hα : α ≠ 0 := fun h0 ↦ by simp [h0] at hA
          have ht0_eq : t 0 = -1 / α := by rw [eq_div_iff hα]; linarith
          rw [hS_m1] at hkm1_ne; dsimp only [u1] at hkm1_ne
          rw [hm_c 1 (by omega), hm_c 2 (by omega), hm_c 3 le_rfl, ht0_eq] at hkm1_ne
          rw [hS_0] at hk0; dsimp only [u2] at hk0
          rw [hm_c 1 (by omega), hm_c 2 (by omega), ht0_eq] at hk0
          rw [ht0_eq]
          refine ⟨div_eq_of_eq_mul hkm1_ne (by field_simp [hα]; ring),
            div_eq_of_eq_mul hk0 (by field_simp [hα]; ring)⟩
        · right
          have hβ : β ≠ 0 := fun h0 ↦ by simp [h0] at hB
          have ht0_eq : t 0 = -1 / β := by rw [eq_div_iff hβ]; linarith
          rw [hS_m1] at hkm1_ne; dsimp only [u1] at hkm1_ne
          rw [hm_c 1 (by omega), hm_c 2 (by omega), hm_c 3 le_rfl, ht0_eq] at hkm1_ne
          rw [hS_0] at hk0; dsimp only [u2] at hk0
          rw [hm_c 1 (by omega), hm_c 2 (by omega), ht0_eq] at hk0
          rw [ht0_eq]
          refine ⟨div_eq_of_eq_mul hkm1_ne (by field_simp [hβ]; ring),
            div_eq_of_eq_mul hk0 (by field_simp [hβ]; ring)⟩
    · have hm_eq : k + 1 - Z.card = k - 1 := by omega
      let w' : Fin (k - 1) → ℝ := w ∘ finCongr hm_eq.symm
      have hw'_ne : ∀ i : Fin (k - 1), w' i ≠ 0 := fun i ↦ hw_ne _
      have he_w' : ∀ j ≤ k + 1,
          elemSymmMean j x = elemSymm j w' / (Nat.choose (k + 1) j : ℝ) := fun j hj ↦ by
        rw [he_w j hj, elemSymm_comp_equiv]
      let u : Fin (k - 1) → ℝ := fun i ↦ (w' i)⁻¹
      let Q : ℝ := 2 * (∏ i : Fin (k - 1), w' i) /
        (((k - 1 + 2 : ℕ) : ℝ) * ((k - 1 + 1 : ℕ) : ℝ))
      have hQ_ne : Q ≠ 0 := div_ne_zero
        (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw'_ne i))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
      obtain ⟨hq0, hq1, hq2⟩ := binom_ratio_zero_card_two (by omega : 2 ≤ k - 1) w' hw'_ne
      have hk_rew : k - 1 + 2 = k + 1 := by omega
      have hk2 : k - 2 = k - 1 - 1 := by omega
      have he_0 : elemSymmMean k x = 0 := by
        rw [he_w' k (by omega), elemSymm_of_gt (by omega : k - 1 < k), zero_div]
      have hS_m1 : threeTermMean α β (k - 1) x =
          Q * (1 + 3 * (α + β) * elemSymmMean 1 u + 6 * α * β * elemSymmMean 2 u) := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k - 1), he_w' (k - 1) (by omega),
          he_w' (k - 1 - 1) (by omega), he_w' (k - 1 - 2) (by omega), ← hk_rew, hq0, hq1, hq2]
        dsimp only [Q, u]; ring
      have hS_0 : threeTermMean α β k x = Q * ((α + β) + 3 * α * β * elemSymmMean 1 u) := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k), he_0, he_w' (k - 1) (by omega), hk2,
          he_w' (k - 1 - 1) (by omega), ← hk_rew, hq0, hq1]; dsimp only [Q, u]; ring
      have hS_p1 : threeTermMean α β (k + 1) x = Q * (α * β) := by
        rw [threeTermMean_of_two_le α β (by omega : 2 ≤ k + 1), Nat.add_sub_cancel,
          show k + 1 - 2 = k - 1 by omega, h0, he_0, he_w' (k - 1) (by omega), ← hk_rew, hq0]
        dsimp only [Q]; ring
      have hQ_eq : ((α + β) + 3 * α * β * elemSymmMean 1 u) ^ 2 -
          (1 + 3 * (α + β) * elemSymmMean 1 u + 6 * α * β * elemSymmMean 2 u) * (α * β) = 0 := by
        have hmul : Q ^ 2 * (((α + β) + 3 * α * β * elemSymmMean 1 u) ^ 2 -
            (1 + 3 * (α + β) * elemSymmMean 1 u + 6 * α * β * elemSymmMean 2 u) * (α * β)) = 0 := by
          calc
            _ = threeTermMean α β k x ^ 2 -
                threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x := by
              rw [hS_m1, hS_0, hS_p1]; ring
            _ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hQ_ne)
      have hnewt : 0 ≤ elemSymmMean 1 u ^ 2 - elemSymmMean 2 u := by
        have hn := elemSymmMean_mul_le_sq (k := 1) le_rfl (fun i : Fin (k - 1) ↦ (w' i)⁻¹)
        rw [Nat.sub_self, elemSymmMean_zero, one_mul] at hn; exact sub_nonneg.mpr hn
      have hdecomp : ((α + β) + 3 * α * β * elemSymmMean 1 u) ^ 2 -
            (1 + 3 * (α + β) * elemSymmMean 1 u + 6 * α * β * elemSymmMean 2 u) * (α * β) =
          (α + β / 2 + (3 / 2) * α * β * elemSymmMean 1 u) ^ 2 +
            (3 / 4) * (β + α * β * elemSymmMean 1 u) ^ 2 +
            6 * (α * β) ^ 2 * (elemSymmMean 1 u ^ 2 - elemSymmMean 2 u) := by ring
      rw [hdecomp] at hQ_eq
      obtain ⟨h12, h3⟩ := sq_eq_zero_of_add_nonneg hQ_eq (by positivity) (by positivity)
      obtain ⟨h1', h2'⟩ := sq_eq_zero_of_add_nonneg h12 (sq_nonneg _) (by positivity)
      have hlin1 := sq_eq_zero_iff.mp h1'
      have hlin2 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp h2').resolve_left (by norm_num : (3 / 4 : ℝ) ≠ 0))
      have hαβ : α = β := by linarith only [hlin1, hlin2]
      subst hαβ
      have hα_ne : α ≠ 0 := fun h0 ↦ hk0 (by rw [hS_0, h0]; ring)
      have he1_eq : elemSymmMean 1 u = -1 / α := by
        have h1 : α * (1 + α * elemSymmMean 1 u) = 0 := by linarith only [hlin2]
        have h2 := (mul_eq_zero.mp h1).resolve_left hα_ne
        rw [eq_div_iff hα_ne]; linarith only [h2]
      have he2_eq : elemSymmMean 2 u = elemSymmMean 1 u ^ 2 := by
        have h4 : 6 * (α * α) ^ 2 ≠ 0 := by positivity
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h4)).symm
      rw [he1_eq] at he2_eq; left
      rw [hS_m1, he1_eq, he2_eq] at hkm1_ne; rw [hS_0, he1_eq] at hk0
      rw [hS_m1, hS_0, hS_p1, he1_eq, he2_eq]
      generalize Q = q at hkm1_ne hk0 ⊢
      refine ⟨div_eq_of_eq_mul hkm1_ne (by field_simp [hα_ne]; ring),
        div_eq_of_eq_mul hk0 (by field_simp [hα_ne]; ring)⟩

/-- Exact equality characterization for the three-term Newton-Maclaurin inequality
`\eqref{e1.3}` (`3 ≤ k`, `k + 1 ≤ n`): `S_{k - 1}(x) S_{k + 1}(x) = S_k(x)^2` holds if and only
if all coordinates of `x` are equal, both sides vanish simultaneously, or `S_{k - 1}(x)` and
`S_k(x)` are nonzero with common ratio `-α` or `-β`. -/
theorem threeTermMean_mul_eq_sq_iff (α β : ℝ) {k n : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n)
    (x : Fin n → ℝ) :
    threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x = threeTermMean α β k x ^ 2 ↔
      (∀ i j : Fin n, x i = x j) ∨
      (threeTermMean α β k x = 0 ∧
        threeTermMean α β (k - 1) x * threeTermMean α β (k + 1) x = 0) ∨
      (threeTermMean α β (k - 1) x ≠ 0 ∧ threeTermMean α β k x ≠ 0 ∧
        ((threeTermMean α β k x / threeTermMean α β (k - 1) x = -α ∧
          threeTermMean α β (k + 1) x / threeTermMean α β k x = -α) ∨
         (threeTermMean α β k x / threeTermMean α β (k - 1) x = -β ∧
          threeTermMean α β (k + 1) x / threeTermMean α β k x = -β))) := by
  constructor
  · intro heq
    by_cases hconst : ∀ i j : Fin n, x i = x j; · exact Or.inl hconst
    by_cases hk0 : threeTermMean α β k x = 0
    · exact Or.inr (Or.inl ⟨hk0, by rw [heq, hk0]; ring⟩)
    right; right
    have hkm1_ne : threeTermMean α β (k - 1) x ≠ 0 := fun h0 ↦
      hk0 (sq_eq_zero_iff.mp (by rw [← heq, h0, zero_mul]))
    refine ⟨hkm1_ne, hk0, ?_⟩
    by_cases hne : elemSymmMean (k + 1) x ≠ 0
    · exact (threeTermMean_eq_of_succ_ne_zero α β hk hkn hne heq hk0).resolve_left hconst
    · push Not at hne; exact threeTermMean_eq_of_succ_eq_zero α β hk hkn hne heq hk0
  · rintro (hconst | ⟨hk0, hprod0⟩ | ⟨hkm1, hk0, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩)
    · set c : ℝ := x ⟨0, by omega⟩
      have hx : x = fun _ : Fin n ↦ c := funext fun i ↦ hconst i ⟨0, by omega⟩
      rw [hx, threeTermMean_const α β (by omega : 2 ≤ k - 1) (by omega) c,
        threeTermMean_const α β (by omega : 2 ≤ k) (by omega) c,
        threeTermMean_const α β (by omega : 2 ≤ k + 1) hkn c]
      have hexp : k - 1 - 2 + (k + 1 - 2) = (k - 2) * 2 := by omega
      rw [← mul_assoc ((c + α) * (c + β) * c ^ (k - 1 - 2)),
        mul_comm ((c + α) * (c + β) * c ^ (k - 1 - 2)) ((c + α) * (c + β)),
        ← mul_assoc ((c + α) * (c + β)), mul_assoc ((c + α) * (c + β) * ((c + α) * (c + β))),
        ← pow_add, hexp, pow_mul]; ring
    · rw [hprod0, hk0]; ring
    · rw [(div_eq_iff hk0).mp hr2, (div_eq_iff hkm1).mp hr1]; ring
    · rw [(div_eq_iff hk0).mp hr2, (div_eq_iff hkm1).mp hr1]; ring

/-- Non-constant, nonzero equality counterexample to the literal equal-parameter ratio
`-α = -β` in `\eqref{e1.4}`: for `x = ![0, -1, -1, -1]`, `α = 1`, `β = 2`, and `k = 3`,
equality holds with nonzero sides, distinct coordinates, and common ratio `-1 = -α ≠ -β`. -/
theorem threeTermMean_eq_ratio_counterexample :
    let x : Fin 4 → ℝ := ![0, -1, -1, -1]
    threeTermMean 1 2 2 x * threeTermMean 1 2 4 x = threeTermMean 1 2 3 x ^ 2 ∧
    threeTermMean 1 2 2 x ≠ 0 ∧ threeTermMean 1 2 3 x ≠ 0 ∧ x 0 ≠ x 1 ∧
    threeTermMean 1 2 3 x / threeTermMean 1 2 2 x = -1 ∧
    threeTermMean 1 2 4 x / threeTermMean 1 2 3 x = -1 := by
  intro x
  obtain ⟨h1, h2, h3, h4⟩ := elemSymmMean_fin4 x
  have hvals : x 0 = 0 ∧ x 1 = -1 ∧ x 2 = -1 ∧ x 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at h1 h2 h3 h4
  simp only [threeTermMean_of_two_le 1 2 (le_rfl : 2 ≤ 2),
    threeTermMean_of_two_le 1 2 (by omega : 2 ≤ 3),
    threeTermMean_of_two_le 1 2 (by omega : 2 ≤ 4),
    Nat.sub_self, elemSymmMean_zero, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
    show 4 - 1 = 3 by omega, h1, h2, h3, h4, hvals.1, hvals.2.1]
  norm_num

/-- Collapsed equal-parameter equality case: when `α = β`, `3 ≤ k`, `k + 1 ≤ n`,
and `n - 2` coordinates outside a 2-element subset `T` equal `-α` with `S_{k - 1}(x) ≠ 0` and
`S_k(x) ≠ 0`, both ratios `S_k(x) / S_{k - 1}(x)` and `S_{k + 1}(x) / S_k(x)` equal `-α`. -/
theorem threeTermMean_remark_equal_params_ratio (α : ℝ) {k n : ℕ} (hk : 3 ≤ k)
    (hkn : k + 1 ≤ n) {T : Finset (Fin n)} (hT : T.card = 2) {x : Fin n → ℝ}
    (hx : ∀ i ∉ T, x i = -α) (hkm1 : threeTermMean α α (k - 1) x ≠ 0)
    (hk0 : threeTermMean α α k x ≠ 0) :
    threeTermMean α α k x / threeTermMean α α (k - 1) x = -α ∧
      threeTermMean α α (k + 1) x / threeTermMean α α k x = -α := by
  have hev : ∀ m, 2 ≤ m → m ≤ n → threeTermMean α α m x =
      (-α) ^ (m - 2) * (∏ i ∈ T, (x i + α)) / (Nat.choose n 2 : ℝ) := fun m hm2 hmn ↦ by
    rw [← binomSymmMean_two_eq_threeTermMean]
    exact binomSymmMean_eq_of_compl_eq_neg α hm2 hmn hT hx
  have hev_m1 := hev (k - 1) (by omega) (by omega)
  have hev_0 := hev k (by omega) (by omega)
  have hev_p1 := hev (k + 1) (by omega) hkn
  rw [hev_m1] at hkm1; rw [hev_0] at hk0; rw [hev_m1, hev_0, hev_p1]
  have hcn : (Nat.choose n 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h1 : (-α) ^ (k - 2) * (∏ i ∈ T, (x i + α)) / (Nat.choose n 2 : ℝ) =
      -α * ((-α) ^ (k - 1 - 2) * (∏ i ∈ T, (x i + α)) / (Nat.choose n 2 : ℝ)) := by
    rw [show k - 2 = (k - 1 - 2) + 1 by omega, pow_succ']; field_simp [hcn]
  have h2 : (-α) ^ (k + 1 - 2) * (∏ i ∈ T, (x i + α)) / (Nat.choose n 2 : ℝ) =
      -α * ((-α) ^ (k - 2) * (∏ i ∈ T, (x i + α)) / (Nat.choose n 2 : ℝ)) := by
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']; field_simp [hcn]
  exact ⟨div_eq_of_eq_mul hkm1 h1, div_eq_of_eq_mul hk0 h2⟩

/-! ### 4. Low-degree log-concavity, Maclaurin chain, Corollary 4, and non-vacuity -/

/-- Low-degree log-concavity `\eqref{e2.5}` for `m = 1` and `m = 2`:
when `0 ≤ α`, `0 ≤ β`, `2 ≤ n`, `0 ≤ E_1(x)`, and `0 ≤ E_2(x)`,
`S_{m - 1}(x) S_{m + 1}(x) ≤ S_m(x)^2`. -/
theorem threeTermMean_two_mul_le_sq {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {n m : ℕ}
    (_hn : 2 ≤ n) {x : Fin n → ℝ} (he1 : 0 ≤ elemSymmMean 1 x) (he2 : 0 ≤ elemSymmMean 2 x)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    threeTermMean α β (m - 1) x * threeTermMean α β (m + 1) x ≤ threeTermMean α β m x ^ 2 := by
  have hnewt1 : elemSymmMean 2 x ≤ elemSymmMean 1 x ^ 2 := by
    simpa only [Nat.sub_self, elemSymmMean_zero, one_mul] using
      elemSymmMean_mul_le_sq (k := 1) le_rfl x
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · simp only [Nat.sub_self, threeTermMean_zero, one_mul, threeTermMean_one,
      threeTermMean_of_two_le α β (by omega : 2 ≤ 1 + 1), Nat.add_sub_cancel, elemSymmMean_zero]
    have h1 : 0 ≤ elemSymmMean 1 x ^ 2 - elemSymmMean 2 x := by linarith
    have h2 : 0 ≤ (α + β) * elemSymmMean 1 x + (α ^ 2 + α * β + β ^ 2) := by positivity
    linarith [show (elemSymmMean 1 x + (α + β)) ^ 2 -
        (elemSymmMean 2 x + (α + β) * elemSymmMean 1 x + α * β) =
      (elemSymmMean 1 x ^ 2 - elemSymmMean 2 x) +
        ((α + β) * elemSymmMean 1 x + (α ^ 2 + α * β + β ^ 2)) by ring]
  · simp only [show 2 - 1 = 1 by omega, threeTermMean_one,
      threeTermMean_of_two_le α β (by omega : 2 ≤ 2),
      threeTermMean_of_two_le α β (by omega : 2 ≤ 2 + 1), Nat.sub_self, elemSymmMean_zero,
      mul_one, show 2 + 1 - 1 = 2 by omega]
    have hnewt2 : elemSymmMean 1 x * elemSymmMean 3 x ≤ elemSymmMean 2 x ^ 2 := by
      simpa only [show 2 - 1 = 1 by omega] using elemSymmMean_mul_le_sq (k := 2) (by omega) x
    have he3_le : elemSymmMean 3 x ≤ elemSymmMean 1 x * elemSymmMean 2 x := by
      rcases eq_or_lt_of_le he1 with he1_zero | he1_pos
      · have he2_zero : elemSymmMean 2 x = 0 := by nlinarith
        have he3_zero : elemSymmMean 3 x = 0 :=
          elemSymmMean_eq_zero_of_adj_eq_zero (q := 1) le_rfl he1_zero.symm he2_zero 3 (by omega)
        rw [he3_zero, ← he1_zero, zero_mul]
      · have hmul : elemSymmMean 1 x * elemSymmMean 3 x ≤
            elemSymmMean 1 x * (elemSymmMean 1 x * elemSymmMean 2 x) := by
          calc
            _ ≤ elemSymmMean 2 x ^ 2 := hnewt2
            _ = elemSymmMean 2 x * elemSymmMean 2 x := sq _
            _ ≤ elemSymmMean 1 x ^ 2 * elemSymmMean 2 x := mul_le_mul_of_nonneg_right hnewt1 he2
            _ = elemSymmMean 1 x * (elemSymmMean 1 x * elemSymmMean 2 x) := by ring
        exact le_of_mul_le_mul_left hmul he1_pos
    have ht1 : 0 ≤ elemSymmMean 2 x ^ 2 - elemSymmMean 1 x * elemSymmMean 3 x := by linarith
    have ht2 : 0 ≤ (α + β) * (elemSymmMean 1 x * elemSymmMean 2 x - elemSymmMean 3 x) :=
      mul_nonneg (by positivity) (by linarith)
    have ht3 : 0 ≤ (α ^ 2 + β ^ 2) * (elemSymmMean 1 x ^ 2 - elemSymmMean 2 x) :=
      mul_nonneg (by positivity) (by linarith)
    have ht4 : 0 ≤ α * β * elemSymmMean 1 x ^ 2 + α * β * (α + β) * elemSymmMean 1 x +
        (α * β) ^ 2 := by positivity
    linarith [show (elemSymmMean 2 x + (α + β) * elemSymmMean 1 x + α * β) ^ 2 -
        (elemSymmMean 1 x + (α + β)) *
          (elemSymmMean 3 x + (α + β) * elemSymmMean 2 x + α * β * elemSymmMean 1 x) =
      (elemSymmMean 2 x ^ 2 - elemSymmMean 1 x * elemSymmMean 3 x) +
        (α + β) * (elemSymmMean 1 x * elemSymmMean 2 x - elemSymmMean 3 x) +
        (α ^ 2 + β ^ 2) * (elemSymmMean 1 x ^ 2 - elemSymmMean 2 x) +
        (α * β * elemSymmMean 1 x ^ 2 + α * β * (α + β) * elemSymmMean 1 x + (α * β) ^ 2) by ring]

/-- Three-term Maclaurin power-mean chain `\eqref{e1.5}`:
when `0 ≤ α`, `0 ≤ β`, `2 ≤ k ≤ n`, `0 ≤ E_1(x)`, `0 ≤ E_2(x)`, and `0 ≤ S_m(x)` for all
`3 ≤ m ≤ k`, we have `S_j(x)^{1/j} ≤ S_i(x)^{1/i}` for every `1 ≤ i ≤ j ≤ k`. -/
theorem threeTermMean_rpow_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) {x : Fin n → ℝ} (he1 : 0 ≤ elemSymmMean 1 x) (he2 : 0 ≤ elemSymmMean 2 x)
    (hS : ∀ m, 3 ≤ m → m ≤ k → 0 ≤ threeTermMean α β m x)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    threeTermMean α β j x ^ (1 / (j : ℝ)) ≤ threeTermMean α β i x ^ (1 / (i : ℝ)) := by
  have hn2 : 2 ≤ n := hk.trans hkn
  have hnonneg_all : ∀ m, 1 ≤ m → m ≤ k → 0 ≤ threeTermMean α β m x := fun m hm1 hmk ↦ by
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · rw [threeTermMean_one]; linarith
    · rw [threeTermMean_of_two_le α β le_rfl]; simp only [Nat.sub_self, elemSymmMean_zero, mul_one]
      positivity
    · exact hS m hm3 hmk
  refine rpow_inv_le_of_logConcave (M := fun m ↦ threeTermMean α β m x)
    (threeTermMean_zero α β x) hnonneg_all
    (fun m hm1 hmk ↦ if hm3 : 3 ≤ m then threeTermMean_mul_le_sq α β hm3 (by omega) x else
      threeTermMean_two_mul_le_sq hα hβ hn2 he1 he2 hm1 (by omega))
    (fun q hq1 hqk hprev hq0 hq10 r hqr hrk ↦ ?_) i j hi hij hjk
  rcases (show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | hq3
  · rw [threeTermMean_one] at hq0
    have he1_zero : elemSymmMean 1 x = 0 := by linarith
    have hα_zero : α = 0 := by linarith
    have hβ_zero : β = 0 := by linarith
    rw [hα_zero, hβ_zero, threeTermMean_zero_zero] at hq10 ⊢
    exact elemSymmMean_eq_zero_of_adj_eq_zero le_rfl he1_zero hq10 r hqr
  · have hq0' := hq0
    rw [threeTermMean_of_two_le α β le_rfl] at hq0'
    simp only [Nat.sub_self, elemSymmMean_zero, mul_one] at hq0'
    have he2_zero : elemSymmMean 2 x = 0 := by nlinarith
    have hαβ_e1 : (α + β) * elemSymmMean 1 x = 0 := by nlinarith
    have hαβ_zero : α * β = 0 := by nlinarith
    rw [threeTermMean_of_two_le α β (by omega : 2 ≤ 2 + 1)] at hq10
    simp only [Nat.add_sub_cancel, show 2 + 1 - 2 = 1 by omega, he2_zero, mul_zero,
      add_zero] at hq10
    have he3_zero : elemSymmMean 3 x = 0 := by nlinarith
    have he_all0 : ∀ s, 2 ≤ s → elemSymmMean s x = 0 :=
      elemSymmMean_eq_zero_of_adj_eq_zero (q := 2) (by omega) he2_zero he3_zero
    by_cases hr2 : r = 2; · subst hr2; exact hq0
    by_cases hr3 : r = 3
    · rw [hr3, threeTermMean_of_two_le α β (by omega : 2 ≤ 3)]
      simp only [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, he3_zero, he2_zero,
        mul_zero, add_zero, zero_add]; nlinarith
    · rw [threeTermMean_of_two_le α β (by omega : 2 ≤ r), he_all0 r (by omega),
        he_all0 (r - 1) (by omega), he_all0 (r - 2) (by omega)]; ring
  · exact threeTermMean_eq_zero_of_adj_eq_zero hq3 ⟨q - 1, by omega, by omega, hprev⟩ hq0 hq10 r hqr
      (hrk.trans hkn)

/-- Cross-product comparison (`\label{cor4}` with endpoint nonnegativity guard):
for `3 ≤ l < k ≤ n`, if `S_q(x) ≥ 0` for all `l ≤ q < k` and
`k = l + 1 ∨ 0 ≤ S_{l - 1}(x) ∨ 0 ≤ S_k(x)`, then
`S_{l - 1}(x) S_k(x) ≤ S_l(x) S_{k - 1}(x)`. -/
theorem threeTermMean_mul_ge_of_nonneg (α β : ℝ) {l k n : ℕ} (hl : 3 ≤ l) (hlk : l < k)
    (hkn : k ≤ n) {x : Fin n → ℝ}
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ threeTermMean α β q x)
    (hend : k = l + 1 ∨ 0 ≤ threeTermMean α β (l - 1) x ∨ 0 ≤ threeTermMean α β k x) :
    threeTermMean α β (l - 1) x * threeTermMean α β k x ≤
      threeTermMean α β l x * threeTermMean α β (k - 1) x :=
  mul_ge_of_logConcave (M := fun q ↦ threeTermMean α β q x) (by omega : 1 ≤ l) hlk hnonneg
    (fun q hql hqk ↦ threeTermMean_mul_le_sq α β (by omega) (by omega) x)
    (fun q hql hqk hprev hq0 hq1 ↦
      threeTermMean_eq_zero_of_adj_eq_zero (by omega) ⟨q - 1, by omega, by omega, hprev⟩
        hq0 hq1 k (by omega) hkn)
    hend

/-- Counterexample showing the necessity of the endpoint sign guard in `\label{cor4}` when
`k ≥ l + 2`: for `x = ![-10, -10, -10, 6, 10]`, `α = 0`, `β = 0`, `l = 3`, and `k = 5`, both
`S_3(x)` and `S_4(x)` are nonnegative, yet `S_3(x) S_4(x) < S_2(x) S_5(x)`. -/
theorem threeTermMean_cor4_endpoint_sign_counterexample :
    let x : Fin 5 → ℝ := ![-10, -10, -10, 6, 10]
    0 ≤ threeTermMean 0 0 3 x ∧ 0 ≤ threeTermMean 0 0 4 x ∧
      threeTermMean 0 0 3 x * threeTermMean 0 0 4 x <
        threeTermMean 0 0 2 x * threeTermMean 0 0 5 x := by
  intro x
  let t : Fin 3 → ℝ := fun i ↦ x i.succ.succ
  obtain ⟨ht1, ht2, ht3⟩ := elemSymm_fin3 t
  have ht_val : t 0 = -10 ∧ t 1 = 6 ∧ t 2 = 10 := ⟨rfl, rfl, rfl⟩
  rw [ht_val.1, ht_val.2.1, ht_val.2.2] at ht1 ht2 ht3
  have hx01 : x 0 = -10 ∧ x 1 = -10 := ⟨rfl, rfl⟩
  have he2 : elemSymm 2 x = -120 := by
    have h := elemSymm_pair_tail (n := 3) (k := 2) le_rfl x
    simp only [show 2 - 1 = 1 by omega, Nat.sub_self, elemSymm_zero, mul_one] at h
    rw [h, ht2, ht1, hx01.1, hx01.2]; norm_num
  have he3 : elemSymm 3 x = 2000 := by
    have h := elemSymm_pair_tail (n := 3) (k := 3) (by omega) x
    simp only [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega] at h
    rw [h, ht3, ht2, ht1, hx01.1, hx01.2]; norm_num
  have he4 : elemSymm 4 x = 2000 := by
    have h := elemSymm_pair_tail (n := 3) (k := 4) (by omega) x
    simp only [show 4 - 1 = 3 by omega, show 4 - 2 = 2 by omega,
      elemSymm_of_gt (by omega : 3 < 4), zero_add] at h
    rw [h, ht3, ht2, hx01.1, hx01.2]; norm_num
  have hc52 : (Nat.choose 5 2 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 2 = 10)
  have hc53 : (Nat.choose 5 3 : ℝ) = 10 := by exact_mod_cast (by decide : Nat.choose 5 3 = 10)
  have hc54 : (Nat.choose 5 4 : ℝ) = 5 := by exact_mod_cast (by decide : Nat.choose 5 4 = 5)
  simp only [threeTermMean_zero_zero]
  rw [elemSymmMean_self, Fin.prod_univ_five]
  simp only [elemSymmMean_def, he2, he3, he4, hc52, hc53, hc54]
  norm_num [x]

/-- Non-degenerate joint witness on `Fin 5` (`x = ![1, 2, 3, 4, 5]`, `α = 1`, `β = 2`) satisfying
all hypotheses of the three-term log-concavity, Maclaurin power-mean chain, and cross-product
theorems simultaneously with pairwise distinct coordinates and strict positivity. -/
theorem threeTermMean_joint_nonvacuity :
    let x : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
    (∀ i j : Fin 5, i ≠ j → x i ≠ x j) ∧
    (0 ≤ elemSymmMean 1 x ∧ 0 ≤ elemSymmMean 2 x) ∧
    (∀ m, 1 ≤ m → m ≤ 5 → 0 < threeTermMean 1 2 m x) ∧
    threeTermMean 1 2 2 x * threeTermMean 1 2 4 x < threeTermMean 1 2 3 x ^ 2 ∧
    threeTermMean 1 2 4 x ^ (1 / (4 : ℝ)) ≤ threeTermMean 1 2 3 x ^ (1 / (3 : ℝ)) ∧
    threeTermMean 1 2 2 x * threeTermMean 1 2 5 x ≤
      threeTermMean 1 2 3 x * threeTermMean 1 2 4 x := by
  intro x
  have hx_pos : ∀ i : Fin 5, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hdistinct : ∀ i j : Fin 5, i ≠ j → x i ≠ x j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have he_pos : ∀ m ≤ 5, 0 < elemSymmMean m x := fun m hm ↦ elemSymmMean_pos hm hx_pos
  have hS_pos : ∀ m, 1 ≤ m → m ≤ 5 → 0 < threeTermMean 1 2 m x := fun m hm1 hm5 ↦ by
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · rw [threeTermMean_one]; linarith [he_pos 1 (by omega)]
    · rw [threeTermMean_of_two_le 1 2 (by omega)]
      have h1 := he_pos m hm5; have h2 := he_pos (m - 1) (by omega)
      have h3 := he_pos (m - 2) (by omega); positivity
  have hstrict : threeTermMean 1 2 2 x * threeTermMean 1 2 4 x < threeTermMean 1 2 3 x ^ 2 := by
    refine lt_of_le_of_ne (threeTermMean_mul_le_sq 1 2 le_rfl (by omega) x) fun heq ↦ ?_
    rcases (threeTermMean_mul_eq_sq_iff 1 2 le_rfl (by omega) x).mp heq with
      hconst | ⟨h30, _⟩ | ⟨_, _, ⟨hr1, _⟩ | ⟨hr1, _⟩⟩
    · exact hdistinct 0 1 (by decide) (hconst 0 1)
    · exact (hS_pos 3 (by omega) (by omega)).ne' h30
    · have := div_pos (hS_pos 3 (by omega) (by omega)) (hS_pos 2 (by omega) (by omega)); linarith
    · have := div_pos (hS_pos 3 (by omega) (by omega)) (hS_pos 2 (by omega) (by omega)); linarith
  have hS_nn : ∀ m, 3 ≤ m → m ≤ 5 → 0 ≤ threeTermMean 1 2 m x := fun m hm3 hm5 ↦
    (hS_pos m (by omega) hm5).le
  exact ⟨hdistinct, ⟨(he_pos 1 (by omega)).le, (he_pos 2 (by omega)).le⟩, hS_pos, hstrict,
    threeTermMean_rpow_le (by norm_num) (by norm_num) (k := 4) (by omega) (by omega)
      (he_pos 1 (by omega)).le (he_pos 2 (by omega)).le (fun m hm3 hm5 ↦ hS_nn m hm3 (by omega))
      (by omega) (by omega) le_rfl,
    threeTermMean_mul_ge_of_nonneg 1 2 (l := 3) (k := 5) le_rfl (by omega) le_rfl
      (fun q hq3 hq5 ↦ hS_nn q hq3 (by omega))
      (Or.inr (Or.inl (hS_pos 2 (by omega) (by omega)).le))⟩

end Papers.arxiv_2410_13913

end
