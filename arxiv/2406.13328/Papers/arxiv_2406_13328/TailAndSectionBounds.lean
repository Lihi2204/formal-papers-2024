module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import PaperLib.Analysis.UnivalentFunctions.Rogosinski
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2406_13328.CoeffBounds
import Papers.arxiv_2406_13328.SubordinationBounds

/-!
# Tail Series Monotonicity, Tail Remainder Bounds, Rogosinski, and Derivative Ratio Bounds

Formalization of Section 2 results `\label{lemma2.3}` (monotonicity of $S_1, S_2$),
`\eqref{2.4}`--`\eqref{2.7}` (tail bounds for $\sigma_n$, $\sigma_n'$, $\sigma_n''$),
`\label{rog}` (Rogosinski's theorem), and `\label{lemma2.03}` (derivative ratio estimate for
sections in $\mathcal{G}$) from *"Radii for sections of functions convex in one direction"*
(`arXiv:2406.13328`), together with a disproof of `\eqref{2.4}`--`\eqref{2.7}` for $\alpha = 4$.

## Main declarations

- `Papers.arxiv_2406_13328.tailSeriesS1`, `Papers.arxiv_2406_13328.tailSeriesS2`
- `Papers.arxiv_2406_13328.antitoneOn_tailSeriesS1`,
  `Papers.arxiv_2406_13328.antitoneOn_tailSeriesS2`,
  `Papers.arxiv_2406_13328.strictAntiOn_tailSeriesS1`,
  `Papers.arxiv_2406_13328.strictAntiOn_tailSeriesS2` (Lemma 2.3)
- `Papers.arxiv_2406_13328.norm_tailRemainder_le` (`\eqref{2.4}`),
  `Papers.arxiv_2406_13328.norm_deriv_tailRemainder_le` (`\eqref{2.6}`),
  `Papers.arxiv_2406_13328.norm_deriv_deriv_tailRemainder_le` (`\eqref{2.7}`)
- `Papers.arxiv_2406_13328.not_tailRemainder_bounds_extremalTwo_four` ($\alpha = 4$ disproof)
- `Papers.arxiv_2406_13328.rogosinski_sum_norm_taylorCoeffZero_sq_le`
- `Papers.arxiv_2406_13328.norm_deriv_sectionPoly_div_deriv_sub_one_le`

## Source correspondence

In `maing.tex`:
- Section 2 (`\label{lemma2.3}`, `maing.tex:117-131`): `tailSeriesS1`, `tailSeriesS2`,
  `antitoneOn_tailSeriesS1`, `antitoneOn_tailSeriesS2`, `strictAntiOn_tailSeriesS1`,
  `strictAntiOn_tailSeriesS2`.
- Section 2 (`\eqref{2.4}`, `\eqref{2.6}`, `\eqref{2.7}`, `maing.tex:133-148`):
  `norm_tailRemainder_le`, `norm_deriv_tailRemainder_le`,
  `norm_deriv_deriv_tailRemainder_le`.
- Section 2 (`\label{rog}`, `maing.tex:150-153`): `rogosinski_sum_norm_taylorCoeffZero_sq_le`.
- Section 2 (`\label{lemma2.03}`, `maing.tex:156-159`):
  `norm_deriv_sectionPoly_div_deriv_sub_one_le`.

## Formalization Notes

Lemma 2.4 (`\eqref{2.4}`--`\eqref{2.7}`, `maing.tex:133-148`) relies on Lemma 2.1 without
restricting $\alpha \le 2$; `not_tailRemainder_bounds_extremalTwo_four` disproves all three
inequalities at $\alpha = 4$, $n = 2$, $z = 1/10$. Also, `\eqref{rog}` (`maing.tex:152`)
contains the typographical summation index $\sum_{n=1}^n |c_n|^2$ (read $\sum_{k=1}^n$).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Monotonicity and closed forms of $S_1(n, \rho)$ and $S_2(n, \rho)$ (Lemma 2.3) -/

section TailSeries

/-- Tail series $S_1(n, \rho) = \sum_{k=1}^\infty \rho^{k+n} / ((k+n)(k+n-1))$. -/
noncomputable def tailSeriesS1 (n : ℕ) (ρ : ℝ) : ℝ :=
  ∑' k : ℕ, ρ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))

theorem tailSeriesS1_def (n : ℕ) (ρ : ℝ) :
    tailSeriesS1 n ρ =
      ∑' k : ℕ, ρ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) := by
  rfl

/-- Tail series $S_2(n, \rho) = \sum_{k=1}^\infty \rho^{k+n-1} / (k+n-1)$. -/
noncomputable def tailSeriesS2 (n : ℕ) (ρ : ℝ) : ℝ :=
  ∑' k : ℕ, ρ ^ (k + n) / ((k + n : ℕ) : ℝ)

theorem tailSeriesS2_def (n : ℕ) (ρ : ℝ) :
    tailSeriesS2 n ρ = ∑' k : ℕ, ρ ^ (k + n) / ((k + n : ℕ) : ℝ) := by
  rfl

private lemma summable_tailSeriesS2 {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ ↦ ρ ^ (k + n) / ((k + n : ℕ) : ℝ)) := by
  refine (summable_geometric_of_lt_one hρ0 hρ1).of_nonneg_of_le (fun k ↦ by positivity) ?_
  intro k
  have hk_ge : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by
    have : 1 ≤ k + n := by omega
    exact_mod_cast this
  calc
    ρ ^ (k + n) / ((k + n : ℕ) : ℝ) ≤ ρ ^ k / ((k + n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right k n))
        (by positivity)
    _ ≤ ρ ^ k / 1 := div_le_div_of_nonneg_left (pow_nonneg hρ0 k) zero_lt_one hk_ge
    _ = ρ ^ k := div_one _

private lemma summable_tailSeriesS1 {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ ↦ ρ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))) := by
  refine (summable_geometric_of_lt_one hρ0 hρ1).of_nonneg_of_le (fun k ↦ by positivity) ?_
  intro k
  have hk1 : (1 : ℝ) ≤ ((k + 1 + n : ℕ) : ℝ) := by
    have : 1 ≤ k + 1 + n := by omega
    exact_mod_cast this
  have hk0 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by
    have : 1 ≤ k + n := by omega
    exact_mod_cast this
  have hden : (1 : ℝ) ≤ ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by nlinarith
  calc
    ρ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))
        ≤ ρ ^ k / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1.le (by omega)) (by positivity)
    _ ≤ ρ ^ k / 1 := div_le_div_of_nonneg_left (pow_nonneg hρ0 k) zero_lt_one hden
    _ = ρ ^ k := div_one _

private lemma tailSeriesS1_succ_lt {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    tailSeriesS1 (n + 1) ρ ≤ tailSeriesS1 n ρ := by
  have hs1 := summable_tailSeriesS1 (by omega : 1 ≤ n + 1) hρ0 hρ1
  have hs0 := summable_tailSeriesS1 hn hρ0 hρ1
  rw [tailSeriesS1_def, tailSeriesS1_def]
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs0
  have hden0 : (0 : ℝ) < ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by
    have : 1 ≤ k + n := by omega
    positivity
  have hpow : ρ ^ (k + 1 + (n + 1)) ≤ ρ ^ (k + 1 + n) :=
    pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  have hden_le : ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ≤
      ((k + 1 + (n + 1) : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ) := by
    have ha : ((k + 1 + n : ℕ) : ℝ) ≤ ((k + 1 + (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 + n ≤ k + 1 + (n + 1))
    have hb : ((k + n : ℕ) : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + n ≤ k + (n + 1))
    exact mul_le_mul ha hb (by positivity) (by positivity)
  exact div_le_div₀ (by positivity) hpow hden0 hden_le

private lemma tailSeriesS1_succ_strict_lt {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    tailSeriesS1 (n + 1) ρ < tailSeriesS1 n ρ := by
  have hs1 := summable_tailSeriesS1 (by omega : 1 ≤ n + 1) hρ0.le hρ1
  have hs0 := summable_tailSeriesS1 hn hρ0.le hρ1
  rw [tailSeriesS1_def, tailSeriesS1_def]
  refine hs1.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hs0
  · have hden0 : (0 : ℝ) < ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by
      have : 1 ≤ k + n := by omega
      positivity
    have hpow : ρ ^ (k + 1 + (n + 1)) ≤ ρ ^ (k + 1 + n) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have hden_le : ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) ≤
        ((k + 1 + (n + 1) : ℕ) : ℝ) * ((k + (n + 1) : ℕ) : ℝ) := by
      have ha : ((k + 1 + n : ℕ) : ℝ) ≤ ((k + 1 + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 + n ≤ k + 1 + (n + 1))
      have hb : ((k + n : ℕ) : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + n ≤ k + (n + 1))
      exact mul_le_mul ha hb (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) hpow hden0 hden_le
  · have hden0 : (0 : ℝ) < ((0 + 1 + n : ℕ) : ℝ) * ((0 + n : ℕ) : ℝ) := by
      have : 1 ≤ 0 + n := by omega
      positivity
    have hpow : ρ ^ (0 + 1 + (n + 1)) < ρ ^ (0 + 1 + n) := by
      rw [show 0 + 1 + (n + 1) = (0 + 1 + n) + 1 by omega, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hρ0 _) hρ1
    have hden_le : ((0 + 1 + n : ℕ) : ℝ) * ((0 + n : ℕ) : ℝ) ≤
        ((0 + 1 + (n + 1) : ℕ) : ℝ) * ((0 + (n + 1) : ℕ) : ℝ) := by
      have ha : ((0 + 1 + n : ℕ) : ℝ) ≤ ((0 + 1 + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 + 1 + n ≤ 0 + 1 + (n + 1))
      have hb : ((0 + n : ℕ) : ℝ) ≤ ((0 + (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 + n ≤ 0 + (n + 1))
      exact mul_le_mul ha hb (by positivity) (by positivity)
    calc
      ρ ^ (0 + 1 + (n + 1)) /
          (((0 + 1 + (n + 1) : ℕ) : ℝ) * ((0 + (n + 1) : ℕ) : ℝ))
          < ρ ^ (0 + 1 + n) /
              (((0 + 1 + (n + 1) : ℕ) : ℝ) * ((0 + (n + 1) : ℕ) : ℝ)) :=
        div_lt_div_of_pos_right hpow (by positivity)
      _ ≤ ρ ^ (0 + 1 + n) / (((0 + 1 + n : ℕ) : ℝ) * ((0 + n : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden_le

private lemma tailSeriesS2_succ_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    tailSeriesS2 (n + 1) ρ ≤ tailSeriesS2 n ρ := by
  have hs1 := summable_tailSeriesS2 (by omega : 1 ≤ n + 1) hρ0 hρ1
  have hs0 := summable_tailSeriesS2 hn hρ0 hρ1
  rw [tailSeriesS2_def, tailSeriesS2_def]
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs0
  have hden0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k + n)
  have hpow : ρ ^ (k + (n + 1)) ≤ ρ ^ (k + n) := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
  have hden_le : ((k + n : ℕ) : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + n ≤ k + (n + 1))
  exact div_le_div₀ (by positivity) hpow hden0 hden_le

private lemma tailSeriesS2_succ_strict_lt {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    tailSeriesS2 (n + 1) ρ < tailSeriesS2 n ρ := by
  have hs1 := summable_tailSeriesS2 (by omega : 1 ≤ n + 1) hρ0.le hρ1
  have hs0 := summable_tailSeriesS2 hn hρ0.le hρ1
  rw [tailSeriesS2_def, tailSeriesS2_def]
  refine hs1.tsum_lt_tsum (fun k ↦ ?_) (i := 0) ?_ hs0
  · have hden0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + n)
    have hpow : ρ ^ (k + (n + 1)) ≤ ρ ^ (k + n) := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have hden_le : ((k + n : ℕ) : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + n ≤ k + (n + 1))
    exact div_le_div₀ (by positivity) hpow hden0 hden_le
  · have hden0 : (0 : ℝ) < ((0 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 0 + n)
    have hpow : ρ ^ (0 + (n + 1)) < ρ ^ (0 + n) := by
      rw [show 0 + (n + 1) = (0 + n) + 1 by omega, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hρ0 _) hρ1
    have hden_le : ((0 + n : ℕ) : ℝ) ≤ ((0 + (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 + n ≤ 0 + (n + 1))
    calc
      ρ ^ (0 + (n + 1)) / ((0 + (n + 1) : ℕ) : ℝ)
          < ρ ^ (0 + n) / ((0 + (n + 1) : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hpow (by positivity)
      _ ≤ ρ ^ (0 + n) / ((0 + n : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden_le

/-- **Lemma 2.3 (a)** (`\label{lemma2.3}`, `maing.tex:117-131`): for `ρ ∈ [0, 1)`,
`tailSeriesS1 · ρ` is antitone on `{n : ℕ | 2 ≤ n}`. -/
theorem antitoneOn_tailSeriesS1 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    AntitoneOn (fun n ↦ tailSeriesS1 n ρ) {n : ℕ | 2 ≤ n} := by
  intro m hm n hn hmn
  have key : ∀ d : ℕ, tailSeriesS1 (m + d) ρ ≤ tailSeriesS1 m ρ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc]
        exact (tailSeriesS1_succ_lt (by have : 2 ≤ m := hm; omega) hρ0 hρ1).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact key d

/-- **Lemma 2.3 (b)** (`\label{lemma2.3}`, `maing.tex:117-131`): for `ρ ∈ [0, 1)`,
`tailSeriesS2 · ρ` is antitone on `{n : ℕ | 2 ≤ n}`. -/
theorem antitoneOn_tailSeriesS2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    AntitoneOn (fun n ↦ tailSeriesS2 n ρ) {n : ℕ | 2 ≤ n} := by
  intro m hm n hn hmn
  have key : ∀ d : ℕ, tailSeriesS2 (m + d) ρ ≤ tailSeriesS2 m ρ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← Nat.add_assoc]
        exact (tailSeriesS2_succ_le (by have : 2 ≤ m := hm; omega) hρ0 hρ1).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact key d

/-- Strict monotonicity of `tailSeriesS1 · ρ` for `ρ ∈ (0, 1)` on `{n : ℕ | 2 ≤ n}`. -/
theorem strictAntiOn_tailSeriesS1 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAntiOn (fun n ↦ tailSeriesS1 n ρ) {n : ℕ | 2 ≤ n} := by
  intro m hm n hn hmn
  have key : ∀ d : ℕ, 1 ≤ d → tailSeriesS1 (m + d) ρ < tailSeriesS1 m ρ := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
        rw [← Nat.add_assoc]
        by_cases hd0 : d = 0
        · subst hd0; simpa using tailSeriesS1_succ_strict_lt (by have : 2 ≤ m := hm; omega) hρ0 hρ1
        · exact (tailSeriesS1_succ_strict_lt (by have : 2 ≤ m := hm; omega) hρ0 hρ1).trans
            (ih (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  exact key d (by omega)

/-- Strict monotonicity of `tailSeriesS2 · ρ` for `ρ ∈ (0, 1)` on `{n : ℕ | 2 ≤ n}`. -/
theorem strictAntiOn_tailSeriesS2 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAntiOn (fun n ↦ tailSeriesS2 n ρ) {n : ℕ | 2 ≤ n} := by
  intro m hm n hn hmn
  have key : ∀ d : ℕ, 1 ≤ d → tailSeriesS2 (m + d) ρ < tailSeriesS2 m ρ := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
        rw [← Nat.add_assoc]
        by_cases hd0 : d = 0
        · subst hd0; simpa using tailSeriesS2_succ_strict_lt (by have : 2 ≤ m := hm; omega) hρ0 hρ1
        · exact (tailSeriesS2_succ_strict_lt (by have : 2 ≤ m := hm; omega) hρ0 hρ1).trans
            (ih (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  exact key d (by omega)

/-- Closed form `tailSeriesS2 2 ρ = -(Real.log (1 - ρ) + ρ)` for `ρ ∈ [0, 1)`. -/
theorem tailSeriesS2_two {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    tailSeriesS2 2 ρ = -(Real.log (1 - ρ) + ρ) := by
  have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hshift := (hasSum_nat_add_iff' 1).mpr hlog
  have hsum1 : ∑ i ∈ Finset.range 1, ρ ^ (i + 1) / ((i : ℝ) + 1) = ρ := by simp
  rw [hsum1] at hshift
  have hcongr : HasSum (fun k : ℕ ↦ ρ ^ (k + 2) / ((k + 2 : ℕ) : ℝ))
      (-Real.log (1 - ρ) - ρ) := by
    refine hshift.congr_fun fun k ↦ ?_
    have hexp : k + 1 + 1 = k + 2 := by omega
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, hcast]
  rw [tailSeriesS2_def, hcongr.tsum_eq]
  ring

/-- Closed form `tailSeriesS1 2 ρ = (1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2` for `ρ ∈ [0, 1)`. -/
theorem tailSeriesS1_two {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    tailSeriesS1 2 ρ = (1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2 := by
  have hs2 := summable_tailSeriesS2 (n := 2) (by norm_num) hρ0 hρ1
  have hs3 := summable_tailSeriesS2 (n := 3) (by norm_num) hρ0 hρ1
  have hsplit : (fun k : ℕ ↦ ρ ^ (k + 1 + 2) / (((k + 1 + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) =
      fun k : ℕ ↦ (ρ * (ρ ^ (k + 2) / ((k + 2 : ℕ) : ℝ))) -
        (ρ ^ (k + 3) / ((k + 3 : ℕ) : ℝ)) := by
    ext k
    have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((k + 1 + 2 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + 1 + 2 = k + 3)
    have hcast3 : ((k + 3 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hpow : ρ ^ (k + 1 + 2) = ρ ^ (k + 3) := by rw [show k + 1 + 2 = k + 3 by omega]
    have hpow' : ρ ^ (k + 3) = ρ * ρ ^ (k + 2) := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
    rw [hcast, hpow, hpow']
    field_simp [h1, h2]
    rw [hcast3]
    ring
  rw [tailSeriesS1_def, hsplit, Summable.tsum_sub (hs2.mul_left ρ) hs3, tsum_mul_left]
  have hs2_val : ∑' k : ℕ, ρ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) = -(Real.log (1 - ρ) + ρ) :=
    tailSeriesS2_two hρ0 hρ1
  have hs3_val : ∑' k : ℕ, ρ ^ (k + 3) / ((k + 3 : ℕ) : ℝ) =
      -(Real.log (1 - ρ) + ρ) - ρ ^ 2 / 2 := by
    have hsplit2 := hs2.tsum_eq_zero_add
    have h0 : ρ ^ (0 + 2) / ((0 + 2 : ℕ) : ℝ) = ρ ^ 2 / 2 := by norm_num
    have htail : (∑' k : ℕ, ρ ^ (k + 1 + 2) / ((k + 1 + 2 : ℕ) : ℝ)) =
        ∑' k : ℕ, ρ ^ (k + 3) / ((k + 3 : ℕ) : ℝ) :=
      tsum_congr fun k ↦ by rw [show k + 1 + 2 = k + 3 by omega]
    rw [hs2_val, h0, htail] at hsplit2
    linarith
  rw [hs2_val, hs3_val]
  ring

end TailSeries

/-! ### 2. Tail remainder bounds for $\sigma_n$, $\sigma_n'$, $\sigma_n''$ (Lemma 2.4) -/

section TailBounds

private lemma taylorCoeffZero_deriv_aux (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (deriv f) k =
      ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + 1) := by
  have hk : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ', hk,
    ← mul_div_assoc, mul_div_mul_left _ _ hne]

private lemma taylorCoeffZero_deriv_deriv_aux (f : ℂ → ℂ) (k : ℕ) :
    Complex.taylorCoeffZero (deriv (deriv f)) k =
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + 2) := by
  rw [taylorCoeffZero_deriv_aux (deriv f) k, taylorCoeffZero_deriv_aux f (k + 1)]
  ring

private lemma hasSum_deriv_tailRemainder {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + n + 1) *
      z ^ (k + n)) (deriv (tailRemainder n f) z) := by
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  have hfull := Complex.hasSum_taylorCoeffZero_mul_pow hd1 hz
  have hshift := (hasSum_nat_add_iff' n).mpr hfull
  have hpart : (∑ k ∈ Finset.range n, Complex.taylorCoeffZero (deriv f) k * z ^ k) =
      deriv (sectionPoly n f) z := by
    rw [deriv_sectionPoly]
    have hbij : Finset.sum (Finset.range n)
        (fun k ↦ Complex.taylorCoeffZero (deriv f) k * z ^ k) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.taylorCoeffZero f k * z ^ (k - 1) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h
        omega
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [taylorCoeffZero_deriv_aux f k, Nat.add_sub_cancel]
    exact hbij
  rw [hpart, ← deriv_tailRemainder hf n hz] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_deriv_aux f (k + n), show k + n + 1 = k + n + 1 from rfl]

private lemma hasSum_deriv_deriv_tailRemainder {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + n + 1 : ℕ) : ℂ) * ((k + n : ℕ) : ℂ) *
      Complex.taylorCoeffZero f (k + n + 1) * z ^ (k + n - 1))
      (deriv (deriv (tailRemainder n f)) z) := by
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) :=
    (hf.deriv isOpen_ball).deriv isOpen_ball
  have hfull := Complex.hasSum_taylorCoeffZero_mul_pow hd2 hz
  have hshift := (hasSum_nat_add_iff' (n - 1)).mpr hfull
  have hpart : (∑ k ∈ Finset.range (n - 1),
      Complex.taylorCoeffZero (deriv (deriv f)) k * z ^ k) =
      deriv (deriv (sectionPoly n f)) z := by
    rw [deriv_deriv_sectionPoly]
    refine Finset.sum_bij (fun k _ ↦ k + 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h
      omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
      refine ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [taylorCoeffZero_deriv_deriv_aux f k, Nat.add_sub_cancel]
      push_cast
      ring
  rw [hpart, ← deriv_deriv_tailRemainder hf n hz] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hk_add : k + (n - 1) + 2 = k + n + 1 := by omega
  have hk_add1 : k + (n - 1) + 1 = k + n := by omega
  have hk_sub : k + (n - 1) = k + n - 1 := by omega
  rw [taylorCoeffZero_deriv_deriv_aux f (k + (n - 1)), hk_add, hk_add1, hk_sub]

private lemma hasSum_norm_le_tsum {α : Type*} {f : α → ℂ} {s : ℂ} {b : α → ℝ}
    (hs : HasSum f s) (hb : Summable b) (hle : ∀ a, ‖f a‖ ≤ b a) : ‖s‖ ≤ ∑' a, b a := by
  have hsn : Summable (fun a ↦ ‖f a‖) :=
    Summable.of_nonneg_of_le (fun a ↦ norm_nonneg _) hle hb
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hb)

/-- **Lemma 2.4 (a)** (`\eqref{2.4}`, `maing.tex:136`): for `f ∈ InClassGAlpha α` with `α ≤ 2`,
`2 ≤ n`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖tailRemainder n f z‖ ≤ α * ((1 - ‖z‖) * Real.log (1 - ‖z‖) + ‖z‖ - ‖z‖ ^ 2 / 2)`. -/
theorem norm_tailRemainder_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 2)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖tailRemainder n f z‖ ≤ α * ((1 - ‖z‖) * Real.log (1 - ‖z‖) + ‖z‖ - ‖z‖ ^ 2 / 2) := by
  have hα0 : 0 < α := hf.alpha_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum := hasSum_tailRemainder hf.isNormalizedAnalytic.differentiableOn
    hf.isNormalizedAnalytic.map_zero n hz
  have hbound : Summable (fun k : ℕ ↦ α *
      (‖z‖ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ)))) :=
    (summable_tailSeriesS1 (by omega : 1 ≤ n) (norm_nonneg z) hz1).mul_left α
  have hterm : ∀ k : ℕ, ‖Complex.taylorCoeffZero f (k + n + 1) * z ^ (k + n + 1)‖ ≤
      α * (‖z‖ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))) := fun k ↦ by
    have hk2 : 2 ≤ k + n + 1 := by omega
    have hc := norm_taylorCoeffZero_le hf hα hk2
    have hcast : ((k + n + 1 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) - 1) =
        ((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by
      push_cast; ring
    have hpow : ‖z ^ (k + n + 1)‖ = ‖z‖ ^ (k + 1 + n) := by
      rw [norm_pow, show k + n + 1 = k + 1 + n by omega]
    rw [norm_mul, hpow]
    calc
      ‖Complex.taylorCoeffZero f (k + n + 1)‖ * ‖z‖ ^ (k + 1 + n)
          ≤ (α / (((k + n + 1 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) - 1))) *
              ‖z‖ ^ (k + 1 + n) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = α * (‖z‖ ^ (k + 1 + n) / (((k + 1 + n : ℕ) : ℝ) * ((k + n : ℕ) : ℝ))) := by
          rw [hcast]; ring
  have hnorm_le : ‖tailRemainder n f z‖ ≤ α * tailSeriesS1 n ‖z‖ := by
    rw [tailSeriesS1_def, ← tsum_mul_left]
    exact hasSum_norm_le_tsum hsum hbound hterm
  have hmono := antitoneOn_tailSeriesS1 (norm_nonneg z) hz1 (by norm_num) hn hn
  calc
    ‖tailRemainder n f z‖ ≤ α * tailSeriesS1 n ‖z‖ := hnorm_le
    _ ≤ α * tailSeriesS1 2 ‖z‖ := mul_le_mul_of_nonneg_left hmono hα0.le
    _ = α * ((1 - ‖z‖) * Real.log (1 - ‖z‖) + ‖z‖ - ‖z‖ ^ 2 / 2) := by
        rw [tailSeriesS1_two (norm_nonneg z) hz1]

/-- **Lemma 2.4 (b)** (`\eqref{2.6}`, `maing.tex:137`): for `f ∈ InClassGAlpha α` with `α ≤ 2`,
`2 ≤ n`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖deriv (tailRemainder n f) z‖ ≤ -α * (Real.log (1 - ‖z‖) + ‖z‖)`. -/
theorem norm_deriv_tailRemainder_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) (hα : α ≤ 2)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (tailRemainder n f) z‖ ≤ -α * (Real.log (1 - ‖z‖) + ‖z‖) := by
  have hα0 : 0 < α := hf.alpha_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum := hasSum_deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz
  have hbound : Summable (fun k : ℕ ↦ α * (‖z‖ ^ (k + n) / ((k + n : ℕ) : ℝ))) :=
    (summable_tailSeriesS2 (by omega : 1 ≤ n) (norm_nonneg z) hz1).mul_left α
  have hterm : ∀ k : ℕ, ‖((k + n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + n + 1) *
      z ^ (k + n)‖ ≤ α * (‖z‖ ^ (k + n) / ((k + n : ℕ) : ℝ)) := fun k ↦ by
    have hk2 : 2 ≤ k + n + 1 := by omega
    have hc := norm_taylorCoeffZero_le hf hα hk2
    have hkpos : (0 : ℝ) < ((k + n + 1 : ℕ) : ℝ) := by positivity
    have hksub : ((k + n + 1 : ℕ) : ℝ) - 1 = ((k + n : ℕ) : ℝ) := by push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc
      ((k + n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (k + n + 1)‖ * ‖z‖ ^ (k + n)
          ≤ ((k + n + 1 : ℕ) : ℝ) *
              (α / (((k + n + 1 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) - 1))) *
              ‖z‖ ^ (k + n) := by
            gcongr
      _ = α * (‖z‖ ^ (k + n) / ((k + n : ℕ) : ℝ)) := by
          rw [hksub]; field_simp [hkpos.ne']
  have hnorm_le : ‖deriv (tailRemainder n f) z‖ ≤ α * tailSeriesS2 n ‖z‖ := by
    rw [tailSeriesS2_def, ← tsum_mul_left]
    exact hasSum_norm_le_tsum hsum hbound hterm
  have hmono := antitoneOn_tailSeriesS2 (norm_nonneg z) hz1 (by norm_num) hn hn
  calc
    ‖deriv (tailRemainder n f) z‖ ≤ α * tailSeriesS2 n ‖z‖ := hnorm_le
    _ ≤ α * tailSeriesS2 2 ‖z‖ := mul_le_mul_of_nonneg_left hmono hα0.le
    _ = -α * (Real.log (1 - ‖z‖) + ‖z‖) := by
        rw [tailSeriesS2_two (norm_nonneg z) hz1]; ring

/-- **Lemma 2.4 (c)** (`\eqref{2.7}`, `maing.tex:138`): for `f ∈ InClassGAlpha α` with `α ≤ 2`,
`2 ≤ n`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖deriv (deriv (tailRemainder n f)) z‖ ≤ α * ‖z‖ / (1 - ‖z‖)`. -/
theorem norm_deriv_deriv_tailRemainder_le {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (deriv (tailRemainder n f)) z‖ ≤ α * ‖z‖ / (1 - ‖z‖) := by
  have hα0 : 0 < α := hf.alpha_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum := hasSum_deriv_deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n
    (by omega) hz
  have hgeom : Summable (fun k : ℕ ↦ α * ‖z‖ ^ (k + n - 1)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz1).comp_injective
      (fun a b (h : a + n - 1 = b + n - 1) ↦ by omega)).mul_left α
  have hgeom_full : Summable (fun k : ℕ ↦ α * ‖z‖ ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz1).comp_injective
      (fun a b (h : a + 1 = b + 1) ↦ by omega)).mul_left α
  have hterm : ∀ k : ℕ, ‖((k + n + 1 : ℕ) : ℂ) * ((k + n : ℕ) : ℂ) *
      Complex.taylorCoeffZero f (k + n + 1) * z ^ (k + n - 1)‖ ≤ α * ‖z‖ ^ (k + n - 1) := by
    intro k
    have hk2 : 2 ≤ k + n + 1 := by omega
    have hc := norm_taylorCoeffZero_le hf hα hk2
    have hden_pos : (0 : ℝ) < ((k + n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by positivity
    have hcast : ((k + n + 1 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) - 1) =
        ((k + n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    calc
      ((k + n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) *
          ‖Complex.taylorCoeffZero f (k + n + 1)‖ * ‖z‖ ^ (k + n - 1)
          ≤ ((k + n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) *
              (α / (((k + n + 1 : ℕ) : ℝ) * (((k + n + 1 : ℕ) : ℝ) - 1))) *
              ‖z‖ ^ (k + n - 1) := by
            gcongr
      _ = α * ‖z‖ ^ (k + n - 1) := by
          rw [hcast]; field_simp [hden_pos.ne']
  have hnorm_le : ‖deriv (deriv (tailRemainder n f)) z‖ ≤ ∑' k : ℕ, α * ‖z‖ ^ (k + n - 1) :=
    hasSum_norm_le_tsum hsum hgeom hterm
  have htail_le : (∑' k : ℕ, α * ‖z‖ ^ (k + n - 1)) ≤ ∑' k : ℕ, α * ‖z‖ ^ (k + 1) := by
    refine hgeom.tsum_le_tsum (fun k ↦ ?_) hgeom_full
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg z) hz1.le (by omega)) hα0.le
  have hsum_val : (∑' k : ℕ, α * ‖z‖ ^ (k + 1)) = α * ‖z‖ / (1 - ‖z‖) := by
    rw [tsum_mul_left]
    have h1 : (∑' k : ℕ, ‖z‖ ^ (k + 1)) = ‖z‖ * ∑' k : ℕ, ‖z‖ ^ k := by
      simp_rw [pow_succ', tsum_mul_left]
    rw [h1, tsum_geometric_of_lt_one (norm_nonneg z) hz1]
    ring
  exact hnorm_le.trans (htail_le.trans_eq hsum_val)

end TailBounds

/-! ### 3. Counterexample to Lemma 2.4 for $\alpha = 4 > 2$ -/

section CounterexampleAlphaFour

private lemma extremalTwo_four_eq (z : ℂ) :
    extremalTwo 4 z =
      z - 2 * z ^ 2 + 2 * z ^ 3 - z ^ 4 + (1 / 5 : ℂ) * z ^ 5 := by
  rw [extremalTwo_apply]
  have hexp : (1 : ℂ) + ((4 : ℝ) : ℂ) = ((5 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  ring

private lemma deriv_extremalTwo_four_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalTwo 4) z = 1 - 4 * z + 6 * z ^ 2 - 4 * z ^ 3 + z ^ 4 := by
  rw [deriv_extremalTwo (by norm_num : (4 : ℝ) ≠ -1) hz]
  have hexp : ((4 : ℝ) : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  ring

private lemma deriv_deriv_extremalTwo_four_eq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (extremalTwo 4)) z = -4 + 12 * z - 12 * z ^ 2 + 4 * z ^ 3 := by
  rw [deriv_deriv_extremalTwo (by norm_num : (4 : ℝ) ≠ -1) hz]
  have hexp : ((4 : ℝ) : ℂ) - 1 = ((3 : ℕ) : ℂ) := by norm_num
  rw [hexp, Complex.cpow_natCast]
  simp only [Complex.ofReal_ofNat]
  ring

private lemma taylorCoeffZero_extremalTwo_four (k : ℕ) :
    Complex.taylorCoeffZero (extremalTwo 4) k =
      match k with | 1 => 1 | 2 => -2 | 3 => 2 | 4 => -1 | 5 => 1 / 5 | _ => 0 := by
  let c : ℕ → ℂ := fun m ↦ match m with
    | 1 => 1 | 2 => -2 | 3 => 2 | 4 => -1 | 5 => 1 / 5 | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ c m * z ^ m) (extremalTwo 4 z) := fun z _ ↦ by
    have hfin : ∑ m ∈ Finset.range 6, c m * z ^ m = extremalTwo 4 z := by
      rw [extremalTwo_four_eq z]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      ring
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      have hm6 : 6 ≤ m := by
        rw [Finset.mem_range] at hm
        omega
      rcases m with _ | _ | _ | _ | _ | _ | m
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · simp [c]
  simpa [c] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum k

/-- Disproof of all three tail inequalities `\eqref{2.4}`--`\eqref{2.7}` when `α = 4 > 2`:
`extremalTwo 4 ∈ InClassGAlpha 4`, yet at `n = 2` and `z = 1 / 10` every inequality fails. -/
theorem not_tailRemainder_bounds_extremalTwo_four :
    InClassGAlpha 4 (extremalTwo 4) ∧
      ((1 / 10 : ℂ) ∈ Metric.ball (0 : ℂ) 1) ∧
      ¬ (‖tailRemainder 2 (extremalTwo 4) (1 / 10)‖ ≤
          4 * ((1 - ‖(1 / 10 : ℂ)‖) * Real.log (1 - ‖(1 / 10 : ℂ)‖) +
            ‖(1 / 10 : ℂ)‖ - ‖(1 / 10 : ℂ)‖ ^ 2 / 2)) ∧
      ¬ (‖deriv (tailRemainder 2 (extremalTwo 4)) (1 / 10)‖ ≤
          -4 * (Real.log (1 - ‖(1 / 10 : ℂ)‖) + ‖(1 / 10 : ℂ)‖)) ∧
      ¬ (‖deriv (deriv (tailRemainder 2 (extremalTwo 4))) (1 / 10)‖ ≤
          4 * ‖(1 / 10 : ℂ)‖ / (1 - ‖(1 / 10 : ℂ)‖)) := by
  have hf := inClassGAlpha_extremalTwo (by norm_num : (0 : ℝ) < 4)
  have hz : (1 / 10 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hn_z : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  have hlog_bd : -(1 / 9 : ℝ) ≤ Real.log (1 - 1 / 10) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    norm_num at this ⊢
    exact this
  have hlog_upper2 : Real.log (9 / 10 : ℝ) ≤ -(2 / 19 : ℝ) := by
    have hderiv : ∀ x ∈ Set.Icc (9 / 10 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) / (t + 1) - Real.log t)
          (-((x - 1) ^ 2 / (x * (x + 1) ^ 2))) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) / (t + 1)) (4 / (x + 1) ^ 2) x := by
        have h := (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
          ((hasDerivAt_id' x).add_const 1) hx1
        refine h.congr_deriv ?_
        field_simp [hx1]
        ring
      refine (hd1.sub (Real.hasDerivAt_log hx0)).congr_deriv ?_
      field_simp [hx0, hx1]
      ring
    have hmvt := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (9 / 10 : ℝ) 1)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ by
        have hx0 : 0 < x := by linarith [(interior_subset hx).1]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
    have hle := hmvt (by norm_num : (9 / 10 : ℝ) ∈ Set.Icc (9 / 10) 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (9 / 10) 1) (by norm_num)
    simp only [Real.log_one, sub_self, mul_zero, zero_div] at hle
    linarith
  have hs2 : sectionPoly 2 (extremalTwo 4) (1 / 10) =
      (1 / 10 : ℂ) - 2 * (1 / 10 : ℂ) ^ 2 := by
    rw [sectionPoly_apply]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by norm_num),
      taylorCoeffZero_extremalTwo_four 1, taylorCoeffZero_extremalTwo_four 2]
    norm_num
  have hds2 : deriv (sectionPoly 2 (extremalTwo 4)) (1 / 10) = 1 - 4 * (1 / 10 : ℂ) := by
    rw [deriv_sectionPoly]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by norm_num),
      taylorCoeffZero_extremalTwo_four 1, taylorCoeffZero_extremalTwo_four 2]
    norm_num
  have hdds2 : deriv (deriv (sectionPoly 2 (extremalTwo 4))) (1 / 10) = -4 := by
    rw [deriv_deriv_sectionPoly]
    have hIcc : Finset.Icc 2 2 = {2} := by decide
    rw [hIcc, Finset.sum_singleton, taylorCoeffZero_extremalTwo_four 2]
    norm_num
  have hrem0 : tailRemainder 2 (extremalTwo 4) (1 / 10) = (951 / 500000 : ℝ) := by
    rw [tailRemainder_apply, hs2, extremalTwo_four_eq]
    norm_num
  have hrem1 : deriv (tailRemainder 2 (extremalTwo 4)) (1 / 10) = (561 / 10000 : ℝ) := by
    rw [deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn 2 hz,
      deriv_extremalTwo_four_eq hz, hds2]
    norm_num
  have hrem2 : deriv (deriv (tailRemainder 2 (extremalTwo 4))) (1 / 10) = (271 / 250 : ℝ) := by
    rw [deriv_deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn 2 hz,
      deriv_deriv_extremalTwo_four_eq hz, hdds2]
    norm_num
  refine ⟨hf, hz, ?_, ?_, ?_⟩
  · rw [hrem0, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn_z]
    norm_num at hlog_upper2 ⊢
    linarith
  · rw [hrem1, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn_z]
    norm_num at hlog_bd ⊢
    linarith
  · rw [hrem2, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hn_z]
    norm_num

end CounterexampleAlphaFour

/-! ### 4. Rogosinski's theorem (Lemma 2.5) and derivative ratio estimate (Lemma 2.6) -/

section RogosinskiAndDerivRatio

/-- **Lemma 2.5 (Rogosinski's Theorem)** (`\label{rog}`, `maing.tex:150-153`): if `ψ` and `f` are
analytic on `Metric.ball (0 : ℂ) 1` and `ψ ≺ f`, then for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, ‖Complex.taylorCoeffZero ψ k‖ ^ 2 ≤
  ∑ k ∈ Finset.Icc 1 n, ‖Complex.taylorCoeffZero f k‖ ^ 2`. -/
theorem rogosinski_sum_norm_taylorCoeffZero_sq_le {ψ f : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsub : Complex.IsSubordinate ψ f) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ‖Complex.taylorCoeffZero ψ k‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 n, ‖Complex.taylorCoeffZero f k‖ ^ 2 :=
  hsub.sum_Icc_norm_taylorCoeffZero_sq_le hψ hf n

private lemma taylorCoeffZero_sub_on_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f₁ z - f₂ z) m =
      Complex.taylorCoeffZero f₁ m - Complex.taylorCoeffZero f₂ m :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ f₁ z - f₂ z)
    (a := fun k ↦ Complex.taylorCoeffZero f₁ k - Complex.taylorCoeffZero f₂ k)
    (fun _ hz ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
      (Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by ring) m

private lemma taylorCoeffZero_mul_eq_cauchy {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (m : ℕ) :
    Complex.taylorCoeffZero (fun w ↦ f w * g w) m =
      ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero f j * Complex.taylorCoeffZero g (m - j) := by
  let S : ℂ → ℂ := fun w ↦ f w * g w
  have hS : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1),
        Complex.taylorCoeffZero f j * Complex.taylorCoeffZero g (k - j)) * w ^ k) (S w) := by
    intro w hw
    have hf_s := Complex.hasSum_taylorCoeffZero_mul_pow hf hw
    have hg_s := Complex.hasSum_taylorCoeffZero_mul_pow hg hw
    have hw_lt : (‖w‖₊ : ENNReal) < 1 := ENNReal.coe_lt_one_iff.mpr (mem_ball_zero_iff.mp hw)
    have hfp_f := Complex.hasFPowerSeriesOnBall_taylorCoeffZero hf
    have hfp_g := Complex.hasFPowerSeriesOnBall_taylorCoeffZero hg
    have hf_norm : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f k * w ^ k‖) := by
      have hw_r := mem_eball_zero_iff.mpr (hw_lt.trans_le hfp_f.r_le)
      have hs := (FormalMultilinearSeries.ofScalars ℂ
        (Complex.taylorCoeffZero f)).summable_norm_apply hw_r
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      refine hs.congr fun k ↦ ?_
      rw [norm_mul, norm_pow, mul_comm]
    have hg_norm : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero g k * w ^ k‖) := by
      have hw_r := mem_eball_zero_iff.mpr (hw_lt.trans_le hfp_g.r_le)
      have hs := (FormalMultilinearSeries.ofScalars ℂ
        (Complex.taylorCoeffZero g)).summable_norm_apply hw_r
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      refine hs.congr fun k ↦ ?_
      rw [norm_mul, norm_pow, mul_comm]
    have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [hf_s.tsum_eq, hg_s.tsum_eq] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjk]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hS m

private lemma taylorCoeffZero_deriv_sectionPoly_eq {f : ℂ → ℂ} (n j : ℕ) :
    Complex.taylorCoeffZero (deriv (sectionPoly n f)) j =
      if j < n then Complex.taylorCoeffZero (deriv f) j else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k < n then Complex.taylorCoeffZero (deriv f) k else 0
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * w ^ k) (deriv (sectionPoly n f) w) := fun w _ ↦ by
    have hfin : ∑ k ∈ Finset.range n, a k * w ^ k = deriv (sectionPoly n f) w := by
      rw [deriv_sectionPoly]
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, hk⟩
      · intro k₁ _ k₂ _ h; omega
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        simp only [a, hk, ↓reduceIte, taylorCoeffZero_deriv_aux, Nat.add_sub_cancel]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hkn : ¬ k < n := by
        rw [Finset.mem_range] at hk
        omega
      simp [a, hkn]
  simpa [a] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum j

private lemma sum_inv_sq_Icc_le_pi_sq_div_six (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have hs := hasSum_zeta_two
  have hnn : ∀ j : ℕ, 0 ≤ (1 : ℝ) / (j : ℝ) ^ 2 := fun j ↦ by positivity
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hpart : (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (j : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
  have hle_sum : ∀ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) ^ 2 = (1 : ℝ) / (j : ℝ) ^ 2 := fun j _ ↦ by
    ring
  calc
    ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) ^ 2
        = ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ^ 2 := Finset.sum_congr rfl hle_sum
    _ ≤ ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (j : ℝ) ^ 2 := hpart
    _ ≤ Real.pi ^ 2 / 6 := by
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦ hnn j

/-- **Lemma 2.6** (`\label{lemma2.03}`, `maing.tex:156-159`): for `f ∈ InClassG`, `ρ ∈ (0, 1)`,
`n ≥ 2`, and `‖z‖ < ρ`,
`‖s_n'(z; f) / f'(z) - 1‖ ≤
  ‖z‖ ^ n * (1 / n + (π / √6 + 1) * (‖z‖ * √(2ρ - ρ²) / (ρ ^ n * (1 - ρ) * (ρ - ‖z‖))))`. -/
theorem norm_deriv_sectionPoly_div_deriv_sub_one_le {f : ℂ → ℂ} (hf : InClassG f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {n : ℕ} (hn : 2 ≤ n)
    {z : ℂ} (hz : ‖z‖ < ρ) :
    ‖deriv (sectionPoly n f) z / deriv f z - 1‖ ≤
      ‖z‖ ^ n * (1 / (n : ℝ) +
        (Real.pi / Real.sqrt 6 + 1) *
          (‖z‖ * Real.sqrt (2 * ρ - ρ ^ 2) / (ρ ^ n * (1 - ρ) * (ρ - ‖z‖)))) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans hρ1)
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  let g : ℂ → ℂ := fun w ↦ (deriv f w)⁻¹
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hd1.inv fun w hw ↦ hf.deriv_ne_zero hw
  have hg0 : Complex.taylorCoeffZero g 0 = 1 := by
    simp [Complex.taylorCoeffZero_zero, g, hf.isNormalizedAnalytic.deriv_zero]
  have hmean_g : Complex.circleSquareMean g ρ ≤ 1 / (1 - ρ) ^ 2 := by
    rw [Complex.circleSquareMean_def]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖g (circleMap 0 ρ θ)‖ ^ 2 ≤ 1 / (1 - ρ) ^ 2 := fun θ _ ↦ by
      have hw_ball : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
        exact hρ1
      have hnorm_w : ‖circleMap 0 ρ θ‖ = ρ := by
        rw [norm_circleMap_zero, abs_of_pos hρ0]
      have hderiv_lb := one_sub_norm_rpow_le_norm_deriv hf hw_ball
      rw [hnorm_w, Real.rpow_one] at hderiv_lb
      have hg_norm : ‖g (circleMap 0 ρ θ)‖ ≤ 1 / (1 - ρ) := by
        simp only [g, norm_inv]
        simpa [one_div] using inv_anti₀ h1ρ hderiv_lb
      calc
        ‖g (circleMap 0 ρ θ)‖ ^ 2 ≤ (1 / (1 - ρ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
        _ = 1 / (1 - ρ) ^ 2 := by rw [one_div, inv_pow, one_div]
    have hcont : ContinuousOn (fun θ : ℝ ↦ ‖g (circleMap 0 ρ θ)‖ ^ 2)
        (Set.Icc 0 (2 * Real.pi)) := by
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.norm ?_
      refine hg.continuousOn.comp (continuous_circleMap 0 ρ).continuousOn fun θ _ ↦ ?_
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
      exact hρ1
    have hint := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hcont.intervalIntegrable_of_Icc (by positivity))
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (circleMap 0 ρ θ)‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 / (1 - ρ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 1 / (1 - ρ) ^ 2 := by field_simp [Real.pi_pos.ne']
  have hsum_ck_sq : ∀ M : ℕ,
      (∑ k ∈ Finset.Icc 1 M, ‖Complex.taylorCoeffZero g k‖ ^ 2 * ρ ^ (2 * k)) ≤
        (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := fun M ↦ by
    have hparse := Complex.sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean hg hρ0.le hρ1 M
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M)] at hparse
    have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have h0 : ‖Complex.taylorCoeffZero g 0‖ ^ 2 * ρ ^ (2 * 0) = 1 := by simp [hg0]
    rw [h0, hIco] at hparse
    have hle := hparse.trans hmean_g
    have hid : 1 / (1 - ρ) ^ 2 - 1 = (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := by
      have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
      field_simp [h1ρ]
      ring
    linarith
  have hck_bd : ∀ k : ℕ, 1 ≤ k →
      ‖Complex.taylorCoeffZero g k‖ * ρ ^ k ≤ Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ) := fun k hk ↦ by
    have hsingle : ‖Complex.taylorCoeffZero g k‖ ^ 2 * ρ ^ (2 * k) ≤
        ∑ j ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero g j‖ ^ 2 * ρ ^ (2 * j) :=
      Finset.single_le_sum (f := fun j ↦ ‖Complex.taylorCoeffZero g j‖ ^ 2 * ρ ^ (2 * j))
        (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    have hsq : (‖Complex.taylorCoeffZero g k‖ * ρ ^ k) ^ 2 ≤ (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := by
      have h := hsingle.trans (hsum_ck_sq k)
      calc
        (‖Complex.taylorCoeffZero g k‖ * ρ ^ k) ^ 2
            = ‖Complex.taylorCoeffZero g k‖ ^ 2 * ρ ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
        _ ≤ (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := h
    have hnum_nn : 0 ≤ 2 * ρ - ρ ^ 2 := by nlinarith
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hrhs : (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)) ^ 2 = (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hnum_nn]
    have hsq' : (‖Complex.taylorCoeffZero g k‖ * ρ ^ k) ^ 2 ≤
        (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq' (div_nonneg (Real.sqrt_nonneg _) h1ρ.le)
  let h : ℂ → ℂ := fun w ↦ deriv (sectionPoly n f) w * g w - 1
  have hd_sn : DifferentiableOn ℂ (deriv (sectionPoly n f)) (Metric.ball 0 1) :=
    fun w _ ↦ ((hasDerivAt_deriv_sectionPoly n f w).differentiableAt).differentiableWithinAt
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hd_sn.mul hg).sub (differentiableOn_const 1)
  have hprod_id : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w * g w = 1 := fun w hw ↦
    mul_inv_cancel₀ (hf.deriv_ne_zero hw)
  have hh_zero_lt : ∀ m : ℕ, m < n → Complex.taylorCoeffZero h m = 0 := fun m hm ↦ by
    have hmul := taylorCoeffZero_mul_eq_cauchy hd_sn hg m
    have h1 := taylorCoeffZero_mul_eq_cauchy hd1 hg m
    have hprod_one : Complex.taylorCoeffZero (fun w ↦ deriv f w * g w) m =
        Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m := by
      refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ ?_) m
      rw [hprod_id w hw]
      exact Complex.hasSum_taylorCoeffZero_mul_pow (differentiableOn_const 1) hw
    have hcongr_sum : ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero (deriv (sectionPoly n f)) j * Complex.taylorCoeffZero g (m - j) =
        ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (m - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hm
      simp [taylorCoeffZero_deriv_sectionPoly_eq n j, hjn]
    have hh_sub : Complex.taylorCoeffZero h m =
        Complex.taylorCoeffZero (fun w ↦ deriv (sectionPoly n f) w * g w) m -
          Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m :=
      taylorCoeffZero_sub_on_ball (hd_sn.mul hg) (differentiableOn_const 1) m
    rw [hh_sub, hmul, hcongr_sum, ← h1, hprod_one, sub_self]
  have hh_n : Complex.taylorCoeffZero h n = -Complex.taylorCoeffZero (deriv f) n := by
    have hmul := taylorCoeffZero_mul_eq_cauchy hd_sn hg n
    have h1 := taylorCoeffZero_mul_eq_cauchy hd1 hg n
    have hprod_one : Complex.taylorCoeffZero (fun w ↦ deriv f w * g w) n =
        Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n := by
      refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ ?_) n
      rw [hprod_id w hw]
      exact Complex.hasSum_taylorCoeffZero_mul_pow (differentiableOn_const 1) hw
    have hh_sub : Complex.taylorCoeffZero h n =
        Complex.taylorCoeffZero (fun w ↦ deriv (sectionPoly n f) w * g w) n -
          Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n :=
      taylorCoeffZero_sub_on_ball (hd_sn.mul hg) (differentiableOn_const 1) n
    rw [hh_sub, hmul, ← hprod_one, h1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range n,
        Complex.taylorCoeffZero (deriv (sectionPoly n f)) j * Complex.taylorCoeffZero g (n - j) =
        ∑ j ∈ Finset.range n,
        Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (n - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [taylorCoeffZero_deriv_sectionPoly_eq n j, hj]
    rw [hhead]
    simp [taylorCoeffZero_deriv_sectionPoly_eq, hg0]
  have hh_n_bd : ‖Complex.taylorCoeffZero h n‖ ≤ 1 / (n : ℝ) := by
    rw [hh_n, norm_neg, taylorCoeffZero_deriv_aux f n, norm_mul, Complex.norm_natCast]
    have hc := norm_taylorCoeffZero_le hf (by norm_num) (by omega : 2 ≤ n + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcast : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      push_cast; ring
    calc
      ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 1)‖
          ≤ ((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) := by
            gcongr
      _ = 1 / (n : ℝ) := by
          rw [hcast]
          have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, hn_pos.ne']
  have hh_tail_bd : ∀ m : ℕ, n + 1 ≤ m →
      ‖Complex.taylorCoeffZero h m‖ * ρ ^ m ≤
        (Real.pi / Real.sqrt 6 + 1) * Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ) := by
    intro m hm
    have hh_sub : Complex.taylorCoeffZero h m =
        Complex.taylorCoeffZero (fun w ↦ deriv (sectionPoly n f) w * g w) m := by
      dsimp only [h]
      rw [taylorCoeffZero_sub_on_ball (f₁ := fun w ↦ deriv (sectionPoly n f) w * g w)
        (hd_sn.mul hg) (differentiableOn_const 1) m]
      have hconst : Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m = 0 := by
        let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
        have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) 1 := by
          intro w _
          have h0 : (∑ k ∈ Finset.range 1, a k * w ^ k) = 1 := by simp [a]
          rw [← h0]
          exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
            have hk0 : k ≠ 0 := by rw [Finset.mem_range] at hk; omega
            simp [a, hk0]
        simpa [a, show m ≠ 0 by omega] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum m
      rw [hconst, sub_zero]
    rw [hh_sub, taylorCoeffZero_mul_eq_cauchy hd_sn hg m]
    have hsplit_range : Finset.range (m + 1) =
        insert 0 (Finset.Icc 1 (n - 1) ∪ Finset.Icc n m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hsum_eq : ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero (deriv (sectionPoly n f)) j * Complex.taylorCoeffZero g (m - j) =
        Complex.taylorCoeffZero g m + ∑ j ∈ Finset.Icc 1 (n - 1),
          Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (m - j) := by
      have htop : ∀ j ∈ Finset.Icc n m,
          Complex.taylorCoeffZero (deriv (sectionPoly n f)) j * Complex.taylorCoeffZero g (m - j) =
            0 := fun j hj ↦ by
        have hjn : ¬ j < n := by have := (Finset.mem_Icc.mp hj).1; omega
        simp [taylorCoeffZero_deriv_sectionPoly_eq, hjn]
      have hdisj : Disjoint (Finset.Icc 1 (n - 1)) (Finset.Icc n m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have := (Finset.mem_Icc.mp hj1).2
        have := (Finset.mem_Icc.mp hj2).1
        omega
      have hnot0 : 0 ∉ Finset.Icc 1 (n - 1) ∪ Finset.Icc n m := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [hsplit_range, Finset.sum_insert hnot0, Finset.sum_union hdisj,
        Finset.sum_eq_zero htop, add_zero]
      have h0 : Complex.taylorCoeffZero (deriv (sectionPoly n f)) 0 = 1 := by
        rw [Complex.taylorCoeffZero_zero,
          deriv_sectionPoly_zero (by omega : 1 ≤ n) hf.isNormalizedAnalytic.deriv_zero]
      rw [h0, Nat.sub_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := by have := (Finset.mem_Icc.mp hj).2; omega
      simp [taylorCoeffZero_deriv_sectionPoly_eq, hjn]
    rw [hsum_eq]
    have hnorm_sum : ‖Complex.taylorCoeffZero g m + ∑ j ∈ Finset.Icc 1 (n - 1),
        Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (m - j)‖ ≤
        ‖Complex.taylorCoeffZero g m‖ + ∑ j ∈ Finset.Icc 1 (n - 1),
          ‖Complex.taylorCoeffZero (deriv f) j‖ * ‖Complex.taylorCoeffZero g (m - j)‖ := by
      have htail := (norm_sum_le (Finset.Icc 1 (n - 1)) fun j ↦
        Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (m - j)).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      exact (norm_add_le _ _).trans (add_le_add le_rfl htail)
    have hmul_rho : (‖Complex.taylorCoeffZero g m‖ + ∑ j ∈ Finset.Icc 1 (n - 1),
        ‖Complex.taylorCoeffZero (deriv f) j‖ * ‖Complex.taylorCoeffZero g (m - j)‖) * ρ ^ m ≤
        Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ) +
          (Real.pi / Real.sqrt 6) * (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)) := by
      rw [add_mul, Finset.sum_mul]
      refine add_le_add (hck_bd m (by omega)) ?_
      have hterm_le : ∀ j ∈ Finset.Icc 1 (n - 1),
          ‖Complex.taylorCoeffZero (deriv f) j‖ * ‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ m ≤
            (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have halpha : ‖Complex.taylorCoeffZero (deriv f) j‖ ≤ 1 / (j : ℝ) := by
          rw [taylorCoeffZero_deriv_aux f j, norm_mul, Complex.norm_natCast]
          have hc := norm_taylorCoeffZero_le hf (by norm_num) (by omega : 2 ≤ j + 1)
          have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
          have hj1ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) =
              ((j + 1 : ℕ) : ℝ) * (j : ℝ) := by push_cast; ring
          calc
            ((j + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (j + 1)‖
                ≤ ((j + 1 : ℕ) : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1))) := by
                  gcongr
            _ = 1 / (j : ℝ) := by rw [hcast]; field_simp [hj1ne, hjpos.ne']
        have hpow_le : ρ ^ m ≤ ρ ^ (m - j) :=
          pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.sub_le m j)
        calc
          ‖Complex.taylorCoeffZero (deriv f) j‖ * ‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ m
              ≤ (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ m) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right halpha (by positivity)
          _ ≤ (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) := by
                gcongr
      have hcs : (∑ j ∈ Finset.Icc 1 (n - 1),
          (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j))) ^ 2 ≤
          (∑ j ∈ Finset.Icc 1 (n - 1), (1 / (j : ℝ)) ^ 2) *
            (∑ j ∈ Finset.Icc 1 (n - 1),
              (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (n - 1))
          (fun j ↦ (1 / (j : ℝ))) (fun j ↦ ‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j))
      have hsum_c : (∑ j ∈ Finset.Icc 1 (n - 1),
          (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) ^ 2) ≤
          (2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2 := by
        have hbij : ∑ j ∈ Finset.Icc 1 (n - 1),
            (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) ^ 2 ≤
            ∑ k ∈ Finset.Icc 1 m, ‖Complex.taylorCoeffZero g k‖ ^ 2 * ρ ^ (2 * k) := by
          have hinj : ∀ j₁ ∈ Finset.Icc 1 (n - 1), ∀ j₂ ∈ Finset.Icc 1 (n - 1),
              m - j₁ = m - j₂ → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ h ↦ by
            have := (Finset.mem_Icc.mp hj₁).2
            have := (Finset.mem_Icc.mp hj₂).2
            omega
          have hle_sum : ∑ j ∈ Finset.Icc 1 (n - 1),
              (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) ^ 2 =
              ∑ k ∈ (Finset.Icc 1 (n - 1)).image (fun j ↦ m - j),
                ‖Complex.taylorCoeffZero g k‖ ^ 2 * ρ ^ (2 * k) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, ← pow_mul, mul_comm (m - j) 2]
          rw [hle_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ by positivity
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hjn := (Finset.mem_Icc.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact hbij.trans (hsum_ck_sq m)
      have hsum_pi : (∑ j ∈ Finset.Icc 1 (n - 1), (1 / (j : ℝ)) ^ 2) ≤ Real.pi ^ 2 / 6 :=
        sum_inv_sq_Icc_le_pi_sq_div_six (n - 1)
      have hnum_nn : 0 ≤ 2 * ρ - ρ ^ 2 := by nlinarith
      have hprod_sq : (∑ j ∈ Finset.Icc 1 (n - 1),
          (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j))) ^ 2 ≤
          ((Real.pi / Real.sqrt 6) * (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ))) ^ 2 := by
        have hrhs : ((Real.pi / Real.sqrt 6) * (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ))) ^ 2 =
            (Real.pi ^ 2 / 6) * ((2 * ρ - ρ ^ 2) / (1 - ρ) ^ 2) := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnum_nn]
        rw [hrhs]
        exact hcs.trans (mul_le_mul hsum_pi hsum_c (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))
      have hsqrt_le : ∑ j ∈ Finset.Icc 1 (n - 1),
          (1 / (j : ℝ)) * (‖Complex.taylorCoeffZero g (m - j)‖ * ρ ^ (m - j)) ≤
          (Real.pi / Real.sqrt 6) * (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)) :=
        le_of_sq_le_sq hprod_sq (by positivity)
      exact (Finset.sum_le_sum hterm_le).trans hsqrt_le
    calc
      ‖Complex.taylorCoeffZero g m + ∑ j ∈ Finset.Icc 1 (n - 1),
          Complex.taylorCoeffZero (deriv f) j * Complex.taylorCoeffZero g (m - j)‖ * ρ ^ m
          ≤ (‖Complex.taylorCoeffZero g m‖ + ∑ j ∈ Finset.Icc 1 (n - 1),
              ‖Complex.taylorCoeffZero (deriv f) j‖ * ‖Complex.taylorCoeffZero g (m - j)‖) *
              ρ ^ m := mul_le_mul_of_nonneg_right hnorm_sum (by positivity)
      _ ≤ Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ) +
            (Real.pi / Real.sqrt 6) * (Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)) := hmul_rho
      _ = (Real.pi / Real.sqrt 6 + 1) * Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ) := by ring
  have hsum_h := Complex.hasSum_taylorCoeffZero_mul_pow hh_diff hz_ball
  have hshift_n := (hasSum_nat_add_iff' n).mpr hsum_h
  have hpart_zero : ∑ m ∈ Finset.range n, Complex.taylorCoeffZero h m * z ^ m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [hh_zero_lt m (Finset.mem_range.mp hm), zero_mul]
  rw [hpart_zero, sub_zero] at hshift_n
  have hshift_n1 := (hasSum_nat_add_iff' 1).mpr hshift_n
  simp only [Finset.sum_range_one, zero_add] at hshift_n1
  set A : ℝ := (Real.pi / Real.sqrt 6 + 1) * Real.sqrt (2 * ρ - ρ ^ 2) / (1 - ρ)
  have hgeom_ratio : ‖z‖ / ρ < 1 := (div_lt_one hρ0).mpr hz
  have hbound_tail : Summable (fun k : ℕ ↦ A * (‖z‖ / ρ) ^ (k + n + 1)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ k + n + 1) :=
      fun a b (hab : a + n + 1 = b + n + 1) ↦ by omega
    exact ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖z‖ / ρ)
      hgeom_ratio).comp_injective hinj).mul_left A
  have hterm_tail : ∀ k : ℕ, ‖Complex.taylorCoeffZero h (k + 1 + n) * z ^ (k + 1 + n)‖ ≤
      A * (‖z‖ / ρ) ^ (k + n + 1) := fun k ↦ by
    have hρk : ρ ^ (k + 1 + n) ≠ 0 := pow_ne_zero _ hρ0.ne'
    have hbd := hh_tail_bd (k + 1 + n) (by omega)
    have hpow_eq : ‖z ^ (k + 1 + n)‖ = ρ ^ (k + 1 + n) * (‖z‖ / ρ) ^ (k + n + 1) := by
      rw [norm_pow, div_pow, show k + 1 + n = k + n + 1 by omega]
      field_simp [hρk]
    rw [norm_mul, hpow_eq]
    calc
      ‖Complex.taylorCoeffZero h (k + 1 + n)‖ * (ρ ^ (k + 1 + n) * (‖z‖ / ρ) ^ (k + n + 1))
          = (‖Complex.taylorCoeffZero h (k + 1 + n)‖ * ρ ^ (k + 1 + n)) *
              (‖z‖ / ρ) ^ (k + n + 1) := by ring
      _ ≤ A * (‖z‖ / ρ) ^ (k + n + 1) := mul_le_mul_of_nonneg_right hbd (by positivity)
  have hnorm_tail : ‖h z - Complex.taylorCoeffZero h n * z ^ n‖ ≤
      ∑' k : ℕ, A * (‖z‖ / ρ) ^ (k + n + 1) :=
    hasSum_norm_le_tsum hshift_n1 hbound_tail hterm_tail
  have htail_val : (∑' k : ℕ, A * (‖z‖ / ρ) ^ (k + n + 1)) =
      ‖z‖ ^ n * ((Real.pi / Real.sqrt 6 + 1) *
        (‖z‖ * Real.sqrt (2 * ρ - ρ ^ 2) / (ρ ^ n * (1 - ρ) * (ρ - ‖z‖)))) := by
    rw [tsum_mul_left]
    have h1 : (∑' k : ℕ, (‖z‖ / ρ) ^ (k + n + 1)) =
        (‖z‖ / ρ) ^ (n + 1) * ∑' k : ℕ, (‖z‖ / ρ) ^ k := by
      simp_rw [show ∀ k : ℕ, k + n + 1 = (n + 1) + k by intro k; omega, pow_add, tsum_mul_left]
    rw [h1, tsum_geometric_of_lt_one (by positivity : 0 ≤ ‖z‖ / ρ) hgeom_ratio]
    have hgeom_den : 1 - ‖z‖ / ρ = (ρ - ‖z‖) / ρ := by field_simp [hρ0.ne']
    have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
    have hρz : ρ - ‖z‖ ≠ 0 := (sub_pos.mpr hz).ne'
    rw [hgeom_den, div_pow, pow_succ', pow_succ']
    dsimp only [A]
    field_simp [hρ0.ne', h1ρ, hρz]
  have hh_eq : deriv (sectionPoly n f) z / deriv f z - 1 = h z := by
    simp only [h, g, div_eq_mul_inv]
  rw [hh_eq]
  calc
    ‖h z‖ =
        ‖Complex.taylorCoeffZero h n * z ^ n + (h z - Complex.taylorCoeffZero h n * z ^ n)‖ := by
        ring_nf
    _ ≤ ‖Complex.taylorCoeffZero h n * z ^ n‖ + ‖h z - Complex.taylorCoeffZero h n * z ^ n‖ :=
        norm_add_le _ _
    _ ≤ (1 / (n : ℝ)) * ‖z‖ ^ n +
          ‖z‖ ^ n * ((Real.pi / Real.sqrt 6 + 1) *
            (‖z‖ * Real.sqrt (2 * ρ - ρ ^ 2) / (ρ ^ n * (1 - ρ) * (ρ - ‖z‖)))) := by
        refine add_le_add ?_ (hnorm_tail.trans_eq htail_val)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right hh_n_bd (by positivity)
    _ = ‖z‖ ^ n * (1 / (n : ℝ) +
          (Real.pi / Real.sqrt 6 + 1) *
            (‖z‖ * Real.sqrt (2 * ρ - ρ ^ 2) / (ρ ^ n * (1 - ρ) * (ρ - ‖z‖)))) := by ring

end RogosinskiAndDerivRatio

end Papers.arxiv_2406_13328
