module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2403_01441.AsymptoticBounds
public import Papers.arxiv_2403_01441.BryanFulman
public import Papers.arxiv_2403_01441.CaseTwenty
public import Papers.arxiv_2403_01441.Defs
public import Papers.arxiv_2403_01441.ExceptionClassification
public import Papers.arxiv_2403_01441.PartProductBounds

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_01441.LeadingAsymptotics

/-!
# Main Asymptotic Classification, Explicit Bounds, Corollaries, and Remark 3.4

Proof of Theorem 1.2, Corollary 1.3 (`\label{lineareschranken}`, including
verification of both the proof-derived `caseTwentyConst` threshold and the literal `main.tex:341`
variant), Corollaries 1.5 and 1.6 on arbitrarily large exceptions and threshold unboundedness,
Remark 3.4, Table 6 (`\label{schrankenn}`, $1 \le n \le 20$), and
compiling counterexamples to literal unamended statements in `main.tex:738, 851` for
Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of pairwise commuting
permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024). Proved under standard Lean
axioms.

## Main declarations

- Linear bounds & Corollary 1.3 (`main.tex:326–353`):
  `Papers.arxiv_2403_01441.kappaBound`,
  `Papers.arxiv_2403_01441.kappaBoundLit`,
  `Papers.arxiv_2403_01441.corollary_lineareschranken`,
  `Papers.arxiv_2403_01441.corollary_lineareschranken_lit`.
- Main mod-3 asymptotic log-concavity classification (`main.tex:161–168, 313–321`):
  `Papers.arxiv_2403_01441.theorem_main`,
  `Papers.arxiv_2403_01441.theorem_main_finite`,
  `Papers.arxiv_2403_01441.logConcave_cofinite_iff_three_dvd_of_twenty_le`.
- Corollaries 1.5 and 1.6 (`main.tex:444–463`):
  `Papers.arxiv_2403_01441.corollary_one_five`,
  `Papers.arxiv_2403_01441.corollary_one_six`,
  `Papers.arxiv_2403_01441.corollary_one_six_logConcave`,
  `Papers.arxiv_2403_01441.not_exists_pos_threshold_at_one`,
  `Papers.arxiv_2403_01441.not_eventually_eventually_logConcave`.
- Remark 3.4, Table 6, and literal-bound counterexamples (`main.tex:738, 840–886`):
  `Papers.arxiv_2403_01441.logBoundL`,
  `Papers.arxiv_2403_01441.logBoundLLit`,
  `Papers.arxiv_2403_01441.commutingPermDiscr_of_logBoundL`,
  `Papers.arxiv_2403_01441.tableSixCeil_eq`,
  `Papers.arxiv_2403_01441.tableSixCeil_lit_twenty_eq`,
  `Papers.arxiv_2403_01441.not_main_tex_738_eq`,
  `Papers.arxiv_2403_01441.not_logBoundLErr_three_ceil_eq_forty`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 1 (`main.tex:161–168`): `n ≥ 20` log-concavity characterization `3 ∣ n`.
  - Section 1.2 (`main.tex:313–353`): Theorem 1.2 and Corollary 1.3.
  - Section 1.4 (`main.tex:444–463`): Corollaries 1.5 and 1.6.
  - Section 3.3–3.4 (`main.tex:738, 840–886`): Remark 3.4 and
    Table 6.

## Formalization Notes

See `README.md#formalization-notes` for `main.tex:738` (dropped `1 +` on the RHS logarithm)
and `main.tex:851` (transposed exponent `3^{3n/2}` giving `⌈L(3)⌉ = 63 ≠ 40`), plus `README.md`
for `1 / (6! 2^6)` vs `C_2(20)` at `main.tex:341, 859`.
-/

public section

namespace Papers.arxiv_2403_01441

open Combinatorics

/-! ### Corollary 1.3: Explicit Linear Thresholds -/

/-- Corrected linear threshold function $\kappa(n)$ (`main.tex:330–345`, using `caseTwentyConst`
at $n = 20$ from `main.tex:820–826`). -/
def kappaBound (n : ℕ) : ℚ :=
  if n = 2 then 2
  else if n = 20 then 1 + 15 * (caseTwentyConst - 1)
  else match n % 3 with
    | 0 => 1 + 8 * (((n / 3).factorial : ℚ) ^ 2 *
        (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * n / 3) - 1)
    | 1 => 1 + 8 * (((((n - 1) / 3).factorial : ℚ) *
        (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 * 2 * (3 : ℚ) ^ (2 * (n - 1) / 3) - 1)
    | _ => if n ≤ 17 then
        1 + 8 * (71 * (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
          (Fintype.card (Nat.Partition (n + 1)) : ℚ) - 1)
      else
        1 + 8 * (97 * (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
          (Fintype.card (Nat.Partition n) : ℚ) - 1)

/-- Definitional unfolding of `kappaBound`. -/
theorem kappaBound_def (n : ℕ) :
    kappaBound n =
      if n = 2 then 2
      else if n = 20 then 1 + 15 * (caseTwentyConst - 1)
      else match n % 3 with
        | 0 => 1 + 8 * (((n / 3).factorial : ℚ) ^ 2 *
            (Fintype.card (Nat.Partition (n - 1)) : ℚ) *
            (Fintype.card (Nat.Partition (n + 1)) : ℚ) * (3 : ℚ) ^ (2 * n / 3) - 1)
        | 1 => 1 + 8 * (((((n - 1) / 3).factorial : ℚ) *
            (Fintype.card (Nat.Partition n) : ℚ)) ^ 2 * 2 * (3 : ℚ) ^ (2 * (n - 1) / 3) - 1)
        | _ => if n ≤ 17 then
            1 + 8 * (71 * (2 : ℚ) ^ ((n + 1) / 3) * (((n + 1) / 3).factorial : ℚ) *
              (Fintype.card (Nat.Partition (n + 1)) : ℚ) - 1)
          else
            1 + 8 * (97 * (2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ) *
              (Fintype.card (Nat.Partition n) : ℚ) - 1) := by
  rfl

/-- Literal `main.tex:330–345` linear threshold function $\kappa_{\mathrm{lit}}(n)$, retaining
$1/(6!\,2^6)$ in place of $C_2(20)$ at `n = 20` (`main.tex:341`). -/
def kappaBoundLit (n : ℕ) : ℚ :=
  if n = 20 then
    1 + 15 * (((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) *
        2 ^ 10 / 211) *
      ((1 / ((Nat.factorial 6 : ℚ) * 2 ^ 6) + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
        (Fintype.card (Nat.Partition 20) : ℚ) / ((Nat.factorial 6 : ℚ) * 2 ^ 5)) - 1)
  else kappaBound n

/-- Definitional unfolding of `kappaBoundLit`. -/
theorem kappaBoundLit_def (n : ℕ) :
    kappaBoundLit n =
      if n = 20 then
        1 + 15 * (((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) *
            2 ^ 10 / 211) *
          ((1 / ((Nat.factorial 6 : ℚ) * 2 ^ 6) + (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
            (Fintype.card (Nat.Partition 20) : ℚ) / ((Nat.factorial 6 : ℚ) * 2 ^ 5)) - 1)
      else kappaBound n := by
  rw [kappaBoundLit]

private lemma caseTwentyConst_eq : caseTwentyConst = 52589949833273335 / 1266 := by
  rw [caseTwentyConst_def, subleadingCoeffC2_20_def,
    show (20 : ℕ) = 3 * 6 + 2 by rfl, leadingCoeffC1_three_mul_add_two,
    card_partition_le_twentyone (by decide), show Nat.factorial 3 = 6 by decide,
    show Nat.factorial 4 = 24 by decide, show Nat.factorial 6 = 720 by decide,
    show Nat.factorial 7 = 5040 by decide]
  norm_num

/-- At `n = 20`, the literal `main.tex:341` threshold satisfies `27 ≤ kappaBoundLit 20` and is
strictly smaller than `kappaBound 20`. -/
theorem kappaBoundLit_twenty_bounds :
    (27 : ℚ) ≤ kappaBoundLit 20 ∧ kappaBoundLit 20 < kappaBound 20 := by
  rw [kappaBoundLit_def, kappaBound_def]
  simp only [↓reduceIte, show (20 : ℕ) ≠ 2 by decide]
  rw [caseTwentyConst_eq, card_partition_le_twentyone (by decide),
    show Nat.factorial 3 = 6 by decide, show Nat.factorial 6 = 720 by decide,
    show Nat.factorial 7 = 5040 by decide]
  norm_num

/-- Explicit linear threshold classification: for every `1 ≤ n` and `ℓ` with `kappaBound n ≤ ℓ`,
`Δ_ℓ(n) > 0` when `n % 3 = 0` or (`n % 3 = 2 ∧ n < 20`), and `Δ_ℓ(n) < 0` when `n % 3 = 1` or
(`n % 3 = 2 ∧ 20 ≤ n`). -/
theorem corollary_lineareschranken {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : kappaBound n ≤ (ℓ : ℚ)) :
    (n % 3 = 0 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 1 → commutingPermDiscr ℓ n < 0) ∧
      (n % 3 = 2 → n < 20 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 2 → 20 ≤ n → commutingPermDiscr ℓ n < 0) := by
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_, fun hmod hlt ↦ ?_, fun hmod hge ↦ ?_⟩
  · have hn2 : n ≠ 2 := by omega
    have hn20 : n ≠ 20 := by omega
    rw [kappaBound_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
    exact commutingPermDiscr_pos_of_linear_mod_zero (by omega) hmod hℓ
  · have hn2 : n ≠ 2 := by omega
    have hn20 : n ≠ 20 := by omega
    rw [kappaBound_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
    exact commutingPermDiscr_neg_of_linear_mod_one hn hmod hℓ
  · by_cases hn2 : n = 2
    · subst hn2
      rw [kappaBound_def, ite_eq_left rfl] at hℓ
      have hℓ2 : 2 ≤ ℓ := by exact_mod_cast hℓ
      exact commutingPermDiscr_two_right_pos hℓ2
    · have hn20 : n ≠ 20 := by omega
      have hn5 : 5 ≤ n := by omega
      have hn17 : n ≤ 17 := by omega
      rw [kappaBound_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
      simp only [ite_eq_left hn17] at hℓ
      exact commutingPermDiscr_pos_of_linear_mod_two_le_seventeen hn5 hn17 hmod hℓ
  · by_cases hn20 : n = 20
    · subst hn20
      rw [kappaBound_def, ite_eq_right (by decide : (20 : ℕ) ≠ 2), ite_eq_left rfl] at hℓ
      exact commutingPermDiscr_twenty_neg_of_linear_bound hℓ
    · have hn2 : n ≠ 2 := by omega
      have hn23 : 23 ≤ n := by omega
      have hnot17 : ¬ n ≤ 17 := by omega
      rw [kappaBound_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
      simp only [ite_eq_right hnot17] at hℓ
      exact commutingPermDiscr_neg_of_linear_mod_two_twentythree_le hn23 hmod hℓ

/-- Linear threshold sign classification using `kappaBoundLit n ≤ ℓ` for all `1 ≤ n` (handling
`n = 20` via the finite exception classification for `ℓ ≥ 27`). -/
theorem corollary_lineareschranken_lit {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : kappaBoundLit n ≤ (ℓ : ℚ)) :
    (n % 3 = 0 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 1 → commutingPermDiscr ℓ n < 0) ∧
      (n % 3 = 2 → n < 20 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 2 → 20 ≤ n → commutingPermDiscr ℓ n < 0) := by
  by_cases hn20 : n = 20
  · subst hn20
    refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ hlt ↦ by omega, fun _ _ ↦ ?_⟩
    have h27 : (27 : ℚ) ≤ (ℓ : ℚ) := kappaBoundLit_twenty_bounds.1.trans hℓ
    have h27n : 27 ≤ ℓ := by exact_mod_cast h27
    rw [← isException_def, exception_classification_one_to_twenty 20 ℓ (by decide) le_rfl]
    exact h27n
  · rw [kappaBoundLit_def, ite_eq_right hn20] at hℓ
    exact corollary_lineareschranken hn hℓ

/-! ### Theorem 1.2 and `n ≥ 20` Characterization -/

private lemma eventually_atTop_kappa (n : ℕ)
    (P : ℕ → Prop) (h : ∀ ℓ : ℕ, kappaBound n ≤ (ℓ : ℚ) → P ℓ) :
    ∀ᶠ ℓ in Filter.atTop, P ℓ := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈kappaBound n⌉₊, fun ℓ hℓ ↦ h ℓ ?_⟩
  exact (Nat.le_ceil (kappaBound n)).trans (Nat.cast_le.mpr hℓ)

/-- Asymptotic mod-3 log-concavity and strict log-convexity classification of `{N_ℓ(n)}` as
`ℓ → ∞` for every fixed `n ≥ 2`. -/
theorem theorem_main {n : ℕ} (hn : 2 ≤ n) :
    (n % 3 = 0 → ∀ᶠ ℓ in Filter.atTop, IsLogConcaveAt (commutingPermNorm ℓ) n) ∧
      (n % 3 = 1 → ∀ᶠ ℓ in Filter.atTop, IsStrictLogConvexAt (commutingPermNorm ℓ) n) ∧
      (n % 3 = 2 → n < 20 →
        ∀ᶠ ℓ in Filter.atTop, IsLogConcaveAt (commutingPermNorm ℓ) n) ∧
      (n % 3 = 2 → 20 ≤ n →
        ∀ᶠ ℓ in Filter.atTop, IsStrictLogConvexAt (commutingPermNorm ℓ) n) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun hmod ↦ eventually_atTop_kappa n _ fun ℓ hℓ ↦ ?_,
      fun hmod ↦ eventually_atTop_kappa n _ fun ℓ hℓ ↦ ?_,
      fun hmod hlt ↦ eventually_atTop_kappa n _ fun ℓ hℓ ↦ ?_,
      fun hmod hge ↦ eventually_atTop_kappa n _ fun ℓ hℓ ↦ ?_⟩
  · rw [← logConcaveDiscr_nonneg_iff hn1, ← commutingPermDiscr_def]
    exact ((corollary_lineareschranken hn1 hℓ).1 hmod).le
  · rw [← logConcaveDiscr_neg_iff, ← commutingPermDiscr_def]
    exact (corollary_lineareschranken hn1 hℓ).2.1 hmod
  · rw [← logConcaveDiscr_nonneg_iff hn1, ← commutingPermDiscr_def]
    exact ((corollary_lineareschranken hn1 hℓ).2.2.1 hmod hlt).le
  · rw [← logConcaveDiscr_neg_iff, ← commutingPermDiscr_def]
    exact (corollary_lineareschranken hn1 hℓ).2.2.2 hmod hge

private lemma finite_compl_of_eventually_atTop {P : ℕ → Prop} (h : ∀ᶠ ℓ in Filter.atTop, P ℓ) :
    {ℓ : ℕ | ¬ P ℓ}.Finite := by
  rw [Filter.eventually_atTop] at h
  rcases h with ⟨L, hL⟩
  refine (Set.finite_lt_nat L).subset fun ℓ hℓ ↦ ?_
  change ¬ P ℓ at hℓ
  exact Nat.lt_of_not_le fun hge ↦ hℓ (hL ℓ hge)

/-- Cofinite (`Set.Finite` exception-set) asymptotic mod-3 log-concavity classification of
`{N_ℓ(n)}` for every fixed `n ≥ 2`. -/
theorem theorem_main_finite {n : ℕ} (hn : 2 ≤ n) :
    (n % 3 = 0 → {ℓ : ℕ | ¬ IsLogConcaveAt (commutingPermNorm ℓ) n}.Finite) ∧
      (n % 3 = 1 → {ℓ : ℕ | ¬ IsStrictLogConvexAt (commutingPermNorm ℓ) n}.Finite) ∧
      (n % 3 = 2 → n < 20 → {ℓ : ℕ | ¬ IsLogConcaveAt (commutingPermNorm ℓ) n}.Finite) ∧
      (n % 3 = 2 → 20 ≤ n → {ℓ : ℕ | ¬ IsStrictLogConvexAt (commutingPermNorm ℓ) n}.Finite) :=
  let h := theorem_main hn
  ⟨fun hm ↦ finite_compl_of_eventually_atTop (h.1 hm),
   fun hm ↦ finite_compl_of_eventually_atTop (h.2.1 hm),
   fun hm hlt ↦ finite_compl_of_eventually_atTop (h.2.2.1 hm hlt),
   fun hm hge ↦ finite_compl_of_eventually_atTop (h.2.2.2 hm hge)⟩

/-- For `n ≥ 20` (`main.tex:161–168`), `{N_ℓ(n)}` is log-concave at `n` for almost all `ℓ` if and
only if `3 ∣ n`. -/
theorem logConcave_cofinite_iff_three_dvd_of_twenty_le {n : ℕ} (hn : 20 ≤ n) :
    (∀ᶠ ℓ in Filter.atTop, IsLogConcaveAt (commutingPermNorm ℓ) n) ↔ 3 ∣ n := by
  have hm := theorem_main (by omega : 2 ≤ n)
  constructor
  · intro hev
    by_contra hdvd
    have hev_conv : ∀ᶠ ℓ in Filter.atTop, IsStrictLogConvexAt (commutingPermNorm ℓ) n := by
      have hlt := Nat.mod_lt n (by decide : 0 < 3)
      have hne0 : n % 3 ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h1 | h2
      · exact hm.2.1 h1
      · exact hm.2.2.2 h2 hn
    rw [Filter.eventually_atTop] at hev hev_conv
    rcases hev with ⟨L₁, hL₁⟩
    rcases hev_conv with ⟨L₂, hL₂⟩
    exact (hL₂ (max L₁ L₂) (le_max_right _ _)).not_isLogConcaveAt
      (hL₁ (max L₁ L₂) (le_max_left _ _))
  · intro hdvd
    exact hm.1 (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### Corollaries 1.5 and 1.6 (`main.tex:444–463`) -/

/-- For every `N : ℕ`, there exist `L : ℕ` and `n ≥ N` such that `Δ_ℓ(n) < 0` for all `ℓ ≥ L`. -/
theorem corollary_one_five (N : ℕ) :
    ∃ L : ℕ, ∃ n ≥ N, ∀ ℓ ≥ L, commutingPermDiscr ℓ n < 0 := by
  let n : ℕ := 3 * max N 20 + 2
  have hn20 : 20 ≤ n := by omega
  have hN : N ≤ n := by omega
  have hmod : n % 3 = 2 := by omega
  refine ⟨⌈kappaBound n⌉₊, n, hN, fun ℓ hℓ ↦ ?_⟩
  have hℓq : kappaBound n ≤ (ℓ : ℚ) :=
    (Nat.le_ceil (kappaBound n)).trans (Nat.cast_le.mpr hℓ)
  exact (corollary_lineareschranken (by omega : 1 ≤ n) hℓq).2.2.2 hmod hn20

/-- Any strict positivity threshold function `n₀ : ℕ → ℕ` such that `Δ_ℓ(n) > 0` for all
`2 ≤ ℓ` and `n ≥ n₀(ℓ)` is unbounded above (`¬ BddAbove (Set.range n₀)`). -/
theorem corollary_one_six {n₀ : ℕ → ℕ}
    (hn₀ : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ n : ℕ, n₀ ℓ ≤ n → 0 < commutingPermDiscr ℓ n) :
    ¬ BddAbove (Set.range n₀) := by
  rw [bddAbove_def]
  rintro ⟨M, hM⟩
  obtain ⟨L, n, hn_ge, hneg⟩ := corollary_one_five M
  have hle : n₀ (max L 2) ≤ M := hM (n₀ (max L 2)) ⟨max L 2, rfl⟩
  have hpos : 0 < commutingPermDiscr (max L 2) n :=
    hn₀ (max L 2) (le_max_right L 2) n (hle.trans hn_ge)
  exact absurd hpos (not_lt_of_gt (hneg (max L 2) (le_max_left L 2)))

/-- Any weak log-concavity threshold function `n₀ : ℕ → ℕ` such that `0 ≤ Δ_ℓ(n)` for all
`n ≥ n₀(ℓ)` and eventually all `ℓ` is unbounded above (`¬ BddAbove (Set.range n₀)`). -/
theorem corollary_one_six_logConcave {n₀ : ℕ → ℕ}
    (hn₀ : ∀ᶠ ℓ in Filter.atTop, ∀ n : ℕ, n₀ ℓ ≤ n → 0 ≤ commutingPermDiscr ℓ n) :
    ¬ BddAbove (Set.range n₀) := by
  rw [bddAbove_def]
  rintro ⟨M, hM⟩
  rw [Filter.eventually_atTop] at hn₀
  rcases hn₀ with ⟨L₁, hL₁⟩
  obtain ⟨L₂, n, hn_ge, hneg⟩ := corollary_one_five M
  have hle : n₀ (max L₁ L₂) ≤ M := hM (n₀ (max L₁ L₂)) ⟨max L₁ L₂, rfl⟩
  have hnn : 0 ≤ commutingPermDiscr (max L₁ L₂) n :=
    hL₁ (max L₁ L₂) (le_max_left _ _) n (hle.trans hn_ge)
  have hlt : commutingPermDiscr (max L₁ L₂) n < 0 := hneg (max L₁ L₂) (le_max_right _ _)
  linarith

/-- At `ℓ = 1`, no threshold `n₀ : ℕ` satisfies `Δ_1(n) > 0` for all `n ≥ n₀` (since
`Δ_1(n) = 0` for every `n`), explaining why strict positivity requires `2 ≤ ℓ`. -/
theorem not_exists_pos_threshold_at_one :
    ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < commutingPermDiscr 1 n := by
  rintro ⟨n₀, hn₀⟩
  have h := hn₀ n₀ le_rfl
  rw [commutingPermDiscr_one_left] at h
  exact lt_irrefl 0 h

/-- Unconditional unboundedness of log-concavity thresholds: no uniform bound `B : ℕ` satisfies
`0 ≤ Δ_ℓ(n)` for all `n ≥ B` and eventually all `ℓ`. -/
theorem not_eventually_eventually_logConcave :
    ¬ ∃ B : ℕ, ∀ᶠ ℓ in Filter.atTop, ∀ n : ℕ, B ≤ n → 0 ≤ commutingPermDiscr ℓ n := by
  rintro ⟨B, hev⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨L₁, hL₁⟩
  obtain ⟨L₂, n, hn_ge, hneg⟩ := corollary_one_five B
  have h0 : 0 ≤ commutingPermDiscr (max L₁ L₂) n := hL₁ (max L₁ L₂) (le_max_left _ _) n hn_ge
  have hlt : commutingPermDiscr (max L₁ L₂) n < 0 := hneg (max L₁ L₂) (le_max_right _ _)
  linarith

/-! ### Remark 3.4, Table 6, and Errata -/

/-- Corrected logarithmic threshold $L(n)$ (`main.tex:845–864`, using `3 ^ (2 * n / 3)` at
`n ≡ 0 mod 3` and `caseTwentyConst` at `n = 20`). -/
noncomputable def logBoundL (n : ℕ) : ℝ :=
  if n = 2 then 2
  else if n = 20 then 1 + Real.logb (16 / 15) (caseTwentyConst : ℝ)
  else match n % 3 with
    | 0 => 1 + Real.logb (9 / 8)
        ((((n / 3).factorial : ℕ) ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
          Fintype.card (Nat.Partition (n + 1)) * 3 ^ (2 * n / 3) : ℕ) : ℝ)
    | 1 => 1 + Real.logb (9 / 8)
        (((((n - 1) / 3).factorial * Fintype.card (Nat.Partition n)) ^ 2 * 2 *
          3 ^ (2 * (n - 1) / 3) : ℕ) : ℝ)
    | _ => if n ≤ 17 then
        1 + Real.logb (9 / 8)
          ((71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
            Fintype.card (Nat.Partition (n + 1)) : ℕ) : ℝ)
      else
        1 + Real.logb (9 / 8)
          ((97 * 2 ^ ((n - 2) / 3) * ((n - 2) / 3).factorial *
            Fintype.card (Nat.Partition n) : ℕ) : ℝ)

/-- Definitional unfolding of `logBoundL`. -/
theorem logBoundL_def (n : ℕ) :
    logBoundL n =
      if n = 2 then 2
      else if n = 20 then 1 + Real.logb (16 / 15) (caseTwentyConst : ℝ)
      else match n % 3 with
        | 0 => 1 + Real.logb (9 / 8)
            ((((n / 3).factorial : ℕ) ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
              Fintype.card (Nat.Partition (n + 1)) * 3 ^ (2 * n / 3) : ℕ) : ℝ)
        | 1 => 1 + Real.logb (9 / 8)
            (((((n - 1) / 3).factorial * Fintype.card (Nat.Partition n)) ^ 2 * 2 *
              3 ^ (2 * (n - 1) / 3) : ℕ) : ℝ)
        | _ => if n ≤ 17 then
            1 + Real.logb (9 / 8)
              ((71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
                Fintype.card (Nat.Partition (n + 1)) : ℕ) : ℝ)
          else
            1 + Real.logb (9 / 8)
              ((97 * 2 ^ ((n - 2) / 3) * ((n - 2) / 3).factorial *
                Fintype.card (Nat.Partition n) : ℕ) : ℝ) := by
  rfl

/-- Literal `main.tex:845–864` formula $L_{\mathrm{lit}}(n)$ with `3 ^ (3 * n / 2)` at
`n ≡ 0 mod 3` (`main.tex:851`) and `1 / (6! * 2^6)` at `n = 20` (`main.tex:859`). -/
noncomputable def logBoundLLit (n : ℕ) : ℝ :=
  if n = 20 then
    1 + Real.logb (16 / 15)
      (((Nat.factorial 3 : ℝ) * (Nat.factorial 6 : ℝ) * (Nat.factorial 7 : ℝ) * 2 ^ 10 / 211) *
        ((1 / ((Nat.factorial 6 : ℝ) * 2 ^ 6) + (Fintype.card (Nat.Partition 20) : ℝ)) ^ 2 +
          (Fintype.card (Nat.Partition 20) : ℝ) / ((Nat.factorial 6 : ℝ) * 2 ^ 5)))
  else if n % 3 = 0 then
    1 + Real.logb (9 / 8)
      (((n / 3).factorial : ℝ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℝ) *
        (Fintype.card (Nat.Partition (n + 1)) : ℝ) * (3 : ℝ) ^ ((3 * (n : ℝ)) / 2))
  else logBoundL n

/-- Definitional unfolding of `logBoundLLit`. -/
theorem logBoundLLit_def (n : ℕ) :
    logBoundLLit n =
      if n = 20 then
        1 + Real.logb (16 / 15)
          (((Nat.factorial 3 : ℝ) * (Nat.factorial 6 : ℝ) * (Nat.factorial 7 : ℝ) *
              2 ^ 10 / 211) *
            ((1 / ((Nat.factorial 6 : ℝ) * 2 ^ 6) +
                (Fintype.card (Nat.Partition 20) : ℝ)) ^ 2 +
              (Fintype.card (Nat.Partition 20) : ℝ) / ((Nat.factorial 6 : ℝ) * 2 ^ 5)))
      else if n % 3 = 0 then
        1 + Real.logb (9 / 8)
          (((n / 3).factorial : ℝ) ^ 2 * (Fintype.card (Nat.Partition (n - 1)) : ℝ) *
            (Fintype.card (Nat.Partition (n + 1)) : ℝ) * (3 : ℝ) ^ ((3 * (n : ℝ)) / 2))
      else logBoundL n := by
  rw [logBoundLLit]

private lemma nat_ne_nine_div_eight_pow (K : ℕ) {e : ℕ} (he : 1 ≤ e) :
    (K : ℚ) ≠ (9 / 8 : ℚ) ^ e := by
  intro heq
  have h8pow : (8 : ℚ) ^ e ≠ 0 := by positivity
  have hq : ((K * 8 ^ e : ℕ) : ℚ) = ((9 ^ e : ℕ) : ℚ) := by
    push_cast
    calc (K : ℚ) * (8 : ℚ) ^ e = (9 / 8 : ℚ) ^ e * (8 : ℚ) ^ e := by rw [heq]
      _ = ((9 / 8 : ℚ) * 8) ^ e := by rw [← mul_pow]
      _ = (9 : ℚ) ^ e := by norm_num
  have hnat : K * 8 ^ e = 9 ^ e := by exact_mod_cast hq
  have heven : 2 ∣ K * 8 ^ e := by
    have h2 : 2 ∣ 8 := by decide
    exact dvd_mul_of_dvd_right (h2.pow (by omega)) K
  rw [hnat] at heven
  have hodd : 9 ^ e % 2 = 1 := by simp [Nat.pow_mod]
  rcases heven with ⟨k, hk⟩
  omega

private lemma rat_pow_of_one_add_logb_le {b K : ℚ} (hb1 : 1 < b) (hK1 : 1 < K) {ℓ : ℕ}
    (hℓ : 1 + Real.logb (b : ℝ) (K : ℝ) ≤ (ℓ : ℝ)) :
    2 ≤ ℓ ∧ K ≤ b ^ (ℓ - 1) := by
  have hb1r : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hK1r : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlog_pos : 0 < Real.logb (b : ℝ) (K : ℝ) := Real.logb_pos hb1r hK1r
  have h1lt : (1 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ2 : 2 ≤ ℓ := by
    by_contra hlt
    have : (ℓ : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
    linarith
  have hle : Real.logb (b : ℝ) (K : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by
    have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    linarith
  have hpowr : (K : ℝ) ≤ (b : ℝ) ^ ((ℓ - 1 : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow hb1r (by linarith)).mp hle
  rw [Real.rpow_natCast] at hpowr
  exact ⟨hℓ2, by exact_mod_cast hpowr⟩

private lemma rat_pow_of_nat_logb_le {b : ℚ} (hb1 : 1 < b) {K : ℕ} (hK1 : 1 < K) {ℓ : ℕ}
    (hℓ : 1 + Real.logb (b : ℝ) (K : ℝ) ≤ (ℓ : ℝ)) :
    2 ≤ ℓ ∧ (K : ℚ) ≤ b ^ (ℓ - 1) := by
  have hℓ' : 1 + Real.logb (b : ℝ) ((K : ℚ) : ℝ) ≤ (ℓ : ℝ) := by simpa using hℓ
  exact rat_pow_of_one_add_logb_le hb1 (by exact_mod_cast hK1) hℓ'

/-- Logarithmic threshold sign classification: for every `1 ≤ n` and `ℓ` with `logBoundL n ≤ ℓ`,
`Δ_ℓ(n) > 0` when `n % 3 = 0` or (`n % 3 = 2 ∧ n < 20`), and `Δ_ℓ(n) < 0` when `n % 3 = 1` or
(`n % 3 = 2 ∧ 20 ≤ n`). -/
theorem commutingPermDiscr_of_logBoundL {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : logBoundL n ≤ (ℓ : ℝ)) :
    (n % 3 = 0 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 1 → commutingPermDiscr ℓ n < 0) ∧
      (n % 3 = 2 → n < 20 → 0 < commutingPermDiscr ℓ n) ∧
      (n % 3 = 2 → 20 ≤ n → commutingPermDiscr ℓ n < 0) := by
  have h98r : (9 / 8 : ℝ) = ((9 / 8 : ℚ) : ℝ) := by norm_num
  have h1615r : (16 / 15 : ℝ) = ((16 / 15 : ℚ) : ℝ) := by norm_num
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_, fun hmod hlt ↦ ?_, fun hmod hge ↦ ?_⟩
  · have hn2 : n ≠ 2 := by omega
    have hn20 : n ≠ 20 := by omega
    rw [logBoundL_def, ite_eq_right hn2, ite_eq_right hn20, hmod, h98r] at hℓ
    let K : ℕ := (n / 3).factorial ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
      Fintype.card (Nat.Partition (n + 1)) * 3 ^ (2 * n / 3)
    have hK9 : 9 ≤ K := by
      have hf : 1 ≤ (n / 3).factorial := Nat.factorial_pos (n / 3)
      have hp1 : 1 ≤ Fintype.card (Nat.Partition (n - 1)) := card_partition_pos (n - 1)
      have hp2 : 1 ≤ Fintype.card (Nat.Partition (n + 1)) := card_partition_pos (n + 1)
      have h3 : 9 ≤ 3 ^ (2 * n / 3) := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have ha : 1 ≤ (n / 3).factorial ^ 2 * Fintype.card (Nat.Partition (n - 1)) := by nlinarith
      have hb : 1 ≤ (n / 3).factorial ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
          Fintype.card (Nat.Partition (n + 1)) := by nlinarith
      dsimp only [K]; nlinarith
    obtain ⟨hℓ2, hle⟩ := rat_pow_of_nat_logb_le (by norm_num : (1 : ℚ) < 9 / 8)
      (by omega : 1 < K) hℓ
    have hne := nat_ne_nine_div_eight_pow K (by omega : 1 ≤ ℓ - 1)
    have hltq : (K : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := lt_of_le_of_ne hle hne
    dsimp only [K] at hltq
    push_cast at hltq
    exact commutingPermDiscr_pos_of_pow_mod_zero (by omega) hmod hltq
  · have hn2 : n ≠ 2 := by omega
    have hn20 : n ≠ 20 := by omega
    rw [logBoundL_def, ite_eq_right hn2, ite_eq_right hn20, hmod, h98r] at hℓ
    let K : ℕ := (((n - 1) / 3).factorial * Fintype.card (Nat.Partition n)) ^ 2 * 2 *
      3 ^ (2 * (n - 1) / 3)
    have hK2 : 2 ≤ K := by
      have hf : 1 ≤ ((n - 1) / 3).factorial := Nat.factorial_pos ((n - 1) / 3)
      have hp : 1 ≤ Fintype.card (Nat.Partition n) := card_partition_pos n
      have h3 : 1 ≤ 3 ^ (2 * (n - 1) / 3) := Nat.one_le_pow _ _ (by decide)
      have hfp : 1 ≤ ((n - 1) / 3).factorial * Fintype.card (Nat.Partition n) := by nlinarith
      have hfp2 : 1 ≤ (((n - 1) / 3).factorial * Fintype.card (Nat.Partition n)) ^ 2 := by
        nlinarith
      dsimp only [K]; nlinarith
    obtain ⟨hℓ2, hle⟩ := rat_pow_of_nat_logb_le (by norm_num : (1 : ℚ) < 9 / 8)
      (by omega : 1 < K) hℓ
    have hne := nat_ne_nine_div_eight_pow K (by omega : 1 ≤ ℓ - 1)
    have hltq : (K : ℚ) < (9 / 8 : ℚ) ^ (ℓ - 1) := lt_of_le_of_ne hle hne
    dsimp only [K] at hltq
    push_cast at hltq
    exact commutingPermDiscr_neg_of_pow_mod_one hn hmod hltq
  · by_cases hn2 : n = 2
    · subst hn2
      rw [logBoundL_def, ite_eq_left rfl] at hℓ
      have hℓ2 : 2 ≤ ℓ := by exact_mod_cast hℓ
      exact commutingPermDiscr_two_right_pos hℓ2
    · have hn20 : n ≠ 20 := by omega
      have hn5 : 5 ≤ n := by omega
      have hn17 : n ≤ 17 := by omega
      rw [logBoundL_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
      simp only [ite_eq_left hn17, h98r] at hℓ
      let K : ℕ := 71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
        Fintype.card (Nat.Partition (n + 1))
      have hK71 : 71 ≤ K := by
        have h2 : 1 ≤ 2 ^ ((n + 1) / 3) := Nat.one_le_pow _ _ (by decide)
        have hf : 1 ≤ ((n + 1) / 3).factorial := Nat.factorial_pos ((n + 1) / 3)
        have hp : 1 ≤ Fintype.card (Nat.Partition (n + 1)) := card_partition_pos (n + 1)
        have h2f : 1 ≤ 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial := by nlinarith
        have h2fp : 1 ≤ 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
            Fintype.card (Nat.Partition (n + 1)) := by nlinarith
        dsimp only [K]; nlinarith
      obtain ⟨_, hle⟩ := rat_pow_of_nat_logb_le (by norm_num : (1 : ℚ) < 9 / 8)
        (by omega : 1 < K) hℓ
      dsimp only [K] at hle
      push_cast at hle
      exact commutingPermDiscr_pos_of_pow_mod_two_le_seventeen hn5 hn17 hmod hle
  · by_cases hn20 : n = 20
    · subst hn20
      rw [logBoundL_def, ite_eq_right (by decide : (20 : ℕ) ≠ 2), ite_eq_left rfl, h1615r] at hℓ
      have hK1 : (1 : ℚ) < caseTwentyConst := by rw [caseTwentyConst_eq]; norm_num
      obtain ⟨_, hle⟩ := rat_pow_of_one_add_logb_le (by norm_num : (1 : ℚ) < 16 / 15) hK1 hℓ
      exact commutingPermDiscr_twenty_neg_of_pow_bound hle
    · have hn2 : n ≠ 2 := by omega
      have hn23 : 23 ≤ n := by omega
      have hnot17 : ¬ n ≤ 17 := by omega
      rw [logBoundL_def, ite_eq_right hn2, ite_eq_right hn20, hmod] at hℓ
      simp only [ite_eq_right hnot17, h98r] at hℓ
      let K : ℕ := 97 * 2 ^ ((n - 2) / 3) * ((n - 2) / 3).factorial *
        Fintype.card (Nat.Partition n)
      have hK97 : 97 ≤ K := by
        have h2 : 0 < 2 ^ ((n - 2) / 3) := by positivity
        have hf : 0 < ((n - 2) / 3).factorial := Nat.factorial_pos ((n - 2) / 3)
        have hp : 0 < Fintype.card (Nat.Partition n) := card_partition_pos n
        have hprod : 0 < 2 ^ ((n - 2) / 3) * ((n - 2) / 3).factorial *
            Fintype.card (Nat.Partition n) := Nat.mul_pos (Nat.mul_pos h2 hf) hp
        dsimp only [K]
        rw [mul_assoc 97, mul_assoc 97]
        exact Nat.le_mul_of_pos_right 97 hprod
      obtain ⟨_, hle⟩ := rat_pow_of_nat_logb_le (by norm_num : (1 : ℚ) < 9 / 8)
        (by omega : 1 < K) hℓ
      dsimp only [K] at hle
      push_cast at hle
      exact commutingPermDiscr_neg_of_pow_mod_two_twentythree_le hn23 hmod hle

/-! ### Table 6 (`\label{schrankenn}`, $1 \le n \le 20$) -/

private def fastPowAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
    if e = 0 then 1
    else
      let h := fastPowAux a fuel (e / 2)
      if e % 2 = 0 then h * h else a * (h * h)

private def fastPow (a e : ℕ) : ℕ :=
  fastPowAux a 10 e

private lemma fastPowAux_eq (a : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → fastPowAux a fuel e = a ^ e
  | 0, e, he => by
    obtain rfl : e = 0 := by omega
    rfl
  | fuel + 1, e, he => by
    rw [fastPowAux]
    split_ifs with he0 hmod
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [fastPowAux_eq a fuel (e / 2) hlt]
      dsimp only
      rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [fastPowAux_eq a fuel (e / 2) hlt]
      dsimp only
      rw [← pow_add, ← pow_succ', show e / 2 + e / 2 + 1 = e by omega]

private lemma fastPow_eq {a e : ℕ} (he : e < 1024) : fastPow a e = a ^ e :=
  fastPowAux_eq a 10 e (by simpa using he)

private def table6PartVals : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792]

private def kNatSmall (n : ℕ) : ℕ :=
  match n % 3 with
  | 0 => (n / 3).factorial ^ 2 * table6PartVals.getD (n - 1) 0 *
      table6PartVals.getD (n + 1) 0 * 3 ^ (2 * n / 3)
  | 1 => (((n - 1) / 3).factorial * table6PartVals.getD n 0) ^ 2 * 2 *
      3 ^ (2 * (n - 1) / 3)
  | _ => 71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial * table6PartVals.getD (n + 1) 0

private def table6List : List ℕ :=
  [7, 2, 40, 53, 76, 90, 102, 99, 146, 157, 125, 203, 214, 152, 264, 274, 179, 326, 336, 487]

private def checkTable6 : Bool :=
  (List.range 20).all fun j ↦
    let n := j + 1
    let L0 := table6List.getD j 0
    if n = 2 then decide (L0 = 2)
    else if n = 20 then
      decide (fastPow 16 (L0 - 2) * 1266 < 52589949833273335 * fastPow 15 (L0 - 2)) &&
        decide (52589949833273335 * fastPow 15 (L0 - 1) ≤ fastPow 16 (L0 - 1) * 1266)
    else
      let K := kNatSmall n
      decide (fastPow 9 (L0 - 2) < K * fastPow 8 (L0 - 2)) &&
        decide (K * fastPow 8 (L0 - 1) ≤ fastPow 9 (L0 - 1))

private lemma checkTable6_eq_true : checkTable6 = true := by decide

private lemma table6List_lt : (List.range 20).all (fun j ↦ table6List.getD j 0 < 1024) = true := by
  decide

private lemma table6PartVals_getD_eq {m : ℕ} (hm : m ≤ 21) :
    table6PartVals.getD m 0 = Fintype.card (Nat.Partition m) := by
  rw [card_partition_le_twentyone hm]
  interval_cases m <;> rfl

private lemma ceil_one_add_logb_eq {p q : ℕ} (hq : 0 < q) {K : ℚ} (hK : 0 < K) {L0 : ℕ}
    (hL2 : 2 ≤ L0) (hlo : ((p : ℚ) / (q : ℚ)) ^ (L0 - 2) < K)
    (hhi : K ≤ ((p : ℚ) / (q : ℚ)) ^ (L0 - 1)) (hpq : q < p) :
    ⌈1 + Real.logb ((p : ℝ) / (q : ℝ)) (K : ℝ)⌉₊ = L0 := by
  have hb1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [one_lt_div hq0]
    exact_mod_cast hpq
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlo_r : ((p : ℝ) / (q : ℝ)) ^ ((L0 - 2 : ℕ) : ℝ) < (K : ℝ) := by
    rw [Real.rpow_natCast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhi_r : (K : ℝ) ≤ ((p : ℝ) / (q : ℝ)) ^ ((L0 - 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hhi
  have hlt : ((L0 - 2 : ℕ) : ℝ) < Real.logb ((p : ℝ) / (q : ℝ)) (K : ℝ) :=
    (Real.lt_logb_iff_rpow_lt hb1 hKr).mpr hlo_r
  have hle : Real.logb ((p : ℝ) / (q : ℝ)) (K : ℝ) ≤ ((L0 - 1 : ℕ) : ℝ) :=
    (Real.logb_le_iff_le_rpow hb1 hKr).mpr hhi_r
  have h1 : ((L0 - 1 : ℕ) : ℝ) = ((L0 - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast show L0 - 1 = L0 - 2 + 1 by omega
  have h2 : (L0 : ℝ) = ((L0 - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast show L0 = L0 - 1 + 1 by omega
  exact (Nat.ceil_eq_iff (by omega : L0 ≠ 0)).mpr ⟨by linarith, by linarith⟩

private lemma ceil_logb_16_15 {K : ℚ} (hK : 0 < K) {L0 a b : ℕ}
    (hL2 : 2 ≤ L0) (hL_lt : L0 < 1024) (hb : 0 < b) (hK_eq : K = (a : ℚ) / (b : ℚ))
    (h1 : fastPow 16 (L0 - 2) * b < a * fastPow 15 (L0 - 2))
    (h2 : a * fastPow 15 (L0 - 1) ≤ fastPow 16 (L0 - 1) * b) :
    ⌈1 + Real.logb (16 / 15 : ℝ) (K : ℝ)⌉₊ = L0 := by
  simp only [fastPow_eq (by omega : L0 - 2 < 1024)] at h1
  simp only [fastPow_eq (by omega : L0 - 1 < 1024)] at h2
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hlo : ((16 : ℚ) / (15 : ℚ)) ^ (L0 - 2) < K := by
    rw [hK_eq, div_pow, div_lt_div_iff₀ (by positivity) hb_pos]
    exact_mod_cast h1
  have hhi : K ≤ ((16 : ℚ) / (15 : ℚ)) ^ (L0 - 1) := by
    rw [hK_eq, div_pow, div_le_div_iff₀ hb_pos (by positivity)]
    exact_mod_cast h2
  simpa only [Nat.cast_ofNat] using
    ceil_one_add_logb_eq (p := 16) (q := 15) (by decide) hK hL2 hlo hhi (by decide)

/-- Exact ceiling values `⌈logBoundL n⌉₊` for `1 ≤ n ≤ 20`. -/
theorem tableSixCeil_eq {n : ℕ} (hn1 : 1 ≤ n) (hn20 : n ≤ 20) :
    ⌈logBoundL n⌉₊ =
      [7, 2, 40, 53, 76, 90, 102, 99, 146, 157, 125, 203, 214, 152, 264, 274, 179, 326, 336,
        487].getD (n - 1) 0 := by
  change ⌈logBoundL n⌉₊ = table6List.getD (n - 1) 0
  set L0 := table6List.getD (n - 1) 0
  have hL_lt : L0 < 1024 := by
    have hlt := table6List_lt
    rw [List.all_eq_true] at hlt
    simpa [L0] using hlt (n - 1) (List.mem_range.mpr (by omega))
  have hchk := checkTable6_eq_true
  rw [checkTable6, List.all_eq_true] at hchk
  have hcell := hchk (n - 1) (List.mem_range.mpr (by omega))
  simp only [show n - 1 + 1 = n by omega] at hcell
  change (if n = 2 then decide (L0 = 2)
    else if n = 20 then
      decide (fastPow 16 (L0 - 2) * 1266 < 52589949833273335 * fastPow 15 (L0 - 2)) &&
        decide (52589949833273335 * fastPow 15 (L0 - 1) ≤ fastPow 16 (L0 - 1) * 1266)
    else
      let K := kNatSmall n
      decide (fastPow 9 (L0 - 2) < K * fastPow 8 (L0 - 2)) &&
        decide (K * fastPow 8 (L0 - 1) ≤ fastPow 9 (L0 - 1))) = true at hcell
  by_cases hn2 : n = 2
  · subst hn2
    simp only [↓reduceIte, decide_eq_true_eq] at hcell
    rw [logBoundL_def, ite_eq_left rfl, hcell]
    norm_num
  · rw [ite_eq_right hn2] at hcell
    by_cases hn20eq : n = 20
    · subst hn20eq
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell
      have hL0 : L0 = 487 := rfl
      have hK_val : caseTwentyConst = ((52589949833273335 : ℕ) : ℚ) / ((1266 : ℕ) : ℚ) := by
        simpa only [Nat.cast_ofNat] using caseTwentyConst_eq
      rw [logBoundL_def, ite_eq_right (by decide : (20 : ℕ) ≠ 2), ite_eq_left rfl]
      exact ceil_logb_16_15 (by rw [caseTwentyConst_eq]; norm_num) (by rw [hL0]; decide) hL_lt
        (by decide) hK_val hcell.1 hcell.2
    · rw [ite_eq_right hn20eq] at hcell
      simp only [Bool.and_eq_true, decide_eq_true_eq,
        fastPow_eq (by omega : L0 - 2 < 1024),
        fastPow_eq (by omega : L0 - 1 < 1024)] at hcell
      have hL2 : 2 ≤ L0 := by
        change 2 ≤ table6List.getD (n - 1) 0
        interval_cases n <;> decide
      have hmod_lt := Nat.mod_lt n (by decide : 0 < 3)
      rw [logBoundL_def, ite_eq_right hn2, ite_eq_right hn20eq]
      rcases hmod : n % 3 with _ | _ | r
      · have hK_eq : kNatSmall n = (n / 3).factorial ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
            Fintype.card (Nat.Partition (n + 1)) * 3 ^ (2 * n / 3) := by
          simp only [kNatSmall, hmod]
          rw [table6PartVals_getD_eq (m := n - 1) (by omega),
            table6PartVals_getD_eq (m := n + 1) (by omega)]
        rw [hK_eq] at hcell
        set K := (n / 3).factorial ^ 2 * Fintype.card (Nat.Partition (n - 1)) *
          Fintype.card (Nat.Partition (n + 1)) * 3 ^ (2 * n / 3)
        have hK_pos : (0 : ℚ) < (K : ℚ) := by
          have : 0 < K := by
            have := Nat.factorial_pos (n / 3)
            have := card_partition_pos (n - 1)
            have := card_partition_pos (n + 1)
            positivity
          exact_mod_cast this
        have hlo : ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 2) < (K : ℚ) := by
          rw [div_pow, div_lt_iff₀ (by positivity)]
          exact_mod_cast hcell.1
        have hhi : (K : ℚ) ≤ ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 1) := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact_mod_cast hcell.2
        simpa [K] using ceil_one_add_logb_eq (p := 9) (q := 8) (by decide) hK_pos hL2 hlo hhi
          (by decide)
      · have hK_eq : kNatSmall n = (((n - 1) / 3).factorial *
            Fintype.card (Nat.Partition n)) ^ 2 * 2 * 3 ^ (2 * (n - 1) / 3) := by
          simp only [kNatSmall, hmod, Nat.zero_add]
          rw [table6PartVals_getD_eq (m := n) (by omega)]
        rw [hK_eq] at hcell
        set K := (((n - 1) / 3).factorial * Fintype.card (Nat.Partition n)) ^ 2 * 2 *
          3 ^ (2 * (n - 1) / 3)
        have hK_pos : (0 : ℚ) < (K : ℚ) := by
          have : 0 < K := by
            have := Nat.factorial_pos ((n - 1) / 3)
            have := card_partition_pos n
            positivity
          exact_mod_cast this
        have hlo : ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 2) < (K : ℚ) := by
          rw [div_pow, div_lt_iff₀ (by positivity)]
          exact_mod_cast hcell.1
        have hhi : (K : ℚ) ≤ ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 1) := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact_mod_cast hcell.2
        simp only [Nat.zero_add]
        simpa [K] using ceil_one_add_logb_eq (p := 9) (q := 8) (by decide) hK_pos hL2 hlo hhi
          (by decide)
      · have hr : r = 0 := by omega
        subst hr
        have hn17 : n ≤ 17 := by omega
        have hK_eq : kNatSmall n = 71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
            Fintype.card (Nat.Partition (n + 1)) := by
          simp only [kNatSmall, hmod, Nat.zero_add]
          rw [table6PartVals_getD_eq (m := n + 1) (by omega)]
        rw [hK_eq] at hcell
        set K := 71 * 2 ^ ((n + 1) / 3) * ((n + 1) / 3).factorial *
          Fintype.card (Nat.Partition (n + 1))
        have hK_pos : (0 : ℚ) < (K : ℚ) := by
          have : 0 < K := by
            have := Nat.factorial_pos ((n + 1) / 3)
            have := card_partition_pos (n + 1)
            positivity
          exact_mod_cast this
        have hlo : ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 2) < (K : ℚ) := by
          rw [div_pow, div_lt_iff₀ (by positivity)]
          exact_mod_cast hcell.1
        have hhi : (K : ℚ) ≤ ((9 : ℚ) / (8 : ℚ)) ^ (L0 - 1) := by
          rw [div_pow, le_div_iff₀ (by positivity)]
          exact_mod_cast hcell.2
        simp only [Nat.zero_add, ite_eq_left hn17]
        simpa [K] using ceil_one_add_logb_eq (p := 9) (q := 8) (by decide) hK_pos hL2 hlo hhi
          (by decide)

/-- At `n = 20`, even `logBoundLLit 20` (using `1 / (6! 2^6)` in place of `C_2(20)`) still yields
ceiling `487`. -/
theorem tableSixCeil_lit_twenty_eq : ⌈logBoundLLit 20⌉₊ = 487 := by
  have h1 : fastPow 16 (487 - 2) * 422 < 17529897525719061 * fastPow 15 (487 - 2) := by decide
  have h2 : 17529897525719061 * fastPow 15 (487 - 1) ≤ fastPow 16 (487 - 1) * 422 := by decide
  have hK : ((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) *
      2 ^ 10 / 211) * ((1 / ((Nat.factorial 6 : ℚ) * 2 ^ 6) +
        (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
        (Fintype.card (Nat.Partition 20) : ℚ) / ((Nat.factorial 6 : ℚ) * 2 ^ 5)) =
      ((17529897525719061 : ℕ) : ℚ) / ((422 : ℕ) : ℚ) := by
    rw [card_partition_le_twentyone (by decide), show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 6 = 720 by decide, show Nat.factorial 7 = 5040 by decide]
    norm_num
  have hKr : (((Nat.factorial 3 : ℝ) * (Nat.factorial 6 : ℝ) * (Nat.factorial 7 : ℝ) *
      2 ^ 10 / 211) * ((1 / ((Nat.factorial 6 : ℝ) * 2 ^ 6) +
        (Fintype.card (Nat.Partition 20) : ℝ)) ^ 2 +
        (Fintype.card (Nat.Partition 20) : ℝ) / ((Nat.factorial 6 : ℝ) * 2 ^ 5))) =
      ((((17529897525719061 : ℕ) : ℚ) / ((422 : ℕ) : ℚ) : ℚ) : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ)) hK
    have hLHS : (((((Nat.factorial 3 : ℚ) * (Nat.factorial 6 : ℚ) * (Nat.factorial 7 : ℚ) *
        2 ^ 10 / 211) * ((1 / ((Nat.factorial 6 : ℚ) * 2 ^ 6) +
          (Fintype.card (Nat.Partition 20) : ℚ)) ^ 2 +
          (Fintype.card (Nat.Partition 20) : ℚ) / ((Nat.factorial 6 : ℚ) * 2 ^ 5))) : ℚ) : ℝ) =
        (((Nat.factorial 3 : ℝ) * (Nat.factorial 6 : ℝ) * (Nat.factorial 7 : ℝ) *
          2 ^ 10 / 211) * ((1 / ((Nat.factorial 6 : ℝ) * 2 ^ 6) +
            (Fintype.card (Nat.Partition 20) : ℝ)) ^ 2 +
            (Fintype.card (Nat.Partition 20) : ℝ) / ((Nat.factorial 6 : ℝ) * 2 ^ 5))) := by
      push_cast; rfl
    exact hLHS.symm.trans hq
  rw [logBoundLLit_def, ite_eq_left rfl, hKr]
  exact ceil_logb_16_15 (by norm_num) (by decide) (by decide) (by decide) rfl h1 h2

/-! ### Counterexamples to Literal Formulas in `main.tex:738, 851` -/

/-- Counterexample refuting the dropped `1 +` equality in `main.tex:738`: for every `n ≥ 23`
with `n % 3 = 2`, the LHS is `1 +` the RHS, so the two expressions are unequal. -/
theorem not_main_tex_738_eq {n : ℕ} (hn23 : 23 ≤ n) (hmod : n % 3 = 2) :
    1 + Real.logb ((maxPartProduct n : ℝ) / (secondMaxPartProduct n : ℝ))
        (97 * (Fintype.card (Nat.Partition n) : ℝ) / (leadingCoeffC1 n : ℝ)) ≠
      Real.logb (9 / 8) (97 * (2 : ℝ) ^ ((n - 2) / 3) *
        (((n - 2) / 3).factorial : ℝ) * (Fintype.card (Nat.Partition n) : ℝ)) := by
  have hM : (maxPartProduct n : ℝ) / (secondMaxPartProduct n : ℝ) = 9 / 8 := by
    simpa using congrArg (Rat.cast (K := ℝ))
      (maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two (by omega) hmod)
  have hC : (leadingCoeffC1 n : ℝ) =
      1 / ((2 : ℝ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℝ)) := by
    have hq : leadingCoeffC1 n =
        1 / ((2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ)) := by
      rw [show n = 3 * ((n - 2) / 3) + 2 by omega, leadingCoeffC1_three_mul_add_two,
        show (3 * ((n - 2) / 3) + 2 - 2) / 3 = (n - 2) / 3 by omega]
    simpa using congrArg (Rat.cast (K := ℝ)) hq
  have harg : 97 * (Fintype.card (Nat.Partition n) : ℝ) / (leadingCoeffC1 n : ℝ) =
      97 * (2 : ℝ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℝ) *
        (Fintype.card (Nat.Partition n) : ℝ) := by
    rw [hC, div_div_eq_mul_div, div_one]; ring
  rw [hM, harg]
  linarith

/-- Counterexample refuting the literal `main.tex:851` formula `3 ^ (3 * n / 2)` at `n = 3`:
`⌈logBoundLLit 3⌉₊ = 63 ≠ 40` (whereas the corrected logarithmic threshold ceiling is `40`). -/
theorem not_logBoundLErr_three_ceil_eq_forty :
    ⌈logBoundLLit 3⌉₊ = 63 ∧ ⌈logBoundLLit 3⌉₊ ≠ 40 := by
  have hpow_lo : 9 ^ 122 < 1968300 * 8 ^ 122 := by decide
  have hpow_hi : 1968300 * 8 ^ 124 ≤ 9 ^ 124 := by decide
  have harg_eq : (((3 / 3).factorial : ℝ) ^ 2 * (Fintype.card (Nat.Partition (3 - 1)) : ℝ) *
      (Fintype.card (Nat.Partition (3 + 1)) : ℝ) * (3 : ℝ) ^ ((3 * ((3 : ℕ) : ℝ)) / 2)) =
      10 * (3 : ℝ) ^ (9 / 2 : ℝ) := by
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (3 + 1 : ℕ) = 4 by rfl,
      card_partition_le_twentyone (by decide), card_partition_le_twentyone (by decide)]
    norm_num
  have harg_sq : (10 * (3 : ℝ) ^ (9 / 2 : ℝ)) ^ 2 = 1968300 := by
    have h39 : ((3 : ℝ) ^ (9 / 2 : ℝ)) ^ (2 : ℕ) = (3 : ℝ) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (9 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (9 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (10 * (3 : ℝ) ^ (9 / 2 : ℝ)) ^ 2 = 100 * ((3 : ℝ) ^ (9 / 2 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 100 * (3 : ℝ) ^ (9 : ℕ) := by rw [h39]
      _ = 1968300 := by norm_num
  have harg_pos : 0 < 10 * (3 : ℝ) ^ (9 / 2 : ℝ) := by positivity
  have hlo : (9 / 8 : ℝ) ^ (61 : ℝ) < 10 * (3 : ℝ) ^ (9 / 2 : ℝ) := by
    have h122 : ((9 / 8 : ℝ) ^ (61 : ℕ)) ^ 2 < (10 * (3 : ℝ) ^ (9 / 2 : ℝ)) ^ 2 := by
      rw [harg_sq, ← pow_mul, show 61 * 2 = 122 by rfl]
      have hq : (9 / 8 : ℚ) ^ 122 < 1968300 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        exact_mod_cast hpow_lo
      simpa using (Rat.cast_lt (K := ℝ)).mpr hq
    have hs := lt_of_pow_lt_pow_left₀ 2 harg_pos.le h122
    rwa [← Real.rpow_natCast] at hs
  have hhi : 10 * (3 : ℝ) ^ (9 / 2 : ℝ) ≤ (9 / 8 : ℝ) ^ (62 : ℝ) := by
    have h124 : (10 * (3 : ℝ) ^ (9 / 2 : ℝ)) ^ 2 ≤ ((9 / 8 : ℝ) ^ (62 : ℕ)) ^ 2 := by
      rw [harg_sq, ← pow_mul, show 62 * 2 = 124 by rfl]
      have hq : (1968300 : ℚ) ≤ (9 / 8 : ℚ) ^ 124 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact_mod_cast hpow_hi
      simpa using (Rat.cast_le (K := ℝ)).mpr hq
    have hs := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) h124
    rwa [← Real.rpow_natCast] at hs
  have hceil : ⌈logBoundLLit 3⌉₊ = 63 := by
    rw [logBoundLLit_def, ite_eq_right (by decide : (3 : ℕ) ≠ 20),
      ite_eq_left (by decide : 3 % 3 = 0), harg_eq]
    have hlt := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 9 / 8) harg_pos).mpr hlo
    have hle := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 9 / 8) harg_pos).mpr hhi
    exact (Nat.ceil_eq_iff (by decide : (63 : ℕ) ≠ 0)).mpr ⟨by linarith, by linarith⟩
  exact ⟨hceil, by rw [hceil]; decide⟩

end Papers.arxiv_2403_01441
