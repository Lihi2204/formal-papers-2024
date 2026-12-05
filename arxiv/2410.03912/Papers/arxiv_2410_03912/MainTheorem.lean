module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kyla Pohl and Ben Young,
"Jack combinatorics of the equivariant edge measure", arXiv:2410.03912 (v1),
https://arxiv.org/abs/2410.03912v1. Original paper copyright (c) 2024 Kyla Pohl and Ben Young,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2410_03912/README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Papers.arxiv_2410_03912.EdgeRatio
public import Papers.arxiv_2410_03912.Ratios

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Single-Box Ratio Comparison and Parity Relation Between the Two Measures

This module formalizes Section 3.3 and Theorem 1 of Kyla Pohl and Ben Young,
*Jack combinatorics of the equivariant edge measure* (`arXiv:2410.03912v1`,
`maincopy.tex`), proving both the **sharp repaired identities** and
**standard-Lean-axioms disproofs** of the literal printed statements of Theorem 6 and Theorem 1:

1. **Corner-by-corner ratio comparison, Remark 7, and telescoping
   (`prod_jackRatioFactor_div_edgeRatioFactor_*`,
   `remark_zero_corners_iff_eq_bot_and_empty_prod`,
   `remark_one_corner_telescoped_ratios_eq_one`,
   `jackPlancherelMeasure_div_eq_neg_equivariantEdgeMeasure_div`)**:
   telescoping of $\prod_{k=1}^{\ell-1} A(k) / B(k)$ (with $\gamma_0 = -1$ giving denominator
   $(\rho_\ell - \rho_1 - 1) u - \gamma_\ell v$) and $\prod_{k=\ell+1}^m A(k) / B(k)$ (including
   the empty-product and single-corner boundary cases of Remark 7), yielding
   $$\prod_{k=1}^m \frac{A(k)}{B(k)} = -1, \qquad
     \frac{w_{\mathrm{Jack}}(\lambda)}{w_{\mathrm{Jack}}(\mu)} =
     -\frac{w_{\mathrm{MNOP}}(\lambda)}{w_{\mathrm{MNOP}}(\mu)}$$
   for every covering pair $\mu \subseteq \lambda$ with $|\mu| + 1 = |\lambda|$, and refuting the
   printed equality `LHS = +RHS` of Theorem 6 (`not_ratiotheorem_literal`,
   `counterexample_ratiotheorem_literal`) as well as the printed denominators in lines 656 and 666
   (`counterexample_ratiotheorem_telescoped_lt_printed`,
   `counterexample_ratiotheorem_telescoped_gt_printed`).
2. **Exact parity law, biconditionals, `Nat.Partition` transfer, and disproof of literal Theorem 1
   (`jackPlancherelMeasure_eq_neg_one_pow_*`, `jackPlancherelMeasure_eq_neg_*_iff_odd`,
   `jackPlancherelMeasure_ofPartition_*`, `not_mainresult_literal`,
   `counterexample_mainresult_literal`)**:
   induction on $|\lambda|$ from $\bot$ ($w_{\mathrm{Jack}}(\bot) = w_{\mathrm{MNOP}}(\bot) = 1$)
   establishes for **every** Young diagram $\lambda$ (and every `p : Nat.Partition n`)
   $$w_{\mathrm{Jack}}(\lambda) = (-1)^{|\lambda|} w_{\mathrm{MNOP}}(\lambda),$$
   so $w_{\mathrm{Jack}}(\lambda) = -w_{\mathrm{MNOP}}(\lambda) \iff \mathrm{Odd}\;|\lambda|$ and
   $w_{\mathrm{Jack}}(\lambda) = +w_{\mathrm{MNOP}}(\lambda) \iff \mathrm{Even}\;|\lambda|$,
   refuting the literal claim $w_{\mathrm{Jack}}(\lambda) = -w_{\mathrm{MNOP}}(\lambda)$ on every
   even-size partition (including $\lambda = (2) \neq \bot$ and Figure 5's $\lambda = (3, 2, 1)$).

## Main declarations

- `prod_jackRatioFactorWith_div_edgeRatioFactorWith_lt`,
  `prod_jackRatioFactorWith_div_edgeRatioFactorWith_gt`,
  `prod_jackRatioFactorWith_div_edgeRatioFactorWith_eq_neg_one`,
  `prod_jackRatioFactor_div_edgeRatioFactor_lt`,
  `prod_jackRatioFactor_div_edgeRatioFactor_gt`,
  `prod_jackRatioFactor_div_edgeRatioFactor_eq_neg_one`,
  `remark_zero_corners_iff_eq_bot_and_empty_prod`,
  `remark_one_corner_telescoped_ratios_eq_one`.
- `jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div`,
  `jackPlancherelMeasure_div_eq_neg_equivariantEdgeMeasure_div`,
  `jackPlancherelWeight_div_ne_equivariantEdgeMeasureWith_div`,
  `jackPlancherelMeasure_div_ne_equivariantEdgeMeasure_div`,
  `not_ratiotheorem_literal`, `counterexample_ratiotheorem_literal`,
  `counterexample_ratiotheorem_telescoped_lt_printed`,
  `counterexample_ratiotheorem_telescoped_gt_printed`.
- `jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith`,
  `jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_of_odd`,
  `jackPlancherelWeight_eq_equivariantEdgeMeasureWith_of_even`,
  `jackPlancherelWeight_ne_neg_equivariantEdgeMeasureWith_of_even`,
  `jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_iff_odd`,
  `jackPlancherelWeight_eq_equivariantEdgeMeasureWith_iff_even`,
  `equivariantEdgeMeasureWith_transpose`,
  `jackPlancherelMeasure_eq_neg_one_pow_mul_equivariantEdgeMeasure`,
  `jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_of_odd`,
  `jackPlancherelMeasure_eq_equivariantEdgeMeasure_of_even`,
  `jackPlancherelMeasure_ne_neg_equivariantEdgeMeasure_of_even`,
  `jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_iff_odd`,
  `jackPlancherelMeasure_eq_equivariantEdgeMeasure_iff_even`,
  `jackPlancherelMeasure_ofPartition_eq_neg_one_pow_mul_equivariantEdgeMeasure`,
  `jackPlancherelMeasure_ofPartition_eq_neg_iff_odd`,
  `jackPlancherelMeasure_ofPartition_eq_iff_even`,
  `not_mainresult_literal`, `not_mainresult_literal_nonempty`,
  `not_mainresult_literal_with`, `counterexample_mainresult_literal`.
- `exists_linearIndep_params_edgeParamField`,
  `exists_covering_pair_and_linearIndep_params`,
  `nonvacuity_linearIndep_params`,
  `nonvacuity_covering_pair_both_regimes`,
  `figure_five_covering_pair_three_one_one_three_two_one`,
  `jackPlancherelWeight_two_one_ofRowLens_two`,
  `jackPlancherelWeight_two_one_ofRowLens_two_one`,
  `jackPlancherelWeight_two_one_div_ne_equivariantEdgeMeasureWith_two_one`,
  `jackPlancherelWeight_two_one_ofRowLens_two_ne_neg`,
  `jackPlancherelMeasure_bot_eq_equivariantEdgeMeasure_bot`,
  `jackPlancherelMeasure_one_eq_neg_equivariantEdgeMeasure_one`,
  `jackPlancherelMeasure_two_eq_equivariantEdgeMeasure_two`,
  `jackPlancherelMeasure_two_one_eq_neg_equivariantEdgeMeasure_two_one`,
  `jackPlancherelMeasure_three_two_one_eq_equivariantEdgeMeasure_three_two_one`.

## Source correspondence

Source file: `maincopy.tex` (`arXiv:2410.03912v1`):
- `\label{ratiotheorem}` and Remark 7 (`maincopy.tex` lines 630–679):
  repaired statements `prod_jackRatioFactorWith_div_edgeRatioFactorWith_eq_neg_one`,
  `remark_zero_corners_iff_eq_bot_and_empty_prod`,
  `remark_one_corner_telescoped_ratios_eq_one`,
  `jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div`,
  `jackPlancherelMeasure_div_eq_neg_equivariantEdgeMeasure_div`, and literal disproofs
  `jackPlancherelWeight_div_ne_equivariantEdgeMeasureWith_div`,
  `jackPlancherelMeasure_div_ne_equivariantEdgeMeasure_div`, `not_ratiotheorem_literal`,
  `counterexample_ratiotheorem_literal`,
  `counterexample_ratiotheorem_telescoped_lt_printed`,
  `counterexample_ratiotheorem_telescoped_gt_printed`.
- `\label{mainresult}` (`maincopy.tex` lines 130–135 and proof lines 681–698):
  repaired parity theorem `jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith`,
  `jackPlancherelMeasure_eq_neg_one_pow_mul_equivariantEdgeMeasure`, odd/even biconditionals,
  `Nat.Partition` corollaries, and literal disproofs `not_mainresult_literal`,
  `not_mainresult_literal_nonempty`, `not_mainresult_literal_with`,
  `counterexample_mainresult_literal`.
- `\label{fig:examplegrowingbyonebox}` (`maincopy.tex` lines 403–441):
  `figure_five_covering_pair_three_one_one_three_two_one`,
  `nonvacuity_covering_pair_both_regimes`,
  `jackPlancherelMeasure_three_two_one_eq_equivariantEdgeMeasure_three_two_one`.

## Formalization notes

See `Papers/arxiv_2410_03912/README.md` (`## Formalization Notes`, items 2 and 3) for full
documentation of:
1. the $\gamma_0 = 0$ denominator $(\gamma_\ell - 1) v$ in `maincopy.tex` line 656 (repaired to
   $\gamma_\ell v$ from $\gamma_0 = -1$) and the three canceling sign discrepancies in lines 583,
   666, and 673 that inverted the true ratio identity
   $w_{\mathrm{Jack}}(\lambda)/w_{\mathrm{Jack}}(\mu) =
   -w_{\mathrm{MNOP}}(\lambda)/w_{\mathrm{MNOP}}(\mu)$ into `+1` in Theorem 6;
2. the resulting failure of Theorem 1 on every even-size partition (true
   identity $w_{\mathrm{Jack}}(\lambda) = (-1)^{|\lambda|} w_{\mathrm{MNOP}}(\lambda)$).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_03912

open YoungDiagram PaperLib.YoungDiagram PaperLib.JackPlancherel

/-! ### 1. Telescoping and Comparison of Single-Box Ratios (Theorem `\label{ratiotheorem}`) -/

section RatioComparison

section RatioComparisonParametric

variable {K : Type*} [Field K]

private lemma prod_Ico_div_succ {a b : ℕ} (hab : a ≤ b) (g : ℕ → K)
    (hg : ∀ k ∈ Finset.Icc a b, g k ≠ 0) :
    ∏ k ∈ Finset.Ico a b, (g (k + 1) / g k) = g b / g a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero =>
    have hga : g a ≠ 0 := hg a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp [div_self hga]
  | succ n ih =>
    have hgn : g (a + n) ≠ 0 := hg (a + n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
      ih (by omega) (fun k hk ↦ hg k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)),
      div_mul_div_cancel₀' hgn]

private lemma prod_Ico_div_pred {a b : ℕ} (hab : a ≤ b) (g : ℕ → K)
    (hg : ∀ k ∈ Finset.Icc a b, g k ≠ 0) :
    ∏ k ∈ Finset.Ico a b, (g k / g (k + 1)) = g a / g b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero =>
    have hga : g a ≠ 0 := hg a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simp [div_self hga]
  | succ n ih =>
    have hgn : g (a + n) ≠ 0 := hg (a + n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
      ih (by omega) (fun k hk ↦ hg k (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)),
      div_mul_div_cancel₀ hgn]

private lemma linear_ne_zero_left {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {a : ℤ} (ha : a ≠ 0) (b : ℤ) : (a : K) * u - (b : K) * v ≠ 0 :=
  huv a b fun h ↦ ha (congrArg Prod.fst h)

private lemma two_ne_zero_of_linearIndep {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0) :
    (2 : K) ≠ 0 := by
  intro h2
  have h2u : (2 : K) * u - (0 : K) * v ≠ 0 := by simpa using huv 2 0 (by decide)
  simp [h2] at h2u

private lemma div_cancel_lt {n1 n2 d1 gk gk1 : K}
    (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hd1 : d1 ≠ 0) (hgk1 : gk1 ≠ 0) (hgk : gk ≠ 0) :
    ((n1 * n2) / (gk * d1)) / ((n2 * n1) / (d1 * gk1)) = gk1 / gk := by
  field_simp

private lemma div_cancel_gt {n1 n2 d2 hk1 hk : K}
    (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hd2 : d2 ≠ 0) (hhk1 : hk1 ≠ 0) (hhk : hk ≠ 0) :
    ((n1 * n2) / (hk1 * d2)) / ((n1 * n2) / (hk * d2)) = hk / hk1 := by
  field_simp

private lemma ratio_cancel_alg {n1 n2 u v d1 d2 d3 d4 d5 d6 : K}
    (hn1 : n1 = -d5) (hn2 : n2 = d3)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0) (hd5 : d5 ≠ 0)
    (hd6 : d6 ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (n1 / d1) *
      (((1 / (d3 * d4)) * ((u * v) / (d5 * d6))) /
        ((u * v) / (d6 * d4 * (d2 * d1)))) * (n2 / d2) = -1 := by
  subst hn1 hn2
  field_simp

/-- **Telescoping of $A(k) / B(k)$ for $k < \ell$ (parametric field form)**:
$$\prod_{k=1}^{\ell-1} \frac{A(k)}{B(k)} =
  \frac{-u - (\gamma_\ell - \gamma_{\ell-1} - 1) v}
    {(\rho_\ell - \rho_1 - 1) u - \gamma_\ell v},$$
including the empty-product boundary case $\ell = 1$ (where both sides equal $1$). -/
theorem prod_jackRatioFactorWith_div_edgeRatioFactorWith_lt {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam) :
    ∏ k ∈ Finset.Icc 1 (ℓ - 1),
        (jackRatioFactorWith u v lam ℓ k / edgeRatioFactorWith u v lam ℓ k) =
      (-u - ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v) /
        (((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
          (cornerColZ lam ℓ : K) * v) := by
  let g : ℕ → K := fun k ↦
    ((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
      ((cornerColZ lam ℓ - cornerColZ lam (k - 1) - 1 : ℤ) : K) * v
  have hIcc : Finset.Icc 1 (ℓ - 1) = Finset.Ico 1 ℓ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hstep : ∀ k ∈ Finset.Ico 1 ℓ,
      jackRatioFactorWith u v lam ℓ k / edgeRatioFactorWith u v lam ℓ k = g (k + 1) / g k := by
    intro k hk
    obtain ⟨hk1, hklt⟩ := Finset.mem_Ico.mp hk
    have hrow_k := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 hklt (by omega)
    have hrow_k1 :=
      cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := k + 1) (k₂ := ℓ) (by omega) (by omega) (by omega)
    have hn1 : ((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hn2 : ((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hd1 : ((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hd2 : ((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hg_k : g k ≠ 0 := linear_ne_zero_left huv (by omega) _
    rw [jackRatioFactorWith_of_lt u v lam hklt, edgeRatioFactorWith_of_lt u v lam hklt]
    dsimp only [g]
    rw [Nat.add_sub_cancel]
    exact div_cancel_lt hn1 hn2 hd1 hd2 hg_k
  rw [hIcc, Finset.prod_congr rfl hstep, prod_Ico_div_succ hℓ1 g (fun k hk ↦ by
    obtain ⟨hk1, hkle⟩ := Finset.mem_Icc.mp hk
    have hrow_k := cornerRowZ_le_cornerRowZ (μ := lam) hk1 hkle (by omega)
    exact linear_ne_zero_left huv (by omega) _)]
  dsimp only [g]
  rw [Nat.sub_self, cornerColZ_zero lam]
  push_cast
  congr 1 <;> ring

/-- **Telescoping of $A(k) / B(k)$ for $k > \ell$ (parametric field form)**:
$$\prod_{k=\ell+1}^m \frac{A(k)}{B(k)} =
  \frac{(\rho_\ell - \rho_{\ell+1}) u}{(\rho_\ell + 1) u - (\gamma_\ell - \gamma_m) v},$$
including the empty-product boundary case $\ell = m$ (where both sides equal $1$). -/
theorem prod_jackRatioFactorWith_div_edgeRatioFactorWith_gt {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam) :
    ∏ k ∈ Finset.Icc (ℓ + 1) (cornerCount lam),
        (jackRatioFactorWith u v lam ℓ k / edgeRatioFactorWith u v lam ℓ k) =
      (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u) /
        (((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v) := by
  set m := cornerCount lam
  let h : ℕ → K := fun k ↦
    ((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
      ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v
  have hIcc : Finset.Icc (ℓ + 1) m = Finset.Ico (ℓ + 1) (m + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hstep : ∀ k ∈ Finset.Ico (ℓ + 1) (m + 1),
      jackRatioFactorWith u v lam ℓ k / edgeRatioFactorWith u v lam ℓ k = h k / h (k + 1) := by
    intro k hk
    obtain ⟨hkgt, hk_le⟩ := Finset.mem_Ico.mp hk
    have hrow_k := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < k by omega) (by omega)
    have hrow_k1 := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < k + 1 by omega) (by omega)
    have hn1 : ((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hn2 : ((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v ≠ 0 := by
      have hcol := cornerColZ_lt_cornerColZ (μ := lam) (show ℓ < k by omega) (by omega)
      exact huv _ _ (fun heq ↦ by have := congrArg Prod.snd heq; dsimp at this; omega)
    have hd1 : ((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_left huv (by omega) _
    have hd2 : ((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v ≠ 0 := by
      have hcol := cornerColZ_lt_cornerColZ (μ := lam) (show ℓ < k by omega) (by omega)
      exact huv _ _ (fun heq ↦ by have := congrArg Prod.snd heq; dsimp at this; omega)
    have hh_k : h k ≠ 0 := linear_ne_zero_left huv (by omega) _
    rw [jackRatioFactorWith_of_gt u v lam (show ℓ < k by omega),
      edgeRatioFactorWith_of_gt u v lam (show ℓ < k by omega)]
    dsimp only [h]
    rw [Nat.add_sub_cancel]
    exact div_cancel_gt hn1 hn2 hd2 hd1 hh_k
  rw [hIcc, Finset.prod_congr rfl hstep, prod_Ico_div_pred (by omega) h (fun k hk ↦ by
    obtain ⟨hkgt, hk_le⟩ := Finset.mem_Icc.mp hk
    have hrow_k := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < k by omega) (by omega)
    exact linear_ne_zero_left huv (by omega) _)]
  dsimp only [h]
  rw [Nat.add_sub_cancel, cornerRowZ_succ_cornerCount lam]
  push_cast
  congr 1 <;> ring

private lemma prod_Icc_split_ratio {M : Type*} [CommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 m, f k =
      (∏ k ∈ Finset.Icc 1 (ℓ - 1), f k) * f ℓ * (∏ k ∈ Finset.Icc (ℓ + 1) m, f k) := by
  have h1 : Finset.Icc 1 m = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) m := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have h2 : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : ℓ ∉ Finset.Icc 1 (ℓ - 1) := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.prod_union hd1, h2, Finset.prod_insert hnot, mul_comm (f ℓ)]

/-- **Total corner-quotient cancellation (parametric field form)**:
$$\prod_{k=1}^m \frac{A(k)}{B(k)} = -1$$
(correcting `+1` in `maincopy.tex` line 677). -/
theorem prod_jackRatioFactorWith_div_edgeRatioFactorWith_eq_neg_one {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ cornerCount lam) :
    ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        (jackRatioFactorWith u v lam ℓ k / edgeRatioFactorWith u v lam ℓ k) = -1 := by
  rw [prod_Icc_split_ratio hℓ1 hℓ2,
    prod_jackRatioFactorWith_div_edgeRatioFactorWith_lt huv hℓ1 hℓ2,
    prod_jackRatioFactorWith_div_edgeRatioFactorWith_gt huv hℓ1 hℓ2,
    jackRatioFactorWith_of_eq, edgeRatioFactorWith_of_eq]
  have hu : u ≠ 0 := by simpa using huv 1 0 (by decide)
  have hv : v ≠ 0 := by simpa using huv 0 (-1) (by decide)
  have hrow_ℓ1 := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < ℓ + 1 by omega) (by omega)
  have hcol_ℓm1 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := ℓ - 1) (k₂ := ℓ) (by omega) hℓ2
  have hrow_nn := cornerRowZ_nonneg (μ := lam) hℓ1 hℓ2
  have h1_le := cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := 1) (k₂ := ℓ) le_rfl hℓ1 (by omega)
  have hd1 : ((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
      (cornerColZ lam ℓ : K) * v ≠ 0 := linear_ne_zero_left huv (by omega) _
  have hd2 : ((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
      ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v ≠ 0 :=
    linear_ne_zero_left huv (by omega) _
  have hd3 : ((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) : ℤ) : K) * u ≠ 0 := by
    simpa using linear_ne_zero_left huv
      (a := cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1)) (by omega) 0
  have hd4 : ((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v ≠ 0 := by
    convert huv (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1) (-1)
      (fun h ↦ by have := congrArg Prod.snd h; simp at this) using 1
    push_cast; ring
  have hd5 : u + ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1 : ℤ) : K) * v ≠ 0 := by
    convert huv 1 (-(cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) - 1))
      (fun h ↦ by have := congrArg Prod.fst h; simp at this) using 1
    push_cast; ring
  have hd6 : ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v ≠ 0 := by
    convert huv 0 (-(cornerColZ lam ℓ - cornerColZ lam (ℓ - 1)))
      (fun heq ↦ by have := congrArg Prod.snd heq; dsimp at this; omega) using 1
    push_cast; ring
  exact ratio_cancel_alg (by ring) rfl hd1 hd2 hd3 hd4 hd5 hd6 hu hv

/-- **Repaired Theorem 6 (`\label{ratiotheorem}`, parametric field form)**: for any covering pair
`μ ≤ lam` with `μ.card + 1 = lam.card` and $\mathbb{Z}$-linearly independent parameters
`u, v ∈ K`,
$$\frac{w_{\mathrm{Jack}}(u, v; \lambda)}{w_{\mathrm{Jack}}(u, v; \mu)} =
  -\frac{w_{\mathrm{MNOP}}(u, v; \lambda)}{w_{\mathrm{MNOP}}(u, v; \mu)}.$$ -/
theorem jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
      -(equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ) := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hB_ne :
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        edgeRatioFactorWith u v lam (removedCornerIdx μ lam) k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      edgeRatioFactorWith_ne_zero huv (removedCornerIdx_mem_Icc hcard hle) hk
  have hdiv :
      (jackPlancherelWeight u v lam / jackPlancherelWeight u v μ) /
        (equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ) = -1 := by
    rw [jackPlancherelWeight_div_eq_prod huv hcard hle,
      equivariantEdgeMeasureWith_div_eq_prod huv hcard hle, ← Finset.prod_div_distrib,
      prod_jackRatioFactorWith_div_edgeRatioFactorWith_eq_neg_one huv hℓ1 hℓ2]
  have hedge : equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ ≠ 0 := by
    rw [equivariantEdgeMeasureWith_div_eq_prod huv hcard hle]
    exact hB_ne
  rw [div_eq_iff hedge] at hdiv
  calc
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ =
        -1 * (equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ) := hdiv
    _ = -(equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ) := by ring

/-- **Disproof of literal Theorem 6 (parametric field form)**: for every covering pair `μ ≤ lam`
with `μ.card + 1 = lam.card` and all $\mathbb{Z}$-linearly independent `u, v ∈ K`, the
single-box ratios are strictly opposite in sign and therefore never equal. -/
theorem jackPlancherelWeight_div_ne_equivariantEdgeMeasureWith_div {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelWeight u v lam / jackPlancherelWeight u v μ ≠
      equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ := by
  intro heq
  have hneg := jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div huv hcard hle
  rw [heq] at hneg
  have hedge : equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ ≠ 0 :=
    div_ne_zero (equivariantEdgeMeasureWith_ne_zero huv lam)
      (equivariantEdgeMeasureWith_ne_zero huv μ)
  have h2 := two_ne_zero_of_linearIndep huv
  have hsum :
      (2 : K) * (equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (mul_eq_zero.mp hsum).elim h2 hedge

end RatioComparisonParametric

/-- **Telescoping of $A(k) / B(k)$ for $k < \ell$ in `EdgeParamField`**. -/
theorem prod_jackRatioFactor_div_edgeRatioFactor_lt {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ∏ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k) =
      (-edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) -
              cornerColZ lam (removedCornerIdx μ lam - 1) - 1 : ℤ) : EdgeParamField) *
            edgeParamV) /
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          (cornerColZ lam (removedCornerIdx μ lam) : EdgeParamField) * edgeParamV) := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  simp only [jackRatioFactor_def, edgeRatioFactor_def]
  exact prod_jackRatioFactorWith_div_edgeRatioFactorWith_lt
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hℓ1 hℓ2

/-- **Telescoping of $A(k) / B(k)$ for $k > \ell$ in `EdgeParamField`**. -/
theorem prod_jackRatioFactor_div_edgeRatioFactor_gt {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ∏ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k) =
      (((cornerRowZ lam (removedCornerIdx μ lam) -
            cornerRowZ lam (removedCornerIdx μ lam + 1) : ℤ) : EdgeParamField) * edgeParamU) /
        (((cornerRowZ lam (removedCornerIdx μ lam) + 1 : ℤ) : EdgeParamField) * edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) -
              cornerColZ lam (cornerCount lam) : ℤ) : EdgeParamField) * edgeParamV) := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  simp only [jackRatioFactor_def, edgeRatioFactor_def]
  exact prod_jackRatioFactorWith_div_edgeRatioFactorWith_gt
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hℓ1 hℓ2

/-- **Total corner-quotient cancellation in `EdgeParamField`**:
$\prod_{k=1}^m (A(k) / B(k)) = -1$. -/
theorem prod_jackRatioFactor_div_edgeRatioFactor_eq_neg_one {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ∏ k ∈ Finset.Icc 1 (cornerCount lam),
      (jackRatioFactor μ lam k / edgeRatioFactor μ lam k) = -1 := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  simp only [jackRatioFactor_def, edgeRatioFactor_def]
  exact prod_jackRatioFactorWith_div_edgeRatioFactorWith_eq_neg_one
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hℓ1 hℓ2

/-- **Repaired Theorem 6**: for any Young diagrams `μ ≤ lam` with
`μ.card + 1 = lam.card`,
$$\frac{w_{\mathrm{Jack}}(\lambda)}{w_{\mathrm{Jack}}(\mu)} =
  -\frac{w_{\mathrm{MNOP}}(\lambda)}{w_{\mathrm{MNOP}}(\mu)}.$$ -/
theorem jackPlancherelMeasure_div_eq_neg_equivariantEdgeMeasure_div {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelMeasure lam / jackPlancherelMeasure μ =
      -(equivariantEdgeMeasure lam / equivariantEdgeMeasure μ) := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hcard hle

/-- **Disproof of literal Theorem 6**: for every covering pair `μ ≤ lam`
with `μ.card + 1 = lam.card`, `jackPlancherelMeasure lam / jackPlancherelMeasure μ` is strictly
unequal to `equivariantEdgeMeasure lam / equivariantEdgeMeasure μ`. -/
theorem jackPlancherelMeasure_div_ne_equivariantEdgeMeasure_div {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    jackPlancherelMeasure lam / jackPlancherelMeasure μ ≠
      equivariantEdgeMeasure lam / equivariantEdgeMeasure μ := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_div_ne_equivariantEdgeMeasureWith_div
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hcard hle

private lemma bot_card_add_one_eq_one :
    (⊥ : YoungDiagram).card + 1 = (ofRowLens [1] (by decide)).card := by
  have h1 : (ofRowLens [1] (by decide)).cells = {(0, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | r <;> simp
  change (⊥ : YoungDiagram).cells.card + 1 = (ofRowLens [1] (by decide)).cells.card
  rw [_root_.YoungDiagram.cells_bot, h1]
  decide

/-- Refutation of the verbatim universally quantified claim of Theorem 6 (`\label{ratiotheorem}`,
`maincopy.tex` lines 630–635). -/
theorem not_ratiotheorem_literal :
    ¬ (∀ μ lam : YoungDiagram, μ.card + 1 = lam.card → μ ≤ lam →
        jackPlancherelMeasure lam / jackPlancherelMeasure μ =
          equivariantEdgeMeasure lam / equivariantEdgeMeasure μ) := by
  intro hall
  exact jackPlancherelMeasure_div_ne_equivariantEdgeMeasure_div bot_card_add_one_eq_one bot_le
    (hall ⊥ (ofRowLens [1] (by decide)) bot_card_add_one_eq_one bot_le)

private lemma colLen_eq_of_mem_of_notMem {μ : YoungDiagram} {i j : ℕ}
    (hmem : (i, j) ∈ μ) (hnot : (i + 1, j) ∉ μ) : μ.colLen j = i + 1 := by
  have h₁ := _root_.YoungDiagram.mem_iff_lt_colLen.mp hmem
  have h₂ := mt _root_.YoungDiagram.mem_iff_lt_colLen.mpr hnot
  omega

/-- Explicit evaluation $w_{\mathrm{Jack}}((2, 1); (2)) = 1/12 \in \mathbb{Q}$. -/
theorem jackPlancherelWeight_two_one_ofRowLens_two :
    jackPlancherelWeight (2 : ℚ) 1 (ofRowLens [2] (by decide)) = 1 / 12 := by
  set μ := ofRowLens [2] (by decide)
  have hcells : μ.cells = {(0, 0), (0, 1)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | r <;> simp; omega
  have hr0 : μ.rowLen 0 = 2 := _root_.YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hc0 : μ.colLen 0 = 1 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have hc1 : μ.colLen 1 = 1 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have h00 : μ.armLength (0, 0) = 1 ∧ μ.legLength (0, 0) = 0 := by
    simp [armLength_def, legLength_def, hr0, hc0]
  have h01 : μ.armLength (0, 1) = 0 ∧ μ.legLength (0, 1) = 0 := by
    simp [armLength_def, legLength_def, hr0, hc1]
  rw [jackPlancherelWeight_def, hcells, Finset.prod_insert (by decide), Finset.prod_singleton,
    upperHookLength_def, lowerHookLength_def, upperHookLength_def, lowerHookLength_def,
    h00.1, h00.2, h01.1, h01.2]
  norm_num

/-- Explicit evaluation $w_{\mathrm{Jack}}((2, 1); (2, 1)) = 1/80 \in \mathbb{Q}$. -/
theorem jackPlancherelWeight_two_one_ofRowLens_two_one :
    jackPlancherelWeight (2 : ℚ) 1 (ofRowLens [2, 1] (by decide)) = 1 / 80 := by
  set lam := ofRowLens [2, 1] (by decide)
  have hcells : lam.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | r <;> simp; omega
  have hr0 : lam.rowLen 0 = 2 := _root_.YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩
  have hr1 : lam.rowLen 1 = 1 := _root_.YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩
  have hc0 : lam.colLen 0 = 2 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have hc1 : lam.colLen 1 = 1 := colLen_eq_of_mem_of_notMem (by decide) (by decide)
  have h00 : lam.armLength (0, 0) = 1 ∧ lam.legLength (0, 0) = 1 := by
    simp [armLength_def, legLength_def, hr0, hc0]
  have h01 : lam.armLength (0, 1) = 0 ∧ lam.legLength (0, 1) = 0 := by
    simp [armLength_def, legLength_def, hr0, hc1]
  have h10 : lam.armLength (1, 0) = 0 ∧ lam.legLength (1, 0) = 0 := by
    simp [armLength_def, legLength_def, hr1, hc0]
  rw [jackPlancherelWeight_def, hcells, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    upperHookLength_def, lowerHookLength_def, upperHookLength_def, lowerHookLength_def,
    upperHookLength_def, lowerHookLength_def,
    h00.1, h00.2, h01.1, h01.2, h10.1, h10.2]
  norm_num

/-- Concrete $\mathbb{Q}$ witness to the sign inversion in Theorem 6 at $(u, v) = (2, 1)$ for
$\mu = (2) \subseteq \lambda = (2, 1)$: $3/20 \neq -3/20$. -/
theorem jackPlancherelWeight_two_one_div_ne_equivariantEdgeMeasureWith_two_one :
    let lam := ofRowLens [2, 1] (by decide)
    let μ := ofRowLens [2] (by decide)
    jackPlancherelWeight (2 : ℚ) 1 lam / jackPlancherelWeight (2 : ℚ) 1 μ ≠
      equivariantEdgeMeasureWith (2 : ℚ) 1 lam / equivariantEdgeMeasureWith (2 : ℚ) 1 μ := by
  dsimp only
  rw [jackPlancherelWeight_two_one_ofRowLens_two, jackPlancherelWeight_two_one_ofRowLens_two_one,
    equivariantEdgeMeasureWith_two_one_ofRowLens_two,
    equivariantEdgeMeasureWith_two_one_ofRowLens_two_one]
  norm_num

/-- **Remark 7 (`maincopy.tex` lines 668–669, zero-corner case)**: a Young diagram `lam` has
`cornerCount = 0` if and only if `lam = ⊥`, in which case the corner index range
`Finset.Icc 1 lam.cornerCount` is empty. -/
theorem remark_zero_corners_iff_eq_bot_and_empty_prod (lam : YoungDiagram) :
    (cornerCount lam = 0 ↔ lam = ⊥) ∧
      (cornerCount lam = 0 → Finset.Icc 1 (cornerCount lam) = ∅) := by
  refine ⟨cornerCount_eq_zero_iff, fun h0 ↦ ?_⟩
  rw [h0]
  decide

/-- **Remark 7 (`maincopy.tex` lines 669–670, single-corner case)**: when `lam` has one corner
(`lam.cornerCount = 1`, i.e., `lam` is a non-empty rectangle), `removedCornerIdx μ lam = 1` and
both empty sub-products ($k < \ell$ and $k > \ell$) as well as both sentinel-consistent boundary
expressions equal `1`. -/
theorem remark_one_corner_telescoped_ratios_eq_one {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) (hm : cornerCount lam = 1) :
    removedCornerIdx μ lam = 1 ∧
      (∏ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) = 1 ∧
      (∏ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) = 1 ∧
      (-edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) -
              cornerColZ lam (removedCornerIdx μ lam - 1) - 1 : ℤ) : EdgeParamField) *
            edgeParamV) /
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          (cornerColZ lam (removedCornerIdx μ lam) : EdgeParamField) * edgeParamV) = 1 ∧
      (((cornerRowZ lam (removedCornerIdx μ lam) -
            cornerRowZ lam (removedCornerIdx μ lam + 1) : ℤ) : EdgeParamField) * edgeParamU) /
        (((cornerRowZ lam (removedCornerIdx μ lam) + 1 : ℤ) : EdgeParamField) * edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) -
              cornerColZ lam (cornerCount lam) : ℤ) : EdgeParamField) * edgeParamV) = 1 := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hℓ : removedCornerIdx μ lam = 1 := by omega
  have hlt_prod :
      (∏ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) = 1 := by
    rw [hℓ]
    simp
  have hgt_prod :
      (∏ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) = 1 := by
    rw [hℓ, hm]
    simp
  exact ⟨hℓ, hlt_prod, hgt_prod,
    (prod_jackRatioFactor_div_edgeRatioFactor_lt hcard hle).symm.trans hlt_prod,
    (prod_jackRatioFactor_div_edgeRatioFactor_gt hcard hle).symm.trans hgt_prod⟩

private lemma three_one_one_le_three_two_one :
    ofRowLens [3, 1, 1] (by decide) ≤ ofRowLens [3, 2, 1] (by decide) := by
  intro ⟨r, c⟩ h
  rw [_root_.YoungDiagram.mem_ofRowLens] at h ⊢
  rcases r with _ | _ | _ | r <;> simp at h ⊢
  all_goals omega

private lemma card_three_one_one_add_one :
    (ofRowLens [3, 1, 1] (by decide)).card + 1 =
      (ofRowLens [3, 2, 1] (by decide)).card := by
  have h311 : (ofRowLens [3, 1, 1] (by decide)).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} := by
    ext ⟨r, c⟩
    rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp
    omega
  have h321 : (ofRowLens [3, 2, 1] (by decide)).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
    ext ⟨r, c⟩
    rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp <;> omega
  change (ofRowLens [3, 1, 1] (by decide)).cells.card + 1 =
    (ofRowLens [3, 2, 1] (by decide)).cells.card
  rw [h311, h321]
  decide

private lemma three_two_one_corners :
    (ofRowLens [3, 2, 1] (by decide)).corners = {(2, 0), (1, 1), (0, 2)} := by
  ext ⟨i, j⟩
  rw [mem_corners, isCorner_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have hmem : ∀ r c : ℕ, (r, c) ∈ ofRowLens [3, 2, 1] (by decide) ↔
      (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) ∨ (r = 2 ∧ c < 1) := fun r c ↦ by
    rw [_root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp
  simp only [hmem, Prod.mk.injEq]
  omega

private lemma three_two_one_cornerCount :
    cornerCount (ofRowLens [3, 2, 1] (by decide)) = 3 := by
  rw [cornerCount_def, three_two_one_corners]
  decide

private lemma three_two_one_corner_coords :
    let lam := ofRowLens [3, 2, 1] (by decide)
    (cornerRowZ lam 1, cornerColZ lam 1) = (2, 0) ∧
      (cornerRowZ lam 2, cornerColZ lam 2) = (1, 1) ∧
      (cornerRowZ lam 3, cornerColZ lam 3) = (0, 2) := by
  dsimp only
  set lam := ofRowLens [3, 2, 1] (by decide)
  have hm : cornerCount lam = 3 := three_two_one_cornerCount
  have hmem : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      (cornerRowZ lam k, cornerColZ lam k) = (2, 0) ∨
        (cornerRowZ lam k, cornerColZ lam k) = (1, 1) ∨
        (cornerRowZ lam k, cornerColZ lam k) = (0, 2) := by
    intro k hk1 hk2
    have hm_nat : ((cornerRowZ lam k).toNat, (cornerColZ lam k).toNat) ∈
        ({(2, 0), (1, 1), (0, 2)} : Finset (ℕ × ℕ)) :=
      three_two_one_corners ▸
        mem_corners.mpr (isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) hk1 (by omega))
    have hr_cast := toNat_cornerRowZ_cast (μ := lam) hk1 (by omega)
    have hc_cast := toNat_cornerColZ_cast (μ := lam) hk1 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm_nat
    rcases hm_nat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext (by omega) (by omega))
    · exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
    · exact Or.inr (Or.inr (Prod.ext (by omega) (by omega)))
  have hc1 := hmem 1 le_rfl (by decide)
  have hc2 := hmem 2 (by decide) (by decide)
  have hc3 := hmem 3 (by decide) le_rfl
  have hlt12 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := 1) (k₂ := 2) (by decide) (by omega)
  have hlt23 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := 2) (k₂ := 3) (by decide) (by omega)
  rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 <;> rcases hc3 with h3 | h3 | h3
  all_goals
    first
    | exact ⟨h1, h2, h3⟩
    | exfalso
      have := congrArg Prod.snd h1
      have := congrArg Prod.snd h2
      have := congrArg Prod.snd h3
      dsimp only at *
      omega

private lemma removedCornerIdx_three_one_one_three_two_one :
    removedCornerIdx (ofRowLens [3, 1, 1] (by decide))
      (ofRowLens [3, 2, 1] (by decide)) = 2 := by
  set μ := ofRowLens [3, 1, 1] (by decide)
  set lam := ofRowLens [3, 2, 1] (by decide)
  have hcard := card_three_one_one_add_one
  have hle := three_one_one_le_three_two_one
  have hc11 : lam.IsCorner (1, 1) := by
    have : (1, 1) ∈ lam.corners := by rw [three_two_one_corners]; decide
    exact mem_corners.mp this
  have herase11 : lam.erase (1, 1) = μ := by
    apply _root_.YoungDiagram.ext
    rw [hc11.cells_erase]
    ext ⟨r, c⟩
    rw [Finset.mem_erase, _root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_cells,
      _root_.YoungDiagram.mem_ofRowLens, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp
    omega
  have huniq := existsUnique_removedCornerIdx hcard hle
  symm
  refine huniq.unique ⟨?_, ?_⟩ ⟨removedCornerIdx_mem_Icc hcard hle, ?_⟩
  · rw [three_two_one_cornerCount]
    decide
  · obtain ⟨_, hc2, _⟩ := three_two_one_corner_coords
    have hr2 : cornerRowZ lam 2 = 1 := congrArg Prod.fst hc2
    have hg2 : cornerColZ lam 2 = 1 := congrArg Prod.snd hc2
    rw [hr2, hg2]
    exact herase11
  · rw [← removedCornerCell_eq hcard hle]
    exact erase_removedCornerCell hcard hle

/-- Shared-carrier existential counterexample to the literal Theorem 6 (`\label{ratiotheorem}`,
`maincopy.tex` lines 630–635), witnessed on non-empty $\mu = (3, 1, 1) \subseteq \lambda =
(3, 2, 1)$. -/
theorem counterexample_ratiotheorem_literal :
    ∃ μ lam : YoungDiagram,
      μ ≠ ⊥ ∧ μ.card + 1 = lam.card ∧ μ ≤ lam ∧
        jackPlancherelMeasure lam / jackPlancherelMeasure μ ≠
          equivariantEdgeMeasure lam / equivariantEdgeMeasure μ := by
  refine ⟨ofRowLens [3, 1, 1] (by decide), ofRowLens [3, 2, 1] (by decide), ?_,
    card_three_one_one_add_one, three_one_one_le_three_two_one,
    jackPlancherelMeasure_div_ne_equivariantEdgeMeasure_div
      card_three_one_one_add_one three_one_one_le_three_two_one⟩
  intro hemp
  have hmem : (0, 0) ∈ ofRowLens [3, 1, 1] (by decide) := by
    rw [_root_.YoungDiagram.mem_ofRowLens]
    decide
  rw [hemp] at hmem
  exact _root_.YoungDiagram.notMem_bot _ hmem

/-- Shared-carrier counterexample witnessing the $\gamma_0 = 0$ sentinel discrepancy in line 656
of `maincopy.tex` on Figure 5's $\mu = (3, 1, 1) \subseteq \lambda = (3, 2, 1)$ ($\ell = 2, m = 3$),
where the printed denominator $(\rho_\ell - \rho_1 - 1) u - (\gamma_\ell - 1) v = -2 u$ is nonzero
and differs from the true telescoped product $u / (2 u + v)$. -/
theorem counterexample_ratiotheorem_telescoped_lt_printed :
    ∃ μ lam : YoungDiagram,
      μ.card + 1 = lam.card ∧ μ ≤ lam ∧ 1 < removedCornerIdx μ lam ∧
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - 1 : ℤ) : EdgeParamField) * edgeParamV) ≠ 0 ∧
        (∏ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
          (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) ≠
          (-edgeParamU -
              ((cornerColZ lam (removedCornerIdx μ lam) -
                  cornerColZ lam (removedCornerIdx μ lam - 1) - 1 : ℤ) : EdgeParamField) *
                edgeParamV) /
            (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1 : ℤ) :
                  EdgeParamField) * edgeParamU -
              ((cornerColZ lam (removedCornerIdx μ lam) - 1 : ℤ) : EdgeParamField) *
                edgeParamV) := by
  set μ := ofRowLens [3, 1, 1] (by decide)
  set lam := ofRowLens [3, 2, 1] (by decide)
  have hcard := card_three_one_one_add_one
  have hle := three_one_one_le_three_two_one
  have hℓ : removedCornerIdx μ lam = 2 := removedCornerIdx_three_one_one_three_two_one
  obtain ⟨hc1, hc2, _⟩ := three_two_one_corner_coords
  have hr1 : cornerRowZ lam 1 = 2 := congrArg Prod.fst hc1
  have hg1 : cornerColZ lam 1 = 0 := congrArg Prod.snd hc1
  have hr2 : cornerRowZ lam 2 = 1 := congrArg Prod.fst hc2
  have hg2 : cornerColZ lam 2 = 1 := congrArg Prod.snd hc2
  have hd_prt : ((-2 : ℤ) : EdgeParamField) * edgeParamU -
      ((0 : ℤ) : EdgeParamField) * edgeParamV ≠ 0 :=
    edgeParam_linear_ne_zero (by decide)
  have hd_true : ((-2 : ℤ) : EdgeParamField) * edgeParamU -
      ((1 : ℤ) : EdgeParamField) * edgeParamV ≠ 0 :=
    edgeParam_linear_ne_zero (by decide)
  refine ⟨μ, lam, hcard, hle, by rw [hℓ]; decide, ?_, ?_⟩
  · rw [hℓ, hr2, hr1, hg2]
    exact hd_prt
  · rw [prod_jackRatioFactor_div_edgeRatioFactor_lt hcard hle, hℓ,
      show (2 : ℕ) - 1 = 1 from rfl, hr2, hr1, hg2, hg1]
    intro heq
    have hmul := (div_eq_div_iff hd_true hd_prt).mp heq
    push_cast at hmul
    have huv0 : edgeParamU * edgeParamV = 0 := by linear_combination -hmul
    exact mul_ne_zero edgeParamU_ne_zero edgeParamV_ne_zero huv0

/-- Shared-carrier counterexample witnessing the denominator sign/sentinel discrepancy in line 666
of `maincopy.tex` on Figure 5's $\mu = (3, 1, 1) \subseteq \lambda = (3, 2, 1)$ ($\ell = 2, m = 3$),
where the printed denominator $(\gamma_\ell - \gamma_m) v - \rho_\ell u = -v - u$ is nonzero and
yields $-u / (u + v)$ rather than the true telescoped product $u / (2 u + v)$. -/
theorem counterexample_ratiotheorem_telescoped_gt_printed :
    ∃ μ lam : YoungDiagram,
      μ.card + 1 = lam.card ∧ μ ≤ lam ∧ removedCornerIdx μ lam < cornerCount lam ∧
        (((cornerColZ lam (removedCornerIdx μ lam) -
              cornerColZ lam (cornerCount lam) : ℤ) : EdgeParamField) * edgeParamV -
          (cornerRowZ lam (removedCornerIdx μ lam) : EdgeParamField) * edgeParamU) ≠ 0 ∧
        (∏ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
          (jackRatioFactor μ lam k / edgeRatioFactor μ lam k)) ≠
          (((cornerRowZ lam (removedCornerIdx μ lam) -
                cornerRowZ lam (removedCornerIdx μ lam + 1) : ℤ) : EdgeParamField) * edgeParamU) /
            (((cornerColZ lam (removedCornerIdx μ lam) -
                  cornerColZ lam (cornerCount lam) : ℤ) : EdgeParamField) * edgeParamV -
              (cornerRowZ lam (removedCornerIdx μ lam) : EdgeParamField) * edgeParamU) := by
  set μ := ofRowLens [3, 1, 1] (by decide)
  set lam := ofRowLens [3, 2, 1] (by decide)
  have hcard := card_three_one_one_add_one
  have hle := three_one_one_le_three_two_one
  have hm : cornerCount lam = 3 := three_two_one_cornerCount
  have hℓ : removedCornerIdx μ lam = 2 := removedCornerIdx_three_one_one_three_two_one
  obtain ⟨_, hc2, hc3⟩ := three_two_one_corner_coords
  have hr2 : cornerRowZ lam 2 = 1 := congrArg Prod.fst hc2
  have hg2 : cornerColZ lam 2 = 1 := congrArg Prod.snd hc2
  have hr3 : cornerRowZ lam 3 = 0 := congrArg Prod.fst hc3
  have hg3 : cornerColZ lam 3 = 2 := congrArg Prod.snd hc3
  have hd_prt : ((-1 : ℤ) : EdgeParamField) * edgeParamV -
      ((1 : ℤ) : EdgeParamField) * edgeParamU ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := -1) (b := 1) (by decide) using 1
    push_cast
    ring
  have hd_true : ((2 : ℤ) : EdgeParamField) * edgeParamU -
      ((-1 : ℤ) : EdgeParamField) * edgeParamV ≠ 0 :=
    edgeParam_linear_ne_zero (by decide)
  have h32 : ((3 : ℤ) : EdgeParamField) * edgeParamU -
      ((-2 : ℤ) : EdgeParamField) * edgeParamV ≠ 0 :=
    edgeParam_linear_ne_zero (by decide)
  refine ⟨μ, lam, hcard, hle, by rw [hℓ, hm]; decide, ?_, ?_⟩
  · rw [hℓ, hm, hr2, hg2, hg3]
    exact hd_prt
  · rw [prod_jackRatioFactor_div_edgeRatioFactor_gt hcard hle, hℓ, hm,
      show (2 : ℕ) + 1 = 3 from rfl, hr2, hr3, hg2, hg3]
    intro heq
    have hmul := (div_eq_div_iff hd_true hd_prt).mp heq
    push_cast at hmul
    have hprod : edgeParamU *
        (((3 : ℤ) : EdgeParamField) * edgeParamU -
          ((-2 : ℤ) : EdgeParamField) * edgeParamV) = 0 := by
      push_cast
      linear_combination -hmul
    exact mul_ne_zero edgeParamU_ne_zero h32 hprod

end RatioComparison

/-! ### 2. Exact Parity Law and Disproof of Literal Theorem 1 -/

section MainTheorem

private lemma eq_bot_of_card_eq_zero {lam : YoungDiagram} (hcard : lam.card = 0) : lam = ⊥ := by
  ext c
  refine ⟨fun hmem ↦ ?_, fun hbot ↦ absurd hbot (_root_.YoungDiagram.notMem_bot c)⟩
  have hpos : 0 < lam.cells.card :=
    Finset.card_pos.mpr ⟨c, (_root_.YoungDiagram.mem_cells c).mpr hmem⟩
  change 0 < lam.card at hpos
  omega

private lemma exists_covering_sub_of_one_le_card {lam : YoungDiagram} (hcard : 1 ≤ lam.card) :
    ∃ μ : YoungDiagram, μ ≤ lam ∧ μ.card + 1 = lam.card := by
  have hne_bot : lam ≠ ⊥ := fun h ↦ by simp [h] at hcard
  have hcor : lam.corners.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : cornerCount lam = 0 := by rw [cornerCount_def, hemp, Finset.card_empty]
    exact hne_bot (cornerCount_eq_zero_iff.mp h0)
  obtain ⟨c, hc_mem⟩ := hcor
  have hc : lam.IsCorner c := mem_corners.mp hc_mem
  refine ⟨lam.erase c, lam.erase_le c, ?_⟩
  change (lam.erase c).cells.card + 1 = lam.cells.card
  rw [hc.cells_erase, Finset.card_erase_of_mem hc.mem]
  have : 0 < lam.cells.card := Finset.card_pos.mpr ⟨c, hc.mem⟩
  omega

private lemma neg_one_pow_of_even {R : Type*} [Ring R] {n : ℕ} (h : Even n) :
    (-1 : R) ^ n = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_of_odd {R : Type*} [Ring R] {n : ℕ} (h : Odd n) :
    (-1 : R) ^ n = -1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- **Repaired Theorem 1 (parametric field form)**: over any field `K` and for any
$\mathbb{Z}$-linearly independent parameters `u, v ∈ K`, every Young diagram `lam` satisfies the
exact parity relation
$$w_{\mathrm{Jack}}(u, v; \lambda) = (-1)^{|\lambda|} w_{\mathrm{MNOP}}(u, v; \lambda).$$ -/
theorem jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam : YoungDiagram) :
    jackPlancherelWeight u v lam =
      (-1 : K) ^ lam.card * equivariantEdgeMeasureWith u v lam := by
  suffices h : ∀ n : ℕ, ∀ lam : YoungDiagram, lam.card = n →
      jackPlancherelWeight u v lam = (-1 : K) ^ n * equivariantEdgeMeasureWith u v lam by
    exact h lam.card lam rfl
  intro n
  induction n with
  | zero =>
    intro lam hcard
    rw [eq_bot_of_card_eq_zero hcard]
    simp
  | succ n ih =>
    intro lam hcard
    have h1 : 1 ≤ lam.card := by rw [hcard]; exact Nat.le_add_left 1 n
    obtain ⟨μ, hle, hstep⟩ := exists_covering_sub_of_one_le_card h1
    have hμ_card : μ.card = n := by
      rw [hcard] at hstep
      exact Nat.add_right_cancel hstep
    have hih : jackPlancherelWeight u v μ = (-1 : K) ^ n * equivariantEdgeMeasureWith u v μ :=
      ih μ hμ_card
    have hratio := jackPlancherelWeight_div_eq_neg_equivariantEdgeMeasureWith_div huv hstep hle
    have hjack_μ : jackPlancherelWeight u v μ ≠ 0 :=
      jackPlancherelWeight_ne_zero_of_linearIndep (fun p q hpq ↦ by
        convert huv (p : ℤ) (-(q : ℤ)) fun h ↦
          hpq (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h))
            (Int.ofNat.inj (neg_eq_zero.mp (congrArg Prod.snd h)))) using 1
        push_cast; ring) μ
    have hedge_μ : equivariantEdgeMeasureWith u v μ ≠ 0 :=
      equivariantEdgeMeasureWith_ne_zero huv μ
    have hmul :
        jackPlancherelWeight u v lam * equivariantEdgeMeasureWith u v μ =
          -(equivariantEdgeMeasureWith u v lam * jackPlancherelWeight u v μ) := by
      have hd := (div_eq_iff hjack_μ).mp hratio
      rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hedge_μ] at hd
      exact hd
    rw [hih] at hmul
    apply mul_right_cancel₀ hedge_μ
    calc
      jackPlancherelWeight u v lam * equivariantEdgeMeasureWith u v μ =
          -(equivariantEdgeMeasureWith u v lam *
            ((-1 : K) ^ n * equivariantEdgeMeasureWith u v μ)) := hmul
      _ = ((-1 : K) ^ (n + 1) * equivariantEdgeMeasureWith u v lam) *
          equivariantEdgeMeasureWith u v μ := by
        rw [pow_succ]; ring

/-- Odd-size specialization of the repaired main theorem (parametric field form): when `Odd
lam.card`, $w_{\mathrm{Jack}}(u, v; \lambda) = -w_{\mathrm{MNOP}}(u, v; \lambda)$. -/
theorem jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_of_odd {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} (hodd : Odd lam.card) :
    jackPlancherelWeight u v lam = -equivariantEdgeMeasureWith u v lam := by
  rw [jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith huv lam,
    neg_one_pow_of_odd hodd, neg_one_mul]

/-- Even-size specialization of the repaired main theorem (parametric field form): when `Even
lam.card`, $w_{\mathrm{Jack}}(u, v; \lambda) = +w_{\mathrm{MNOP}}(u, v; \lambda)$. -/
theorem jackPlancherelWeight_eq_equivariantEdgeMeasureWith_of_even {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} (heven : Even lam.card) :
    jackPlancherelWeight u v lam = equivariantEdgeMeasureWith u v lam := by
  rw [jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith huv lam,
    neg_one_pow_of_even heven, one_mul]

/-- **Disproof of literal Theorem 1 on every even-size partition (parametric field form)**: under
`huv`, for every Young diagram `lam` with `Even lam.card`,
$w_{\mathrm{Jack}}(u, v; \lambda) \neq -w_{\mathrm{MNOP}}(u, v; \lambda)$. -/
theorem jackPlancherelWeight_ne_neg_equivariantEdgeMeasureWith_of_even {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} (heven : Even lam.card) :
    jackPlancherelWeight u v lam ≠ -equivariantEdgeMeasureWith u v lam := by
  intro hneg
  have heq := jackPlancherelWeight_eq_equivariantEdgeMeasureWith_of_even huv heven
  have h2 := two_ne_zero_of_linearIndep huv
  have hne := equivariantEdgeMeasureWith_ne_zero huv lam
  have hsum : (2 : K) * equivariantEdgeMeasureWith u v lam = 0 := by
    linear_combination hneg - heq
  exact (mul_eq_zero.mp hsum).elim h2 hne

/-- **Exact odd-parity biconditional (`↔`, parametric field form)**: under `huv`, the literal
Theorem 1 sign equality $w_{\mathrm{Jack}}(u, v; \lambda) = -w_{\mathrm{MNOP}}(u, v; \lambda)$
holds if and only if `Odd lam.card`. -/
theorem jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_iff_odd {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam : YoungDiagram) :
    jackPlancherelWeight u v lam = -equivariantEdgeMeasureWith u v lam ↔ Odd lam.card := by
  refine ⟨fun h ↦ ?_, jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_of_odd huv⟩
  rcases Nat.even_or_odd lam.card with heven | hodd
  · exact False.elim (jackPlancherelWeight_ne_neg_equivariantEdgeMeasureWith_of_even huv heven h)
  · exact hodd

/-- **Exact even-parity biconditional (`↔`, parametric field form)**: under `huv`,
$w_{\mathrm{Jack}}(u, v; \lambda) = +w_{\mathrm{MNOP}}(u, v; \lambda)$ holds if and only if
`Even lam.card`. -/
theorem jackPlancherelWeight_eq_equivariantEdgeMeasureWith_iff_even {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam : YoungDiagram) :
    jackPlancherelWeight u v lam = equivariantEdgeMeasureWith u v lam ↔ Even lam.card := by
  refine ⟨fun h ↦ ?_, jackPlancherelWeight_eq_equivariantEdgeMeasureWith_of_even huv⟩
  rcases Nat.even_or_odd lam.card with heven | hodd
  · exact heven
  · exfalso
    have hneg := jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_of_odd huv hodd
    have h2 := two_ne_zero_of_linearIndep huv
    have hne := equivariantEdgeMeasureWith_ne_zero huv lam
    have hsum : (2 : K) * equivariantEdgeMeasureWith u v lam = 0 := by
      linear_combination hneg - h
    exact (mul_eq_zero.mp hsum).elim h2 hne

/-- **Conjugation / transpose duality for `equivariantEdgeMeasureWith`**: under `huv`,
transposing a Young diagram swaps the formal torus parameters `u` and `v`, matching
`jackPlancherelWeight_transpose`. -/
theorem equivariantEdgeMeasureWith_transpose {K : Type*} [Field K]
    {u v : K} (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam : YoungDiagram) :
    equivariantEdgeMeasureWith u v lam.transpose = equivariantEdgeMeasureWith v u lam := by
  have hvu : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * v - (b : K) * u ≠ 0 := by
    intro a b hab heq
    apply huv (-b) (-a)
    · intro h0
      exact hab (Prod.ext (by have := congrArg Prod.snd h0; dsimp at this; omega)
        (by have := congrArg Prod.fst h0; dsimp at this; omega))
    · push_cast
      linear_combination heq
  have h1 := jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith huv lam.transpose
  have h2 := jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith hvu lam
  rw [PaperLib.YoungDiagram.jackPlancherelWeight_transpose,
    _root_.YoungDiagram.card_transpose] at h1
  have hsign : (-1 : K) ^ lam.card ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hsign (h1.symm.trans h2)

/-- **Repaired Theorem 1**: in $\mathbb{Q}(u, v)$, every Young diagram `lam`
satisfies
$$w_{\mathrm{Jack}}(\lambda) = (-1)^{|\lambda|} w_{\mathrm{MNOP}}(\lambda).$$ -/
theorem jackPlancherelMeasure_eq_neg_one_pow_mul_equivariantEdgeMeasure (lam : YoungDiagram) :
    jackPlancherelMeasure lam = (-1 : EdgeParamField) ^ lam.card * equivariantEdgeMeasure lam := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_eq_neg_one_pow_mul_equivariantEdgeMeasureWith
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) lam

/-- Odd-size specialization in `EdgeParamField`: when `Odd lam.card`,
$w_{\mathrm{Jack}}(\lambda) = -w_{\mathrm{MNOP}}(\lambda)$. -/
theorem jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_of_odd {lam : YoungDiagram}
    (hodd : Odd lam.card) :
    jackPlancherelMeasure lam = -equivariantEdgeMeasure lam := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_of_odd
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) hodd

/-- Even-size specialization in `EdgeParamField`: when `Even lam.card`,
$w_{\mathrm{Jack}}(\lambda) = +w_{\mathrm{MNOP}}(\lambda)$. -/
theorem jackPlancherelMeasure_eq_equivariantEdgeMeasure_of_even {lam : YoungDiagram}
    (heven : Even lam.card) :
    jackPlancherelMeasure lam = equivariantEdgeMeasure lam := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_eq_equivariantEdgeMeasureWith_of_even
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) heven

/-- **Disproof of literal Theorem 1 on every even-size partition in `EdgeParamField`**: when
`Even lam.card`, $w_{\mathrm{Jack}}(\lambda) \neq -w_{\mathrm{MNOP}}(\lambda)$. -/
theorem jackPlancherelMeasure_ne_neg_equivariantEdgeMeasure_of_even {lam : YoungDiagram}
    (heven : Even lam.card) :
    jackPlancherelMeasure lam ≠ -equivariantEdgeMeasure lam := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_ne_neg_equivariantEdgeMeasureWith_of_even
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) heven

/-- **Exact odd-parity biconditional (`↔`) in `EdgeParamField`**:
$w_{\mathrm{Jack}}(\lambda) = -w_{\mathrm{MNOP}}(\lambda)$ holds if and only if `Odd lam.card`. -/
theorem jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_iff_odd (lam : YoungDiagram) :
    jackPlancherelMeasure lam = -equivariantEdgeMeasure lam ↔ Odd lam.card := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_eq_neg_equivariantEdgeMeasureWith_iff_odd
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) lam

/-- **Exact even-parity biconditional (`↔`) in `EdgeParamField`**:
$w_{\mathrm{Jack}}(\lambda) = +w_{\mathrm{MNOP}}(\lambda)$ holds if and only if `Even lam.card`. -/
theorem jackPlancherelMeasure_eq_equivariantEdgeMeasure_iff_even (lam : YoungDiagram) :
    jackPlancherelMeasure lam = equivariantEdgeMeasure lam ↔ Even lam.card := by
  simp only [jackPlancherelMeasure_def, equivariantEdgeMeasure_eq_with]
  exact jackPlancherelWeight_eq_equivariantEdgeMeasureWith_iff_even
    (fun _ _ h ↦ edgeParam_linear_ne_zero h) lam

/-- **Repaired Theorem 1 for integer partitions `p : Nat.Partition n` ($\lambda \vdash n$)**:
for every natural number `n` and integer partition `p : Nat.Partition n`,
$$w_{\mathrm{Jack}}(\lambda) = (-1)^n w_{\mathrm{MNOP}}(\lambda).$$ -/
theorem jackPlancherelMeasure_ofPartition_eq_neg_one_pow_mul_equivariantEdgeMeasure
    {n : ℕ} (p : Nat.Partition n) :
    jackPlancherelMeasure (ofPartition p) =
      (-1 : EdgeParamField) ^ n * equivariantEdgeMeasure (ofPartition p) := by
  simpa [_root_.YoungDiagram.card_ofPartition] using
    jackPlancherelMeasure_eq_neg_one_pow_mul_equivariantEdgeMeasure (ofPartition p)

/-- Odd-parity biconditional for integer partitions `p : Nat.Partition n`:
$w_{\mathrm{Jack}}(\lambda) = -w_{\mathrm{MNOP}}(\lambda) \iff \mathrm{Odd}\;n$. -/
theorem jackPlancherelMeasure_ofPartition_eq_neg_iff_odd {n : ℕ} (p : Nat.Partition n) :
    jackPlancherelMeasure (ofPartition p) = -equivariantEdgeMeasure (ofPartition p) ↔ Odd n := by
  simpa [_root_.YoungDiagram.card_ofPartition] using
    jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_iff_odd (ofPartition p)

/-- Even-parity biconditional for integer partitions `p : Nat.Partition n`:
$w_{\mathrm{Jack}}(\lambda) = +w_{\mathrm{MNOP}}(\lambda) \iff \mathrm{Even}\;n$. -/
theorem jackPlancherelMeasure_ofPartition_eq_iff_even {n : ℕ} (p : Nat.Partition n) :
    jackPlancherelMeasure (ofPartition p) = equivariantEdgeMeasure (ofPartition p) ↔ Even n := by
  simpa [_root_.YoungDiagram.card_ofPartition] using
    jackPlancherelMeasure_eq_equivariantEdgeMeasure_iff_even (ofPartition p)

private lemma ofRowLens_two_ne_bot : ofRowLens [2] (by decide) ≠ ⊥ := by
  intro hemp
  have hmem : (0, 0) ∈ ofRowLens [2] (by decide) := by
    rw [_root_.YoungDiagram.mem_ofRowLens]; decide
  rw [hemp] at hmem
  exact _root_.YoungDiagram.notMem_bot _ hmem

private lemma card_ofRowLens_two : (ofRowLens [2] (by decide)).card = 2 := by
  have h2 : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | r <;> simp; omega
  change (ofRowLens [2] (by decide)).cells.card = 2
  rw [h2]
  decide

/-- Refutation of the verbatim Theorem 1 (`\label{mainresult}`, `maincopy.tex` lines 130–135) in
$\mathbb{Q}(u, v)$. -/
theorem not_mainresult_literal :
    ¬ (∀ lam : YoungDiagram, jackPlancherelMeasure lam = -equivariantEdgeMeasure lam) := by
  intro hall
  exact jackPlancherelMeasure_ne_neg_equivariantEdgeMeasure_of_even
    (lam := ofRowLens [2] (by decide)) (by rw [card_ofRowLens_two]; exact ⟨1, rfl⟩)
    (hall (ofRowLens [2] (by decide)))

/-- Refutation of the literal Theorem 1 even when restricted to nonempty Young diagrams `lam ≠ ⊥`,
witnessed by $\lambda = (2)$. -/
theorem not_mainresult_literal_nonempty :
    ¬ (∀ lam : YoungDiagram, lam ≠ ⊥ →
        jackPlancherelMeasure lam = -equivariantEdgeMeasure lam) := by
  intro hall
  exact jackPlancherelMeasure_ne_neg_equivariantEdgeMeasure_of_even
    (lam := ofRowLens [2] (by decide)) (by rw [card_ofRowLens_two]; exact ⟨1, rfl⟩)
    (hall (ofRowLens [2] (by decide)) ofRowLens_two_ne_bot)

/-- Refutation of the literal Theorem 1 over any field `K` satisfying the standing
$\mathbb{Z}$-linear independence hypothesis on `u, v ∈ K`, even when restricted to `lam ≠ ⊥`. -/
theorem not_mainresult_literal_with {K : Type*} [Field K] {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0) :
    ¬ (∀ lam : YoungDiagram, lam ≠ ⊥ →
        jackPlancherelWeight u v lam = -equivariantEdgeMeasureWith u v lam) := by
  intro hall
  exact jackPlancherelWeight_ne_neg_equivariantEdgeMeasureWith_of_even huv
    (lam := ofRowLens [2] (by decide)) (by rw [card_ofRowLens_two]; exact ⟨1, rfl⟩)
    (hall (ofRowLens [2] (by decide)) ofRowLens_two_ne_bot)

/-- Concrete $\mathbb{Q}$ witness refuting literal Theorem 1 at $(u, v) = (2, 1)$ on $\mu = (2)$:
both weights equal $+1/12$, so $1/12 \neq -1/12$. -/
theorem jackPlancherelWeight_two_one_ofRowLens_two_ne_neg :
    jackPlancherelWeight (2 : ℚ) 1 (ofRowLens [2] (by decide)) ≠
      -equivariantEdgeMeasureWith (2 : ℚ) 1 (ofRowLens [2] (by decide)) := by
  rw [jackPlancherelWeight_two_one_ofRowLens_two,
    equivariantEdgeMeasureWith_two_one_ofRowLens_two]
  norm_num

/-- Non-vacuity: `EdgeParamField` $\mathbb{Q}(u, v)$ genuinely inhabits the standing
$\mathbb{Z}$-linear independence hypothesis on `(u, v)`. -/
theorem exists_linearIndep_params_edgeParamField :
    ∃ u v : EdgeParamField, ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      (a : EdgeParamField) * u - (b : EdgeParamField) * v ≠ 0 :=
  ⟨edgeParamU, edgeParamV, fun _ _ h ↦ edgeParam_linear_ne_zero h⟩

/-- Explicit `nonvacuity_*` witness for the standing $\mathbb{Z}$-linear independence hypothesis
on `(u, v)` in `EdgeParamField`. -/
theorem nonvacuity_linearIndep_params :
    ∃ u v : EdgeParamField, ∀ a b : ℤ, (a, b) ≠ (0, 0) →
      (a : EdgeParamField) * u - (b : EdgeParamField) * v ≠ 0 :=
  exists_linearIndep_params_edgeParamField

/-- Shared-carrier existential counterexample to the literal Theorem 1,
witnessed on the non-empty Young diagram $\lambda = (2)$. -/
theorem counterexample_mainresult_literal :
    ∃ lam : YoungDiagram,
      lam ≠ ⊥ ∧ jackPlancherelMeasure lam ≠ -equivariantEdgeMeasure lam :=
  ⟨ofRowLens [2] (by decide), ofRowLens_two_ne_bot,
    jackPlancherelMeasure_ne_neg_equivariantEdgeMeasure_of_even
      (by rw [card_ofRowLens_two]; exact ⟨1, rfl⟩)⟩

/-- Joint `nonvacuity_*` witness on Figure 5's $\mu = (3, 1, 1) \subseteq \lambda = (3, 2, 1)$ over
`EdgeParamField`, certifying that all standing hypotheses hold simultaneously while both
telescoping regimes ($1 < \ell$ and $\ell < m$) are non-empty (`ℓ = 2`, `m = 3`). -/
theorem nonvacuity_covering_pair_both_regimes :
    ∃ (μ lam : YoungDiagram) (u v : EdgeParamField),
      μ ≠ ⊥ ∧ μ ≤ lam ∧ μ.card + 1 = lam.card ∧
        1 < removedCornerIdx μ lam ∧ removedCornerIdx μ lam < cornerCount lam ∧
        (∀ a b : ℤ, (a, b) ≠ (0, 0) →
          (a : EdgeParamField) * u - (b : EdgeParamField) * v ≠ 0) := by
  refine ⟨ofRowLens [3, 1, 1] (by decide), ofRowLens [3, 2, 1] (by decide),
    edgeParamU, edgeParamV, ?_, three_one_one_le_three_two_one, card_three_one_one_add_one,
    by rw [removedCornerIdx_three_one_one_three_two_one]; decide,
    by rw [removedCornerIdx_three_one_one_three_two_one, three_two_one_cornerCount]; decide,
    fun _ _ h ↦ edgeParam_linear_ne_zero h⟩
  intro hemp
  have hmem : (0, 0) ∈ ofRowLens [3, 1, 1] (by decide) := by
    rw [_root_.YoungDiagram.mem_ofRowLens]
    decide
  rw [hemp] at hmem
  exact _root_.YoungDiagram.notMem_bot _ hmem

/-- Complete Figure 5 (`\label{fig:examplegrowingbyonebox}`, `maincopy.tex` lines 403–441)
evaluation on $\mu = (3, 1, 1) \subseteq \lambda = (3, 2, 1)$:
$m = 3$, $\ell = 2$, $(\rho_2, \gamma_2) = (1, 1)$, $w_{\mathrm{Jack}}(\mu) =
-w_{\mathrm{MNOP}}(\mu)$ ($|\mu| = 5$, odd), $w_{\mathrm{Jack}}(\lambda) =
+w_{\mathrm{MNOP}}(\lambda)$ ($|\lambda| = 6$, even), and
$w_{\mathrm{Jack}}(\lambda) / w_{\mathrm{Jack}}(\mu) =
-(w_{\mathrm{MNOP}}(\lambda) / w_{\mathrm{MNOP}}(\mu))$. -/
theorem figure_five_covering_pair_three_one_one_three_two_one :
    let μ := ofRowLens [3, 1, 1] (by decide)
    let lam := ofRowLens [3, 2, 1] (by decide)
    cornerCount lam = 3 ∧
      removedCornerIdx μ lam = 2 ∧
      (cornerRowZ lam 2, cornerColZ lam 2) = (1, 1) ∧
      jackPlancherelMeasure μ = -equivariantEdgeMeasure μ ∧
      jackPlancherelMeasure lam = equivariantEdgeMeasure lam ∧
      jackPlancherelMeasure lam / jackPlancherelMeasure μ =
        -(equivariantEdgeMeasure lam / equivariantEdgeMeasure μ) := by
  dsimp only
  have h311_cells : (ofRowLens [3, 1, 1] (by decide)).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} := by
    ext ⟨r, c⟩
    rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp
    omega
  have h311_card : (ofRowLens [3, 1, 1] (by decide)).card = 5 := by
    change (ofRowLens [3, 1, 1] (by decide)).cells.card = 5
    rw [h311_cells]
    decide
  have h321_card : (ofRowLens [3, 2, 1] (by decide)).card = 6 := by
    have := card_three_one_one_add_one
    omega
  exact ⟨three_two_one_cornerCount, removedCornerIdx_three_one_one_three_two_one,
    three_two_one_corner_coords.2.1,
    jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_of_odd (by rw [h311_card]; exact ⟨2, rfl⟩),
    jackPlancherelMeasure_eq_equivariantEdgeMeasure_of_even (by rw [h321_card]; exact ⟨3, rfl⟩),
    jackPlancherelMeasure_div_eq_neg_equivariantEdgeMeasure_div
      card_three_one_one_add_one three_one_one_le_three_two_one⟩

/-- Non-vacuity: the standing hypotheses of Proposition 4, Proposition 5, Theorem 6, and Theorem 1
hold jointly on the non-degenerate covering pair `(2) ≤ (2, 1)` over `EdgeParamField`. -/
theorem exists_covering_pair_and_linearIndep_params :
    ∃ (μ lam : YoungDiagram) (u v : EdgeParamField),
      μ ≠ ⊥ ∧ μ ≤ lam ∧ μ.card + 1 = lam.card ∧
        (∀ a b : ℤ, (a, b) ≠ (0, 0) →
          (a : EdgeParamField) * u - (b : EdgeParamField) * v ≠ 0) := by
  refine ⟨ofRowLens [2] (by decide), ofRowLens [2, 1] (by decide), edgeParamU, edgeParamV,
    ofRowLens_two_ne_bot, ?_, ?_, fun _ _ h ↦ edgeParam_linear_ne_zero h⟩
  · intro ⟨r, c⟩ h
    rw [_root_.YoungDiagram.mem_ofRowLens] at h ⊢
    rcases r with _ | _ | r <;> simp at h ⊢; omega
  · have h2 : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by
      ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
      rcases r with _ | r <;> simp; omega
    have h21 : (ofRowLens [2, 1] (by decide)).cells = {(0, 0), (0, 1), (1, 0)} := by
      ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
      rcases r with _ | _ | r <;> simp; omega
    change (ofRowLens [2] (by decide)).cells.card + 1 = (ofRowLens [2, 1] (by decide)).cells.card
    rw [h2, h21]
    decide

/-- At the empty Young diagram `⊥` ($|\bot| = 0$, even), both `jackPlancherelMeasure ⊥` and
`equivariantEdgeMeasure ⊥` equal `1`. -/
theorem jackPlancherelMeasure_bot_eq_equivariantEdgeMeasure_bot :
    jackPlancherelMeasure ⊥ = equivariantEdgeMeasure ⊥ := by
  simp

/-- Single-box check on $\nu = (1)$ ($|\nu| = 1$, odd): `jackPlancherelMeasure` equals
`-equivariantEdgeMeasure`. -/
theorem jackPlancherelMeasure_one_eq_neg_equivariantEdgeMeasure_one :
    jackPlancherelMeasure (ofRowLens [1] (by decide)) =
      -equivariantEdgeMeasure (ofRowLens [1] (by decide)) := by
  simp

/-- Two-box check on $\mu = (2)$ ($|\mu| = 2$, even): `jackPlancherelMeasure` equals
`+equivariantEdgeMeasure`. -/
theorem jackPlancherelMeasure_two_eq_equivariantEdgeMeasure_two :
    jackPlancherelMeasure (ofRowLens [2] (by decide)) =
      equivariantEdgeMeasure (ofRowLens [2] (by decide)) := by
  refine jackPlancherelMeasure_eq_equivariantEdgeMeasure_of_even ?_
  rw [card_ofRowLens_two]
  exact ⟨1, rfl⟩

/-- Three-box check on $\lambda = (2, 1)$ ($|\lambda| = 3$, odd): `jackPlancherelMeasure` equals
`-equivariantEdgeMeasure`. -/
theorem jackPlancherelMeasure_two_one_eq_neg_equivariantEdgeMeasure_two_one :
    jackPlancherelMeasure (ofRowLens [2, 1] (by decide)) =
      -equivariantEdgeMeasure (ofRowLens [2, 1] (by decide)) := by
  refine jackPlancherelMeasure_eq_neg_equivariantEdgeMeasure_of_odd ?_
  have h21 : (ofRowLens [2, 1] (by decide)).cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | r <;> simp; omega
  have hcard : (ofRowLens [2, 1] (by decide)).card = 3 := by
    change (ofRowLens [2, 1] (by decide)).cells.card = 3
    rw [h21]
    decide
  rw [hcard]
  exact ⟨1, rfl⟩

/-- Non-degenerate intended-domain sanity check on $\lambda = (3, 2, 1)$ (Figure 5 of
`maincopy.tex`, $|\lambda| = 6$, even): `jackPlancherelMeasure` equals `+equivariantEdgeMeasure`. -/
theorem jackPlancherelMeasure_three_two_one_eq_equivariantEdgeMeasure_three_two_one :
    jackPlancherelMeasure (ofRowLens [3, 2, 1] (by decide)) =
      equivariantEdgeMeasure (ofRowLens [3, 2, 1] (by decide)) := by
  refine jackPlancherelMeasure_eq_equivariantEdgeMeasure_of_even ?_
  have hcells : (ofRowLens [3, 2, 1] (by decide)).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | _ | r <;> simp <;> omega
  have hcard : (ofRowLens [3, 2, 1] (by decide)).card = 6 := by
    change (ofRowLens [3, 2, 1] (by decide)).cells.card = 6
    rw [hcells]
    decide
  rw [hcard]
  exact ⟨3, rfl⟩

end MainTheorem

end Papers.arxiv_2410_03912
