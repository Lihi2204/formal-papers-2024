module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhe Li, Jun Li, Shuang Liang, Manli Lou,
   "Assouad type dimensions of homogeneous Moran sets and Cantor-like sets", arXiv:2407.14837 (v1),
   https://arxiv.org/abs/2407.14837v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleCutoff
public import Papers.arxiv_2407_14837.MoranStructures

import all Papers.arxiv_2407_14837.MoranStructures
import Mathlib.Order.Filter.ENNReal

/-!
# Assouad Dimension and Lower Dimension of Homogeneous Moran Sets

This module formalizes the homogeneous Moran dimension results of Sections 3 and 4 of
*Assouad type dimensions of homogeneous Moran sets and Cantor-like sets* (`arXiv:2407.14837v1`).
It establishes the diameter-cutoff characterizations of Assouad and lower dimensions on compact
sets together with a singleton counterexample when the positive-diameter hypothesis is omitted,
defines the finite-block logarithmic ratio `moranBlockRatio` and the asymptotic Moran dimension
quantities `moranAssouadFormula` and `moranLowerFormula`, proves affine rescaling invariance and
one-dimensional basic-interval covering bounds, proves the exact Assouad dimension formula and
upper bound on the lower dimension under bounded branching $\sup_{k \ge 1} n_k < \infty$ (as well
as under $\inf_{k \ge 1} c_k > 0$), and evaluates these bounds on the middle-third Cantor set.

## Main declarations

- `Papers.arxiv_2407_14837.assouadDim_eq_iInf_diamCutoff_of_isCompact`,
  `Papers.arxiv_2407_14837.lowerDim_eq_iSup_diamCutoff_of_diam_pos`,
  `Papers.arxiv_2407_14837.lowerDim_eq_iSup_diamCutoff_of_isCompact`,
  `Papers.arxiv_2407_14837.assouadDim_and_lowerDim_eq_diamCutoff_of_isCompact`,
  `Papers.arxiv_2407_14837.not_lowerDim_eq_iSup_diamCutoff_singleton`: diameter-cutoff
  characterizations and singleton counterexample when $\mathrm{diam}(F) = 0$.
- `Papers.arxiv_2407_14837.moranBlockRatio`,
  `Papers.arxiv_2407_14837.moranAssouadFormula`,
  `Papers.arxiv_2407_14837.moranLowerFormula`,
  `Papers.arxiv_2407_14837.moranAssouadFormula_eq_ofReal`,
  `Papers.arxiv_2407_14837.moranLowerFormula_eq_ofReal`: block logarithmic ratios and upper/lower
  Moran dimension formulas in $\mathbb{R}_{\ge 0\infty}$ and $\mathbb{R}$.
- `Papers.arxiv_2407_14837.assouadDim_limitSet_rescaleToUnit`,
  `Papers.arxiv_2407_14837.lowerDim_limitSet_rescaleToUnit`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.exists_interval_subset_ball`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.card_word_inter_closedBall_le_four`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.coveringNumber_ball_ge_prod_div_four_mul`,
  `Papers.arxiv_2407_14837.HomogeneousMoranStructure.coveringNumber_ball_le_four_mul_prod`:
  bi-Lipschitz normalization to $[0, 1]$ and one-dimensional covering estimates.
- `Papers.arxiv_2407_14837.HomogeneousMoranStructure.assouadDim_limitSet`,
  `Papers.arxiv_2407_14837.assouadDim_eq_of_isHomogeneousMoranSet`,
  `Papers.arxiv_2407_14837.assouadDim_eq_of_isHomogeneousMoranSet_of_inf_c_pos`: exact Assouad
  dimension formula for homogeneous Moran sets with bounded branching.
- `Papers.arxiv_2407_14837.HomogeneousMoranStructure.lowerDim_limitSet_le`,
  `Papers.arxiv_2407_14837.lowerDim_le_of_isHomogeneousMoranSet`,
  `Papers.arxiv_2407_14837.lowerDim_le_of_isHomogeneousMoranSet_of_inf_c_pos`,
  `Papers.arxiv_2407_14837.assouadDim_middleThirdMoranSet`,
  `Papers.arxiv_2407_14837.lowerDim_le_middleThirdMoranSet`: lower-dimension upper bound and
  middle-third Cantor evaluation.

## Source correspondence

- `main.tex` (Sections 3–4, `arXiv:2407.14837v1`):
  `\label{thm1}` (`main.tex:320-326`), `main.tex:328-331`, `\label{thm2}` (`main.tex:334-340`),
  `\label{eq}` (`main.tex:371-384`),
  `main.tex:388-469` (`\label{1}`–`\label{7}`), `main.tex:472-503` (`\label{8}`–`\label{9}`),
  `main.tex:505-510`.

## Formalization Notes

- In `arXiv:2407.14837v1`, Eq. (`Assouad21`) of `\label{eq}` (`main.tex:380-383`) is stated for an
  arbitrary compact subset $F$ of a metric space without requiring $0 < \mathrm{diam}(F)$. When
  $F = \{0\} \subset \mathbb{R}$, $\mathrm{diam}(F) = 0$ makes the scale range $r < R < |F|$ empty
  so the supremum evaluates to $\infty$, whereas $\dim_{\mathrm{L}}(\{0\}) = 0$; see
  `not_lowerDim_eq_iSup_diamCutoff_singleton` and `README.md#formalization-notes`. All
  homogeneous Moran sets satisfy $0 < \mathrm{diam}(E)$ (`diam_limitSet_pos`), so the downstream
  proof of `\label{thm2}` is unaffected.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2407_14837

/-! ### Diameter-Cutoff Characterizations and Singleton Counterexample -/

section DiamCutoff

/-- Diameter-cutoff characterization of Assouad dimension on compact subsets of pseudometric
spaces: $\dim_{\mathrm{A}}(F)$ equals the infimum of $s \ge 0$ admitting $b, c > 0$ such that
$N_r(F \cap B(x, R)) \le c (R / r)^s$ for all $x \in F$, $0 < r < b$, and
$r < R < \mathrm{diam}(F)$. -/
theorem assouadDim_eq_iInf_diamCutoff_of_isCompact {X : Type*} [PseudoMetricSpace X] {F : Set X}
    (hF : IsCompact F) :
    Metric.assouadDim F =
      ⨅ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ F → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam F →
          (Metric.coveringNumber r (F ∩ Metric.ball x R) : ℝ≥0∞) ≤ ↑(c * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞) :=
  hF.assouadDim_eq_iInf_diamCutoff

/-- Diameter-cutoff characterization of lower dimension on subsets of pseudometric spaces with
strictly positive diameter $0 < \mathrm{diam}(F)$. -/
theorem lowerDim_eq_iSup_diamCutoff_of_diam_pos {X : Type*} [PseudoMetricSpace X] {F : Set X}
    (hF : 0 < Metric.diam F) :
    Metric.lowerDim F =
      ⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ F → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam F →
          ↑(c * (R / r) ^ (s : ℝ)) ≤ (Metric.coveringNumber r (F ∩ Metric.ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞) :=
  Metric.lowerDim_eq_iSup_diamCutoff hF

/-- Diameter-cutoff characterization of lower dimension on nontrivial compact subsets of metric
spaces, where compactness and nontriviality guarantee $0 < \mathrm{diam}(F)$. -/
theorem lowerDim_eq_iSup_diamCutoff_of_isCompact {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) (hF_nontriv : F.Nontrivial) :
    Metric.lowerDim F =
      ⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ F → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam F →
          ↑(c * (R / r) ^ (s : ℝ)) ≤ (Metric.coveringNumber r (F ∩ Metric.ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hF_nontriv
  exact Metric.lowerDim_eq_iSup_diamCutoff
    ((dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem hF.isBounded hx hy))

/-- Combined diameter-cutoff characterization of Assouad dimension and lower dimension on compact
subsets of pseudometric spaces with $0 < \mathrm{diam}(F)$. -/
theorem assouadDim_and_lowerDim_eq_diamCutoff_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {F : Set X} (hF : IsCompact F) (hF_diam : 0 < Metric.diam F) :
    (Metric.assouadDim F =
      ⨅ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ F → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam F →
          (Metric.coveringNumber r (F ∩ Metric.ball x R) : ℝ≥0∞) ≤ ↑(c * (R / r) ^ (s : ℝ))),
        (s : ℝ≥0∞)) ∧
    (Metric.lowerDim F =
      ⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ F → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R → (R : ℝ) < Metric.diam F →
          ↑(c * (R / r) ^ (s : ℝ)) ≤ (Metric.coveringNumber r (F ∩ Metric.ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞)) :=
  ⟨hF.assouadDim_eq_iInf_diamCutoff, Metric.lowerDim_eq_iSup_diamCutoff hF_diam⟩

/-- On the compact singleton $\{0\} \subset \mathbb{R}$, the diameter-cutoff supremum evaluates to
$\top$ because the condition $R < \mathrm{diam}(\{0\}) = 0$ is vacuous for $R \ge 0$. -/
theorem iSup_diamCutoff_singleton_eq_top :
    (⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
      ∀ ⦃x : ℝ⦄, x ∈ ({(0 : ℝ)} : Set ℝ) → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R →
        (R : ℝ) < Metric.diam ({(0 : ℝ)} : Set ℝ) →
        ↑(c * (R / r) ^ (s : ℝ)) ≤
          (Metric.coveringNumber r (({(0 : ℝ)} : Set ℝ) ∩ Metric.ball x R) : ℝ≥0∞)),
      (s : ℝ≥0∞)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun m : ℕ ↦ le_iSup₂_of_le (m : ℝ≥0) ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    (by simp)
  intro x _ r R _ _ _ hR
  rw [Metric.diam_singleton] at hR
  exact absurd hR (not_lt_of_ge R.coe_nonneg)

/-- Counterexample showing that $0 < \mathrm{diam}(F)$ cannot be omitted from the diameter-cutoff
characterization of lower dimension on compact sets: on $\{0\} \subset \mathbb{R}$,
$\dim_{\mathrm{L}}(\{0\}) = 0$ whereas the diameter-cutoff supremum equals $\top$. -/
theorem not_lowerDim_eq_iSup_diamCutoff_singleton :
    Metric.lowerDim ({(0 : ℝ)} : Set ℝ) ≠
      ⨆ (s : ℝ≥0) (_ : ∃ b c : ℝ≥0, 0 < b ∧ 0 < c ∧
        ∀ ⦃x : ℝ⦄, x ∈ ({(0 : ℝ)} : Set ℝ) → ∀ ⦃r R : ℝ≥0⦄, 0 < r → r < b → r < R →
          (R : ℝ) < Metric.diam ({(0 : ℝ)} : Set ℝ) →
          ↑(c * (R / r) ^ (s : ℝ)) ≤
            (Metric.coveringNumber r (({(0 : ℝ)} : Set ℝ) ∩ Metric.ball x R) : ℝ≥0∞)),
        (s : ℝ≥0∞) := by
  rw [Metric.lowerDim_singleton, iSup_diamCutoff_singleton_eq_top]
  exact ENNReal.zero_ne_top

end DiamCutoff

/-! ### Finite-Block Logarithmic Ratios and Moran Dimension Formulas -/

section MoranFormulas

/-- Finite-block logarithmic branching-to-contraction ratio
$\frac{\log(n_{k+1} \cdots n_{k+l})}{-\log(c_{k+1} \cdots c_{k+l})}$ for $k, l \in \mathbb{N}$. -/
noncomputable def moranBlockRatio (n : ℕ → ℕ) (c : ℕ → ℝ) (k l : ℕ) : ℝ :=
  Real.log (∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) /
    (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i))

/-- Definitional unfolding of `moranBlockRatio`. -/
theorem moranBlockRatio_def (n : ℕ → ℕ) (c : ℕ → ℝ) (k l : ℕ) :
    moranBlockRatio n c k l =
      Real.log (∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) /
        (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) := by
  rfl

/-- Rewrite `moranBlockRatio` using the natural-number product
$\prod_{i = k + 1}^{k + l} n_i$ cast to $\mathbb{R}$. -/
theorem moranBlockRatio_eq_natCast_prod (n : ℕ → ℕ) (c : ℕ → ℝ) (k l : ℕ) :
    moranBlockRatio n c k l =
      Real.log ((∏ i ∈ Finset.Ioc k (k + l), n i : ℕ) : ℝ) /
        (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) := by
  rw [moranBlockRatio_def, Nat.cast_prod]

/-- Asymptotic Assouad dimension formula
$\limsup_{l \to \infty} \sup_{k \ge 1} \frac{\log(n_{k+1} \cdots n_{k+l})}
{-\log(c_{k+1} \cdots c_{k+l})}$ valued in $\mathbb{R}_{\ge 0\infty}$. -/
noncomputable def moranAssouadFormula (n : ℕ → ℕ) (c : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun l : ℕ ↦ ⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l))
    Filter.atTop

/-- Asymptotic lower-dimension upper-bound formula
$\liminf_{l \to \infty} \inf_{k \ge 1} \frac{\log(n_{k+1} \cdots n_{k+l})}
{-\log(c_{k+1} \cdots c_{k+l})}$ valued in $\mathbb{R}_{\ge 0\infty}$. -/
noncomputable def moranLowerFormula (n : ℕ → ℕ) (c : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun l : ℕ ↦ ⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l))
    Filter.atTop

/-- Definitional unfolding of `moranAssouadFormula`. -/
theorem moranAssouadFormula_def (n : ℕ → ℕ) (c : ℕ → ℝ) :
    moranAssouadFormula n c =
      Filter.limsup
        (fun l : ℕ ↦ ⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l))
        Filter.atTop := by
  rfl

/-- Definitional unfolding of `moranLowerFormula`. -/
theorem moranLowerFormula_def (n : ℕ → ℕ) (c : ℕ → ℝ) :
    moranLowerFormula n c =
      Filter.liminf
        (fun l : ℕ ↦ ⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l))
        Filter.atTop := by
  rfl

private lemma prod_n_pos {n : ℕ → ℕ} (hn : ∀ i ≥ 1, 2 ≤ n i) (k l : ℕ) :
    0 < ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) := by
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
  have h2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn i hi1
  linarith

private lemma one_le_prod_n {n : ℕ → ℕ} (hn : ∀ i ≥ 1, 2 ≤ n i) (p q : ℕ) :
    1 ≤ ∏ i ∈ Finset.Ioc p q, (n i : ℝ) := by
  refine Finset.one_le_prod₀ fun i hi ↦ ?_
  have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
  have h2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn i hi1
  linarith

private lemma prod_c_pos {c : ℕ → ℝ} (hc : ∀ i ≥ 1, 0 < c i) (p q : ℕ) :
    0 < ∏ i ∈ Finset.Ioc p q, c i := by
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
  exact hc i hi1

private lemma c_le_half_of_moran {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) {i : ℕ} (hi : 1 ≤ i) :
    c i ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn i hi
  have hci := hc i hi
  have hnci := hnc i hi
  nlinarith

private lemma prod_c_le_half_pow {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (k l : ℕ) :
    ∏ i ∈ Finset.Ioc k (k + l), c i ≤ (1 / 2 : ℝ) ^ l := by
  have hcard : (Finset.Ioc k (k + l)).card = l := by simp
  calc ∏ i ∈ Finset.Ioc k (k + l), c i
    _ ≤ ∏ _i ∈ Finset.Ioc k (k + l), (1 / 2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
          exact (hc i hi1).le
        · have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
          exact c_le_half_of_moran hn hc hnc hi1
    _ = (1 / 2 : ℝ) ^ l := by rw [Finset.prod_const, hcard]

private lemma mul_log_two_le_neg_log_prod_c {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (k l : ℕ) :
    (l : ℝ) * Real.log 2 ≤ -Real.log (∏ i ∈ Finset.Ioc k (k + l), c i) := by
  have hpos := prod_c_pos hc k (k + l)
  have hle := prod_c_le_half_pow hn hc hnc k l
  have hlog : Real.log (∏ i ∈ Finset.Ioc k (k + l), c i) ≤ Real.log ((1 / 2 : ℝ) ^ l) :=
    Real.log_le_log hpos hle
  have hlog_half : Real.log ((1 / 2 : ℝ) ^ l) = -((l : ℝ) * Real.log 2) := by
    rw [Real.log_pow, one_div, Real.log_inv, mul_neg]
  linarith

private lemma neg_log_prod_c_pos {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    0 < -Real.log (∏ i ∈ Finset.Ioc k (k + l), c i) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (mul_pos hl_pos hlog2).trans_le (mul_log_two_le_neg_log_prod_c hn hc hnc k l)

/-- Under the homogeneous Moran conditions $n_i \ge 2$, $c_i > 0$, and $n_i c_i < 1$, every block
ratio `moranBlockRatio n c k l` is nonnegative. -/
theorem moranBlockRatio_nonneg {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (k l : ℕ) :
    0 ≤ moranBlockRatio n c k l := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [moranBlockRatio]
  · have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    exact div_nonneg (Real.log_nonneg (one_le_prod_n hn k (k + l)))
      (neg_log_prod_c_pos hn hc hnc k hl).le

/-- Under the homogeneous Moran conditions $n_i \ge 2$, $c_i > 0$, and $n_i c_i < 1$, every block
ratio `moranBlockRatio n c k l` is at most $1$. -/
theorem moranBlockRatio_le_one {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (k l : ℕ) :
    moranBlockRatio n c k l ≤ 1 := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [moranBlockRatio]
  · have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    have hden := neg_log_prod_c_pos hn hc hnc k hl
    rw [moranBlockRatio_def, div_le_one hden]
    have hprod_le : (∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) *
        (∏ i ∈ Finset.Ioc k (k + l), c i) ≤ 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_one₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
        exact mul_nonneg (Nat.cast_nonneg _) (hc i hi1).le
      · have hi1 : 1 ≤ i := by simp only [Finset.mem_Ioc] at hi; omega
        exact (hnc i hi1).le
    have hpc := prod_c_pos hc k (k + l)
    have hpn := prod_n_pos hn k l
    have hle_inv : ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) ≤
        (∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpc]
      exact hprod_le
    exact (Real.log_le_log hpn hle_inv).trans_eq (Real.log_inv _)

/-- Under the homogeneous Moran parameter bounds, `moranAssouadFormula n c ≤ 1`. -/
theorem moranAssouadFormula_le_one {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) :
    moranAssouadFormula n c ≤ 1 := by
  rw [moranAssouadFormula_def]
  have hle : ∀ l : ℕ,
      (⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≤ 1 := fun l ↦
    iSup₂_le fun k _ ↦
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (moranBlockRatio_le_one hn hc hnc k l)
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle)).trans_eq (limsup_const (1 : ℝ≥0∞))

/-- For all sequences $n$ and $c$, `moranLowerFormula n c ≤ moranAssouadFormula n c`. -/
theorem moranLowerFormula_le_moranAssouadFormula (n : ℕ → ℕ) (c : ℕ → ℝ) :
    moranLowerFormula n c ≤ moranAssouadFormula n c := by
  rw [moranLowerFormula_def, moranAssouadFormula_def]
  have hstep : ∀ l : ℕ,
      (⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≤
        ⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l) := fun l ↦
    (iInf₂_le 1 le_rfl).trans (le_iSup₂ (f := fun k (_ : 1 ≤ k) ↦
      ENNReal.ofReal (moranBlockRatio n c k l)) 1 le_rfl)
  exact (Filter.liminf_le_liminf (Eventually.of_forall hstep)).trans Filter.liminf_le_limsup

/-- Under the homogeneous Moran parameter bounds, `moranLowerFormula n c ≤ 1`. -/
theorem moranLowerFormula_le_one {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) :
    moranLowerFormula n c ≤ 1 :=
  (moranLowerFormula_le_moranAssouadFormula n c).trans (moranAssouadFormula_le_one hn hc hnc)

private lemma iSup_ofReal_moranBlockRatio_eq {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (l : ℕ) :
    (⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) =
      ENNReal.ofReal (sSup ((fun k ↦ moranBlockRatio n c k l) '' Ici 1)) := by
  let S : Set ℝ := (fun k ↦ moranBlockRatio n c k l) '' Ici 1
  have hSne : S.Nonempty := ⟨moranBlockRatio n c 1 l, 1, mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddAbove S :=
    ⟨1, by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_le_one hn hc hnc k l⟩
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_csSup hSbdd ⟨k, mem_Ici.mpr hk, rfl⟩
  · have htop : (⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      exact iSup₂_le fun k _ ↦
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (moranBlockRatio_le_one hn hc hnc k l)
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine csSup_le hSne ?_
    rintro _ ⟨k, hk, rfl⟩
    have hle : ENNReal.ofReal (moranBlockRatio n c k l) ≤
        ⨆ (m : ℕ) (_ : 1 ≤ m), ENNReal.ofReal (moranBlockRatio n c m l) :=
      le_iSup₂ (f := fun m (_ : 1 ≤ m) ↦ ENNReal.ofReal (moranBlockRatio n c m l)) k
        (mem_Ici.mp hk)
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle

private lemma iInf_ofReal_moranBlockRatio_eq {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) (l : ℕ) :
    (⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) =
      ENNReal.ofReal (sInf ((fun k ↦ moranBlockRatio n c k l) '' Ici 1)) := by
  let S : Set ℝ := (fun k ↦ moranBlockRatio n c k l) '' Ici 1
  have hSne : S.Nonempty := ⟨moranBlockRatio n c 1 l, 1, mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_nonneg hn hc hnc k l⟩
  refine le_antisymm ?_ ?_
  · have hle1 : (⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≤ 1 :=
      (iInf₂_le 1 le_rfl).trans
        (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (moranBlockRatio_le_one hn hc hnc 1 l))
    have htop : (⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (le_csInf hSne ?_)
    rintro _ ⟨k, hk, rfl⟩
    have hle : (⨅ (m : ℕ) (_ : 1 ≤ m), ENNReal.ofReal (moranBlockRatio n c m l)) ≤
        ENNReal.ofReal (moranBlockRatio n c k l) := iInf₂_le k (mem_Ici.mp hk)
    exact ENNReal.toReal_le_of_le_ofReal (moranBlockRatio_nonneg hn hc hnc k l) hle
  · refine le_iInf₂ fun k hk ↦ ENNReal.ofReal_le_ofReal ?_
    exact csInf_le hSbdd ⟨k, mem_Ici.mpr hk, rfl⟩

private lemma ofReal_liminf_nat_of_mem_Icc {u : ℕ → ℝ} (hu0 : ∀ l, 0 ≤ u l) (hu1 : ∀ l, u l ≤ 1) :
    ENNReal.ofReal (Filter.liminf u Filter.atTop) =
      Filter.liminf (fun l ↦ ENNReal.ofReal (u l)) Filter.atTop := by
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hu0)⟩
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    IsCoboundedUnder.of_frequently_le <| Eventually.frequently (Eventually.of_forall hu1)
  have hlim_nonneg : 0 ≤ Filter.liminf u Filter.atTop :=
    le_liminf_of_le hcobdd_ge (Eventually.of_forall hu0)
  have henn_le1 : Filter.liminf (fun l ↦ ENNReal.ofReal (u l)) Filter.atTop ≤ 1 := by
    have h1 : ∀ l, ENNReal.ofReal (u l) ≤ 1 := fun l ↦
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hu1 l)
    exact (Filter.liminf_le_liminf (Eventually.of_forall h1)).trans_eq (liminf_const (1 : ℝ≥0∞))
  have henn_ne_top : Filter.liminf (fun l ↦ ENNReal.ofReal (u l)) Filter.atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top henn_le1
  refine le_antisymm ?_ ?_
  · rw [le_liminf_iff]
    intro y hy
    have hy_top : y < ⊤ := hy.trans_le le_top
    have hy_lt : y.toReal < Filter.liminf u Filter.atTop :=
      (ENNReal.lt_ofReal_iff_toReal_lt hy_top.ne).mp hy
    let z : ℝ := (y.toReal + Filter.liminf u Filter.atTop) / 2
    have hyz : y.toReal < z := by dsimp [z]; linarith
    have hzl : z < Filter.liminf u Filter.atTop := by dsimp [z]; linarith
    filter_upwards [Filter.eventually_lt_of_lt_liminf hzl hbdd_ge] with l hl
    have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top.ne
    have hlt_u : y.toReal < u l := hyz.trans hl
    rw [← hy_eq, ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hlt_u)]
    exact hlt_u
  · rw [← ENNReal.ofReal_toReal henn_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact hx0.le.trans hlim_nonneg
    · have hlt_enn : ENNReal.ofReal x <
          Filter.liminf (fun l ↦ ENNReal.ofReal (u l)) Filter.atTop :=
        (ENNReal.ofReal_lt_iff_lt_toReal hx0 henn_ne_top).mpr hx
      have hev := Filter.eventually_lt_of_lt_liminf hlt_enn
      refine le_liminf_of_le hcobdd_ge ?_
      filter_upwards [hev] with l hl
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0).mp hl).le

/-- Under the homogeneous Moran parameter bounds, `moranAssouadFormula n c` equals
`ENNReal.ofReal` of the real-valued $\limsup_{l \to \infty} \sup_{k \ge 1}$ block ratio. -/
theorem moranAssouadFormula_eq_ofReal {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) :
    moranAssouadFormula n c =
      ENNReal.ofReal
        (Filter.limsup (fun l : ℕ ↦ sSup ((fun k ↦ moranBlockRatio n c k l) '' Ici 1))
          Filter.atTop) := by
  let u : ℕ → ℝ := fun l ↦ sSup ((fun k ↦ moranBlockRatio n c k l) '' Ici 1)
  have h1_mem : (1 : ℕ) ∈ Ici 1 := mem_Ici.mpr le_rfl
  have hu0 : ∀ l, 0 ≤ u l := fun l ↦
    (moranBlockRatio_nonneg hn hc hnc 1 l).trans
      (le_csSup ⟨1, by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_le_one hn hc hnc k l⟩
        ⟨1, h1_mem, rfl⟩)
  have hu1 : ∀ l, u l ≤ 1 := fun l ↦
    csSup_le ⟨moranBlockRatio n c 1 l, 1, h1_mem, rfl⟩
      (by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_le_one hn hc hnc k l)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    IsCoboundedUnder.of_frequently_ge <| Eventually.frequently (Eventually.of_forall hu0)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨1, eventually_map.mpr (Eventually.of_forall hu1)⟩
  rw [moranAssouadFormula_def]
  simp_rw [iSup_ofReal_moranBlockRatio_eq hn hc hnc]
  exact (ENNReal.ofReal_limsup hcobdd hbdd).symm

/-- Under the homogeneous Moran parameter bounds, `moranLowerFormula n c` equals
`ENNReal.ofReal` of the real-valued $\liminf_{l \to \infty} \inf_{k \ge 1}$ block ratio. -/
theorem moranLowerFormula_eq_ofReal {n : ℕ → ℕ} {c : ℕ → ℝ} (hn : ∀ i ≥ 1, 2 ≤ n i)
    (hc : ∀ i ≥ 1, 0 < c i) (hnc : ∀ i ≥ 1, (n i : ℝ) * c i < 1) :
    moranLowerFormula n c =
      ENNReal.ofReal
        (Filter.liminf (fun l : ℕ ↦ sInf ((fun k ↦ moranBlockRatio n c k l) '' Ici 1))
          Filter.atTop) := by
  let u : ℕ → ℝ := fun l ↦ sInf ((fun k ↦ moranBlockRatio n c k l) '' Ici 1)
  have h1_mem : (1 : ℕ) ∈ Ici 1 := mem_Ici.mpr le_rfl
  have hu0 : ∀ l, 0 ≤ u l := fun l ↦
    le_csInf ⟨moranBlockRatio n c 1 l, 1, h1_mem, rfl⟩
      (by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_nonneg hn hc hnc k l)
  have hu1 : ∀ l, u l ≤ 1 := fun l ↦ by
    have hmem : moranBlockRatio n c 1 l ∈ (fun k ↦ moranBlockRatio n c k l) '' Ici 1 :=
      ⟨1, h1_mem, rfl⟩
    exact (csInf_le ⟨0, by rintro _ ⟨k, -, rfl⟩; exact moranBlockRatio_nonneg hn hc hnc k l⟩
      hmem).trans (moranBlockRatio_le_one hn hc hnc 1 l)
  rw [moranLowerFormula_def]
  simp_rw [iInf_ofReal_moranBlockRatio_eq hn hc hnc]
  exact (ofReal_liminf_nat_of_mem_Icc hu0 hu1).symm

private lemma moranBlockRatio_const (N : ℕ) (q : ℝ) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    moranBlockRatio (fun _ ↦ N) (fun _ ↦ q) k l = Real.log N / (-Real.log q) := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (Finset.Ioc k (k + l)).card = l := by simp
  rw [moranBlockRatio_def, Finset.prod_const, Finset.prod_const, hcard, Real.log_pow, Real.log_pow,
    ← mul_neg]
  exact mul_div_mul_left (Real.log N) (-Real.log q) hl_ne

/-- On constant sequences $n_k = N$ and $c_k = q$, `moranAssouadFormula` evaluates to
`ENNReal.ofReal (Real.log N / (-Real.log q))`. -/
theorem moranAssouadFormula_const (N : ℕ) (q : ℝ) :
    moranAssouadFormula (fun _ ↦ N) (fun _ ↦ q) =
      ENNReal.ofReal (Real.log N / (-Real.log q)) := by
  rw [moranAssouadFormula_def]
  have hev : ∀ᶠ l : ℕ in Filter.atTop,
      (⨆ (k : ℕ) (_ : 1 ≤ k),
        ENNReal.ofReal (moranBlockRatio (fun _ ↦ N) (fun _ ↦ q) k l)) =
        ENNReal.ofReal (Real.log N / (-Real.log q)) := by
    refine eventually_atTop.mpr ⟨1, fun l hl ↦ le_antisymm ?_ ?_⟩
    · refine iSup₂_le fun k _ ↦ ?_
      rw [moranBlockRatio_const N q k hl]
    · have h1 := moranBlockRatio_const N q 1 hl
      exact h1 ▸ le_iSup₂ (f := fun k (_ : 1 ≤ k) ↦
        ENNReal.ofReal (moranBlockRatio (fun _ ↦ N) (fun _ ↦ q) k l)) 1 le_rfl
  exact (Filter.limsup_congr hev).trans (limsup_const _)

/-- On constant sequences $n_k = N$ and $c_k = q$, `moranLowerFormula` evaluates to
`ENNReal.ofReal (Real.log N / (-Real.log q))`. -/
theorem moranLowerFormula_const (N : ℕ) (q : ℝ) :
    moranLowerFormula (fun _ ↦ N) (fun _ ↦ q) =
      ENNReal.ofReal (Real.log N / (-Real.log q)) := by
  rw [moranLowerFormula_def]
  have hev : ∀ᶠ l : ℕ in Filter.atTop,
      (⨅ (k : ℕ) (_ : 1 ≤ k),
        ENNReal.ofReal (moranBlockRatio (fun _ ↦ N) (fun _ ↦ q) k l)) =
        ENNReal.ofReal (Real.log N / (-Real.log q)) := by
    refine eventually_atTop.mpr ⟨1, fun l hl ↦ le_antisymm ?_ ?_⟩
    · have h1 := moranBlockRatio_const N q 1 hl
      exact h1 ▸ iInf₂_le 1 le_rfl
    · refine le_iInf₂ fun k _ ↦ ?_
      rw [moranBlockRatio_const N q k hl]
  exact (Filter.liminf_congr hev).trans (liminf_const _)

end MoranFormulas

/-! ### Affine Rescaling Invariance and 1D Geometric Covering Lemmas -/

section RescalingAndCovering

private lemma toUnitMap_apply {n : ℕ → ℕ} {c : ℕ → ℝ} (F : HomogeneousMoranStructure n c)
    (x : ℝ) : F.toUnitMap x = (x - F.left0) / (F.right0 - F.left0) :=
  rfl

private lemma rescaleToUnit_left0 {n : ℕ → ℕ} {c : ℕ → ℝ} (F : HomogeneousMoranStructure n c) :
    F.rescaleToUnit.left0 = 0 :=
  rfl

private lemma rescaleToUnit_right0 {n : ℕ → ℕ} {c : ℕ → ℝ} (F : HomogeneousMoranStructure n c) :
    F.rescaleToUnit.right0 = 1 :=
  rfl

private lemma rescaleToUnit_baseLength {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) :
    F.rescaleToUnit.right0 - F.rescaleToUnit.left0 = 1 := by
  rw [rescaleToUnit_left0, rescaleToUnit_right0, sub_zero]

/-- The affine normalization map `F.toUnitMap` sending $[a, b]$ to $[0, 1]$ is globally
$(L, L^{-1})$-bi-Lipschitz with $L = b - a > 0$. -/
theorem HomogeneousMoranStructure.biLipschitzWith_toUnitMap {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) :
    BiLipschitzWith (Real.toNNReal (F.right0 - F.left0))
      (Real.toNNReal (F.right0 - F.left0))⁻¹ F.toUnitMap := by
  have hL_pos : 0 < F.right0 - F.left0 := F.baseLength_pos
  have hL_coe : ((Real.toNNReal (F.right0 - F.left0)) : ℝ) = F.right0 - F.left0 :=
    Real.coe_toNNReal _ hL_pos.le
  rw [biLipschitzWith_iff_dist]
  intro x y
  have hdist : dist (F.toUnitMap x) (F.toUnitMap y) = dist x y / (F.right0 - F.left0) := by
    rw [toUnitMap_apply, toUnitMap_apply, Real.dist_eq, Real.dist_eq, ← sub_div,
      sub_sub_sub_cancel_right, abs_div, abs_of_pos hL_pos]
  rw [hdist]
  refine ⟨?_, ?_⟩
  · rw [hL_coe, mul_div_cancel₀ (dist x y) hL_pos.ne']
  · rw [NNReal.coe_inv, hL_coe, inv_mul_eq_div]

/-- Affine normalization to $[0, 1]$ preserves the Assouad dimension of the homogeneous Moran
limit set. -/
theorem assouadDim_limitSet_rescaleToUnit {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) :
    Metric.assouadDim F.rescaleToUnit.limitSet = Metric.assouadDim F.limitSet := by
  rw [F.limitSet_rescaleToUnit]
  exact F.biLipschitzWith_toUnitMap.biLipschitzOnWith.assouadDim_image

/-- Affine normalization to $[0, 1]$ preserves the lower dimension of the homogeneous Moran limit
set. -/
theorem lowerDim_limitSet_rescaleToUnit {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) :
    Metric.lowerDim F.rescaleToUnit.limitSet = Metric.lowerDim F.limitSet := by
  rw [F.limitSet_rescaleToUnit]
  exact F.biLipschitzWith_toUnitMap.biLipschitzOnWith.lowerDim_image

private lemma card_word_take_eq {n : ℕ → ℕ} {p q : ℕ} (hpq : p ≤ q) (σ : Word n p) :
    (Finset.univ.filter fun τ : Word n q ↦ τ.take hpq = σ).card =
      ∏ i ∈ Finset.Ioc p q, n i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  exact card_word_with_prefix n p d σ

private lemma card_mul_length_le_of_interval_bounds {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) {m : ℕ} {d : ℕ} {S : Finset (Word n m)} {A B : ℝ}
    (hcard : S.card = d) (hne : S.Nonempty)
    (hAB : ∀ τ ∈ S, A ≤ F.left τ ∧ F.right τ ≤ B) :
    (d : ℝ) * (scaleProd c m * (F.right0 - F.left0)) ≤ B - A := by
  induction d generalizing S A with
  | zero =>
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ d ih =>
    obtain ⟨τ₀, hτ₀, hmin⟩ := Finset.exists_min_image S F.left hne
    have hcard' : (S.erase τ₀).card = d := by
      have h1 := Finset.card_erase_add_one hτ₀
      omega
    have hlen₀ := F.length_interval τ₀
    have hτ₀_AB := hAB τ₀ hτ₀
    rcases eq_or_ne d 0 with rfl | hd
    · push_cast
      linarith
    · have hne' : (S.erase τ₀).Nonempty := Finset.card_pos.mp (by omega)
      have hAB' : ∀ τ ∈ S.erase τ₀, F.right τ₀ ≤ F.left τ ∧ F.right τ ≤ B := fun τ hτ ↦ by
        have hmem : τ ∈ S := Finset.mem_of_mem_erase hτ
        have hne_τ : τ ≠ τ₀ := Finset.ne_of_mem_erase hτ
        rcases F.right_le_left_or_of_ne hne_τ with hle | hle
        · exfalso
          linarith [F.left_lt_right τ, hmin τ hmem]
        · exact ⟨hle, (hAB τ hmem).2⟩
      have hrec := ih hcard' hne' hAB'
      push_cast
      linarith

namespace HomogeneousMoranStructure

variable {n : ℕ → ℕ} {c : ℕ → ℝ} (F : HomogeneousMoranStructure n c)

/-- Every open ball $B(x, R)$ centered at $x \in E(\mathcal{F})$ contains an $m$-level basic
interval $I_\sigma$ whenever $\delta_m (b - a) < R$. -/
theorem exists_interval_subset_ball {x R : ℝ} (hx : x ∈ F.limitSet) {m : ℕ}
    (hm : scaleProd c m * (F.right0 - F.left0) < R) :
    ∃ σ : Word n m, x ∈ F.interval σ ∧ F.interval σ ⊆ Metric.ball x R := by
  obtain ⟨σ, hσ⟩ := F.mem_limitSet_iff.mp hx m
  refine ⟨σ, hσ, fun z hz ↦ ?_⟩
  rw [F.interval_def, mem_Icc] at hσ hz
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hlen := F.length_interval σ
  exact ⟨by linarith, by linarith⟩

/-- For every $x \in E(\mathcal{F})$ and $k \in \mathbb{N}$, the open ball of radius
$R = \delta_k (b - a)$ centered at $x$ contains at least one $(k + 1)$-level basic interval. -/
theorem exists_child_interval_subset_ball {x : ℝ} (hx : x ∈ F.limitSet) (k : ℕ) :
    ∃ σ : Word n (k + 1),
      x ∈ F.interval σ ∧
        F.interval σ ⊆ Metric.ball x (scaleProd c k * (F.right0 - F.left0)) := by
  refine F.exists_interval_subset_ball hx ?_
  rw [scaleProd_succ, mul_right_comm]
  exact mul_lt_of_lt_one_right (mul_pos (scaleProd_pos F.c_pos k) F.baseLength_pos)
    (F.c_lt_one (Nat.succ_pos k))

/-- Any closed ball $\overline{B}(x, r)$ of radius $r \le \delta_m (b - a)$ intersects at most $4$
basic intervals of level $m$. -/
theorem card_word_inter_closedBall_le_four {m : ℕ} {x r : ℝ}
    (hr : r ≤ scaleProd c m * (F.right0 - F.left0)) {S : Finset (Word n m)}
    (hS : ∀ τ ∈ S, (F.interval τ ∩ Metric.closedBall x r).Nonempty) :
    S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · let len : ℝ := scaleProd c m * (F.right0 - F.left0)
    have hlen_pos : 0 < len := mul_pos (scaleProd_pos F.c_pos m) F.baseLength_pos
    have hAB : ∀ τ ∈ S, x - r - len ≤ F.left τ ∧ F.right τ ≤ x + r + len := fun τ hτ ↦ by
      obtain ⟨z, hzI, hzB⟩ := hS τ hτ
      rw [F.interval_def, mem_Icc] at hzI
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hzB
      have hlen_τ : F.right τ - F.left τ = len := F.length_interval τ
      exact ⟨by linarith, by linarith⟩
    have hmul := card_mul_length_le_of_interval_bounds F rfl hne hAB
    have h4 : (S.card : ℝ) * len ≤ 4 * len := by dsimp [len] at hmul hr ⊢; linarith
    have hle4 : (S.card : ℝ) ≤ 4 := le_of_mul_le_mul_right h4 hlen_pos
    exact_mod_cast hle4

/-- Any open ball $B(x, r)$ of radius $r \le \delta_m (b - a)$ intersects at most $4$ basic
intervals of level $m$. -/
theorem card_word_inter_ball_le_four {m : ℕ} {x r : ℝ}
    (hr : r ≤ scaleProd c m * (F.right0 - F.left0)) {S : Finset (Word n m)}
    (hS : ∀ τ ∈ S, (F.interval τ ∩ Metric.ball x r).Nonempty) :
    S.card ≤ 4 :=
  F.card_word_inter_closedBall_le_four hr fun τ hτ ↦
    (hS τ hτ).mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)

/-- Lower bound on internal covering numbers of $E(\mathcal{F}) \cap B(x, R)$: whenever
$x \in E(\mathcal{F})$, $l \ge 1$, $\delta_{k+1}(b - a) < R$, and $r \le \delta_{k+l}(b - a)$,
$N_r(E(\mathcal{F}) \cap B(x, R)) \ge \frac{1}{4} \prod_{i=k+2}^{k+l} n_i$. -/
theorem coveringNumber_ball_ge_prod_div_four {x R : ℝ} {r : ℝ≥0} (hx : x ∈ F.limitSet)
    {k l : ℕ} (hl : 1 ≤ l) (hR : scaleProd c (k + 1) * (F.right0 - F.left0) < R)
    (hr : (r : ℝ) ≤ scaleProd c (k + l) * (F.right0 - F.left0)) :
    ENNReal.ofReal ((∏ i ∈ Finset.Ioc (k + 1) (k + l), (n i : ℝ)) / 4) ≤
      (Metric.coveringNumber r (F.limitSet ∩ Metric.ball x R) : ℝ≥0∞) := by
  classical
  let S : Set ℝ := F.limitSet ∩ Metric.ball x R
  by_cases htop : Metric.coveringNumber r S = ⊤
  · simp [S, htop]
  · let CF : Finset ℝ := (Metric.finite_minimalCover (ε := r) (A := S)).toFinset
    have hcov : Metric.IsCover r S (Metric.minimalCover r S) := Metric.isCover_minimalCover htop
    have henc : (CF.card : ℕ∞) = Metric.coveringNumber r S := by
      rw [← (Metric.finite_minimalCover (ε := r) (A := S)).encard_eq_coe_toFinset_card,
        Metric.encard_minimalCover htop]
    obtain ⟨σ, _, hσ_sub⟩ := F.exists_interval_subset_ball hx hR
    have hle : k + 1 ≤ k + l := by omega
    let W : Finset (Word n (k + l)) :=
      Finset.univ.filter fun τ : Word n (k + l) ↦ τ.take hle = σ
    have hW_sub : W ⊆ CF.biUnion fun y ↦ Finset.univ.filter fun τ : Word n (k + l) ↦
        (F.interval τ ∩ Metric.closedBall y r).Nonempty := by
      intro τ hτ
      have hτ_eq : τ.take hle = σ := (Finset.mem_filter.mp hτ).2
      obtain ⟨z, hzI, hzE⟩ := F.interval_inter_limitSet_nonempty τ
      have hzB : z ∈ Metric.ball x R :=
        hσ_sub (hτ_eq ▸ F.interval_subset_take hle τ hzI)
      rcases mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp hcov ⟨hzE, hzB⟩) with
        ⟨y, hyC, hzy⟩
      refine Finset.mem_biUnion.mpr ⟨y,
        (Metric.finite_minimalCover (ε := r) (A := S)).mem_toFinset.mpr hyC, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzI, hzy⟩⟩
    have hW_card : W.card ≤ 4 * CF.card := by
      calc W.card
        _ ≤ (CF.biUnion fun y ↦ Finset.univ.filter fun τ : Word n (k + l) ↦
              (F.interval τ ∩ Metric.closedBall y r).Nonempty).card := Finset.card_le_card hW_sub
        _ ≤ ∑ y ∈ CF, (Finset.univ.filter fun τ : Word n (k + l) ↦
              (F.interval τ ∩ Metric.closedBall y r).Nonempty).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ CF, 4 := Finset.sum_le_sum fun y _ ↦
              F.card_word_inter_closedBall_le_four hr (fun _ h ↦ (Finset.mem_filter.mp h).2)
        _ = 4 * CF.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [card_word_take_eq hle σ] at hW_card
    have hreal : (∏ i ∈ Finset.Ioc (k + 1) (k + l), (n i : ℝ)) / 4 ≤ (CF.card : ℝ) := by
      have hcast : ((∏ i ∈ Finset.Ioc (k + 1) (k + l), n i : ℕ) : ℝ) ≤ 4 * (CF.card : ℝ) := by
        exact_mod_cast hW_card
      rw [Nat.cast_prod] at hcast
      linarith
    calc ENNReal.ofReal ((∏ i ∈ Finset.Ioc (k + 1) (k + l), (n i : ℝ)) / 4)
      _ ≤ ENNReal.ofReal (CF.card : ℝ) := ENNReal.ofReal_le_ofReal hreal
      _ = (CF.card : ℝ≥0∞) := ENNReal.ofReal_natCast CF.card
      _ = ((CF.card : ℕ∞) : ℝ≥0∞) := by simp
      _ = (Metric.coveringNumber r S : ℝ≥0∞) := by rw [henc]

/-- Lower bound on internal covering numbers under uniform branching bound $n_i \le M$:
$N_r(E(\mathcal{F}) \cap B(x, R)) \ge \frac{1}{4M} \prod_{i=k+1}^{k+l} n_i$. -/
theorem coveringNumber_ball_ge_prod_div_four_mul {x R : ℝ} {r : ℝ≥0} (hx : x ∈ F.limitSet)
    {M k l : ℕ} (hM : ∀ i ≥ 1, n i ≤ M) (hl : 1 ≤ l)
    (hR : scaleProd c (k + 1) * (F.right0 - F.left0) < R)
    (hr : (r : ℝ) ≤ scaleProd c (k + l) * (F.right0 - F.left0)) :
    ENNReal.ofReal ((∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) / (4 * (M : ℝ))) ≤
      (Metric.coveringNumber r (F.limitSet ∩ Metric.ball x R) : ℝ≥0∞) := by
  have hM_pos : (0 : ℝ) < M := by
    have h2 : 2 ≤ M := (F.two_le_n 1 le_rfl).trans (hM 1 le_rfl)
    exact_mod_cast (by omega : 0 < M)
  have hsplit : Finset.Ioc k (k + l) = insert (k + 1) (Finset.Ioc (k + 1) (k + l)) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hprod : ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) ≤
      (M : ℝ) * ∏ i ∈ Finset.Ioc (k + 1) (k + l), (n i : ℝ) := by
    rw [hsplit, Finset.prod_insert (by simp)]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    exact_mod_cast hM (k + 1) (Nat.succ_pos k)
  have hdiv : (∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) / (4 * (M : ℝ)) ≤
      (∏ i ∈ Finset.Ioc (k + 1) (k + l), (n i : ℝ)) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (ENNReal.ofReal_le_ofReal hdiv).trans (F.coveringNumber_ball_ge_prod_div_four hx hl hR hr)

/-- Upper bound on internal covering numbers of $E(\mathcal{F}) \cap B(x, R)$: whenever $j \le m$,
$R \le \delta_j (b - a)$, and $\delta_m (b - a) \le r$,
$N_r(E(\mathcal{F}) \cap B(x, R)) \le 4 \prod_{i=j+1}^m n_i$. -/
theorem coveringNumber_ball_le_four_mul_prod {j m : ℕ} (hjm : j ≤ m) (x : ℝ) {R : ℝ} {r : ℝ≥0}
    (hR : R ≤ scaleProd c j * (F.right0 - F.left0))
    (hr : scaleProd c m * (F.right0 - F.left0) ≤ (r : ℝ)) :
    Metric.coveringNumber r (F.limitSet ∩ Metric.ball x R) ≤
      ((4 * ∏ i ∈ Finset.Ioc j m, n i : ℕ) : ℕ∞) := by
  classical
  let S : Set ℝ := F.limitSet ∩ Metric.ball x R
  let T : Finset (Word n m) := Finset.univ.filter fun τ : Word n m ↦ (F.interval τ ∩ S).Nonempty
  let U : Finset (Word n j) :=
    Finset.univ.filter fun σ : Word n j ↦ (F.interval σ ∩ Metric.ball x R).Nonempty
  have hU_card : U.card ≤ 4 :=
    F.card_word_inter_ball_le_four hR fun _ h ↦ (Finset.mem_filter.mp h).2
  have hT_sub : T ⊆ U.biUnion fun σ ↦ Finset.univ.filter fun τ : Word n m ↦ τ.take hjm = σ := by
    intro τ hτ
    obtain ⟨z, hzI, _, hzB⟩ := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_biUnion.mpr ⟨τ.take hjm, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, F.interval_subset_take hjm τ hzI, hzB⟩⟩
  have hT_card : T.card ≤ 4 * ∏ i ∈ Finset.Ioc j m, n i := by
    calc T.card
      _ ≤ (U.biUnion fun σ ↦ Finset.univ.filter fun τ : Word n m ↦ τ.take hjm = σ).card :=
          Finset.card_le_card hT_sub
      _ ≤ ∑ σ ∈ U, (Finset.univ.filter fun τ : Word n m ↦ τ.take hjm = σ).card :=
          Finset.card_biUnion_le
      _ = ∑ _σ ∈ U, ∏ i ∈ Finset.Ioc j m, n i :=
          Finset.sum_congr rfl fun σ _ ↦ card_word_take_eq hjm σ
      _ = U.card * ∏ i ∈ Finset.Ioc j m, n i := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * ∏ i ∈ Finset.Ioc j m, n i := Nat.mul_le_mul_right _ hU_card
  let pick : {τ // τ ∈ T} → ℝ := fun τ ↦ ((Finset.mem_filter.mp τ.2).2).some
  have hpick : ∀ τ : {τ // τ ∈ T}, pick τ ∈ F.interval τ.1 ∩ S :=
    fun τ ↦ ((Finset.mem_filter.mp τ.2).2).some_mem
  let CF : Finset ℝ := T.attach.image pick
  have hCS : (CF : Set ℝ) ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨τ, _, rfl⟩
    exact (hpick τ).2
  have hcov : Metric.IsCover r S (CF : Set ℝ) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro z hz
    obtain ⟨τ, hzI⟩ := F.mem_limitSet_iff.mp hz.1 m
    have hτT : τ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzI, hz⟩⟩
    let τ' : {w // w ∈ T} := ⟨τ, hτT⟩
    refine mem_iUnion₂.mpr ⟨pick τ',
      Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_attach T τ')), ?_⟩
    have hyI : pick τ' ∈ F.interval τ := (hpick τ').1
    rw [F.interval_def, mem_Icc] at hzI hyI
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hlen := F.length_interval τ
    exact ⟨by linarith, by linarith⟩
  have hCF_card : CF.card ≤ 4 * ∏ i ∈ Finset.Ioc j m, n i :=
    (Finset.card_image_le.trans_eq (Finset.card_attach)).trans hT_card
  exact (hcov.coveringNumber_le_encard hCS).trans
    ((Set.encard_coe_eq_coe_finsetCard CF).trans_le (Nat.cast_le.mpr hCF_card))

end HomogeneousMoranStructure

end RescalingAndCovering

/-! ### Assouad Dimension Formula and Lower-Dimension Upper Bound -/

section MainTheorems

private lemma bddAbove_image_Ici_one_iff {n : ℕ → ℕ} :
    BddAbove (n '' Ici 1) ↔ ∃ M : ℕ, ∀ k ≥ 1, n k ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun k hk ↦ hM ⟨k, mem_Ici.mpr hk, rfl⟩⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨k, hk, rfl⟩; exact hM k (mem_Ici.mp hk)⟩

private lemma exists_scaleProd_lt_and_le {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) (m₀ : ℕ) {u : ℝ} (hu0 : 0 < u)
    (hu_lt : u < scaleProd c m₀) :
    ∃ j : ℕ, m₀ < j ∧ scaleProd c j < u ∧ u ≤ scaleProd c (j - 1) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (F.tendsto_scaleProd_zero.eventually (gt_mem_nhds hu0))
  have hne : ∃ j : ℕ, m₀ < j ∧ scaleProd c j < u :=
    ⟨max N (m₀ + 1), by omega, hN _ (le_max_left _ _)⟩
  let j : ℕ := Nat.find hne
  obtain ⟨hm₀j, hj_lt⟩ := Nat.find_spec hne
  refine ⟨j, hm₀j, hj_lt, ?_⟩
  rcases eq_or_lt_of_le (by omega : m₀ ≤ j - 1) with heq | hlt
  · rw [← heq]
    exact hu_lt.le
  · have hmin := Nat.find_min hne (by omega : j - 1 < j)
    push Not at hmin
    exact hmin hlt

private lemma tendsto_add_const_div_mul_log_two (s C : ℝ) :
    Tendsto (fun l : ℕ ↦ ENNReal.ofReal (s + C / ((l : ℝ) * Real.log 2))) atTop
      (𝓝 (ENNReal.ofReal s)) := by
  have hdiv : Tendsto (fun l : ℕ ↦ C / ((l : ℝ) * Real.log 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun l : ℕ ↦ ((l : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have heq : (fun l : ℕ ↦ C / ((l : ℝ) * Real.log 2)) =
        fun l : ℕ ↦ (C / Real.log 2) * (l : ℝ)⁻¹ := by
      ext l; ring
    rw [heq, ← mul_zero (C / Real.log 2)]
    exact hinv.const_mul _
  have hadd : Tendsto (fun l : ℕ ↦ s + C / ((l : ℝ) * Real.log 2)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add hdiv
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd

private lemma prod_Ioc_split {α : Type*} [CommMonoid α] (f : ℕ → α) {a b d : ℕ}
    (hab : a ≤ b) (hbd : b ≤ d) :
    (∏ i ∈ Finset.Ioc a b, f i) * (∏ i ∈ Finset.Ioc b d, f i) = ∏ i ∈ Finset.Ioc a d, f i := by
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b d = Finset.Ioc a d := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b d) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ioc] at hx1 hx2
    omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma scaleProd_div_eq_inv_prod_Ioc {c : ℕ → ℝ} (hc : ∀ i ≥ 1, 0 < c i) (k l : ℕ) :
    scaleProd c k / scaleProd c (k + l) = (∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹ := by
  rw [scaleProd_add c k l]
  have hk_ne : scaleProd c k ≠ 0 := (scaleProd_pos hc k).ne'
  have hp_ne : (∏ i ∈ Finset.Ioc k (k + l), c i) ≠ 0 := (prod_c_pos hc k (k + l)).ne'
  field_simp [hk_ne, hp_ne]

private lemma moranAssouadFormula_le_of_prod_le {n : ℕ → ℕ} {c : ℕ → ℝ}
    (G : HomogeneousMoranStructure n c) {s : ℝ≥0} {C₁ : ℝ} {L : ℕ} (hC₁ : 1 ≤ C₁) (hL : 1 ≤ L)
    (hall : ∀ {k l : ℕ}, 1 ≤ k → L ≤ l →
      ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) ≤
        C₁ * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ)) :
    moranAssouadFormula n c ≤ (s : ℝ≥0∞) := by
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hev : ∀ᶠ l : ℕ in atTop,
      (⨆ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l)) ≤
        ENNReal.ofReal ((s : ℝ) + Real.log C₁ / ((l : ℝ) * Real.log 2)) := by
    refine eventually_atTop.mpr ⟨L, fun l hl ↦ iSup₂_le fun k hk ↦ ?_⟩
    have hl1 : 1 ≤ l := hL.trans hl
    have hpc := prod_c_pos G.c_pos k (k + l)
    have hpn := prod_n_pos G.two_le_n k l
    have hden := neg_log_prod_c_pos G.two_le_n G.c_pos G.n_mul_c_lt_one k hl1
    have hrpow_pos : 0 < ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
      Real.rpow_pos_of_pos (inv_pos.mpr hpc) _
    have hlog := Real.log_le_log hpn (hall hk hl)
    rw [Real.log_mul hC₁_pos.ne' hrpow_pos.ne', Real.log_rpow (inv_pos.mpr hpc), Real.log_inv,
      mul_comm (s : ℝ)] at hlog
    have hdiv1 : moranBlockRatio n c k l ≤ (s : ℝ) + Real.log C₁ /
        (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) := by
      rw [moranBlockRatio_def, div_le_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
      linarith
    have hdiv2 : Real.log C₁ / (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) ≤
        Real.log C₁ / ((l : ℝ) * Real.log 2) :=
      div_le_div_of_nonneg_left (Real.log_nonneg hC₁)
        (mul_pos (by exact_mod_cast hl1) (Real.log_pos one_lt_two))
        (mul_log_two_le_neg_log_prod_c G.two_le_n G.c_pos G.n_mul_c_lt_one k l)
    exact ENNReal.ofReal_le_ofReal (hdiv1.trans (add_le_add_right hdiv2 (s : ℝ)))
  have htend := tendsto_add_const_div_mul_log_two (s : ℝ) (Real.log C₁)
  rw [ENNReal.ofReal_coe_nnreal] at htend
  exact (Filter.limsup_le_limsup hev).trans_eq htend.limsup_eq

private lemma le_moranLowerFormula_of_prod_ge {n : ℕ → ℕ} {c : ℕ → ℝ}
    (G : HomogeneousMoranStructure n c) {s : ℝ≥0} {K : ℝ} {L : ℕ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    (hL : 1 ≤ L)
    (hall : ∀ {k l : ℕ}, 1 ≤ k → L ≤ l →
      K * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) ≤
        ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) :
    (s : ℝ≥0∞) ≤ moranLowerFormula n c := by
  have hev : ∀ᶠ l : ℕ in atTop,
      ENNReal.ofReal ((s : ℝ) + Real.log K / ((l : ℝ) * Real.log 2)) ≤
        ⨅ (k : ℕ) (_ : 1 ≤ k), ENNReal.ofReal (moranBlockRatio n c k l) := by
    refine eventually_atTop.mpr ⟨L, fun l hl ↦ le_iInf₂ fun k hk ↦ ?_⟩
    have hl1 : 1 ≤ l := hL.trans hl
    have hpc := prod_c_pos G.c_pos k (k + l)
    have hden := neg_log_prod_c_pos G.two_le_n G.c_pos G.n_mul_c_lt_one k hl1
    have hrpow_pos : 0 < ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
      Real.rpow_pos_of_pos (inv_pos.mpr hpc) _
    have hlog := Real.log_le_log (mul_pos hK0 hrpow_pos) (hall hk hl)
    rw [Real.log_mul hK0.ne' hrpow_pos.ne', Real.log_rpow (inv_pos.mpr hpc), Real.log_inv,
      mul_comm (s : ℝ)] at hlog
    have hdiv1 : (s : ℝ) + Real.log K / (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) ≤
        moranBlockRatio n c k l := by
      rw [moranBlockRatio_def, le_div_iff₀ hden, add_mul, div_mul_cancel₀ _ hden.ne']
      linarith
    have hdiv2 : Real.log K / ((l : ℝ) * Real.log 2) ≤
        Real.log K / (-Real.log (∏ i ∈ Finset.Ioc k (k + l), c i)) := by
      have hneg := div_le_div_of_nonneg_left (neg_nonneg.mpr (Real.log_nonpos hK0.le hK1))
        (mul_pos (by exact_mod_cast hl1) (Real.log_pos one_lt_two))
        (mul_log_two_le_neg_log_prod_c G.two_le_n G.c_pos G.n_mul_c_lt_one k l)
      rwa [neg_div, neg_div, neg_le_neg_iff] at hneg
    exact ENNReal.ofReal_le_ofReal ((add_le_add_right hdiv2 (s : ℝ)).trans hdiv1)
  have htend := tendsto_add_const_div_mul_log_two (s : ℝ) (Real.log K)
  rw [ENNReal.ofReal_coe_nnreal] at htend
  exact htend.liminf_eq.symm.trans_le (Filter.liminf_le_liminf hev)

private lemma unitMoran_assouadDim_ge {n : ℕ → ℕ} {c : ℕ → ℝ}
    (G : HomogeneousMoranStructure n c) (hG : G.right0 - G.left0 = 1)
    {M : ℕ} (hM : ∀ i ≥ 1, n i ≤ M) :
    moranAssouadFormula n c ≤ Metric.assouadDim G.limitSet := by
  let E : Set ℝ := G.limitSet
  rw [assouadDim_eq_iInf_diamCutoff_of_isCompact G.isCompact_limitSet]
  refine le_iInf₂ fun s ⟨b, C, hb, _, hcov⟩ ↦ ?_
  have hM_ge2 : 2 ≤ M := (G.two_le_n 1 le_rfl).trans (hM 1 le_rfl)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (G.tendsto_scaleProd_zero.eventually
    (gt_mem_nhds (lt_min G.diam_limitSet_pos (NNReal.coe_pos.mpr hb))))
  let K₀ : ℕ := max K₁ 1
  have hK₀_lt : scaleProd c K₀ < min (Metric.diam E) (b : ℝ) := hK₁ K₀ (le_max_left _ _)
  obtain ⟨x₀, hx₀⟩ := G.limitSet_nonempty
  have htail : ∀ {k l : ℕ}, K₀ ≤ k → 1 ≤ l →
      ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) ≤
        (4 * (M : ℝ) * (C : ℝ)) * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) := by
    intro k l hk hl
    let R : ℝ≥0 := Real.toNNReal (scaleProd c k)
    let r : ℝ≥0 := Real.toNNReal (scaleProd c (k + l))
    have hR_coe : (R : ℝ) = scaleProd c k := Real.coe_toNNReal _ (scaleProd_pos G.c_pos k).le
    have hr_coe : (r : ℝ) = scaleProd c (k + l) :=
      Real.coe_toNNReal _ (scaleProd_pos G.c_pos (k + l)).le
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr (scaleProd_pos G.c_pos (k + l))
    have hrR : r < R := by
      rw [← NNReal.coe_lt_coe, hR_coe, hr_coe]
      exact scaleProd_strictAnti G.c_pos (fun i hi ↦ G.c_lt_one hi) (by omega : k < k + l)
    have hR_lt_min : (R : ℝ) < min (Metric.diam E) (b : ℝ) := by
      rw [hR_coe]
      exact (scaleProd_antitone G.c_pos (fun i hi ↦ (G.c_lt_one hi).le) hk).trans_lt hK₀_lt
    have hr_lt_b : r < b := NNReal.coe_lt_coe.mp
      ((NNReal.coe_lt_coe.mpr hrR).trans (hR_lt_min.trans_le (min_le_right _ _)))
    have hupper := hcov hx₀ hr_pos hr_lt_b hrR (hR_lt_min.trans_le (min_le_left _ _))
    have hR_child : scaleProd c (k + 1) * (G.right0 - G.left0) < (R : ℝ) := by
      rw [hG, mul_one, hR_coe, scaleProd_succ]
      exact mul_lt_of_lt_one_right (scaleProd_pos G.c_pos k) (G.c_lt_one (Nat.succ_pos k))
    have hcomb := (G.coveringNumber_ball_ge_prod_div_four_mul hx₀ hM hl hR_child
      (by rw [hG, mul_one, hr_coe])).trans hupper
    have hcoe : (↑(C * (R / r) ^ (s : ℝ)) : ℝ≥0∞) =
        ENNReal.ofReal ((C : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
    rw [hcoe] at hcomb
    have hRr_pos : 0 < (R : ℝ) / (r : ℝ) :=
      div_pos (NNReal.coe_pos.mpr (hr_pos.trans hrR)) (NNReal.coe_pos.mpr hr_pos)
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg C.coe_nonneg (Real.rpow_nonneg hRr_pos.le _))).mp hcomb
    rw [hR_coe, hr_coe, scaleProd_div_eq_inv_prod_Ioc G.c_pos k l] at hreal
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hreal]
  let C₁ : ℝ := max ((M : ℝ) ^ K₀ * (4 * (M : ℝ) * (C : ℝ))) 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  refine moranAssouadFormula_le_of_prod_le (C₁ := C₁) G hC₁_ge1 (Nat.succ_pos K₀)
    fun {k l} hk hl ↦ ?_
  have hpc_kl := prod_c_pos G.c_pos k (k + l)
  have hrpow_nn : 0 ≤ ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
    Real.rpow_nonneg (inv_nonneg.mpr hpc_kl.le) _
  by_cases hkK : K₀ ≤ k
  · have hC_le : 4 * (M : ℝ) * (C : ℝ) ≤ C₁ :=
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM_ge1))).trans (le_max_left _ _)
    exact (htail (l := l) hkK (by omega)).trans (mul_le_mul_of_nonneg_right hC_le hrpow_nn)
  · push Not at hkK
    have hkl_eq : K₀ + (k + l - K₀) = k + l := by omega
    have hpref_n : ∏ i ∈ Finset.Ioc k K₀, (n i : ℝ) ≤ (M : ℝ) ^ K₀ := by
      calc ∏ i ∈ Finset.Ioc k K₀, (n i : ℝ)
        _ ≤ ∏ _i ∈ Finset.Ioc k K₀, (M : ℝ) := Finset.prod_le_prod₀
            (fun _ _ ↦ Nat.cast_nonneg _)
            (fun i hi ↦ by exact_mod_cast hM i (by simp only [Finset.mem_Ioc] at hi; omega))
        _ = (M : ℝ) ^ (K₀ - k) := by simp
        _ ≤ (M : ℝ) ^ K₀ := pow_le_pow_right₀ hM_ge1 (Nat.sub_le K₀ k)
    have htail' : ∏ i ∈ Finset.Ioc K₀ (k + l), (n i : ℝ) ≤
        (4 * (M : ℝ) * (C : ℝ)) * ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) := by
      rw [← hkl_eq]
      exact htail (l := k + l - K₀) le_rfl (by omega)
    have hpc_K₀ := prod_c_pos G.c_pos K₀ (k + l)
    have hpref_c_le1 : ∏ i ∈ Finset.Ioc k K₀, c i ≤ 1 := Finset.prod_le_one₀
      (fun i hi ↦ (G.c_pos i (by simp only [Finset.mem_Ioc] at hi; omega)).le)
      (fun i hi ↦ (G.c_lt_one (by simp only [Finset.mem_Ioc] at hi; omega)).le)
    have hpc_le : ∏ i ∈ Finset.Ioc k (k + l), c i ≤ ∏ i ∈ Finset.Ioc K₀ (k + l), c i := by
      rw [← prod_Ioc_split c hkK.le (by omega : K₀ ≤ k + l)]
      exact mul_le_of_le_one_left hpc_K₀.le hpref_c_le1
    have hrpow_K₀_nn : 0 ≤ ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) :=
      Real.rpow_nonneg (inv_nonneg.mpr hpc_K₀.le) _
    have hrpow_le : ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) ≤
        ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hpc_K₀.le) (inv_anti₀ hpc_kl hpc_le) s.coe_nonneg
    calc ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)
      _ = (∏ i ∈ Finset.Ioc k K₀, (n i : ℝ)) * (∏ i ∈ Finset.Ioc K₀ (k + l), (n i : ℝ)) :=
          (prod_Ioc_split (fun i ↦ (n i : ℝ)) hkK.le (by omega)).symm
      _ ≤ (M : ℝ) ^ K₀ *
            ((4 * (M : ℝ) * (C : ℝ)) * ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ)) :=
          mul_le_mul hpref_n htail' (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (pow_nonneg hM_pos.le K₀)
      _ = ((M : ℝ) ^ K₀ * (4 * (M : ℝ) * (C : ℝ))) *
            ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ C₁ * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
          mul_le_mul (le_max_left _ _) hrpow_le hrpow_K₀_nn (zero_lt_one.trans_le hC₁_ge1).le

private lemma unitMoran_assouadDim_le {n : ℕ → ℕ} {c : ℕ → ℝ}
    (G : HomogeneousMoranStructure n c) (hG : G.right0 - G.left0 = 1)
    {M : ℕ} (hM : ∀ i ≥ 1, n i ≤ M) :
    Metric.assouadDim G.limitSet ≤ moranAssouadFormula n c := by
  let E : Set ℝ := G.limitSet
  have hform_ne_top : moranAssouadFormula n c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (moranAssouadFormula_le_one G.two_le_n G.c_pos G.n_mul_c_lt_one)
  suffices hlt : ∀ s : ℝ≥0, moranAssouadFormula n c < (s : ℝ≥0∞) → Metric.assouadDim E ≤ s by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let s₀ : ℝ≥0 := (moranAssouadFormula n c).toNNReal
    have hs₀ : (s₀ : ℝ≥0∞) = moranAssouadFormula n c := ENNReal.coe_toNNReal hform_ne_top
    refine (hlt (s₀ + ε) ?_).trans_eq (by rw [ENNReal.coe_add, hs₀])
    rw [ENNReal.coe_add, hs₀]
    exact ENNReal.lt_add_right hform_ne_top (ENNReal.coe_ne_zero.mpr hε.ne')
  intro s hs
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hs)
  let L₂ : ℕ := max L₀ 1
  have hblock : ∀ {k l : ℕ}, 1 ≤ k → L₂ ≤ l →
      ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) ≤
        ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) := by
    intro k l hk hl
    have hk_lt : ENNReal.ofReal (moranBlockRatio n c k l) < (s : ℝ≥0∞) :=
      (le_iSup₂ (f := fun m (_ : 1 ≤ m) ↦ ENNReal.ofReal (moranBlockRatio n c m l)) k hk).trans_lt
        (hL₀ l ((le_max_left L₀ 1).trans hl))
    rw [← ENNReal.ofReal_coe_nnreal] at hk_lt
    have hrat_le : moranBlockRatio n c k l ≤ (s : ℝ) :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (moranBlockRatio_nonneg G.two_le_n G.c_pos G.n_mul_c_lt_one k l)).mp hk_lt).le
    have hden := neg_log_prod_c_pos G.two_le_n G.c_pos G.n_mul_c_lt_one k
      ((le_max_right L₀ 1).trans hl)
    have hpc := prod_c_pos G.c_pos k (k + l)
    have hlog_le : Real.log (∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ)) ≤
        Real.log (((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ)) := by
      rw [Real.log_rpow (inv_pos.mpr hpc), Real.log_inv, mul_neg]
      linarith [(div_le_iff₀ hden).mp hrat_le]
    exact (Real.log_le_log_iff (prod_n_pos G.two_le_n k l)
      (Real.rpow_pos_of_pos (inv_pos.mpr hpc) _)).mp hlog_le
  let b : ℝ≥0 := Real.toNNReal (scaleProd c 1)
  have hb_coe : (b : ℝ) = scaleProd c 1 := Real.coe_toNNReal _ (scaleProd_pos G.c_pos 1).le
  rw [G.isCompact_limitSet.totallyBounded.assouadDim_eq_iInf_scaleCutoff
    (Real.toNNReal_pos.mpr (scaleProd_pos G.c_pos 1))]
  have hM_ge1 : 1 ≤ M := (by omega : 1 ≤ 2).trans ((G.two_le_n 1 le_rfl).trans (hM 1 le_rfl))
  let C : ℝ≥0 := 4 * (M : ℝ≥0) ^ (L₂ + 2)
  refine iInf₂_le s ⟨C, fun x hx r R hr hrR hRb ↦ ?_⟩
  have hR_pos : (0 : ℝ) < R := NNReal.coe_pos.mpr (hr.trans hrR)
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  obtain ⟨k, hk2, hk_lt, hk_le⟩ := exists_scaleProd_lt_and_le G 1 hR_pos
    (hb_coe ▸ NNReal.coe_lt_coe.mpr hRb)
  have hk1 : 1 ≤ k := by omega
  by_cases hr_small : (r : ℝ) < scaleProd c (k + L₂)
  · obtain ⟨q, hq_gt, hq_lt, hq_le⟩ := exists_scaleProd_lt_and_le G (k + L₂) hr_pos hr_small
    let l : ℕ := q - 1 - k
    have hl_ge : L₂ ≤ l := by omega
    rw [show q - 1 = k + l by omega] at hq_le
    rw [show q = k + l + 1 by omega] at hq_lt
    have hcov_nat := G.coveringNumber_ball_le_four_mul_prod (by omega : k - 1 ≤ k + l + 1) x
      (by simpa [hG] using hk_le) (by simpa [hG] using hq_lt.le)
    have hsplit1 : Finset.Ioc (k - 1) (k + l + 1) =
        insert k (insert (k + l + 1) (Finset.Ioc k (k + l))) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hprod_le : (4 * ∏ i ∈ Finset.Ioc (k - 1) (k + l + 1), n i : ℕ) ≤
        4 * M ^ 2 * ∏ i ∈ Finset.Ioc k (k + l), n i := by
      rw [hsplit1, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
      calc 4 * (n k * (n (k + l + 1) * ∏ i ∈ Finset.Ioc k (k + l), n i))
        _ = 4 * (n k * n (k + l + 1)) * ∏ i ∈ Finset.Ioc k (k + l), n i := by ring
        _ ≤ 4 * (M * M) * ∏ i ∈ Finset.Ioc k (k + l), n i := Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (hM k hk1) (hM (k + l + 1) (by omega))))
        _ = 4 * M ^ 2 * ∏ i ∈ Finset.Ioc k (k + l), n i := by ring
    have hM2_le : ((4 * M ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) := by
      dsimp [C]; push_cast
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hM_ge1) (by omega : 2 ≤ L₂ + 2)) (by norm_num)
    have hinv_le_Rr : (∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹ ≤ (R : ℝ) / (r : ℝ) := by
      rw [← scaleProd_div_eq_inv_prod_Ioc G.c_pos k l]
      exact div_le_div₀ hR_pos.le hk_lt.le hr_pos hq_le
    have hreal_bound : ((4 * ∏ i ∈ Finset.Ioc (k - 1) (k + l + 1), n i : ℕ) : ℝ) ≤
        (C : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ) := by
      calc ((4 * ∏ i ∈ Finset.Ioc (k - 1) (k + l + 1), n i : ℕ) : ℝ)
        _ ≤ ((4 * M ^ 2 * ∏ i ∈ Finset.Ioc k (k + l), n i : ℕ) : ℝ) := by exact_mod_cast hprod_le
        _ = ((4 * M ^ 2 : ℕ) : ℝ) * ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) := by push_cast; ring
        _ ≤ (C : ℝ) * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
            mul_le_mul hM2_le (hblock hk1 hl_ge)
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) C.coe_nonneg
        _ ≤ (C : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (inv_nonneg.mpr (prod_c_pos G.c_pos k (k + l)).le)
              hinv_le_Rr s.coe_nonneg) C.coe_nonneg
    refine (ENat.toENNReal_mono hcov_nat).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using hreal_bound
  · push Not at hr_small
    have hr_ge_next : scaleProd c (k + L₂ + 1) ≤ (r : ℝ) :=
      (scaleProd_antitone G.c_pos (fun i hi ↦ (G.c_lt_one hi).le)
        (Nat.le_succ (k + L₂))).trans hr_small
    have hcov_nat := G.coveringNumber_ball_le_four_mul_prod (by omega : k - 1 ≤ k + L₂ + 1) x
      (by simpa [hG] using hk_le) (by simpa [hG] using hr_ge_next)
    have hprod_le : (4 * ∏ i ∈ Finset.Ioc (k - 1) (k + L₂ + 1), n i : ℕ) ≤ 4 * M ^ (L₂ + 2) := by
      refine Nat.mul_le_mul_left 4 ?_
      calc ∏ i ∈ Finset.Ioc (k - 1) (k + L₂ + 1), n i
        _ ≤ ∏ _i ∈ Finset.Ioc (k - 1) (k + L₂ + 1), M := Finset.prod_le_prod fun i hi ↦
            hM i (by simp only [Finset.mem_Ioc] at hi; omega)
        _ = M ^ (L₂ + 2) := by rw [Finset.prod_const, show (Finset.Ioc (k - 1)
            (k + L₂ + 1)).card = L₂ + 2 by simp; omega]
    have hnn : ((4 * ∏ i ∈ Finset.Ioc (k - 1) (k + L₂ + 1), n i : ℕ) : ℝ≥0) ≤
        C * (R / r) ^ (s : ℝ) := by
      calc ((4 * ∏ i ∈ Finset.Ioc (k - 1) (k + L₂ + 1), n i : ℕ) : ℝ≥0)
        _ ≤ ((4 * M ^ (L₂ + 2) : ℕ) : ℝ≥0) := Nat.cast_le.mpr hprod_le
        _ = C * 1 := by dsimp [C]; push_cast; ring
        _ ≤ C * (R / r) ^ (s : ℝ) := mul_le_mul_of_nonneg_left
            (NNReal.one_le_rpow ((one_le_div hr).mpr hrR.le) s.coe_nonneg) zero_le
    refine (ENat.toENNReal_mono hcov_nat).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
    exact hnn

/-- Every homogeneous Moran limit set in $\mathbb{R}$ has Assouad dimension at most $1$. -/
theorem HomogeneousMoranStructure.assouadDim_limitSet_le_one {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) :
    Metric.assouadDim F.limitSet ≤ 1 :=
  Metric.assouadDim_univ_real ▸ Metric.assouadDim_mono (subset_univ F.limitSet)

/-- Every homogeneous Moran set $E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ satisfies
$\dim_{\mathrm{A}}(E) \le 1$. -/
theorem assouadDim_le_one_of_isHomogeneousMoranSet {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    (hE : IsHomogeneousMoranSet I n c E) :
    Metric.assouadDim E ≤ 1 := by
  obtain ⟨F, -, rfl⟩ := hE
  exact F.assouadDim_limitSet_le_one

/-- Exact Assouad dimension formula on homogeneous Moran structures with bounded branching
$\sup_{k \ge 1} n_k < \infty$. -/
theorem HomogeneousMoranStructure.assouadDim_limitSet {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) (hbdd : BddAbove (n '' Ici 1)) :
    Metric.assouadDim F.limitSet = moranAssouadFormula n c := by
  obtain ⟨M, hM⟩ := bddAbove_image_Ici_one_iff.mp hbdd
  rw [← assouadDim_limitSet_rescaleToUnit F]
  exact le_antisymm
    (unitMoran_assouadDim_le F.rescaleToUnit (rescaleToUnit_baseLength F) hM)
    (unitMoran_assouadDim_ge F.rescaleToUnit (rescaleToUnit_baseLength F) hM)

/-- Exact Assouad dimension formula for any homogeneous Moran set
$E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ satisfying $\sup_{k \ge 1} n_k < \infty$:
$\dim_{\mathrm{A}}(E) = \limsup_{l \to \infty} \sup_{k \ge 1}
\frac{\log(n_{k+1}\cdots n_{k+l})}{-\log(c_{k+1}\cdots c_{k+l})}$. -/
theorem assouadDim_eq_of_isHomogeneousMoranSet {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    (hE : IsHomogeneousMoranSet I n c E) (hbdd : BddAbove (n '' Ici 1)) :
    Metric.assouadDim E = moranAssouadFormula n c := by
  obtain ⟨F, -, rfl⟩ := hE
  exact F.assouadDim_limitSet hbdd

/-- Exact Assouad dimension formula for any homogeneous Moran set
$E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ whose contraction ratios are bounded away from zero
($0 < c_* \le c_k$ for all $k \ge 1$). -/
theorem assouadDim_eq_of_isHomogeneousMoranSet_of_inf_c_pos {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    {cStar : ℝ} (hE : IsHomogeneousMoranSet I n c E) (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) :
    Metric.assouadDim E = moranAssouadFormula n c := by
  obtain ⟨F, -, rfl⟩ := hE
  exact F.assouadDim_limitSet
    (bddAbove_image_Ici_one_iff.mpr (F.bddAbove_n_of_inf_c_pos hcStar hc))

private lemma unitMoran_lowerDim_le {n : ℕ → ℕ} {c : ℕ → ℝ}
    (G : HomogeneousMoranStructure n c) (hG : G.right0 - G.left0 = 1)
    {M : ℕ} (hM : ∀ i ≥ 1, n i ≤ M) :
    Metric.lowerDim G.limitSet ≤ moranLowerFormula n c := by
  let E : Set ℝ := G.limitSet
  rw [lowerDim_eq_iSup_diamCutoff_of_diam_pos G.diam_limitSet_pos]
  refine iSup₂_le fun s ⟨b, C₃, hb, hC₃, hcov⟩ ↦ ?_
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast (by omega : 0 < 2).trans_le ((G.two_le_n 1 le_rfl).trans (hM 1 le_rfl))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (G.tendsto_scaleProd_zero.eventually
    (gt_mem_nhds (lt_min G.diam_limitSet_pos (NNReal.coe_pos.mpr hb))))
  let K₀ : ℕ := max K₁ 1
  have hK₀_lt : scaleProd c K₀ < min (Metric.diam E) (b : ℝ) := hK₁ K₀ (le_max_left _ _)
  obtain ⟨x₀, hx₀⟩ := G.limitSet_nonempty
  have htail : ∀ {k l : ℕ}, K₀ ≤ k → 1 ≤ l →
      (C₃ : ℝ) * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) ≤
        (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) := by
    intro k l hk hl
    let R : ℝ≥0 := Real.toNNReal (scaleProd c k)
    let r : ℝ≥0 := Real.toNNReal (scaleProd c (k + l))
    have hR_coe : (R : ℝ) = scaleProd c k := Real.coe_toNNReal _ (scaleProd_pos G.c_pos k).le
    have hr_coe : (r : ℝ) = scaleProd c (k + l) :=
      Real.coe_toNNReal _ (scaleProd_pos G.c_pos (k + l)).le
    have hr_pos : 0 < r := Real.toNNReal_pos.mpr (scaleProd_pos G.c_pos (k + l))
    have hrR : r < R := by
      rw [← NNReal.coe_lt_coe, hR_coe, hr_coe]
      exact scaleProd_strictAnti G.c_pos (fun i hi ↦ G.c_lt_one hi) (by omega : k < k + l)
    have hR_lt_min : (R : ℝ) < min (Metric.diam E) (b : ℝ) := by
      rw [hR_coe]
      exact (scaleProd_antitone G.c_pos (fun i hi ↦ (G.c_lt_one hi).le) hk).trans_lt hK₀_lt
    have hr_lt_b : r < b := NNReal.coe_lt_coe.mp
      ((NNReal.coe_lt_coe.mpr hrR).trans (hR_lt_min.trans_le (min_le_right _ _)))
    have hlower := hcov hx₀ hr_pos hr_lt_b hrR (hR_lt_min.trans_le (min_le_left _ _))
    have hupper_nat := G.coveringNumber_ball_le_four_mul_prod (R := (R : ℝ))
      (by omega : k ≤ k + l + 1) x₀ (by rw [hG, mul_one, hR_coe]) (by
        rw [hG, mul_one, hr_coe]
        exact scaleProd_antitone G.c_pos (fun i hi ↦ (G.c_lt_one hi).le) (Nat.le_succ (k + l)))
    have hcomb : ↑(C₃ * (R / r) ^ (s : ℝ)) ≤
        (((4 * ∏ i ∈ Finset.Ioc k (k + l + 1), n i : ℕ) : ℕ∞) : ℝ≥0∞) :=
      hlower.trans (ENat.toENNReal_mono hupper_nat)
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
    push_cast at hcomb
    have hsplit_last : Finset.Ioc k (k + l + 1) = insert (k + l + 1) (Finset.Ioc k (k + l)) := by
      ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hprod_n_le : (4 : ℝ) * ∏ i ∈ Finset.Ioc k (k + l + 1), (n i : ℝ) ≤
        (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) := by
      rw [hsplit_last, Finset.prod_insert (by simp), ← mul_assoc, mul_comm (4 : ℝ), mul_assoc]
      have hn_le : (n (k + l + 1) : ℝ) ≤ M := by exact_mod_cast hM (k + l + 1) (by omega)
      have hp_nn : 0 ≤ ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith
    rw [hR_coe, hr_coe, scaleProd_div_eq_inv_prod_Ioc G.c_pos k l] at hcomb
    exact hcomb.trans hprod_n_le
  have hδK₀_pos : 0 < scaleProd c K₀ := scaleProd_pos G.c_pos K₀
  have hδK₀_le1 : scaleProd c K₀ ≤ 1 :=
    scaleProd_le_one G.c_pos (fun i hi ↦ (G.c_lt_one hi).le) K₀
  let C₃' : ℝ := (C₃ : ℝ) * (scaleProd c K₀) ^ (s : ℝ)
  have hC₃'_pos : 0 < C₃' := mul_pos (NNReal.coe_pos.mpr hC₃) (Real.rpow_pos_of_pos hδK₀_pos _)
  have hC₃'_le : C₃' ≤ (C₃ : ℝ) :=
    mul_le_of_le_one_right C₃.coe_nonneg (Real.rpow_le_one hδK₀_pos.le hδK₀_le1 s.coe_nonneg)
  let K_pos : ℝ := min (C₃' / (4 * (M : ℝ))) 1
  have hK_pos : 0 < K_pos := lt_min (div_pos hC₃'_pos (by positivity)) zero_lt_one
  have hK_le1 : K_pos ≤ 1 := min_le_right _ _
  refine le_moranLowerFormula_of_prod_ge (K := K_pos) G hK_pos hK_le1 (Nat.succ_pos K₀)
    fun {k l} hk hl ↦ ?_
  have hpc_kl := prod_c_pos G.c_pos k (k + l)
  have hrpow_nn : 0 ≤ ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) :=
    Real.rpow_nonneg (inv_nonneg.mpr hpc_kl.le) _
  suffices hmul : C₃' * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) ≤
      (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) by
    have hdiv := (div_le_iff₀' (by positivity : (0 : ℝ) < 4 * M)).mpr hmul
    rw [mul_div_right_comm] at hdiv
    exact (mul_le_mul_of_nonneg_right (min_le_left (C₃' / (4 * (M : ℝ))) 1) hrpow_nn).trans hdiv
  by_cases hkK : K₀ ≤ k
  · exact (mul_le_mul_of_nonneg_right hC₃'_le hrpow_nn).trans (htail (l := l) hkK (by omega))
  · push Not at hkK
    have hkl_eq : K₀ + (k + l - K₀) = k + l := by omega
    have htail' : (C₃ : ℝ) * ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) ≤
        (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc K₀ (k + l), (n i : ℝ) := by
      rw [← hkl_eq]
      exact htail (l := k + l - K₀) le_rfl (by omega)
    have hδK₀_le_pref : scaleProd c K₀ ≤ ∏ i ∈ Finset.Ioc k K₀, c i := by
      have hadd := scaleProd_add c k (K₀ - k)
      rw [Nat.add_sub_cancel' hkK.le] at hadd
      rw [hadd]
      exact mul_le_of_le_one_left (prod_c_pos G.c_pos k K₀).le
        (scaleProd_le_one G.c_pos (fun i hi ↦ (G.c_lt_one hi).le) k)
    have hbase_le : scaleProd c K₀ * (∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹ ≤
        (∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹ := by
      have hp1 := prod_c_pos G.c_pos k K₀
      have hp2 := prod_c_pos G.c_pos K₀ (k + l)
      rw [← prod_Ioc_split c hkK.le (by omega : K₀ ≤ k + l), mul_inv, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hδK₀_le_pref (inv_nonneg.mpr hp1.le)).trans_eq
          (mul_inv_cancel₀ hp1.ne')) (inv_nonneg.mpr hp2.le)).trans_eq (one_mul _)
    have hrpow_le :
        (scaleProd c K₀) ^ (s : ℝ) * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ) ≤
          ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) := by
      rw [← Real.mul_rpow hδK₀_pos.le (inv_nonneg.mpr hpc_kl.le)]
      exact Real.rpow_le_rpow (mul_nonneg hδK₀_pos.le (inv_nonneg.mpr hpc_kl.le)) hbase_le
        s.coe_nonneg
    have hn_mono : ∏ i ∈ Finset.Ioc K₀ (k + l), (n i : ℝ) ≤
        ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) := by
      rw [← prod_Ioc_split (fun i ↦ (n i : ℝ)) hkK.le (by omega : K₀ ≤ k + l)]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (one_le_prod_n G.two_le_n k K₀)
    calc C₃' * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ)
      _ = (C₃ : ℝ) *
            ((scaleProd c K₀) ^ (s : ℝ) * ((∏ i ∈ Finset.Ioc k (k + l), c i)⁻¹) ^ (s : ℝ)) :=
          mul_assoc _ _ _
      _ ≤ (C₃ : ℝ) * ((∏ i ∈ Finset.Ioc K₀ (k + l), c i)⁻¹) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow_le C₃.coe_nonneg
      _ ≤ (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc K₀ (k + l), (n i : ℝ) := htail'
      _ ≤ (4 * (M : ℝ)) * ∏ i ∈ Finset.Ioc k (k + l), (n i : ℝ) :=
          mul_le_mul_of_nonneg_left hn_mono (by positivity)

/-- Upper bound on the lower dimension of any homogeneous Moran structure with bounded branching
$\sup_{k \ge 1} n_k < \infty$. -/
theorem HomogeneousMoranStructure.lowerDim_limitSet_le {n : ℕ → ℕ} {c : ℕ → ℝ}
    (F : HomogeneousMoranStructure n c) (hbdd : BddAbove (n '' Ici 1)) :
    Metric.lowerDim F.limitSet ≤ moranLowerFormula n c := by
  obtain ⟨M, hM⟩ := bddAbove_image_Ici_one_iff.mp hbdd
  rw [← lowerDim_limitSet_rescaleToUnit F]
  exact unitMoran_lowerDim_le F.rescaleToUnit (rescaleToUnit_baseLength F) hM

/-- Upper bound on the lower dimension of any homogeneous Moran set
$E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ satisfying $\sup_{k \ge 1} n_k < \infty$:
$\dim_{\mathrm{L}}(E) \le \liminf_{l \to \infty} \inf_{k \ge 1}
\frac{\log(n_{k+1}\cdots n_{k+l})}{-\log(c_{k+1}\cdots c_{k+l})}$. -/
theorem lowerDim_le_of_isHomogeneousMoranSet {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    (hE : IsHomogeneousMoranSet I n c E) (hbdd : BddAbove (n '' Ici 1)) :
    Metric.lowerDim E ≤ moranLowerFormula n c := by
  obtain ⟨F, -, rfl⟩ := hE
  exact F.lowerDim_limitSet_le hbdd

/-- Upper bound on the lower dimension of any homogeneous Moran set
$E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ whose contraction ratios satisfy $0 < c_* \le c_k$ for
all $k \ge 1$. -/
theorem lowerDim_le_of_isHomogeneousMoranSet_of_inf_c_pos {I E : Set ℝ} {n : ℕ → ℕ} {c : ℕ → ℝ}
    {cStar : ℝ} (hE : IsHomogeneousMoranSet I n c E) (hcStar : 0 < cStar)
    (hc : ∀ k ≥ 1, cStar ≤ c k) :
    Metric.lowerDim E ≤ moranLowerFormula n c := by
  obtain ⟨F, -, rfl⟩ := hE
  exact F.lowerDim_limitSet_le
    (bddAbove_image_Ici_one_iff.mpr (F.bddAbove_n_of_inf_c_pos hcStar hc))

/-- Concrete evaluation on the middle-third Cantor set:
$\dim_{\mathrm{A}}(E) = \log 2 / \log 3$. -/
theorem assouadDim_middleThirdMoranSet :
    Metric.assouadDim middleThirdMoranStructure.limitSet =
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hbdd : BddAbove ((fun _ : ℕ ↦ 2) '' Ici 1) :=
    ⟨2, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩
  rw [middleThirdMoranStructure.assouadDim_limitSet hbdd, moranAssouadFormula_const 2 (1 / 3)]
  have hlog : -Real.log (1 / 3 : ℝ) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog, Nat.cast_ofNat]

/-- Concrete upper bound on the lower dimension of the middle-third Cantor set:
$\dim_{\mathrm{L}}(E) \le \log 2 / \log 3$. -/
theorem lowerDim_le_middleThirdMoranSet :
    Metric.lowerDim middleThirdMoranStructure.limitSet ≤
      ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hbdd : BddAbove ((fun _ : ℕ ↦ 2) '' Ici 1) :=
    ⟨2, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩
  refine (middleThirdMoranStructure.lowerDim_limitSet_le hbdd).trans_eq ?_
  rw [moranLowerFormula_const 2 (1 / 3)]
  have hlog : -Real.log (1 / 3 : ℝ) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog, Nat.cast_ofNat]

end MainTheorems

end Papers.arxiv_2407_14837

end
