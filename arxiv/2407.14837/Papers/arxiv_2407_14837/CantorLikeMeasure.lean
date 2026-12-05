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

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2407_14837.MoranStructures

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform Probability Measures and Scale Functions on Cantor-Like Sets

This module formalizes the geometric measure theory of Cantor-like sets in $\mathbb{R}^d$ from
Section 5 of *Assouad type dimensions of homogeneous Moran sets and Cantor-like sets*
(`arXiv:2407.14837v1`), under standard Lean axioms.

Given any Cantor-like structure $\mathcal{G}$ on $\mathbb{R}^d$ with compact base set $J$
($\mathrm{int}(J) \neq \emptyset$), contraction sequence $\{c_k\}_{k \ge 1}$ satisfying
$0 < c_* \le c_k < 1$, branching sequence $\{n_k\}_{k \ge 1}$ with $n_k \ge 2$, and summable
perturbation sequence $\{a_k\}_{k \ge 1}$ ($\sum_{k=1}^\infty a_k < \infty$), we establish:

1. **Perturbation product comparability**: global positive constants comparing the cumulative
   similarity ratio $\rho_\sigma$ of every $k$-level cell $J_\sigma$ with
   $\delta_k = \prod_{i=1}^k c_i$.
2. **Euclidean volume packing**: scaling of Lebesgue measure under geometric similarities,
   $\sum_j r_{\sigma * j}^d \le 1$, the strict uniform upper bound $c^* = \sup_{k \ge 1} c_k < 1$,
   the uniform branching bound $\sup_{k \ge 1} n_k < \infty$, and uniform ball-cell packing bounds.
3. **Uniform Cantor-like probability measure**: infinite-product probability measure on the coding
   space $\prod_{m \ge 1} \mathrm{Fin}(n_m)$ pushed forward under the continuous coding map to a
   Borel probability measure $\mu$ supported on the Cantor-like limit set $E$, together with a
   two-sided uniform ball-measure sandwich $\mu(B(x, r)) \asymp N_k^{-1}$ for
   $\delta_k |J| < r \le \delta_{k-1} |J|$.
4. **Scale-function regularity**: ball-mass homogeneity, two-sided geometric ball-doubling ratios,
   and the logarithmic scale function $h(r) = \log N_k / (-\log \delta_k)$ on
   $(\delta_k |J|, \delta_{k-1} |J|]$.

## Main declarations

- `Papers.arxiv_2407_14837.CantorLikeStructure.ratioLower`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.ratioUpper`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.ratioLower_mul_le_totalRatio`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.totalRatio_le_ratioUpper_mul`: uniform two-sided
  comparability between `totalRatio σ` and `scaleProd c k`.
- `Papers.arxiv_2407_14837.IsGeometricallySimilar.volume_eq`,
  `Papers.arxiv_2407_14837.IsGeometricallySimilar.volume_interior_eq`: Lebesgue measure scaling
  under Euclidean geometric similarities.
- `Papers.arxiv_2407_14837.CantorLikeStructure.exists_c_le_lt_one`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.sup_c_lt_one`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.exists_n_le`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.bddAbove_n`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.exists_card_cells_inter_ball_le`: Euclidean
  volume-packing bounds $\sup_{k \ge 1} c_k < 1$, $\sup_{k \ge 1} n_k < \infty$, and uniform
  level-$k$ ball-cell intersection cardinality bounds.
- `Papers.arxiv_2407_14837.CodeSpace`, `Papers.arxiv_2407_14837.cylinderSet`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.codeMap`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.cantorLikeMeasure`: coding space, cylinders,
  continuous coding map, and canonical uniform probability measure on a Cantor-like set.
- `Papers.arxiv_2407_14837.CantorLikeStructure.scaleFun`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.scaleFun_eq_of_mem_Ioc`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.isBallMassHomogeneousOn`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.isBallDoublingRatioOn`,
  `Papers.arxiv_2407_14837.CantorLikeStructure.isScaleFunctionOn`,
  `Papers.arxiv_2407_14837.proposition3_cantorLike`: the Cantor-like scale function and all
  three regularity properties on $E \in \mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$.

## Source correspondence

- `main.tex` (Section 5, `arXiv:2407.14837v1`):
  `\label{CL}` (`main.tex:283-299`), `\label{homogeneity}`–`\label{sc2}` (`main.tex:524-538`),
  `\label{pro3}` (`main.tex:562-569`), and structural parameter bounds $c^* = \sup_k c_k < 1$ and
  $\sup_{k \ge 1} n_k < +\infty$ (`main.tex:600-601`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_14837

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### Perturbation Product Comparability -/

section PerturbationComparability

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have hquot : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x]; nlinarith
  have hexp : x / (1 - x) + 1 ≤ Real.exp (2 * x) :=
    (Real.add_one_le_exp (x / (1 - x))).trans (Real.exp_le_exp.mpr hquot)
  have hmul : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    have h := mul_le_mul_of_nonneg_right hexp h1x.le
    have hcancel : (x / (1 - x) + 1) * (1 - x) = 1 := by field_simp [h1x.ne']; ring
    rwa [hcancel] at h
  have h2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-2 * x)).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, show -2 * x + 2 * x = 0 by ring,
    Real.exp_zero, one_mul] at h2

private lemma word_nonempty {n : ℕ → ℕ} (hn : ∀ k ≥ 1, 2 ≤ n k) (k : ℕ) :
    Nonempty (Word n k) :=
  ⟨fun j ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hn (j.1 + 1) (Nat.succ_pos j.1))⟩⟩

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

/-- Uniform upper comparability constant $\exp(\sum_{m=0}^\infty a_{m+1}) \ge 1$ bounding
`G.totalRatio σ` above by `G.ratioUpper * scaleProd c k`. -/
noncomputable def ratioUpper (_G : CantorLikeStructure d c n a) : ℝ :=
  Real.exp (∑' m : ℕ, a (m + 1))

/-- Definitional unfolding of `CantorLikeStructure.ratioUpper`. -/
theorem ratioUpper_def (G : CantorLikeStructure d c n a) :
    G.ratioUpper = Real.exp (∑' m : ℕ, a (m + 1)) := by rfl

/-- The upper ratio comparability constant satisfies $1 \le \mathrm{ratioUpper}$. -/
theorem one_le_ratioUpper (G : CantorLikeStructure d c n a) : 1 ≤ G.ratioUpper :=
  Real.one_le_exp (tsum_nonneg fun m ↦ G.a_nonneg (m + 1) (Nat.succ_pos m))

/-- Positivity of `CantorLikeStructure.ratioUpper`. -/
theorem ratioUpper_pos (G : CantorLikeStructure d c n a) : 0 < G.ratioUpper :=
  zero_lt_one.trans_le G.one_le_ratioUpper

private lemma totalRatio_le_scaleProd_mul_exp_sum (G : CantorLikeStructure d c n a) :
    ∀ {k : ℕ} (σ : Word n k),
      G.totalRatio σ ≤ scaleProd c k * Real.exp (∑ m ∈ Finset.range k, a (m + 1))
  | 0, σ => by simp [Word.eq_nil σ]
  | k + 1, σ => by
    let σ₀ : Word n k := σ.take (Nat.le_succ k)
    let j : Fin (n (k + 1)) := σ (Fin.last k)
    have hstep : G.childRatio σ₀ j ≤ c (k + 1) * Real.exp (a (k + 1)) :=
      (G.childRatio_le σ₀ j).trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a (k + 1))]) (G.c_pos (Nat.succ_pos k)).le)
    calc G.totalRatio σ
      _ = G.totalRatio σ₀ * G.childRatio σ₀ j := by
          rw [← Word.snoc_take_last σ, totalRatio_snoc]
      _ ≤ (scaleProd c k * Real.exp (∑ m ∈ Finset.range k, a (m + 1))) *
            (c (k + 1) * Real.exp (a (k + 1))) :=
          mul_le_mul (totalRatio_le_scaleProd_mul_exp_sum G σ₀) hstep (G.childRatio_pos σ₀ j).le
            (mul_nonneg (scaleProd_pos (fun _ hk ↦ G.c_pos hk) k).le (Real.exp_pos _).le)
      _ = scaleProd c (k + 1) * Real.exp (∑ m ∈ Finset.range (k + 1), a (m + 1)) := by
          rw [scaleProd_succ, Finset.sum_range_succ, Real.exp_add]; ring

/-- Every $k$-level cell similarity ratio satisfies
$\rho_\sigma \le \mathrm{ratioUpper} \cdot \delta_k$. -/
theorem totalRatio_le_ratioUpper_mul (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    G.totalRatio σ ≤ G.ratioUpper * scaleProd c k := by
  have hsum : ∑ m ∈ Finset.range k, a (m + 1) ≤ ∑' m : ℕ, a (m + 1) :=
    G.summable_a.sum_le_tsum (Finset.range k) fun m _ ↦ G.a_nonneg (m + 1) (Nat.succ_pos m)
  exact (totalRatio_le_scaleProd_mul_exp_sum G σ).trans <|
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
      (scaleProd_pos (fun _ hk ↦ G.c_pos hk) k).le).trans_eq (mul_comm _ _)

private noncomputable def stepLower (G : CantorLikeStructure d c n a) (m : ℕ) : ℝ :=
  have : Nonempty (Word n m) := word_nonempty G.two_le_n m
  have : Nonempty (Fin (n (m + 1))) :=
    ⟨⟨0, lt_of_lt_of_le (by norm_num) (G.two_le_n (m + 1) (Nat.succ_pos m))⟩⟩
  min 1 ((Finset.univ : Finset (Word n m × Fin (n (m + 1)))).inf' Finset.univ_nonempty
    fun p ↦ G.childRatio p.1 p.2 / c (m + 1))

private lemma stepLower_pos (G : CantorLikeStructure d c n a) (m : ℕ) : 0 < stepLower G m :=
  lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun p _ ↦
    div_pos (G.childRatio_pos p.1 p.2) (G.c_pos (Nat.succ_pos m)))

private lemma stepLower_le_one (G : CantorLikeStructure d c n a) (m : ℕ) : stepLower G m ≤ 1 :=
  min_le_left _ _

private lemma mul_stepLower_le_childRatio (G : CantorLikeStructure d c n a) {m : ℕ}
    (σ : Word n m) (j : Fin (n (m + 1))) :
    c (m + 1) * stepLower G m ≤ G.childRatio σ j :=
  (le_div_iff₀' (G.c_pos (Nat.succ_pos m))).mp <|
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (σ, j)))

private lemma exp_le_stepLower_of_a_le (G : CantorLikeStructure d c n a) {m : ℕ}
    (ha : a (m + 1) ≤ 1 / 2) :
    Real.exp (-2 * a (m + 1)) ≤ stepLower G m := by
  have ha0 : 0 ≤ a (m + 1) := G.a_nonneg (m + 1) (Nat.succ_pos m)
  refine le_min (Real.exp_le_one_iff.mpr (by linarith)) (Finset.le_inf' _ _ fun p _ ↦ ?_)
  exact (exp_neg_two_mul_le_one_sub ha0 ha).trans
    ((le_div_iff₀' (G.c_pos (Nat.succ_pos m))).mpr (G.childRatio_ge p.1 p.2))

private lemma exists_a_le_half (G : CantorLikeStructure d c n a) :
    ∃ K₀ : ℕ, ∀ m ≥ K₀, a (m + 1) ≤ 1 / 2 :=
  eventually_atTop.mp <| G.summable_a.tendsto_atTop_zero.eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))

/-- Uniform positive lower comparability constant bounding `G.totalRatio σ` below by
`G.ratioLower * scaleProd c k` across all levels $k$ and words $\sigma \in \Omega_k$. -/
noncomputable def ratioLower (G : CantorLikeStructure d c n a) : ℝ :=
  let K₀ := Classical.choose (exists_a_le_half G)
  (∏ m ∈ Finset.range K₀, stepLower G m) * Real.exp (-2 * ∑' m : ℕ, a (m + 1))

/-- Positivity of `CantorLikeStructure.ratioLower`. -/
theorem ratioLower_pos (G : CantorLikeStructure d c n a) : 0 < G.ratioLower :=
  mul_pos (Finset.prod_pos fun m _ ↦ stepLower_pos G m) (Real.exp_pos _)

/-- The lower ratio comparability constant satisfies $\mathrm{ratioLower} \le 1$. -/
theorem ratioLower_le_one (G : CantorLikeStructure d c n a) : G.ratioLower ≤ 1 := by
  dsimp [ratioLower]
  have hp : ∏ m ∈ Finset.range (Classical.choose (exists_a_le_half G)), stepLower G m ≤ 1 :=
    Finset.prod_le_one₀ (fun m _ ↦ (stepLower_pos G m).le) (fun m _ ↦ stepLower_le_one G m)
  have hts : 0 ≤ ∑' m : ℕ, a (m + 1) :=
    tsum_nonneg fun m ↦ G.a_nonneg (m + 1) (Nat.succ_pos m)
  have he : Real.exp (-2 * ∑' m : ℕ, a (m + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_mul hp he (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- Ordering `G.ratioLower ≤ G.ratioUpper`. -/
theorem ratioLower_le_ratioUpper (G : CantorLikeStructure d c n a) :
    G.ratioLower ≤ G.ratioUpper :=
  G.ratioLower_le_one.trans G.one_le_ratioUpper

private lemma scaleProd_mul_prod_stepLower_le_totalRatio (G : CantorLikeStructure d c n a) :
    ∀ {k : ℕ} (σ : Word n k),
      scaleProd c k * (∏ m ∈ Finset.range k, stepLower G m) ≤ G.totalRatio σ
  | 0, σ => by simp [Word.eq_nil σ]
  | k + 1, σ => by
    let σ₀ : Word n k := σ.take (Nat.le_succ k)
    let j : Fin (n (k + 1)) := σ (Fin.last k)
    calc scaleProd c (k + 1) * (∏ m ∈ Finset.range (k + 1), stepLower G m)
      _ = (scaleProd c k * (∏ m ∈ Finset.range k, stepLower G m)) *
            (c (k + 1) * stepLower G k) := by rw [scaleProd_succ, Finset.prod_range_succ]; ring
      _ ≤ G.totalRatio σ₀ * G.childRatio σ₀ j :=
          mul_le_mul (scaleProd_mul_prod_stepLower_le_totalRatio G σ₀)
            (mul_stepLower_le_childRatio G σ₀ j)
            (mul_pos (G.c_pos (Nat.succ_pos k)) (stepLower_pos G k)).le (G.totalRatio_pos σ₀).le
      _ = G.totalRatio σ := by rw [← totalRatio_snoc, Word.snoc_take_last]

/-- Every $k$-level cell similarity ratio satisfies
$\mathrm{ratioLower} \cdot \delta_k \le \rho_\sigma$. -/
theorem ratioLower_mul_le_totalRatio (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    G.ratioLower * scaleProd c k ≤ G.totalRatio σ := by
  classical
  let K₀ := Classical.choose (exists_a_le_half G)
  have hK₀ : ∀ m ≥ K₀, a (m + 1) ≤ 1 / 2 := Classical.choose_spec (exists_a_le_half G)
  have hsub : (Finset.range k).filter (· < K₀) ⊆ Finset.range K₀ := fun m hm ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have hpref : ∏ m ∈ Finset.range K₀, stepLower G m ≤
      ∏ m ∈ (Finset.range k).filter (· < K₀), stepLower G m :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun m _ ↦ (stepLower_pos G m).le)
      (fun m _ _ ↦ stepLower_le_one G m)
  let T := (Finset.range k).filter (fun m ↦ ¬ m < K₀)
  have hsum_le := G.summable_a.sum_le_tsum T fun m _ ↦ G.a_nonneg (m + 1) (Nat.succ_pos m)
  have htail : Real.exp (-2 * ∑' m : ℕ, a (m + 1)) ≤ ∏ m ∈ T, stepLower G m := by
    calc Real.exp (-2 * ∑' m : ℕ, a (m + 1))
      _ ≤ Real.exp (∑ m ∈ T, (-2 * a (m + 1))) := by
          rw [← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by linarith)
      _ = ∏ m ∈ T, Real.exp (-2 * a (m + 1)) := Real.exp_sum T _
      _ ≤ ∏ m ∈ T, stepLower G m := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
          fun m hm ↦ exp_le_stepLower_of_a_le G (hK₀ m (not_lt.mp (Finset.mem_filter.mp hm).2))
  have hprod : G.ratioLower ≤ ∏ m ∈ Finset.range k, stepLower G m :=
    (mul_le_mul hpref htail (Real.exp_pos _).le
      (Finset.prod_nonneg fun m _ ↦ (stepLower_pos G m).le)).trans_eq
      (Finset.prod_filter_mul_prod_filter_not (Finset.range k) (· < K₀) (stepLower G))
  exact (mul_comm G.ratioLower (scaleProd c k) ▸
    mul_le_mul_of_nonneg_left hprod (scaleProd_pos (fun _ hk ↦ G.c_pos hk) k).le).trans
    (scaleProd_mul_prod_stepLower_le_totalRatio G σ)

/-- Uniform upper bound comparing relative similarity ratios $\rho_\tau / \rho_\sigma$ with
$\delta_m / \delta_k$. -/
theorem totalRatio_div_le (G : CantorLikeStructure d c n a) {k m : ℕ}
    (σ : Word n k) (τ : Word n m) :
    G.totalRatio τ / G.totalRatio σ ≤
      (G.ratioUpper / G.ratioLower) * (scaleProd c m / scaleProd c k) := by
  have hδk : 0 < scaleProd c k := scaleProd_pos (fun _ h ↦ G.c_pos h) k
  calc G.totalRatio τ / G.totalRatio σ
    _ ≤ (G.ratioUpper * scaleProd c m) / (G.ratioLower * scaleProd c k) :=
        div_le_div₀ (mul_nonneg G.ratioUpper_pos.le
          (scaleProd_pos (fun _ h ↦ G.c_pos h) m).le) (G.totalRatio_le_ratioUpper_mul τ)
          (mul_pos G.ratioLower_pos hδk) (G.ratioLower_mul_le_totalRatio σ)
    _ = (G.ratioUpper / G.ratioLower) * (scaleProd c m / scaleProd c k) :=
        mul_div_mul_comm _ _ _ _

/-- Uniform lower bound comparing relative similarity ratios $\rho_\tau / \rho_\sigma$ with
$\delta_m / \delta_k$. -/
theorem le_totalRatio_div (G : CantorLikeStructure d c n a) {k m : ℕ}
    (σ : Word n k) (τ : Word n m) :
    (G.ratioLower / G.ratioUpper) * (scaleProd c m / scaleProd c k) ≤
      G.totalRatio τ / G.totalRatio σ := by
  rw [← mul_div_mul_comm]
  exact div_le_div₀ (G.totalRatio_pos τ).le (G.ratioLower_mul_le_totalRatio τ)
    (G.totalRatio_pos σ) (G.totalRatio_le_ratioUpper_mul σ)

/-- Upper cell-diameter bound $\mathrm{diam}(J_\sigma) \le \mathrm{ratioUpper} \cdot \delta_k |J|$.
-/
theorem diam_cell_le (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    Metric.diam (G.cell σ) ≤ G.ratioUpper * scaleProd c k * Metric.diam G.baseSet := by
  rw [G.diam_cell σ]
  exact mul_le_mul_of_nonneg_right (G.totalRatio_le_ratioUpper_mul σ) G.diam_baseSet_pos.le

/-- Lower cell-diameter bound $\mathrm{ratioLower} \cdot \delta_k |J| \le \mathrm{diam}(J_\sigma)$.
-/
theorem le_diam_cell (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    G.ratioLower * scaleProd c k * Metric.diam G.baseSet ≤ Metric.diam (G.cell σ) := by
  rw [G.diam_cell σ]
  exact mul_le_mul_of_nonneg_right (G.ratioLower_mul_le_totalRatio σ) G.diam_baseSet_pos.le

end CantorLikeStructure

end PerturbationComparability

/-! ### Euclidean Similarity Volume and Packing Bounds -/

section VolumePacking

/-- Lebesgue measure on $\mathbb{R}^d$ scales by $r^d$ under a geometric similarity of ratio
$r > 0$. -/
theorem IsGeometricallySimilar.volume_eq {d : ℕ} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (h : IsGeometricallySimilar r A B) :
    volume B = ENNReal.ofReal (r ^ d) * volume A := by
  rw [isGeometricallySimilar_iff] at h
  obtain ⟨hr, Φ, rfl⟩ := h
  have hsmul : (fun x ↦ r • Φ x) '' A = r • (Φ '' A) := by ext y; simp [Set.mem_smul_set]
  let e := Φ.toRealAffineIsometryEquiv
  let me := e.toHomeomorph.toMeasurableEquiv
  have hcoe_e : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = Φ :=
    Φ.coeFn_toRealAffineIsometryEquiv
  have hcoe_me : (me : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = e := rfl
  have hmap : volume.map me = volume := by
    rw [Measure.map_congr (Filter.Eventually.of_forall fun x ↦ congrFun hcoe_me x)]
    exact e.measurePreserving.map_eq
  have hiso : volume (Φ '' A) = volume A := by
    calc volume (Φ '' A)
      _ = (volume.map me) (me '' A) := by rw [hmap, hcoe_me, hcoe_e]
      _ = volume (me ⁻¹' (me '' A)) := MeasurableEquiv.map_apply me (me '' A)
      _ = volume A := by rw [me.preimage_image]
  rw [hsmul, Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin, hiso]

/-- Geometric similarity commutes with topological interior. -/
theorem IsGeometricallySimilar.similar_interior {d : ℕ} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (h : IsGeometricallySimilar r A B) :
    IsGeometricallySimilar r (interior A) (interior B) := by
  rw [isGeometricallySimilar_iff] at h ⊢
  obtain ⟨hr, Φ, rfl⟩ := h
  let f := Φ.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr.ne')
  exact ⟨hr, Φ, (f.image_interior A).symm⟩

/-- Lebesgue measure of the interior scales by $r^d$ under a geometric similarity of ratio
$r > 0$. -/
theorem IsGeometricallySimilar.volume_interior_eq {d : ℕ} {r : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (h : IsGeometricallySimilar r A B) :
    volume (interior B) = ENNReal.ofReal (r ^ d) * volume (interior A) :=
  h.similar_interior.volume_eq

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

/-- The open interior of $J$ has strictly positive Lebesgue measure. -/
theorem volume_interior_baseSet_pos (G : CantorLikeStructure d c n a) :
    0 < volume (interior G.baseSet) := by
  rw [G.baseSet_def]; exact isOpen_interior.measure_pos volume G.interior_base_nonempty

/-- The compact base set $J$ has finite Lebesgue measure. -/
theorem volume_baseSet_lt_top (G : CantorLikeStructure d c n a) : volume G.baseSet < ⊤ := by
  rw [G.baseSet_def]; exact G.isCompact_base.measure_lt_top

/-- The interior of $J$ has finite Lebesgue measure. -/
theorem volume_interior_baseSet_lt_top (G : CantorLikeStructure d c n a) :
    volume (interior G.baseSet) < ⊤ :=
  (measure_mono interior_subset).trans_lt G.volume_baseSet_lt_top

/-- Disjointness of sibling interiors inside $J_\sigma$ implies
$\sum_{j=0}^{n_{k+1}-1} r_{\sigma * j}^d \le 1$. -/
theorem sum_childRatio_pow_le_one (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    ∑ j : Fin (n (k + 1)), (G.childRatio σ j) ^ d ≤ 1 := by
  let vσ : ℝ≥0∞ := volume (interior (G.cell σ))
  have hvσ_pos : 0 < vσ := by
    dsimp [vσ]
    rw [(G.cell_similar_base σ).volume_interior_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos (G.totalRatio_pos σ) d)).ne'
      G.volume_interior_baseSet_pos.ne'
  have hvσ_top : vσ < ⊤ :=
    (measure_mono interior_subset).trans_lt (G.isCompact_cell σ).measure_lt_top
  have hdisj : ((Finset.univ : Finset (Fin (n (k + 1)))) : Set (Fin (n (k + 1)))).PairwiseDisjoint
      (fun j ↦ interior (G.cell (σ.snoc j))) :=
    fun i _ j _ hij ↦ G.sibling_disjoint_interior σ i j hij
  have hsum_enn : ENNReal.ofReal (∑ j : Fin (n (k + 1)), (G.childRatio σ j) ^ d) * vσ ≤
      1 * vσ := by
    rw [one_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ pow_nonneg (G.childRatio_pos σ j).le d),
      Finset.sum_mul]
    calc ∑ j : Fin (n (k + 1)), ENNReal.ofReal ((G.childRatio σ j) ^ d) * vσ
      _ = ∑ j : Fin (n (k + 1)), volume (interior (G.cell (σ.snoc j))) :=
          Finset.sum_congr rfl fun j _ ↦ ((G.child_similar σ j).volume_interior_eq).symm
      _ = volume (⋃ j ∈ (Finset.univ : Finset (Fin (n (k + 1)))),
            interior (G.cell (σ.snoc j))) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ vσ := measure_mono (iUnion₂_subset fun j _ ↦ interior_mono (G.child_subset σ j))
  have hreal := ENNReal.toReal_mono (by simpa using hvσ_top.ne) hsum_enn
  rw [ENNReal.toReal_mul, one_mul, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (G.childRatio_pos σ j).le d)] at hreal
  have hv_tr : 0 < vσ.toReal := ENNReal.toReal_pos hvσ_pos.ne' hvσ_top.ne
  nlinarith

/-- Euclidean volume packing forces the contraction sequence $\{c_k\}_{k \ge 1}$ to be bounded
away from $1$: there exists $c_{\mathrm{sup}} < 1$ such that $c_k \le c_{\mathrm{sup}}$ for all
$k \ge 1$. -/
theorem exists_c_le_lt_one (G : CantorLikeStructure d c n a) :
    ∃ cSup < 1, ∀ k ≥ 1, c k ≤ cSup := by
  classical
  let q₁ : ℝ := (1 / 2 : ℝ) ^ ((d : ℝ)⁻¹)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr G.d_pos
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hd_pos)
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp <| G.summable_a.tendsto_atTop_zero.eventually
    (eventually_le_nhds (show 0 < (1 - q₁) / 2 by linarith))
  have htail : ∀ m ≥ K₁, c (m + 1) ≤ (1 + q₁) / 2 := fun m hm ↦ by
    have ha_le : a (m + 1) ≤ (1 - q₁) / 2 := hK₁ m hm
    obtain ⟨σ₀⟩ := word_nonempty G.two_le_n m
    have hn2 : 2 ≤ n (m + 1) := G.two_le_n (m + 1) (Nat.succ_pos m)
    let j₀ : Fin (n (m + 1)) := ⟨0, by omega⟩
    let j₁ : Fin (n (m + 1)) := ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hlow_pos : 0 ≤ c (m + 1) * (1 - a (m + 1)) :=
      mul_nonneg (G.c_pos (Nat.succ_pos m)).le (by linarith)
    have hpow_le : ∀ j : Fin (n (m + 1)),
        (c (m + 1) * (1 - a (m + 1))) ^ d ≤ (G.childRatio σ₀ j) ^ d := fun j ↦
      pow_le_pow_left₀ hlow_pos (G.childRatio_ge σ₀ j) d
    have hpair_le : 2 * (c (m + 1) * (1 - a (m + 1))) ^ d ≤ 1 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({j₀, j₁} : Finset (Fin (n (m + 1))))) (Finset.subset_univ _)
        (fun j _ _ ↦ pow_nonneg (G.childRatio_pos σ₀ j).le d)
      rw [Finset.sum_pair hj_ne] at hsub
      linarith [hpow_le j₀, hpow_le j₁, hsub.trans (G.sum_childRatio_pow_le_one σ₀)]
    have hprod_le : c (m + 1) * (1 - a (m + 1)) ≤ q₁ := by
      have hrp := Real.rpow_le_rpow (pow_nonneg hlow_pos d) (by linarith : _ ≤ (1 / 2 : ℝ))
        (inv_pos.mpr hd_pos).le
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hlow_pos, mul_inv_cancel₀ hd_pos.ne',
        Real.rpow_one] at hrp
    have hc1 := G.c_lt_one (m + 1) (Nat.succ_pos m)
    have ha0 := G.a_nonneg (m + 1) (Nat.succ_pos m)
    nlinarith
  let S : Finset ℝ := insert ((1 + q₁) / 2) ((Finset.Icc 1 K₁).image c)
  refine ⟨S.max' (Finset.insert_nonempty _ _), (Finset.max'_lt_iff S _).mpr ?_, fun k hk ↦ ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · linarith
    · rcases Finset.mem_image.mp hy' with ⟨k, hk, rfl⟩
      exact G.c_lt_one k (Finset.mem_Icc.mp hk).1
  · by_cases hkK : k ≤ K₁
    · exact Finset.le_max' S (c k) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem c (Finset.mem_Icc.mpr ⟨hk, hkK⟩)))
    · have hkeq : k - 1 + 1 = k := by omega
      exact (hkeq ▸ htail (k - 1) (by omega)).trans
        (Finset.le_max' S _ (Finset.mem_insert_self _ _))

/-- Explicit uniform contraction upper bound $c_{\mathrm{sup}} \in (0, 1)$ with
$c_k \le c_{\mathrm{sup}}$ for all $k \ge 1$. -/
noncomputable def cSup (G : CantorLikeStructure d c n a) : ℝ :=
  Classical.choose G.exists_c_le_lt_one

/-- Strict sub-unit bound $c_{\mathrm{sup}} < 1$. -/
theorem cSup_lt_one (G : CantorLikeStructure d c n a) : G.cSup < 1 :=
  (Classical.choose_spec G.exists_c_le_lt_one).1

/-- Uniform contraction bound $c_k \le c_{\mathrm{sup}}$ for all $k \ge 1$. -/
theorem c_le_cSup (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) : c k ≤ G.cSup :=
  (Classical.choose_spec G.exists_c_le_lt_one).2 k hk

/-- Ordering $c_* \le c_{\mathrm{sup}}$. -/
theorem cStar_le_cSup (G : CantorLikeStructure d c n a) : G.cStar ≤ G.cSup :=
  (G.cStar_le_c 1 le_rfl).trans (G.c_le_cSup le_rfl)

/-- Positivity $0 < c_{\mathrm{sup}}$. -/
theorem cSup_pos (G : CantorLikeStructure d c n a) : 0 < G.cSup :=
  G.cStar_pos.trans_le G.cStar_le_cSup

/-- The contraction sequence $\{c_k\}_{k \ge 1}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_c (G : CantorLikeStructure d c n a) : BddAbove (c '' Set.Ici 1) :=
  ⟨G.cSup, by rintro _ ⟨k, hk, rfl⟩; exact G.c_le_cSup hk⟩

/-- Each $c_k$ ($k \ge 1$) is bounded by $\sup_{m \ge 1} c_m$. -/
theorem le_sSup_c (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) :
    c k ≤ sSup (c '' Set.Ici 1) :=
  le_csSup G.bddAbove_c ⟨k, hk, rfl⟩

/-- The supremum $c^* = \sup_{k \ge 1} c_k$ is strictly less than $1$. -/
theorem sup_c_lt_one (G : CantorLikeStructure d c n a) : sSup (c '' Set.Ici 1) < 1 :=
  (csSup_le (Set.nonempty_Ici.image c)
    (by rintro _ ⟨k, hk, rfl⟩; exact G.c_le_cSup hk)).trans_lt G.cSup_lt_one

/-- Cumulative contraction products $\delta_k = \prod_{i=1}^k c_i$ tend to $0$ as $k \to \infty$. -/
theorem tendsto_scaleProd_zero (G : CantorLikeStructure d c n a) :
    Tendsto (scaleProd c) atTop (𝓝 0) :=
  tendsto_scaleProd_zero_of_le (fun _ hk ↦ G.c_pos hk) (fun _ hk ↦ G.c_le_cSup hk) G.cSup_lt_one

/-- Euclidean volume packing combined with $c_* > 0$ and $\sum a_k < \infty$ forces a uniform
upper bound on the branching numbers $\{n_k\}_{k \ge 1}$. -/
theorem exists_n_le (G : CantorLikeStructure d c n a) : ∃ M : ℕ, ∀ k ≥ 1, n k ≤ M := by
  obtain ⟨K₀, hK₀⟩ := exists_a_le_half G
  have hbase_pos : 0 < (G.cStar / 2) ^ d := pow_pos (half_pos G.cStar_pos) d
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((G.cStar / 2) ^ d)⁻¹
  refine ⟨max M₀ ((Finset.Icc 1 K₀).sup n), fun k hk ↦ ?_⟩
  by_cases hkK : k ≤ K₀
  · exact (Finset.le_sup (f := n) (Finset.mem_Icc.mpr ⟨hk, hkK⟩)).trans (le_max_right _ _)
  · have hkeq : k - 1 + 1 = k := by omega
    obtain ⟨σ₀⟩ := word_nonempty G.two_le_n (k - 1)
    have hlow : ∀ j : Fin (n (k - 1 + 1)),
        (G.cStar / 2) ^ d ≤ (G.childRatio σ₀ j) ^ d := fun j ↦ by
      have ha_le : a (k - 1 + 1) ≤ 1 / 2 := hK₀ (k - 1) (by omega)
      have hcr : G.cStar / 2 ≤ G.childRatio σ₀ j :=
        ((by ring : G.cStar / 2 = G.cStar * (1 - 1 / 2)) ▸ mul_le_mul (G.cStar_le_c _ (by omega))
          (by linarith) (by norm_num) (G.c_pos (by omega)).le).trans (G.childRatio_ge σ₀ j)
      exact pow_le_pow_left₀ (half_pos G.cStar_pos).le hcr d
    have hsum : (n (k - 1 + 1) : ℝ) * (G.cStar / 2) ^ d ≤ 1 := by
      calc (n (k - 1 + 1) : ℝ) * (G.cStar / 2) ^ d
        _ = ∑ _j : Fin (n (k - 1 + 1)), (G.cStar / 2) ^ d := by simp
        _ ≤ ∑ j : Fin (n (k - 1 + 1)), (G.childRatio σ₀ j) ^ d :=
            Finset.sum_le_sum fun j _ ↦ hlow j
        _ ≤ 1 := G.sum_childRatio_pow_le_one σ₀
    rw [hkeq] at hsum
    have hn_le : (n k : ℝ) ≤ ((G.cStar / 2) ^ d)⁻¹ := by
      rw [← one_div, le_div_iff₀ hbase_pos]; exact hsum
    exact (Nat.le_of_lt (by exact_mod_cast hn_le.trans_lt hM₀)).trans (le_max_left _ _)

/-- Explicit uniform upper bound on $\{n_k\}_{k \ge 1}$. -/
noncomputable def branchBound (G : CantorLikeStructure d c n a) : ℕ :=
  Classical.choose G.exists_n_le

/-- Uniform branching bound $n_k \le \mathrm{branchBound}$ for all $k \ge 1$. -/
theorem n_le_branchBound (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) :
    n k ≤ G.branchBound :=
  Classical.choose_spec G.exists_n_le k hk

/-- Lower bound $2 \le \mathrm{branchBound}$. -/
theorem two_le_branchBound (G : CantorLikeStructure d c n a) : 2 ≤ G.branchBound :=
  (G.two_le_n 1 le_rfl).trans (G.n_le_branchBound le_rfl)

/-- The branching sequence $\{n_k\}_{k \ge 1}$ is bounded above in $\mathbb{N}$. -/
theorem bddAbove_n (G : CantorLikeStructure d c n a) : BddAbove (n '' Set.Ici 1) :=
  ⟨G.branchBound, by rintro _ ⟨k, hk, rfl⟩; exact G.n_le_branchBound hk⟩

/-- Uniform Euclidean ball-cell packing bound: for any $\alpha > 0$, there exists $K \ge 1$
depending only on $G$ and $\alpha$ such that any finite family of level-$k$ cells intersecting an
open ball $B(x, r)$ of radius $r \le \alpha \delta_k$ has cardinality at most $K$. -/
theorem exists_card_cells_inter_ball_le (G : CantorLikeStructure d c n a) {α : ℝ} (hα : 0 < α) :
    ∃ K : ℕ, 0 < K ∧ ∀ (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (r : ℝ),
      r ≤ α * scaleProd c k →
      ∀ S : Finset (Word n k), (∀ σ ∈ S, (G.cell σ ∩ Metric.ball x r).Nonempty) → S.card ≤ K := by
  let D : ℝ := Metric.diam G.baseSet
  let v₀ : ℝ := (volume (interior G.baseSet)).toReal
  let ω_d : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos G.volume_interior_baseSet_pos.ne' G.volume_interior_baseSet_lt_top.ne
  have hcb_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    (ProperSpace.isCompact_closedBall 0 1).measure_lt_top
  have hω_pos : 0 < ω_d :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' hcb_top.ne
  let B : ℝ := ((α + G.ratioUpper * D) / G.ratioLower) ^ d * (ω_d / v₀)
  refine ⟨⌊B⌋₊ + 1, Nat.succ_pos _, fun x k r hr S hS ↦ ?_⟩
  have hδ : 0 < scaleProd c k := scaleProd_pos (fun _ hk ↦ G.c_pos hk) k
  let R : ℝ := (α + G.ratioUpper * D) * scaleProd c k
  have hR_pos : 0 < R := mul_pos (add_pos hα (mul_pos G.ratioUpper_pos G.diam_baseSet_pos)) hδ
  have hsub : (⋃ σ ∈ S, interior (G.cell σ)) ⊆ Metric.closedBall x R :=
    iUnion₂_subset fun σ hσ z hz ↦ by
      obtain ⟨y, hy_cell, hy_ball⟩ := hS σ hσ
      have hzy := (Metric.dist_le_diam_of_mem (G.isCompact_cell σ).isBounded (interior_subset hz)
        hy_cell).trans (G.diam_cell_le σ)
      have hyx := (Metric.mem_ball.mp hy_ball).trans_le hr
      rw [Metric.mem_closedBall]; have htri := dist_triangle z y x; dsimp [R]; nlinarith
  have hdisj : (S : Set (Word n k)).PairwiseDisjoint (fun σ ↦ interior (G.cell σ)) :=
    fun σ₁ _ σ₂ _ hne ↦ G.pairwise_disjoint_interior k hne
  have hcell_vol : ∀ σ ∈ S,
      ENNReal.ofReal ((G.ratioLower * scaleProd c k) ^ d * v₀) ≤
        volume (interior (G.cell σ)) := fun σ _ ↦ by
    rw [(G.cell_similar_base σ).volume_interior_eq,
      ENNReal.ofReal_mul (pow_nonneg (mul_nonneg G.ratioLower_pos.le hδ.le) d)]
    dsimp [v₀]
    rw [ENNReal.ofReal_toReal G.volume_interior_baseSet_lt_top.ne]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg G.ratioLower_pos.le hδ.le)
        (G.ratioLower_mul_le_totalRatio σ) d)) zero_le
  have hball_vol : volume (Metric.closedBall x R) = ENNReal.ofReal (R ^ d * ω_d) := by
    rw [Measure.addHaar_closedBall' volume x hR_pos.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hR_pos.le d)]
    dsimp [ω_d]
    rw [ENNReal.ofReal_toReal hcb_top.ne]
  have hsum_enn : ENNReal.ofReal ((S.card : ℝ) * ((G.ratioLower * scaleProd c k) ^ d * v₀)) ≤
      ENNReal.ofReal (R ^ d * ω_d) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← hball_vol]
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((G.ratioLower * scaleProd c k) ^ d * v₀)
      _ = ∑ _σ ∈ S, ENNReal.ofReal ((G.ratioLower * scaleProd c k) ^ d * v₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ S, volume (interior (G.cell σ)) := Finset.sum_le_sum hcell_vol
      _ = volume (⋃ σ ∈ S, interior (G.cell σ)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (Metric.closedBall x R) := measure_mono hsub
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hR_pos.le d) hω_pos.le)).mp
    hsum_enn
  have hden_pos : 0 < (G.ratioLower * scaleProd c k) ^ d * v₀ :=
    mul_pos (pow_pos (mul_pos G.ratioLower_pos hδ) d) hv₀_pos
  have hcard_le : (S.card : ℝ) ≤ B := by
    refine ((le_div_iff₀ hden_pos).mpr hreal).trans_eq ?_
    dsimp [R, B]; rw [mul_pow, mul_pow, div_pow]
    have hδd : scaleProd c k ^ d ≠ 0 := (pow_pos hδ d).ne'
    have hrl : G.ratioLower ^ d ≠ 0 := (pow_pos G.ratioLower_pos d).ne'
    field_simp [hδd, hrl, hv₀_pos.ne']
  exact (Nat.le_floor_iff ((Nat.cast_nonneg S.card).trans hcard_le)).mpr hcard_le
    |>.trans (Nat.le_succ _)

end CantorLikeStructure

end VolumePacking

/-! ### Canonical Uniform Cantor-Like Probability Measure -/

section UniformMeasure

/-- Infinite coding space $\Omega_{\infty} = \prod_{m \ge 1} \mathrm{Fin}(n_m)$ associated with a
branching sequence $n : \mathbb{N} \to \mathbb{N}$. -/
abbrev CodeSpace (n : ℕ → ℕ) := ∀ m : ℕ, Fin (n (m + 1))

/-- The cylinder set $\{\omega \in \Omega_\infty : \omega|_k = \sigma\}$ determined by a finite
word $\sigma \in \Omega_k$. -/
def cylinderSet {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) : Set (CodeSpace n) :=
  {ω | prefixOf ω k = σ}

/-- Definitional unfolding of `cylinderSet`. -/
theorem cylinderSet_def {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) :
    cylinderSet σ = {ω | prefixOf ω k = σ} := by rfl

/-- Membership characterization for `cylinderSet`. -/
@[simp]
theorem mem_cylinderSet_iff {n : ℕ → ℕ} {k : ℕ} {σ : Word n k} {ω : CodeSpace n} :
    ω ∈ cylinderSet σ ↔ prefixOf ω k = σ := by rfl

/-- Representation of `cylinderSet σ` as a finite-coordinate `Set.pi` cylinder. -/
theorem cylinderSet_eq_pi {n : ℕ → ℕ} {k : ℕ} (σ : Word n k) :
    cylinderSet σ =
      Set.pi (Finset.range k : Set ℕ)
        (fun m ↦ if h : m < k then ({σ ⟨m, h⟩} : Set (Fin (n (m + 1)))) else Set.univ) := by
  ext ω; rw [mem_cylinderSet_iff, Set.mem_pi]
  constructor
  · intro h m hm
    have hmk : m < k := Finset.mem_range.mp (Finset.mem_coe.mp hm)
    split_ifs; rw [Set.mem_singleton_iff, ← h, prefixOf_apply]
  · intro h; funext j
    have hm := h j.1 (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2))
    split_ifs at hm with hj
    · rw [prefixOf_apply]; exact Set.mem_singleton_iff.mp hm
    · exact absurd j.2 hj

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

private noncomputable def factorMeasure (n : ℕ → ℕ) (m : ℕ) : Measure (Fin (n (m + 1))) :=
  uniformOn Set.univ

private lemma isProbabilityMeasure_factorMeasure (G : CantorLikeStructure d c n a) (m : ℕ) :
    IsProbabilityMeasure (factorMeasure n m) := by
  have : Nonempty (Fin (n (m + 1))) :=
    ⟨⟨0, lt_of_lt_of_le (by norm_num) (G.two_le_n (m + 1) (Nat.succ_pos m))⟩⟩
  dsimp [factorMeasure]; infer_instance

private lemma factorMeasure_singleton (n : ℕ → ℕ) (m : ℕ) (i : Fin (n (m + 1))) :
    factorMeasure n m {i} = (n (m + 1) : ℝ≥0∞)⁻¹ := by
  dsimp [factorMeasure]; rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]

/-- Infinite-product uniform probability measure on the coding space `CodeSpace n`. -/
noncomputable def codeMeasure (_G : CantorLikeStructure d c n a) : Measure (CodeSpace n) :=
  Measure.infinitePi (factorMeasure n)

/-- Probability-measure instance for `CantorLikeStructure.codeMeasure`. -/
instance instIsProbabilityMeasureCodeMeasure (G : CantorLikeStructure d c n a) :
    IsProbabilityMeasure G.codeMeasure := by
  have : ∀ m : ℕ, IsProbabilityMeasure (factorMeasure n m) := isProbabilityMeasure_factorMeasure G
  change IsProbabilityMeasure (Measure.infinitePi (factorMeasure n)); infer_instance

private lemma prod_inv_range_eq_inv_wordCount (G : CantorLikeStructure d c n a) :
    ∀ k : ℕ, (∏ m ∈ Finset.range k, (n (m + 1) : ℝ≥0∞)⁻¹) = (wordCount n k : ℝ≥0∞)⁻¹
  | 0 => by simp
  | k + 1 => by
    have hw0 : (wordCount n k : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (wordCount_pos G.two_le_n k).ne'
    rw [Finset.prod_range_succ, prod_inv_range_eq_inv_wordCount G k, wordCount_succ,
      Nat.cast_mul, ← ENNReal.mul_inv (Or.inl hw0) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Every length-$k$ cylinder has exact uniform product measure $N_k^{-1}$. -/
theorem codeMeasure_cylinderSet (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    G.codeMeasure (cylinderSet σ) = (wordCount n k : ℝ≥0∞)⁻¹ := by
  have : ∀ m : ℕ, IsProbabilityMeasure (factorMeasure n m) := isProbabilityMeasure_factorMeasure G
  change Measure.infinitePi (factorMeasure n) (cylinderSet σ) = (wordCount n k : ℝ≥0∞)⁻¹
  rw [cylinderSet_eq_pi, Measure.infinitePi_pi]
  · refine (Finset.prod_congr rfl fun m hm ↦ ?_).trans (prod_inv_range_eq_inv_wordCount G k)
    have hmk : m < k := Finset.mem_range.mp hm
    split_ifs; exact factorMeasure_singleton n m (σ ⟨m, hmk⟩)
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    split_ifs; exact measurableSet_singleton _

private lemma iInter_cell_prefixOf_nonempty (G : CantorLikeStructure d c n a) (ω : CodeSpace n) :
    (⋂ k : ℕ, G.cell (prefixOf ω k)).Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ G.cell (prefixOf ω k)) (fun k ↦ ?_)
    (fun k ↦ (G.interior_cell_nonempty (prefixOf ω k)).mono interior_subset)
    (G.isCompact_cell _) (fun k ↦ (G.isCompact_cell _).isClosed)
  rw [prefixOf_succ]; exact G.child_subset (prefixOf ω k) (ω k)

/-- The coding map $\pi : \Omega_\infty \to \mathbb{R}^d$ sending each infinite word $\omega$ to
the unique point in $\bigcap_{k \ge 0} J_{\omega|_k}$. -/
noncomputable def codeMap (G : CantorLikeStructure d c n a) (ω : CodeSpace n) :
    EuclideanSpace ℝ (Fin d) :=
  Classical.choose (iInter_cell_prefixOf_nonempty G ω)

/-- For every infinite word $\omega$ and level $k$, $\pi(\omega) \in J_{\omega|_k}$. -/
theorem codeMap_mem_cell (G : CantorLikeStructure d c n a) (ω : CodeSpace n) (k : ℕ) :
    G.codeMap ω ∈ G.cell (prefixOf ω k) :=
  mem_iInter.mp (Classical.choose_spec (iInter_cell_prefixOf_nonempty G ω)) k

/-- The coding map takes values in the Cantor-like limit set $E$. -/
theorem codeMap_mem_limitSet (G : CantorLikeStructure d c n a) (ω : CodeSpace n) :
    G.codeMap ω ∈ G.limitSet :=
  G.mem_limitSet_iff.mpr fun k ↦ ⟨prefixOf ω k, G.codeMap_mem_cell ω k⟩

/-- The nested cell intersection $\bigcap_{k \ge 0} J_{\omega|_k}$ is the singleton
$\{\pi(\omega)\}$. -/
theorem iInter_cell_prefixOf_eq_singleton (G : CantorLikeStructure d c n a) (ω : CodeSpace n) :
    (⋂ k : ℕ, G.cell (prefixOf ω k)) = {G.codeMap ω} := by
  ext y; simp only [mem_iInter, mem_singleton_iff]
  refine ⟨fun hy ↦ dist_le_zero.mp ?_, fun h ↦ h ▸ G.codeMap_mem_cell ω⟩
  have htend : Tendsto (fun k : ℕ ↦ G.ratioUpper * scaleProd c k * Metric.diam G.baseSet)
      atTop (𝓝 0) := by
    simpa using (G.tendsto_scaleProd_zero.const_mul G.ratioUpper).mul_const (Metric.diam G.baseSet)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦
    (Metric.dist_le_diam_of_mem (G.isCompact_cell (prefixOf ω k)).isBounded (hy k)
      (G.codeMap_mem_cell ω k)).trans (G.diam_cell_le (prefixOf ω k))

/-- Continuity of the coding map $\pi : \Omega_\infty \to \mathbb{R}^d$. -/
theorem continuous_codeMap (G : CantorLikeStructure d c n a) : Continuous G.codeMap := by
  rw [continuous_iff_continuousAt]; intro ω₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ G.ratioUpper * scaleProd c k * Metric.diam G.baseSet)
      atTop (𝓝 0) := by
    simpa using (G.tendsto_scaleProd_zero.const_mul G.ratioUpper).mul_const (Metric.diam G.baseSet)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds hε))
  let U : Set (CodeSpace n) := ⋂ m ∈ Finset.range k, (fun ω : CodeSpace n ↦ ω m) ⁻¹' {ω₀ m}
  have hU_open : IsOpen U := isOpen_biInter_finset fun m _ ↦
    (isOpen_discrete ({ω₀ m} : Set (Fin (n (m + 1))))).preimage (continuous_apply m)
  filter_upwards [hU_open.mem_nhds (mem_iInter₂.mpr fun m _ ↦ rfl)] with ω hω
  have hpref : prefixOf ω k = prefixOf ω₀ k := by
    funext j; rw [prefixOf_apply, prefixOf_apply]
    exact mem_iInter₂.mp hω j.1 (Finset.mem_range.mpr j.2)
  exact (Metric.dist_le_diam_of_mem (G.isCompact_cell (prefixOf ω₀ k)).isBounded
    (hpref ▸ G.codeMap_mem_cell ω k) (G.codeMap_mem_cell ω₀ k)).trans_lt
    ((G.diam_cell_le (prefixOf ω₀ k)).trans_lt (hk k le_rfl))

/-- Borel measurability of the coding map $\pi : \Omega_\infty \to \mathbb{R}^d$. -/
theorem measurable_codeMap (G : CantorLikeStructure d c n a) : Measurable G.codeMap :=
  G.continuous_codeMap.measurable

/-- Canonical uniform probability measure $\mu = \nu \circ \pi^{-1}$ on $\mathbb{R}^d$ supported on
the Cantor-like limit set $E$. -/
noncomputable def cantorLikeMeasure (G : CantorLikeStructure d c n a) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  G.codeMeasure.map G.codeMap

/-- Definitional unfolding of `CantorLikeStructure.cantorLikeMeasure`. -/
theorem cantorLikeMeasure_def (G : CantorLikeStructure d c n a) :
    G.cantorLikeMeasure = G.codeMeasure.map G.codeMap := by rfl

/-- Probability-measure instance for `CantorLikeStructure.cantorLikeMeasure`. -/
instance instIsProbabilityMeasureCantorLikeMeasure (G : CantorLikeStructure d c n a) :
    IsProbabilityMeasure G.cantorLikeMeasure :=
  ⟨by rw [cantorLikeMeasure_def, Measure.map_apply G.measurable_codeMap MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The complement of the Cantor-like limit set has zero `cantorLikeMeasure`. -/
theorem cantorLikeMeasure_compl_limitSet (G : CantorLikeStructure d c n a) :
    G.cantorLikeMeasure G.limitSetᶜ = 0 := by
  rw [cantorLikeMeasure_def,
    Measure.map_apply G.measurable_codeMap G.isClosed_limitSet.measurableSet.compl]
  have hemp : G.codeMap ⁻¹' G.limitSetᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω (G.codeMap_mem_limitSet ω)
  rw [hemp, measure_empty]

/-- The complement of $\overline{E}$ has zero `cantorLikeMeasure`. -/
theorem cantorLikeMeasure_compl_closure (G : CantorLikeStructure d c n a) :
    G.cantorLikeMeasure (closure G.limitSet)ᶜ = 0 := by
  rw [G.isClosed_limitSet.closure_eq]; exact G.cantorLikeMeasure_compl_limitSet

/-- Every $k$-level basic cell $J_\sigma$ has `cantorLikeMeasure` at least $N_k^{-1}$. -/
theorem le_cantorLikeMeasure_cell (G : CantorLikeStructure d c n a) {k : ℕ} (σ : Word n k) :
    (wordCount n k : ℝ≥0∞)⁻¹ ≤ G.cantorLikeMeasure (G.cell σ) := by
  rw [cantorLikeMeasure_def,
    Measure.map_apply G.measurable_codeMap (G.isCompact_cell σ).isClosed.measurableSet,
    ← G.codeMeasure_cylinderSet σ]
  exact measure_mono fun ω hω ↦ mem_cylinderSet_iff.mp hω ▸ G.codeMap_mem_cell ω k

/-- Any measurable set $S \subseteq \mathbb{R}^d$ whose intersecting level-$k$ cells lie in a
finite set $F \subseteq \Omega_k$ has `cantorLikeMeasure` at most $|F| \cdot N_k^{-1}$. -/
theorem cantorLikeMeasure_le_card_inter_mul (G : CantorLikeStructure d c n a)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) {k : ℕ}
    (F : Finset (Word n k)) (hF : ∀ σ : Word n k, (G.cell σ ∩ S).Nonempty → σ ∈ F) :
    G.cantorLikeMeasure S ≤ (F.card : ℝ≥0∞) * (wordCount n k : ℝ≥0∞)⁻¹ := by
  rw [cantorLikeMeasure_def, Measure.map_apply G.measurable_codeMap hS]
  have hsub : G.codeMap ⁻¹' S ⊆ ⋃ σ ∈ F, cylinderSet σ := fun ω hω ↦
    mem_iUnion₂.mpr ⟨prefixOf ω k, hF _ ⟨G.codeMap ω, G.codeMap_mem_cell ω k, hω⟩,
      mem_cylinderSet_iff.mpr rfl⟩
  calc G.codeMeasure (G.codeMap ⁻¹' S)
    _ ≤ ∑ σ ∈ F, G.codeMeasure (cylinderSet σ) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le F _)
    _ = ∑ _σ ∈ F, (wordCount n k : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun σ _ ↦ G.codeMeasure_cylinderSet σ
    _ = (F.card : ℝ≥0∞) * (wordCount n k : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma exists_depth_shift_lt_half (G : CantorLikeStructure d c n a) :
    ∃ m₀ : ℕ, G.ratioUpper * G.cSup ^ m₀ ≤ 1 / 2 := by
  have htend : Tendsto (fun m : ℕ ↦ G.ratioUpper * G.cSup ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.cSup_pos.le G.cSup_lt_one).const_mul
      G.ratioUpper
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (htend.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  exact ⟨m₀, hm₀ m₀ le_rfl⟩

private noncomputable def ballMassLower (G : CantorLikeStructure d c n a) : ℝ :=
  ((G.branchBound : ℝ) ^ Classical.choose (exists_depth_shift_lt_half G))⁻¹

private noncomputable def ballMassUpperNat (G : CantorLikeStructure d c n a) : ℕ :=
  Classical.choose (G.exists_card_cells_inter_ball_le (div_pos G.diam_baseSet_pos G.cStar_pos))

private noncomputable def ballMassUpper (G : CantorLikeStructure d c n a) : ℝ :=
  (ballMassUpperNat G : ℝ)

private lemma ballMassLower_pos (G : CantorLikeStructure d c n a) : 0 < ballMassLower G :=
  inv_pos.mpr (pow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) G.two_le_branchBound) _)

private lemma ballMassLower_le_one (G : CantorLikeStructure d c n a) : ballMassLower G ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀
    (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) G.two_le_branchBound))

private lemma one_le_ballMassUpper (G : CantorLikeStructure d c n a) : 1 ≤ ballMassUpper G := by
  dsimp [ballMassUpper, ballMassUpperNat]
  exact_mod_cast (Classical.choose_spec
    (G.exists_card_cells_inter_ball_le (div_pos G.diam_baseSet_pos G.cStar_pos))).1

private lemma ballMassLower_le_ballMassUpper (G : CantorLikeStructure d c n a) :
    ballMassLower G ≤ ballMassUpper G :=
  (ballMassLower_le_one G).trans (one_le_ballMassUpper G)

private lemma prod_c_Ioc_le_pow_cSup (G : CantorLikeStructure d c n a) (k m : ℕ) :
    (∏ i ∈ Finset.Ioc k (k + m), c i) ≤ G.cSup ^ m := by
  have hle : (∏ i ∈ Finset.Ioc k (k + m), c i) ≤ ∏ _i ∈ Finset.Ioc k (k + m), G.cSup :=
    Finset.prod_le_prod₀ (fun i hi ↦ (G.c_pos (by rw [Finset.mem_Ioc] at hi; omega)).le)
      (fun i hi ↦ G.c_le_cSup (by rw [Finset.mem_Ioc] at hi; omega))
  exact hle.trans_eq (by simp)

private lemma prod_n_Ioc_le_pow_branchBound (G : CantorLikeStructure d c n a) (k m : ℕ) :
    (∏ i ∈ Finset.Ioc k (k + m), n i) ≤ G.branchBound ^ m := by
  have hle : (∏ i ∈ Finset.Ioc k (k + m), n i) ≤ ∏ _i ∈ Finset.Ioc k (k + m), G.branchBound :=
    Finset.prod_le_prod fun i hi ↦ G.n_le_branchBound (by rw [Finset.mem_Ioc] at hi; omega)
  exact hle.trans_eq (by simp)

private lemma pow_two_le_prod_n_Ioc (G : CantorLikeStructure d c n a) (k m : ℕ) :
    2 ^ m ≤ ∏ i ∈ Finset.Ioc k (k + m), n i := by
  have hle : (∏ _i ∈ Finset.Ioc k (k + m), 2) ≤ ∏ i ∈ Finset.Ioc k (k + m), n i :=
    Finset.prod_le_prod fun i hi ↦ G.two_le_n i (by rw [Finset.mem_Ioc] at hi; omega)
  exact (by simp : 2 ^ m = ∏ _i ∈ Finset.Ioc k (k + m), 2).trans_le hle

private lemma measureReal_ball_sandwich_of_mem_Ioc (G : CantorLikeStructure d c n a)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.limitSet) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hlo : scaleProd c k * Metric.diam G.baseSet < r)
    (hhi : r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet) :
    ballMassLower G * (wordCount n k : ℝ)⁻¹ ≤ G.cantorLikeMeasure.real (Metric.ball x r) ∧
      G.cantorLikeMeasure.real (Metric.ball x r) ≤ ballMassUpper G * (wordCount n k : ℝ)⁻¹ := by
  classical
  let D : ℝ := Metric.diam G.baseSet
  have hD : 0 < D := G.diam_baseSet_pos
  have hδk : 0 < scaleProd c k := scaleProd_pos (fun _ hm ↦ G.c_pos hm) k
  constructor
  · let m₀ : ℕ := Classical.choose (exists_depth_shift_lt_half G)
    have hm₀ : G.ratioUpper * G.cSup ^ m₀ ≤ 1 / 2 :=
      Classical.choose_spec (exists_depth_shift_lt_half G)
    obtain ⟨τ, hxτ⟩ := G.mem_limitSet_iff.mp hx (k + m₀)
    have hcell_sub : G.cell τ ⊆ Metric.ball x r := fun y hy ↦ by
      rw [Metric.mem_ball]
      have hdist := (Metric.dist_le_diam_of_mem (G.isCompact_cell τ).isBounded hy hxτ).trans
        (G.diam_cell_le τ)
      have hsp : scaleProd c (k + m₀) ≤ scaleProd c k * G.cSup ^ m₀ :=
        scaleProd_add c k m₀ ▸ mul_le_mul_of_nonneg_left (prod_c_Ioc_le_pow_cSup G k m₀) hδk.le
      have hdiam_lt : G.ratioUpper * scaleProd c (k + m₀) * D < r := by
        calc G.ratioUpper * scaleProd c (k + m₀) * D
          _ ≤ G.ratioUpper * (scaleProd c k * G.cSup ^ m₀) * D :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsp G.ratioUpper_pos.le) hD.le
          _ = (G.ratioUpper * G.cSup ^ m₀) * (scaleProd c k * D) := by ring
          _ ≤ (1 / 2) * (scaleProd c k * D) :=
              mul_le_mul_of_nonneg_right hm₀ (mul_pos hδk hD).le
          _ < scaleProd c k * D := by linarith [mul_pos hδk hD]
          _ < r := hlo
      exact hdist.trans_lt hdiam_lt
    have htr_ge := ENNReal.toReal_mono (measure_ne_top G.cantorLikeMeasure _)
      ((G.le_cantorLikeMeasure_cell τ).trans (measure_mono hcell_sub))
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Measure.real_def] at htr_ge
    have hwc_le : (wordCount n (k + m₀) : ℝ) ≤ (wordCount n k : ℝ) * (G.branchBound : ℝ) ^ m₀ := by
      rw [wordCount_add]
      exact_mod_cast Nat.mul_le_mul_left (wordCount n k) (prod_n_Ioc_le_pow_branchBound G k m₀)
    have hinv_le : ballMassLower G * (wordCount n k : ℝ)⁻¹ ≤ (wordCount n (k + m₀) : ℝ)⁻¹ := by
      dsimp [ballMassLower]; rw [mul_comm, ← mul_inv]
      exact inv_anti₀ (by exact_mod_cast wordCount_pos G.two_le_n (k + m₀)) hwc_le
    exact hinv_le.trans htr_ge
  · have hkeq : k - 1 + 1 = k := by omega
    have hsp_prev : scaleProd c (k - 1) ≤ (G.cStar)⁻¹ * scaleProd c k := by
      have h1 : scaleProd c (k - 1) * G.cStar ≤ scaleProd c k := by
        rw [← hkeq, scaleProd_succ]
        exact mul_le_mul_of_nonneg_left (G.cStar_le_c (k - 1 + 1) (by omega))
          (scaleProd_pos (fun _ hm ↦ G.c_pos hm) (k - 1)).le
      exact (le_inv_mul_iff₀' G.cStar_pos).mpr (by simpa [mul_comm] using h1)
    have hr_le : r ≤ (D / G.cStar) * scaleProd c k :=
      hhi.trans ((mul_le_mul_of_nonneg_right hsp_prev hD.le).trans_eq (by ring))
    let F := Finset.univ.filter fun σ : Word n k ↦ (G.cell σ ∩ Metric.ball x r).Nonempty
    have hcard : F.card ≤ ballMassUpperNat G :=
      (Classical.choose_spec (G.exists_card_cells_inter_ball_le
        (div_pos hD G.cStar_pos))).2 x k r hr_le F fun _ hσ ↦ (Finset.mem_filter.mp hσ).2
    have hmeas_le : G.cantorLikeMeasure (Metric.ball x r) ≤
        (ballMassUpperNat G : ℝ≥0∞) * (wordCount n k : ℝ≥0∞)⁻¹ :=
      (G.cantorLikeMeasure_le_card_inter_mul measurableSet_ball F
        fun σ hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne⟩).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le)
    have hfin : ((ballMassUpperNat G : ℝ≥0∞) * (wordCount n k : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top (ballMassUpperNat G))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (wordCount_pos G.two_le_n k).ne'))
    have htr_le := ENNReal.toReal_mono hfin hmeas_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Measure.real_def] at htr_le

/-- Uniform two-sided ball-measure sandwich on $E$: there exist $0 < K_1 \le K_2$ such that for
every $x \in E$, $k \ge 1$, and $\delta_k |J| < r \le \delta_{k-1} |J|$,
$K_1 N_k^{-1} \le \mu(B(x, r)) \le K_2 N_k^{-1}$. -/
theorem exists_measureReal_ball_sandwich (G : CantorLikeStructure d c n a) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ K₁ ≤ K₂ ∧
      ∀ x ∈ G.limitSet, ∀ k ≥ 1, ∀ r : ℝ,
        scaleProd c k * Metric.diam G.baseSet < r →
        r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet →
        K₁ * (wordCount n k : ℝ)⁻¹ ≤ G.cantorLikeMeasure.real (Metric.ball x r) ∧
          G.cantorLikeMeasure.real (Metric.ball x r) ≤ K₂ * (wordCount n k : ℝ)⁻¹ :=
  ⟨ballMassLower G, ballMassUpper G, ballMassLower_pos G, ballMassLower_le_ballMassUpper G,
    fun _ hx _ hk _ hlo hhi ↦ measureReal_ball_sandwich_of_mem_Ioc G hx hk hlo hhi⟩

end CantorLikeStructure

end UniformMeasure

/-! ### Scale Function and Regularity of Cantor-Like Sets -/

section ScaleFunctionAndProp3

namespace CantorLikeStructure

variable {d : ℕ} {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ}

private lemma exists_scaleProd_mul_diam_lt (G : CantorLikeStructure d c n a) {r : ℝ} (hr : 0 < r) :
    ∃ m : ℕ, scaleProd c m * Metric.diam G.baseSet < r := by
  have htend : Tendsto (fun m : ℕ ↦ scaleProd c m * Metric.diam G.baseSet) atTop (𝓝 0) := by
    simpa using G.tendsto_scaleProd_zero.mul_const (Metric.diam G.baseSet)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds hr))
  exact ⟨m, hm m le_rfl⟩

private noncomputable def scaleLevel (G : CantorLikeStructure d c n a) (r : ℝ) : ℕ :=
  @dite _ (0 < r ∧ r ≤ Metric.diam G.baseSet) (Classical.propDecidable _)
    (fun hr ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _)
      (exists_scaleProd_mul_diam_lt G hr.1))
    (fun _ ↦ 1)

private lemma scaleLevel_spec (G : CantorLikeStructure d c n a) {r : ℝ}
    (hr0 : 0 < r) (hrD : r ≤ Metric.diam G.baseSet) :
    1 ≤ scaleLevel G r ∧
      scaleProd c (scaleLevel G r) * Metric.diam G.baseSet < r ∧
      r ≤ scaleProd c (scaleLevel G r - 1) * Metric.diam G.baseSet := by
  classical
  have hr : 0 < r ∧ r ≤ Metric.diam G.baseSet := ⟨hr0, hrD⟩
  let hex := exists_scaleProd_mul_diam_lt G hr.1
  let m : ℕ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have heq : scaleLevel G r = m := by
    dsimp [scaleLevel, m]
    split_ifs
    rfl
  have hlt : scaleProd c m * Metric.diam G.baseSet < r :=
    @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hpos : 1 ≤ m := by
    by_contra h0
    have hz : m = 0 := by omega
    rw [hz, scaleProd_zero, one_mul] at hlt; exact hrD.not_gt hlt
  have hge : r ≤ scaleProd c (m - 1) * Metric.diam G.baseSet :=
    not_lt.mp (@Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex (m - 1) (by omega))
  rw [heq]; exact ⟨hpos, hlt, hge⟩

/-- Every radius $r \in (0, |J|]$ falls into a level interval
$(\delta_k |J|, \delta_{k-1} |J|]$ with $k \ge 1$. -/
theorem exists_mem_Ioc_scaleProd_mul_diam (G : CantorLikeStructure d c n a) {r : ℝ}
    (hr0 : 0 < r) (hrD : r ≤ Metric.diam G.baseSet) :
    ∃ k ≥ 1, scaleProd c k * Metric.diam G.baseSet < r ∧
      r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet :=
  ⟨scaleLevel G r, (scaleLevel_spec G hr0 hrD).1, (scaleLevel_spec G hr0 hrD).2⟩

private lemma one_le_scaleLevel (G : CantorLikeStructure d c n a) (r : ℝ) :
    1 ≤ scaleLevel G r := by
  by_cases hr : 0 < r ∧ r ≤ Metric.diam G.baseSet
  · exact (scaleLevel_spec G hr.1 hr.2).1
  · dsimp [scaleLevel]; split_ifs; exact le_rfl

private lemma scaleLevel_eq_of_mem_Ioc (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hlo : scaleProd c k * Metric.diam G.baseSet < r)
    (hhi : r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet) :
    scaleLevel G r = k := by
  have hD : 0 < Metric.diam G.baseSet := G.diam_baseSet_pos
  have hr0 : 0 < r := (mul_pos (scaleProd_pos (fun _ hm ↦ G.c_pos hm) k) hD).trans hlo
  have hrD : r ≤ Metric.diam G.baseSet := hhi.trans <| by
    have h1 := scaleProd_le_one (fun _ hm ↦ G.c_pos hm) (fun _ hm ↦ (G.c_lt_one _ hm).le) (k - 1)
    nlinarith
  obtain ⟨hk', hlo', hhi'⟩ := scaleLevel_spec G hr0 hrD
  have hanti := (scaleProd_strictAnti (fun _ hm ↦ G.c_pos hm) G.c_lt_one).antitone
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlo'.not_ge (hhi.trans (mul_le_mul_of_nonneg_right (hanti (by omega)) hD.le))
  · exact hlo.not_ge (hhi'.trans (mul_le_mul_of_nonneg_right (hanti (by omega)) hD.le))

/-- Logarithmic scale function $h(r)$ of a Cantor-like structure, taking the value
$\log N_k / (-\log \delta_k)$ on each interval $(\delta_k |J|, \delta_{k-1} |J|]$ ($k \ge 1$). -/
noncomputable def scaleFun (G : CantorLikeStructure d c n a) (r : ℝ) : ℝ :=
  let k := scaleLevel G r
  Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k))

/-- Explicit piece formula $h(r) = \log N_k / (-\log \delta_k)$ whenever $k \ge 1$ and
$\delta_k |J| < r \le \delta_{k-1} |J|$. -/
theorem scaleFun_eq_of_mem_Ioc (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hlo : scaleProd c k * Metric.diam G.baseSet < r)
    (hhi : r ≤ scaleProd c (k - 1) * Metric.diam G.baseSet) :
    G.scaleFun r = Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k)) := by
  dsimp [scaleFun]; rw [scaleLevel_eq_of_mem_Ioc G hk hlo hhi]

private lemma wordCount_ge_two_pow (G : CantorLikeStructure d c n a) (k : ℕ) :
    2 ^ k ≤ wordCount n k := by
  have hw := wordCount_add n 0 k
  have hp := pow_two_le_prod_n_Ioc G 0 k
  rw [Nat.zero_add, wordCount_zero, one_mul] at hw
  rw [Nat.zero_add] at hp
  exact hw.symm ▸ hp

private lemma wordCount_le_branchBound_pow (G : CantorLikeStructure d c n a) (k : ℕ) :
    wordCount n k ≤ G.branchBound ^ k := by
  have hw := wordCount_add n 0 k
  have hp := prod_n_Ioc_le_pow_branchBound G 0 k
  rw [Nat.zero_add, wordCount_zero, one_mul] at hw
  rw [Nat.zero_add] at hp
  exact hw.symm ▸ hp

private lemma scaleFun_ratio_bounds (G : CantorLikeStructure d c n a) {k : ℕ} (hk : 1 ≤ k) :
    Real.log 2 / (-Real.log G.cStar) ≤
        Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k)) ∧
      Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k)) ≤
        Real.log (G.branchBound : ℝ) / (-Real.log G.cSup) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcStar_lt1 : G.cStar < 1 := (G.cStar_le_c 1 le_rfl).trans_lt (G.c_lt_one 1 le_rfl)
  have hlog_cSup_pos : 0 < -Real.log G.cSup := neg_pos.mpr (Real.log_neg G.cSup_pos G.cSup_lt_one)
  have hδ_pos : 0 < scaleProd c k := scaleProd_pos (fun _ hm ↦ G.c_pos hm) k
  have hden_lo : (k : ℝ) * (-Real.log G.cSup) ≤ -Real.log (scaleProd c k) := by
    have h := Real.log_le_log hδ_pos
      (scaleProd_le_pow (fun _ hm ↦ G.c_pos hm) (fun _ hm ↦ G.c_le_cSup hm) k)
    rw [Real.log_pow] at h; linarith
  have hden_hi : -Real.log (scaleProd c k) ≤ (k : ℝ) * (-Real.log G.cStar) := by
    have h := Real.log_le_log (pow_pos G.cStar_pos k)
      (pow_le_scaleProd G.cStar_pos.le G.cStar_le_c k)
    rw [Real.log_pow] at h; linarith
  have hden_pos : 0 < -Real.log (scaleProd c k) := (mul_pos hk_pos hlog_cSup_pos).trans_le hden_lo
  have hnum_lo : (k : ℝ) * Real.log 2 ≤ Real.log (wordCount n k : ℝ) := by
    have h := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ k ≤ wordCount n k by exact_mod_cast wordCount_ge_two_pow G k)
    rwa [Real.log_pow] at h
  have hnum_hi : Real.log (wordCount n k : ℝ) ≤ (k : ℝ) * Real.log (G.branchBound : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast wordCount_pos G.two_le_n k)
      (show (wordCount n k : ℝ) ≤ (G.branchBound : ℝ) ^ k by
        exact_mod_cast wordCount_le_branchBound_pow G k)
    rwa [Real.log_pow] at h
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogM_nn : 0 ≤ Real.log (G.branchBound : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) G.two_le_branchBound)
  refine ⟨?_, ?_⟩
  · rw [← mul_div_mul_left (Real.log 2) (-Real.log G.cStar) hk_pos.ne']
    exact (div_le_div_of_nonneg_left (mul_nonneg hk_pos.le hlog2_nn) hden_pos hden_hi).trans
      (div_le_div_of_nonneg_right hnum_lo hden_pos.le)
  · rw [← mul_div_mul_left (Real.log (G.branchBound : ℝ)) (-Real.log G.cSup) hk_pos.ne']
    exact (div_le_div_of_nonneg_right hnum_hi hden_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hk_pos.le hlogM_nn)
        (mul_pos hk_pos hlog_cSup_pos) hden_lo)

/-- Uniform positive lower and upper bounds on `G.scaleFun`. -/
theorem exists_scaleFun_bounds (G : CantorLikeStructure d c n a) :
    ∃ m M : ℝ, 0 < m ∧ ∀ r : ℝ, m ≤ G.scaleFun r ∧ G.scaleFun r ≤ M := by
  have hcStar_lt1 : G.cStar < 1 := (G.cStar_le_c 1 le_rfl).trans_lt (G.c_lt_one 1 le_rfl)
  exact ⟨Real.log 2 / (-Real.log G.cStar), Real.log (G.branchBound : ℝ) / (-Real.log G.cSup),
    div_pos (Real.log_pos one_lt_two) (neg_pos.mpr (Real.log_neg G.cStar_pos hcStar_lt1)),
    fun r ↦ scaleFun_ratio_bounds G (one_le_scaleLevel G r)⟩

private lemma ball_pos_lt_top_of_le_diam (G : CantorLikeStructure d c n a)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.limitSet) {r : ℝ}
    (hr0 : 0 < r) (hrD : r ≤ Metric.diam G.baseSet) :
    0 < G.cantorLikeMeasure (Metric.ball x r) ∧ G.cantorLikeMeasure (Metric.ball x r) < ⊤ := by
  obtain ⟨hk, hlo, hhi⟩ := scaleLevel_spec G hr0 hrD
  have hpos_real : 0 < G.cantorLikeMeasure.real (Metric.ball x r) :=
    (mul_pos (ballMassLower_pos G)
      (inv_pos.mpr (by exact_mod_cast wordCount_pos G.two_le_n (scaleLevel G r)))).trans_le
      (measureReal_ball_sandwich_of_mem_Ioc G hx hk hlo hhi).1
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, measure_lt_top G.cantorLikeMeasure _⟩
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hpos_real
  exact lt_irrefl 0 hpos_real

/-- Spatial ball-mass homogeneity of `G.cantorLikeMeasure` on `G.limitSet` up to scale $|J|$. -/
theorem isBallMassHomogeneousOn_diam (G : CantorLikeStructure d c n a) :
    ∃ lam : ℝ,
      MeasureTheory.IsBallMassHomogeneousOn G.cantorLikeMeasure lam
        (Metric.diam G.baseSet) G.limitSet := by
  let lam : ℝ := ballMassUpper G / ballMassLower G
  have hlo_pos : 0 < ballMassLower G := ballMassLower_pos G
  have hlam : 1 ≤ lam := (one_le_div hlo_pos).mpr (ballMassLower_le_ballMassUpper G)
  refine ⟨lam, MeasureTheory.isBallMassHomogeneousOn_iff_div.mpr
    ⟨hlam, G.diam_baseSet_pos, fun x hx r hr0 hrD ↦
      ball_pos_lt_top_of_le_diam G hx hr0 hrD.le, fun x₁ hx₁ x₂ hx₂ r hr0 hrD ↦ ?_⟩⟩
  obtain ⟨hk, hlo, hhi⟩ := scaleLevel_spec G hr0 hrD.le
  have hs₁ := measureReal_ball_sandwich_of_mem_Ioc G hx₁ hk hlo hhi
  have hs₂ := measureReal_ball_sandwich_of_mem_Ioc G hx₂ hk hlo hhi
  have hwk_pos : (0 : ℝ) < (wordCount n (scaleLevel G r) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast wordCount_pos G.two_le_n _)
  have hm₁_pos : 0 < G.cantorLikeMeasure.real (Metric.ball x₁ r) :=
    (mul_pos hlo_pos hwk_pos).trans_le hs₁.1
  have hm₂_pos : 0 < G.cantorLikeMeasure.real (Metric.ball x₂ r) :=
    (mul_pos hlo_pos hwk_pos).trans_le hs₂.1
  have hup_div : ∀ {u v : EuclideanSpace ℝ (Fin d)},
      ballMassLower G * (wordCount n (scaleLevel G r) : ℝ)⁻¹ ≤
        G.cantorLikeMeasure.real (Metric.ball v r) →
      G.cantorLikeMeasure.real (Metric.ball u r) ≤
        ballMassUpper G * (wordCount n (scaleLevel G r) : ℝ)⁻¹ →
      G.cantorLikeMeasure.real (Metric.ball u r) /
        G.cantorLikeMeasure.real (Metric.ball v r) ≤ lam := fun {u v} hv hu ↦ by
    have hmv : 0 < G.cantorLikeMeasure.real (Metric.ball v r) :=
      (mul_pos hlo_pos hwk_pos).trans_le hv
    rw [div_le_iff₀ hmv]
    calc G.cantorLikeMeasure.real (Metric.ball u r)
      _ ≤ lam * (ballMassLower G * (wordCount n (scaleLevel G r) : ℝ)⁻¹) :=
          hu.trans_eq (by dsimp [lam]; field_simp [hlo_pos.ne'])
      _ ≤ lam * G.cantorLikeMeasure.real (Metric.ball v r) :=
          mul_le_mul_of_nonneg_left hv (zero_lt_one.trans_le hlam).le
  refine ⟨?_, hup_div hs₂.1 hs₁.2⟩
  rw [inv_eq_one_div, div_le_div_iff₀ (zero_lt_one.trans_le hlam) hm₂_pos, one_mul, mul_comm]
  exact (div_le_iff₀ hm₁_pos).mp (hup_div hs₁.1 hs₂.2)

/-- Existence of ball-mass homogeneity parameters for `G.cantorLikeMeasure` on `G.limitSet`. -/
theorem isBallMassHomogeneousOn (G : CantorLikeStructure d c n a) :
    ∃ lam R₀ : ℝ, MeasureTheory.IsBallMassHomogeneousOn G.cantorLikeMeasure lam R₀ G.limitSet :=
  let ⟨lam, h⟩ := G.isBallMassHomogeneousOn_diam
  ⟨lam, Metric.diam G.baseSet, h⟩

private lemma nat_lt_two_pow : ∀ m : ℕ, m < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := nat_lt_two_pow m
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ]; omega

/-- Geometric ball-doubling ratio condition for `G.cantorLikeMeasure` on `G.limitSet` up to scale
$|J|$. -/
theorem isBallDoublingRatioOn_diam (G : CantorLikeStructure d c n a) :
    ∃ a₀ α β : ℝ,
      MeasureTheory.IsBallDoublingRatioOn G.cantorLikeMeasure a₀ α β
        (Metric.diam G.baseSet) G.limitSet := by
  let D : ℝ := Metric.diam G.baseSet
  have hD : 0 < D := G.diam_baseSet_pos
  have hlo_pos : 0 < ballMassLower G := ballMassLower_pos G
  have hup_pos : 0 < ballMassUpper G := zero_lt_one.trans_le (one_le_ballMassUpper G)
  obtain ⟨p, hp_gt⟩ := exists_nat_gt (ballMassUpper G / ballMassLower G)
  have h2p_gt : ballMassUpper G / ballMassLower G < (2 : ℝ) ^ p :=
    hp_gt.trans (by exact_mod_cast nat_lt_two_pow p)
  let a₀ : ℝ := G.cStar ^ (p + 1)
  have hcStar_lt1 : G.cStar < 1 := (G.cStar_le_c 1 le_rfl).trans_lt (G.c_lt_one 1 le_rfl)
  have ha₀_pos : 0 < a₀ := pow_pos G.cStar_pos (p + 1)
  have ha₀_lt1 : a₀ < 1 := pow_lt_one₀ G.cStar_pos.le hcStar_lt1 (Nat.succ_ne_zero p)
  have htend_cSup : Tendsto (fun m : ℕ ↦ G.cSup ^ (m + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one G.cSup_pos.le G.cSup_lt_one).mul_const G.cSup
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp (htend_cSup.eventually (eventually_le_nhds ha₀_pos))
  let Q : ℕ := q₀ + 1
  have hQ_le : G.cSup ^ Q ≤ a₀ := hq₀ q₀ le_rfl
  let α : ℝ := (ballMassLower G / ballMassUpper G) * (2 : ℝ) ^ p
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [div_mul_eq_mul_div, one_lt_div hup_pos]
    linarith [(div_lt_iff₀ hlo_pos).mp h2p_gt]
  let β : ℝ := max α ((ballMassUpper G / ballMassLower G) * (G.branchBound : ℝ) ^ Q)
  refine ⟨a₀, α, β, MeasureTheory.isBallDoublingRatioOn_iff_div.mpr
    ⟨ha₀_pos, ha₀_lt1, hα_gt1, le_max_left _ _, hD,
      fun x hx r hr0 hrD ↦ ball_pos_lt_top_of_le_diam G hx hr0 hrD.le,
      fun x hx r hr0 hrD ↦ ?_⟩⟩
  have har0 : 0 < a₀ * r := mul_pos ha₀_pos hr0
  have harD : a₀ * r ≤ D := (mul_lt_of_lt_one_left hr0 ha₀_lt1).le.trans hrD.le
  let k : ℕ := scaleLevel G r
  let j : ℕ := scaleLevel G (a₀ * r)
  obtain ⟨hk, hr_lo, hr_hi⟩ := scaleLevel_spec G hr0 hrD.le
  obtain ⟨hj, har_lo, har_hi⟩ := scaleLevel_spec G har0 harD
  have hanti := scaleProd_strictAnti (fun _ hm ↦ G.c_pos hm) G.c_lt_one
  have hj_ge : k + p + 1 ≤ j := by
    have hkeq : k - 1 + (p + 1) = k + p := by omega
    have hprod_ge : a₀ ≤ ∏ i ∈ Finset.Ioc (k - 1) (k - 1 + (p + 1)), c i := by
      have hle : (∏ _i ∈ Finset.Ioc (k - 1) (k - 1 + (p + 1)), G.cStar) ≤
          ∏ i ∈ Finset.Ioc (k - 1) (k - 1 + (p + 1)), c i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ G.cStar_pos.le)
          (fun i hi ↦ G.cStar_le_c i (by rw [Finset.mem_Ioc] at hi; omega))
      exact (by simp [a₀] : a₀ = _).trans_le hle
    have hsp_ge : a₀ * scaleProd c (k - 1) ≤ scaleProd c (k + p) := by
      rw [← hkeq, scaleProd_add, mul_comm]
      exact mul_le_mul_of_nonneg_left hprod_ge (scaleProd_pos (fun _ hm ↦ G.c_pos hm) (k - 1)).le
    have hlt_sp : scaleProd c j * D < scaleProd c (k + p) * D := by
      calc scaleProd c j * D
        _ < a₀ * r := har_lo
        _ ≤ (a₀ * scaleProd c (k - 1)) * D :=
            (mul_le_mul_of_nonneg_left hr_hi ha₀_pos.le).trans_eq (by ring)
        _ ≤ scaleProd c (k + p) * D := mul_le_mul_of_nonneg_right hsp_ge hD.le
    by_contra hnot
    exact (lt_of_mul_lt_mul_right hlt_sp hD.le).not_ge (hanti.antitone (by omega))
  have hj_le : j ≤ k + Q := by
    have hsp_le : scaleProd c (k + Q) ≤ scaleProd c k * a₀ := by
      rw [scaleProd_add]
      exact mul_le_mul_of_nonneg_left ((prod_c_Ioc_le_pow_cSup G k Q).trans hQ_le)
        (scaleProd_pos (fun _ hm ↦ G.c_pos hm) k).le
    have hlt_sp : scaleProd c (k + Q) * D < scaleProd c (j - 1) * D := by
      calc scaleProd c (k + Q) * D
        _ ≤ a₀ * (scaleProd c k * D) :=
            (mul_le_mul_of_nonneg_right hsp_le hD.le).trans_eq (by ring)
        _ < a₀ * r := mul_lt_mul_of_pos_left hr_lo ha₀_pos
        _ ≤ scaleProd c (j - 1) * D := har_hi
    by_contra hnot
    exact (lt_of_mul_lt_mul_right hlt_sp hD.le).not_ge (hanti.antitone (by omega))
  have hs_r := measureReal_ball_sandwich_of_mem_Ioc G hx hk hr_lo hr_hi
  have hs_ar := measureReal_ball_sandwich_of_mem_Ioc G hx hj har_lo har_hi
  have hwk_pos : (0 : ℝ) < wordCount n k := by exact_mod_cast wordCount_pos G.two_le_n k
  have hwj_pos : (0 : ℝ) < wordCount n j := by exact_mod_cast wordCount_pos G.two_le_n j
  have hmar_pos : 0 < G.cantorLikeMeasure.real (Metric.ball x (a₀ * r)) :=
    (mul_pos hlo_pos (inv_pos.mpr hwj_pos)).trans_le hs_ar.1
  let l : ℕ := j - k
  have hjk : k + l = j := by omega
  have hwc_ge : (2 : ℝ) ^ p * (wordCount n k : ℝ) ≤ (wordCount n j : ℝ) := by
    have hpl : 2 ^ p ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hprod : 2 ^ p * wordCount n k ≤ wordCount n j := by
      rw [← hjk, wordCount_add, mul_comm (2 ^ p)]
      exact Nat.mul_le_mul_left _ (hpl.trans (pow_two_le_prod_n_Ioc G k l))
    exact_mod_cast hprod
  have hwc_le : (wordCount n j : ℝ) ≤ (G.branchBound : ℝ) ^ Q * (wordCount n k : ℝ) := by
    have hpl : G.branchBound ^ l ≤ G.branchBound ^ Q :=
      Nat.pow_le_pow_right (by linarith [G.two_le_branchBound]) (by omega)
    have hprod : wordCount n j ≤ G.branchBound ^ Q * wordCount n k := by
      rw [← hjk, wordCount_add, mul_comm (G.branchBound ^ Q)]
      exact Nat.mul_le_mul_left _ ((prod_n_Ioc_le_pow_branchBound G k l).trans hpl)
    exact_mod_cast hprod
  constructor
  · rw [le_div_iff₀ hmar_pos]
    have hstep : (2 : ℝ) ^ p * (wordCount n j : ℝ)⁻¹ ≤ (wordCount n k : ℝ)⁻¹ := by
      rw [mul_inv_le_iff₀ hwj_pos, le_inv_mul_iff₀' hwk_pos]
      linarith [hwc_ge]
    calc α * G.cantorLikeMeasure.real (Metric.ball x (a₀ * r))
      _ ≤ α * (ballMassUpper G * (wordCount n j : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hs_ar.2 (zero_lt_one.trans hα_gt1).le
      _ = ballMassLower G * ((2 : ℝ) ^ p * (wordCount n j : ℝ)⁻¹) := by
          dsimp [α]; field_simp [hup_pos.ne']
      _ ≤ ballMassLower G * (wordCount n k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hstep hlo_pos.le
      _ ≤ G.cantorLikeMeasure.real (Metric.ball x r) := hs_r.1
  · refine ((div_le_iff₀ hmar_pos).mpr ?_).trans (le_max_right _ _)
    have hstep : (wordCount n k : ℝ)⁻¹ ≤ (G.branchBound : ℝ) ^ Q * (wordCount n j : ℝ)⁻¹ := by
      rw [le_mul_inv_iff₀ hwj_pos, inv_mul_le_iff₀' hwk_pos]
      linarith [hwc_le]
    calc G.cantorLikeMeasure.real (Metric.ball x r)
      _ ≤ ballMassUpper G * ((G.branchBound : ℝ) ^ Q * (wordCount n j : ℝ)⁻¹) :=
          hs_r.2.trans (mul_le_mul_of_nonneg_left hstep hup_pos.le)
      _ = ((ballMassUpper G / ballMassLower G) * (G.branchBound : ℝ) ^ Q) *
            (ballMassLower G * (wordCount n j : ℝ)⁻¹) := by field_simp [hlo_pos.ne']
      _ ≤ ((ballMassUpper G / ballMassLower G) * (G.branchBound : ℝ) ^ Q) *
            G.cantorLikeMeasure.real (Metric.ball x (a₀ * r)) :=
          mul_le_mul_of_nonneg_left hs_ar.1 (by positivity)

/-- Existence of geometric ball-doubling ratio parameters for `G.cantorLikeMeasure` on
`G.limitSet`. -/
theorem isBallDoublingRatioOn (G : CantorLikeStructure d c n a) :
    ∃ a₀ α β R₀ : ℝ,
      MeasureTheory.IsBallDoublingRatioOn G.cantorLikeMeasure a₀ α β R₀ G.limitSet :=
  let ⟨a₀, α, β, h⟩ := G.isBallDoublingRatioOn_diam
  ⟨a₀, α, β, Metric.diam G.baseSet, h⟩

/-- Logarithmic scale-function property for `G.scaleFun` and `G.cantorLikeMeasure` on `G.limitSet`
up to scale $\varepsilon = |J|$. -/
theorem isScaleFunctionOn_diam (G : CantorLikeStructure d c n a) :
    ∃ c_err : ℝ,
      MeasureTheory.IsScaleFunctionOn G.cantorLikeMeasure G.limitSet G.scaleFun
        (Metric.diam G.baseSet) c_err := by
  let D : ℝ := Metric.diam G.baseSet
  have hD : 0 < D := G.diam_baseSet_pos
  obtain ⟨m, M, hm_pos, hbd⟩ := G.exists_scaleFun_bounds
  have hcStar_lt1 : G.cStar < 1 := (G.cStar_le_c 1 le_rfl).trans_lt (G.c_lt_one 1 le_rfl)
  have hlog_cStar_pos : 0 < -Real.log G.cStar := neg_pos.mpr (Real.log_neg G.cStar_pos hcStar_lt1)
  let err₁ : ℝ := M * (|Real.log D| + (-Real.log G.cStar))
  let err₂ : ℝ := max |Real.log (ballMassLower G)| |Real.log (ballMassUpper G)|
  have hM_pos : 0 < M := hm_pos.trans_le ((hbd 1).1.trans (hbd 1).2)
  have hcerr_nn : 0 ≤ err₁ + err₂ := add_nonneg
    (mul_nonneg hM_pos.le (add_nonneg (abs_nonneg _) hlog_cStar_pos.le))
    ((abs_nonneg _).trans (le_max_left _ _))
  refine ⟨err₁ + err₂, hD, hcerr_nn, ⟨m, M, hm_pos, fun r _ _ ↦ hbd r⟩,
    fun x hx r hr0 hrD ↦ ball_pos_lt_top_of_le_diam G hx hr0 hrD.le,
    fun x hx r hr0 hrD ↦ ?_⟩
  let k : ℕ := scaleLevel G r
  obtain ⟨hk, hr_lo, hr_hi⟩ := scaleLevel_spec G hr0 hrD.le
  have hδk_pos : 0 < scaleProd c k := scaleProd_pos (fun _ hm ↦ G.c_pos hm) k
  have hδk_lt1 : scaleProd c k < 1 :=
    (scaleProd_le_pow (fun _ hm ↦ G.c_pos hm) (fun _ hm ↦ G.c_le_cSup hm) k).trans_lt
      (pow_lt_one₀ G.cSup_pos.le G.cSup_lt_one (by omega))
  have hh_mul : G.scaleFun r * Real.log (scaleProd c k) = -Real.log (wordCount n k : ℝ) := by
    change (Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k))) *
      Real.log (scaleProd c k) = _
    rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ (Real.log_neg hδk_pos hδk_lt1).ne]
  have hr_hi_cStar : r ≤ (scaleProd c k / G.cStar) * D := by
    have hkeq : k - 1 + 1 = k := by omega
    have h1 : scaleProd c (k - 1) * G.cStar ≤ scaleProd c k := by
      rw [← hkeq, scaleProd_succ]
      exact mul_le_mul_of_nonneg_left (G.cStar_le_c (k - 1 + 1) (by omega))
        (scaleProd_pos (fun _ hm ↦ G.c_pos hm) (k - 1)).le
    exact hr_hi.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ G.cStar_pos).mpr h1) hD.le)
  have hlog_lo : Real.log D ≤ Real.log r - Real.log (scaleProd c k) := by
    have h := (Real.log_lt_log_iff (mul_pos hδk_pos hD) hr0).mpr hr_lo
    rw [Real.log_mul hδk_pos.ne' hD.ne'] at h; linarith
  have hlog_hi : Real.log r - Real.log (scaleProd c k) ≤ Real.log D - Real.log G.cStar := by
    have h := Real.log_le_log hr0 hr_hi_cStar
    rw [Real.log_mul (div_pos hδk_pos G.cStar_pos).ne' hD.ne',
      Real.log_div hδk_pos.ne' G.cStar_pos.ne'] at h; linarith
  have habs_r : |Real.log r - Real.log (scaleProd c k)| ≤ |Real.log D| + (-Real.log G.cStar) :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log D)], by linarith [le_abs_self (Real.log D)]⟩
  have hterm₁ : |G.scaleFun r * Real.log r - (-Real.log (wordCount n k : ℝ))| ≤ err₁ := by
    rw [← hh_mul, ← mul_sub, abs_mul, abs_of_pos (hm_pos.trans_le (hbd r).1)]
    exact mul_le_mul (hbd r).2 habs_r (abs_nonneg _) hM_pos.le
  have hs := measureReal_ball_sandwich_of_mem_Ioc G hx hk hr_lo hr_hi
  have hwk_pos : (0 : ℝ) < wordCount n k := by exact_mod_cast wordCount_pos G.two_le_n k
  have hm_pos_r : 0 < G.cantorLikeMeasure.real (Metric.ball x r) :=
    (mul_pos (ballMassLower_pos G) (inv_pos.mpr hwk_pos)).trans_le hs.1
  have hlog_m_lo : Real.log (ballMassLower G) - Real.log (wordCount n k : ℝ) ≤
      Real.log (G.cantorLikeMeasure.real (Metric.ball x r)) := by
    have h := Real.log_le_log (mul_pos (ballMassLower_pos G) (inv_pos.mpr hwk_pos)) hs.1
    rwa [Real.log_mul (ballMassLower_pos G).ne' (inv_pos.mpr hwk_pos).ne', Real.log_inv,
      ← sub_eq_add_neg] at h
  have hlog_m_hi : Real.log (G.cantorLikeMeasure.real (Metric.ball x r)) ≤
      Real.log (ballMassUpper G) - Real.log (wordCount n k : ℝ) := by
    have hup_pos : 0 < ballMassUpper G := zero_lt_one.trans_le (one_le_ballMassUpper G)
    have h := Real.log_le_log hm_pos_r hs.2
    rwa [Real.log_mul hup_pos.ne' (inv_pos.mpr hwk_pos).ne', Real.log_inv,
      ← sub_eq_add_neg] at h
  have hterm₂ : |(-Real.log (wordCount n k : ℝ)) -
      Real.log (G.cantorLikeMeasure.real (Metric.ball x r))| ≤ err₂ := by
    rw [abs_sub_comm, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log (ballMassLower G)),
      le_max_left |Real.log (ballMassLower G)| |Real.log (ballMassUpper G)|],
      by linarith [le_abs_self (Real.log (ballMassUpper G)),
        le_max_right |Real.log (ballMassLower G)| |Real.log (ballMassUpper G)|]⟩
  exact (abs_sub_le (G.scaleFun r * Real.log r) (-Real.log (wordCount n k : ℝ))
    (Real.log (G.cantorLikeMeasure.real (Metric.ball x r)))).trans (add_le_add hterm₁ hterm₂)

/-- Existence of scale-function parameters for `G.scaleFun` and `G.cantorLikeMeasure` on
`G.limitSet`. -/
theorem isScaleFunctionOn (G : CantorLikeStructure d c n a) :
    ∃ ε c_err : ℝ,
      MeasureTheory.IsScaleFunctionOn G.cantorLikeMeasure G.limitSet G.scaleFun ε c_err :=
  let ⟨c_err, h⟩ := G.isScaleFunctionOn_diam
  ⟨Metric.diam G.baseSet, c_err, h⟩

end CantorLikeStructure

/-- Scale-function representation theorem for Cantor-like sets: every Cantor-like set
$E \in \mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ carries a finite Borel measure $\mu$ supported on
$\overline{E}$ satisfying ball-mass homogeneity, two-sided geometric ball-doubling ratios, and the
logarithmic scale-function bound with $h(r) = \log N_k / (-\log \delta_k)$ on
$(\delta_k |J|, \delta_{k-1} |J|]$ for all $k \ge 1$. -/
theorem proposition3_cantorLike {d : ℕ} {J E : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℕ → ℝ} {n : ℕ → ℕ} {a : ℕ → ℝ} (hE : IsCantorLikeSet J c n a E) :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))),
      IsFiniteMeasure μ ∧
      μ (closure E)ᶜ = 0 ∧
      ∃ (lam R₀ a₀ α β ε c_err : ℝ) (h : ℝ → ℝ),
        MeasureTheory.IsBallMassHomogeneousOn μ lam R₀ E ∧
        MeasureTheory.IsBallDoublingRatioOn μ a₀ α β R₀ E ∧
        MeasureTheory.IsScaleFunctionOn μ E h ε c_err ∧
        ∀ k ≥ 1, ∀ r : ℝ,
          scaleProd c k * Metric.diam J < r →
          r ≤ scaleProd c (k - 1) * Metric.diam J →
          h r = Real.log (wordCount n k : ℝ) / (-Real.log (scaleProd c k)) := by
  rw [isCantorLikeSet_iff] at hE
  obtain ⟨G, rfl, rfl⟩ := hE
  obtain ⟨lam, hhom⟩ := G.isBallMassHomogeneousOn_diam
  obtain ⟨a₀, α, β, hdoub⟩ := G.isBallDoublingRatioOn_diam
  obtain ⟨c_err, hscale⟩ := G.isScaleFunctionOn_diam
  exact ⟨G.cantorLikeMeasure, inferInstance, G.cantorLikeMeasure_compl_closure,
    lam, Metric.diam G.baseSet, a₀, α, β, Metric.diam G.baseSet, c_err, G.scaleFun,
    hhom, hdoub, hscale, fun _ hk _ hlo hhi ↦ G.scaleFun_eq_of_mem_Ioc hk hlo hhi⟩

/-! ### Concrete Intended-Domain Evaluation on the Planar Four-Corner Cantor Set -/

private lemma wordCount_const (m : ℕ) : ∀ k : ℕ, wordCount (fun _ ↦ m) k = m ^ k
  | 0 => by simp
  | k + 1 => by rw [wordCount_succ, wordCount_const m k, pow_succ]

private lemma scaleProd_const (q : ℝ) : ∀ k : ℕ, scaleProd (fun _ ↦ q) k = q ^ k
  | 0 => by simp
  | k + 1 => by rw [scaleProd_succ, scaleProd_const q k, pow_succ]

/-- On the planar four-corner Cantor-like structure in $\mathbb{R}^2$ ($n_k = 4$, $c_k = 1/3$,
$a_k = 0$), the scale function evaluates identically to $\log 4 / \log 3$ on $(0, |J|]$. -/
theorem scaleFun_planarFourCorner_eq {r : ℝ} (hr0 : 0 < r)
    (hrD : r ≤ Metric.diam planarFourCornerCantorLikeStructure.baseSet) :
    planarFourCornerCantorLikeStructure.scaleFun r = Real.log 4 / Real.log 3 := by
  obtain ⟨k, hk, hlo, hhi⟩ :=
    planarFourCornerCantorLikeStructure.exists_mem_Ioc_scaleProd_mul_diam hr0 hrD
  rw [planarFourCornerCantorLikeStructure.scaleFun_eq_of_mem_Ioc hk hlo hhi,
    wordCount_const 4 k, scaleProd_const (1 / 3 : ℝ) k]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow, Real.log_inv,
    mul_neg, neg_neg, mul_div_mul_left _ _ hk_ne]

end ScaleFunctionAndProp3

end Papers.arxiv_2407_14837

end
