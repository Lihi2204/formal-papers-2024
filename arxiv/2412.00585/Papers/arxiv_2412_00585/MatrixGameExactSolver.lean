module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2412_00585.Basic
public import Papers.arxiv_2412_00585.PrimalDualProxBundle
public import Papers.arxiv_2412_00585.PrimalDualSubgradient
public import Papers.arxiv_2412_00585.SaddlePointBasic

import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Data.Finset.Card

/-!
# Regularized Matrix Game, Exact Simplex-`ℓ_∞` Solver, and Non-Vacuity Witnesses

Formalizes the `\ell_\infty`-regularized matrix game on unit simplices, its subgradient and
supergradient oracles and primal/dual envelope formulas, the exact sorted prefix-average solver for
`\min_{x \in \Delta_n} \{ z^\top x + \gamma \|x\|_\infty \}`, and concrete non-degenerate joint
non-vacuity witnesses for both the CNCO and SPP frameworks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_00585.linfNorm`, `Papers.arxiv_2412_00585.simplexLinfObj`,
  `Papers.arxiv_2412_00585.sortedPrefixAvg`, `Papers.arxiv_2412_00585.exactStopIdx`,
  `Papers.arxiv_2412_00585.exactSimplexSol`: `\ell_\infty` norm, subproblem objective, sorted
  prefix averages `S_j`, stopping index `j^*`, and candidate solution `\hat x`.
* `Papers.arxiv_2412_00585.sortedPrefixAvg_succ_eq`,
  `Papers.arxiv_2412_00585.sortedPrefixAvg_sub_succ_eq`,
  `Papers.arxiv_2412_00585.sortedPrefixAvg_unimodal`,
  `Papers.arxiv_2412_00585.sortedPrefixAvg_exactStopIdx_le`,
  `Papers.arxiv_2412_00585.exactSimplexSol_mem_stdSimplex`,
  `Papers.arxiv_2412_00585.simplexLinfObj_exactSimplexSol`,
  `Papers.arxiv_2412_00585.isMinOn_exactSimplexSol`: exactness of Algorithm `alg:Sj` and
  Proposition `prop:exact`.
* `Papers.arxiv_2412_00585.regMatrixGameF`, `Papers.arxiv_2412_00585.simplexIndicator`,
  `Papers.arxiv_2412_00585.activeMaxCoords`, `Papers.arxiv_2412_00585.linfUniformSubgrad`,
  `Papers.arxiv_2412_00585.matMulVecLp`, `Papers.arxiv_2412_00585.regMatrixGameFx'`,
  `Papers.arxiv_2412_00585.regMatrixGameFy'`, `Papers.arxiv_2412_00585.regMatrixGameMx`,
  `Papers.arxiv_2412_00585.regMatrixGameMy`: regularized matrix game and first-order oracles.
* `Papers.arxiv_2412_00585.linfUniformSubgrad_subgrad_on_nonneg`,
  `Papers.arxiv_2412_00585.norm_linfUniformSubgrad_le_one`,
  `Papers.arxiv_2412_00585.isSppOracle_regMatrixGame`,
  `Papers.arxiv_2412_00585.sppPrimalVal_regMatrixGame`,
  `Papers.arxiv_2412_00585.sppDualVal_regMatrixGame`: SPP oracle verification (`D = 2`) and
  closed-form primal/dual envelope evaluations.
* `Papers.arxiv_2412_00585.matchingPenniesRegWitness`,
  `Papers.arxiv_2412_00585.cncoAbsIntervalWitness`: concrete non-degenerate joint non-vacuity
  witnesses for the SPP and CNCO theorems.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`):

* Section 5, `\label{def:fz}`: `regMatrixGameF`,
  `simplexIndicator`, `activeMaxCoords`, `linfUniformSubgrad`, `regMatrixGameFx'`,
  `regMatrixGameFy'`, `regMatrixGameMx`, `regMatrixGameMy`, `isSppOracle_regMatrixGame`,
  `sppPrimalVal_regMatrixGame`, `sppDualVal_regMatrixGame`.
* Appendix D, `\label{alg:Sj}`: `sortedPrefixAvg`, `exactStopIdx`,
  `exactSimplexSol`, `sortedPrefixAvg_succ_eq`, `sortedPrefixAvg_sub_succ_eq`,
  `sortedPrefixAvg_unimodal`, `isMinOn_exactSimplexSol`.

## Formalization Notes

* In `\label{eq:infnorm}`, the subdifferential of `\|\cdot\|_\infty` is written without sign
  factors `\mathrm{sgn}(x_j)` on the active coordinates; that formula is exact on the nonnegative
  orthant (and in particular on the unit simplex `\Delta_n`), where
  `linfUniformSubgrad_subgrad_on_nonneg` establishes the subgradient inequality.
-/

public section

noncomputable section

open Set Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2412_00585

/-! ### The `ℓ_∞` norm on `EuclideanSpace ℝ (Fin n)` and simplex bounds -/

section LinfNorm

variable {n : ℕ} [NeZero n]

/-- The `\ell_\infty` norm `\|x\|_\infty = \max_i |x_i|` on `EuclideanSpace ℝ (Fin n)`. -/
def linfNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i|

/-- Defining formula for `linfNorm`. -/
theorem linfNorm_def (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| := by rfl

theorem abs_apply_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ linfNorm x :=
  Finset.le_sup' (fun j : Fin n ↦ |x j|) (Finset.mem_univ i)

theorem apply_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i ≤ linfNorm x :=
  (le_abs_self (x i)).trans (abs_apply_le_linfNorm x i)

theorem linfNorm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfNorm x :=
  (abs_nonneg (x 0)).trans (abs_apply_le_linfNorm x 0)

theorem linfNorm_le_iff {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    linfNorm x ≤ t ↔ ∀ i : Fin n, |x i| ≤ t := by
  rw [linfNorm_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

theorem linfNorm_add_le (x y : EuclideanSpace ℝ (Fin n)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  rw [linfNorm_le_iff]
  intro i
  exact (abs_add_le (x i) (y i)).trans
    (add_le_add (abs_apply_le_linfNorm x i) (abs_apply_le_linfNorm y i))

theorem linfNorm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm (c • x) = |c| * linfNorm x := by
  apply le_antisymm
  · rw [linfNorm_le_iff]
    intro i
    calc |(c • x) i| = |c| * |x i| := abs_mul c (x i)
      _ ≤ |c| * linfNorm x := mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm x i) (abs_nonneg c)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ |x j|)
    have hle : |c * x i| ≤ linfNorm (c • x) := abs_apply_le_linfNorm (c • x) i
    rwa [abs_mul, ← hi] at hle

theorem linfNorm_le_norm (x : EuclideanSpace ℝ (Fin n)) : linfNorm x ≤ ‖x‖ :=
  linfNorm_le_iff.mpr fun i ↦ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem abs_linfNorm_sub_le_norm (x y : EuclideanSpace ℝ (Fin n)) :
    |linfNorm x - linfNorm y| ≤ ‖x - y‖ := by
  have h1 : linfNorm x - linfNorm y ≤ linfNorm (x - y) := by
    have h := linfNorm_add_le (x - y) y; rw [sub_add_cancel] at h; linarith
  have h2 : linfNorm y - linfNorm x ≤ linfNorm (y - x) := by
    have h := linfNorm_add_le (y - x) x; rw [sub_add_cancel] at h; linarith
  have hsym : linfNorm (y - x) = linfNorm (x - y) := by
    rw [show y - x = (-1 : ℝ) • (x - y) by simp [neg_sub], linfNorm_smul]; simp
  rw [hsym] at h2
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans (linfNorm_le_norm (x - y))

theorem continuous_linfNorm : Continuous (linfNorm (n := n)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_linfNorm_sub_le_norm x y).continuous

theorem convexOn_linfNorm : ConvexOn ℝ Set.univ (linfNorm (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc linfNorm (a • x + b • y)
      ≤ linfNorm (a • x) + linfNorm (b • y) := linfNorm_add_le _ _
    _ = a * linfNorm x + b * linfNorm y := by
        rw [linfNorm_smul, linfNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem linfNorm_eq_sup_of_mem_stdSimplex {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i :=
  Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ abs_of_nonneg (hx.1 i)

theorem one_div_le_linfNorm_of_mem_stdSimplex {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    (1 : ℝ) / (n : ℝ) ≤ linfNorm x := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn]
  calc (1 : ℝ) = ∑ i : Fin n, x i := hx.2.symm
    _ ≤ ∑ _i : Fin n, linfNorm x := Finset.sum_le_sum fun i _ ↦ apply_le_linfNorm x i
    _ = linfNorm x * (n : ℝ) := by simp [mul_comm]

theorem linfNorm_le_one_of_mem_stdSimplex {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    linfNorm x ≤ 1 := by
  rw [linfNorm_le_iff]
  intro i
  rw [abs_of_nonneg (hx.1 i)]
  calc x i ≤ ∑ j : Fin n, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
    _ = 1 := hx.2

theorem norm_le_one_of_mem_stdSimplex {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        = ∑ i : Fin n, x i * x i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ∑ i : Fin n, x i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((apply_le_linfNorm x i).trans (linfNorm_le_one_of_mem_stdSimplex hx)) (hx.1 i)
      _ = 1 := by simpa only [mul_one] using hx.2
  nlinarith [norm_nonneg x]

theorem norm_sub_sq_le_two_of_mem_stdSimplex {x u : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Optimization.stdSimplex (Fin n)) (hu : u ∈ Optimization.stdSimplex (Fin n)) :
    ‖x - u‖ ^ 2 ≤ 2 := by
  have hinner : 0 ≤ ⟪x, u⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu.1 i) (hx.1 i)
  have hx1 := norm_le_one_of_mem_stdSimplex hx
  have hu1 := norm_le_one_of_mem_stdSimplex hu
  rw [norm_sub_sq_real]
  nlinarith [norm_nonneg x, norm_nonneg u]

/-! ### Exact sorted prefix-average solver (Appendix D, `prop:exact`, `alg:Sj`) -/

/-- Subproblem objective `f_z(x) = z^\top x + \gamma \|x\|_\infty`. -/
def simplexLinfObj (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪z, x⟫ + γ * linfNorm x

/-- Defining formula for `simplexLinfObj`. -/
theorem simplexLinfObj_def (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    simplexLinfObj z γ x = ⟪z, x⟫ + γ * linfNorm x := by rfl

/-- Sorted prefix average `S_{k+1} = (\gamma + \sum_{i \le k} z_{(i)}) / (k + 1)`. -/
def sortedPrefixAvg (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (k : Fin n) : ℝ :=
  (γ + ∑ i ∈ Finset.Iic k, z (Tuple.sort (fun r ↦ z r) i)) / ((k.1 : ℝ) + 1)

omit [NeZero n] in
/-- Defining formula for `sortedPrefixAvg`. -/
theorem sortedPrefixAvg_def (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (k : Fin n) :
    sortedPrefixAvg z γ k =
      (γ + ∑ i ∈ Finset.Iic k, z (Tuple.sort (fun r ↦ z r) i)) / ((k.1 : ℝ) + 1) := by rfl

omit [NeZero n] in
private lemma finset_Iic_succ_eq {k : Fin n} (hk : k.1 + 1 < n) :
    Finset.Iic (⟨k.1 + 1, hk⟩ : Fin n) = insert ⟨k.1 + 1, hk⟩ (Finset.Iic k) := by
  ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega

omit [NeZero n] in
/-- Recurrence `(k + 2) S_{k+1} = (k + 1) S_k + z_{(k+1)}`. -/
theorem sortedPrefixAvg_succ_eq (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {k : Fin n} (hk : k.1 + 1 < n) :
    ((k.1 : ℝ) + 2) * sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩ =
      ((k.1 : ℝ) + 1) * sortedPrefixAvg z γ k + z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk⟩) := by
  rw [sortedPrefixAvg_def, sortedPrefixAvg_def, finset_Iic_succ_eq hk]
  have hnot : (⟨k.1 + 1, hk⟩ : Fin n) ∉ Finset.Iic k := by
    simp only [Finset.mem_Iic, Fin.le_def]; omega
  rw [Finset.sum_insert hnot]
  have h1 : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k.1 : ℝ) + 2) ≠ 0 := by positivity
  have hcast : ((k.1 + 1 : ℕ) : ℝ) + 1 = (k.1 : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  field_simp [h1, h2]
  ring

omit [NeZero n] in
/-- Difference identity `S_k - S_{k+1} = (S_k - z_{(k+1)}) / (k + 2)`. -/
theorem sortedPrefixAvg_sub_succ_eq (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {k : Fin n} (hk : k.1 + 1 < n) :
    sortedPrefixAvg z γ k - sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩ =
      (sortedPrefixAvg z γ k - z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk⟩)) /
        ((k.1 : ℝ) + 2) := by
  have h2 : ((k.1 : ℝ) + 2) ≠ 0 := by positivity
  have hrec := sortedPrefixAvg_succ_eq z γ hk
  rw [eq_div_iff h2]
  linarith

private def exactStopSet (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun k : Fin n ↦
    if hk : k.1 + 1 < n then sortedPrefixAvg z γ k ≤ sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩
    else True

omit [NeZero n] in
private lemma mem_exactStopSet_iff {z : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {k : Fin n} :
    k ∈ exactStopSet z γ ↔
      if hk : k.1 + 1 < n then sortedPrefixAvg z γ k ≤ sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩
      else True := by
  classical
  simp only [exactStopSet, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma exactStopSet_nonempty (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (exactStopSet z γ).Nonempty := by
  refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, ?_⟩
  rw [mem_exactStopSet_iff]
  have hne : ¬ (n - 1 + 1 < n) := by have := NeZero.pos n; omega
  simp [hne]

/-- Stopping index `j^*` (0-indexed in `Fin n`) of the sorted prefix-average algorithm: the first
`k` with `S_k \le S_{k+1}`, or `n - 1` if no such `k < n - 1` exists. -/
def exactStopIdx (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : Fin n :=
  (exactStopSet z γ).min' (exactStopSet_nonempty z γ)

/-- Candidate minimizer `\hat x` assigning `1 / (k^* + 1)` to the `k^* + 1` smallest coordinates
of `z` and `0` to the remaining coordinates. -/
def exactSimplexSol (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if (Tuple.sort (fun r ↦ z r)).symm i ≤ exactStopIdx z γ then
      (1 : ℝ) / ((exactStopIdx z γ).1 + 1 : ℝ)
    else 0

/-- Defining formula for `exactSimplexSol`. -/
theorem exactSimplexSol_apply (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (i : Fin n) :
    exactSimplexSol z γ i =
      if (Tuple.sort (fun r ↦ z r)).symm i ≤ exactStopIdx z γ then
        (1 : ℝ) / ((exactStopIdx z γ).1 + 1 : ℝ)
      else 0 := by rfl

/-- Unimodality of `{S_k}`: strictly decreasing before `exactStopIdx z γ` and non-decreasing from
`exactStopIdx z γ` onward. -/
theorem sortedPrefixAvg_unimodal (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    (∀ (k : Fin n) (hk : k.1 + 1 < n), k < exactStopIdx z γ →
      sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩ < sortedPrefixAvg z γ k) ∧
    (∀ (k : Fin n) (hk : k.1 + 1 < n), exactStopIdx z γ ≤ k →
      sortedPrefixAvg z γ k ≤ sortedPrefixAvg z γ ⟨k.1 + 1, hk⟩) := by
  have hstep_prop : ∀ (k : Fin n) (hk1 : k.1 + 1 < n) (hk2 : k.1 + 2 < n),
      sortedPrefixAvg z γ k ≤ sortedPrefixAvg z γ ⟨k.1 + 1, hk1⟩ →
      sortedPrefixAvg z γ ⟨k.1 + 1, hk1⟩ ≤ sortedPrefixAvg z γ ⟨k.1 + 2, hk2⟩ := by
    intro k hk1 hk2 hle
    have hdiff1 := sortedPrefixAvg_sub_succ_eq z γ hk1
    have h2pos : (0 : ℝ) < (k.1 : ℝ) + 2 := by positivity
    have hSk_le_z1 : sortedPrefixAvg z γ k ≤ z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk1⟩) := by
      have hnonpos : (sortedPrefixAvg z γ k - z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk1⟩)) /
          ((k.1 : ℝ) + 2) ≤ 0 := by linarith
      rcases div_nonpos_iff.mp hnonpos with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hrec := sortedPrefixAvg_succ_eq z γ hk1
    have hSk1_le_z1 : sortedPrefixAvg z γ ⟨k.1 + 1, hk1⟩ ≤
        z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk1⟩) := by nlinarith
    have hz_mono : z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 1, hk1⟩) ≤
        z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 2, hk2⟩) :=
      Tuple.monotone_sort (fun r ↦ z r) (by simp only [Fin.le_def]; omega)
    have hdiff2 := sortedPrefixAvg_sub_succ_eq z γ (k := ⟨k.1 + 1, hk1⟩) hk2
    have h3pos : (0 : ℝ) < (((k.1 + 1 : ℕ) : ℝ) + 2) := by positivity
    have hdiv : (sortedPrefixAvg z γ ⟨k.1 + 1, hk1⟩ -
        z (Tuple.sort (fun r ↦ z r) ⟨k.1 + 2, hk2⟩)) / (((k.1 + 1 : ℕ) : ℝ) + 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h3pos)
    linarith
  constructor
  · intro k hk hlt
    by_contra hge
    push Not at hge
    have hmem : k ∈ exactStopSet z γ := by
      rw [mem_exactStopSet_iff]; simp only [hk, ↓reduceDIte]; exact hge
    exact not_lt_of_ge (Finset.min'_le _ k hmem) hlt
  · have haux : ∀ d (hk : (exactStopIdx z γ).1 + d + 1 < n),
        sortedPrefixAvg z γ ⟨(exactStopIdx z γ).1 + d, by omega⟩ ≤
          sortedPrefixAvg z γ ⟨(exactStopIdx z γ).1 + d + 1, hk⟩ := by
      intro d
      induction d with
      | zero =>
        intro h0
        have hmem := Finset.min'_mem _ (exactStopSet_nonempty z γ)
        change exactStopIdx z γ ∈ exactStopSet z γ at hmem
        rw [mem_exactStopSet_iff] at hmem
        simp only [h0, ↓reduceDIte] at hmem
        exact hmem
      | succ d ih =>
        intro h1
        have hprev := ih (by omega)
        exact hstep_prop ⟨(exactStopIdx z γ).1 + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          hprev
    intro k hk hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hle)
    have hd1 : (exactStopIdx z γ).1 + d + 1 < n := by omega
    have h := haux d hd1
    have h1 : (⟨(exactStopIdx z γ).1 + d, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    have h2 : (⟨(exactStopIdx z γ).1 + d + 1, hd1⟩ : Fin n) = ⟨k.1 + 1, hk⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [h1, h2] at h

/-- `exactStopIdx z γ` minimizes `sortedPrefixAvg z γ` over all `k : Fin n`. -/
theorem sortedPrefixAvg_exactStopIdx_le (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (k : Fin n) :
    sortedPrefixAvg z γ (exactStopIdx z γ) ≤ sortedPrefixAvg z γ k := by
  obtain ⟨hdec, hinc⟩ := sortedPrefixAvg_unimodal z γ
  rcases le_total k (exactStopIdx z γ) with hle | hge
  · have hleft : ∀ d (hk : k.1 + d ≤ (exactStopIdx z γ).1),
        sortedPrefixAvg z γ ⟨k.1 + d, by omega⟩ ≤ sortedPrefixAvg z γ k := by
      intro d
      induction d with
      | zero => intro _; exact le_of_eq (congrArg (sortedPrefixAvg z γ) (Fin.ext (Nat.add_zero _)))
      | succ d ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt : (⟨k.1 + d, by omega⟩ : Fin n) < exactStopIdx z γ :=
          Fin.lt_def.mpr (by dsimp; omega)
        exact (le_of_lt (hdec ⟨k.1 + d, by omega⟩ (by dsimp; omega) hlt)).trans hprev
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hle)
    have h := hleft d (by omega)
    have heq : (⟨k.1 + d, by omega⟩ : Fin n) = exactStopIdx z γ := Fin.ext (by dsimp; omega)
    rwa [heq] at h
  · have hright : ∀ d (hd : (exactStopIdx z γ).1 + d < n),
        sortedPrefixAvg z γ (exactStopIdx z γ) ≤
          sortedPrefixAvg z γ ⟨(exactStopIdx z γ).1 + d, hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        exact le_of_eq (congrArg (sortedPrefixAvg z γ) (Fin.ext (Nat.add_zero _).symm))
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hge' : exactStopIdx z γ ≤ ⟨(exactStopIdx z γ).1 + d, by omega⟩ :=
          Fin.le_def.mpr (by dsimp; omega)
        exact hprev.trans (hinc ⟨(exactStopIdx z γ).1 + d, by omega⟩ (by dsimp; omega) hge')
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hge)
    have h := hright d (by omega)
    have heq : (⟨(exactStopIdx z γ).1 + d, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rwa [heq] at h

theorem exactSimplexSol_mem_stdSimplex (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    exactSimplexSol z γ ∈ Optimization.stdSimplex (Fin n) := by
  set σ := Tuple.sort (fun r ↦ z r)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [exactSimplexSol_apply]; split_ifs <;> positivity
  · rw [← Equiv.sum_comp σ]
    have hterm : ∀ r : Fin n, exactSimplexSol z γ (σ r) =
        if r ≤ exactStopIdx z γ then (1 : ℝ) / ((exactStopIdx z γ).1 + 1 : ℝ) else 0 := fun r ↦ by
      rw [exactSimplexSol_apply]; simp only [σ, Equiv.symm_apply_apply]
    simp only [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun r : Fin n ↦ r ≤ exactStopIdx z γ) =
        Finset.Iic (exactStopIdx z γ) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [hfilt, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (by positivity)

theorem linfNorm_exactSimplexSol (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    linfNorm (exactSimplexSol z γ) = (1 : ℝ) / ((exactStopIdx z γ).1 + 1 : ℝ) := by
  set σ := Tuple.sort (fun r ↦ z r)
  apply le_antisymm
  · rw [linfNorm_le_iff]
    intro i
    rw [exactSimplexSol_apply]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  · have h0 : |exactSimplexSol z γ (σ 0)| ≤ linfNorm (exactSimplexSol z γ) :=
      abs_apply_le_linfNorm _ (σ 0)
    rw [exactSimplexSol_apply] at h0
    simp only [σ, Equiv.symm_apply_apply, Fin.zero_le, ↓reduceIte] at h0
    rwa [abs_of_nonneg (by positivity)] at h0

/-- Objective evaluation `f_z(\hat x) = S_{j^*}`. -/
theorem simplexLinfObj_exactSimplexSol (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    simplexLinfObj z γ (exactSimplexSol z γ) = sortedPrefixAvg z γ (exactStopIdx z γ) := by
  set σ := Tuple.sort (fun r ↦ z r)
  rw [simplexLinfObj_def, linfNorm_exactSimplexSol, sortedPrefixAvg_def, PiLp.inner_apply,
    ← Equiv.sum_comp σ]
  have hterm : ∀ r : Fin n, exactSimplexSol z γ (σ r) * z (σ r) =
      if r ≤ exactStopIdx z γ then ((1 : ℝ) / ((exactStopIdx z γ).1 + 1 : ℝ)) * z (σ r)
      else 0 := fun r ↦ by
    rw [exactSimplexSol_apply]; simp only [σ, Equiv.symm_apply_apply]; split_ifs <;> simp
  simp only [RCLike.inner_apply, conj_trivial, hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun r : Fin n ↦ r ≤ exactStopIdx z γ) =
      Finset.Iic (exactStopIdx z γ) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  rw [hfilt, ← Finset.mul_sum]
  ring

/-- **Proposition D.1 and Algorithm 6**:
`\hat x = exactSimplexSol z γ` globally minimizes `f_z(x) = z^\top x + \gamma \|x\|_\infty`
over the unit simplex `\Delta_n`. -/
theorem isMinOn_exactSimplexSol (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    IsMinOn (simplexLinfObj z γ) (Optimization.stdSimplex (Fin n)) (exactSimplexSol z γ) := by
  intro x hx
  change simplexLinfObj z γ (exactSimplexSol z γ) ≤ simplexLinfObj z γ x
  rw [simplexLinfObj_exactSimplexSol, simplexLinfObj_def, PiLp.inner_apply]
  set σ := Tuple.sort (fun r ↦ z r)
  set z' : Fin n → ℝ := fun r ↦ z (σ r)
  set x' : Fin n → ℝ := fun r ↦ x (σ r)
  set t : ℝ := linfNorm x
  have hmono : Monotone z' := Tuple.monotone_sort (fun r ↦ z r)
  have hx'_nn : ∀ r, 0 ≤ x' r := fun r ↦ hx.1 (σ r)
  have hx'_le : ∀ r, x' r ≤ t := fun r ↦ apply_le_linfNorm x (σ r)
  have hx'_sum : ∑ r : Fin n, x' r = 1 := by
    change ∑ r : Fin n, x (σ r) = 1; rw [Equiv.sum_comp σ]; exact hx.2
  have hinner_eq : ∑ i : Fin n, inner ℝ (z i) (x i) = ∑ r : Fin n, x' r * z' r := by
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [RCLike.inner_apply, x', z']
  rw [hinner_eq]
  have ht_lo : (1 : ℝ) / (n : ℝ) ≤ t := one_div_le_linfNorm_of_mem_stdSimplex hx
  have ht_hi : t ≤ 1 := linfNorm_le_one_of_mem_stdSimplex hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  rcases eq_or_lt_of_le ht_hi with ht_one | ht_lt_one
  · have hS0 := sortedPrefixAvg_exactStopIdx_le z γ 0
    have hS0_eq : sortedPrefixAvg z γ 0 = γ + z' 0 := by
      rw [sortedPrefixAvg_def]
      have hIic0 : Finset.Iic (0 : Fin n) = {0} := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        change r.1 ≤ 0 ↔ r.1 = 0; omega
      rw [hIic0, Finset.sum_singleton]; simp [z', σ]
    have hsum_ge : z' 0 ≤ ∑ r : Fin n, x' r * z' r := by
      calc z' 0 = (∑ r : Fin n, x' r) * z' 0 := by rw [hx'_sum, one_mul]
        _ = ∑ r : Fin n, x' r * z' 0 := Finset.sum_mul _ _ _
        _ ≤ ∑ r : Fin n, x' r * z' r := Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hmono (Fin.zero_le r)) (hx'_nn r)
    rw [ht_one, mul_one]; linarith
  · rcases eq_or_lt_of_le ht_lo with ht_inv | ht_gt_inv
    · set klast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      have hSlast := sortedPrefixAvg_exactStopIdx_le z γ klast
      have hIic_all : Finset.Iic klast = Finset.univ := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, klast]; omega
      have hx'_eq : ∀ r : Fin n, x' r = t := fun r ↦ by
        by_contra hne
        have hlt : x' r < t := lt_of_le_of_ne (hx'_le r) hne
        have hstrict : ∑ i : Fin n, x' i < ∑ _i : Fin n, t :=
          Finset.sum_lt_sum (fun i _ ↦ hx'_le i) ⟨r, Finset.mem_univ r, hlt⟩
        have hsum_t : ∑ _i : Fin n, t = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ht_inv]
          field_simp [ne_of_gt hn_pos]
        linarith
      have hSlast_eq : sortedPrefixAvg z γ klast = (∑ r : Fin n, x' r * z' r) + γ * t := by
        rw [sortedPrefixAvg_def, hIic_all]
        have hcast : ((klast.1 : ℝ) + 1) = (n : ℝ) := by
          have hn1 : 1 ≤ n := NeZero.pos n
          simp only [klast, Nat.cast_sub hn1, Nat.cast_one]; ring
        rw [hcast]
        simp only [hx'_eq, ← Finset.mul_sum, ← ht_inv]
        change (γ + ∑ r : Fin n, z' r) / (n : ℝ) = (1 / (n : ℝ)) * (∑ r : Fin n, z' r) +
          γ * (1 / (n : ℝ))
        ring
      linarith
    · set m : ℕ := ⌊1 / t⌋₊
      have h1_lt : (1 : ℝ) < 1 / t := (one_lt_div ht_pos).mpr ht_lt_one
      have hlt_n : 1 / t < (n : ℝ) := (div_lt_iff₀ ht_pos).mpr (by
        have := (div_lt_iff₀ hn_pos).mp ht_gt_inv; linarith)
      have hm_ge1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast le_of_lt h1_lt)
      have hm_le_inv : (m : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
      have hinv_lt_m1 : 1 / t < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
      have hm_lt_n : m < n := by exact_mod_cast lt_of_le_of_lt hm_le_inv hlt_n
      have hmt_le : (m : ℝ) * t ≤ 1 := (le_div_iff₀ ht_pos).mp hm_le_inv
      have h1_lt_m1t : 1 < ((m : ℝ) + 1) * t := (div_lt_iff₀ ht_pos).mp hinv_lt_m1
      set k₁ : Fin n := ⟨m - 1, by omega⟩
      set k₂ : Fin n := ⟨m, hm_lt_n⟩
      have hk₁_cast : ((k₁.1 : ℝ) + 1) = (m : ℝ) := by
        simp only [k₁, Nat.cast_sub hm_ge1, Nat.cast_one]; ring
      have hk₂_cast : ((k₂.1 : ℝ) + 1) = (m : ℝ) + 1 := by simp [k₂]
      set α : ℝ := (m : ℝ) * (((m : ℝ) + 1) * t - 1)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      have hα_nn : 0 ≤ α := mul_nonneg (le_of_lt hm_pos) (by linarith)
      have h1α_nn : 0 ≤ 1 - α := by
        have hid : 1 - α = ((m : ℝ) + 1) * (1 - (m : ℝ) * t) := by dsimp only [α]; ring
        rw [hid]; exact mul_nonneg (by positivity) (by linarith)
      set w : Fin n → ℝ := fun r ↦
        if r < k₂ then t else if r = k₂ then 1 - (m : ℝ) * t else 0
      have hw_sum : ∑ r : Fin n, w r = 1 := by
        have hlt_eq : Finset.univ.filter (fun r : Fin n ↦ r < k₂) = Finset.Iic k₁ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
            Fin.lt_def, Fin.le_def, k₁, k₂]; omega
        have hadd : ∀ r : Fin n, w r =
            (if r < k₂ then t else 0) + (if r = k₂ then 1 - (m : ℝ) * t else 0) := fun r ↦ by
          dsimp only [w]
          by_cases h1 : r < k₂
          · simp [h1, ne_of_lt h1]
          · simp [h1]
        have hsplit : ∑ r : Fin n, w r =
            (∑ _r ∈ Finset.univ.filter (fun r : Fin n ↦ r < k₂), t) + (1 - (m : ℝ) * t) := by
          simp_rw [hadd]
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
          simp
        rw [hsplit, hlt_eq, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
        have hcard : ((k₁.1 + 1 : ℕ) : ℝ) = (m : ℝ) := by push_cast; exact hk₁_cast
        rw [hcard]; ring
      have hcomb_eq : α * sortedPrefixAvg z γ k₁ + (1 - α) * sortedPrefixAvg z γ k₂ =
          (∑ r : Fin n, w r * z' r) + γ * t := by
        rw [sortedPrefixAvg_def, sortedPrefixAvg_def, hk₁_cast, hk₂_cast]
        have hIic2 : Finset.Iic k₂ = insert k₂ (Finset.Iic k₁) := by
          have h := finset_Iic_succ_eq (k := k₁) (by simp only [k₁]; omega)
          have heq : (⟨k₁.1 + 1, by simp only [k₁]; omega⟩ : Fin n) = k₂ :=
            Fin.ext (by simp only [k₁, k₂]; omega)
          rwa [heq] at h
        have hk₂_not : k₂ ∉ Finset.Iic k₁ := by
          simp only [Finset.mem_Iic, Fin.le_def, k₁, k₂]; omega
        rw [hIic2, Finset.sum_insert hk₂_not]
        have hsum_w : ∑ r : Fin n, w r * z' r =
            t * (∑ r ∈ Finset.Iic k₁, z' r) + (1 - (m : ℝ) * t) * z' k₂ := by
          have hadd : ∀ r : Fin n, w r * z' r =
              (if r ≤ k₁ then t * z' r else 0) +
                (if r = k₂ then (1 - (m : ℝ) * t) * z' r else 0) := fun r ↦ by
            dsimp only [w]
            by_cases h1 : r < k₂
            · have hle1 : r ≤ k₁ :=
                Fin.le_def.mpr (by simp only [Fin.lt_def, k₁, k₂] at h1 ⊢; omega)
              simp [h1, hle1, ne_of_lt h1]
            · have hnle1 : ¬ r ≤ k₁ := by
                simp only [Fin.lt_def, Fin.le_def, k₁, k₂] at h1 ⊢; omega
              simp only [h1, hnle1, ↓reduceIte, zero_add]
              by_cases h2 : r = k₂ <;> simp [h2]
          simp_rw [hadd]
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
          have hfilt : Finset.univ.filter (fun r : Fin n ↦ r ≤ k₁) = Finset.Iic k₁ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
          rw [hfilt, ← Finset.mul_sum]; simp
        rw [hsum_w]
        change α * ((γ + ∑ r ∈ Finset.Iic k₁, z' r) / (m : ℝ)) +
            (1 - α) * ((γ + (z' k₂ + ∑ r ∈ Finset.Iic k₁, z' r)) / ((m : ℝ) + 1)) =
          t * (∑ r ∈ Finset.Iic k₁, z' r) + (1 - (m : ℝ) * t) * z' k₂ + γ * t
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [α]
        field_simp [ne_of_gt hm_pos, hm1_ne]
        ring
      have hdiff_nn : 0 ≤ (∑ r : Fin n, x' r * z' r) - (∑ r : Fin n, w r * z' r) := by
        have hid : (∑ r : Fin n, x' r * z' r) - (∑ r : Fin n, w r * z' r) =
            ∑ r : Fin n, (x' r - w r) * (z' r - z' k₂) := by
          have h0 : ∑ r : Fin n, (x' r - w r) * z' k₂ = 0 := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, hx'_sum, hw_sum, sub_self, zero_mul]
          have h1 : ∑ r : Fin n, (x' r - w r) * (z' r - z' k₂) =
              (∑ r : Fin n, (x' r - w r) * z' r) - ∑ r : Fin n, (x' r - w r) * z' k₂ := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [h1, h0, sub_zero, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hid]
        refine Finset.sum_nonneg fun r _ ↦ ?_
        dsimp only [w]
        rcases lt_trichotomy r k₂ with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx'_le r])
            (by linarith [hmono (le_of_lt hlt)])
        · subst heq; simp
        · have hnotlt : ¬ r < k₂ := not_lt.mpr (le_of_lt hgt)
          simp only [hnotlt, ne_of_gt hgt, ↓reduceIte, sub_zero]
          exact mul_nonneg (hx'_nn r) (by linarith [hmono (le_of_lt hgt)])
      have hmin_le : sortedPrefixAvg z γ (exactStopIdx z γ) ≤
          α * sortedPrefixAvg z γ k₁ + (1 - α) * sortedPrefixAvg z γ k₂ := by
        nlinarith [sortedPrefixAvg_exactStopIdx_le z γ k₁, sortedPrefixAvg_exactStopIdx_le z γ k₂]
      linarith

/-! ### Active-set uniform subgradient of `ℓ_∞` (`eq:infnorm`) -/

/-- Active coordinate set `\mathcal{I}(x) = \{j : |x_j| = \|x\|_\infty\}`. -/
def activeMaxCoords (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ |x j| = linfNorm x

/-- Membership characterization for `activeMaxCoords`. -/
@[simp] theorem mem_activeMaxCoords_iff (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    j ∈ activeMaxCoords x ↔ |x j| = linfNorm x := by
  classical
  simp only [activeMaxCoords, Finset.mem_filter, Finset.mem_univ, true_and]

theorem activeMaxCoords_nonempty (x : EuclideanSpace ℝ (Fin n)) :
    (activeMaxCoords x).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
  exact ⟨j, (mem_activeMaxCoords_iff x j).mpr hj.symm⟩

/-- Uniform subgradient `g_x = |\mathcal{I}(x)|^{-1} \sum_{j \in \mathcal{I}(x)} e_j` used on the
unit simplex. -/
def linfUniformSubgrad (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    if j ∈ activeMaxCoords x then ((activeMaxCoords x).card : ℝ)⁻¹ else 0

/-- Defining formula for `linfUniformSubgrad`. -/
theorem linfUniformSubgrad_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    linfUniformSubgrad x j =
      if j ∈ activeMaxCoords x then ((activeMaxCoords x).card : ℝ)⁻¹ else 0 := by rfl

/-- Subgradient inequality for `linfUniformSubgrad` at any nonnegative vector `x` (and hence on
`\Delta_n`) for every `u`. Off the nonnegative orthant, `\partial \|x\|_\infty` requires sign
factors `\mathrm{sgn}(x_j)` on the active coordinates. -/
theorem linfUniformSubgrad_subgrad_on_nonneg {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ j, 0 ≤ x j) (u : EuclideanSpace ℝ (Fin n)) :
    linfNorm x + ⟪linfUniformSubgrad x, u - x⟫ ≤ linfNorm u := by
  have hcard_pos : (0 : ℝ) < ((activeMaxCoords x).card : ℝ) :=
    Nat.cast_pos.mpr (activeMaxCoords_nonempty x).card_pos
  have hinner_x : ⟪linfUniformSubgrad x, x⟫ = linfNorm x := by
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin n, inner ℝ (linfUniformSubgrad x j) (x j) =
        if j ∈ activeMaxCoords x then ((activeMaxCoords x).card : ℝ)⁻¹ * linfNorm x else 0 := by
      intro j
      simp only [RCLike.inner_apply, conj_trivial, linfUniformSubgrad_apply]
      split_ifs with hj
      · have habs : |x j| = linfNorm x := (mem_activeMaxCoords_iff x j).mp hj
        rw [abs_of_nonneg (hx j)] at habs; rw [habs, mul_comm]
      · simp
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hcard_pos]
  have hinner_u : ⟪linfUniformSubgrad x, u⟫ ≤ linfNorm u := by
    rw [PiLp.inner_apply]
    calc ∑ j : Fin n, inner ℝ (linfUniformSubgrad x j) (u j)
        = ∑ j ∈ activeMaxCoords x, u j * ((activeMaxCoords x).card : ℝ)⁻¹ := by
          have hterm : ∀ j : Fin n, inner ℝ (linfUniformSubgrad x j) (u j) =
              if j ∈ activeMaxCoords x then u j * ((activeMaxCoords x).card : ℝ)⁻¹ else 0 := by
            intro j; simp only [RCLike.inner_apply, conj_trivial, linfUniformSubgrad_apply]
            split_ifs <;> simp
          simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ _j ∈ activeMaxCoords x, linfNorm u * ((activeMaxCoords x).card : ℝ)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (apply_le_linfNorm u j) (by positivity)
      _ = linfNorm u := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hcard_pos]
  rw [inner_sub_right, hinner_x]; linarith

/-- Euclidean norm bound `\|g_x\|_2 \le 1` for the uniform `\ell_\infty` subgradient. -/
theorem norm_linfUniformSubgrad_le_one (x : EuclideanSpace ℝ (Fin n)) :
    ‖linfUniformSubgrad x‖ ≤ 1 := by
  have hcard_ge1 : (1 : ℝ) ≤ ((activeMaxCoords x).card : ℝ) := by
    exact_mod_cast (activeMaxCoords_nonempty x).card_pos
  have hsq : ‖linfUniformSubgrad x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin n, ‖linfUniformSubgrad x j‖ ^ 2 =
        if j ∈ activeMaxCoords x then (((activeMaxCoords x).card : ℝ)⁻¹) ^ 2 else 0 := by
      intro j; rw [linfUniformSubgrad_apply]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · simp
    simp only [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have hinv : ((activeMaxCoords x).card : ℝ) * (((activeMaxCoords x).card : ℝ)⁻¹) ^ 2 =
        ((activeMaxCoords x).card : ℝ)⁻¹ := by
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hcard_ge1)]
    rw [hinv]
    exact inv_le_one_of_one_le₀ hcard_ge1
  nlinarith [norm_nonneg (linfUniformSubgrad x)]

end LinfNorm

/-! ### Section 5 regularized matrix game (`def:linf_reg`, `eq:fh`, `eq:varphi`) -/

section RegMatrixGame

/-- Matrix-vector product `A x` lifted to `EuclideanSpace ℝ (Fin m)`. -/
def matMulVecLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ∑ j : Fin n, A i j * x j

theorem matMulVecLp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matMulVecLp A x i = ∑ j : Fin n, A i j * x j := by rfl

theorem inner_matMulVecLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪matMulVecLp A x, y⟫ = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, matMulVecLp_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem inner_matMulVecLp_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪matMulVecLp Aᵀ y, x⟫ = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
  rw [PiLp.inner_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, matMulVecLp_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem norm_matMulVecLp_le_sup_col {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    ‖matMulVecLp A x‖ ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦
        ‖WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖ := by
  have hdecomp : matMulVecLp A x =
      ∑ j : Fin n, x j • WithLp.toLp 2 (fun i : Fin m ↦ A i j) := by
    ext i
    rw [matMulVecLp_apply]
    change ∑ j : Fin n, A i j * x j =
      (WithLp.ofLp (∑ j : Fin n, x j • WithLp.toLp 2 (fun i : Fin m ↦ A i j))) i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change A i j * x j = x j * A i j; ring
  rw [hdecomp]
  calc ‖∑ j : Fin n, x j • WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖
      ≤ ∑ j : Fin n, ‖x j • WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, x j * ‖WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hx.1 j)]
    _ ≤ ∑ j : Fin n, x j *
          (Finset.univ.sup' Finset.univ_nonempty fun r : Fin n ↦
            ‖WithLp.toLp 2 (fun i : Fin m ↦ A i r)‖) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun r : Fin n ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ A i r)‖)
            (Finset.mem_univ j)) (hx.1 j)
    _ = Finset.univ.sup' Finset.univ_nonempty fun r : Fin n ↦
          ‖WithLp.toLp 2 (fun i : Fin m ↦ A i r)‖ := by rw [← Finset.sum_mul, hx.2, one_mul]

/-- Characteristic indicator `I_{\Delta_n}` of the standard unit simplex. -/
def simplexIndicator (n : ℕ) : EuclideanSpace ℝ (Fin n) → EReal :=
  VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin n))

theorem simplexIndicator_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    simplexIndicator n x = VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin n)) x :=
  by rfl

@[simp] theorem simplexIndicator_ne_top_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    simplexIndicator n x ≠ ⊤ ↔ x ∈ Optimization.stdSimplex (Fin n) := by
  rw [simplexIndicator_def, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]

theorem isClosedConvex_simplexIndicator (n : ℕ) [NeZero n] :
    IsClosedConvex (simplexIndicator n) := by
  rw [isClosedConvex_iff]
  obtain ⟨x₀, hx₀⟩ := Optimization.stdSimplex_nonempty (d := Fin n)
  refine ⟨⟨fun x ↦ VariationalAnalysis.charIndicator_ne_bot _ x,
      ⟨x₀, simplexIndicator_ne_top_iff.mpr hx₀⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hp_mem := simplexIndicator_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp)
    have hq_mem := simplexIndicator_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hq)
    rw [simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem hp_mem] at hp
    rw [simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem hq_mem] at hq
    rw [simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem
      (Optimization.convex_stdSimplex hp_mem hq_mem ha hb hab)]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  · intro x y hy
    by_cases hx : x ∈ Optimization.stdSimplex (Fin n)
    · rw [simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem hx] at hy
      exact Filter.Eventually.of_forall fun u ↦
        lt_of_lt_of_le hy (VariationalAnalysis.charIndicator_nonneg _ u)
    · rw [simplexIndicator_def, VariationalAnalysis.charIndicator_of_notMem hx] at hy
      filter_upwards [(Optimization.isClosed_stdSimplex (d := Fin n)).isOpen_compl.mem_nhds hx]
        with u hu
      rwa [simplexIndicator_def, VariationalAnalysis.charIndicator_of_notMem hu]

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Regularized matrix-game payoff `f(x, y) = y^\top A x + \gamma_x \|x\|_\infty -
\gamma_y \|y\|_\infty`. -/
def regMatrixGameF (A : Matrix (Fin m) (Fin n) ℝ) (γx γy : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j) + γx * linfNorm x - γy * linfNorm y

theorem regMatrixGameF_def (A : Matrix (Fin m) (Fin n) ℝ) (γx γy : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    regMatrixGameF A γx γy x y =
      (∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j) + γx * linfNorm x - γy * linfNorm y := by rfl

/-- Primal subgradient oracle `f'_x(x, y) = A^\top y + \gamma_x g_x`. -/
def regMatrixGameFx' (A : Matrix (Fin m) (Fin n) ℝ) (γx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVecLp Aᵀ y + γx • linfUniformSubgrad x

omit [NeZero m] in
theorem regMatrixGameFx'_def (A : Matrix (Fin m) (Fin n) ℝ) (γx : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    regMatrixGameFx' A γx x y = matMulVecLp Aᵀ y + γx • linfUniformSubgrad x := by rfl

/-- Dual supergradient oracle `f'_y(x, y) = A x - \gamma_y g_y`. -/
def regMatrixGameFy' (A : Matrix (Fin m) (Fin n) ℝ) (γy : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  matMulVecLp A x - γy • linfUniformSubgrad y

omit [NeZero n] in
theorem regMatrixGameFy'_def (A : Matrix (Fin m) (Fin n) ℝ) (γy : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    regMatrixGameFy' A γy x y = matMulVecLp A x - γy • linfUniformSubgrad y := by rfl

/-- Upper bound `M_x = \max_i \|A_i^\top\|_2 + \gamma_x` on `\|f'_x(x, y)\|_2`. -/
def regMatrixGameMx (A : Matrix (Fin m) (Fin n) ℝ) (γx : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m ↦ ‖WithLp.toLp 2 (fun j : Fin n ↦ A i j)‖) + γx

omit [NeZero n] in
theorem regMatrixGameMx_def (A : Matrix (Fin m) (Fin n) ℝ) (γx : ℝ) :
    regMatrixGameMx A γx =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ ‖WithLp.toLp 2 (fun j : Fin n ↦ A i j)‖) + γx := by rfl

/-- Upper bound `M_y = \max_j \|A_j\|_2 + \gamma_y` on `\|f'_y(x, y)\|_2`. -/
def regMatrixGameMy (A : Matrix (Fin m) (Fin n) ℝ) (γy : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖) + γy

omit [NeZero m] in
theorem regMatrixGameMy_def (A : Matrix (Fin m) (Fin n) ℝ) (γy : ℝ) :
    regMatrixGameMy A γy =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ ‖WithLp.toLp 2 (fun i : Fin m ↦ A i j)‖) + γy := by rfl

/-- The regularized matrix game `\label{def:linf_reg}` satisfies the standing SPP oracle
assumptions `IsSppOracle` with diameter bound `D = 2` and any Lipschitz bound
`M ≥ \max(M_x, M_y)` with `M > 0`. -/
theorem isSppOracle_regMatrixGame (A : Matrix (Fin m) (Fin n) ℝ) {γx γy M : ℝ}
    (hγx : 0 ≤ γx) (hγy : 0 ≤ γy) (hM_pos : 0 < M)
    (hMx : regMatrixGameMx A γx ≤ M) (hMy : regMatrixGameMy A γy ≤ M) :
    IsSppOracle (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m)
      (regMatrixGameFx' A γx) (regMatrixGameFy' A γy) M 2 := by
  have hdom_n : {u : EuclideanSpace ℝ (Fin n) | simplexIndicator n u ≠ ⊤} =
      Optimization.stdSimplex (Fin n) := by ext u; exact simplexIndicator_ne_top_iff
  have hdom_m : {v : EuclideanSpace ℝ (Fin m) | simplexIndicator m v ≠ ⊤} =
      Optimization.stdSimplex (Fin m) := by ext v; exact simplexIndicator_ne_top_iff
  have hconv_x : ∀ y : EuclideanSpace ℝ (Fin m),
      ConvexOn ℝ (Optimization.stdSimplex (Fin n)) (fun u ↦ regMatrixGameF A γx γy u y) := by
    intro y
    refine ⟨Optimization.convex_stdSimplex, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : (∑ i : Fin m, ∑ j : Fin n, y i * A i j * (a • u₁ + b • u₂) j) =
        a * (∑ i : Fin m, ∑ j : Fin n, y i * A i j * u₁ j) +
          b * (∑ i : Fin m, ∑ j : Fin n, y i * A i j * u₂ j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change y i * A i j * (a * u₁ j + b * u₂ j) = _; ring
    have hnorm := convexOn_linfNorm.2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab
    simp only [smul_eq_mul, regMatrixGameF_def] at hnorm ⊢
    have hconst : γy * linfNorm y = a * (γy * linfNorm y) + b * (γy * linfNorm y) := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  have hconc_y : ∀ x : EuclideanSpace ℝ (Fin n),
      ConcaveOn ℝ (Optimization.stdSimplex (Fin m)) (fun v ↦ regMatrixGameF A γx γy x v) := by
    intro x
    refine ⟨Optimization.convex_stdSimplex, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
    have hlin : (∑ i : Fin m, ∑ j : Fin n, (a • v₁ + b • v₂) i * A i j * x j) =
        a * (∑ i : Fin m, ∑ j : Fin n, v₁ i * A i j * x j) +
          b * (∑ i : Fin m, ∑ j : Fin n, v₂ i * A i j * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change (a * v₁ i + b * v₂ i) * A i j * x j = _; ring
    have hnorm := convexOn_linfNorm.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
    simp only [smul_eq_mul, regMatrixGameF_def] at hnorm ⊢
    have hconst : γx * linfNorm x = a * (γx * linfNorm x) + b * (γx * linfNorm x) := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  rw [isSppOracle_iff]
  refine ⟨isClosedConvex_simplexIndicator n, isClosedConvex_simplexIndicator m, hM_pos,
    by norm_num, fun y _ ↦ by rw [hdom_n]; exact hconv_x y,
    fun x _ ↦ by rw [hdom_m]; exact hconc_y x, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hx_mem := simplexIndicator_ne_top_iff.mp hx
    have hy_mem := simplexIndicator_ne_top_iff.mp hy
    refine ⟨fun u _ ↦ ?_, fun v _ ↦ ?_, ?_, ?_⟩
    · rw [sppLinX_def, regMatrixGameF_def, regMatrixGameF_def, regMatrixGameFx'_def,
        inner_add_left, inner_smul_left, inner_sub_right, inner_matMulVecLp_transpose,
        inner_matMulVecLp_transpose]
      have hsub := linfUniformSubgrad_subgrad_on_nonneg hx_mem.1 u
      simp only [conj_trivial]; nlinarith
    · rw [sppLinY_def, regMatrixGameF_def, regMatrixGameF_def, regMatrixGameFy'_def,
        inner_sub_left, inner_smul_left, inner_sub_right, inner_matMulVecLp, inner_matMulVecLp]
      have hsub := linfUniformSubgrad_subgrad_on_nonneg hy_mem.1 v
      simp only [conj_trivial]; nlinarith
    · rw [regMatrixGameFx'_def]
      calc ‖matMulVecLp Aᵀ y + γx • linfUniformSubgrad x‖
          ≤ ‖matMulVecLp Aᵀ y‖ + ‖γx • linfUniformSubgrad x‖ := norm_add_le _ _
        _ ≤ regMatrixGameMx A γx := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγx, regMatrixGameMx]
            have hA := norm_matMulVecLp_le_sup_col Aᵀ hy_mem
            have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
                ‖WithLp.toLp 2 (fun i : Fin n ↦ Aᵀ i j)‖) =
                Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦
                  ‖WithLp.toLp 2 (fun j : Fin n ↦ A i j)‖ := rfl
            rw [hsup_eq] at hA
            nlinarith [norm_linfUniformSubgrad_le_one x]
        _ ≤ M := hMx
    · rw [regMatrixGameFy'_def]
      calc ‖matMulVecLp A x - γy • linfUniformSubgrad y‖
          ≤ ‖matMulVecLp A x‖ + ‖γy • linfUniformSubgrad y‖ := norm_sub_le _ _
        _ ≤ regMatrixGameMy A γy := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγy, regMatrixGameMy]
            nlinarith [norm_matMulVecLp_le_sup_col A hx_mem, norm_linfUniformSubgrad_le_one y]
        _ ≤ M := hMy
  · intro u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
    have hsq : ‖WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂)‖ ^ 2 ≤ 4 := by
      have hsub : WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂) =
          WithLp.toLp 2 (u₁ - u₂, v₁ - v₂) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith [norm_sub_sq_le_two_of_mem_stdSimplex
          (simplexIndicator_ne_top_iff.mp hu₁) (simplexIndicator_ne_top_iff.mp hu₂),
        norm_sub_sq_le_two_of_mem_stdSimplex
          (simplexIndicator_ne_top_iff.mp hv₁) (simplexIndicator_ne_top_iff.mp hv₂)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (u₁, v₁) - WithLp.toLp 2 (u₂, v₂))]
  · have hsum_cont : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (g : ι → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous fun p ↦ ∑ i ∈ s, g i p := by
      intro ι _ s g hg
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hcont : Continuous (Function.uncurry (regMatrixGameF A γx γy)) := by
      change Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (∑ i : Fin m, ∑ j : Fin n, p.2 i * A i j * p.1 j) + γx * linfNorm p.1 - γy * linfNorm p.2
      refine ((hsum_cont (Finset.univ : Finset (Fin m)) _ fun i _ ↦
          hsum_cont (Finset.univ : Finset (Fin n)) _ fun j _ ↦ ?_).add
        (continuous_const.mul (continuous_linfNorm.comp continuous_fst))).sub
        (continuous_const.mul (continuous_linfNorm.comp continuous_snd))
      exact (((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul continuous_const).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
    obtain ⟨xStar, hxStar, yStar, hyStar, hsaddle⟩ :=
      GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
        (Optimization.stdSimplex_nonempty (d := Fin n)) Optimization.isCompact_stdSimplex
        (Optimization.stdSimplex_nonempty (d := Fin m)) Optimization.isCompact_stdSimplex
        hcont.continuousOn (fun y _ ↦ (hconv_x y).quasiconvexOn)
        (fun x _ ↦ (hconc_y x).quasiconcaveOn)
    refine ⟨xStar, yStar, simplexIndicator_ne_top_iff.mpr hxStar,
      simplexIndicator_ne_top_iff.mpr hyStar, ?_⟩
    rw [hdom_n, hdom_m]
    intro u hu v hv
    have hobj : ∀ a ∈ Optimization.stdSimplex (Fin n), ∀ b ∈ Optimization.stdSimplex (Fin m),
        sppObj (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) a b =
          regMatrixGameF A γx γy a b := fun a ha b hb ↦ by
      rw [sppObj_def, simplexIndicator_def, simplexIndicator_def,
        VariationalAnalysis.charIndicator_of_mem ha, VariationalAnalysis.charIndicator_of_mem hb]
      simp
    rw [hobj xStar hxStar v hv, hobj u hu yStar hyStar]
    exact hsaddle u hu v hv

/-- Closed-form primal envelope `\varphi(x)` via the exact solver. -/
theorem sppPrimalVal_regMatrixGame (A : Matrix (Fin m) (Fin n) ℝ) (γx γy : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Optimization.stdSimplex (Fin n)) :
    sppPrimalVal (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) x =
      ((γx * linfNorm x -
        sortedPrefixAvg (-matMulVecLp A x) γy
          (exactStopIdx (-matMulVecLp A x) γy) : ℝ) : EReal) := by
  rw [sppPrimalVal_def]
  set z : EuclideanSpace ℝ (Fin m) := -matMulVecLp A x
  set yHat := exactSimplexSol z γy
  have hyHat_mem : yHat ∈ Optimization.stdSimplex (Fin m) := exactSimplexSol_mem_stdSimplex z γy
  have hobj_eq : ∀ v ∈ Optimization.stdSimplex (Fin m),
      sppObj (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) x v =
        γx * linfNorm x - simplexLinfObj z γy v := fun v hv ↦ by
    rw [sppObj_def, regMatrixGameF_def, simplexLinfObj_def, simplexIndicator_def,
      simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem hx,
      VariationalAnalysis.charIndicator_of_mem hv]
    simp only [EReal.toReal_zero, add_zero, sub_zero, z, inner_neg_left, inner_matMulVecLp]
    ring
  apply le_antisymm
  · refine iSup₂_le fun v hv ↦ ?_
    have hv_mem := simplexIndicator_ne_top_iff.mp hv
    rw [hobj_eq v hv_mem, EReal.coe_le_coe_iff]
    have hmin := isMinOn_exactSimplexSol z γy hv_mem
    change simplexLinfObj z γy yHat ≤ simplexLinfObj z γy v at hmin
    rw [simplexLinfObj_exactSimplexSol] at hmin
    linarith
  · have hle := le_iSup₂ (f := fun v (_ : v ∈ {v | simplexIndicator m v ≠ ⊤}) ↦
      (sppObj (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) x v : EReal))
      yHat (simplexIndicator_ne_top_iff.mpr hyHat_mem)
    rw [hobj_eq yHat hyHat_mem, simplexLinfObj_exactSimplexSol] at hle
    exact hle

/-- Closed-form dual envelope `\psi(y)` via the exact solver. -/
theorem sppDualVal_regMatrixGame (A : Matrix (Fin m) (Fin n) ℝ) (γx γy : ℝ)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Optimization.stdSimplex (Fin m)) :
    sppDualVal (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) y =
      ((-γy * linfNorm y +
        sortedPrefixAvg (matMulVecLp Aᵀ y) γx
          (exactStopIdx (matMulVecLp Aᵀ y) γx) : ℝ) : EReal) := by
  rw [sppDualVal_def]
  set z : EuclideanSpace ℝ (Fin n) := matMulVecLp Aᵀ y
  set xHat := exactSimplexSol z γx
  have hxHat_mem : xHat ∈ Optimization.stdSimplex (Fin n) := exactSimplexSol_mem_stdSimplex z γx
  have hobj_eq : ∀ u ∈ Optimization.stdSimplex (Fin n),
      sppObj (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) u y =
        -γy * linfNorm y + simplexLinfObj z γx u := fun u hu ↦ by
    rw [sppObj_def, regMatrixGameF_def, simplexLinfObj_def, simplexIndicator_def,
      simplexIndicator_def, VariationalAnalysis.charIndicator_of_mem hu,
      VariationalAnalysis.charIndicator_of_mem hy]
    simp only [EReal.toReal_zero, add_zero, sub_zero, z, inner_matMulVecLp_transpose]
    ring
  apply le_antisymm
  · have hge := iInf₂_le (f := fun u (_ : u ∈ {u | simplexIndicator n u ≠ ⊤}) ↦
      (sppObj (regMatrixGameF A γx γy) (simplexIndicator n) (simplexIndicator m) u y : EReal))
      xHat (simplexIndicator_ne_top_iff.mpr hxHat_mem)
    rw [hobj_eq xHat hxHat_mem, simplexLinfObj_exactSimplexSol] at hge
    exact hge
  · refine le_iInf₂ fun u hu ↦ ?_
    have hu_mem := simplexIndicator_ne_top_iff.mp hu
    rw [hobj_eq u hu_mem, EReal.coe_le_coe_iff]
    have hmin := isMinOn_exactSimplexSol z γx hu_mem
    change simplexLinfObj z γx xHat ≤ simplexLinfObj z γx u at hmin
    rw [simplexLinfObj_exactSimplexSol] at hmin
    linarith

end RegMatrixGame

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate SPP joint witness on regularized `2 × 2` Matching Pennies (`\gamma_x = \gamma_y
= 1/20`, `M = 2`, `D = 2`): verifies `IsSppOracle`, exact saddle-point optimality at the
barycenter `((1/2, 1/2), (1/2, 1/2))`, `IsEpsSaddlePoint`, `IsCsSppStep`, and `IsIppfStep`. -/
theorem matchingPenniesRegWitness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let γ : ℝ := 1 / 20
    let bary : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
    let lam : ℝ := Real.sqrt (1 / (8 * (2 : ℝ) ^ 2))
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      bary ∈ Optimization.stdSimplex (Fin 2) ∧
      IsSppOracle (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
        (regMatrixGameFx' A γ) (regMatrixGameFy' A γ) 2 2 ∧
      IsSaddlePointOn {u | simplexIndicator 2 u ≠ ⊤} {v | simplexIndicator 2 v ≠ ⊤}
        (sppObj (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)) bary bary ∧
      IsEpsSaddlePoint (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
        0 bary bary ∧
      IsCsSppStep (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
        (regMatrixGameFx' A γ) (regMatrixGameFy' A γ) lam bary bary bary bary ∧
      IsIppfStep (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
        1 lam 0 1 bary bary bary bary bary bary := by
  intro A γ bary lam
  have hbary_mem : bary ∈ Optimization.stdSimplex (Fin 2) := by
    refine ⟨fun _ ↦ by norm_num [bary], ?_⟩
    simp only [Fin.sum_univ_two, bary]; norm_num
  have hbary_dom : simplexIndicator 2 bary ≠ ⊤ := simplexIndicator_ne_top_iff.mpr hbary_mem
  have hcol_norm : ∀ i : Fin 2, ‖WithLp.toLp 2 (fun j : Fin 2 ↦ A i j)‖ ≤ 3 / 2 := fun i ↦ by
    have hsq : ‖WithLp.toLp 2 (fun j : Fin 2 ↦ A i j)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin 2 ↦ A i j))]
  have hrow_norm : ∀ j : Fin 2, ‖WithLp.toLp 2 (fun i : Fin 2 ↦ A i j)‖ ≤ 3 / 2 := fun j ↦ by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ A i j)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases j <;> simp [A, Fin.sum_univ_two] <;> norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ A i j))]
  have hMx : regMatrixGameMx A γ ≤ 2 := by
    rw [regMatrixGameMx]
    have hsup := Finset.sup'_le (H := Finset.univ_nonempty)
      (f := fun i : Fin 2 ↦ ‖WithLp.toLp 2 (fun j : Fin 2 ↦ A i j)‖) fun i _ ↦ hcol_norm i
    dsimp only [γ]; linarith
  have hMy : regMatrixGameMy A γ ≤ 2 := by
    rw [regMatrixGameMy]
    have hsup := Finset.sup'_le (H := Finset.univ_nonempty)
      (f := fun j : Fin 2 ↦ ‖WithLp.toLp 2 (fun i : Fin 2 ↦ A i j)‖) fun j _ ↦ hrow_norm j
    dsimp only [γ]; linarith
  have horacle := isSppOracle_regMatrixGame A (γx := γ) (γy := γ) (M := 2)
    (by norm_num [γ]) (by norm_num [γ]) (by norm_num) hMx hMy
  have hlinf_bary : linfNorm bary = 1 / 2 := by
    rw [linfNorm_eq_sup_of_mem_stdSimplex hbary_mem]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ by norm_num [bary]
    · exact Finset.le_sup' (fun i : Fin 2 ↦ bary i) (Finset.mem_univ 0)
  have hAbary : matMulVecLp A bary = 0 := by
    ext i; fin_cases i <;> simp [matMulVecLp_apply, A, bary, Fin.sum_univ_two]
  have hATbary : matMulVecLp Aᵀ bary = 0 := by
    ext j; fin_cases j <;> simp [matMulVecLp_apply, A, bary, Fin.sum_univ_two]
  have hf_bary_v : ∀ v ∈ Optimization.stdSimplex (Fin 2), regMatrixGameF A γ γ bary v ≤ 0 := by
    intro v hv
    rw [regMatrixGameF_def, ← inner_matMulVecLp, hAbary, inner_zero_left, hlinf_bary]
    have h12 : (1 : ℝ) / 2 ≤ linfNorm v := by simpa using one_div_le_linfNorm_of_mem_stdSimplex hv
    dsimp only [γ]; linarith
  have hf_u_bary : ∀ u ∈ Optimization.stdSimplex (Fin 2), 0 ≤ regMatrixGameF A γ γ u bary := by
    intro u hu
    rw [regMatrixGameF_def, ← inner_matMulVecLp_transpose, hATbary, inner_zero_left, hlinf_bary]
    have h12 : (1 : ℝ) / 2 ≤ linfNorm u := by simpa using one_div_le_linfNorm_of_mem_stdSimplex hu
    dsimp only [γ]; linarith
  have hobj_eq : ∀ u v, simplexIndicator 2 u ≠ ⊤ → simplexIndicator 2 v ≠ ⊤ →
      sppObj (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2) u v =
        regMatrixGameF A γ γ u v := fun u v hu hv ↦ by
    rw [sppObj_def, simplexIndicator_def, simplexIndicator_def,
      VariationalAnalysis.charIndicator_of_mem (simplexIndicator_ne_top_iff.mp hu),
      VariationalAnalysis.charIndicator_of_mem (simplexIndicator_ne_top_iff.mp hv)]
    simp
  have hsaddle : IsSaddlePointOn {u | simplexIndicator 2 u ≠ ⊤} {v | simplexIndicator 2 v ≠ ⊤}
      (sppObj (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)) bary bary := by
    intro u hu v hv
    rw [hobj_eq bary v hbary_dom hv, hobj_eq u bary hu hbary_dom]
    exact (hf_bary_v v (simplexIndicator_ne_top_iff.mp hv)).trans
      (hf_u_bary u (simplexIndicator_ne_top_iff.mp hu))
  have heps : IsEpsSaddlePoint (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
      0 bary bary := by
    rw [isEpsSaddlePoint_iff_forall (isClosedConvex_simplexIndicator 2)
      (isClosedConvex_simplexIndicator 2) hbary_dom hbary_dom]
    intro u hu v hv
    rw [hobj_eq bary v hbary_dom hv, hobj_eq u bary hu hbary_dom]
    linarith [hf_bary_v v (simplexIndicator_ne_top_iff.mp hv),
      hf_u_bary u (simplexIndicator_ne_top_iff.mp hu)]
  have hg_bary : ∀ w ∈ Optimization.stdSimplex (Fin 2),
      ⟪linfUniformSubgrad bary, w - bary⟫ = 0 := by
    intro w hw
    have hact : activeMaxCoords bary = Finset.univ := by
      ext j; simp only [mem_activeMaxCoords_iff, Finset.mem_univ, iff_true, hlinf_bary]
      norm_num [bary]
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, linfUniformSubgrad_apply, hact, Finset.mem_univ,
      ↓reduceIte, Finset.card_univ, Fintype.card_fin]
    have hsub : ∑ j : Fin 2, (w - bary) j = 0 := by
      have : ∑ j : Fin 2, (w - bary) j = (∑ j : Fin 2, w j) - (∑ j : Fin 2, bary j) := by
        rw [← Finset.sum_sub_distrib]; rfl
      rw [this, hw.2, hbary_mem.2, sub_self]
    calc ∑ j : Fin 2, (w - bary) j * ((2 : ℕ) : ℝ)⁻¹
        = (∑ j : Fin 2, (w - bary) j) * ((2 : ℕ) : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hsub, zero_mul]
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hcs : IsCsSppStep (regMatrixGameF A γ γ) (simplexIndicator 2) (simplexIndicator 2)
      (regMatrixGameFx' A γ) (regMatrixGameFy' A γ) lam bary bary bary bary := by
    rw [isCsSppStep_iff]
    refine ⟨hbary_dom, hbary_dom, fun u ↦ ?_, fun v ↦ ?_⟩
    · by_cases hu : u ∈ Optimization.stdSimplex (Fin 2)
      · rw [sppLinX_self, sppLinX_def, regMatrixGameFx'_def, hATbary, zero_add, inner_smul_left,
          hg_bary u hu, mul_zero, add_zero]
        simp only [proxRegularizer_def, simplexIndicator_def,
          VariationalAnalysis.charIndicator_of_mem hbary_mem,
          VariationalAnalysis.charIndicator_of_mem hu, zero_add, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_div, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [div_nonneg (sq_nonneg ‖u - bary‖) (by positivity : (0 : ℝ) ≤ 2 * lam)]
      · simp only [proxRegularizer_def, simplexIndicator_def,
          VariationalAnalysis.charIndicator_of_notMem hu, EReal.top_add_coe, EReal.coe_add_top]
        exact le_top
    · by_cases hv : v ∈ Optimization.stdSimplex (Fin 2)
      · rw [sppLinY_self, sppLinY_def, regMatrixGameFy'_def, hAbary, zero_sub, inner_neg_left,
          inner_smul_left, hg_bary v hv, mul_zero, neg_zero, add_zero]
        simp only [proxRegularizer_def, simplexIndicator_def,
          VariationalAnalysis.charIndicator_of_mem hbary_mem,
          VariationalAnalysis.charIndicator_of_mem hv, zero_add, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_div, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [div_nonneg (sq_nonneg ‖v - bary‖) (by positivity : (0 : ℝ) ≤ 2 * lam)]
      · simp only [proxRegularizer_def, simplexIndicator_def,
          VariationalAnalysis.charIndicator_of_notMem hv, EReal.top_add_coe, EReal.coe_add_top]
        exact le_top
  have hippf := csSppStep_isIppfStep horacle zero_lt_one rfl hbary_dom hbary_dom hcs
  simp only [sppLinX_self, sppLinY_self, sub_self, neg_add_cancel, add_zero] at hippf
  exact ⟨inferInstance, hbary_mem, horacle, hsaddle, heps, hcs, hippf⟩

private lemma isClosedConvex_abs_real : IsClosedConvex (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_,
    (EReal.continuous_coe_iff.mpr continuous_abs).lowerSemicontinuous⟩
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
    _ = a * |p.1| + b * |q.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := by nlinarith

private lemma isClosedConvex_charIndicator_Icc_two :
    IsClosedConvex (VariationalAnalysis.charIndicator (Icc (-2 : ℝ) 2)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun x ↦ VariationalAnalysis.charIndicator_ne_bot _ x,
      ⟨0, by rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]; exact EReal.zero_ne_top⟩⟩,
    ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hp_mem : p.1 ∈ Icc (-2 : ℝ) 2 := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hp
      exact EReal.coe_ne_top _ hp
    have hq_mem : q.1 ∈ Icc (-2 : ℝ) 2 := by
      by_contra hnot
      rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hq
      exact EReal.coe_ne_top _ hq
    rw [VariationalAnalysis.charIndicator_of_mem hp_mem] at hp
    rw [VariationalAnalysis.charIndicator_of_mem hq_mem] at hq
    have hcomb : a * p.1 + b * q.1 ∈ Icc (-2 : ℝ) 2 :=
      convex_Icc (-2 : ℝ) 2 hp_mem hq_mem ha hb hab
    rw [VariationalAnalysis.charIndicator_of_mem hcomb]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    nlinarith
  · intro x y hy
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · rw [VariationalAnalysis.charIndicator_of_mem hx] at hy
      exact Filter.Eventually.of_forall fun u ↦
        lt_of_lt_of_le hy (VariationalAnalysis.charIndicator_nonneg _ u)
    · rw [VariationalAnalysis.charIndicator_of_notMem hx] at hy
      filter_upwards [(isClosed_Icc (a := (-2 : ℝ)) (b := 2)).isOpen_compl.mem_nhds hx] with u hu
      rwa [VariationalAnalysis.charIndicator_of_notMem hu]

/-- Non-degenerate CNCO joint witness on `H = ℝ` with nonsmooth `f(x) = |x|`,
`h = I_{[-2, 2]}`, `M = 1`, `x_0 = 1`, `x_* = 0` (`d_0 = 1`): verifies `IsCncoOracle`,
jointly instantiates `pds_complexity_exact` on an explicit `IsPdsSequence` (`\bar\varepsilon =
1/16`), and jointly instantiates `IsPdpbRun` and `pdpb_outer_complexity_exact` inside the
optimal PDPB stepsize window (`\bar\varepsilon = 1/2`, `\lambda = 1`). -/
theorem cncoAbsIntervalWitness :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let h : ℝ → EReal := VariationalAnalysis.charIndicator (Icc (-2 : ℝ) 2)
    let f' : ℝ → ℝ := fun x ↦ by classical exact if 0 ≤ x then 1 else -1
    Nontrivial ℝ ∧
      IsCncoOracle f h f' 1 ∧
      h 1 ≠ ⊤ ∧ h 0 ≠ ⊤ ∧ ‖(0 : ℝ) - 1‖ ≤ 1 ∧
      (∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal) ∧
      (∃ (x s : ℕ → ℝ),
        IsPdsSequence f h f' ((1 / 16 : ℝ) / (16 * 1 ^ 2)) 1 x s ∧
        ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 256 * 1 ^ 2 * 1 ^ 2 / (1 / 16 : ℝ) ^ 2 ∧
          ballConstrainedObjective f h 1 (4 * 1) (avgIcc x k) +
              TauCeti.fenchelConjugate (innerₗ ℝ) f (avgIcc s k) +
              TauCeti.fenchelConjugate (innerₗ ℝ) (ballConstrainedRegularizer h 1 (4 * 1))
                (-avgIcc s k) ≤ ((1 / 16 : ℝ) : EReal)) ∧
      (Real.sqrt ((1 / 2 : ℝ) * 1) / (1 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 ∧
        (1 : ℝ) ≤ 2 * 1 ^ 2 / (1 / 2 : ℝ) ∧
        ∃ (Γ : ℕ → ℝ → EReal) (xhat tx s : ℕ → ℝ),
          IsPdpbRun f h 1 (1 / 2) 1 Γ xhat tx s ∧
          ballConstrainedObjective f h 1 (6 * 1) (avgIcc tx 4) +
              TauCeti.fenchelConjugate (innerₗ ℝ) f (avgIcc s 4) +
              TauCeti.fenchelConjugate (innerₗ ℝ) (ballConstrainedRegularizer h 1 (6 * 1))
                (-avgIcc s 4) ≤ ((10 * (1 / 2 : ℝ) : ℝ) : EReal)) := by
  intro f h f'
  have hh0 : h 0 ≠ ⊤ := by
    dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]
    exact EReal.zero_ne_top
  have hh1 : h 1 ≠ ⊤ := by
    dsimp only [h]; rw [VariationalAnalysis.charIndicator_of_mem (by norm_num)]
    exact EReal.zero_ne_top
  have horacle : IsCncoOracle f h f' 1 := by
    rw [isCncoOracle_iff]
    refine ⟨isClosedConvex_abs_real, isClosedConvex_charIndicator_Icc_two,
      fun _ _ ↦ EReal.coe_ne_top _, zero_lt_one, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
      simp only [f, f', innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      split_ifs with hx
      · rw [abs_of_nonneg hx]; linarith [le_abs_self u]
      · rw [abs_of_neg (lt_of_not_ge hx)]; linarith [neg_le_abs u]
    · simp only [f', Real.norm_eq_abs]; split_ifs <;> norm_num
  have hopt : ∀ u, h u ≠ ⊤ → (f 0 + h 0).toReal ≤ (f u + h u).toReal := fun u hu ↦ by
    have hu_mem : u ∈ Icc (-2 : ℝ) 2 := by
      dsimp only [h] at hu; rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hu
    simp only [f, h, VariationalAnalysis.charIndicator_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-2) 2),
      VariationalAnalysis.charIndicator_of_mem hu_mem, add_zero, EReal.toReal_coe, abs_zero]
    exact abs_nonneg u
  have hd0 : ‖(0 : ℝ) - 1‖ ≤ 1 := by norm_num
  set lam_pds : ℝ := (1 / 16 : ℝ) / (16 * 1 ^ 2)
  have hlam_pds_pos : 0 < lam_pds := by norm_num [lam_pds]
  let stepPds (x : ℝ) : ℝ := max (-2) (min 2 (x - lam_pds * f' x))
  let x_pds : ℕ → ℝ := Nat.rec 1 fun _ prev ↦ stepPds prev
  let s_pds : ℕ → ℝ := fun k ↦ f' (x_pds (k - 1))
  have hpds_seq : IsPdsSequence f h f' lam_pds 1 x_pds s_pds := by
    rw [isPdsSequence_iff]
    refine ⟨rfl, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ n =>
      rw [isPdsStep_iff]
      have hcur_mem : stepPds (x_pds n) ∈ Icc (-2 : ℝ) 2 := by
        dsimp only [stepPds]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hx_succ : x_pds (n + 1) = stepPds (x_pds n) := rfl
      refine ⟨rfl, ?_, fun u ↦ ?_⟩
      · dsimp only [h]; rw [hx_succ, VariationalAnalysis.charIndicator_of_mem hcur_mem]
        exact EReal.zero_ne_top
      · by_cases hu : u ∈ Icc (-2 : ℝ) 2
        · rw [proxRegularizer_def, proxRegularizer_def, hx_succ, Nat.add_sub_cancel]
          dsimp only [h]
          rw [VariationalAnalysis.charIndicator_of_mem hcur_mem,
            VariationalAnalysis.charIndicator_of_mem hu]
          simp only [zero_add, erealLinearization_def, ← EReal.coe_add, EReal.coe_le_coe_iff,
            linearization_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
          set p := x_pds n; set g := f' p; set q := stepPds p
          have h2lam : 0 < 2 * lam_pds := by positivity
          suffices hgoal : 2 * lam_pds * ((q - p) * g) + (q - p) ^ 2 ≤
              2 * lam_pds * ((u - p) * g) + (u - p) ^ 2 by
            have hdiv := div_le_div_of_nonneg_right hgoal (le_of_lt h2lam)
            have hl : (2 * lam_pds * ((q - p) * g) + (q - p) ^ 2) / (2 * lam_pds) =
                (q - p) * g + (q - p) ^ 2 / (2 * lam_pds) := by
              field_simp [ne_of_gt hlam_pds_pos]
            have hr : (2 * lam_pds * ((u - p) * g) + (u - p) ^ 2) / (2 * lam_pds) =
                (u - p) * g + (u - p) ^ 2 / (2 * lam_pds) := by
              field_simp [ne_of_gt hlam_pds_pos]
            rw [hl, hr] at hdiv; linarith
          have hident : ∀ v : ℝ, 2 * lam_pds * ((v - p) * g) + (v - p) ^ 2 =
              (v - (p - lam_pds * g)) ^ 2 - (lam_pds * g) ^ 2 := fun v ↦ by ring
          rw [hident q, hident u]
          have hq_le : (q - (p - lam_pds * g)) ^ 2 ≤ (u - (p - lam_pds * g)) ^ 2 := by
            dsimp only [q, stepPds]
            rcases le_total (p - lam_pds * g) (-2) with hlo | hge
            · rw [min_eq_right (hlo.trans (by norm_num)), max_eq_left hlo]; nlinarith [hu.1]
            · rcases le_total (p - lam_pds * g) 2 with hmid | hhi
              · rw [min_eq_right hmid, max_eq_right hge]; nlinarith
              · rw [min_eq_left hhi, max_eq_right (by norm_num)]; nlinarith [hu.2]
          linarith
        · simp only [proxRegularizer_def, h, VariationalAnalysis.charIndicator_of_notMem hu,
            EReal.top_add_coe, erealLinearization_def, EReal.coe_add_top]
          exact le_top
  obtain ⟨k_pds, hk_pds1, hk_pds_le, _, hgap_pds⟩ :=
    pds_complexity_exact horacle (by norm_num : (0 : ℝ) < 1 / 16) rfl hh1 hpds_seq hh0 hopt hd0
      (by norm_num)
  let Γ_pdpb : ℕ → ℝ → EReal := fun _ ↦ f
  let xhat_pdpb : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let s_pdpb : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  have hpdpb_run : IsPdpbRun f h 1 (1 / 2) 1 Γ_pdpb xhat_pdpb xhat_pdpb s_pdpb := by
    rw [isPdpbRun_iff]
    refine ⟨zero_lt_one, by norm_num, hh1, rfl, fun k hk ↦ ?_⟩
    have hx_eq : xhat_pdpb k = 0 := by simp [xhat_pdpb, Nat.ne_of_gt hk]
    have hprev_eq : xhat_pdpb (k - 1) = if k = 1 then 1 else 0 := by
      dsimp only [xhat_pdpb]
      by_cases hk1 : k = 1
      · simp [hk1]
      · have hsub : k - 1 ≠ 0 := by omega
        simp [hk1, hsub]
    refine ⟨isClosedConvex_abs_real, fun _ ↦ le_rfl, by rw [hx_eq]; exact hh0,
      by rw [hx_eq]; exact hh0, ?_, ?_, ?_, ?_⟩
    · intro u
      rw [pdcpModelVal_def, pdcpModelVal_def, hx_eq, hprev_eq]
      by_cases hu : u ∈ Icc (-2 : ℝ) 2
      · simp only [proxRegularizer_def, h,
          VariationalAnalysis.charIndicator_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-2) 2),
          VariationalAnalysis.charIndicator_of_mem hu, Γ_pdpb, f, zero_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff, abs_zero, Real.norm_eq_abs, sq_abs]
        split_ifs <;> nlinarith [le_abs_self u, abs_nonneg u, sq_nonneg u]
      · simp only [proxRegularizer_def, h, VariationalAnalysis.charIndicator_of_notMem hu,
          EReal.top_add_coe, Γ_pdpb, f, EReal.coe_add_top]
        exact le_top
    · rw [hx_eq, TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
      simp only [Γ_pdpb, f, s_pdpb, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_add, EReal.coe_le_coe_iff, abs_zero]
      split_ifs <;> linarith [le_abs_self u, abs_nonneg u]
    · rw [hx_eq, hprev_eq, TauCeti.mem_subdifferential_iff]
      refine ⟨proxRegularizer_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _) _ _,
        (proxRegularizer_ne_top_iff (VariationalAnalysis.charIndicator_ne_bot _ _) _ _).mpr hh0,
        fun u ↦ ?_⟩
      by_cases hu : u ∈ Icc (-2 : ℝ) 2
      · simp only [proxRegularizer_def, h,
          VariationalAnalysis.charIndicator_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-2) 2),
          VariationalAnalysis.charIndicator_of_mem hu, s_pdpb, zero_add, innerₗ_apply_apply,
          RCLike.inner_apply, conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff,
          Real.norm_eq_abs, sq_abs]
        split_ifs <;> nlinarith [sq_nonneg u]
      · simp only [proxRegularizer_def, h, VariationalAnalysis.charIndicator_of_notMem hu,
          EReal.top_add_coe]
        exact le_top
    · rw [pdcpGap_def, proxObjective_def, pdcpModelVal_def]
      simp only [Γ_pdpb, sub_self]; norm_num
  have hgap_pdpb := (pdpb_outer_complexity_exact isClosedConvex_abs_real
    isClosedConvex_charIndicator_Icc_two (fun _ _ ↦ EReal.coe_ne_top _) hpdpb_run hh0 hopt hd0
    (k := 4) (by omega) (by norm_num)).2
  have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * 1) / (1 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 := by
    rw [Real.one_rpow, div_one]
    exact (Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) * 1 ≤ 1)).trans_eq Real.sqrt_one
  exact ⟨inferInstance, horacle, hh1, hh0, hd0, hopt,
    ⟨x_pds, s_pds, hpds_seq, k_pds, hk_pds1, hk_pds_le, hgap_pds⟩,
    hsqrt_le, by norm_num, ⟨Γ_pdpb, xhat_pdpb, xhat_pdpb, s_pdpb, hpdpb_run, hgap_pdpb⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2412_00585
