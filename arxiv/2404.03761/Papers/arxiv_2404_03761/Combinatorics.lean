module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.WeightedSparsity
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum

/-!
# Combinatorics of Multi-Indices, Weighted Cardinality, Hyperbolic Crosses, and Stechkin Bounds

Develops the finite-support multi-index (`ℕ →₀ ℕ`) combinatorics, intrinsic Legendre weights,
weighted cardinality (reusing `Matrix.weightedSupportCard`), weighted $\ell^p_{\bm{u}}$ sequence
norms, best $s$-term approximation errors, lower (`_root_.IsLowerSet`) and anchored sets, hyperbolic
cross index sets $\Lambda^{\mathsf{HCI}}_s$ with the Kühn–Sickel–Ullrich cardinality bound, and
the general Markov-threshold weighted Stechkin inequality with unweighted, lower-set, and
anchored-set corollaries.

## Main declarations

* Multi-index norms and intrinsic Legendre weights:
  `multiIndexL1Norm`, `multiIndexL1Norm_mono`,
  `apply_le_multiIndexL1Norm`, `multiIndexProd`,
  `one_le_multiIndexProd`, `multiIndexProd_mono`,
  `multiIndexL1Norm_add_one_le_multiIndexProd`,
  `card_Iic_eq_multiIndexProd`, `legendreWeight`,
  `one_le_legendreWeight`, `legendreWeight_pos`,
  `sq_legendreWeight`, `legendreWeight_mono`.
* Weighted cardinality, weighted $\ell^p_{\bm{u}}$, and best $s$-term error:
  `card_le_weightedCard_legendreWeight`,
  `weightedCard_single_range_eq_sq`, `InWeightedLp`,
  `inWeightedLp_of_le`, `weightedLpNorm`,
  `weightedLpNorm_nonneg`, `weightedLpNorm_two_eq`,
  `bestSTermError`, `bestSTermError_nonneg`,
  `bestSTermError_le_restrict`, `bestSTermError_le_tsum_compl`.
* Lower sets, anchored sets, and hyperbolic cross $\Lambda^{\mathsf{HCI}}_s$:
  `IsAnchoredSet`,
  `multiIndexProd_le_card_of_isLowerSet`,
  `multiIndexL1Norm_le_card_of_isLowerSet`,
  `weightedCard_le_sq_card_of_isLowerSet`,
  `support_subset_range_pred_of_isAnchoredSet`,
  `hyperbolicCross`, `mem_hyperbolicCross_iff`,
  `zero_mem_hyperbolicCross`, `isAnchoredSet_hyperbolicCross`,
  `subset_hyperbolicCross_of_isAnchoredSet`,
  `multiIndexL1Norm_le_of_mem_hyperbolicCross`,
  `card_hyperbolicCross_le`.
* Weighted and structured Stechkin inequalities:
  `exists_finset_weighted_stechkin_of_majorant`,
  `exists_finset_weighted_stechkin`,
  `exists_finset_stechkin`,
  `exists_lowerSet_stechkin_of_majorant`,
  `exists_anchoredSet_stechkin_of_majorant`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Intrinsic Legendre weights `\label{u-def}`–`\label{intrinsic-weights}`.
  - Best $s$-term sequence approximation error `\label{best_s_term}`.
  - Lower sets, anchored sets, and hyperbolic cross `\label{HCI-def}` (Section 6.3).
  - Weighted cardinality and weighted $\ell^p_{\bm{u}}$ space (Section 6.4).
  - Hyperbolic cross cardinality bound `\label{Lambda-size}` and order bound
    `\label{mLambda-bound}` (Section 7.2).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03761

section MultiIndex

/-- The $\ell^1$ degree norm $|\nu|_1 = \sum_i \nu_i$ of a multi-index $\nu : \mathbb{N} \to_0
\mathbb{N}$. -/
def multiIndexL1Norm (ν : ℕ →₀ ℕ) : ℕ :=
  ν.sum fun _ k ↦ k

/-- Unfolding formula for `multiIndexL1Norm`. -/
theorem multiIndexL1Norm_def (ν : ℕ →₀ ℕ) :
    multiIndexL1Norm ν = ν.sum fun _ k ↦ k :=
  rfl

/-- Sum over support formula for `multiIndexL1Norm`. -/
theorem multiIndexL1Norm_eq_sum (ν : ℕ →₀ ℕ) :
    multiIndexL1Norm ν = ∑ i ∈ ν.support, ν i :=
  rfl

@[simp]
theorem multiIndexL1Norm_zero : multiIndexL1Norm 0 = 0 := by
  simp [multiIndexL1Norm_def]

@[simp]
theorem multiIndexL1Norm_single (i k : ℕ) :
    multiIndexL1Norm (Finsupp.single i k) = k := by
  simp [multiIndexL1Norm_def]

/-- Monotonicity of `multiIndexL1Norm` under componentwise order on multi-indices. -/
theorem multiIndexL1Norm_mono {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) :
    multiIndexL1Norm μ ≤ multiIndexL1Norm ν := by
  classical
  rw [multiIndexL1Norm_def, multiIndexL1Norm_def]
  exact Finsupp.sum_le_sum_index h (fun _ _ _ _ hmn ↦ hmn) fun _ _ ↦ rfl

/-- Each entry of a multi-index is bounded above by its $\ell^1$ norm. -/
theorem apply_le_multiIndexL1Norm (ν : ℕ →₀ ℕ) (i : ℕ) : ν i ≤ multiIndexL1Norm ν := by
  by_cases hi : i ∈ ν.support
  · rw [multiIndexL1Norm_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

/-- The product $\prod_{i \in \mathrm{supp}(\nu)} (\nu_i + 1)$, equal to the cardinality of the
order ideal $\{ \mu : \mu \le \nu \}$. -/
def multiIndexProd (ν : ℕ →₀ ℕ) : ℕ :=
  ∏ i ∈ ν.support, (ν i + 1)

/-- Unfolding formula for `multiIndexProd`. -/
theorem multiIndexProd_def (ν : ℕ →₀ ℕ) :
    multiIndexProd ν = ∏ i ∈ ν.support, (ν i + 1) :=
  rfl

@[simp]
theorem multiIndexProd_zero : multiIndexProd 0 = 1 := by
  simp [multiIndexProd_def]

@[simp]
theorem multiIndexProd_single (i k : ℕ) :
    multiIndexProd (Finsupp.single i k) = k + 1 := by
  by_cases hk : k = 0
  · subst hk
    simp [multiIndexProd_def]
  · simp [multiIndexProd_def, Finsupp.support_single, hk]

/-- Every multi-index satisfies `1 ≤ multiIndexProd ν`. -/
theorem one_le_multiIndexProd (ν : ℕ →₀ ℕ) : 1 ≤ multiIndexProd ν := by
  rw [multiIndexProd_def]
  exact Finset.one_le_prod fun _ _ ↦ Nat.succ_le_succ (Nat.zero_le _)

/-- Replacing `ν.support` by any superset leaves the product $\prod_i (\nu_i + 1)$ unchanged. -/
theorem multiIndexProd_eq_prod_of_support_subset {ν : ℕ →₀ ℕ} {s : Finset ℕ}
    (hs : ν.support ⊆ s) :
    multiIndexProd ν = ∏ i ∈ s, (ν i + 1) := by
  rw [multiIndexProd_def]
  refine Finset.prod_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, zero_add]

/-- Monotonicity of `multiIndexProd` under componentwise order on multi-indices. -/
theorem multiIndexProd_mono {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) :
    multiIndexProd μ ≤ multiIndexProd ν := by
  rw [multiIndexProd_eq_prod_of_support_subset (Finsupp.support_mono h), multiIndexProd_def]
  exact Finset.prod_le_prod fun i _ ↦ Nat.succ_le_succ (h i)

/-- For every coordinate $i$, $\nu_i + 1 \le \prod_k (\nu_k + 1)$. -/
theorem apply_add_one_le_multiIndexProd (ν : ℕ →₀ ℕ) (i : ℕ) :
    ν i + 1 ≤ multiIndexProd ν := by
  by_cases hi : i ∈ ν.support
  · rw [multiIndexProd_def]
    exact Finset.single_le_prod (fun j _ ↦ Nat.succ_le_succ (Nat.zero_le _)) hi
  · rw [Finsupp.notMem_support_iff.mp hi, zero_add]
    exact one_le_multiIndexProd ν

private lemma sum_add_one_le_prod_add_one (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod_pos : 1 ≤ ∏ i ∈ s, (f i + 1) :=
        Finset.one_le_prod fun _ _ ↦ Nat.succ_le_succ (Nat.zero_le _)
      have hmul : f a ≤ f a * ∏ i ∈ s, (f i + 1) := Nat.le_mul_of_pos_right _ hprod_pos
      calc
        f a + ∑ i ∈ s, f i + 1 = f a + (∑ i ∈ s, f i + 1) := by omega
        _ ≤ f a + ∏ i ∈ s, (f i + 1) := Nat.add_le_add_left ih _
        _ ≤ f a * (∏ i ∈ s, (f i + 1)) + ∏ i ∈ s, (f i + 1) := Nat.add_le_add_right hmul _
        _ = (f a + 1) * ∏ i ∈ s, (f i + 1) := by ring

/-- Inequality $|\nu|_1 + 1 \le \prod_i (\nu_i + 1)$. -/
theorem multiIndexL1Norm_add_one_le_multiIndexProd (ν : ℕ →₀ ℕ) :
    multiIndexL1Norm ν + 1 ≤ multiIndexProd ν := by
  rw [multiIndexL1Norm_eq_sum, multiIndexProd_def]
  exact sum_add_one_le_prod_add_one ν.support ν

/-- The lower box $\{ \mu \in \mathbb{N} \to_0 \mathbb{N} : \mu \le \nu \}$ has cardinality
equal to $\prod_i (\nu_i + 1)$. -/
theorem card_Iic_eq_multiIndexProd (ν : ℕ →₀ ℕ) :
    (Finset.Iic ν).card = multiIndexProd ν := by
  rw [Finsupp.card_Iic, multiIndexProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.card_Iic]

/-- Intrinsic Legendre weight $u_\nu = \prod_{i \in \mathrm{supp}(\nu)} \sqrt{2 \nu_i + 1}$. -/
noncomputable def legendreWeight (ν : ℕ →₀ ℕ) : ℝ :=
  ∏ i ∈ ν.support, Real.sqrt (2 * (ν i : ℝ) + 1)

/-- Unfolding formula for `legendreWeight`. -/
theorem legendreWeight_def (ν : ℕ →₀ ℕ) :
    legendreWeight ν = ∏ i ∈ ν.support, Real.sqrt (2 * (ν i : ℝ) + 1) :=
  rfl

@[simp]
theorem legendreWeight_zero : legendreWeight 0 = 1 := by
  simp [legendreWeight_def]

@[simp]
theorem legendreWeight_single (i k : ℕ) :
    legendreWeight (Finsupp.single i k) = Real.sqrt (2 * (k : ℝ) + 1) := by
  by_cases hk : k = 0
  · subst hk
    simp [legendreWeight_def]
  · simp [legendreWeight_def, Finsupp.support_single, hk]

/-- Every intrinsic Legendre weight satisfies `1 ≤ legendreWeight ν`. -/
theorem one_le_legendreWeight (ν : ℕ →₀ ℕ) : 1 ≤ legendreWeight ν := by
  rw [legendreWeight_def]
  refine Finset.one_le_prod₀ fun i _ ↦ ?_
  rw [Real.one_le_sqrt]
  linarith [Nat.cast_nonneg (α := ℝ) (ν i)]

/-- Every intrinsic Legendre weight is strictly positive. -/
theorem legendreWeight_pos (ν : ℕ →₀ ℕ) : 0 < legendreWeight ν :=
  lt_of_lt_of_le zero_lt_one (one_le_legendreWeight ν)

/-- Square of the intrinsic Legendre weight: $u_\nu^2 = \prod_{i \in \mathrm{supp}(\nu)}
(2 \nu_i + 1)$. -/
theorem sq_legendreWeight (ν : ℕ →₀ ℕ) :
    (legendreWeight ν) ^ 2 = ∏ i ∈ ν.support, (2 * (ν i : ℝ) + 1) := by
  rw [legendreWeight_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.sq_sqrt (by positivity)

private lemma legendreWeight_eq_prod_of_support_subset {ν : ℕ →₀ ℕ} {s : Finset ℕ}
    (hs : ν.support ⊆ s) :
    legendreWeight ν = ∏ i ∈ s, Real.sqrt (2 * (ν i : ℝ) + 1) := by
  rw [legendreWeight_def]
  refine Finset.prod_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi]
  simp

private lemma sq_legendreWeight_eq_prod_of_support_subset {ν : ℕ →₀ ℕ} {s : Finset ℕ}
    (hs : ν.support ⊆ s) :
    (legendreWeight ν) ^ 2 = ∏ i ∈ s, (2 * (ν i : ℝ) + 1) := by
  rw [sq_legendreWeight]
  refine Finset.prod_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi]
  norm_num

/-- Monotonicity of `legendreWeight` under componentwise order on multi-indices. -/
theorem legendreWeight_mono {μ ν : ℕ →₀ ℕ} (h : μ ≤ ν) :
    legendreWeight μ ≤ legendreWeight ν := by
  rw [legendreWeight_eq_prod_of_support_subset (Finsupp.support_mono h), legendreWeight_def]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ ?_
  refine Real.sqrt_le_sqrt ?_
  have hle : (μ i : ℝ) ≤ (ν i : ℝ) := Nat.cast_le.mpr (h i)
  linarith

end MultiIndex

section WeightedSpaces

/-- For the intrinsic Legendre weights, the ordinary cardinality is at most the weighted
cardinality: $|S| \le |S|_{\bm{u}}$. -/
theorem card_le_weightedCard_legendreWeight (S : Finset (ℕ →₀ ℕ)) :
    (S.card : ℝ) ≤ Matrix.weightedSupportCard legendreWeight S := by
  rw [Matrix.weightedSupportCard_def]
  calc
    (S.card : ℝ) = ∑ _ν ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ ν ∈ S, (legendreWeight ν) ^ 2 := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        have h1 : 1 ≤ legendreWeight ν := one_le_legendreWeight ν
        nlinarith

/-- Exact saturation of the quadratic weighted-cardinality bound on the single-axis set
$S_s = \{ j \bm{e}_0 : 0 \le j < s \}$: $|S_s|_{\bm{u}} = s^2$. -/
theorem weightedCard_single_range_eq_sq (s : ℕ) :
    Matrix.weightedSupportCard legendreWeight
        ((Finset.range s).image (fun j ↦ Finsupp.single 0 j)) =
      (s : ℝ) ^ 2 := by
  classical
  have hsum_eq : ∑ j ∈ Finset.range s, (2 * (j : ℝ) + 1) = (s : ℝ) ^ 2 := by
    induction s with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hinj : Function.Injective (fun j : ℕ ↦ Finsupp.single 0 j) := by
    intro a b hab
    simpa using DFunLike.congr_fun hab 0
  rw [Matrix.weightedSupportCard_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hsq :
      ∑ j ∈ Finset.range s, (legendreWeight (Finsupp.single 0 j)) ^ 2 =
        ∑ j ∈ Finset.range s, (2 * (j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [legendreWeight_single]
    exact Real.sq_sqrt (by positivity)
  rw [hsq, hsum_eq]

/-- Predicate asserting that a Banach-valued sequence `c : ι → V` lies in the weighted
$\ell^p_{\bm{u}}(\iota; V)$ space, i.e., $\sum_i u_i^{2 - p} \|c_i\|^p < \infty$. -/
def InWeightedLp {ι V : Type*} [NormedAddCommGroup V]
    (p : ℝ) (u : ι → ℝ) (c : ι → V) : Prop :=
  Summable fun i ↦ (u i) ^ (2 - p) * ‖c i‖ ^ p

/-- Equivalence unfolding `InWeightedLp`. -/
theorem inWeightedLp_def {ι V : Type*} [NormedAddCommGroup V]
    (p : ℝ) (u : ι → ℝ) (c : ι → V) :
    InWeightedLp p u c ↔ Summable fun i ↦ (u i) ^ (2 - p) * ‖c i‖ ^ p :=
  Iff.rfl

/-- At $p = 2$ with positive weights, `InWeightedLp 2 u c` is equivalent to square-summability of
`‖c i‖`. -/
theorem inWeightedLp_two_iff {ι V : Type*} [NormedAddCommGroup V]
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (c : ι → V) :
    InWeightedLp 2 u c ↔ Summable fun i ↦ ‖c i‖ ^ 2 := by
  rw [inWeightedLp_def]
  have heq : (fun i ↦ (u i) ^ (2 - (2 : ℝ)) * ‖c i‖ ^ (2 : ℝ)) = fun i ↦ ‖c i‖ ^ 2 := by
    ext i
    rw [Real.rpow_sub (hu i), Real.rpow_two, div_self (pow_ne_zero 2 (hu i).ne'), one_mul,
      Real.rpow_two]
  rw [heq]

/-- Weighted $\ell^p_{\bm{u}}(\iota; V)$ quasi-norm
$\| \bm{c} \|_{p, \bm{u}; V} = (\sum_i u_i^{2 - p} \|c_i\|^p)^{1/p}$. -/
noncomputable def weightedLpNorm {ι V : Type*} [NormedAddCommGroup V]
    (p : ℝ) (u : ι → ℝ) (c : ι → V) : ℝ :=
  (∑' i, (u i) ^ (2 - p) * ‖c i‖ ^ p) ^ (1 / p)

/-- Unfolding formula for `weightedLpNorm`. -/
theorem weightedLpNorm_def {ι V : Type*} [NormedAddCommGroup V]
    (p : ℝ) (u : ι → ℝ) (c : ι → V) :
    weightedLpNorm p u c = (∑' i, (u i) ^ (2 - p) * ‖c i‖ ^ p) ^ (1 / p) :=
  rfl

/-- For nonnegative weights, `weightedLpNorm` is nonnegative. -/
theorem weightedLpNorm_nonneg {ι V : Type*} [NormedAddCommGroup V]
    {p : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (c : ι → V) :
    0 ≤ weightedLpNorm p u c := by
  rw [weightedLpNorm_def]
  refine Real.rpow_nonneg (tsum_nonneg fun i ↦ ?_) _
  exact mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- At $p = 2$ with positive weights, `weightedLpNorm 2 u c` coincides with the unweighted
$\ell^2$ norm. -/
theorem weightedLpNorm_two_eq {ι V : Type*} [NormedAddCommGroup V]
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (c : ι → V) :
    weightedLpNorm 2 u c = (∑' i, ‖c i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [weightedLpNorm_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [Real.rpow_sub (hu i), Real.rpow_two, div_self (pow_ne_zero 2 (hu i).ne'), one_mul,
    Real.rpow_two]

private lemma weighted_div_rpow_eq {u x p : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    u ^ 2 * (x / u) ^ p = u ^ (2 - p) * x ^ p := by
  rw [Real.div_rpow hx hu.le, Real.rpow_sub hu, div_eq_mul_inv, div_eq_mul_inv, Real.rpow_two]
  ring

/-- Monotonicity of `InWeightedLp` in the exponent $p \le q$ when $u_i \ge 1$ for all $i$. -/
theorem inWeightedLp_of_le {ι V : Type*} [NormedAddCommGroup V]
    {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {c : ι → V} (hc : InWeightedLp p u c) :
    InWeightedLp q u c := by
  classical
  rw [inWeightedLp_def] at hc ⊢
  have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le zero_lt_one (hu i)
  have hrew : ∀ r : ℝ,
      (fun i ↦ (u i) ^ (2 - r) * ‖c i‖ ^ r) = fun i ↦ (u i) ^ 2 * (‖c i‖ / u i) ^ r :=
    fun r ↦ funext fun i ↦ (weighted_div_rpow_eq (hu_pos i) (norm_nonneg _)).symm
  rw [hrew p] at hc
  rw [hrew q]
  have hle_sum : Summable fun i ↦ (‖c i‖ / u i) ^ p := by
    refine hc.of_nonneg_of_le
      (fun i ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hu_pos i).le) _) fun i ↦ ?_
    have hu_sq : 1 ≤ (u i) ^ 2 := by nlinarith [hu i]
    exact le_mul_of_one_le_left
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hu_pos i).le) _) hu_sq
  have hfin : {i : ι | 1 ≤ (‖c i‖ / u i) ^ p}.Finite := by
    simpa [Set.Finite, Filter.mem_cofinite] using
      hle_sum.tendsto_cofinite_zero.eventually_lt_const zero_lt_one
  let F : Finset ι := hfin.toFinset
  have htail : Summable fun i ↦ if i ∈ F then 0 else (u i) ^ 2 * (‖c i‖ / u i) ^ q := by
    refine hc.of_nonneg_of_le (fun i ↦ ?_) fun i ↦ ?_
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hu_pos i).le) _)
    · by_cases hi : i ∈ F
      · simp only [hi, ↓reduceIte]
        exact mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hu_pos i).le) _)
      · simp only [hi, ↓reduceIte]
        have hlt : (‖c i‖ / u i) ^ p < 1 := by
          by_contra hnot
          exact hi (hfin.mem_toFinset.mpr (not_lt.mp hnot))
        have hd_le_one : ‖c i‖ / u i ≤ 1 := by
          by_contra hnot
          have h1 : 1 ≤ (‖c i‖ / u i) ^ p := Real.one_le_rpow (lt_of_not_ge hnot).le hp.le
          exact hlt.not_ge h1
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) (hu_pos i).le)
          hd_le_one hp.le hpq
  have hhead : Summable fun i ↦ if i ∈ F then (u i) ^ 2 * (‖c i‖ / u i) ^ q else 0 := by
    refine summable_of_ne_finset_zero (s := F) fun i hi ↦ ?_
    simp [hi]
  have hadd :
      (fun i ↦ (u i) ^ 2 * (‖c i‖ / u i) ^ q) =
        (fun i ↦ if i ∈ F then 0 else (u i) ^ 2 * (‖c i‖ / u i) ^ q) +
          (fun i ↦ if i ∈ F then (u i) ^ 2 * (‖c i‖ / u i) ^ q else 0) := by
    ext i
    by_cases hi : i ∈ F <;> simp [hi]
  rw [hadd]
  exact htail.add hhead

/-- Restriction to the complement of a finite set preserves `InWeightedLp` when `0 < p`. -/
theorem inWeightedLp_ite_zero {ι V : Type*} [NormedAddCommGroup V] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) {c : ι → V}
    (hc : InWeightedLp p u c) (S : Finset ι) :
    InWeightedLp p u (fun i ↦ if i ∈ S then 0 else c i) := by
  rw [inWeightedLp_def] at hc ⊢
  refine hc.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (norm_nonneg _) _))
    fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, norm_zero, Real.zero_rpow hp.ne', mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (hu i) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · simp [hi]

/-- Best $s$-term approximation error $\sigma_s(\bm{c})_{p; V}$ in the $\ell^p(\iota; V)$
quasi-norm. -/
noncomputable def bestSTermError {ι V : Type*} [NormedAddCommGroup V]
    (s : ℕ) (p : ℝ) (c : ι → V) : ℝ :=
  sInf {r : ℝ | ∃ z : ι → V, (Function.support z).Finite ∧ (Function.support z).ncard ≤ s ∧
    r = (∑' i, ‖c i - z i‖ ^ p) ^ (1 / p)}

/-- Unfolding formula for `bestSTermError`. -/
theorem bestSTermError_def {ι V : Type*} [NormedAddCommGroup V]
    (s : ℕ) (p : ℝ) (c : ι → V) :
    bestSTermError s p c =
      sInf {r : ℝ | ∃ z : ι → V, (Function.support z).Finite ∧ (Function.support z).ncard ≤ s ∧
        r = (∑' i, ‖c i - z i‖ ^ p) ^ (1 / p)} :=
  rfl

private lemma bestSTermError_bddBelow {ι V : Type*} [NormedAddCommGroup V]
    (s : ℕ) (p : ℝ) (c : ι → V) :
    BddBelow {r : ℝ | ∃ z : ι → V, (Function.support z).Finite ∧
      (Function.support z).ncard ≤ s ∧ r = (∑' i, ‖c i - z i‖ ^ p) ^ (1 / p)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨z, _, _, rfl⟩
  exact Real.rpow_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- `bestSTermError` is always nonnegative. -/
theorem bestSTermError_nonneg {ι V : Type*} [NormedAddCommGroup V]
    (s : ℕ) (p : ℝ) (c : ι → V) : 0 ≤ bestSTermError s p c := by
  rw [bestSTermError_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨z, _, _, rfl⟩
  exact Real.rpow_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Upper bound on `bestSTermError` by restricting `c` to any finite support `S` with
`S.card ≤ s`. -/
theorem bestSTermError_le_restrict {ι V : Type*} [NormedAddCommGroup V] [DecidableEq ι]
    {s : ℕ} {p : ℝ} {c : ι → V} {S : Finset ι} (hS : S.card ≤ s) :
    bestSTermError s p c ≤ (∑' i, ‖c i - (if i ∈ S then c i else 0)‖ ^ p) ^ (1 / p) := by
  rw [bestSTermError_def]
  refine csInf_le (bestSTermError_bddBelow s p c) ?_
  let z : ι → V := fun i ↦ if i ∈ S then c i else 0
  have hsub : Function.support z ⊆ (S : Set ι) := by
    intro i hi
    by_contra hiS
    apply hi
    have hiS' : i ∉ S := hiS
    simp [z, hiS']
  have hfin : (Function.support z).Finite := S.finite_toSet.subset hsub
  have hcard : (Function.support z).ncard ≤ s := by
    calc
      (Function.support z).ncard ≤ (S : Set ι).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ s := hS
  exact ⟨z, hfin, hcard, rfl⟩

/-- Simplified tail bound on `bestSTermError` for `0 < p` and `S.card ≤ s`. -/
theorem bestSTermError_le_tsum_compl {ι V : Type*} [NormedAddCommGroup V] [DecidableEq ι]
    {s : ℕ} {p : ℝ} (hp : 0 < p) {c : ι → V} {S : Finset ι} (hS : S.card ≤ s) :
    bestSTermError s p c ≤ (∑' i, if i ∈ S then 0 else ‖c i‖ ^ p) ^ (1 / p) := by
  refine (bestSTermError_le_restrict hS).trans_eq ?_
  congr 1
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, sub_self, norm_zero, Real.zero_rpow hp.ne']
  · simp only [hi, ↓reduceIte, sub_zero]

end WeightedSpaces

section LowerAndAnchoredSets

/-- A set $S \subseteq \mathbb{N} \to_0 \mathbb{N}$ is *lower* (downward closed) iff $\nu \in S$
and $\mu \le \nu$ imply $\mu \in S$. -/
theorem isLowerSet_iff (S : Set (ℕ →₀ ℕ)) :
    IsLowerSet S ↔ ∀ ⦃ν μ : ℕ →₀ ℕ⦄, ν ∈ S → μ ≤ ν → μ ∈ S :=
  ⟨fun h _ _ hν hle ↦ h hle hν, fun h _ _ hle hν ↦ h hν hle⟩

/-- Any nonempty lower set contains the zero multi-index. -/
theorem zero_mem_of_isLowerSet {S : Set (ℕ →₀ ℕ)} (hS : IsLowerSet S)
    {ν : ℕ →₀ ℕ} (hν : ν ∈ S) : (0 : ℕ →₀ ℕ) ∈ S :=
  hS (fun _ ↦ Nat.zero_le _) hν

/-- A set $S \subseteq \mathbb{N} \to_0 \mathbb{N}$ is *anchored* if it is lower and
$\bm{e}_j \in S \implies \bm{e}_i \in S$ for all $i \le j$. -/
def IsAnchoredSet (S : Set (ℕ →₀ ℕ)) : Prop :=
  IsLowerSet S ∧ ∀ j : ℕ, Finsupp.single j 1 ∈ S → ∀ i ≤ j, Finsupp.single i 1 ∈ S

/-- Unfolding equivalence for `IsAnchoredSet`. -/
theorem isAnchoredSet_def (S : Set (ℕ →₀ ℕ)) :
    IsAnchoredSet S ↔
      IsLowerSet S ∧ ∀ j : ℕ, Finsupp.single j 1 ∈ S → ∀ i ≤ j, Finsupp.single i 1 ∈ S :=
  Iff.rfl

/-- For any $\nu$ in a finite lower set $S$, $\prod_i (\nu_i + 1) \le |S|$. -/
theorem multiIndexProd_le_card_of_isLowerSet {S : Finset (ℕ →₀ ℕ)}
    (hS : IsLowerSet (S : Set (ℕ →₀ ℕ))) {ν : ℕ →₀ ℕ} (hν : ν ∈ S) :
    multiIndexProd ν ≤ S.card := by
  rw [← card_Iic_eq_multiIndexProd]
  refine Finset.card_le_card fun μ hμ ↦ ?_
  exact hS (Finset.mem_Iic.mp hμ) hν

/-- For any $\nu$ in a finite lower set $S$, $|\nu|_1 \le |S|$. -/
theorem multiIndexL1Norm_le_card_of_isLowerSet {S : Finset (ℕ →₀ ℕ)}
    (hS : IsLowerSet (S : Set (ℕ →₀ ℕ))) {ν : ℕ →₀ ℕ} (hν : ν ∈ S) :
    multiIndexL1Norm ν ≤ S.card :=
  le_trans (Nat.le_succ _)
    ((multiIndexL1Norm_add_one_le_multiIndexProd ν).trans
      (multiIndexProd_le_card_of_isLowerSet hS hν))

private lemma sum_two_mul_add_one_mul_sq_le_sq_sum (a : ℕ → ℕ) (M : ℕ)
    (ha : ∀ j k : ℕ, j ≤ k → k < M → a k ≤ a j) :
    ∑ k ∈ Finset.range M, (2 * k + 1) * (a k) ^ 2 ≤ (∑ k ∈ Finset.range M, a k) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
      have ha_m : ∀ j k : ℕ, j ≤ k → k < m → a k ≤ a j :=
        fun j k hjk hkm ↦ ha j k hjk (Nat.lt_succ_of_lt hkm)
      have ihm := ih ha_m
      have hconst : m * a m ≤ ∑ k ∈ Finset.range m, a k := by
        calc
          m * a m = ∑ _k ∈ Finset.range m, a m := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range m, a k :=
              Finset.sum_le_sum fun k hk ↦
                ha k m (Finset.mem_range.mp hk).le (Nat.lt_succ_self m)
      have hcross : 2 * m * (a m) ^ 2 ≤ 2 * (∑ k ∈ Finset.range m, a k) * a m := by
        calc
          2 * m * (a m) ^ 2 = (2 * a m) * (m * a m) := by ring
          _ ≤ (2 * a m) * ∑ k ∈ Finset.range m, a k := Nat.mul_le_mul_left _ hconst
          _ = 2 * (∑ k ∈ Finset.range m, a k) * a m := by ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        ∑ k ∈ Finset.range m, (2 * k + 1) * (a k) ^ 2 + (2 * m + 1) * (a m) ^ 2
            ≤ (∑ k ∈ Finset.range m, a k) ^ 2 + (2 * m + 1) * (a m) ^ 2 :=
              Nat.add_le_add_right ihm _
        _ = (∑ k ∈ Finset.range m, a k) ^ 2 + 2 * m * (a m) ^ 2 + (a m) ^ 2 := by ring
        _ ≤ (∑ k ∈ Finset.range m, a k) ^ 2 +
              2 * (∑ k ∈ Finset.range m, a k) * a m + (a m) ^ 2 := by
              linarith
        _ = (∑ k ∈ Finset.range m, a k + a m) ^ 2 := by ring

private lemma sum_prod_two_mul_add_one_zero_case (S : Finset (ℕ →₀ ℕ))
    (hsupp : ∀ ν ∈ S, ν.support ⊆ Finset.range 0) :
    ∑ ν ∈ S, ∏ i ∈ Finset.range 0, (2 * ν i + 1) ≤ S.card ^ 2 := by
  have hall : ∀ ν ∈ S, ν = 0 := fun ν hν ↦ by
    ext i
    by_contra hne
    have hmem := hsupp ν hν (Finsupp.mem_support_iff.mpr hne)
    simp at hmem
  by_cases h0 : (0 : ℕ →₀ ℕ) ∈ S
  · have hS_eq : S = {0} := by
      ext ν
      exact ⟨fun hν ↦ Finset.mem_singleton.mpr (hall ν hν),
        fun hν ↦ Finset.mem_singleton.mp hν ▸ h0⟩
    simp [hS_eq]
  · have hS_empty : S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ν hν ↦ h0 (hall ν hν ▸ hν)
    simp [hS_empty]

private lemma sum_prod_two_mul_add_one_le_sq_card_aux (d : ℕ) :
    ∀ (S : Finset (ℕ →₀ ℕ)), IsLowerSet (S : Set (ℕ →₀ ℕ)) →
      (∀ ν ∈ S, ν.support ⊆ Finset.range d) →
      ∑ ν ∈ S, ∏ i ∈ Finset.range d, (2 * ν i + 1) ≤ S.card ^ 2 := by
  classical
  induction d with
  | zero => exact fun S _ hsupp ↦ sum_prod_two_mul_add_one_zero_case S hsupp
  | succ d ih =>
      intro S hS hsupp
      let M : ℕ := S.sup (fun ν ↦ ν d) + 1
      let slice : ℕ → Finset (ℕ →₀ ℕ) :=
        fun k ↦ (S.filter (fun ν ↦ ν d = k)).image (fun ν ↦ ν.erase d)
      have hslice_mem : ∀ k μ, μ ∈ slice k ↔ μ d = 0 ∧ μ + Finsupp.single d k ∈ S := by
        intro k μ
        simp only [slice, Finset.mem_image, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rintro ⟨ν, ⟨hνS, hνd⟩, rfl⟩
          refine ⟨Finsupp.erase_same, ?_⟩
          rwa [← hνd, Finsupp.erase_add_single]
        · rintro ⟨hμd, hsum⟩
          refine ⟨μ + Finsupp.single d k, ⟨hsum, by simp [hμd]⟩, ?_⟩
          ext i
          by_cases hi : i = d
          · subst hi; simp [hμd]
          · simp [Finsupp.erase_ne hi]
      have hslice_lower : ∀ k, IsLowerSet (slice k : Set (ℕ →₀ ℕ)) := by
        intro k μ μ' hle hμ
        rw [Finset.mem_coe, hslice_mem] at hμ ⊢
        have hμ'd : μ' d = 0 := Nat.eq_zero_of_le_zero (by simpa [hμ.1] using hle d)
        refine ⟨hμ'd, hS (fun i ↦ ?_) hμ.2⟩
        by_cases hi : i = d
        · subst hi; simp [hμ.1, hμ'd]
        · simp [Ne.symm hi, hle i]
      have hslice_supp : ∀ k, ∀ μ ∈ slice k, μ.support ⊆ Finset.range d := by
        intro k μ hμ i hi
        rw [hslice_mem] at hμ
        have hne : i ≠ d := fun hid ↦ (Finsupp.mem_support_iff.mp hi) (hid ▸ hμ.1)
        have hmem_sum : i ∈ (μ + Finsupp.single d k).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
          exact Finsupp.mem_support_iff.mp hi
        exact Finset.mem_range.mpr
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsupp _ hμ.2 hmem_sum))) hne)
      have hslice_subset : ∀ j k, j ≤ k → slice k ⊆ slice j := by
        intro j k hjk μ hμ
        rw [hslice_mem] at hμ ⊢
        refine ⟨hμ.1, hS (fun i ↦ ?_) hμ.2⟩
        by_cases hi : i = d
        · subst hi; simp [hμ.1, hjk]
        · simp [Ne.symm hi]
      have hinj_slice : ∀ k,
          Set.InjOn (fun ν : ℕ →₀ ℕ ↦ ν.erase d) (S.filter fun ν ↦ ν d = k) := by
        intro k ν₁ hν₁ ν₂ hν₂ heq
        dsimp only at heq
        have h1 : ν₁.erase d + Finsupp.single d k = ν₁ := by
          rw [← (Finset.mem_filter.mp hν₁).2, Finsupp.erase_add_single]
        have h2 : ν₂.erase d + Finsupp.single d k = ν₂ := by
          rw [← (Finset.mem_filter.mp hν₂).2, Finsupp.erase_add_single]
        rw [← h1, ← h2, heq]
      have hpart : S = (Finset.range M).biUnion (fun k ↦ S.filter (fun ν ↦ ν d = k)) := by
        ext ν
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, M]
        exact ⟨fun hν ↦ ⟨ν d, Nat.lt_succ_of_le (Finset.le_sup (f := fun μ ↦ μ d) hν), hν, rfl⟩,
          fun ⟨_, _, hν, _⟩ ↦ hν⟩
      have hdisj :
          Set.PairwiseDisjoint (Finset.range M : Set ℕ) (fun k ↦ S.filter (fun ν ↦ ν d = k)) := by
        intro j _ k _ hjk
        simp only [Function.onFun, Finset.disjoint_left]
        intro ν h1 h2
        exact hjk ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard_eq : S.card = ∑ k ∈ Finset.range M, (slice k).card := by
        conv_lhs => rw [hpart, Finset.card_biUnion hdisj]
        exact Finset.sum_congr rfl fun k _ ↦
          (Finset.card_image_of_injOn (hinj_slice k)).symm
      have hsum_eq :
          ∑ ν ∈ S, ∏ i ∈ Finset.range (d + 1), (2 * ν i + 1) =
            ∑ k ∈ Finset.range M, (2 * k + 1) *
              ∑ μ ∈ slice k, ∏ i ∈ Finset.range d, (2 * μ i + 1) := by
        conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_image (hinj_slice k)]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [Finset.prod_range_succ, (Finset.mem_filter.mp hν).2, mul_comm _ (2 * k + 1)]
        congr 1
        exact Finset.prod_congr rfl fun i hi ↦ by rw [Finsupp.erase_ne (Finset.mem_range.mp hi).ne]
      rw [hsum_eq, hcard_eq]
      calc
        ∑ k ∈ Finset.range M, (2 * k + 1) *
            ∑ μ ∈ slice k, ∏ i ∈ Finset.range d, (2 * μ i + 1)
            ≤ ∑ k ∈ Finset.range M, (2 * k + 1) * (slice k).card ^ 2 :=
              Finset.sum_le_sum fun k _ ↦
                Nat.mul_le_mul_left _ (ih (slice k) (hslice_lower k) (hslice_supp k))
        _ ≤ (∑ k ∈ Finset.range M, (slice k).card) ^ 2 :=
              sum_two_mul_add_one_mul_sq_le_sq_sum (fun k ↦ (slice k).card) M
                fun j k hjk _ ↦ Finset.card_le_card (hslice_subset j k hjk)

/-- For any finite lower set $S \subset \mathbb{N} \to_0 \mathbb{N}$, the weighted cardinality is
at most $|S|^2$: $|S|_{\bm{u}} \le |S|^2$. -/
theorem weightedCard_le_sq_card_of_isLowerSet {S : Finset (ℕ →₀ ℕ)}
    (hS : IsLowerSet (S : Set (ℕ →₀ ℕ))) :
    Matrix.weightedSupportCard legendreWeight S ≤ (S.card : ℝ) ^ 2 := by
  let d : ℕ := S.sup (fun ν ↦ ν.support.sup id + 1)
  have hsupp : ∀ ν ∈ S, ν.support ⊆ Finset.range d := by
    intro ν hν i hi
    rw [Finset.mem_range]
    have h1 : i ≤ ν.support.sup id := Finset.le_sup (f := id) hi
    have h2 : ν.support.sup id + 1 ≤ d := Finset.le_sup (f := fun μ ↦ μ.support.sup id + 1) hν
    omega
  have hnat := sum_prod_two_mul_add_one_le_sq_card_aux d S hS hsupp
  have hreal : (∑ ν ∈ S, ∏ i ∈ Finset.range d, (2 * (ν i : ℝ) + 1)) ≤ (S.card : ℝ) ^ 2 := by
    have hcast : ((∑ ν ∈ S, ∏ i ∈ Finset.range d, (2 * ν i + 1) : ℕ) : ℝ) ≤
        ((S.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  rw [Matrix.weightedSupportCard_def]
  refine le_trans ?_ hreal
  refine Finset.sum_le_sum fun ν hν ↦ ?_
  rw [sq_legendreWeight_eq_prod_of_support_subset (hsupp ν hν)]

/-- For any anchored finite set $S$ of size $|S| \le s$, every $\nu \in S$ has
$\mathrm{supp}(\nu) \subseteq \{0, \dots, s - 2\}$. -/
theorem support_subset_range_pred_of_isAnchoredSet {S : Finset (ℕ →₀ ℕ)}
    (hS : IsAnchoredSet (S : Set (ℕ →₀ ℕ))) {s : ℕ} (hs : S.card ≤ s)
    {ν : ℕ →₀ ℕ} (hν : ν ∈ S) :
    ν.support ⊆ Finset.range (s - 1) := by
  classical
  intro k hk
  have hk_pos : 1 ≤ ν k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
  have hsingle_le : Finsupp.single k 1 ≤ ν := by
    intro i
    by_cases hi : i = k
    · subst hi
      simpa using hk_pos
    · simp [Ne.symm hi]
  have hk_mem : Finsupp.single k 1 ∈ S := hS.1 hsingle_le hν
  let T : Finset (ℕ →₀ ℕ) := insert 0 ((Finset.range (k + 1)).image (fun i ↦ Finsupp.single i 1))
  have hT_sub : T ⊆ S := by
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hmem
    · exact zero_mem_of_isLowerSet hS.1 hν
    · rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
      exact hS.2 k hk_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h0_notMem : (0 : ℕ →₀ ℕ) ∉ (Finset.range (k + 1)).image (fun i ↦ Finsupp.single i 1) := by
    simp only [Finset.mem_image, Finsupp.single_eq_zero]
    rintro ⟨i, _, h0⟩
    exact Nat.one_ne_zero h0
  have hinj : Function.Injective (fun i : ℕ ↦ Finsupp.single i 1) :=
    Finsupp.single_left_injective Nat.one_ne_zero
  have hT_card : T.card = k + 2 := by
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle : k + 2 ≤ s := by
    calc
      k + 2 = T.card := hT_card.symm
      _ ≤ S.card := Finset.card_le_card hT_sub
      _ ≤ s := hs
  exact Finset.mem_range.mpr (by omega)

/-- The $(s - 1)$-dimensional hyperbolic cross index set
$\Lambda^{\mathsf{HCI}}_s = \{ \nu : \prod_{k < s - 1} (\nu_k + 1) \le s,$ and $\nu_k = 0$ for
all $k \ge s - 1 \}$. -/
noncomputable def hyperbolicCross (s : ℕ) : Finset (ℕ →₀ ℕ) :=
  by
    classical
    exact ((Finset.range (s - 1)).finsupp fun _ ↦ Finset.range s).filter
      fun ν ↦ multiIndexProd ν ≤ s

@[simp]
theorem hyperbolicCross_zero : hyperbolicCross 0 = ∅ := by
  classical
  rw [hyperbolicCross, Finset.filter_eq_empty_iff]
  intro ν _
  have hpos := one_le_multiIndexProd ν
  omega

/-- Membership characterization for `hyperbolicCross s` when `1 ≤ s`. -/
theorem mem_hyperbolicCross_iff {s : ℕ} (hs : 1 ≤ s) {ν : ℕ →₀ ℕ} :
    ν ∈ hyperbolicCross s ↔ multiIndexProd ν ≤ s ∧ ∀ k, s - 1 ≤ k → ν k = 0 := by
  classical
  rw [hyperbolicCross, Finset.mem_filter, Finset.mem_finsupp_iff]
  constructor
  · rintro ⟨⟨hsupp, _⟩, hprod⟩
    refine ⟨hprod, fun k hk ↦ ?_⟩
    by_contra hne
    have hlt := Finset.mem_range.mp (hsupp (Finsupp.mem_support_iff.mpr hne))
    omega
  · rintro ⟨hprod, hzero⟩
    refine ⟨⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, hprod⟩
    · rw [Finset.mem_range]
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hk) (hzero k (not_lt.mp hnot))
    · rw [Finset.mem_range]
      by_cases hk0 : ν k = 0
      · rw [hk0]
        exact hs
      · have hk1 : ν k + 1 ≤ multiIndexProd ν := apply_add_one_le_multiIndexProd ν k
        omega

/-- The zero multi-index belongs to `hyperbolicCross s` whenever `1 ≤ s`. -/
theorem zero_mem_hyperbolicCross {s : ℕ} (hs : 1 ≤ s) :
    (0 : ℕ →₀ ℕ) ∈ hyperbolicCross s := by
  rw [mem_hyperbolicCross_iff hs]
  refine ⟨by simpa using hs, fun _ _ ↦ rfl⟩

/-- `hyperbolicCross s` is an anchored set for every `1 ≤ s`. -/
theorem isAnchoredSet_hyperbolicCross {s : ℕ} (hs : 1 ≤ s) :
    IsAnchoredSet (hyperbolicCross s : Set (ℕ →₀ ℕ)) := by
  refine ⟨?_, ?_⟩
  · intro ν μ hle hν
    rw [Finset.mem_coe, mem_hyperbolicCross_iff hs] at hν ⊢
    exact ⟨(multiIndexProd_mono hle).trans hν.1,
      fun k hk ↦ Nat.eq_zero_of_le_zero ((hle k).trans_eq (hν.2 k hk))⟩
  · intro j hj i hij
    rw [Finset.mem_coe, mem_hyperbolicCross_iff hs] at hj ⊢
    have hj_lt : j < s - 1 := by
      by_contra hnot
      have h0 := hj.2 j (not_lt.mp hnot)
      simp at h0
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simpa using hj.1
    · have hki : k ≠ i := by omega
      simp [hki.symm]

/-- Every finite anchored set `S` with `S.card ≤ s` (`1 ≤ s`) is contained in
`hyperbolicCross s`. -/
theorem subset_hyperbolicCross_of_isAnchoredSet {S : Finset (ℕ →₀ ℕ)}
    (hS : IsAnchoredSet (S : Set (ℕ →₀ ℕ))) {s : ℕ} (hs : 1 ≤ s) (hcard : S.card ≤ s) :
    S ⊆ hyperbolicCross s := by
  intro ν hν
  rw [mem_hyperbolicCross_iff hs]
  refine ⟨(multiIndexProd_le_card_of_isLowerSet hS.1 hν).trans hcard, fun k hk ↦ ?_⟩
  by_contra hne
  have hlt := Finset.mem_range.mp
    (support_subset_range_pred_of_isAnchoredSet hS hcard hν (Finsupp.mem_support_iff.mpr hne))
  omega

/-- Every multi-index $\nu \in \Lambda^{\mathsf{HCI}}_s$ satisfies $|\nu|_1 \le s$. -/
theorem multiIndexL1Norm_le_of_mem_hyperbolicCross {s : ℕ} {ν : ℕ →₀ ℕ}
    (hν : ν ∈ hyperbolicCross s) :
    multiIndexL1Norm ν ≤ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp at hν
  · rw [mem_hyperbolicCross_iff hs] at hν
    exact le_trans (Nat.le_succ _) ((multiIndexL1Norm_add_one_le_multiIndexProd ν).trans hν.1)

private lemma rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_Ico_two_pow_rpow_le (K : ℕ) (α r : ℝ) (hα : 0 ≤ α)
    (hr : (2 : ℝ) ^ (1 - α) = r) :
    ∑ m ∈ Finset.Ico (2 : ℕ) (2 ^ (K + 1)), (m : ℝ) ^ (-α) ≤
      ∑ k ∈ Finset.Ico 1 (K + 1), r ^ k := by
  induction K with
  | zero => norm_num
  | succ k ih =>
      have hle1 : 2 ≤ 2 ^ (k + 1) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 2 ^ (k + 1) ≤ 2 ^ (k + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_succ : 2 ^ (k + 1 + 1) = 2 ^ (k + 2) := rfl
      rw [hpow_succ, ← Finset.sum_Ico_consecutive _ hle1 hle2,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      refine add_le_add ih ?_
      have hterm :
          ∑ m ∈ Finset.Ico ((2 : ℕ) ^ (k + 1)) (2 ^ (k + 2)), (m : ℝ) ^ (-α) ≤
            ∑ _m ∈ Finset.Ico ((2 : ℕ) ^ (k + 1)) (2 ^ (k + 2)),
              ((2 ^ (k + 1) : ℕ) : ℝ) ^ (-α) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_ge : 2 ^ (k + 1) ≤ m := (Finset.mem_Ico.mp hm).1
        refine Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hm_ge) ?_
        linarith
      refine hterm.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcard : 2 ^ (k + 2) - 2 ^ (k + 1) = 2 ^ (k + 1) := by
        rw [pow_succ, mul_two, Nat.add_sub_cancel]
      rw [hcard, ← hr]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - α)) (k + 1),
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring

private lemma sum_range_rpow_le_one_add_inv {n : ℕ} (hn2 : 1 < n) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-(2 + Real.logb 2 n)) ≤ 1 + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set α : ℝ := 2 + Real.logb 2 n
  have hlog_ge1 : 1 ≤ Real.logb 2 n :=
    (Real.logb_self_eq_one (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2)
  have hα_nonneg : 0 ≤ α := by linarith
  set r : ℝ := 1 / (2 * (n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have htwo_pow : (2 : ℝ) ^ (1 - α) = r := by
    have hsub : 1 - α = (-1 : ℝ) + (-Real.logb 2 n) := by dsimp [α]; ring
    rw [hsub, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    dsimp [r]
    ring
  have hshift :
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α) =
        1 + ∑ m ∈ Finset.Ico 2 (n + 1), (m : ℝ) ^ (-α) := by
    have hrange_eq :
        ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α) =
          ∑ m ∈ Finset.Ico 1 (n + 1), (m : ℝ) ^ (-α) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hj).1],
          by linarith [(Finset.mem_Ico.mp hj).2]⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun m hm ↦ ⟨m - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _,
          by have := Finset.mem_Ico.mp hm; omega⟩, by have := Finset.mem_Ico.mp hm; omega⟩)
        fun j _ ↦ by push_cast; rfl
    rw [hrange_eq, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)]
    simp
  rw [hshift]
  refine add_le_add le_rfl ?_
  have hpow_bound : n + 1 ≤ 2 ^ (n + 1) := by
    have hlt := n.lt_two_pow_self
    have hpow_le : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  have hstep1 :
      ∑ m ∈ Finset.Ico (2 : ℕ) (n + 1), (m : ℝ) ^ (-α) ≤
        ∑ m ∈ Finset.Ico (2 : ℕ) (2 ^ (n + 1)), (m : ℝ) ^ (-α) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hpow_bound)
      fun m _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hgeom : ∑ k ∈ Finset.Ico 1 (n + 1), r ^ k ≤ 1 / (n : ℝ) := by
    have hshift_r : ∑ k ∈ Finset.Ico 1 (n + 1), r ^ k = r * ∑ k ∈ Finset.range n, r ^ k := by
      rw [Finset.mul_sum, Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun a ha b hb hab ↦ by
          have ha1 := (Finset.mem_Ico.mp ha).1
          have hb1 := (Finset.mem_Ico.mp hb).1
          omega)
        (fun k hk ↦ ⟨k + 1,
          Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_Ico.mp hk; omega⟩, by omega⟩)
        fun k hk ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
          simp [pow_succ']
    rw [hshift_r, geom_sum_eq hr_lt.ne n]
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hfrac : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hfrac]
    have hle_div : r * ((1 - r ^ n) / (1 - r)) ≤ r * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le n]) h1mr_pos.le) hr_pos.le
    refine hle_div.trans ?_
    have hr_simp : r * (1 / (1 - r)) = 1 / (2 * (n : ℝ) - 1) := by dsimp [r]; field_simp
    rw [hr_simp]
    exact one_div_le_one_div_of_le hn_pos (by linarith)
  exact hstep1.trans ((sum_Ico_two_pow_rpow_le n α r hα_nonneg htwo_pow).trans hgeom)

/-- Kühn–Sickel–Ullrich cardinality bound for the hyperbolic cross index set
$\Lambda^{\mathsf{HCI}}_n$: $|\Lambda^{\mathsf{HCI}}_n| \le e \, n^{2 + \log_2 n}$ for all
$n \ge 1$. -/
theorem card_hyperbolicCross_le (n : ℕ) (hn : 1 ≤ n) :
    ((hyperbolicCross n).card : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ (2 + Real.logb 2 n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsub : hyperbolicCross 1 ⊆ {0} := by
      intro ν hν
      rw [Finset.mem_singleton]
      ext k
      exact ((mem_hyperbolicCross_iff (le_refl 1)).mp hν).2 k (Nat.zero_le k)
    have hcardR : ((hyperbolicCross 1).card : ℝ) ≤ 1 := by
      exact_mod_cast (by simpa using Finset.card_le_card hsub : (hyperbolicCross 1).card ≤ 1)
    simpa using hcardR.trans (Real.one_le_exp zero_le_one)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    set α : ℝ := 2 + Real.logb 2 n
    have hlog_ge1 : 1 ≤ Real.logb 2 n :=
      (Real.logb_self_eq_one (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2)
    have hα_nonneg : 0 ≤ α := by linarith
    have h1d_sum := sum_range_rpow_le_one_add_inv hn2
    let box : Finset (ℕ →₀ ℕ) := (Finset.range (n - 1)).finsupp fun _ ↦ Finset.range n
    have hhc_sub : hyperbolicCross n ⊆ box := fun ν hν ↦ by
      rw [hyperbolicCross, Finset.mem_filter] at hν
      exact hν.1
    have hcard_rankin :
        ((hyperbolicCross n).card : ℝ) ≤
          (n : ℝ) ^ α * ∑ ν ∈ box, (multiIndexProd ν : ℝ) ^ (-α) := by
      have hterm_le : ∀ ν ∈ hyperbolicCross n,
          (1 : ℝ) ≤ (n : ℝ) ^ α * (multiIndexProd ν : ℝ) ^ (-α) := by
        intro ν hν
        have hprod_le : (multiIndexProd ν : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast ((mem_hyperbolicCross_iff hn).mp hν).1
        have hprod_pos : 0 < (multiIndexProd ν : ℝ) := by
          exact_mod_cast one_le_multiIndexProd ν
        rw [Real.rpow_neg hprod_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos hprod_pos α)]
        exact Real.rpow_le_rpow hprod_pos.le hprod_le hα_nonneg
      calc
        ((hyperbolicCross n).card : ℝ) = ∑ _ν ∈ hyperbolicCross n, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ ν ∈ hyperbolicCross n, (n : ℝ) ^ α * (multiIndexProd ν : ℝ) ^ (-α) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ ν ∈ box, (n : ℝ) ^ α * (multiIndexProd ν : ℝ) ^ (-α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hhc_sub fun ν _ _ ↦
              mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (n : ℝ) ^ α * ∑ ν ∈ box, (multiIndexProd ν : ℝ) ^ (-α) := by rw [Finset.mul_sum]
    have hbox_sum :
        ∑ ν ∈ box, (multiIndexProd ν : ℝ) ^ (-α) =
          (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α)) ^ (n - 1) := by
      have hprod_term : ∀ ν ∈ box,
          (multiIndexProd ν : ℝ) ^ (-α) =
            ∏ k ∈ Finset.range (n - 1), ((ν k : ℝ) + 1) ^ (-α) := by
        intro ν hν
        rw [multiIndexProd_eq_prod_of_support_subset (Finset.mem_finsupp_iff.mp hν).1]
        push_cast
        exact rpow_finset_prod (Finset.range (n - 1)) (fun k ↦ (ν k : ℝ) + 1)
          (fun _ _ ↦ by positivity) (-α)
      rw [Finset.sum_congr rfl hprod_term]
      dsimp [box]
      simp only [Finset.finsupp, Finset.sum_map, Function.Embedding.coeFn_mk]
      trans ∑ p ∈ (Finset.range (n - 1)).pi (fun _ ↦ Finset.range n),
          ∏ x ∈ (Finset.range (n - 1)).attach, ((p x.1 x.2 : ℝ) + 1) ^ (-α)
      · refine Finset.sum_congr (by ext p; simp) fun p _ ↦ ?_
        rw [← Finset.prod_attach (Finset.range (n - 1))]
        exact Finset.prod_congr rfl fun x _ ↦ by rw [Finsupp.indicator_of_mem x.2]
      · rw [← Finset.prod_sum (Finset.range (n - 1)) (fun _ ↦ Finset.range n)
          (fun _ j ↦ ((j : ℝ) + 1) ^ (-α)), Finset.prod_const, Finset.card_range]
    have hexp_bound : (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α)) ^ (n - 1) ≤ Real.exp 1 := by
      have h1d_nonneg : 0 ≤ ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α) :=
        Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (by positivity) _
      have hpow1 := pow_le_pow_left₀ h1d_nonneg h1d_sum (n - 1)
      have hpow2 : (1 + 1 / (n : ℝ)) ^ (n - 1) ≤ (1 + 1 / (n : ℝ)) ^ n :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le n 1)
      have hpow3 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
      have hexp_eq : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
      exact hpow1.trans (hpow2.trans (hpow3.trans_eq hexp_eq))
    calc
      ((hyperbolicCross n).card : ℝ) ≤
          (n : ℝ) ^ α * ∑ ν ∈ box, (multiIndexProd ν : ℝ) ^ (-α) := hcard_rankin
      _ = (n : ℝ) ^ α * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (-α)) ^ (n - 1) := by
          rw [hbox_sum]
      _ ≤ (n : ℝ) ^ α * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg hn_pos.le α)
      _ = Real.exp 1 * (n : ℝ) ^ (2 + Real.logb 2 n) := mul_comm _ _

end LowerAndAnchoredSets

section Stechkin

private lemma exists_finset_weighted_stechkin_of_majorant_pos
    {ι : Type*} [DecidableEq ι] {u d : ι → ℝ} (hu : ∀ i, 1 ≤ u i) (hd : ∀ i, 0 ≤ d i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hd_sum : Summable fun i ↦ (u i) ^ 2 * (d i) ^ p)
    {k : ℝ} (hk : 0 < k)
    (hS_pos : 0 < ∑' j, (u j) ^ 2 * (d j) ^ p) :
    ∃ S : Finset ι,
      (∀ i, i ∈ S ↔ k ^ (-1 / p) * (∑' j, (u j) ^ 2 * (d j) ^ p) ^ (1 / p) < d i) ∧
      Matrix.weightedSupportCard u S ≤ k ∧
      Summable (fun i ↦ if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ∧
      (∑' i, if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ^ (1 / q) ≤
        k ^ (1 / q - 1 / p) * (∑' i, (u i) ^ 2 * (d i) ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hterm_nonneg : ∀ i, 0 ≤ (u i) ^ 2 * (d i) ^ p :=
    fun i ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hd i) _)
  set S_sum : ℝ := ∑' j, (u j) ^ 2 * (d j) ^ p
  set D_p : ℝ := S_sum ^ (1 / p)
  have hD_pos : 0 < D_p := Real.rpow_pos_of_pos hS_pos _
  set T : ℝ := k ^ (-1 / p) * D_p
  have hT_pos : 0 < T := mul_pos (Real.rpow_pos_of_pos hk _) hD_pos
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT_pos _
  have hTp_eq : T ^ p = S_sum / k := by
    dsimp [T, D_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) hD_pos.le,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hS_pos.le]
    have h1 : (-1 / p) * p = -1 := by field_simp
    have h2 : (1 / p) * p = 1 := by field_simp
    rw [h1, h2, Real.rpow_neg_one, Real.rpow_one, mul_comm, ← div_eq_mul_inv]
  have hfin_big : {i : ι | T ^ p ≤ (u i) ^ 2 * (d i) ^ p}.Finite := by
    simpa [Set.Finite, Filter.mem_cofinite] using
      hd_sum.tendsto_cofinite_zero.eventually_lt_const hTp_pos
  have hsub_fin : {i : ι | T < d i}.Finite := by
    refine hfin_big.subset fun i (hi : T < d i) ↦ ?_
    have hpow := Real.rpow_le_rpow hT_pos.le hi.le hp.le
    have hu_sq : 1 ≤ (u i) ^ 2 := by nlinarith [hu i]
    exact (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hu_sq hTp_pos.le).trans
        (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)))
  let S : Finset ι := hsub_fin.toFinset
  have hS_iff : ∀ i, i ∈ S ↔ T < d i := fun i ↦ hsub_fin.mem_toFinset
  have hcard_le : Matrix.weightedSupportCard u S ≤ k := by
    have hsum_Tp : T ^ p * Matrix.weightedSupportCard u S ≤ S_sum := by
      rw [Matrix.weightedSupportCard_def, Finset.mul_sum]
      calc
        ∑ i ∈ S, T ^ p * (u i) ^ 2 ≤ ∑ i ∈ S, (u i) ^ 2 * (d i) ^ p := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [mul_comm (T ^ p)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hT_pos.le ((hS_iff i).mp hi).le hp.le) (sq_nonneg _)
        _ ≤ ∑' i, (u i) ^ 2 * (d i) ^ p := hd_sum.sum_le_tsum S fun i _ ↦ hterm_nonneg i
    have hle_mul : T ^ p * Matrix.weightedSupportCard u S ≤ T ^ p * k := by
      rw [hTp_eq]
      exact (by rwa [hTp_eq] at hsum_Tp :
        (S_sum / k) * Matrix.weightedSupportCard u S ≤ S_sum).trans_eq (by field_simp)
    exact le_of_mul_le_mul_left hle_mul hTp_pos
  have hdom : ∀ i,
      (if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ≤ T ^ (q - p) * ((u i) ^ 2 * (d i) ^ p) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg hT_pos.le _) (hterm_nonneg i)
    · simp only [hi, ↓reduceIte]
      have hdi_le : d i ≤ T := not_lt.mp ((hS_iff i).not.mp hi)
      have hdq_eq : (d i) ^ q = (d i) ^ (q - p) * (d i) ^ p := by
        have hadd : (q - p) + p = q := sub_add_cancel q p
        rw [← Real.rpow_add' (hd i) (by linarith), hadd]
      calc
        (u i) ^ 2 * (d i) ^ q = (d i) ^ (q - p) * ((u i) ^ 2 * (d i) ^ p) := by
            rw [hdq_eq]; ring
        _ ≤ T ^ (q - p) * ((u i) ^ 2 * (d i) ^ p) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hd i) hdi_le (sub_nonneg.mpr hpq)) (hterm_nonneg i)
  have hq_nonneg : ∀ i, 0 ≤ if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q := fun i ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hd i) _)]
  have hq_sum : Summable fun i ↦ if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q :=
    (hd_sum.mul_left (T ^ (q - p))).of_nonneg_of_le hq_nonneg hdom
  have htsum_le : ∑' i, (if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ≤ T ^ (q - p) * S_sum :=
    (hq_sum.tsum_le_tsum hdom (hd_sum.mul_left _)).trans_eq tsum_mul_left
  have hT_simp : T ^ (q - p) * S_sum = (k ^ (1 / q - 1 / p) * D_p) ^ q := by
    have hS_eq : S_sum = D_p ^ p := by
      dsimp [D_p]
      rw [← Real.rpow_mul hS_pos.le, show (1 / p) * p = 1 by field_simp, Real.rpow_one]
    rw [hS_eq]
    dsimp [T]
    rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) hD_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hk.le _) hD_pos.le,
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hk.le, mul_assoc (k ^ _), ← Real.rpow_add hD_pos]
    rw [show (-1 / p) * (q - p) = (1 / q - 1 / p) * q by field_simp; ring,
      show q - p + p = q by ring]
  have hbound :
      (∑' i, if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ^ (1 / q) ≤
        k ^ (1 / q - 1 / p) * D_p := by
    calc
      (∑' i, if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ^ (1 / q)
          ≤ ((k ^ (1 / q - 1 / p) * D_p) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (tsum_nonneg hq_nonneg) (htsum_le.trans_eq hT_simp)
              (one_div_nonneg.mpr hq.le)
      _ = k ^ (1 / q - 1 / p) * D_p := by
            rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hk.le _) hD_pos.le),
              show q * (1 / q) = 1 by field_simp, Real.rpow_one]
  exact ⟨S, hS_iff, hcard_le, hq_sum, hbound⟩

/-- Master Markov-threshold weighted Stechkin inequality for any nonnegative majorant sequence
`d : ι → ℝ` and weights `u : ι → ℝ` satisfying `1 ≤ u i`. -/
theorem exists_finset_weighted_stechkin_of_majorant
    {ι : Type*} [DecidableEq ι] {u d : ι → ℝ} (hu : ∀ i, 1 ≤ u i) (hd : ∀ i, 0 ≤ d i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hd_sum : Summable fun i ↦ (u i) ^ 2 * (d i) ^ p)
    {k : ℝ} (hk : 0 < k) :
    ∃ S : Finset ι,
      (∀ i, i ∈ S ↔ k ^ (-1 / p) * (∑' j, (u j) ^ 2 * (d j) ^ p) ^ (1 / p) < d i) ∧
      Matrix.weightedSupportCard u S ≤ k ∧
      Summable (fun i ↦ if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ∧
      (∑' i, if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q) ^ (1 / q) ≤
        k ^ (1 / q - 1 / p) * (∑' i, (u i) ^ 2 * (d i) ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le zero_lt_one (hu i)
  have hterm_nonneg : ∀ i, 0 ≤ (u i) ^ 2 * (d i) ^ p :=
    fun i ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hd i) _)
  have hS_nonneg : 0 ≤ ∑' j, (u j) ^ 2 * (d j) ^ p := tsum_nonneg hterm_nonneg
  rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · have hD_zero : (∑' j, (u j) ^ 2 * (d j) ^ p) ^ (1 / p) = 0 := by
      rw [← hS_zero, Real.zero_rpow (one_div_ne_zero hp.ne')]
    have hall_zero : ∀ i, d i = 0 := by
      intro i
      have hprod_zero : (u i) ^ 2 * (d i) ^ p = 0 :=
        le_antisymm ((hd_sum.le_tsum i fun _ _ ↦ hterm_nonneg _).trans_eq hS_zero.symm)
          (hterm_nonneg i)
      rcases mul_eq_zero.mp hprod_zero with hu0 | hd0
      · exfalso
        have hpos : 0 < (u i) ^ 2 := sq_pos_of_pos (hu_pos i)
        linarith
      · exact (Real.rpow_eq_zero (hd i) hp.ne').mp hd0
    have hfn : (fun i : ι ↦ if i ∈ (∅ : Finset ι) then 0 else (u i) ^ 2 * (d i) ^ q) =
        fun _ ↦ 0 := by
      ext i
      simp [hall_zero i, hq.ne']
    refine ⟨∅, fun i ↦ ?_, by simp [hk.le], ?_, ?_⟩
    · rw [hD_zero]
      simp [hall_zero i]
    · rw [hfn]; exact summable_zero
    · rw [hfn, tsum_zero, Real.zero_rpow (one_div_ne_zero hq.ne'), hD_zero, mul_zero]
  · exact exists_finset_weighted_stechkin_of_majorant_pos hu hd hp hpq hd_sum hk hS_pos

/-- Weighted Stechkin inequality for any sequence `c : ι → V` in `InWeightedLp p u c`
(`∀ i, 1 ≤ u i`, `0 < p ≤ q`, `0 < k`). -/
theorem exists_finset_weighted_stechkin
    {ι V : Type*} [NormedAddCommGroup V] [DecidableEq ι] {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {c : ι → V} (hc : InWeightedLp p u c) {k : ℝ} (hk : 0 < k) :
    ∃ S : Finset ι,
      Matrix.weightedSupportCard u S ≤ k ∧
      weightedLpNorm q u (fun i ↦ if i ∈ S then 0 else c i) ≤
        k ^ (1 / q - 1 / p) * weightedLpNorm p u c := by
  have hu_pos : ∀ i, 0 < u i := fun i ↦ lt_of_lt_of_le zero_lt_one (hu i)
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let d : ι → ℝ := fun i ↦ ‖c i‖ / u i
  have hd : ∀ i, 0 ≤ d i := fun i ↦ div_nonneg (norm_nonneg _) (hu_pos i).le
  have hrew_p : (fun i ↦ (u i) ^ 2 * (d i) ^ p) = fun i ↦ (u i) ^ (2 - p) * ‖c i‖ ^ p :=
    funext fun i ↦ weighted_div_rpow_eq (hu_pos i) (norm_nonneg _)
  rw [inWeightedLp_def, ← hrew_p] at hc
  obtain ⟨S, _, hcard, _, hbound⟩ :=
    exists_finset_weighted_stechkin_of_majorant hu hd hp hpq hc hk
  refine ⟨S, hcard, ?_⟩
  rw [weightedLpNorm_def, weightedLpNorm_def, ← hrew_p]
  have hrew_q :
      (fun i ↦ (u i) ^ (2 - q) * ‖if i ∈ S then (0 : V) else c i‖ ^ q) =
        fun i ↦ if i ∈ S then 0 else (u i) ^ 2 * (d i) ^ q := by
    ext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, norm_zero, Real.zero_rpow hq.ne', mul_zero]
    · simp only [hi, ↓reduceIte]
      exact (weighted_div_rpow_eq (hu_pos i) (norm_nonneg _)).symm
  rwa [hrew_q]

/-- Unweighted Stechkin inequality (`u ≡ 1`, `k = s ≥ 1`). -/
theorem exists_finset_stechkin
    {ι V : Type*} [NormedAddCommGroup V] [DecidableEq ι] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {c : ι → V} (hc : Summable fun i ↦ ‖c i‖ ^ p) {s : ℕ} (hs : 1 ≤ s) :
    ∃ S : Finset ι,
      S.card ≤ s ∧
      (∑' i, if i ∈ S then 0 else ‖c i‖ ^ q) ^ (1 / q) ≤
        (s : ℝ) ^ (1 / q - 1 / p) * (∑' i, ‖c i‖ ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hc_w : InWeightedLp p (fun _ ↦ 1) c := by
    rw [inWeightedLp_def]
    simpa using hc
  obtain ⟨S, hcard, hbound⟩ :=
    exists_finset_weighted_stechkin (fun _ ↦ le_rfl) hp hpq hc_w hs_pos
  have hS_card : S.card ≤ s := by
    rw [Matrix.weightedSupportCard_def] at hcard
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcard
    exact_mod_cast hcard
  refine ⟨S, hS_card, ?_⟩
  rw [weightedLpNorm_def, weightedLpNorm_def] at hbound
  have h1 : (fun i ↦ (1 : ℝ) ^ (2 - q) * ‖if i ∈ S then (0 : V) else c i‖ ^ q) =
      fun i ↦ if i ∈ S then 0 else ‖c i‖ ^ q := by
    ext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, norm_zero, Real.zero_rpow hq.ne', mul_zero]
    · simp only [hi, ↓reduceIte, Real.one_rpow, one_mul]
  have h2 : (fun i ↦ (1 : ℝ) ^ (2 - p) * ‖c i‖ ^ p) = fun i ↦ ‖c i‖ ^ p := by
    ext i
    simp
  rwa [h1, h2] at hbound

private lemma exists_threshold_lowerSet_stechkin_of_majorant
    {V : Type*} [NormedAddCommGroup V] {d : (ℕ →₀ ℕ) → ℝ} (hd : ∀ ν, 0 ≤ d ν)
    (hd_anti : ∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hd_sum : Summable fun ν ↦ (d ν) ^ p) {s : ℕ} (hs : 1 ≤ s) :
    ∃ S : Finset (ℕ →₀ ℕ),
      (∀ ν, ν ∈ S ↔ (s : ℝ) ^ (-1 / p) * (∑' μ, (1 : ℝ) ^ 2 * (d μ) ^ p) ^ (1 / p) < d ν) ∧
      IsLowerSet (S : Set (ℕ →₀ ℕ)) ∧
      S.card ≤ s ∧
      ∀ (c : (ℕ →₀ ℕ) → V), (∀ ν, ‖c ν‖ ≤ d ν) →
        (∑' ν, if ν ∈ S then 0 else ‖c ν‖ ^ q) ^ (1 / q) ≤
          (s : ℝ) ^ (1 / q - 1 / p) * (∑' ν, (d ν) ^ p) ^ (1 / p) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hd_w : Summable fun ν ↦ (1 : ℝ) ^ 2 * (d ν) ^ p := by simpa using hd_sum
  obtain ⟨S, hS_iff, hcard, hq_sum, hbound⟩ :=
    exists_finset_weighted_stechkin_of_majorant (fun _ ↦ le_rfl) hd hp hpq hd_w hs_pos
  have hS_lower : IsLowerSet (S : Set (ℕ →₀ ℕ)) := fun ν μ hle hν ↦ by
    rw [Finset.mem_coe, hS_iff] at hν ⊢
    exact hν.trans_le (hd_anti hle)
  have hS_card : S.card ≤ s := by
    rw [Matrix.weightedSupportCard_def] at hcard
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcard
    exact_mod_cast hcard
  refine ⟨S, hS_iff, hS_lower, hS_card, fun c hc ↦ ?_⟩
  have hdom : ∀ ν,
      (if ν ∈ S then 0 else ‖c ν‖ ^ q) ≤ if ν ∈ S then 0 else (1 : ℝ) ^ 2 * (d ν) ^ q := by
    intro ν
    by_cases hν : ν ∈ S
    · simp [hν]
    · simp only [hν, ↓reduceIte, one_pow, one_mul]
      exact Real.rpow_le_rpow (norm_nonneg _) (hc ν) hq.le
  have hc_nonneg : ∀ ν, 0 ≤ if ν ∈ S then 0 else ‖c ν‖ ^ q := fun ν ↦ by
    split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (norm_nonneg _) _]
  have hc_sum : Summable fun ν ↦ if ν ∈ S then 0 else ‖c ν‖ ^ q :=
    hq_sum.of_nonneg_of_le hc_nonneg hdom
  have htsum_le :
      (∑' ν, if ν ∈ S then 0 else ‖c ν‖ ^ q) ^ (1 / q) ≤
        (∑' ν, if ν ∈ S then 0 else (1 : ℝ) ^ 2 * (d ν) ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow (tsum_nonneg hc_nonneg) (hc_sum.tsum_le_tsum hdom hq_sum)
      (one_div_nonneg.mpr hq.le)
  rw [show (∑' ν, (1 : ℝ) ^ 2 * (d ν) ^ p) ^ (1 / p) = (∑' ν, (d ν) ^ p) ^ (1 / p) by simp]
    at hbound
  exact htsum_le.trans hbound

/-- Lower-set Stechkin inequality on `ℕ →₀ ℕ`: for a nonnegative, antitone majorant `d` with
`Summable (fun ν ↦ (d ν) ^ p)` and `s ≥ 1`, there exists a finite lower set `S` of size at most
`s` attaining the $s^{1/q - 1/p}$ error bound uniformly over all sequences `c` majorized by `d`. -/
theorem exists_lowerSet_stechkin_of_majorant
    {V : Type*} [NormedAddCommGroup V] {d : (ℕ →₀ ℕ) → ℝ} (hd : ∀ ν, 0 ≤ d ν)
    (hd_anti : ∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hd_sum : Summable fun ν ↦ (d ν) ^ p) {s : ℕ} (hs : 1 ≤ s) :
    ∃ S : Finset (ℕ →₀ ℕ),
      IsLowerSet (S : Set (ℕ →₀ ℕ)) ∧
      S.card ≤ s ∧
      ∀ (c : (ℕ →₀ ℕ) → V), (∀ ν, ‖c ν‖ ≤ d ν) →
        (∑' ν, if ν ∈ S then 0 else ‖c ν‖ ^ q) ^ (1 / q) ≤
          (s : ℝ) ^ (1 / q - 1 / p) * (∑' ν, (d ν) ^ p) ^ (1 / p) := by
  obtain ⟨S, _, hS_lower, hS_card, hbound⟩ :=
    exists_threshold_lowerSet_stechkin_of_majorant (V := V) hd hd_anti hp hpq hd_sum hs
  exact ⟨S, hS_lower, hS_card, hbound⟩

/-- Anchored-set Stechkin inequality on `ℕ →₀ ℕ`: if the majorant `d` is also nonincreasing along
the canonical basis vectors `Finsupp.single j 1`, then the threshold set `S` is anchored. -/
theorem exists_anchoredSet_stechkin_of_majorant
    {V : Type*} [NormedAddCommGroup V] {d : (ℕ →₀ ℕ) → ℝ} (hd : ∀ ν, 0 ≤ d ν)
    (hd_anti : ∀ ⦃μ ν : ℕ →₀ ℕ⦄, μ ≤ ν → d ν ≤ d μ)
    (hd_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → d (Finsupp.single j 1) ≤ d (Finsupp.single i 1))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hd_sum : Summable fun ν ↦ (d ν) ^ p) {s : ℕ} (hs : 1 ≤ s) :
    ∃ S : Finset (ℕ →₀ ℕ),
      IsAnchoredSet (S : Set (ℕ →₀ ℕ)) ∧
      S.card ≤ s ∧
      ∀ (c : (ℕ →₀ ℕ) → V), (∀ ν, ‖c ν‖ ≤ d ν) →
        (∑' ν, if ν ∈ S then 0 else ‖c ν‖ ^ q) ^ (1 / q) ≤
          (s : ℝ) ^ (1 / q - 1 / p) * (∑' ν, (d ν) ^ p) ^ (1 / p) := by
  obtain ⟨S, hS_iff, hS_lower, hS_card, hbound⟩ :=
    exists_threshold_lowerSet_stechkin_of_majorant (V := V) hd hd_anti hp hpq hd_sum hs
  refine ⟨S, ⟨hS_lower, fun j hj i hij ↦ ?_⟩, hS_card, hbound⟩
  rw [Finset.mem_coe, hS_iff] at hj ⊢
  exact hj.trans_le (hd_mono hij)

end Stechkin

end Papers.arxiv_2404_03761
