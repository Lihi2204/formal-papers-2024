module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "A Note on
   Equivalent Conditions for Majorization", arXiv:2405.07787 (v1),
   https://arxiv.org/abs/2405.07787v1, DOI: https://doi.org/10.3934/math.2024419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import Papers.arxiv_2405_07787.InformationInequalities
public import Papers.arxiv_2405_07787.UpperTriangular

/-!
# Schur-Concavity and Improved Shannon Entropy Inequalities via Upper Triangular Majorization

This module formalizes Section 5 of Roberto Bruno and Ugo Vaccaro, *A Note on Equivalent
Conditions for Majorization*, `arXiv:2405.07787v1`:

1. **Schur-concave functions and classical entropy inequalities**: Schur-concavity on a domain
   $A \subseteq \mathbb{R}^n$ with respect to prefix majorization (`IsSchurConcaveOn`) bridged to
   canonical `TauCeti.IsSchurConcaveOn` on the ordered positive probability simplex $\mathcal{P}_n$,
   Ho–Verdú's relative-entropy strengthening
   $H(\mathbf{x}) \ge H(\mathbf{y}) + D(\mathbf{y} \Vert \mathbf{x})$ proved via the upper
   triangular row-stochastic characterization of majorization, Schur-concavity of base-$2$ Shannon
   entropy $H(\mathbf{x}) \ge H(\mathbf{y})$ over $\mathcal{P}_n$, and the doubly stochastic
   Dobrushin ergodicity bound
   $H(\mathbf{x}) \ge \alpha(\mathbf{P}) \log_2 n + (1 - \alpha(\mathbf{P})) H(\mathbf{y}) \ge
   H(\mathbf{y})$.
2. **Strict cross-entropy lower bound for the greedy $B$-transform product**: proof that for any
   distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with $\mathbf{x} \prec \mathbf{y}$, the
   upper triangular matrix $\mathbf{U} = \prod_{i=1}^s \mathbf{B}^i$ constructed by the greedy
   $B$-transform sequence satisfies
   $\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{U})_i) > \log_2 n$, established via the first
   step strict inequality for $\mathbf{B}^1$ and the inductive prefix-product increment inequality
   for $\mathbf{C}\mathbf{B}^\ell$.
3. **Improved Shannon entropy lower bound via upper triangular $B$-transforms**: proof that
   $\mathbf{U}$ is column-allowable and satisfies the two-part entropy inequality
   $$H(\mathbf{x}) \ge (1 - \alpha(\mathbf{U})) H(\mathbf{y}) +
   \sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} -
   (1 - \alpha(\mathbf{U})) \log_2 n >
   \alpha(\mathbf{U}) \log_2 n + (1 - \alpha(\mathbf{U})) H(\mathbf{y}) \ge H(\mathbf{y}).$$
4. **Concrete non-vacuity witnesses**: explicit verification on the paper's four-dimensional
   probability distributions $\mathbf{x} = [0.3, 0.3, 0.3, 0.1]$ and
   $\mathbf{y} = [0.6, 0.2, 0.1, 0.1]$ (`example_theorem_application_witness`), together with a
   three-dimensional witness (`example3_theorem_application_witness`) having strictly positive
   Dobrushin ergodicity coefficient $\alpha(\mathbf{U}) = 1/5 > 0$.

## Main declarations

- `Papers.arxiv_2405_07787.IsSchurConcaveOn`,
  `Papers.arxiv_2405_07787.isSchurConcaveOn_orderedPosProbSimplex_iff`
- `Papers.arxiv_2405_07787.shannonEntropyLog2_ge_add_relativeEntropyLog2`,
  `Papers.arxiv_2405_07787.shannonEntropyLog2_ge_of_prefixMajorizedBy`,
  `Papers.arxiv_2405_07787.isSchurConcaveOn_shannonEntropyLog2`,
  `Papers.arxiv_2405_07787.tauCeti_isSchurConcaveOn_shannonEntropyLog2`,
  `Papers.arxiv_2405_07787.shannonEntropyLog2_ge_dobrushin_doublyStochastic`
- `Papers.arxiv_2405_07787.lemma_gt_log_n_first_step`,
  `Papers.arxiv_2405_07787.lemma_gt_log_n_inductive_step`,
  `Papers.arxiv_2405_07787.lemma_gt_log_n`,
  `Papers.arxiv_2405_07787.lemma_gt_log_n_majorizedBy`
- `Papers.arxiv_2405_07787.greedyUpperMatrix_isColumnAllowable`,
  `Papers.arxiv_2405_07787.theorem_application`,
  `Papers.arxiv_2405_07787.theorem_application_majorizedBy`,
  `Papers.arxiv_2405_07787.theorem_application_full_chain`
- `Papers.arxiv_2405_07787.exampleProbX`,
  `Papers.arxiv_2405_07787.exampleProbY`,
  `Papers.arxiv_2405_07787.greedyUpperMatrix_exampleProbX_exampleProbY`,
  `Papers.arxiv_2405_07787.example_theorem_application_witness`,
  `Papers.arxiv_2405_07787.example3_theorem_application_witness`

## Source correspondence

Read against `main.tex` (Section 5, lines 870–1083):

- Section 5 Schur-concavity and Eq. (5.1) (`\label{eq:simple_property}`, lines 871–886):
  `IsSchurConcaveOn`, `isSchurConcaveOn_orderedPosProbSimplex_iff`,
  `shannonEntropyLog2_ge_of_prefixMajorizedBy`,
  `shannonEntropyLog2_ge_of_majorizedBy`,
  `isSchurConcaveOn_shannonEntropyLog2`,
  `tauCeti_isSchurConcaveOn_shannonEntropyLog2`.
- Eq. (5.2) (`\label{eq:HV}`, lines 889–894):
  `shannonEntropyLog2_ge_add_relativeEntropyLog2`,
  `shannonEntropyLog2_ge_add_relativeEntropyLog2_majorizedBy`.
- Eq. (5.3) (`\label{simpleimproved}`, lines 899–908):
  `shannonEntropyLog2_ge_dobrushin_doublyStochastic`.
- Lemma 5.3 (`\label{lemma:>log_n}`, lines 947–1050) and Eqs. (5.9)–(5.10):
  `lemma_gt_log_n_first_step`, `lemma_gt_log_n_inductive_step`,
  `lemma_gt_log_n_inductive_step_ratio`, `lemma_gt_log_n`, `lemma_gt_log_n_majorizedBy`.
- Theorem 5.1 (`\label{th:application}`, lines 917–928 and 1052–1082):
  `greedyUpperMatrix_isColumnAllowable`, `theorem_application`,
  `theorem_application_majorizedBy`,
  `theorem_application_full_chain`, `theorem_application_full_chain_majorizedBy`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Real

namespace Papers.arxiv_2405_07787

/-! ### 1. Bridges between `orderedPosProbSimplex`, ordered vectors, and majorization -/

section SimplexBridges

variable {n : ℕ}

/-- Every vector in the positive probability simplex has nonnegative components. -/
theorem isNonnegVec_of_mem_posProbSimplex {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) : IsNonnegVec x :=
  isNonnegVec_iff.mpr fun i ↦ nonneg_of_mem_posProbSimplex hx i

/-- Every vector in the ordered positive probability simplex $\mathcal{P}_n$ has nonnegative
components. -/
theorem isNonnegVec_of_mem_orderedPosProbSimplex {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : IsNonnegVec x :=
  isNonnegVec_iff.mpr fun i ↦ nonneg_of_mem_orderedPosProbSimplex hx i

/-- Every vector in the ordered positive probability simplex $\mathcal{P}_n$ is an ordered
nonnegative vector. -/
theorem isOrderedNonnegVec_of_mem_orderedPosProbSimplex {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : IsOrderedNonnegVec x :=
  isOrderedNonnegVec_iff.mpr
    ⟨antitone_of_mem_orderedPosProbSimplex hx, fun i ↦ nonneg_of_mem_orderedPosProbSimplex hx i⟩

/-- On the ordered positive probability simplex $\mathcal{P}_n$, `PrefixMajorizedBy` and
`TauCeti.MajorizedBy` are equivalent. -/
theorem prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n) :
    PrefixMajorizedBy x y ↔ TauCeti.MajorizedBy x y :=
  prefixMajorizedBy_iff_majorizedBy_of_antitone
    (antitone_of_mem_orderedPosProbSimplex hx) (antitone_of_mem_orderedPosProbSimplex hy)

end SimplexBridges

/-! ### 2. Schur-concave functions and classical entropy inequalities -/

section SchurConcavityAndClassicalBounds

variable {n : ℕ}

/-- A real-valued function $\phi : \mathbb{R}^n \to \mathbb{R}$ is Schur-concave on a domain
$A \subseteq \mathbb{R}^n$ (with respect to prefix majorization `PrefixMajorizedBy`) if for all
$\mathbf{x}, \mathbf{y} \in A$, $\mathbf{x} \prec \mathbf{y}$ implies
$\phi(\mathbf{y}) \le \phi(\mathbf{x})$. -/
def IsSchurConcaveOn (A : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin n → ℝ⦄, x ∈ A → y ∈ A → PrefixMajorizedBy x y → φ y ≤ φ x

/-- Definitional expansion of `IsSchurConcaveOn`. -/
theorem isSchurConcaveOn_def (A : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsSchurConcaveOn A φ ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ A → y ∈ A → PrefixMajorizedBy x y → φ y ≤ φ x := by
  rfl

@[simp, grind =]
theorem isSchurConcaveOn_iff {A : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn A φ ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ A → y ∈ A → PrefixMajorizedBy x y → φ y ≤ φ x := by
  rfl

/-- On the ordered positive probability simplex $\mathcal{P}_n$, prefix-majorization
Schur-concavity (`IsSchurConcaveOn`) coincides with canonical `TauCeti.IsSchurConcaveOn`. -/
theorem isSchurConcaveOn_orderedPosProbSimplex_iff {φ : (Fin n → ℝ) → ℝ} :
    IsSchurConcaveOn (orderedPosProbSimplex n) φ ↔
      TauCeti.IsSchurConcaveOn (orderedPosProbSimplex n) φ := by
  simp only [isSchurConcaveOn_iff, TauCeti.isSchurConcaveOn_iff]
  constructor
  · intro h x hx y hy hxy
    exact h hx hy ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy)
  · intro h x y hx hy hxy
    exact h hx hy ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mp hxy)

/-- If $\mathbf{y}$ has nonnegative components, $\mathbf{U}$ is upper triangular and
row-stochastic, $\mathbf{x} = \mathbf{y}\mathbf{U}$, and $g : \mathrm{Fin}\ n \to \mathbb{R}$ is
monotone, then $\sum_{i=1}^n y_i g(i) \le \sum_{j=1}^n x_j g(j)$. -/
theorem sum_mul_le_of_vecMul_isUpperTriangularRowStochastic {x y : Fin n → ℝ}
    (hy : IsNonnegVec y) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUpperTriangularRowStochastic U) (hxU : x = y ᵥ* U)
    {g : Fin n → ℝ} (hg : Monotone g) :
    ∑ i : Fin n, y i * g i ≤ ∑ j : Fin n, x j * g j := by
  subst hxU
  rcases isUpperTriangularRowStochastic_iff.mp hU with ⟨hUtri, hUstoch⟩
  rw [mem_rowStochastic_iff_sum] at hUstoch
  rcases hUstoch with ⟨hUnonneg, hUrow⟩
  have h_lhs :
      ∑ i : Fin n, y i * g i = ∑ i : Fin n, ∑ j : Fin n, y i * U i j * g i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hUrow i, mul_one]
  have h_rhs :
      ∑ j : Fin n, (y ᵥ* U) j * g j = ∑ i : Fin n, ∑ j : Fin n, y i * U i j * g j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h_lhs, h_rhs]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rcases lt_or_ge j i with hji | hij
  · rw [hUtri hji, mul_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hg hij)
      (mul_nonneg (isNonnegVec_iff.mp hy i) (hUnonneg i j))

/-- **Ho–Verdú relative-entropy strengthening of Shannon entropy Schur-concavity**:
for any $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`,
$H(\mathbf{y}) + D(\mathbf{y} \Vert \mathbf{x}) \le H(\mathbf{x})$. -/
theorem shannonEntropyLog2_ge_add_relativeEntropyLog2 {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) :
    shannonEntropyLog2 y + relativeEntropyLog2 y x ≤ shannonEntropyLog2 x := by
  rw [shannonEntropyLog2_add_relativeEntropyLog2
      (pos_of_mem_orderedPosProbSimplex hx) (pos_of_mem_orderedPosProbSimplex hy),
    shannonEntropyLog2_eq_sum_log_inv x]
  have hx_nonneg : IsNonnegVec x := isNonnegVec_of_mem_orderedPosProbSimplex hx
  have hy_nonneg : IsNonnegVec y := isNonnegVec_of_mem_orderedPosProbSimplex hy
  have hmono : Monotone (fun i : Fin n ↦ Real.logb 2 (1 / x i)) := by
    intro i j hij
    exact Real.logb_le_logb_of_le one_lt_two
      (one_div_pos.mpr (pos_of_mem_orderedPosProbSimplex hx i))
      (one_div_le_one_div_of_le (pos_of_mem_orderedPosProbSimplex hx j)
        (antitone_of_mem_orderedPosProbSimplex hx hij))
  exact sum_mul_le_of_vecMul_isUpperTriangularRowStochastic hy_nonneg
    (greedyUpperMatrix_isUpperTriangularRowStochastic hx_nonneg hy_nonneg hxy)
    (vecMul_greedyUpperMatrix hx_nonneg hy_nonneg hxy).symm hmono

/-- **Ho–Verdú relative-entropy strengthening of Shannon entropy Schur-concavity**
(with `TauCeti.MajorizedBy`): for any $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with
`TauCeti.MajorizedBy x y`, $H(\mathbf{y}) + D(\mathbf{y} \Vert \mathbf{x}) \le H(\mathbf{x})$. -/
theorem shannonEntropyLog2_ge_add_relativeEntropyLog2_majorizedBy {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) :
    shannonEntropyLog2 y + relativeEntropyLog2 y x ≤ shannonEntropyLog2 x :=
  shannonEntropyLog2_ge_add_relativeEntropyLog2 hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy)

/-- **Monotonicity of Shannon entropy under prefix majorization on $\mathcal{P}_n$**:
for any $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`,
$H(\mathbf{y}) \le H(\mathbf{x})$. -/
theorem shannonEntropyLog2_ge_of_prefixMajorizedBy {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) :
    shannonEntropyLog2 y ≤ shannonEntropyLog2 x := by
  have hhv := shannonEntropyLog2_ge_add_relativeEntropyLog2 hx hy hxy
  have hkl := relativeEntropyLog2_nonneg_of_mem_orderedPosProbSimplex hy hx
  linarith

/-- **Monotonicity of Shannon entropy under majorization on $\mathcal{P}_n$**:
for any $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `TauCeti.MajorizedBy x y`,
$H(\mathbf{y}) \le H(\mathbf{x})$. -/
theorem shannonEntropyLog2_ge_of_majorizedBy {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) :
    shannonEntropyLog2 y ≤ shannonEntropyLog2 x :=
  shannonEntropyLog2_ge_of_prefixMajorizedBy hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy)

/-- Base-$2$ Shannon entropy `shannonEntropyLog2` is Schur-concave on the ordered positive
probability simplex $\mathcal{P}_n$ with respect to `PrefixMajorizedBy`. -/
theorem isSchurConcaveOn_shannonEntropyLog2 (n : ℕ) :
    IsSchurConcaveOn (orderedPosProbSimplex n) shannonEntropyLog2 := by
  exact fun _ _ hx hy hxy ↦ shannonEntropyLog2_ge_of_prefixMajorizedBy hx hy hxy

/-- Base-$2$ Shannon entropy `shannonEntropyLog2` is Schur-concave on the ordered positive
probability simplex $\mathcal{P}_n$ in the canonical sense of `TauCeti.IsSchurConcaveOn`. -/
theorem tauCeti_isSchurConcaveOn_shannonEntropyLog2 (n : ℕ) :
    TauCeti.IsSchurConcaveOn (orderedPosProbSimplex n) shannonEntropyLog2 :=
  isSchurConcaveOn_orderedPosProbSimplex_iff.mp (isSchurConcaveOn_shannonEntropyLog2 n)

/-- **Doubly stochastic Dobrushin ergodicity strengthening of Shannon entropy Schur-concavity**:
if $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ and $\mathbf{P}$ is a doubly stochastic matrix such
that $\mathbf{x} = \mathbf{y}\mathbf{P}$, then
$H(\mathbf{x}) \ge \alpha(\mathbf{P}) \log_2 n + (1 - \alpha(\mathbf{P})) H(\mathbf{y}) \ge
H(\mathbf{y})$. -/
theorem shannonEntropyLog2_ge_dobrushin_doublyStochastic [Nonempty (Fin n)]
    {x y : Fin n → ℝ} (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ doublyStochastic ℝ (Fin n))
    (hxP : x = y ᵥ* P) :
    shannonEntropyLog2 x ≥
        dobrushinErgodicity P * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity P) * shannonEntropyLog2 y ∧
      dobrushinErgodicity P * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity P) * shannonEntropyLog2 y ≥
        shannonEntropyLog2 y := by
  have hP_row : P ∈ Matrix.rowStochastic ℝ (Fin n) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP).1
  have hP_allow : IsColumnAllowable P := isColumnAllowable_of_mem_doublyStochastic hP
  have hbound := shannonEntropyLog2_ge_of_vecMul_rowStochastic hP_row hP_allow
    (mem_posProbSimplex_of_mem_orderedPosProbSimplex hx)
    (mem_posProbSimplex_of_mem_orderedPosProbSimplex hy) hxP
  rw [uniformProbVec_vecMul_of_mem_doublyStochastic hP] at hbound
  have hcross :
      ∑ i : Fin n, x i * Real.logb 2 (1 / uniformProbVec n i) = Real.logb 2 (n : ℝ) := by
    calc ∑ i : Fin n, x i * Real.logb 2 (1 / uniformProbVec n i)
        = ∑ i : Fin n, x i * Real.logb 2 (n : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [uniformProbVec_apply, one_div_one_div]
      _ = (∑ i : Fin n, x i) * Real.logb 2 (n : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = Real.logb 2 (n : ℝ) := by rw [sum_eq_one_of_mem_orderedPosProbSimplex hx, one_mul]
  rw [hcross] at hbound
  have hα_nonneg : 0 ≤ dobrushinErgodicity P := dobrushinErgodicity_nonneg hP_row
  have hy_le : shannonEntropyLog2 y ≤ Real.logb 2 (n : ℝ) :=
    shannonEntropyLog2_le_logb_card_of_mem_orderedPosProbSimplex hy
  have hdiff_nonneg : 0 ≤ dobrushinErgodicity P * (Real.logb 2 (n : ℝ) - shannonEntropyLog2 y) :=
    mul_nonneg hα_nonneg (sub_nonneg.mpr hy_le)
  exact ⟨by linarith, by linarith⟩

end SchurConcavityAndClassicalBounds

/-! ### 3. Strict cross-entropy lower bound for the greedy $B$-transform product (Lemma 5.3) -/

section StrictCrossEntropyBound

variable {n : ℕ}

/-- Scalar logarithm inequality underlying the strict cross-entropy increment at each
$B$-transform step: for $t \in (0, 1)$, $r \in (0, 1]$, and $0 < x_k \le x_j$,
$$0 < x_k \log_2 \frac{1}{1 - t^2} \le
x_j \log_2 \frac{1}{1 - t} + x_k \log_2 \frac{1}{1 + t r}.$$ -/
private lemma logb_inv_one_sub_sq_pos_and_le {t r xj xk : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hxk0 : 0 < xk) (hxjk : xk ≤ xj) :
    0 < xk * Real.logb 2 (1 / (1 - t ^ 2)) ∧
      xk * Real.logb 2 (1 / (1 - t ^ 2)) ≤
        xj * Real.logb 2 (1 / (1 - t)) + xk * Real.logb 2 (1 / (1 + t * r)) := by
  have h1_sub_t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1_add_tr_pos : 0 < 1 + t * r := by positivity
  have htr_le_t : t * r ≤ t := mul_le_of_le_one_right ht0.le hr1
  have hprod_pos : 0 < (1 - t) * (1 + t * r) := mul_pos h1_sub_t_pos h1_add_tr_pos
  have hprod_le : (1 - t) * (1 + t * r) ≤ 1 - t ^ 2 := by
    calc (1 - t) * (1 + t * r)
        ≤ (1 - t) * (1 + t) :=
          mul_le_mul_of_nonneg_left (by linarith) h1_sub_t_pos.le
      _ = 1 - t ^ 2 := by ring
  have h1_sub_sq_pos : 0 < 1 - t ^ 2 := lt_of_lt_of_le hprod_pos hprod_le
  have h1_sub_sq_lt_one : 1 - t ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos ht0)
  have hlog_sq_pos : 0 < Real.logb 2 (1 / (1 - t ^ 2)) :=
    Real.logb_pos one_lt_two (one_lt_one_div h1_sub_sq_pos h1_sub_sq_lt_one)
  have hlog_t_nonneg : 0 ≤ Real.logb 2 (1 / (1 - t)) :=
    Real.logb_nonneg one_lt_two
      ((one_le_div h1_sub_t_pos).mpr (sub_le_self 1 ht0.le))
  refine ⟨mul_pos hxk0 hlog_sq_pos, ?_⟩
  have hstep1 :
      xk * Real.logb 2 (1 / (1 - t ^ 2)) ≤
        xk * Real.logb 2 (1 / ((1 - t) * (1 + t * r))) := by
    refine mul_le_mul_of_nonneg_left ?_ hxk0.le
    exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr h1_sub_sq_pos)
      (one_div_le_one_div_of_le hprod_pos hprod_le)
  have hstep2 :
      xk * Real.logb 2 (1 / ((1 - t) * (1 + t * r))) =
        xk * Real.logb 2 (1 / (1 - t)) + xk * Real.logb 2 (1 / (1 + t * r)) := by
    have hdiv_mul :
        1 / ((1 - t) * (1 + t * r)) = (1 / (1 - t)) * (1 / (1 + t * r)) :=
      (one_div_mul_one_div (1 - t) (1 + t * r)).symm
    rw [hdiv_mul,
      Real.logb_mul (one_div_pos.mpr h1_sub_t_pos).ne' (one_div_pos.mpr h1_add_tr_pos).ne',
      mul_add]
  have hstep3 :
      xk * Real.logb 2 (1 / (1 - t)) ≤ xj * Real.logb 2 (1 / (1 - t)) :=
    mul_le_mul_of_nonneg_right hxjk hlog_t_nonneg
  linarith

private lemma sum_eq_add_of_ne {j k : Fin n} (hjk : j ≠ k) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, i ≠ j → i ≠ k → f i = 0) :
    ∑ i : Fin n, f i = f j + f k := by
  rw [← Finset.sum_subset (s₁ := {j, k}) (Finset.subset_univ _)
    (fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hf i hi.1 hi.2),
    Finset.sum_pair hjk]

/-- Formula for the $i$-th coordinate of $\mathbf{u}\mathbf{M}$ as
$(1 / n) \sum_{r=1}^n M_{r i}$. -/
theorem uniformProbVec_vecMul_apply (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (uniformProbVec n ᵥ* M) i = (1 / (n : ℝ)) * ∑ r : Fin n, M r i := by
  simp only [vecMul, dotProduct, uniformProbVec_apply, Finset.mul_sum]

/-- If $0 < n$ and column $i$ of $\mathbf{M}$ has positive sum, then
$(\mathbf{u}\mathbf{M})_i > 0$. -/
theorem uniformProbVec_vecMul_pos_of_colSum_pos (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} (hcol : 0 < ∑ r : Fin n, M r i) :
    0 < (uniformProbVec n ᵥ* M) i := by
  rw [uniformProbVec_vecMul_apply]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hcol

/-- Ratio cancelation of the $1 / n$ factor in $(\mathbf{u}\mathbf{C})_i / (\mathbf{u}\mathbf{D})_i$
when $0 < n$. -/
theorem uniformProbVec_vecMul_div_uniformProbVec_vecMul (hn : 0 < n)
    (C D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (uniformProbVec n ᵥ* C) i / (uniformProbVec n ᵥ* D) i =
      (∑ r : Fin n, C r i) / ∑ r : Fin n, D r i := by
  have hn_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [uniformProbVec_vecMul_apply, uniformProbVec_vecMul_apply,
    mul_div_mul_left _ _ hn_ne]

/-- Decomposition of $\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{M})_i)$ into
$\log_2 n + \sum_{i=1}^n x_i \log_2(1 / \sum_{r=1}^n M_{r i})$ for any
$\mathbf{x} \in \mathcal{P}_n$ and any matrix $\mathbf{M}$ with strictly positive column sums. -/
theorem sum_mul_logb_inv_uniformProbVec_vecMul {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ i : Fin n, 0 < ∑ r : Fin n, M r i) :
    ∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* M) i) =
      Real.logb 2 (n : ℝ) +
        ∑ i : Fin n, x i * Real.logb 2 (1 / ∑ r : Fin n, M r i) := by
  have hn : 0 < n := card_pos_of_mem_orderedPosProbSimplex hx
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_n : Real.logb 2 (n : ℝ) = ∑ i : Fin n, x i * Real.logb 2 (n : ℝ) := by
    rw [← Finset.sum_mul, sum_eq_one_of_mem_orderedPosProbSimplex hx, one_mul]
  rw [hlog_n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol_i : 0 < ∑ r : Fin n, M r i := hcol i
  have hinv_eq :
      1 / (uniformProbVec n ᵥ* M) i = (n : ℝ) * (1 / ∑ r : Fin n, M r i) := by
    rw [uniformProbVec_vecMul_apply]
    field_simp [hn_pos.ne', hcol_i.ne']
  rw [hinv_eq, Real.logb_mul hn_pos.ne' (one_div_pos.mpr hcol_i).ne', mul_add]

/-- **Inductive prefix-product increment inequality (log-ratio form)**:
for any $\mathbf{x} \in \mathcal{P}_n$, disjoint index sets `Spos` and `Sneg`, prefix product
$\mathbf{C}$ satisfying `IsStrictBProductOn Spos Sneg C`, and strict $B$-transform step
$\mathbf{B}$ satisfying `IsStrictBStepOn Spos Sneg B`,
$$\sum_{i=1}^n x_i \log_2 \frac{(\mathbf{u}\mathbf{C})_i}{(\mathbf{u}(\mathbf{C}\mathbf{B}))_i}
> 0.$$ -/
theorem lemma_gt_log_n_inductive_step_ratio {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {Spos Sneg : Finset (Fin n)}
    (hdisj : Disjoint Spos Sneg) {C B : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsStrictBProductOn Spos Sneg C) (hB : IsStrictBStepOn Spos Sneg B) :
    0 < ∑ i : Fin n,
      x i * Real.logb 2
        ((uniformProbVec n ᵥ* C) i / (uniformProbVec n ᵥ* (C * B)) i) := by
  have hn : 0 < n := card_pos_of_mem_orderedPosProbSimplex hx
  rcases isStrictBStepOn_iff.mp hB with ⟨j, k, t, hj, hk, hjk, ht0, ht1, rfl⟩
  have hratio_eq :
      (∑ i : Fin n,
        x i * Real.logb 2
          ((uniformProbVec n ᵥ* C) i /
            (uniformProbVec n ᵥ* (C * bTransformMatrix j k t)) i)) =
      ∑ i : Fin n,
        x i * Real.logb 2
          ((∑ r : Fin n, C r i) /
            ∑ r : Fin n, (C * bTransformMatrix j k t) r i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uniformProbVec_vecMul_div_uniformProbVec_vecMul hn]
  rw [hratio_eq]
  rw [sum_eq_add_of_ne hjk.ne
    (fun i ↦ x i * Real.logb 2
      ((∑ r : Fin n, C r i) / ∑ r : Fin n, (C * bTransformMatrix j k t) r i))
    (fun i hij hik ↦ by
      rw [hC.colSum_mul_bTransformMatrix_of_ne hdisj hj t hij hik,
        div_self (hC.colSum_pos i).ne', Real.logb_one, mul_zero])]
  have hCjj_pos : 0 < C j j := hC.diag_pos j
  have hCjj_le : C j j ≤ 1 := hC.diag_le_one j
  have hcol_k_ge : 1 ≤ ∑ r : Fin n, C r k := hC.one_le_colSum_of_mem_sneg hdisj hk
  have hcol_k_pos : 0 < ∑ r : Fin n, C r k := hC.colSum_pos k
  have hsource_div :
      (∑ r : Fin n, C r j) / ∑ r : Fin n, (C * bTransformMatrix j k t) r j =
        1 / (1 - t) := by
    rw [hC.colSum_eq_diag_of_mem_spos hdisj hj,
      hC.colSum_mul_bTransformMatrix_source hdisj hj hjk.ne t]
    exact (div_mul_cancel_right₀ hCjj_pos.ne' (1 - t)).trans (one_div (1 - t)).symm
  let r : ℝ := C j j / ∑ r : Fin n, C r k
  have hr_pos : 0 < r := div_pos hCjj_pos hcol_k_pos
  have hr_le_one : r ≤ 1 := div_le_one_of_le₀ (hCjj_le.trans hcol_k_ge) hcol_k_pos.le
  have htarget_div :
      (∑ m : Fin n, C m k) / ∑ m : Fin n, (C * bTransformMatrix j k t) m k =
        1 / (1 + t * r) := by
    rw [hC.colSum_mul_bTransformMatrix_target hdisj hj hjk.ne t]
    have hdenom :
        (∑ m : Fin n, C m k) + t * C j j = (∑ m : Fin n, C m k) * (1 + t * r) := by
      dsimp only [r]
      calc (∑ m : Fin n, C m k) + t * C j j
          = (∑ m : Fin n, C m k) + t * ((∑ m : Fin n, C m k) * (C j j / ∑ m : Fin n, C m k)) := by
            rw [mul_div_cancel₀ _ hcol_k_pos.ne']
        _ = (∑ m : Fin n, C m k) * (1 + t * (C j j / ∑ m : Fin n, C m k)) := by ring
    rw [hdenom]
    exact (div_mul_cancel_left₀ hcol_k_pos.ne' (1 + t * r)).trans (one_div (1 + t * r)).symm
  rw [hsource_div, htarget_div]
  have hlog := logb_inv_one_sub_sq_pos_and_le ht0 ht1 hr_pos hr_le_one
    (pos_of_mem_orderedPosProbSimplex hx k)
    (antitone_of_mem_orderedPosProbSimplex hx hjk.le)
  exact lt_of_lt_of_le hlog.1 hlog.2

/-- **Inductive prefix-product increment inequality (difference form)**:
for any $\mathbf{x} \in \mathcal{P}_n$, disjoint index sets `Spos` and `Sneg`, prefix product
$\mathbf{C}$ satisfying `IsStrictBProductOn Spos Sneg C`, and strict $B$-transform step
$\mathbf{B}$ satisfying `IsStrictBStepOn Spos Sneg B`,
$$\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}(\mathbf{C}\mathbf{B}))_i} -
\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{C})_i} =
\sum_{i=1}^n x_i \log_2 \frac{(\mathbf{u}\mathbf{C})_i}{(\mathbf{u}(\mathbf{C}\mathbf{B}))_i}
> 0.$$ -/
theorem lemma_gt_log_n_inductive_step {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {Spos Sneg : Finset (Fin n)}
    (hdisj : Disjoint Spos Sneg) {C B : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsStrictBProductOn Spos Sneg C) (hB : IsStrictBStepOn Spos Sneg B) :
    (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* (C * B)) i)) -
        (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* C) i)) =
      (∑ i : Fin n,
        x i * Real.logb 2
          ((uniformProbVec n ᵥ* C) i / (uniformProbVec n ᵥ* (C * B)) i)) ∧
    0 < (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* (C * B)) i)) -
        (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* C) i)) := by
  have hn : 0 < n := card_pos_of_mem_orderedPosProbSimplex hx
  have hCB : IsStrictBProductOn Spos Sneg (C * B) := hC.mul hB hdisj
  have heq :
      (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* (C * B)) i)) -
          (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* C) i)) =
        ∑ i : Fin n,
          x i * Real.logb 2
            ((uniformProbVec n ᵥ* C) i / (uniformProbVec n ᵥ* (C * B)) i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have huC_pos : 0 < (uniformProbVec n ᵥ* C) i :=
      uniformProbVec_vecMul_pos_of_colSum_pos hn (hC.colSum_pos i)
    have huCB_pos : 0 < (uniformProbVec n ᵥ* (C * B)) i :=
      uniformProbVec_vecMul_pos_of_colSum_pos hn (hCB.colSum_pos i)
    rw [← mul_sub, one_div, one_div, Real.logb_inv, Real.logb_inv, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg, ← Real.logb_div huC_pos.ne' huCB_pos.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact lemma_gt_log_n_inductive_step_ratio hx hdisj hC hB

/-- **First-step strict cross-entropy lower bound**:
for any $\mathbf{x} \in \mathcal{P}_n$ and any single strict $B$-transform matrix
$\mathbf{B}_1 = \mathrm{bTransformMatrix}\ j\ k\ t$ with $j < k$ and $0 < t < 1$,
$$\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{B}_1)_i} > \log_2 n.$$ -/
theorem lemma_gt_log_n_first_step {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {j k : Fin n} {t : ℝ}
    (hjk : j < k) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.logb 2 (n : ℝ) <
      ∑ i : Fin n,
        x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* bTransformMatrix j k t) i) := by
  let Spos : Finset (Fin n) := {j}
  let Sneg : Finset (Fin n) := {k}
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_singleton.mpr hjk.ne
  have hC : IsStrictBProductOn Spos Sneg (1 : Matrix (Fin n) (Fin n) ℝ) :=
    isStrictBProductOn_one Spos Sneg
  have hB : IsStrictBStepOn Spos Sneg (bTransformMatrix j k t) :=
    isStrictBStepOn_iff.mpr
      ⟨j, k, t, Finset.mem_singleton_self j, Finset.mem_singleton_self k, hjk, ht0, ht1, rfl⟩
  have hstep := (lemma_gt_log_n_inductive_step hx hdisj hC hB).2
  rw [one_mul, vecMul_one] at hstep
  have hu_sum :
      ∑ i : Fin n, x i * Real.logb 2 (1 / uniformProbVec n i) = Real.logb 2 (n : ℝ) := by
    calc ∑ i : Fin n, x i * Real.logb 2 (1 / uniformProbVec n i)
        = ∑ i : Fin n, x i * Real.logb 2 (n : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [uniformProbVec_apply, one_div_one_div]
      _ = (∑ i : Fin n, x i) * Real.logb 2 (n : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = Real.logb 2 (n : ℝ) := by
        rw [sum_eq_one_of_mem_orderedPosProbSimplex hx, one_mul]
  linarith

/-- Monotonicity of the cross-entropy sum
$\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{C})_i)$ under right multiplication of
$\mathbf{C}$ by any list of strict $B$-transform steps between disjoint sets `Spos` and `Sneg`. -/
theorem sum_mul_logb_inv_uniformProbVec_vecMul_le_mul_list_prod {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {Spos Sneg : Finset (Fin n)}
    (hdisj : Disjoint Spos Sneg) {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL : ∀ B ∈ L, IsStrictBStepOn Spos Sneg B) :
    ∀ {C : Matrix (Fin n) (Fin n) ℝ}, IsStrictBProductOn Spos Sneg C →
      (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* C) i)) ≤
        ∑ i : Fin n,
          x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* (C * L.prod)) i) := by
  induction L with
  | nil =>
    intro C _
    simp
  | cons B L ih =>
    intro C hC
    have hB : IsStrictBStepOn Spos Sneg B := hL B List.mem_cons_self
    have hstep := (lemma_gt_log_n_inductive_step hx hdisj hC hB).2
    have hle := ih (fun M hM ↦ hL M (List.mem_cons_of_mem B hM)) (hC.mul hB hdisj)
    rw [List.prod_cons, ← mul_assoc]
    linarith

/-- Strict lower bound $\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{U})_i) > \log_2 n$ for the
product $\mathbf{U} = \prod_{\mathbf{B} \in L} \mathbf{B}$ of any nonempty list $L$ of strict
$B$-transform steps between disjoint sets `Spos` and `Sneg`. -/
theorem sum_mul_logb_inv_uniformProbVec_vecMul_list_prod_gt_log_n {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) {Spos Sneg : Finset (Fin n)}
    (hdisj : Disjoint Spos Sneg) {L : List (Matrix (Fin n) (Fin n) ℝ)}
    (hL_ne : L ≠ []) (hL : ∀ B ∈ L, IsStrictBStepOn Spos Sneg B) :
    Real.logb 2 (n : ℝ) <
      ∑ i : Fin n,
        x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* L.prod) i) := by
  cases L with
  | nil => exact False.elim (hL_ne rfl)
  | cons B₁ L' =>
    have hB₁ : IsStrictBStepOn Spos Sneg B₁ := hL B₁ List.mem_cons_self
    have hC₁ : IsStrictBProductOn Spos Sneg B₁ := by
      simpa using (isStrictBProductOn_one Spos Sneg).mul hB₁ hdisj
    rcases isStrictBStepOn_iff.mp hB₁ with ⟨j, k, t, _, _, hjk, ht0, ht1, rfl⟩
    have hfirst := lemma_gt_log_n_first_step hx hjk ht0 ht1
    have hrest := sum_mul_logb_inv_uniformProbVec_vecMul_le_mul_list_prod hx hdisj
      (fun M hM ↦ hL M (List.mem_cons_of_mem _ hM)) hC₁
    rw [List.prod_cons]
    exact lt_of_lt_of_le hfirst hrest

/-- **Strict cross-entropy lower bound for the greedy $B$-transform product**:
for any distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`, the
upper triangular matrix $\mathbf{U} = \mathrm{greedyUpperMatrix}\ \mathbf{x}\ \mathbf{y}$
satisfies
$$\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} > \log_2 n.$$ -/
theorem lemma_gt_log_n {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    Real.logb 2 (n : ℝ) <
      ∑ i : Fin n,
        x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i) := by
  rw [greedyUpperMatrix_def]
  have hx_nonneg : IsNonnegVec x := isNonnegVec_of_mem_orderedPosProbSimplex hx
  have hy_nonneg : IsNonnegVec y := isNonnegVec_of_mem_orderedPosProbSimplex hy
  obtain ⟨hdisj, hstrict⟩ :=
    greedyBTransforms_forall_isStrictBStepOn_of_pos
      (pos_of_mem_orderedPosProbSimplex hx) hy_nonneg hxy
  exact sum_mul_logb_inv_uniformProbVec_vecMul_list_prod_gt_log_n hx hdisj
    (greedyBTransforms_ne_nil_of_ne hx_nonneg hy_nonneg hxy hne) hstrict

/-- **Strict cross-entropy lower bound for the greedy $B$-transform product**
(with `TauCeti.MajorizedBy`): for any distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with
`TauCeti.MajorizedBy x y`,
$$\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} > \log_2 n.$$ -/
theorem lemma_gt_log_n_majorizedBy {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) (hne : x ≠ y) :
    Real.logb 2 (n : ℝ) <
      ∑ i : Fin n,
        x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i) :=
  lemma_gt_log_n hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy) hne

end StrictCrossEntropyBound

/-! ### 4. Improved Shannon entropy lower bound via upper triangular $B$-transforms (Theorem 5.1) -/

section MainEntropyInequality

variable {n : ℕ}

/-- For $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`, the greedy upper
triangular matrix `greedyUpperMatrix x y` satisfies `IsStrictBProductOn` on the positive and
negative discrepancy sets $\{i \mid x_i < y_i\}$ and $\{i \mid y_i < x_i\}$. -/
theorem greedyUpperMatrix_isStrictBProductOn {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) :
    IsStrictBProductOn
      (univ.filter fun i : Fin n ↦ x i < y i)
      (univ.filter fun i : Fin n ↦ y i < x i)
      (greedyUpperMatrix x y) := by
  rw [greedyUpperMatrix_def]
  obtain ⟨hdisj, hstrict⟩ :=
    greedyBTransforms_forall_isStrictBStepOn_of_pos
      (pos_of_mem_orderedPosProbSimplex hx)
      (isNonnegVec_of_mem_orderedPosProbSimplex hy) hxy
  exact isStrictBProductOn_list_prod hdisj hstrict

/-- Every diagonal entry of `greedyUpperMatrix x y` is strictly positive whenever
$\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ and `PrefixMajorizedBy x y`. -/
theorem greedyUpperMatrix_diag_pos {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) (i : Fin n) :
    0 < greedyUpperMatrix x y i i :=
  (greedyUpperMatrix_isStrictBProductOn hx hy hxy).diag_pos i

/-- For $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`, the greedy upper
triangular matrix `greedyUpperMatrix x y` is column-allowable. -/
theorem greedyUpperMatrix_isColumnAllowable {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) :
    IsColumnAllowable (greedyUpperMatrix x y) :=
  isColumnAllowable_of_diag_pos (greedyUpperMatrix_diag_pos hx hy hxy)

/-- For $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`, the greedy upper
triangular matrix `greedyUpperMatrix x y` is row-stochastic. -/
theorem greedyUpperMatrix_mem_rowStochastic {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) :
    greedyUpperMatrix x y ∈ Matrix.rowStochastic ℝ (Fin n) :=
  (isUpperTriangularRowStochastic_iff.mp
    (greedyUpperMatrix_isUpperTriangularRowStochastic
      (isNonnegVec_of_mem_orderedPosProbSimplex hx)
      (isNonnegVec_of_mem_orderedPosProbSimplex hy) hxy)).2

/-- **Improved Shannon entropy lower bound via upper triangular $B$-transforms**:
for any distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`, let
$\mathbf{U} = \mathrm{greedyUpperMatrix}\ \mathbf{x}\ \mathbf{y}$ and
$\mathbf{u} = \mathrm{uniformProbVec}\ n$. Then
$$H(\mathbf{x}) \ge (1 - \alpha(\mathbf{U})) H(\mathbf{y}) +
\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} -
(1 - \alpha(\mathbf{U})) \log_2 n >
\alpha(\mathbf{U}) \log_2 n + (1 - \alpha(\mathbf{U})) H(\mathbf{y}).$$ -/
theorem theorem_application [Nonempty (Fin n)] {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 x ≥
        (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) ∧
      (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) >
        dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y := by
  have hx_nonneg : IsNonnegVec x := isNonnegVec_of_mem_orderedPosProbSimplex hx
  have hy_nonneg : IsNonnegVec y := isNonnegVec_of_mem_orderedPosProbSimplex hy
  have hfirst := shannonEntropyLog2_ge_of_vecMul_rowStochastic
    (greedyUpperMatrix_mem_rowStochastic hx hy hxy)
    (greedyUpperMatrix_isColumnAllowable hx hy hxy)
    (mem_posProbSimplex_of_mem_orderedPosProbSimplex hx)
    (mem_posProbSimplex_of_mem_orderedPosProbSimplex hy)
    (vecMul_greedyUpperMatrix hx_nonneg hy_nonneg hxy).symm
  have hgt := lemma_gt_log_n hx hy hxy hne
  exact ⟨hfirst, by linarith⟩

/-- **Improved Shannon entropy lower bound via upper triangular $B$-transforms**
(with `TauCeti.MajorizedBy`). -/
theorem theorem_application_majorizedBy [Nonempty (Fin n)] {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 x ≥
        (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) ∧
      (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) >
        dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y :=
  theorem_application hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy) hne

/-- Full three-step inequality chain from the proof of the main application theorem:
$$H(\mathbf{x}) \ge (1 - \alpha(\mathbf{U})) H(\mathbf{y}) +
\sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} -
(1 - \alpha(\mathbf{U})) \log_2 n >
\alpha(\mathbf{U}) \log_2 n + (1 - \alpha(\mathbf{U})) H(\mathbf{y}) \ge H(\mathbf{y}).$$ -/
theorem theorem_application_full_chain [Nonempty (Fin n)] {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 x ≥
        (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) ∧
      (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) >
        dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y ∧
      dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y ≥
        shannonEntropyLog2 y := by
  obtain ⟨h1, h2⟩ := theorem_application hx hy hxy hne
  have hα_nonneg : 0 ≤ dobrushinErgodicity (greedyUpperMatrix x y) :=
    dobrushinErgodicity_nonneg (greedyUpperMatrix_mem_rowStochastic hx hy hxy)
  have hy_le : shannonEntropyLog2 y ≤ Real.logb 2 (n : ℝ) :=
    shannonEntropyLog2_le_logb_card_of_mem_orderedPosProbSimplex hy
  have hdiff_nonneg :
      0 ≤ dobrushinErgodicity (greedyUpperMatrix x y) *
        (Real.logb 2 (n : ℝ) - shannonEntropyLog2 y) :=
    mul_nonneg hα_nonneg (sub_nonneg.mpr hy_le)
  exact ⟨h1, h2, by linarith⟩

/-- Full three-step inequality chain from the proof of the main application theorem
(with `TauCeti.MajorizedBy`). -/
theorem theorem_application_full_chain_majorizedBy [Nonempty (Fin n)] {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 x ≥
        (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) ∧
      (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y +
          (∑ i : Fin n,
            x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* greedyUpperMatrix x y) i)) -
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * Real.logb 2 (n : ℝ) >
        dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y ∧
      dobrushinErgodicity (greedyUpperMatrix x y) * Real.logb 2 (n : ℝ) +
          (1 - dobrushinErgodicity (greedyUpperMatrix x y)) * shannonEntropyLog2 y ≥
        shannonEntropyLog2 y :=
  theorem_application_full_chain hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy) hne

/-- Strict Schur-concavity of Shannon entropy on $\mathcal{P}_n$: for any distinct
$\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `PrefixMajorizedBy x y`,
$H(\mathbf{y}) < H(\mathbf{x})$. -/
theorem shannonEntropyLog2_gt_of_prefixMajorizedBy_of_ne {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : PrefixMajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 y < shannonEntropyLog2 x := by
  have : Nonempty (Fin n) := nonempty_fin_of_mem_orderedPosProbSimplex hx
  obtain ⟨h1, h2, h3⟩ := theorem_application_full_chain hx hy hxy hne
  linarith

/-- Strict Schur-concavity of Shannon entropy on $\mathcal{P}_n$ (with `TauCeti.MajorizedBy`):
for any distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with `TauCeti.MajorizedBy x y`,
$H(\mathbf{y}) < H(\mathbf{x})$. -/
theorem shannonEntropyLog2_gt_of_majorizedBy_of_ne {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n)
    (hxy : TauCeti.MajorizedBy x y) (hne : x ≠ y) :
    shannonEntropyLog2 y < shannonEntropyLog2 x :=
  shannonEntropyLog2_gt_of_prefixMajorizedBy_of_ne hx hy
    ((prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex hx hy).mpr hxy) hne

end MainEntropyInequality

/-! ### 5. Joint intended-domain non-vacuity witnesses -/

section ConcreteDistributionWitness

/-- The four-dimensional probability distribution $\mathbf{x} = [0.3, 0.3, 0.3, 0.1] \in
\mathcal{P}_4$ from the paper's worked example. -/
noncomputable def exampleProbX : Fin 4 → ℝ :=
  ![(3 / 10 : ℝ), 3 / 10, 3 / 10, 1 / 10]

/-- Definitional expansion of `exampleProbX`. -/
theorem exampleProbX_def :
    exampleProbX = ![(3 / 10 : ℝ), 3 / 10, 3 / 10, 1 / 10] := by
  rfl

/-- `exampleProbX` agrees with `exampleX` from the worked examples of Sections 3 and 4. -/
theorem exampleProbX_eq_exampleX : exampleProbX = exampleX := by
  rw [exampleProbX_def, exampleX_def]

/-- The four-dimensional probability distribution $\mathbf{y} = [0.6, 0.2, 0.1, 0.1] \in
\mathcal{P}_4$ from the paper's worked example. -/
noncomputable def exampleProbY : Fin 4 → ℝ :=
  ![(3 / 5 : ℝ), 1 / 5, 1 / 10, 1 / 10]

/-- Definitional expansion of `exampleProbY`. -/
theorem exampleProbY_def :
    exampleProbY = ![(3 / 5 : ℝ), 1 / 5, 1 / 10, 1 / 10] := by
  rfl

/-- `exampleProbY` agrees with `exampleY` from the worked examples of Sections 3 and 4. -/
theorem exampleProbY_eq_exampleY : exampleProbY = exampleY := by
  rw [exampleProbY_def, exampleY_def]

/-- The distribution `exampleProbX = ![3/10, 3/10, 3/10, 1/10]` belongs to the ordered positive
probability simplex $\mathcal{P}_4$. -/
theorem exampleProbX_mem_orderedPosProbSimplex : exampleProbX ∈ orderedPosProbSimplex 4 := by
  rw [mem_orderedPosProbSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | norm_num [exampleProbX]
  · fin_cases i <;> norm_num [exampleProbX]
  · norm_num [Fin.sum_univ_four, exampleProbX]

/-- The distribution `exampleProbY = ![3/5, 1/5, 1/10, 1/10]` belongs to the ordered positive
probability simplex $\mathcal{P}_4$. -/
theorem exampleProbY_mem_orderedPosProbSimplex : exampleProbY ∈ orderedPosProbSimplex 4 := by
  rw [mem_orderedPosProbSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | norm_num [exampleProbY]
  · fin_cases i <;> norm_num [exampleProbY]
  · norm_num [Fin.sum_univ_four, exampleProbY]

/-- `exampleProbX` is prefix-majorized by `exampleProbY`. -/
theorem exampleProbX_prefixMajorizedBy_exampleProbY :
    PrefixMajorizedBy exampleProbX exampleProbY := by
  have hU : IsUpperTriangularRowStochastic exampleU := exampleU_isUpperTriangularRowStochastic
  exact prefixMajorizedBy_of_vecMul_isUpperTriangularRowStochastic
    (isNonnegVec_of_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex)
    hU (by rw [exampleProbX_def, exampleProbY_def]; exact vecMul_exampleU.symm)

/-- `exampleProbX` is majorized by `exampleProbY`. -/
theorem exampleProbX_majorizedBy_exampleProbY :
    TauCeti.MajorizedBy exampleProbX exampleProbY :=
  (prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex
    exampleProbX_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex).mp
    exampleProbX_prefixMajorizedBy_exampleProbY

/-- The distributions `exampleProbX` and `exampleProbY` are distinct. -/
theorem exampleProbX_ne_exampleProbY : exampleProbX ≠ exampleProbY := by
  intro h
  have h0 : exampleProbX 0 = exampleProbY 0 := congr_fun h 0
  norm_num [exampleProbX, exampleProbY] at h0

/-- For the paper's four-dimensional example distributions `exampleProbX` and `exampleProbY`, the
matrix constructed by the greedy $B$-transform algorithm equals
`exampleU = exampleB1 * exampleB2`. -/
theorem greedyUpperMatrix_exampleProbX_exampleProbY :
    greedyUpperMatrix exampleProbX exampleProbY = exampleU := by
  set U := greedyUpperMatrix exampleProbX exampleProbY
  have hstrict := greedyUpperMatrix_isStrictBProductOn
    exampleProbX_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex
    exampleProbX_prefixMajorizedBy_exampleProbY
  rcases (isStrictBProductOn_def _ _ _).mp hstrict with
    ⟨_, _, hdiag_eq_one, hoff_supp⟩
  have hdiag_outside : ∀ i : Fin 4, ¬(exampleProbX i < exampleProbY i) → U i i = 1 := by
    intro i hi
    exact hdiag_eq_one i (by simp [hi])
  have hoff_outside_row :
      ∀ r c : Fin 4, r ≠ c → ¬(exampleProbX r < exampleProbY r) → U r c = 0 := by
    intro r c hrc hr
    by_contra hne
    have hmem := (hoff_supp r c hrc hne).1
    simp [hr] at hmem
  have hoff_outside_col :
      ∀ r c : Fin 4, r ≠ c → ¬(exampleProbY c < exampleProbX c) → U r c = 0 := by
    intro r c hrc hc
    by_contra hne
    have hmem := (hoff_supp r c hrc hne).2
    simp [hc] at hmem
  have h11 : U 1 1 = 1 := hdiag_outside 1 (by norm_num [exampleProbX, exampleProbY])
  have h22 : U 2 2 = 1 := hdiag_outside 2 (by norm_num [exampleProbX, exampleProbY])
  have h33 : U 3 3 = 1 := hdiag_outside 3 (by norm_num [exampleProbX, exampleProbY])
  have h10 : U 1 0 = 0 :=
    hoff_outside_row 1 0 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h12 : U 1 2 = 0 :=
    hoff_outside_row 1 2 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h13 : U 1 3 = 0 :=
    hoff_outside_row 1 3 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h20 : U 2 0 = 0 :=
    hoff_outside_row 2 0 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h21 : U 2 1 = 0 :=
    hoff_outside_row 2 1 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h23 : U 2 3 = 0 :=
    hoff_outside_row 2 3 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h30 : U 3 0 = 0 :=
    hoff_outside_row 3 0 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h31 : U 3 1 = 0 :=
    hoff_outside_row 3 1 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h32 : U 3 2 = 0 :=
    hoff_outside_row 3 2 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have h03 : U 0 3 = 0 :=
    hoff_outside_col 0 3 (by decide) (by norm_num [exampleProbX, exampleProbY])
  have hvec : exampleProbY ᵥ* U = exampleProbX :=
    vecMul_greedyUpperMatrix
      (isNonnegVec_of_mem_orderedPosProbSimplex exampleProbX_mem_orderedPosProbSimplex)
      (isNonnegVec_of_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex)
      exampleProbX_prefixMajorizedBy_exampleProbY
  have hvec0 : (exampleProbY ᵥ* U) 0 = exampleProbX 0 := congr_fun hvec 0
  have hvec1 : (exampleProbY ᵥ* U) 1 = exampleProbX 1 := congr_fun hvec 1
  have hvec2 : (exampleProbY ᵥ* U) 2 = exampleProbX 2 := congr_fun hvec 2
  simp only [vecMul, dotProduct, Fin.sum_univ_four, exampleProbX, exampleProbY,
    h10, h20, h30, h11, h21, h31, h12, h22, h32] at hvec0 hvec1 hvec2
  norm_num at hvec0 hvec1 hvec2
  have h00 : U 0 0 = 1 / 2 := by linarith
  have h01 : U 0 1 = 1 / 6 := by linarith
  have h02 : U 0 2 = 1 / 3 := by linarith
  rw [exampleU_eq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- Explicit value of the Dobrushin ergodicity coefficient $\alpha(\mathbf{U}) = 0$ on the paper's
four-dimensional upper triangular matrix `exampleU`. -/
theorem dobrushinErgodicity_exampleU : dobrushinErgodicity exampleU = 0 := by
  have hnonneg : 0 ≤ dobrushinErgodicity exampleU :=
    dobrushinErgodicity_nonneg
      (isUpperTriangularRowStochastic_iff.mp exampleU_isUpperTriangularRowStochastic).2
  have hle : dobrushinErgodicity exampleU ≤ ∑ i : Fin 4, min (exampleU 1 i) (exampleU 2 i) :=
    sum_min_ge_dobrushinErgodicity exampleU 1 2
  have hsum0 : ∑ i : Fin 4, min (exampleU 1 i) (exampleU 2 i) = 0 := by
    rw [exampleU_eq, Fin.sum_univ_four]
    norm_num
  linarith

/-- Joint concrete instantiation of the main Section 5 results (`lemma_gt_log_n` and
`theorem_application_full_chain`) on the paper's four-dimensional distributions `exampleProbX` and
`exampleProbY` with upper triangular matrix
`exampleU = greedyUpperMatrix exampleProbX exampleProbY`. -/
theorem example_theorem_application_witness :
    exampleProbX ∈ orderedPosProbSimplex 4 ∧
      exampleProbY ∈ orderedPosProbSimplex 4 ∧
      TauCeti.MajorizedBy exampleProbX exampleProbY ∧
      exampleProbX ≠ exampleProbY ∧
      greedyUpperMatrix exampleProbX exampleProbY = exampleU ∧
      Real.logb 2 (4 : ℝ) <
        ∑ i : Fin 4,
          exampleProbX i * Real.logb 2 (1 / (uniformProbVec 4 ᵥ* exampleU) i) ∧
      shannonEntropyLog2 exampleProbX ≥
        (1 - dobrushinErgodicity exampleU) * shannonEntropyLog2 exampleProbY +
          (∑ i : Fin 4,
            exampleProbX i * Real.logb 2 (1 / (uniformProbVec 4 ᵥ* exampleU) i)) -
          (1 - dobrushinErgodicity exampleU) * Real.logb 2 (4 : ℝ) ∧
      (1 - dobrushinErgodicity exampleU) * shannonEntropyLog2 exampleProbY +
          (∑ i : Fin 4,
            exampleProbX i * Real.logb 2 (1 / (uniformProbVec 4 ᵥ* exampleU) i)) -
          (1 - dobrushinErgodicity exampleU) * Real.logb 2 (4 : ℝ) >
        dobrushinErgodicity exampleU * Real.logb 2 (4 : ℝ) +
          (1 - dobrushinErgodicity exampleU) * shannonEntropyLog2 exampleProbY ∧
      dobrushinErgodicity exampleU * Real.logb 2 (4 : ℝ) +
          (1 - dobrushinErgodicity exampleU) * shannonEntropyLog2 exampleProbY ≥
        shannonEntropyLog2 exampleProbY := by
  have hgt := lemma_gt_log_n
    exampleProbX_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex
    exampleProbX_prefixMajorizedBy_exampleProbY exampleProbX_ne_exampleProbY
  have hchain := theorem_application_full_chain
    exampleProbX_mem_orderedPosProbSimplex exampleProbY_mem_orderedPosProbSimplex
    exampleProbX_prefixMajorizedBy_exampleProbY exampleProbX_ne_exampleProbY
  rw [greedyUpperMatrix_exampleProbX_exampleProbY] at hgt hchain
  exact ⟨exampleProbX_mem_orderedPosProbSimplex,
    exampleProbY_mem_orderedPosProbSimplex,
    exampleProbX_majorizedBy_exampleProbY,
    exampleProbX_ne_exampleProbY,
    greedyUpperMatrix_exampleProbX_exampleProbY,
    hgt,
    hchain.1,
    hchain.2.1,
    hchain.2.2⟩

/-- A three-dimensional probability distribution $\mathbf{x} = [2/5, 3/10, 3/10] \in \mathcal{P}_3$
providing a non-vacuity witness with strictly positive Dobrushin ergodicity coefficient. -/
noncomputable def example3X : Fin 3 → ℝ :=
  ![(2 / 5 : ℝ), 3 / 10, 3 / 10]

/-- Definitional expansion of `example3X`. -/
theorem example3X_def : example3X = ![(2 / 5 : ℝ), 3 / 10, 3 / 10] := by
  rfl

/-- A three-dimensional probability distribution $\mathbf{y} = [1/2, 2/5, 1/10] \in \mathcal{P}_3$
majorizing `example3X`. -/
noncomputable def example3Y : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ), 2 / 5, 1 / 10]

/-- Definitional expansion of `example3Y`. -/
theorem example3Y_def : example3Y = ![(1 / 2 : ℝ), 2 / 5, 1 / 10] := by
  rfl

/-- The explicit upper triangular row-stochastic matrix
$\mathbf{U}_3 = \begin{pmatrix} 4/5 & 0 & 1/5 \\ 0 & 3/4 & 1/4 \\ 0 & 0 & 1 \end{pmatrix}$
mapping `example3Y` to `example3X` with $\alpha(\mathbf{U}_3) = 1/5 > 0$. -/
noncomputable def example3U : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(4 / 5 : ℝ), 0, 1 / 5; 0, 3 / 4, 1 / 4; 0, 0, 1]

/-- Definitional expansion of `example3U`. -/
theorem example3U_def :
    example3U = !![(4 / 5 : ℝ), 0, 1 / 5; 0, 3 / 4, 1 / 4; 0, 0, 1] := by
  rfl

/-- `example3X` belongs to the ordered positive probability simplex $\mathcal{P}_3$. -/
theorem example3X_mem_orderedPosProbSimplex : example3X ∈ orderedPosProbSimplex 3 := by
  rw [mem_orderedPosProbSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | norm_num [example3X]
  · fin_cases i <;> norm_num [example3X]
  · norm_num [Fin.sum_univ_three, example3X]

/-- `example3Y` belongs to the ordered positive probability simplex $\mathcal{P}_3$. -/
theorem example3Y_mem_orderedPosProbSimplex : example3Y ∈ orderedPosProbSimplex 3 := by
  rw [mem_orderedPosProbSimplex_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | norm_num [example3Y]
  · fin_cases i <;> norm_num [example3Y]
  · norm_num [Fin.sum_univ_three, example3Y]

/-- `example3X` is prefix-majorized by `example3Y`. -/
theorem example3X_prefixMajorizedBy_example3Y : PrefixMajorizedBy example3X example3Y := by
  rw [prefixMajorizedBy_iff_prefixSum]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rcases k with _ | _ | _ | k
    · simp
    · norm_num [TauCeti.prefixSum_succ, example3X, example3Y]
    · norm_num [TauCeti.prefixSum_succ, example3X, example3Y]
    · rw [TauCeti.prefixSum_of_le (by omega : 3 ≤ k + 3),
        TauCeti.prefixSum_of_le (by omega : 3 ≤ k + 3)]
      norm_num [Fin.sum_univ_three, example3X, example3Y]
  · norm_num [Fin.sum_univ_three, example3X, example3Y]

/-- `example3X` is majorized by `example3Y`. -/
theorem example3X_majorizedBy_example3Y : TauCeti.MajorizedBy example3X example3Y :=
  (prefixMajorizedBy_iff_majorizedBy_of_mem_orderedPosProbSimplex
    example3X_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex).mp
    example3X_prefixMajorizedBy_example3Y

/-- `example3X` and `example3Y` are distinct. -/
theorem example3X_ne_example3Y : example3X ≠ example3Y := by
  intro h
  have h0 : example3X 0 = example3Y 0 := congr_fun h 0
  norm_num [example3X, example3Y] at h0

/-- The greedy upper triangular matrix for `example3X` and `example3Y` equals `example3U`. -/
theorem greedyUpperMatrix_example3X_example3Y :
    greedyUpperMatrix example3X example3Y = example3U := by
  set U := greedyUpperMatrix example3X example3Y
  have hstrict := greedyUpperMatrix_isStrictBProductOn
    example3X_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex
    example3X_prefixMajorizedBy_example3Y
  have hrow := (mem_rowStochastic_iff_sum.mp
    (greedyUpperMatrix_mem_rowStochastic
      example3X_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex
      example3X_prefixMajorizedBy_example3Y)).2
  rcases (isStrictBProductOn_def _ _ _).mp hstrict with
    ⟨_, _, hdiag_eq_one, hoff_supp⟩
  have h22 : U 2 2 = 1 :=
    hdiag_eq_one 2 (by simp [example3X, example3Y]; norm_num)
  have hoff_row : ∀ r c : Fin 3, r ≠ c → ¬(example3X r < example3Y r) → U r c = 0 := by
    intro r c hrc hr
    by_contra hne
    have hmem := (hoff_supp r c hrc hne).1
    simp [hr] at hmem
  have hoff_col : ∀ r c : Fin 3, r ≠ c → ¬(example3Y c < example3X c) → U r c = 0 := by
    intro r c hrc hc
    by_contra hne
    have hmem := (hoff_supp r c hrc hne).2
    simp [hc] at hmem
  have h01 : U 0 1 = 0 := hoff_col 0 1 (by decide) (by norm_num [example3X, example3Y])
  have h10 : U 1 0 = 0 := hoff_col 1 0 (by decide) (by norm_num [example3X, example3Y])
  have h20 : U 2 0 = 0 := hoff_row 2 0 (by decide) (by norm_num [example3X, example3Y])
  have h21 : U 2 1 = 0 := hoff_row 2 1 (by decide) (by norm_num [example3X, example3Y])
  have hvec : example3Y ᵥ* U = example3X :=
    vecMul_greedyUpperMatrix
      (isNonnegVec_of_mem_orderedPosProbSimplex example3X_mem_orderedPosProbSimplex)
      (isNonnegVec_of_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex)
      example3X_prefixMajorizedBy_example3Y
  have hvec0 : (example3Y ᵥ* U) 0 = example3X 0 := congr_fun hvec 0
  have hvec1 : (example3Y ᵥ* U) 1 = example3X 1 := congr_fun hvec 1
  simp only [vecMul, dotProduct, Fin.sum_univ_three, example3X, example3Y, h10, h20, h01, h21]
    at hvec0 hvec1
  norm_num at hvec0 hvec1
  have h00 : U 0 0 = 4 / 5 := by linarith
  have h11 : U 1 1 = 3 / 4 := by linarith
  have hrow0 : ∑ c : Fin 3, U 0 c = 1 := hrow 0
  have hrow1 : ∑ c : Fin 3, U 1 c = 1 := hrow 1
  simp only [Fin.sum_univ_three, h00, h01, h10, h11] at hrow0 hrow1
  have h02 : U 0 2 = 1 / 5 := by linarith
  have h12 : U 1 2 = 1 / 4 := by linarith
  rw [example3U_def]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Explicit value of the Dobrushin ergodicity coefficient $\alpha(\mathbf{U}_3) = 1/5$ on the
three-dimensional witness `example3U`. -/
theorem dobrushinErgodicity_example3U : dobrushinErgodicity example3U = 1 / 5 := by
  apply le_antisymm
  · calc dobrushinErgodicity example3U
        ≤ ∑ i : Fin 3, min (example3U 0 i) (example3U 1 i) :=
          sum_min_ge_dobrushinErgodicity example3U 0 1
      _ = 1 / 5 := by
          rw [example3U_def, Fin.sum_univ_three]
          norm_num
  · rw [dobrushinErgodicity_def]
    refine Finset.le_inf' _ _ fun p _ ↦ ?_
    rcases p with ⟨l, m⟩
    fin_cases l <;> fin_cases m <;>
      (rw [example3U_def, Fin.sum_univ_three]; norm_num)

/-- Three-dimensional joint non-vacuity witness for `lemma_gt_log_n` and
`theorem_application_full_chain` in the strictly positive Dobrushin regime
$\alpha(\mathbf{U}_3) = 1/5 > 0$. -/
theorem example3_theorem_application_witness :
    example3X ∈ orderedPosProbSimplex 3 ∧
      example3Y ∈ orderedPosProbSimplex 3 ∧
      TauCeti.MajorizedBy example3X example3Y ∧
      example3X ≠ example3Y ∧
      greedyUpperMatrix example3X example3Y = example3U ∧
      0 < dobrushinErgodicity example3U ∧
      Real.logb 2 (3 : ℝ) <
        ∑ i : Fin 3,
          example3X i * Real.logb 2 (1 / (uniformProbVec 3 ᵥ* example3U) i) ∧
      shannonEntropyLog2 example3X ≥
        (1 - dobrushinErgodicity example3U) * shannonEntropyLog2 example3Y +
          (∑ i : Fin 3,
            example3X i * Real.logb 2 (1 / (uniformProbVec 3 ᵥ* example3U) i)) -
          (1 - dobrushinErgodicity example3U) * Real.logb 2 (3 : ℝ) ∧
      (1 - dobrushinErgodicity example3U) * shannonEntropyLog2 example3Y +
          (∑ i : Fin 3,
            example3X i * Real.logb 2 (1 / (uniformProbVec 3 ᵥ* example3U) i)) -
          (1 - dobrushinErgodicity example3U) * Real.logb 2 (3 : ℝ) >
        dobrushinErgodicity example3U * Real.logb 2 (3 : ℝ) +
          (1 - dobrushinErgodicity example3U) * shannonEntropyLog2 example3Y ∧
      dobrushinErgodicity example3U * Real.logb 2 (3 : ℝ) +
          (1 - dobrushinErgodicity example3U) * shannonEntropyLog2 example3Y ≥
        shannonEntropyLog2 example3Y := by
  have hgt := lemma_gt_log_n
    example3X_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex
    example3X_prefixMajorizedBy_example3Y example3X_ne_example3Y
  have hchain := theorem_application_full_chain
    example3X_mem_orderedPosProbSimplex example3Y_mem_orderedPosProbSimplex
    example3X_prefixMajorizedBy_example3Y example3X_ne_example3Y
  rw [greedyUpperMatrix_example3X_example3Y] at hgt hchain
  have hα_pos : 0 < dobrushinErgodicity example3U := by
    rw [dobrushinErgodicity_example3U]
    norm_num
  exact ⟨example3X_mem_orderedPosProbSimplex,
    example3Y_mem_orderedPosProbSimplex,
    example3X_majorizedBy_example3Y,
    example3X_ne_example3Y,
    greedyUpperMatrix_example3X_example3Y,
    hα_pos,
    hgt,
    hchain.1,
    hchain.2.1,
    hchain.2.2⟩

end ConcreteDistributionWitness

end Papers.arxiv_2405_07787
