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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shannon Entropy, Relative Entropy, Dobrushin Ergodicity, and Contraction Inequalities

This module formalizes the information-theoretic definitions, algebraic expansion identities,
Gibbs' inequality, Dobrushin's coefficient of ergodicity $\alpha(\mathbf{P})$, column-allowable
matrices, and the relative-entropy contraction inequality from Section 5 of Roberto Bruno and Ugo
Vaccaro, *A Note on Equivalent Conditions for Majorization*, `arXiv:2405.07787v1`.

## Main declarations

- `Papers.arxiv_2405_07787.orderedPosProbSimplex`: the ordered strictly positive probability
  simplex $\mathcal{P}_n = \{\mathbf{x} \in \mathbb{R}^n \mid x_1 \ge \dots \ge x_n > 0,\
  \sum_{i=1}^n x_i = 1\}$.
- `Papers.arxiv_2405_07787.posProbSimplex`: the unordered strictly positive probability simplex
  $\{\mathbf{x} \in \mathbb{R}^n \mid \forall i,\ x_i > 0 \text{ and } \sum_{i=1}^n x_i = 1\}$.
- `Papers.arxiv_2405_07787.uniformProbVec`: the uniform probability distribution
  $\mathbf{u} = (1/n, \dots, 1/n)$.
- `Papers.arxiv_2405_07787.shannonEntropyLog2`: base-$2$ Shannon entropy
  $H(\mathbf{x}) = -\sum_{i=1}^n x_i \log_2 x_i$, bridged to `Real.negMulLog`.
- `Papers.arxiv_2405_07787.relativeEntropyLog2`: base-$2$ relative entropy (Kullback–Leibler
  divergence) $D(\mathbf{x} \Vert \mathbf{y}) = \sum_{i=1}^n x_i \log_2(x_i / y_i)$, bridged to
  `InformationTheory.discreteKLDiv`.
- `Papers.arxiv_2405_07787.relativeEntropyLog2_uniform_right` and
  `Papers.arxiv_2405_07787.relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2`: relative-entropy
  expansion identities into Shannon entropy and cross-entropy sums.
- `Papers.arxiv_2405_07787.relativeEntropyLog2_nonneg` and
  `Papers.arxiv_2405_07787.shannonEntropyLog2_le_logb_card`: Gibbs' inequality
  $D(\mathbf{x} \Vert \mathbf{y}) \ge 0$ and the uniform upper bound $H(\mathbf{y}) \le \log_2 n$.
- `Papers.arxiv_2405_07787.dobrushinErgodicity`: Dobrushin's coefficient of ergodicity
  $\alpha(\mathbf{P}) = \min_{\ell, m} \sum_{i=1}^n \min\{P_{\ell i}, P_{m i}\}$ and its bridge
  $1 - \alpha(\mathbf{P}) = \delta(\mathbf{P})$ to `Matrix.dobrushinCoeff`.
- `Papers.arxiv_2405_07787.IsColumnAllowable`: column-allowable matrices (each column contains at
  least one positive entry) and preservation of `posProbSimplex` under right multiplication.
- `Papers.arxiv_2405_07787.lemma_relative_entropy` and
  `Papers.arxiv_2405_07787.lemma_relative_entropy_posProbSimplex`: relative-entropy contraction
  $D(\mathbf{x}\mathbf{C} \Vert \mathbf{y}\mathbf{C}) \le
  (1 - \alpha(\mathbf{C})) D(\mathbf{x} \Vert \mathbf{y})$ for any row-stochastic,
  column-allowable matrix $\mathbf{C}$.

## Source correspondence

- Section 5 (`\label{appl}`, lines 877–912, 926): `orderedPosProbSimplex`, `posProbSimplex`,
  `uniformProbVec`, `shannonEntropyLog2`, `relativeEntropyLog2`, `dobrushinErgodicity`,
  `dobrushinErgodicity_eq_one_sub_dobrushinCoeff`, `one_sub_dobrushinErgodicity_eq_dobrushinCoeff`.
- Section 5 (line 930): `IsColumnAllowable`,
  `vecMul_mem_posProbSimplex_of_rowStochastic_of_isColumnAllowable`.
- Lemma 5.2 (`\label{lemma:relative_entropy}`, lines 932–938):
  `lemma_relative_entropy_posProbSimplex`, `lemma_relative_entropy`.
- Section 5 proof identities (lines 1054–1081): `relativeEntropyLog2_uniform_right`,
  `relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2`, `relativeEntropyLog2_nonneg`,
  `shannonEntropyLog2_le_logb_card`, `shannonEntropyLog2_ge_of_vecMul_rowStochastic`.

## Formalization Notes

None.
-/

public section

open Finset Matrix Real

namespace Papers.arxiv_2405_07787

/-! ### 1. Positive probability simplices and the uniform distribution -/

/-- The ordered positive probability simplex
$\mathcal{P}_n = \{\mathbf{x} \in \mathbb{R}^n \mid x_1 \ge \dots \ge x_n > 0 \text{ and }
\sum_{i=1}^n x_i = 1\}$. -/
def orderedPosProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Antitone x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

theorem orderedPosProbSimplex_def (n : ℕ) :
    orderedPosProbSimplex n = {x | Antitone x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by
  rfl

@[simp, grind =]
theorem mem_orderedPosProbSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ orderedPosProbSimplex n ↔ Antitone x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  rfl

/-- The unordered strictly positive probability simplex
$\{\mathbf{x} \in \mathbb{R}^n \mid \forall i,\ x_i > 0 \text{ and } \sum_{i=1}^n x_i = 1\}$. -/
def posProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

theorem posProbSimplex_def (n : ℕ) :
    posProbSimplex n = {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by
  rfl

@[simp, grind =]
theorem mem_posProbSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posProbSimplex n ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  rfl

/-- Every ordered positive probability vector belongs to the positive probability simplex. -/
theorem orderedPosProbSimplex_subset_posProbSimplex (n : ℕ) :
    orderedPosProbSimplex n ⊆ posProbSimplex n := by
  intro _ hx
  exact hx.2

theorem mem_posProbSimplex_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : x ∈ posProbSimplex n := by
  exact hx.2

theorem antitone_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : Antitone x := by
  exact hx.1

theorem pos_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (i : Fin n) : 0 < x i := by
  exact hx.2.1 i

theorem nonneg_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (i : Fin n) : 0 ≤ x i := by
  exact (hx.2.1 i).le

theorem ne_zero_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (i : Fin n) : x i ≠ 0 := by
  exact (hx.2.1 i).ne'

theorem sum_eq_one_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : ∑ i, x i = 1 := by
  exact hx.2.2

theorem pos_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (i : Fin n) : 0 < x i := by
  exact hx.1 i

theorem nonneg_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (i : Fin n) : 0 ≤ x i := by
  exact (hx.1 i).le

theorem ne_zero_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (i : Fin n) : x i ≠ 0 := by
  exact (hx.1 i).ne'

theorem sum_eq_one_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) : ∑ i, x i = 1 := by
  exact hx.2

theorem le_one_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (i : Fin n) : x i ≤ 1 := by
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ ↦ (hx.1 j).le) (Finset.mem_univ i)

theorem le_one_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (i : Fin n) : x i ≤ 1 := by
  exact le_one_of_mem_posProbSimplex hx.2 i

theorem nonempty_fin_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) : Nonempty (Fin n) := by
  by_contra h
  have : IsEmpty (Fin n) := not_nonempty_iff.mp h
  have hsum : (∑ i : Fin n, x i) = 0 := Finset.univ_eq_empty_iff.mpr ‹IsEmpty (Fin n)› ▸ rfl
  linarith [hx.2]

theorem card_pos_of_mem_posProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) : 0 < n :=
  Fin.pos (nonempty_fin_of_mem_posProbSimplex hx).some

theorem nonempty_fin_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : Nonempty (Fin n) := by
  exact nonempty_fin_of_mem_posProbSimplex hx.2

theorem card_pos_of_mem_orderedPosProbSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) : 0 < n := by
  exact card_pos_of_mem_posProbSimplex hx.2

/-- The uniform probability distribution $\mathbf{u} = (1/n, \dots, 1/n) \in \mathbb{R}^n$. -/
noncomputable def uniformProbVec (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

theorem uniformProbVec_def (n : ℕ) :
    uniformProbVec n = fun _ ↦ 1 / (n : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformProbVec_apply (n : ℕ) (i : Fin n) :
    uniformProbVec n i = 1 / (n : ℝ) := by
  rfl

theorem antitone_uniformProbVec (n : ℕ) : Antitone (uniformProbVec n) := by
  intro _ _ _
  exact le_rfl

theorem uniformProbVec_pos {n : ℕ} (hn : 0 < n) (i : Fin n) :
    0 < uniformProbVec n i := by
  rw [uniformProbVec_apply]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hn)

theorem sum_uniformProbVec {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, uniformProbVec n i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [uniformProbVec_apply, hn']

theorem uniformProbVec_mem_orderedPosProbSimplex_of_pos {n : ℕ} (hn : 0 < n) :
    uniformProbVec n ∈ orderedPosProbSimplex n := by
  exact ⟨antitone_uniformProbVec n, uniformProbVec_pos hn, sum_uniformProbVec hn⟩

theorem uniformProbVec_mem_posProbSimplex_of_pos {n : ℕ} (hn : 0 < n) :
    uniformProbVec n ∈ posProbSimplex n := by
  exact ⟨uniformProbVec_pos hn, sum_uniformProbVec hn⟩

theorem uniformProbVec_mem_orderedPosProbSimplex (n : ℕ) [NeZero n] :
    uniformProbVec n ∈ orderedPosProbSimplex n :=
  uniformProbVec_mem_orderedPosProbSimplex_of_pos (NeZero.pos n)

theorem uniformProbVec_mem_posProbSimplex (n : ℕ) [NeZero n] :
    uniformProbVec n ∈ posProbSimplex n :=
  uniformProbVec_mem_posProbSimplex_of_pos (NeZero.pos n)

theorem uniformProbVec_mem_orderedPosProbSimplex_of_nonempty {n : ℕ} [Nonempty (Fin n)] :
    uniformProbVec n ∈ orderedPosProbSimplex n :=
  uniformProbVec_mem_orderedPosProbSimplex_of_pos (Fin.pos ‹Nonempty (Fin n)›.some)

theorem uniformProbVec_mem_posProbSimplex_of_nonempty {n : ℕ} [Nonempty (Fin n)] :
    uniformProbVec n ∈ posProbSimplex n :=
  uniformProbVec_mem_posProbSimplex_of_pos (Fin.pos ‹Nonempty (Fin n)›.some)

/-! ### 2. Shannon entropy $H(\mathbf{x})$ and relative entropy $D(\mathbf{x} \Vert \mathbf{y})$ -/

/-- Base-$2$ Shannon entropy $H(\mathbf{x}) = -\sum_{i=1}^n x_i \log_2 x_i$. -/
noncomputable def shannonEntropyLog2 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, x i * Real.logb 2 (x i)

theorem shannonEntropyLog2_def {n : ℕ} (x : Fin n → ℝ) :
    shannonEntropyLog2 x = -∑ i : Fin n, x i * Real.logb 2 (x i) := by
  rfl

theorem shannonEntropyLog2_eq_sum_neg {n : ℕ} (x : Fin n → ℝ) :
    shannonEntropyLog2 x = ∑ i : Fin n, -(x i * Real.logb 2 (x i)) := by
  rw [shannonEntropyLog2_def, Finset.sum_neg_distrib]

/-- Bridge between base-$2$ Shannon entropy and `Real.negMulLog` divided by $\log 2$. -/
theorem shannonEntropyLog2_eq_sum_negMulLog_div_log_two {n : ℕ} (x : Fin n → ℝ) :
    shannonEntropyLog2 x = (∑ i : Fin n, Real.negMulLog (x i)) / Real.log 2 := by
  rw [shannonEntropyLog2_eq_sum_neg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, Real.negMulLog]
  ring

/-- The Shannon entropy equals $\sum_{i=1}^n x_i \log_2(1 / x_i)$. -/
theorem shannonEntropyLog2_eq_sum_log_inv {n : ℕ} (x : Fin n → ℝ) :
    shannonEntropyLog2 x = ∑ i : Fin n, x i * Real.logb 2 (1 / x i) := by
  rw [shannonEntropyLog2_eq_sum_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_div, Real.logb_inv, mul_neg]

/-- Base-$2$ Shannon entropy evaluated at the uniform distribution $\mathbf{u}$ is $\log_2 n$. -/
theorem shannonEntropyLog2_uniformProbVec_of_pos {n : ℕ} (hn : 0 < n) :
    shannonEntropyLog2 (uniformProbVec n) = Real.logb 2 (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shannonEntropyLog2_eq_sum_log_inv]
  simp [uniformProbVec_apply, hn']

theorem shannonEntropyLog2_uniformProbVec (n : ℕ) [NeZero n] :
    shannonEntropyLog2 (uniformProbVec n) = Real.logb 2 (n : ℝ) :=
  shannonEntropyLog2_uniformProbVec_of_pos (NeZero.pos n)

/-- Base-$2$ Shannon entropy is nonnegative on the positive probability simplex. -/
theorem shannonEntropyLog2_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ posProbSimplex n) :
    0 ≤ shannonEntropyLog2 x := by
  rw [shannonEntropyLog2_eq_sum_log_inv]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.1 i).le ?_
  exact Real.logb_nonneg one_lt_two (one_le_div (hx.1 i) |>.mpr (le_one_of_mem_posProbSimplex hx i))

/-- Base-$2$ relative entropy (Kullback–Leibler divergence)
$D(\mathbf{x} \Vert \mathbf{y}) = \sum_{i=1}^n x_i \log_2(x_i / y_i)$. -/
noncomputable def relativeEntropyLog2 {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * Real.logb 2 (x i / y i)

theorem relativeEntropyLog2_def {n : ℕ} (x y : Fin n → ℝ) :
    relativeEntropyLog2 x y = ∑ i : Fin n, x i * Real.logb 2 (x i / y i) := by
  rfl

@[simp, grind =]
theorem relativeEntropyLog2_self {n : ℕ} (x : Fin n → ℝ) :
    relativeEntropyLog2 x x = 0 := by
  rw [relativeEntropyLog2_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  · simp [div_self hxi]

/-- Conversion of base-$2$ relative entropy to natural logarithms divided by $\log 2$. -/
theorem relativeEntropyLog2_eq_sum_log_div_log_two {n : ℕ} (x y : Fin n → ℝ) :
    relativeEntropyLog2 x y = (∑ i : Fin n, x i * Real.log (x i / y i)) / Real.log 2 := by
  rw [relativeEntropyLog2_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- Bridge between base-$2$ relative entropy and canonical `InformationTheory.discreteKLDiv`
divided by $\log 2$. -/
theorem relativeEntropyLog2_eq_discreteKLDiv_div_log_two {n : ℕ} (x y : Fin n → ℝ) :
    relativeEntropyLog2 x y = InformationTheory.discreteKLDiv x y / Real.log 2 := by
  rw [relativeEntropyLog2_eq_sum_log_div_log_two, InformationTheory.discreteKLDiv_eq_sum]

/-- Decomposition of relative entropy into cross-entropy minus Shannon entropy:
$D(\mathbf{x} \Vert \mathbf{z}) = \sum_{i=1}^n x_i \log_2(1 / z_i) - H(\mathbf{x})$. -/
theorem relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2 {n : ℕ} {x z : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) :
    relativeEntropyLog2 x z =
      (∑ i : Fin n, x i * Real.logb 2 (1 / z i)) - shannonEntropyLog2 x := by
  rw [relativeEntropyLog2_def, shannonEntropyLog2_def, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_one_div (x i) (z i), Real.logb_mul (hx i).ne' (one_div_pos.mpr (hz i)).ne']
  ring

/-- The sum of Shannon entropy $H(\mathbf{y})$ and relative entropy
$D(\mathbf{y} \Vert \mathbf{x})$ equals the cross-entropy
$\sum_{i=1}^n y_i \log_2(1 / x_i)$. -/
theorem shannonEntropyLog2_add_relativeEntropyLog2 {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    shannonEntropyLog2 y + relativeEntropyLog2 y x =
      ∑ i : Fin n, y i * Real.logb 2 (1 / x i) := by
  rw [relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2 hy hx, add_sub_cancel]

/-- Relative entropy with respect to the uniform distribution $\mathbf{u}$:
$D(\mathbf{y} \Vert \mathbf{u}) = \log_2 n - H(\mathbf{y})$. -/
theorem relativeEntropyLog2_uniform_right {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ posProbSimplex n) :
    relativeEntropyLog2 y (uniformProbVec n) = Real.logb 2 (n : ℝ) - shannonEntropyLog2 y := by
  have hn : 0 < n := card_pos_of_mem_posProbSimplex hy
  rw [relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2 hy.1 (uniformProbVec_pos hn)]
  congr 1
  calc ∑ i : Fin n, y i * Real.logb 2 (1 / uniformProbVec n i)
      = ∑ i : Fin n, y i * Real.logb 2 (n : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [uniformProbVec_apply, one_div_one_div]
    _ = (∑ i : Fin n, y i) * Real.logb 2 (n : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = Real.logb 2 (n : ℝ) := by rw [hy.2, one_mul]

theorem relativeEntropyLog2_uniform_right_of_mem_orderedPosProbSimplex {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ orderedPosProbSimplex n) :
    relativeEntropyLog2 y (uniformProbVec n) = Real.logb 2 (n : ℝ) - shannonEntropyLog2 y := by
  exact relativeEntropyLog2_uniform_right hy.2

/-- **Gibbs' inequality**: for any $\mathbf{x}, \mathbf{y}$ in the positive probability simplex,
$0 \le D(\mathbf{x} \Vert \mathbf{y})$. -/
theorem relativeEntropyLog2_nonneg {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (hy : y ∈ posProbSimplex n) :
    0 ≤ relativeEntropyLog2 x y := by
  rw [relativeEntropyLog2_eq_discreteKLDiv_div_log_two]
  refine div_nonneg ?_ (Real.log_pos one_lt_two).le
  exact InformationTheory.discreteKLDiv_nonneg
    (fun i ↦ (hx.1 i).le) (fun i ↦ (hy.1 i).le) hx.2 hy.2
    (fun i hy0 ↦ absurd hy0 (hy.1 i).ne')

theorem relativeEntropyLog2_nonneg_of_mem_orderedPosProbSimplex {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n) :
    0 ≤ relativeEntropyLog2 x y := by
  exact relativeEntropyLog2_nonneg hx.2 hy.2

/-- **Equality in Gibbs' inequality**: on the positive probability simplex,
$D(\mathbf{x} \Vert \mathbf{y}) = 0$ if and only if $\mathbf{x} = \mathbf{y}$. -/
theorem relativeEntropyLog2_eq_zero_iff {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (hy : y ∈ posProbSimplex n) :
    relativeEntropyLog2 x y = 0 ↔ x = y := by
  have : Nonempty (Fin n) := nonempty_fin_of_mem_posProbSimplex hx
  rw [relativeEntropyLog2_eq_sum_log_div_log_two, div_eq_zero_iff,
    or_iff_left (Real.log_pos one_lt_two).ne']
  have hiff := InformationTheory.sum_mul_log_div_eq_iff (s := Finset.univ) Finset.univ_nonempty
    (fun i _ ↦ (hx.1 i).le) (fun i _ ↦ hy.1 i)
  have hsum : (∑ i : Fin n, x i) * Real.log ((∑ i : Fin n, x i) / ∑ i : Fin n, y i) = 0 := by
    simp [hx.2, hy.2]
  rw [← hsum, eq_comm, hiff]
  simp only [Finset.mem_univ, hx.2, hy.2, mul_one, true_implies, funext_iff]

/-- **Uniform upper bound on Shannon entropy**: for any $\mathbf{y}$ in the positive probability
simplex, $H(\mathbf{y}) \le \log_2 n$. -/
theorem shannonEntropyLog2_le_logb_card {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ posProbSimplex n) :
    shannonEntropyLog2 y ≤ Real.logb 2 (n : ℝ) := by
  have hn : 0 < n := card_pos_of_mem_posProbSimplex hy
  have hnonneg := relativeEntropyLog2_nonneg hy (uniformProbVec_mem_posProbSimplex_of_pos hn)
  rw [relativeEntropyLog2_uniform_right hy] at hnonneg
  linarith

theorem shannonEntropyLog2_le_logb_card_of_mem_orderedPosProbSimplex {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ orderedPosProbSimplex n) :
    shannonEntropyLog2 y ≤ Real.logb 2 (n : ℝ) := by
  exact shannonEntropyLog2_le_logb_card hy.2

/-! ### 3. Dobrushin coefficient of ergodicity $\alpha(\mathbf{P})$ and column-allowable matrices -/

/-- The Dobrushin coefficient of ergodicity of a square matrix $\mathbf{P}$:
$\alpha(\mathbf{P}) = \min_{\ell, m} \sum_{i=1}^n \min\{P_{\ell i}, P_{m i}\}$. -/
def dobrushinErgodicity {n : ℕ} [Nonempty (Fin n)] (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun lm : Fin n × Fin n ↦ ∑ i : Fin n, min (P lm.1 i) (P lm.2 i))

theorem dobrushinErgodicity_def {n : ℕ} [Nonempty (Fin n)] (P : Matrix (Fin n) (Fin n) ℝ) :
    dobrushinErgodicity P =
      Finset.univ.inf' Finset.univ_nonempty
        (fun lm : Fin n × Fin n ↦ ∑ i : Fin n, min (P lm.1 i) (P lm.2 i)) := by
  rfl

/-- Relation between $\alpha(\mathbf{P})$ and `Matrix.dobrushinCoeff`:
$\alpha(\mathbf{P}) = 1 - \delta(\mathbf{P})$. -/
theorem dobrushinErgodicity_eq_one_sub_dobrushinCoeff {n : ℕ} [Nonempty (Fin n)]
    (P : Matrix (Fin n) (Fin n) ℝ) :
    dobrushinErgodicity P = 1 - P.dobrushinCoeff := by
  rw [Matrix.dobrushinCoeff_def, dobrushinErgodicity_def, sub_sub_cancel]

/-- Complementary form of the Dobrushin ergodicity coefficient:
$1 - \alpha(\mathbf{P}) = \delta(\mathbf{P})$. -/
theorem one_sub_dobrushinErgodicity_eq_dobrushinCoeff {n : ℕ} [Nonempty (Fin n)]
    (P : Matrix (Fin n) (Fin n) ℝ) :
    1 - dobrushinErgodicity P = P.dobrushinCoeff := by
  rw [dobrushinErgodicity_eq_one_sub_dobrushinCoeff, sub_sub_cancel]

/-- Every pair of rows $(\ell, m)$ has overlap sum at least $\alpha(\mathbf{P})$. -/
theorem sum_min_ge_dobrushinErgodicity {n : ℕ} [Nonempty (Fin n)]
    (P : Matrix (Fin n) (Fin n) ℝ) (l m : Fin n) :
    dobrushinErgodicity P ≤ ∑ i : Fin n, min (P l i) (P m i) := by
  exact Finset.inf'_le (f := fun lm : Fin n × Fin n ↦ ∑ i : Fin n, min (P lm.1 i) (P lm.2 i))
    (Finset.mem_univ (l, m))

theorem one_sub_sum_min_le_one_sub_dobrushinErgodicity {n : ℕ} [Nonempty (Fin n)]
    (P : Matrix (Fin n) (Fin n) ℝ) (l m : Fin n) :
    1 - ∑ i : Fin n, min (P l i) (P m i) ≤ 1 - dobrushinErgodicity P :=
  sub_le_sub_left (sum_min_ge_dobrushinErgodicity P l m) 1

theorem dobrushinErgodicity_nonneg {n : ℕ} [Nonempty (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) :
    0 ≤ dobrushinErgodicity P := by
  rw [dobrushinErgodicity_eq_one_sub_dobrushinCoeff, sub_nonneg]
  exact Matrix.dobrushinCoeff_le_one hP

theorem dobrushinErgodicity_le_one {n : ℕ} [Nonempty (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) :
    dobrushinErgodicity P ≤ 1 := by
  rw [dobrushinErgodicity_eq_one_sub_dobrushinCoeff]
  exact sub_le_self 1 (Matrix.dobrushinCoeff_nonneg hP)

theorem one_sub_dobrushinErgodicity_nonneg {n : ℕ} [Nonempty (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) :
    0 ≤ 1 - dobrushinErgodicity P := by
  rw [one_sub_dobrushinErgodicity_eq_dobrushinCoeff]
  exact Matrix.dobrushinCoeff_nonneg hP

theorem one_sub_dobrushinErgodicity_le_one {n : ℕ} [Nonempty (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) :
    1 - dobrushinErgodicity P ≤ 1 := by
  rw [one_sub_dobrushinErgodicity_eq_dobrushinCoeff]
  exact Matrix.dobrushinCoeff_le_one hP

theorem dobrushinErgodicity_mem_Icc {n : ℕ} [Nonempty (Fin n)]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n)) :
    dobrushinErgodicity P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dobrushinErgodicity_nonneg hP, dobrushinErgodicity_le_one hP⟩

/-- A matrix $\mathbf{C}$ is *column-allowable* if every column contains at least one strictly
positive entry. -/
def IsColumnAllowable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∃ i : Fin n, 0 < C i j

theorem isColumnAllowable_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsColumnAllowable C ↔ ∀ j : Fin n, ∃ i : Fin n, 0 < C i j := by
  rfl

@[simp, grind =]
theorem isColumnAllowable_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsColumnAllowable C ↔ ∀ j : Fin n, ∃ i : Fin n, 0 < C i j := by
  rfl

/-- Any matrix with strictly positive diagonal entries is column-allowable. -/
theorem isColumnAllowable_of_diag_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i : Fin n, 0 < C i i) : IsColumnAllowable C := by
  exact fun j ↦ ⟨j, hdiag j⟩

/-- The identity matrix is column-allowable. -/
theorem isColumnAllowable_one (n : ℕ) :
    IsColumnAllowable (1 : Matrix (Fin n) (Fin n) ℝ) :=
  isColumnAllowable_of_diag_pos fun i ↦ by simp

/-- Every column-stochastic matrix is column-allowable. -/
theorem isColumnAllowable_of_mem_colStochastic {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) : IsColumnAllowable C := by
  intro j
  by_contra! hle
  have hsum : ∑ i : Fin n, C i j ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  linarith [Matrix.sum_col_of_mem_colStochastic hC j]

/-- Every doubly stochastic matrix is column-allowable. -/
theorem isColumnAllowable_of_mem_doublyStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ doublyStochastic ℝ (Fin n)) : IsColumnAllowable P :=
  isColumnAllowable_of_mem_colStochastic
    ((mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP).2)

/-- The product of two nonnegative column-allowable matrices is column-allowable. -/
theorem isColumnAllowable_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j, 0 ≤ A i j) (hB_nonneg : ∀ i j, 0 ≤ B i j)
    (hA : IsColumnAllowable A) (hB : IsColumnAllowable B) :
    IsColumnAllowable (A * B) := by
  intro j
  obtain ⟨k, hk⟩ := hB j
  obtain ⟨i, hi⟩ := hA k
  refine ⟨i, lt_of_lt_of_le (mul_pos hi hk) ?_⟩
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun t _ ↦ mul_nonneg (hA_nonneg i t) (hB_nonneg t j))
    (Finset.mem_univ k)

/-- Left multiplication of a nonnegative column-allowable matrix by a strictly positive vector
produces a strictly positive vector. -/
theorem vecMul_pos_of_isColumnAllowable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC_nonneg : ∀ i j, 0 ≤ C i j) (hAllow : IsColumnAllowable C)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (j : Fin n) :
    0 < (x ᵥ* C) j := by
  obtain ⟨i, hi⟩ := hAllow j
  refine lt_of_lt_of_le (mul_pos (hx i) hi) ?_
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (hx k).le (hC_nonneg k j)) (Finset.mem_univ i)

/-- Right multiplication by a row-stochastic matrix preserves the sum of entries of a row vector. -/
theorem sum_vecMul_of_mem_rowStochastic {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.rowStochastic ℝ (Fin n)) (x : Fin n → ℝ) :
    ∑ j : Fin n, (x ᵥ* C) j = ∑ i : Fin n, x i := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hC i, mul_one]

/-- Right multiplication by a row-stochastic, column-allowable matrix maps the positive probability
simplex into itself. -/
theorem vecMul_mem_posProbSimplex_of_rowStochastic_of_isColumnAllowable {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable C) {x : Fin n → ℝ} (hx : x ∈ posProbSimplex n) :
    x ᵥ* C ∈ posProbSimplex n := by
  exact ⟨vecMul_pos_of_isColumnAllowable (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hC) hAllow
    hx.1, (sum_vecMul_of_mem_rowStochastic hC x).trans hx.2⟩

theorem vecMul_mem_posProbSimplex_of_mem_orderedPosProbSimplex {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable C) {x : Fin n → ℝ} (hx : x ∈ orderedPosProbSimplex n) :
    x ᵥ* C ∈ posProbSimplex n := by
  exact vecMul_mem_posProbSimplex_of_rowStochastic_of_isColumnAllowable hC hAllow hx.2

/-- The uniform probability distribution is a left fixed point of any column-stochastic matrix. -/
theorem uniformProbVec_vecMul_of_mem_colStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.colStochastic ℝ (Fin n)) :
    uniformProbVec n ᵥ* P = uniformProbVec n := by
  ext j
  simp only [Matrix.vecMul, dotProduct, uniformProbVec_apply, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic hP j, mul_one]

/-- The uniform probability distribution is a left fixed point of any doubly stochastic matrix. -/
theorem uniformProbVec_vecMul_of_mem_doublyStochastic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    uniformProbVec n ᵥ* P = uniformProbVec n :=
  uniformProbVec_vecMul_of_mem_colStochastic
    ((mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hP).2)

/-! ### 4. Relative-entropy contraction inequality (Lemma 5.2) -/

/-- Finite log-sum inequality allowing simultaneous zeros ($b_i = 0 \implies a_i = 0$). -/
private lemma sum_mul_log_div_le_of_nonneg {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hzero : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  classical
  let s' := s.filter (fun i ↦ 0 < b i)
  have hsub : s' ⊆ s := Finset.filter_subset _ s
  have hb_zero : ∀ i ∈ s, i ∉ s' → b i = 0 := fun i hi hni ↦ by
    have hnot : ¬ (0 < b i) := fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hb i hi)
  have ha_zero : ∀ i ∈ s, i ∉ s' → a i = 0 := fun i hi hni ↦
    hzero i hi (hb_zero i hi hni)
  have hsum_a : ∑ i ∈ s', a i = ∑ i ∈ s, a i :=
    Finset.sum_subset hsub ha_zero
  have hsum_b : ∑ i ∈ s', b i = ∑ i ∈ s, b i :=
    Finset.sum_subset hsub hb_zero
  have hsum_ab : ∑ i ∈ s', a i * Real.log (a i / b i) = ∑ i ∈ s, a i * Real.log (a i / b i) :=
    Finset.sum_subset hsub fun i hi hni ↦ by simp [ha_zero i hi hni]
  rw [← hsum_a, ← hsum_b, ← hsum_ab]
  rcases s'.eq_empty_or_nonempty with h_emp | hs'
  · simp [h_emp]
  · exact InformationTheory.sum_mul_log_div_le hs' (fun i hi ↦ ha i (hsub hi))
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)

/-- Two-term log-sum inequality allowing simultaneous zeros ($b_k = 0 \implies a_k = 0$). -/
private lemma add_mul_log_add_div_le {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hz₁ : b₁ = 0 → a₁ = 0) (hz₂ : b₂ = 0 → a₂ = 0) :
    (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
  let a : Bool → ℝ := fun k ↦ cond k a₁ a₂
  let b : Bool → ℝ := fun k ↦ cond k b₁ b₂
  have h := sum_mul_log_div_le_of_nonneg (Finset.univ : Finset Bool) (a := a) (b := b)
    (fun k _ ↦ by cases k <;> [exact ha₂; exact ha₁])
    (fun k _ ↦ by cases k <;> [exact hb₂; exact hb₁])
    (fun k _ ↦ by cases k <;> [exact hz₂; exact hz₁])
  simpa [a, b, add_comm] using h

private lemma mul_log_div_self (t : ℝ) : t * Real.log (t / t) = 0 := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [div_self ht]

private lemma mul_log_mul_div_mul {u v c : ℝ} (hc : 0 ≤ c) :
    (u * c) * Real.log ((u * c) / (v * c)) = c * (u * Real.log (u / v)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [mul_div_mul_right u v hc_pos.ne']
    ring

/-- Pointwise column inequality for a 2-point pair $(u_1, u_2)$ and $(v_1, v_2)$ with equal mass
$u_1 + u_2 = v_1 + v_2$: splitting out the shared overlap $\min(c_1, c_2)$ bounds the column
relative-entropy term by the residual non-overlap differences $c_1 - \min(c_1, c_2)$ and
$c_2 - \min(c_1, c_2)$. -/
private lemma two_point_kl_contraction_term {u₁ u₂ v₁ v₂ c₁ c₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hsum : u₁ + u₂ = v₁ + v₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (u₁ * c₁ + u₂ * c₂) * Real.log ((u₁ * c₁ + u₂ * c₂) / (v₁ * c₁ + v₂ * c₂)) ≤
      (c₁ - min c₁ c₂) * (u₁ * Real.log (u₁ / v₁)) +
        (c₂ - min c₁ c₂) * (u₂ * Real.log (u₂ / v₂)) := by
  rcases le_total c₁ c₂ with hle | hle
  · have hmin : min c₁ c₂ = c₁ := min_eq_left hle
    have hsub : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hle
    have hu_split : u₁ * c₁ + u₂ * c₂ = (u₁ + u₂) * c₁ + u₂ * (c₂ - c₁) := by ring
    have hv_split : v₁ * c₁ + v₂ * c₂ = (u₁ + u₂) * c₁ + v₂ * (c₂ - c₁) := by
      calc v₁ * c₁ + v₂ * c₂ = (v₁ + v₂) * c₁ + v₂ * (c₂ - c₁) := by ring
        _ = (u₁ + u₂) * c₁ + v₂ * (c₂ - c₁) := by rw [hsum]
    rw [hu_split, hv_split, hmin, sub_self, zero_mul, zero_add]
    have hlog := add_mul_log_add_div_le
      (mul_nonneg (add_pos hu₁ hu₂).le hc₁) (mul_nonneg hu₂.le hsub)
      (mul_nonneg (add_pos hu₁ hu₂).le hc₁) (mul_nonneg hv₂.le hsub)
      (fun h ↦ h) (fun h ↦ by
        rcases mul_eq_zero.mp h with hv0 | hc0
        · exact absurd hv0 hv₂.ne'
        · simp [hc0])
    rw [mul_log_div_self, zero_add, mul_log_mul_div_mul hsub] at hlog
    exact hlog
  · have hmin : min c₁ c₂ = c₂ := min_eq_right hle
    have hsub : 0 ≤ c₁ - c₂ := sub_nonneg.mpr hle
    have hu_split : u₁ * c₁ + u₂ * c₂ = (u₁ + u₂) * c₂ + u₁ * (c₁ - c₂) := by ring
    have hv_split : v₁ * c₁ + v₂ * c₂ = (u₁ + u₂) * c₂ + v₁ * (c₁ - c₂) := by
      calc v₁ * c₁ + v₂ * c₂ = (v₁ + v₂) * c₂ + v₁ * (c₁ - c₂) := by ring
        _ = (u₁ + u₂) * c₂ + v₁ * (c₁ - c₂) := by rw [hsum]
    rw [hu_split, hv_split, hmin, sub_self, zero_mul, add_zero]
    have hlog := add_mul_log_add_div_le
      (mul_nonneg (add_pos hu₁ hu₂).le hc₂) (mul_nonneg hu₁.le hsub)
      (mul_nonneg (add_pos hu₁ hu₂).le hc₂) (mul_nonneg hv₁.le hsub)
      (fun h ↦ h) (fun h ↦ by
        rcases mul_eq_zero.mp h with hv0 | hc0
        · exact absurd hv0 hv₁.ne'
        · simp [hc0])
    rw [mul_log_div_self, zero_add, mul_log_mul_div_mul hsub] at hlog
    exact hlog

/-- Two-point Dobrushin contraction across all columns of a row-stochastic matrix $\mathbf{C}$. -/
private lemma two_point_kl_contraction {n : ℕ} [Nonempty (Fin n)]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (i j : Fin n) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hsum : u₁ + u₂ = v₁ + v₂) :
    (∑ m : Fin n, (u₁ * C i m + u₂ * C j m) *
        Real.log ((u₁ * C i m + u₂ * C j m) / (v₁ * C i m + v₂ * C j m))) ≤
      (1 - dobrushinErgodicity C) * (u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂)) := by
  have hkl_nonneg : 0 ≤ u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂) := by
    have h0 := add_mul_log_add_div_le hu₁.le hu₂.le hv₁.le hv₂.le
      (fun h ↦ absurd h hv₁.ne') (fun h ↦ absurd h hv₂.ne')
    rwa [hsum, div_self (add_pos hv₁ hv₂).ne', Real.log_one, mul_zero] at h0
  calc ∑ m : Fin n, (u₁ * C i m + u₂ * C j m) *
          Real.log ((u₁ * C i m + u₂ * C j m) / (v₁ * C i m + v₂ * C j m))
      ≤ ∑ m : Fin n, ((C i m - min (C i m) (C j m)) * (u₁ * Real.log (u₁ / v₁)) +
          (C j m - min (C i m) (C j m)) * (u₂ * Real.log (u₂ / v₂))) :=
        Finset.sum_le_sum fun m _ ↦ two_point_kl_contraction_term hu₁ hu₂ hv₁ hv₂ hsum
          (Matrix.nonneg_of_mem_rowStochastic hC) (Matrix.nonneg_of_mem_rowStochastic hC)
    _ = (1 - ∑ m : Fin n, min (C i m) (C j m)) *
          (u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Matrix.sum_row_of_mem_rowStochastic hC i,
          Matrix.sum_row_of_mem_rowStochastic hC j]
        ring
    _ ≤ (1 - dobrushinErgodicity C) *
          (u₁ * Real.log (u₁ / v₁) + u₂ * Real.log (u₂ / v₂)) :=
        mul_le_mul_of_nonneg_right
          (one_sub_sum_min_le_one_sub_dobrushinErgodicity C i j) hkl_nonneg

/-- Partition of any sum over `Fin n` into the subsets where $x_k = y_k$, $y_i < x_i$, and
$x_j < y_j$. -/
private lemma sum_univ_eq_sum_ieq_add_ipos_add_ineg {n : ℕ} (x y : Fin n → ℝ) (f : Fin n → ℝ) :
    ∑ t : Fin n, f t =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ x k = y k), f k) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i < x i), f i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j < y j), f j) := by
  have hpos : Finset.filter (fun i : Fin n ↦ ¬ (x i = y i) ∧ y i < x i) Finset.univ =
      Finset.filter (fun i : Fin n ↦ y i < x i) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have hneg : Finset.filter (fun j : Fin n ↦ ¬ (x j = y j) ∧ ¬ (y j < x j)) Finset.univ =
      Finset.filter (fun j : Fin n ↦ x j < y j) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnlt⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) hne,
      fun hlt ↦ ⟨hlt.ne, not_lt_of_gt hlt⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ x k = y k) f,
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k : Fin n ↦ ¬ (x k = y k))) (fun i : Fin n ↦ y i < x i) f,
    Finset.filter_filter, Finset.filter_filter, hpos, hneg, ← add_assoc]

/-- Balance of positive and negative differences between two vectors with equal total sum. -/
private lemma sum_ineg_sub_eq_sum_ipos_sub {n : ℕ} {x y : Fin n → ℝ}
    (hsum : ∑ t : Fin n, x t = ∑ t : Fin n, y t) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j < y j), (y j - x j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i < x i), (x i - y i) := by
  have hzero : ∑ t : Fin n, (x t - y t) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [sum_univ_eq_sum_ieq_add_ipos_add_ineg x y (fun t ↦ x t - y t)] at hzero
  have hieq : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ x k = y k), (x k - y k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ sub_eq_zero.mpr (Finset.mem_filter.mp hk).2
  have hineg : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j < y j), (x j - y j) =
      -∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j < y j), (y j - x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Bilinear decomposition of $\sum_t x_t g_t$ across `Ieq` and `Ipos ×ˢ Ineg`. -/
private lemma sum_mul_eq_ieq_add_product_ipos_ineg {n : ℕ} {x y : Fin n → ℝ}
    (hsum : ∑ t : Fin n, x t = ∑ t : Fin n, y t)
    (hS : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i < x i), (x i - y i))
    (g : Fin n → ℝ) :
    let Ipos := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
    let Ineg := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
    let Ieq := Finset.univ.filter (fun k : Fin n ↦ x k = y k)
    let S := ∑ i ∈ Ipos, (x i - y i)
    ∑ t : Fin n, x t * g t =
      (∑ k ∈ Ieq, x k * g k) +
        ∑ ij ∈ Ipos ×ˢ Ineg,
          (((y ij.2 - x ij.2) * x ij.1 / S) * g ij.1 +
            ((x ij.1 - y ij.1) * x ij.2 / S) * g ij.2) := by
  intro Ipos Ineg Ieq S
  have hS_ne : S ≠ 0 := hS.ne'
  have hS_neg : ∑ j ∈ Ineg, (y j - x j) = S := sum_ineg_sub_eq_sum_ipos_sub hsum
  rw [sum_univ_eq_sum_ieq_add_ipos_add_ineg x y (fun t ↦ x t * g t), add_assoc]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc x i * g i = (∑ j ∈ Ineg, (y j - x j)) * (x i * g i / S) := by
          rw [hS_neg, mul_div_cancel₀ _ hS_ne]
      _ = ∑ j ∈ Ineg, ((y j - x j) * x i / S) * g i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc x j * g j = (∑ i ∈ Ipos, (x i - y i)) * (x j * g j / S) := by
          rw [mul_div_cancel₀ _ hS_ne]
      _ = ∑ i ∈ Ipos, ((x i - y i) * x j / S) * g j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Bilinear decomposition of $\sum_t y_t g_t$ across `Ieq` and `Ipos ×ˢ Ineg`. -/
private lemma sum_mul_right_eq_ieq_add_product_ipos_ineg {n : ℕ} {x y : Fin n → ℝ}
    (hsum : ∑ t : Fin n, x t = ∑ t : Fin n, y t)
    (hS : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i < x i), (x i - y i))
    (g : Fin n → ℝ) :
    let Ipos := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
    let Ineg := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
    let Ieq := Finset.univ.filter (fun k : Fin n ↦ x k = y k)
    let S := ∑ i ∈ Ipos, (x i - y i)
    ∑ t : Fin n, y t * g t =
      (∑ k ∈ Ieq, y k * g k) +
        ∑ ij ∈ Ipos ×ˢ Ineg,
          (((y ij.2 - x ij.2) * y ij.1 / S) * g ij.1 +
            ((x ij.1 - y ij.1) * y ij.2 / S) * g ij.2) := by
  intro Ipos Ineg Ieq S
  have hS_ne : S ≠ 0 := hS.ne'
  have hS_neg : ∑ j ∈ Ineg, (y j - x j) = S := sum_ineg_sub_eq_sum_ipos_sub hsum
  rw [sum_univ_eq_sum_ieq_add_ipos_add_ineg x y (fun t ↦ y t * g t), add_assoc]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc y i * g i = (∑ j ∈ Ineg, (y j - x j)) * (y i * g i / S) := by
          rw [hS_neg, mul_div_cancel₀ _ hS_ne]
      _ = ∑ j ∈ Ineg, ((y j - x j) * y i / S) * g i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc y j * g j = (∑ i ∈ Ipos, (x i - y i)) * (y j * g j / S) := by
          rw [mul_div_cancel₀ _ hS_ne]
      _ = ∑ i ∈ Ipos, ((x i - y i) * y j / S) * g j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Log-sum inequality for a shared nonnegative offset $a_0$ plus a finite sum with strictly
positive total denominator $0 < a_0 + \sum_{i \in s} b_i$. -/
private lemma add_sum_mul_log_div_le_of_pos {ι : Type*} (s : Finset ι)
    {a₀ : ℝ} {a b : ι → ℝ} (ha₀ : 0 ≤ a₀)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hzero : ∀ i ∈ s, b i = 0 → a i = 0)
    (hB_pos : 0 < a₀ + ∑ i ∈ s, b i) :
    (a₀ + ∑ i ∈ s, a i) * Real.log ((a₀ + ∑ i ∈ s, a i) / (a₀ + ∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  rcases (Finset.sum_nonneg hb).eq_or_lt with hB0 | hB_sum_pos
  · have hb_all : ∀ i ∈ s, b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0.symm
    have ha_all : ∀ i ∈ s, a i = 0 := fun i hi ↦ hzero i hi (hb_all i hi)
    have hA0 : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero ha_all
    have ha₀_pos : 0 < a₀ := by linarith
    rw [← hB0, hA0, add_zero, div_self ha₀_pos.ne', Real.log_one, mul_zero,
      Finset.sum_eq_zero fun i hi ↦ by simp [ha_all i hi]]
  · have hstep1 := add_mul_log_add_div_le ha₀ (Finset.sum_nonneg ha)
      ha₀ hB_sum_pos.le (fun h ↦ h) (fun h ↦ absurd h hB_sum_pos.ne')
    rw [mul_log_div_self, zero_add] at hstep1
    exact hstep1.trans (sum_mul_log_div_le_of_nonneg s ha hb hzero)

/-- Natural-logarithm relative-entropy contraction inequality on the positive probability
simplex. -/
private lemma discreteKLDiv_vecMul_le_one_sub_dobrushinErgodicity_mul {n : ℕ} [Nonempty (Fin n)]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable C)
    {x y : Fin n → ℝ} (hx : x ∈ posProbSimplex n) (hy : y ∈ posProbSimplex n) :
    InformationTheory.discreteKLDiv (x ᵥ* C) (y ᵥ* C) ≤
      (1 - dobrushinErgodicity C) * InformationTheory.discreteKLDiv x y := by
  have hyC_pos : ∀ m : Fin n, 0 < (y ᵥ* C) m :=
    vecMul_pos_of_isColumnAllowable
      (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hC) hAllow hy.1
  let Ipos := Finset.univ.filter (fun i : Fin n ↦ y i < x i)
  let Ineg := Finset.univ.filter (fun j : Fin n ↦ x j < y j)
  let Ieq := Finset.univ.filter (fun k : Fin n ↦ x k = y k)
  let S := ∑ i ∈ Ipos, (x i - y i)
  have hxy_sum : ∑ t : Fin n, x t = ∑ t : Fin n, y t := hx.2.trans hy.2.symm
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hIpos : ∀ i ∈ Ipos, x i - y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le).mp hS0.symm
    have hS_neg : ∑ j ∈ Ineg, (y j - x j) = 0 :=
      (sum_ineg_sub_eq_sum_ipos_sub hxy_sum).trans hS0.symm
    have hIneg : ∀ j ∈ Ineg, y j - x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le).mp hS_neg
    have hxy : x = y := funext fun t ↦ by
      rcases lt_trichotomy (x t) (y t) with hlt | heq | hgt
      · linarith [hIneg t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)]
      · exact heq
      · linarith [hIpos t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩)]
    simp [hxy]
  · let u₁ : Fin n × Fin n → ℝ := fun ij ↦ (y ij.2 - x ij.2) * x ij.1 / S
    let u₂ : Fin n × Fin n → ℝ := fun ij ↦ (x ij.1 - y ij.1) * x ij.2 / S
    let v₁ : Fin n × Fin n → ℝ := fun ij ↦ (y ij.2 - x ij.2) * y ij.1 / S
    let v₂ : Fin n × Fin n → ℝ := fun ij ↦ (x ij.1 - y ij.1) * y ij.2 / S
    have hu₁_pos : ∀ ij ∈ Ipos ×ˢ Ineg, 0 < u₁ ij := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨_, hj⟩
      exact div_pos (mul_pos (sub_pos.mpr (Finset.mem_filter.mp hj).2) (hx.1 ij.1)) hS_pos
    have hu₂_pos : ∀ ij ∈ Ipos ×ˢ Ineg, 0 < u₂ ij := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨hi, _⟩
      exact div_pos (mul_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (hx.1 ij.2)) hS_pos
    have hv₁_pos : ∀ ij ∈ Ipos ×ˢ Ineg, 0 < v₁ ij := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨_, hj⟩
      exact div_pos (mul_pos (sub_pos.mpr (Finset.mem_filter.mp hj).2) (hy.1 ij.1)) hS_pos
    have hv₂_pos : ∀ ij ∈ Ipos ×ˢ Ineg, 0 < v₂ ij := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨hi, _⟩
      exact div_pos (mul_pos (sub_pos.mpr (Finset.mem_filter.mp hi).2) (hy.1 ij.2)) hS_pos
    have huv_sum : ∀ ij : Fin n × Fin n, u₁ ij + u₂ ij = v₁ ij + v₂ ij := fun ij ↦ by
      dsimp only [u₁, u₂, v₁, v₂]; ring
    have hu₁_div : ∀ ij ∈ Ipos ×ˢ Ineg, u₁ ij / v₁ ij = x ij.1 / y ij.1 := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨_, hj⟩
      have hne : y ij.2 - x ij.2 ≠ 0 := (sub_pos.mpr (Finset.mem_filter.mp hj).2).ne'
      have hSne : S ≠ 0 := hS_pos.ne'
      dsimp only [u₁, v₁]
      rw [div_div_div_cancel_right₀ hSne, mul_div_mul_left _ _ hne]
    have hu₂_div : ∀ ij ∈ Ipos ×ˢ Ineg, u₂ ij / v₂ ij = x ij.2 / y ij.2 := fun ij hij ↦ by
      rcases Finset.mem_product.mp hij with ⟨hi, _⟩
      have hne : x ij.1 - y ij.1 ≠ 0 := (sub_pos.mpr (Finset.mem_filter.mp hi).2).ne'
      have hSne : S ≠ 0 := hS_pos.ne'
      dsimp only [u₂, v₂]
      rw [div_div_div_cancel_right₀ hSne, mul_div_mul_left _ _ hne]
    have hcol_le : ∀ m : Fin n,
        (x ᵥ* C) m * Real.log ((x ᵥ* C) m / (y ᵥ* C) m) ≤
          ∑ ij ∈ Ipos ×ˢ Ineg,
            (u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) *
              Real.log ((u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) /
                (v₁ ij * C ij.1 m + v₂ ij * C ij.2 m)) := by
      intro m
      have hxC : (x ᵥ* C) m = (∑ k ∈ Ieq, x k * C k m) +
          ∑ ij ∈ Ipos ×ˢ Ineg, (u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) :=
        sum_mul_eq_ieq_add_product_ipos_ineg hxy_sum hS_pos (fun t ↦ C t m)
      have hyC : (y ᵥ* C) m = (∑ k ∈ Ieq, y k * C k m) +
          ∑ ij ∈ Ipos ×ˢ Ineg, (v₁ ij * C ij.1 m + v₂ ij * C ij.2 m) :=
        sum_mul_right_eq_ieq_add_product_ipos_ineg hxy_sum hS_pos (fun t ↦ C t m)
      have hIeq_eq : ∑ k ∈ Ieq, y k * C k m = ∑ k ∈ Ieq, x k * C k m :=
        Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      have hA_nonneg : ∀ ij ∈ Ipos ×ˢ Ineg, 0 ≤ u₁ ij * C ij.1 m + u₂ ij * C ij.2 m :=
        fun ij hij ↦ add_nonneg
          (mul_nonneg (hu₁_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC))
          (mul_nonneg (hu₂_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC))
      have hB_nonneg : ∀ ij ∈ Ipos ×ˢ Ineg, 0 ≤ v₁ ij * C ij.1 m + v₂ ij * C ij.2 m :=
        fun ij hij ↦ add_nonneg
          (mul_nonneg (hv₁_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC))
          (mul_nonneg (hv₂_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC))
      have hAB_zero : ∀ ij ∈ Ipos ×ˢ Ineg,
          v₁ ij * C ij.1 m + v₂ ij * C ij.2 m = 0 →
            u₁ ij * C ij.1 m + u₂ ij * C ij.2 m = 0 := by
        intro ij hij hB0
        have hC1 : 0 ≤ v₁ ij * C ij.1 m :=
          mul_nonneg (hv₁_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC)
        have hC2 : 0 ≤ v₂ ij * C ij.2 m :=
          mul_nonneg (hv₂_pos ij hij).le (Matrix.nonneg_of_mem_rowStochastic hC)
        have hv10 : v₁ ij * C ij.1 m = 0 := by linarith
        have hv20 : v₂ ij * C ij.2 m = 0 := by linarith
        have hc10 : C ij.1 m = 0 :=
          (mul_eq_zero.mp hv10).resolve_left (hv₁_pos ij hij).ne'
        have hc20 : C ij.2 m = 0 :=
          (mul_eq_zero.mp hv20).resolve_left (hv₂_pos ij hij).ne'
        simp [hc10, hc20]
      have hIeq_nonneg : 0 ≤ ∑ k ∈ Ieq, x k * C k m :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hx.1 k).le (Matrix.nonneg_of_mem_rowStochastic hC)
      have hyC_m_pos : 0 < (∑ k ∈ Ieq, x k * C k m) +
          ∑ ij ∈ Ipos ×ˢ Ineg, (v₁ ij * C ij.1 m + v₂ ij * C ij.2 m) := by
        rw [← hIeq_eq, ← hyC]
        exact hyC_pos m
      rw [hxC, hyC, hIeq_eq]
      exact add_sum_mul_log_div_le_of_pos (Ipos ×ˢ Ineg) hIeq_nonneg hA_nonneg hB_nonneg
        hAB_zero hyC_m_pos
    have hkl_decomp :
        ∑ ij ∈ Ipos ×ˢ Ineg,
          (u₁ ij * Real.log (u₁ ij / v₁ ij) + u₂ ij * Real.log (u₂ ij / v₂ ij)) =
        InformationTheory.discreteKLDiv x y := by
      have hdecomp := sum_mul_eq_ieq_add_product_ipos_ineg hxy_sum hS_pos
        (fun t ↦ Real.log (x t / y t))
      have hIeq_zero : ∑ k ∈ Ieq, x k * Real.log (x k / y k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [(Finset.mem_filter.mp hk).2, mul_log_div_self]
      rw [InformationTheory.discreteKLDiv_eq_sum, hdecomp, hIeq_zero, zero_add]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [hu₁_div ij hij, hu₂_div ij hij]
    rw [InformationTheory.discreteKLDiv_eq_sum (x ᵥ* C) (y ᵥ* C)]
    calc ∑ m : Fin n, (x ᵥ* C) m * Real.log ((x ᵥ* C) m / (y ᵥ* C) m)
        ≤ ∑ m : Fin n, ∑ ij ∈ Ipos ×ˢ Ineg,
            (u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) *
              Real.log ((u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) /
                (v₁ ij * C ij.1 m + v₂ ij * C ij.2 m)) :=
          Finset.sum_le_sum fun m _ ↦ hcol_le m
      _ = ∑ ij ∈ Ipos ×ˢ Ineg, ∑ m : Fin n,
            (u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) *
              Real.log ((u₁ ij * C ij.1 m + u₂ ij * C ij.2 m) /
                (v₁ ij * C ij.1 m + v₂ ij * C ij.2 m)) :=
          Finset.sum_comm
      _ ≤ ∑ ij ∈ Ipos ×ˢ Ineg,
            (1 - dobrushinErgodicity C) *
              (u₁ ij * Real.log (u₁ ij / v₁ ij) + u₂ ij * Real.log (u₂ ij / v₂ ij)) :=
          Finset.sum_le_sum fun ij hij ↦
            two_point_kl_contraction hC ij.1 ij.2
              (hu₁_pos ij hij) (hu₂_pos ij hij) (hv₁_pos ij hij) (hv₂_pos ij hij) (huv_sum ij)
      _ = (1 - dobrushinErgodicity C) * InformationTheory.discreteKLDiv x y := by
          rw [← Finset.mul_sum, hkl_decomp]

/-- **Relative-entropy contraction on the positive probability simplex**:
for any row-stochastic, column-allowable matrix $\mathbf{C}$ and any
$\mathbf{x}, \mathbf{y}$ in the positive probability simplex,
$D(\mathbf{x}\mathbf{C} \Vert \mathbf{y}\mathbf{C}) \le
(1 - \alpha(\mathbf{C})) D(\mathbf{x} \Vert \mathbf{y})$. -/
theorem lemma_relative_entropy_posProbSimplex {n : ℕ} [Nonempty (Fin n)]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable C) {x y : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (hy : y ∈ posProbSimplex n) :
    relativeEntropyLog2 (x ᵥ* C) (y ᵥ* C) ≤
      (1 - dobrushinErgodicity C) * relativeEntropyLog2 x y := by
  rw [relativeEntropyLog2_eq_discreteKLDiv_div_log_two,
    relativeEntropyLog2_eq_discreteKLDiv_div_log_two, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (discreteKLDiv_vecMul_le_one_sub_dobrushinErgodicity_mul hC hAllow hx hy)
    (Real.log_pos one_lt_two).le

/-- **Relative-entropy contraction on the ordered positive probability simplex $\mathcal{P}_n$**:
for any row-stochastic, column-allowable matrix $\mathbf{C} \in \mathbb{R}_+^{n \times n}$ and
any $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$,
$D(\mathbf{x}\mathbf{C} \Vert \mathbf{y}\mathbf{C}) \le
(1 - \alpha(\mathbf{C})) D(\mathbf{x} \Vert \mathbf{y})$. -/
theorem lemma_relative_entropy {n : ℕ} [Nonempty (Fin n)]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable C) {x y : Fin n → ℝ}
    (hx : x ∈ orderedPosProbSimplex n) (hy : y ∈ orderedPosProbSimplex n) :
    relativeEntropyLog2 (x ᵥ* C) (y ᵥ* C) ≤
      (1 - dobrushinErgodicity C) * relativeEntropyLog2 x y := by
  exact lemma_relative_entropy_posProbSimplex hC hAllow hx.2 hy.2

/-- **Entropy lower bound via relative-entropy contraction**:
for any row-stochastic, column-allowable matrix $\mathbf{U}$ and any
$\mathbf{x}, \mathbf{y}$ in the positive probability simplex with
$\mathbf{x} = \mathbf{y}\mathbf{U}$,
$H(\mathbf{x}) \ge (1 - \alpha(\mathbf{U})) H(\mathbf{y}) +
\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{U})_i) - (1 - \alpha(\mathbf{U})) \log_2 n$. -/
theorem shannonEntropyLog2_ge_of_vecMul_rowStochastic {n : ℕ} [Nonempty (Fin n)]
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.rowStochastic ℝ (Fin n))
    (hAllow : IsColumnAllowable U) {x y : Fin n → ℝ}
    (hx : x ∈ posProbSimplex n) (hy : y ∈ posProbSimplex n) (hxy : x = y ᵥ* U) :
    (1 - dobrushinErgodicity U) * shannonEntropyLog2 y +
        (∑ i : Fin n, x i * Real.logb 2 (1 / (uniformProbVec n ᵥ* U) i)) -
        (1 - dobrushinErgodicity U) * Real.logb 2 (n : ℝ) ≤
      shannonEntropyLog2 x := by
  have hu : uniformProbVec n ∈ posProbSimplex n :=
    uniformProbVec_mem_posProbSimplex_of_nonempty
  have huU : uniformProbVec n ᵥ* U ∈ posProbSimplex n :=
    vecMul_mem_posProbSimplex_of_rowStochastic_of_isColumnAllowable hU hAllow hu
  have hcontr := lemma_relative_entropy_posProbSimplex hU hAllow hy hu
  rw [← hxy, relativeEntropyLog2_eq_sum_sub_shannonEntropyLog2 hx.1 huU.1,
    relativeEntropyLog2_uniform_right hy] at hcontr
  linarith

end Papers.arxiv_2405_07787
