module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for Gradient-Push Mixing Matrices and Weighted Norms

Defines the canonical mathematical objects for distributed optimization via the gradient-push
algorithm over `EuclideanSpace ℝ (Fin d)` on a network of `n` agents:

- Mixing matrices (`IsMixingMatrix`) built on Mathlib's `Matrix.colStochastic ℝ (Fin n)` and
  `Matrix.IsIrreducible`, together with strictly positive diagonal self-loops.
- The rank-one limit matrix $W^\infty = \pi \mathbf{1}_n^\top$ (`wInfty`) and its algebraic
  identities.
- The weighted $\pi$-inner product (`piInner`) and $\pi$-norm (`piNorm`) on $\mathbb{R}^n$,
  bridged to `Matrix.weightedNorm` (`piNorm_eq_weightedNorm`), and the weighted
  $(\pi \otimes \mathbf{1}_d)$-norm (`piVecNorm`) on `Fin n → EuclideanSpace ℝ (Fin d)`.
- The Kronecker mixing operator (`mixOp`) defined via `Matrix.kronIdMap`, the Kronecker vector
  embedding (`kronVec`), the block average (`blockAvg`), and the induced operator norms
  (`piOpNorm`, `piVecOpNorm`).

## Main declarations

- `Papers.arxiv_2407_13564.IsMixingMatrix`, `Papers.arxiv_2407_13564.wInfty`
- `Papers.arxiv_2407_13564.piInner`, `Papers.arxiv_2407_13564.piNorm`,
  `Papers.arxiv_2407_13564.piNorm_eq_weightedNorm`, `Papers.arxiv_2407_13564.piVecNorm`
- `Papers.arxiv_2407_13564.mixOp`, `Papers.arxiv_2407_13564.kronVec`,
  `Papers.arxiv_2407_13564.blockAvg`, `Papers.arxiv_2407_13564.mixOp_wInfty_eq_kronVec`
- `Papers.arxiv_2407_13564.piOpNorm`, `Papers.arxiv_2407_13564.piVecOpNorm`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1 (Assumptions `\label{ass-1}`, Notation).
- Section 3 (`\label{eq-3-18}` for $J$).
- Section 5 (`\label{eq-5-1}` for $(W^\infty \otimes I_d) w = n \pi \otimes \bar{w}$).

## Formalization Notes

Assumptions `\label{ass-1}` (line 163) writes "directed edge $(i,j)$" where "directed path"
(irreducibility) is meant, alongside self-loops $W_{ii} > 0$ from line 160.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section MixingMatrix

variable {n : ℕ}

/-- A valid mixing matrix for the gradient-push algorithm: column-stochastic
(`W ∈ Matrix.colStochastic ℝ (Fin n)`), irreducible (strongly connected directed communication
graph), with strictly positive diagonal entries (self-loops at every agent). -/
def IsMixingMatrix (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W ∈ Matrix.colStochastic ℝ (Fin n) ∧ W.IsIrreducible ∧ ∀ i : Fin n, 0 < W i i

/-- Definitional unfolding of `IsMixingMatrix`. -/
theorem isMixingMatrix_def (W : Matrix (Fin n) (Fin n) ℝ) :
    IsMixingMatrix W =
      (W ∈ Matrix.colStochastic ℝ (Fin n) ∧ W.IsIrreducible ∧ ∀ i : Fin n, 0 < W i i) :=
  rfl

/-- Characterization of `IsMixingMatrix`. -/
@[simp, grind =]
theorem isMixingMatrix_iff {W : Matrix (Fin n) (Fin n) ℝ} :
    IsMixingMatrix W ↔
      W ∈ Matrix.colStochastic ℝ (Fin n) ∧ W.IsIrreducible ∧ ∀ i : Fin n, 0 < W i i :=
  Iff.rfl

/-- Column-stochasticity of a mixing matrix. -/
theorem IsMixingMatrix.mem_colStochastic {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W) :
    W ∈ Matrix.colStochastic ℝ (Fin n) :=
  hW.1

/-- Irreducibility (strong connectivity) of a mixing matrix. -/
theorem IsMixingMatrix.irreducible {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W) :
    W.IsIrreducible :=
  hW.2.1

/-- Strictly positive self-loop weights of a mixing matrix. -/
theorem IsMixingMatrix.diag_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    (i : Fin n) : 0 < W i i :=
  hW.2.2 i

/-- Entrywise nonnegativity of a mixing matrix. -/
theorem IsMixingMatrix.nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    (i j : Fin n) : 0 ≤ W i j :=
  Matrix.nonneg_of_mem_colStochastic hW.mem_colStochastic

/-- Every column of a mixing matrix sums to `1`. -/
theorem IsMixingMatrix.col_sum {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    (j : Fin n) : ∑ i : Fin n, W i j = 1 :=
  Matrix.sum_col_of_mem_colStochastic hW.mem_colStochastic j

/-- The rank-one limit matrix $W^\infty = \pi \mathbf{1}_n^\top$, whose $(i, j)$ entry is
$\pi_i$. -/
def wInfty (π : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i _ ↦ π i

/-- Definitional unfolding of `wInfty`. -/
theorem wInfty_def (π : Fin n → ℝ) : wInfty π = Matrix.of fun i _ ↦ π i := rfl

/-- Entrywise evaluation of `wInfty`. -/
@[simp, grind =]
theorem wInfty_apply (π : Fin n → ℝ) (i j : Fin n) : wInfty π i j = π i := rfl

/-- Product $W^\infty W = W^\infty$ when $W$ is column-stochastic. -/
theorem wInfty_mul_of_colStochastic {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (π : Fin n → ℝ) :
    wInfty π * W = wInfty π := by
  ext i j
  simp only [Matrix.mul_apply, wInfty_apply, ← Finset.mul_sum,
    Matrix.sum_col_of_mem_colStochastic hW j, mul_one]

/-- Product $W W^\infty = W^\infty$ when $W \pi = \pi$. -/
theorem mul_wInfty_of_mulVec_eq {W : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}
    (hπ : W *ᵥ π = π) :
    W * wInfty π = wInfty π := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, wInfty_apply] using congrFun hπ i

/-- Idempotency $(W^\infty)^2 = W^\infty$ when $\sum_j \pi_j = 1$. -/
theorem wInfty_mul_wInfty {π : Fin n → ℝ} (hsum : ∑ j : Fin n, π j = 1) :
    wInfty π * wInfty π = wInfty π := by
  ext i j
  simp only [Matrix.mul_apply, wInfty_apply, ← Finset.mul_sum, hsum, mul_one]

end MixingMatrix

section ScalarWeightedNorm

variable {n : ℕ}

/-- The weighted $\pi$-norm $\|v\|_\pi = \bigl(\sum_{j=1}^n \frac{1}{\pi_j} |v_j|^2\bigr)^{1/2}$
on $\mathbb{R}^n$. -/
noncomputable def piNorm (π : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin n, (1 / π j) * (v j) ^ 2)

/-- Definitional unfolding of `piNorm`. -/
theorem piNorm_def (π : Fin n → ℝ) (v : Fin n → ℝ) :
    piNorm π v = Real.sqrt (∑ j : Fin n, (1 / π j) * (v j) ^ 2) := rfl

/-- Bridge expressing `piNorm π v` in terms of `Matrix.weightedNorm` with diagonal weight matrix
`diag (π⁻¹)`. -/
theorem piNorm_eq_weightedNorm (π v : Fin n → ℝ) :
    piNorm π v =
      Matrix.weightedNorm (Matrix.diagonal fun j ↦ (π j)⁻¹) (WithLp.toLp 2 v) := by
  rw [piNorm_def, Matrix.weightedNorm_def]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, one_div]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `piNorm`. -/
@[simp]
theorem piNorm_nonneg (π : Fin n → ℝ) (v : Fin n → ℝ) : 0 ≤ piNorm π v :=
  Real.sqrt_nonneg _

/-- Squared weighted $\pi$-norm when all weights are positive. -/
theorem piNorm_sq {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j) (v : Fin n → ℝ) :
    (piNorm π v) ^ 2 = ∑ j : Fin n, (1 / π j) * (v j) ^ 2 := by
  rw [piNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _)

/-- Zero vector has zero weighted $\pi$-norm. -/
@[simp, grind =]
theorem piNorm_zero (π : Fin n → ℝ) : piNorm π 0 = 0 := by
  simp [piNorm_def]

/-- Homogeneity of `piNorm` under scalar multiplication. -/
theorem piNorm_smul (π : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) :
    piNorm π (c • v) = |c| * piNorm π v := by
  rw [piNorm_def, piNorm_def]
  have hsum : ∑ j : Fin n, (1 / π j) * ((c • v) j) ^ 2 =
      c ^ 2 * ∑ j : Fin n, (1 / π j) * (v j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `piNorm`. -/
@[simp, grind =]
theorem piNorm_neg (π : Fin n → ℝ) (v : Fin n → ℝ) : piNorm π (-v) = piNorm π v := by
  simp [piNorm_def]

/-- Definiteness of `piNorm`: `piNorm π v = 0 ↔ v = 0` when `∀ j, 0 < π j`. -/
theorem piNorm_eq_zero_iff {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j) {v : Fin n → ℝ} :
    piNorm π v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ j : Fin n, (1 / π j) * (v j) ^ 2 = 0 := by
      rw [← piNorm_sq hπ, h, zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _)] at hsq
    ext j
    have hj := hsq j (Finset.mem_univ j)
    have hpos : 0 < 1 / π j := div_pos zero_lt_one (hπ j)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hpos.ne')
  · rintro rfl
    exact piNorm_zero π

/-- Continuity of `piNorm π` on `Fin n → ℝ`. -/
theorem continuous_piNorm (π : Fin n → ℝ) : Continuous (piNorm π) := by
  rw [show piNorm π = fun v ↦ Real.sqrt (∑ j : Fin n, (1 / π j) * (v j) ^ 2) by
    ext v; exact piNorm_def π v]
  fun_prop

/-- Weighted inner product on `Fin n → ℝ` inducing `piNorm`. -/
noncomputable def piInner (π : Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (1 / π j) * (u j * v j)

/-- Definitional unfolding of `piInner`. -/
theorem piInner_def (π : Fin n → ℝ) (u v : Fin n → ℝ) :
    piInner π u v = ∑ j : Fin n, (1 / π j) * (u j * v j) := rfl

/-- Cauchy–Schwarz inequality for `piInner` and `piNorm`. -/
theorem abs_piInner_le {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j) (u v : Fin n → ℝ) :
    |piInner π u v| ≤ piNorm π u * piNorm π v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun j : Fin n ↦ Real.sqrt (1 / π j) * |u j|)
    (g := fun j : Fin n ↦ Real.sqrt (1 / π j) * |v j|)
  have h1 : |piInner π u v| ≤ ∑ j : Fin n,
      (Real.sqrt (1 / π j) * |u j|) * (Real.sqrt (1 / π j) * |v j|) := by
    calc |piInner π u v|
        ≤ ∑ j : Fin n, |(1 / π j) * (u j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, (Real.sqrt (1 / π j) * |u j|) * (Real.sqrt (1 / π j) * |v j|) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpos : 0 ≤ 1 / π j := div_nonneg zero_le_one (hπ j).le
          rw [abs_mul, abs_mul, abs_of_nonneg hpos]
          calc (1 / π j) * (|u j| * |v j|)
              = (Real.sqrt (1 / π j) * Real.sqrt (1 / π j)) * (|u j| * |v j|) := by
                rw [Real.mul_self_sqrt hpos]
            _ = (Real.sqrt (1 / π j) * |u j|) * (Real.sqrt (1 / π j) * |v j|) := by ring
  have hsqL : (∑ j : Fin n, (Real.sqrt (1 / π j) * |u j|) ^ 2) = (piNorm π u) ^ 2 := by
    rw [piNorm_sq hπ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (hπ j).le), sq_abs]
  have hsqR : (∑ j : Fin n, (Real.sqrt (1 / π j) * |v j|) ^ 2) = (piNorm π v) ^ 2 := by
    rw [piNorm_sq hπ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (hπ j).le), sq_abs]
  rw [hsqL, hsqR] at hcs
  have hnn : 0 ≤ piNorm π u * piNorm π v := mul_nonneg (piNorm_nonneg _ _) (piNorm_nonneg _ _)
  have hsq_le : |piInner π u v| ^ 2 ≤ (piNorm π u * piNorm π v) ^ 2 := by
    calc |piInner π u v| ^ 2
        ≤ (∑ j : Fin n, (Real.sqrt (1 / π j) * |u j|) * (Real.sqrt (1 / π j) * |v j|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (piNorm π u) ^ 2 * (piNorm π v) ^ 2 := hcs
      _ = (piNorm π u * piNorm π v) ^ 2 := by ring
  exact (sq_le_sq₀ (abs_nonneg _) hnn).mp hsq_le

/-- Triangle inequality for `piNorm`. -/
theorem piNorm_add_le {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j) (u v : Fin n → ℝ) :
    piNorm π (u + v) ≤ piNorm π u + piNorm π v := by
  have hnn : 0 ≤ piNorm π u + piNorm π v := add_nonneg (piNorm_nonneg _ _) (piNorm_nonneg _ _)
  rw [← sq_le_sq₀ (piNorm_nonneg _ _) hnn, piNorm_sq hπ]
  have hexp : ∑ j : Fin n, (1 / π j) * (u j + v j) ^ 2 =
      (piNorm π u) ^ 2 + 2 * piInner π u v + (piNorm π v) ^ 2 := by
    rw [piNorm_sq hπ, piNorm_sq hπ, piInner_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := le_trans (le_abs_self _) (abs_piInner_le hπ u v)
  simp only [Pi.add_apply]
  rw [hexp]
  nlinarith

end ScalarWeightedNorm

section VectorWeightedNormAndMixing

variable {n d : ℕ}

/-- The weighted $(\pi \otimes \mathbf{1}_d)$-norm on product vectors
`Fin n → EuclideanSpace ℝ (Fin d)`:
$\|w\|_{\pi \otimes \mathbf{1}_d} = \bigl(\sum_{j=1}^n \frac{1}{\pi_j} \|w_j\|^2\bigr)^{1/2}$. -/
noncomputable def piVecNorm (π : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2)

/-- Definitional unfolding of `piVecNorm`. -/
theorem piVecNorm_def (π : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π w = Real.sqrt (∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2) := rfl

/-- Nonnegativity of `piVecNorm`. -/
@[simp]
theorem piVecNorm_nonneg (π : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ piVecNorm π w :=
  Real.sqrt_nonneg _

/-- Squared weighted $(\pi \otimes \mathbf{1}_d)$-norm when all weights are positive. -/
theorem piVecNorm_sq {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    (piVecNorm π w) ^ 2 = ∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2 := by
  rw [piVecNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _)

/-- Zero vector has zero weighted $(\pi \otimes \mathbf{1}_d)$-norm. -/
@[simp, grind =]
theorem piVecNorm_zero (π : Fin n → ℝ) :
    piVecNorm π (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [piVecNorm_def]

/-- Scalar homogeneity of `piVecNorm`. -/
theorem piVecNorm_smul (π : Fin n → ℝ) (c : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (c • w) = |c| * piVecNorm π w := by
  rw [piVecNorm_def, piVecNorm_def]
  have hsum : ∑ j : Fin n, (1 / π j) * ‖(c • w) j‖ ^ 2 =
      c ^ 2 * ∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `piVecNorm`. -/
@[simp, grind =]
theorem piVecNorm_neg (π : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (-w) = piVecNorm π w := by
  simp [piVecNorm_def]

/-- Definiteness of `piVecNorm`: `piVecNorm π w = 0 ↔ w = 0` when `∀ j, 0 < π j`. -/
theorem piVecNorm_eq_zero_iff {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j)
    {w : Fin n → EuclideanSpace ℝ (Fin d)} :
    piVecNorm π w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hsq : ∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2 = 0 := by
      rw [← piVecNorm_sq hπ, h, zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _)] at hsq
    ext j k
    have hj := hsq j (Finset.mem_univ j)
    have hpos : 0 < 1 / π j := div_pos zero_lt_one (hπ j)
    have hw0 : w j = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hpos.ne'))
    simp [hw0]
  · rintro rfl
    exact piVecNorm_zero π

/-- Triangle inequality for `piVecNorm`. -/
theorem piVecNorm_add_le {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j)
    (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (u + v) ≤ piVecNorm π u + piVecNorm π v := by
  have hstep : piVecNorm π (u + v) ≤ piNorm π (fun j ↦ ‖u j‖ + ‖v j‖) := by
    rw [piVecNorm_def, piNorm_def]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (hπ j).le)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u j) (v j)) 2
  have htri : piNorm π (fun j ↦ ‖u j‖ + ‖v j‖) ≤
      piNorm π (fun j ↦ ‖u j‖) + piNorm π (fun j ↦ ‖v j‖) :=
    piNorm_add_le hπ (fun j ↦ ‖u j‖) (fun j ↦ ‖v j‖)
  exact hstep.trans htri

/-- Reverse triangle inequality for `piVecNorm`. -/
theorem piVecNorm_sub_le_add {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j)
    (u v w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (u - w) ≤ piVecNorm π (u - v) + piVecNorm π (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by abel
  rw [heq]
  exact piVecNorm_add_le hπ (u - v) (v - w)

/-- Symmetry of distance in `piVecNorm`. -/
theorem piVecNorm_sub_comm (π : Fin n → ℝ) (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (u - v) = piVecNorm π (v - u) := by
  rw [← piVecNorm_neg, neg_sub]

/-- Relation between `piVecNorm` and the coordinatewise `piNorm` of the block norms. -/
theorem piVecNorm_eq_piNorm_norm (π : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π w = piNorm π (fun j ↦ ‖w j‖) := rfl

/-- Continuity of `piVecNorm π` on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_piVecNorm (π : Fin n → ℝ) : Continuous (piVecNorm (d := d) π) := by
  rw [show piVecNorm (d := d) π = fun w ↦ Real.sqrt (∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2) by
    ext w; exact piVecNorm_def π w]
  fun_prop

/-- Kronecker action $(A \otimes I_d) w$ of a matrix $A \in \mathbb{R}^{n \times n}$ on
$w \in (\mathbb{R}^d)^n$, backed by `Matrix.kronIdMap`. -/
noncomputable def mixOp (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  (Matrix.kronIdMap A (WithLp.toLp 2 w)).ofLp

/-- Definitional unfolding of `mixOp`. -/
theorem mixOp_def (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp A w = (Matrix.kronIdMap A (WithLp.toLp 2 w)).ofLp := rfl

/-- Coordinatewise evaluation of `mixOp`. -/
@[simp, grind =]
theorem mixOp_apply (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    mixOp A w i = ∑ j : Fin n, A i j • w j := rfl

/-- Additivity of `mixOp` in the vector argument. -/
theorem mixOp_add (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp A (u + v) = mixOp A u + mixOp A v := by
  ext i k
  simp [mixOp_apply, smul_add, Finset.sum_add_distrib]

/-- Subtractivity of `mixOp` in the vector argument. -/
theorem mixOp_sub (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp A (u - v) = mixOp A u - mixOp A v := by
  ext i k
  simp [mixOp_apply, smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `mixOp` in the vector argument. -/
theorem mixOp_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp A (c • w) = c • mixOp A w := by
  refine funext fun i ↦ ?_
  simp only [mixOp_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm]

/-- Matrix-multiplication associativity for `mixOp` via `Matrix.kronIdMap_mul`. -/
theorem mixOp_mul (A B : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp (A * B) w = mixOp A (mixOp B w) := by
  simpa [mixOp_def] using
    congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe (Matrix.kronIdMap_mul
      (E := EuclideanSpace ℝ (Fin d)) A B)) (WithLp.toLp 2 w))

/-- Identity matrix acts as identity under `mixOp`. -/
@[simp, grind =]
theorem mixOp_one (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp (1 : Matrix (Fin n) (Fin n) ℝ) w = w := by
  ext i k
  simp [mixOp_apply, Matrix.one_apply]

/-- Subtraction of matrices in `mixOp`. -/
theorem mixOp_sub_matrix (A B : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp (A - B) w = mixOp A w - mixOp B w := by
  ext i k
  simp [mixOp_apply, sub_smul, Finset.sum_sub_distrib]

/-- Kronecker product $v \otimes x \in (\mathbb{R}^d)^n$ of a scalar vector $v \in \mathbb{R}^n$
with a single vector $x \in \mathbb{R}^d$. -/
def kronVec (v : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ v i • x

/-- Definitional unfolding of `kronVec`. -/
theorem kronVec_def (v : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kronVec v x = fun i ↦ v i • x := rfl

/-- Coordinatewise evaluation of `kronVec`. -/
@[simp, grind =]
theorem kronVec_apply (v : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    kronVec v x i = v i • x := rfl

/-- Block average $\bar{w} = \frac{1}{n} \sum_{k=1}^n w_k \in \mathbb{R}^d$. -/
noncomputable def blockAvg (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ k : Fin n, w k

/-- Definitional unfolding of `blockAvg`. -/
theorem blockAvg_def (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    blockAvg w = ((n : ℝ)⁻¹) • ∑ k : Fin n, w k := rfl

/-- Kronecker limit-matrix identity $(W^\infty \otimes I_d) w = (n \pi) \otimes \bar{w}$. -/
theorem mixOp_wInfty_eq_kronVec (hn : 0 < n) (π : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    mixOp (wInfty π) w = kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w) := by
  ext i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mixOp_apply, wInfty_apply, kronVec_apply, blockAvg_def, ← Finset.smul_sum, smul_smul]
  have hmul : π i = ((n : ℝ) * π i) * (n : ℝ)⁻¹ := by field_simp
  rw [← hmul]

/-- Induced operator norm $|||A|||_\pi = \sup_{v \neq 0} \|A v\|_\pi / \|v\|_\pi$ (with `0` when
`n = 0`). -/
noncomputable def piOpNorm (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ r = piNorm π (A *ᵥ v) / piNorm π v}

/-- Definitional unfolding of `piOpNorm`. -/
theorem piOpNorm_def (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    piOpNorm π A = sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ r = piNorm π (A *ᵥ v) / piNorm π v} :=
  rfl

/-- Induced operator norm $|||A \otimes I_d|||_{\pi \otimes \mathbf{1}_d}
= \sup_{w \neq 0} \|(A \otimes I_d) w\|_{\pi \otimes \mathbf{1}_d}
/ \|w\|_{\pi \otimes \mathbf{1}_d}$. -/
noncomputable def piVecOpNorm (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w : Fin n → EuclideanSpace ℝ (Fin d),
    w ≠ 0 ∧ r = piVecNorm π (mixOp A w) / piVecNorm π w}

/-- Definitional unfolding of `piVecOpNorm`. -/
theorem piVecOpNorm_def (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    piVecOpNorm (d := d) π A =
      sSup {r : ℝ | ∃ w : Fin n → EuclideanSpace ℝ (Fin d),
        w ≠ 0 ∧ r = piVecNorm π (mixOp A w) / piVecNorm π w} := rfl

end VectorWeightedNormAndMixing

end Papers.arxiv_2407_13564
