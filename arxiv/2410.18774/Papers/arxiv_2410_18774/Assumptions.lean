module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2410_18774.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Standing Optimization, Network Spectral, and Stochastic Variance Assumptions

This module formalizes the standing smoothness, expected-Laplacian spectral-gap, Moore–Penrose
pseudoinverse, stochastic gradient and random-topology variance, and
mean-square sample-smoothness assumptions for decentralized stochastic optimization over random
time-varying networks on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean axioms.

## Main declarations

- `IsSmoothLowerBounded`, `IsSmoothLowerBounded.hasLipschitzGrad_globalObj`,
  `IsSmoothLowerBounded.le_globalObj`, `IsSmoothLowerBounded.norm_stackedGrad_sub_oneTensor_sq_le`,
  `IsSmoothLowerBounded.norm_netAvg_stackedGrad_sub_globalGrad_sq_le`,
  `IsSmoothLowerBounded.norm_sum_gradf_sq_le`.
- `HasSpectralGap`, `lapPinv`, consensus absorption and operator-norm bounds, expected-gossip
  contraction bounds (`weightedNormSq_one_sub_smul_lap_le`,
  `weightedNormSq_one_sub_smul_lap_le_sq`, `weightedNormSq_one_sub_smul_lap_mul_lap_le`), and
  Moore–Penrose identities/Loewner bounds (`lapPinv_mul_lap`, `lap_mul_lapPinv`,
  `inv_rho_max_le_lapPinv`, `lapPinv_le_inv_rho_min`).
- `avgVar`, `HasBoundedGradVar`, `IsRandomMask`, `expectedMask`, `HasBoundedGraphVar`,
  `HasSampleSmoothness`, and product-measure linear-speedup variance bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Smoothness, Lower Boundedness, and Consensus-Gradient Inequalities -/

private theorem norm_netAvg_sq_le {n d : ℕ} (hn : 0 < n)
    (w : EuclideanSpace ℝ (Fin n × Fin d)) : ‖netAvg w‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖w‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have horth : inner ℝ ((consensusMat n d).toEuclideanLin w) (oneTensor n (netAvg w)) = 0 := by
    rw [real_inner_comm, inner_oneTensor_left, netAvg_toEuclideanLin_consensusMat, inner_zero_right,
      mul_zero]
  have hpyth : ‖w‖ ^ 2 = ‖(consensusMat n d).toEuclideanLin w‖ ^ 2 + (n : ℝ) * ‖netAvg w‖ ^ 2 := by
    conv_lhs => rw [show w = (consensusMat n d).toEuclideanLin w + oneTensor n (netAvg w) by
      rw [toEuclideanLin_consensusMat_of_pos hn, sub_add_cancel]]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_sq_oneTensor]
  have hmul : (n : ℝ) * ‖netAvg w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hpyth]; linarith [sq_nonneg ‖(consensusMat n d).toEuclideanLin w‖]
  calc ‖netAvg w‖ ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ‖netAvg w‖ ^ 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)

private theorem norm_add_sq_le_two_mul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

/-- Smoothness and uniform lower boundedness of the $n$ local agent objectives: each $f_i$ has
$L$-Lipschitz gradient `gradf i` on $\mathbb{R}^d$ and is bounded below by $f_\star$. -/
def IsSmoothLowerBounded {n d : ℕ} (L f_star : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) ∧
    ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)), f_star ≤ f i x

section SmoothLowerBounded

variable {n d : ℕ} {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Definitional unfolding of `IsSmoothLowerBounded`. -/
theorem isSmoothLowerBounded_def (L f_star : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsSmoothLowerBounded L f_star f gradf =
      ((∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) ∧
        ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)), f_star ≤ f i x) := rfl

/-- Characterization of `IsSmoothLowerBounded`. -/
@[simp, grind =] theorem isSmoothLowerBounded_iff :
    IsSmoothLowerBounded L f_star f gradf ↔
      (∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i)) ∧
        ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)), f_star ≤ f i x := Iff.rfl

/-- Nonnegativity `0 ≤ L` when `0 < n`. -/
theorem IsSmoothLowerBounded.nonneg_L (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n) :
    0 ≤ L := (h.1 ⟨0, hn⟩).nonneg

/-- For `0 < n`, `globalObj f` has `L`-Lipschitz gradient `globalGrad gradf`. -/
theorem IsSmoothLowerBounded.hasLipschitzGrad_globalObj
    (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradf) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨h.nonneg_L hn, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, f i w)
        (∑ i : Fin n, innerSL ℝ (gradf i z)) z :=
      HasFDerivAt.fun_sum fun i _ ↦ (h.1 i).hasFDerivAt z
    rw [funext (globalObj_def f)]
    exact (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv (by rw [globalGrad_def, map_smul, map_sum])
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hle : ‖∑ i : Fin n, (gradf i x - gradf i y)‖ ≤ (n : ℝ) * (L * ‖x - y‖) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (h.1 i).lipschitz x y).trans (by simp))
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradf i x - gradf i y)‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hn_pos.le)
      _ = L * ‖x - y‖ := by field_simp [hn_pos.ne']

/-- For `0 < n`, `f_star` uniformly lower-bounds `globalObj f`. -/
theorem IsSmoothLowerBounded.le_globalObj (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin d)) : f_star ≤ globalObj f z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [globalObj_def]
  have hsum : (n : ℝ) * f_star ≤ ∑ i : Fin n, f i z :=
    (by simp : (n : ℝ) * f_star = ∑ _i : Fin n, f_star).trans_le
      (Finset.sum_le_sum fun i _ ↦ h.2 i z)
  calc f_star = (n : ℝ)⁻¹ * ((n : ℝ) * f_star) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)

/-- Stacked gradient consensus deviation bound
$\|\nabla \mathbf{f}(\mathbf{x}) - \nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}})\|^2 \le
L^2 \|\mathbf{x}\|_{\mathbf{K}}^2$. -/
theorem IsSmoothLowerBounded.norm_stackedGrad_sub_oneTensor_sq_le
    (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖stackedGrad gradf x - stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ≤
      L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  rw [norm_sq_eq_sum_agentBlock, weightedNormSq_consensusMat_eq_sum hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [agentBlock_sub, agentBlock_stackedGrad, agentBlock_stackedGrad, agentBlock_oneTensor]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((h.1 i).lipschitz (agentBlock x i) (netAvg x))
    2).trans_eq (mul_pow L _ 2)

/-- Network-average gradient deviation bound
$\|\overline{\nabla \mathbf{f}(\mathbf{x})} - \nabla F(\bar{\mathbf{x}})\|^2 \le
\frac{L^2}{n} \|\mathbf{x}\|_{\mathbf{K}}^2$. -/
theorem IsSmoothLowerBounded.norm_netAvg_stackedGrad_sub_globalGrad_sq_le
    (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖netAvg (stackedGrad gradf x) - globalGrad gradf (netAvg x)‖ ^ 2 ≤
      (L ^ 2 / (n : ℝ)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  rw [show netAvg (stackedGrad gradf x) - globalGrad gradf (netAvg x) =
    netAvg (stackedGrad gradf x - stackedGrad gradf (oneTensor n (netAvg x))) by
    rw [netAvg_sub, netAvg_stackedGrad_oneTensor]]
  exact (norm_netAvg_sq_le hn _).trans
    ((mul_le_mul_of_nonneg_left (h.norm_stackedGrad_sub_oneTensor_sq_le hn x)
      (by positivity)).trans_eq (by ring))

/-- Squared norm bound on the sum of local gradients across agents:
$\|\sum_{i=1}^n \nabla f_i(\mathbf{x}_i)\|^2 \le 2 n L^2 \|\mathbf{x}\|_{\mathbf{K}}^2 +
2 n^2 \|\nabla F(\bar{\mathbf{x}})\|^2$. -/
theorem IsSmoothLowerBounded.norm_sum_gradf_sq_le
    (h : IsSmoothLowerBounded L f_star f gradf) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖∑ i : Fin n, gradf i (agentBlock x i)‖ ^ 2 ≤
      2 * (n : ℝ) * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
        2 * (n : ℝ) ^ 2 * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, gradf i (agentBlock x i) = (n : ℝ) • netAvg (stackedGrad gradf x) := by
    rw [netAvg_stackedGrad, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  rw [hsum, norm_smul, Real.norm_of_nonneg hn_pos.le, mul_pow]
  have htwo : ‖netAvg (stackedGrad gradf x)‖ ^ 2 ≤
      2 * ‖netAvg (stackedGrad gradf x) - globalGrad gradf (netAvg x)‖ ^ 2 +
        2 * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
    conv_lhs => rw [show netAvg (stackedGrad gradf x) =
      (netAvg (stackedGrad gradf x) - globalGrad gradf (netAvg x)) + globalGrad gradf (netAvg x)
      from (sub_add_cancel _ _).symm]
    exact norm_add_sq_le_two_mul _ _
  have hdiff := h.norm_netAvg_stackedGrad_sub_globalGrad_sq_le hn x
  calc (n : ℝ) ^ 2 * ‖netAvg (stackedGrad gradf x)‖ ^ 2
      ≤ (n : ℝ) ^ 2 *
          (2 * ((L ^ 2 / (n : ℝ)) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) +
            2 * ‖globalGrad gradf (netAvg x)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 2 * (n : ℝ) * L ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
          2 * (n : ℝ) ^ 2 * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by field_simp [hn_pos.ne']

end SmoothLowerBounded

/-! ### 2. Expected Laplacian Spectral Gap, Contractions, and Moore–Penrose Pseudoinverse -/

/-- Spectral sandwich condition on the expected network Laplacian $\mathbf{A}^\top \mathbf{R}
\mathbf{A}$ and unweighted Gram Laplacian $\mathbf{A}^\top \mathbf{A}$ relative to
`consensusMat n d`. -/
def HasSpectralGap {E : Type*} [Fintype E] {n d : ℕ}
    (ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ) : Prop :=
  0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ 0 < bar_ρ_min ∧ bar_ρ_min ≤ bar_ρ_max ∧
    ρ_min • consensusMat n d ≤ Aᵀ * R * A ∧
    Aᵀ * R * A ≤ ρ_max • consensusMat n d ∧
    bar_ρ_min • consensusMat n d ≤ Aᵀ * A ∧
    Aᵀ * A ≤ bar_ρ_max • consensusMat n d

/-- Moore–Penrose pseudoinverse $\mathbf{Q} := (\mathbf{A}^\top \mathbf{R} \mathbf{A})^\dagger$ of
the expected network Laplacian. -/
def lapPinv {E : Type*} [Fintype E] {n d : ℕ}
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (Aᵀ * R * A).pinv

/-- Definitional unfolding of `lapPinv`. -/
theorem lapPinv_def {E : Type*} [Fintype E] {n d : ℕ}
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ) : lapPinv A R = (Aᵀ * R * A).pinv := rfl

section SpectralGapAndPinv

variable {E : Type*} [Fintype E] {n d : ℕ} {ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ}
  {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}

/-- Definitional unfolding of `HasSpectralGap`. -/
theorem hasSpectralGap_def (ρ_min ρ_max bar_ρ_min bar_ρ_max : ℝ)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (R : Matrix (E × Fin d) (E × Fin d) ℝ) :
    HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R =
      (0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ 0 < bar_ρ_min ∧ bar_ρ_min ≤ bar_ρ_max ∧
        ρ_min • consensusMat n d ≤ Aᵀ * R * A ∧
        Aᵀ * R * A ≤ ρ_max • consensusMat n d ∧
        bar_ρ_min • consensusMat n d ≤ Aᵀ * A ∧
        Aᵀ * A ≤ bar_ρ_max • consensusMat n d) := rfl

/-- Characterization of `HasSpectralGap`. -/
@[simp, grind =] theorem hasSpectralGap_iff :
    HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R ↔
      0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ 0 < bar_ρ_min ∧ bar_ρ_min ≤ bar_ρ_max ∧
        ρ_min • consensusMat n d ≤ Aᵀ * R * A ∧
        Aᵀ * R * A ≤ ρ_max • consensusMat n d ∧
        bar_ρ_min • consensusMat n d ≤ Aᵀ * A ∧
        Aᵀ * A ≤ bar_ρ_max • consensusMat n d := Iff.rfl

/-- Strict positivity `0 < ρ_max` under `HasSpectralGap`. -/
theorem HasSpectralGap.rho_max_pos (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    0 < ρ_max := h.1.trans_le h.2.1

/-- Strict positivity `0 < bar_ρ_max` under `HasSpectralGap`. -/
theorem HasSpectralGap.bar_rho_max_pos (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    0 < bar_ρ_max := h.2.2.1.trans_le h.2.2.2.1

/-- Symmetry of `Aᵀ * R * A` implied by `HasSpectralGap`. -/
theorem HasSpectralGap.isSymm_lap (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (Aᵀ * R * A).IsSymm := by
  have h1 : (Aᵀ * R * A - ρ_min • consensusMat n d).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.le_iff.mp h.2.2.2.2.1).isHermitian
  simpa only [sub_add_cancel] using h1.add ((isSymm_consensusMat n d).smul ρ_min)

/-- Hermitianness of `Aᵀ * R * A` under `HasSpectralGap`. -/
theorem HasSpectralGap.isHermitian_lap (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (Aᵀ * R * A).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h.isSymm_lap

/-- Positive semidefiniteness of `Aᵀ * R * A` under `HasSpectralGap`. -/
theorem HasSpectralGap.posSemidef_lap (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (Aᵀ * R * A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.nonneg_iff_posSemidef.mpr
      ((posSemidef_consensusMat n d).smul h.1.le)).trans h.2.2.2.2.1)

/-- Every consensus vector `oneTensor n z` lies in the kernel of `A`. -/
theorem HasSpectralGap.map_oneTensor_eq_zero
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (z : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (oneTensor n z) = 0 := by
  have hle : ‖A.toEuclideanLin (oneTensor n z)‖ ^ 2 ≤ 0 :=
    calc ‖A.toEuclideanLin (oneTensor n z)‖ ^ 2
        = (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).weightedNormSq (oneTensor n z) :=
          (matWeightedNormSq_transpose_mul A _).symm
      _ ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (bar_ρ_max • consensusMat n d)).weightedNormSq (oneTensor n z) :=
          matWeightedNormSq_le_of_le h.2.2.2.2.2.2.2 _
      _ = bar_ρ_max * ‖(consensusMat n d).toEuclideanLin (oneTensor n z)‖ ^ 2 := by
          rw [matWeightedNormSq_smul_mat, norm_sq_toEuclideanLin_consensusMat]
      _ = 0 := by simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

private theorem eq_of_forall_toEuclideanLin_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {M N : Matrix ι κ ℝ}
    (h : ∀ x : EuclideanSpace ℝ κ, M.toEuclideanLin x = N.toEuclideanLin x) : M = N := by
  classical
  ext i j
  simpa [Matrix.toLpLin_apply] using
    congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (h (EuclideanSpace.single j 1))

/-- Right absorption `A * consensusMat n d = A` under `HasSpectralGap`. -/
theorem HasSpectralGap.mul_consensusMat
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) : A * consensusMat n d = A := by
  refine eq_of_forall_toEuclideanLin_eq fun x ↦ ?_
  by_cases hn : n = 0
  · subst hn; have hx : x = 0 := by ext ⟨i, _⟩; exact Fin.elim0 i
    rw [hx, map_zero, map_zero]
  · rw [toEuclideanLin_mul, toEuclideanLin_consensusMat_of_pos (Nat.pos_of_ne_zero hn), map_sub,
      h.map_oneTensor_eq_zero, sub_zero]

/-- Left absorption `consensusMat n d * Aᵀ = Aᵀ` under `HasSpectralGap`. -/
theorem HasSpectralGap.consensusMat_mul_transpose
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) : consensusMat n d * Aᵀ = Aᵀ := by
  have hT := congrArg Matrix.transpose h.mul_consensusMat
  rwa [Matrix.transpose_mul, (isSymm_consensusMat n d).eq] at hT

/-- Every dual image `Aᵀ.toEuclideanLin y` has zero network average. -/
theorem HasSpectralGap.netAvg_toEuclideanLin_transpose [DecidableEq E]
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (y : EuclideanSpace ℝ (E × Fin d)) : netAvg (Aᵀ.toEuclideanLin y) = 0 := by
  rw [← h.consensusMat_mul_transpose, toEuclideanLin_mul, netAvg_toEuclideanLin_consensusMat]

/-- Right consensus invariance `(Aᵀ * R * A) * consensusMat n d = Aᵀ * R * A`. -/
theorem HasSpectralGap.lap_mul_consensusMat
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (Aᵀ * R * A) * consensusMat n d = Aᵀ * R * A := by rw [Matrix.mul_assoc, h.mul_consensusMat]

/-- Left consensus invariance `consensusMat n d * (Aᵀ * R * A) = Aᵀ * R * A`. -/
theorem HasSpectralGap.consensusMat_mul_lap
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    consensusMat n d * (Aᵀ * R * A) = Aᵀ * R * A := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (consensusMat n d), h.consensusMat_mul_transpose]

/-- Consensus-norm bound
`‖A.toEuclideanLin x‖ ^ 2 ≤ bar_ρ_max * weightedNormSq_K x`. -/
theorem HasSpectralGap.norm_toEuclideanLin_sq_le
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤
      bar_ρ_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  rw [← matWeightedNormSq_transpose_mul, ← matWeightedNormSq_smul_mat]
  exact matWeightedNormSq_le_of_le h.2.2.2.2.2.2.2 x

/-- Operator-norm bound `‖Aᵀ.toEuclideanLin y‖ ^ 2 ≤ bar_ρ_max * ‖y‖ ^ 2`
via Cauchy–Schwarz duality. -/
theorem HasSpectralGap.norm_toEuclideanLin_transpose_sq_le [DecidableEq E]
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (y : EuclideanSpace ℝ (E × Fin d)) : ‖Aᵀ.toEuclideanLin y‖ ^ 2 ≤ bar_ρ_max * ‖y‖ ^ 2 := by
  set w := Aᵀ.toEuclideanLin y
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0, zero_pow two_ne_zero]; exact mul_nonneg h.bar_rho_max_pos.le (sq_nonneg _)
  · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero hw0
    have hcs : ‖w‖ ^ 2 ≤ ‖A.toEuclideanLin w‖ * ‖y‖ := by
      rw [← real_inner_self_eq_norm_sq w, inner_toEuclideanLin_right]; exact real_inner_le_norm _ _
    have hAw : ‖A.toEuclideanLin w‖ ^ 2 ≤ bar_ρ_max * ‖w‖ ^ 2 :=
      (h.norm_toEuclideanLin_sq_le w).trans
        (mul_le_mul_of_nonneg_left (weightedNormSq_consensusMat_le_norm_sq n d w)
          h.bar_rho_max_pos.le)
    have hsq : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (bar_ρ_max * ‖y‖ ^ 2) * (‖w‖ ^ 2) :=
      calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖A.toEuclideanLin w‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
        _ = ‖A.toEuclideanLin w‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (bar_ρ_max * ‖w‖ ^ 2) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hAw (sq_nonneg _)
        _ = (bar_ρ_max * ‖y‖ ^ 2) * (‖w‖ ^ 2) := by ring
    exact le_of_mul_le_mul_right hsq hw_pos

/-- Random-incidence operator bound
`‖(Aᵀ * randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 ≤ bar_ρ_max ^ 2 * ‖x‖_K ^ 2`. -/
theorem HasSpectralGap.norm_toEuclideanLin_transpose_randIncidence_sq_le [DecidableEq E]
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    {ξ_a : E × Fin d → ℝ} (hbin : IsBinaryMask ξ_a) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖(Aᵀ * randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 ≤
      bar_ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  calc ‖(Aᵀ * randIncidence A ξ_a).toEuclideanLin x‖ ^ 2
      = ‖Aᵀ.toEuclideanLin ((randIncidence A ξ_a).toEuclideanLin x)‖ ^ 2 := by
          rw [toEuclideanLin_mul]
    _ ≤ bar_ρ_max * ‖(randIncidence A ξ_a).toEuclideanLin x‖ ^ 2 :=
        h.norm_toEuclideanLin_transpose_sq_le _
    _ = bar_ρ_max * ‖(maskDiag ξ_a).toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 := by
        rw [randIncidence_def, toEuclideanLin_mul]
    _ ≤ bar_ρ_max * ‖A.toEuclideanLin x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hbin.norm_toEuclideanLin_maskDiag_sq_le _) h.bar_rho_max_pos.le
    _ ≤ bar_ρ_max * (bar_ρ_max *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) :=
        mul_le_mul_of_nonneg_left (h.norm_toEuclideanLin_sq_le x) h.bar_rho_max_pos.le
    _ = bar_ρ_max ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by ring

private theorem HasSpectralGap.toEuclideanLin_eigenvectorBasis_lap
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (i : Fin n × Fin d) :
    (Aᵀ * R * A).toEuclideanLin (h.isHermitian_lap.eigenvectorBasis i) =
      h.isHermitian_lap.eigenvalues i • h.isHermitian_lap.eigenvectorBasis i := by
  ext p; exact congr_fun (h.isHermitian_lap.mulVec_eigenvectorBasis i) p

private theorem HasSpectralGap.lap_eigenvalue_dichotomy
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (i : Fin n × Fin d) :
    let hH := h.isHermitian_lap
    let q := hH.eigenvectorBasis
    let μ := hH.eigenvalues
    (μ i = 0 ∧ (consensusMat n d).toEuclideanLin (q i) = 0) ∨
      (μ i ≠ 0 ∧ ρ_min ≤ μ i ∧ μ i ≤ ρ_max ∧ (consensusMat n d).toEuclideanLin (q i) = q i) := by
  intro hH q μ
  have hnorm1 : ‖q i‖ ^ 2 = 1 := by rw [q.orthonormal.1 i, one_pow]
  have hquad_L : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).weightedNormSq (q i) = μ i := by
    rw [matWeightedNormSq_eq_inner, h.toEuclideanLin_eigenvectorBasis_lap i, inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm1, mul_one]
  by_cases hμ0 : μ i = 0
  · refine Or.inl ⟨hμ0, ?_⟩
    have hlow := matWeightedNormSq_le_of_le h.2.2.2.2.1 (q i)
    rw [matWeightedNormSq_smul_mat, ← norm_sq_toEuclideanLin_consensusMat, hquad_L, hμ0] at hlow
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlow h.1) (sq_nonneg _)))
  · have hKqi : (consensusMat n d).toEuclideanLin (q i) = q i :=
      calc (consensusMat n d).toEuclideanLin (q i)
          = (consensusMat n d).toEuclideanLin ((μ i)⁻¹ • (μ i • q i)) := by
              rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
        _ = (μ i)⁻¹ • (consensusMat n d * (Aᵀ * R * A)).toEuclideanLin (q i) := by
              rw [map_smul, toEuclideanLin_mul, h.toEuclideanLin_eigenvectorBasis_lap i]
        _ = (μ i)⁻¹ • (μ i • q i) := by
              rw [h.consensusMat_mul_lap, h.toEuclideanLin_eigenvectorBasis_lap i]
        _ = q i := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    have hlow := matWeightedNormSq_le_of_le h.2.2.2.2.1 (q i)
    have hupp := matWeightedNormSq_le_of_le h.2.2.2.2.2.1 (q i)
    rw [matWeightedNormSq_smul_mat, ← norm_sq_toEuclideanLin_consensusMat, hKqi, hnorm1, mul_one,
      hquad_L] at hlow hupp
    exact Or.inr ⟨hμ0, hlow, hupp, hKqi⟩

private theorem repr_toEuclideanLin_of_diag_on_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {lam : ι → ℝ} (heig : ∀ i : ι, M.toEuclideanLin (q i) = lam i • q i)
    (x : EuclideanSpace ℝ ι) (i : ι) : q.repr (M.toEuclideanLin x) i = lam i * q.repr x i := by
  rw [q.repr_apply_apply, q.repr_apply_apply, inner_toEuclideanLin_right, hM.eq, heig i,
    real_inner_smul_left]

private theorem HasSpectralGap.spectral_lap_consensus_expansions
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    let hH := h.isHermitian_lap
    let q := hH.eigenvectorBasis
    let μ := hH.eigenvalues
    let ind : Fin n × Fin d → ℝ := fun i ↦ if μ i = 0 then 0 else 1
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x =
        ∑ i, ind i * (q.repr x i) ^ 2) ∧
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).weightedNormSq x =
        ∑ i, μ i * (q.repr x i) ^ 2) ∧
      (‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 = ∑ i, μ i ^ 2 * (q.repr x i) ^ 2) ∧
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
          ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) =
        ∑ i, ind i * (1 - γ * μ i) ^ 2 * (q.repr x i) ^ 2) ∧
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((1 - γ • (Aᵀ * R * A)) * (Aᵀ * R * A))).weightedNormSq x =
        ∑ i, (1 - γ * μ i) * μ i * (q.repr x i) ^ 2) := by
  intro hH q μ ind
  have heig_K : ∀ i, (consensusMat n d).toEuclideanLin (q i) = ind i • q i := fun i ↦ by
    rcases h.lap_eigenvalue_dichotomy i with ⟨h0, hK0⟩ | ⟨hne, _, _, hK1⟩
    · dsimp only [ind, μ, q, hH]; split_ifs with hz
      · exact hK0.trans (zero_smul ℝ _).symm
      · exact False.elim (hz h0)
    · dsimp only [ind, μ, q, hH]; split_ifs with hz
      · exact False.elim (hne hz)
      · exact hK1.trans (one_smul ℝ _).symm
  have hrepr_K := repr_toEuclideanLin_of_diag_on_basis q (isSymm_consensusMat n d) heig_K
  have hrepr_L :=
    repr_toEuclideanLin_of_diag_on_basis q h.isSymm_lap h.toEuclideanLin_eigenvectorBasis_lap
  have hind_sq : ∀ i, ind i ^ 2 = ind i := fun i ↦ by dsimp only [ind]; split_ifs <;> ring
  have h1sub :
      ∀ u i, q.repr ((1 - γ • (Aᵀ * R * A)).toEuclideanLin u) i = (1 - γ * μ i) * q.repr u i :=
    fun u i ↦ by
      rw [map_sub, show (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).toEuclideanLin =
          LinearMap.id from Matrix.toLpLin_one 2,
        map_smul, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrepr_L u i]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← norm_sq_toEuclideanLin_consensusMat, ← LinearIsometryEquiv.norm_map q.repr,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, hrepr_K x i, mul_pow, hind_sq i]
  · rw [matWeightedNormSq_eq_inner,
      ← q.repr.inner_map_map x ((Aᵀ * R * A).toEuclideanLin x), PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hrepr_L x i]; ring
  · rw [← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hrepr_L x i, mul_pow]
  · rw [← norm_sq_toEuclideanLin_consensusMat, ← LinearIsometryEquiv.norm_map q.repr,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hrepr_K _ i, h1sub x i]
    calc (ind i * ((1 - γ * μ i) * q.repr x i)) ^ 2
        = ind i ^ 2 * (1 - γ * μ i) ^ 2 * (q.repr x i) ^ 2 := by ring
      _ = ind i * (1 - γ * μ i) ^ 2 * (q.repr x i) ^ 2 := by rw [hind_sq i]
  · set y := ((1 - γ • (Aᵀ * R * A)) * (Aᵀ * R * A)).toEuclideanLin x
    rw [matWeightedNormSq_eq_inner, ← q.repr.inner_map_map x y, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [y]
    rw [toEuclideanLin_mul, RCLike.inner_apply, conj_trivial,
      h1sub ((Aᵀ * R * A).toEuclideanLin x) i, hrepr_L x i]
    ring

/-- Spectral self-bounding inequality
`‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 ≤ ρ_max * ‖x‖_{Aᵀ R A} ^ 2`. -/
theorem HasSpectralGap.norm_toEuclideanLin_lap_sq_le_mul_weightedNormSq
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 ≤
      ρ_max * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * R * A)).weightedNormSq x := by
  obtain ⟨_, hL, hL_norm, _, _⟩ := h.spectral_lap_consensus_expansions 0 x
  rw [hL_norm, hL, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨_, hmin, hmax, _⟩
  · simp [h0]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.1.le.trans hmin]) (sq_nonneg _)

/-- Spectral operator-norm bound
`‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 ≤ ρ_max ^ 2 * ‖x‖_K ^ 2`. -/
theorem HasSpectralGap.norm_toEuclideanLin_lap_sq_le
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ‖(Aᵀ * R * A).toEuclideanLin x‖ ^ 2 ≤
      ρ_max ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  have h1 := h.norm_toEuclideanLin_lap_sq_le_mul_weightedNormSq x
  have h2 := matWeightedNormSq_le_of_le h.2.2.2.2.2.1 x
  rw [matWeightedNormSq_smul_mat] at h2; nlinarith [h.rho_max_pos]

/-- Expected-gossip consensus contraction for `0 ≤ γ ≤ ρ_min / ρ_max ^ 2`:
`‖(I - γ Aᵀ R A) x‖_K ^ 2 ≤ (1 - γ ρ_min) ‖x‖_K ^ 2`. -/
theorem HasSpectralGap.weightedNormSq_one_sub_smul_lap_le
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ_min / ρ_max ^ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) ≤
      (1 - γ * ρ_min) * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  obtain ⟨hK, _, _, hK_step, _⟩ := h.spectral_lap_consensus_expansions γ x
  rw [hK_step, hK, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨hne, hmin, hmax, _⟩
  · simp [h0]
  · simp only [hne, ↓reduceIte, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hμ_sq := pow_le_pow_left₀ (h.1.le.trans hmin) hmax 2
    have hγ_max := (le_div_iff₀ (sq_pos_of_pos h.rho_max_pos)).mp hγ
    have hquad : γ ^ 2 * h.isHermitian_lap.eigenvalues i ^ 2 ≤ γ * ρ_min :=
      (mul_le_mul_of_nonneg_left hμ_sq (sq_nonneg γ)).trans
        (by rw [show γ ^ 2 * ρ_max ^ 2 = γ * (γ * ρ_max ^ 2) by ring]
            exact mul_le_mul_of_nonneg_left hγ_max hγ0)
    nlinarith

/-- Squared-factor expected-gossip contraction under `0 ≤ γ` and `γ * (ρ_min + ρ_max) ≤ 2`:
`‖(I - γ Aᵀ R A) x‖_K ^ 2 ≤ (1 - γ ρ_min) ^ 2 ‖x‖_K ^ 2`. -/
theorem HasSpectralGap.weightedNormSq_one_sub_smul_lap_le_sq
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ * (ρ_min + ρ_max) ≤ 2)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq
        ((1 - γ • (Aᵀ * R * A)).toEuclideanLin x) ≤
      (1 - γ * ρ_min) ^ 2 *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  obtain ⟨hK, _, _, hK_step, _⟩ := h.spectral_lap_consensus_expansions γ x
  rw [hK_step, hK, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨hne, hmin, hmax, _⟩
  · simp [h0]
  · simp only [hne, ↓reduceIte, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsum_le : γ * (ρ_min + h.isHermitian_lap.eigenvalues i) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ0).trans hγ
    have habs : |1 - γ * h.isHermitian_lap.eigenvalues i| ≤ 1 - γ * ρ_min :=
      abs_le.mpr ⟨by linarith, by nlinarith⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Quadratic bound on $(I - \gamma \mathbf{A}^\top \mathbf{R} \mathbf{A}) \mathbf{A}^\top
\mathbf{R} \mathbf{A}$ for $\gamma \ge 0$. -/
theorem HasSpectralGap.weightedNormSq_one_sub_smul_lap_mul_lap_le
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - γ • (Aᵀ * R * A)) * (Aᵀ * R * A))).weightedNormSq x ≤
      (ρ_max - γ * ρ_min ^ 2) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  obtain ⟨hK, _, _, _, hprod⟩ := h.spectral_lap_consensus_expansions γ x
  rw [hprod, hK, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨hne, hmin, hmax, _⟩
  · simp [h0]
  · simp only [hne, ↓reduceIte, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ h.1.le hmin 2]) (sq_nonneg _)

private def spectralLapPinv (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun r s ↦ ∑ i : Fin n × Fin d,
    (h.isHermitian_lap.eigenvalues i)⁻¹ *
      h.isHermitian_lap.eigenvectorBasis i r * h.isHermitian_lap.eigenvectorBasis i s

private theorem isSymm_spectralLapPinv (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (spectralLapPinv h).IsSymm := by
  ext r s; simp only [spectralLapPinv, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem toEuclideanLin_spectralLapPinv_eigenvectorBasis
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (j : Fin n × Fin d) :
    (spectralLapPinv h).toEuclideanLin (h.isHermitian_lap.eigenvectorBasis j) =
      (h.isHermitian_lap.eigenvalues j)⁻¹ • h.isHermitian_lap.eigenvectorBasis j := by
  ext r; rw [Matrix.toLpLin_apply]
  simp only [spectralLapPinv, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin n × Fin d,
      (∑ s : Fin n × Fin d, (h.isHermitian_lap.eigenvalues i)⁻¹ *
          (h.isHermitian_lap.eigenvectorBasis i) r *
          (h.isHermitian_lap.eigenvectorBasis i) s *
          (h.isHermitian_lap.eigenvectorBasis j) s) =
        (h.isHermitian_lap.eigenvalues i)⁻¹ *
          (h.isHermitian_lap.eigenvectorBasis i) r *
          inner ℝ (h.isHermitian_lap.eigenvectorBasis i) (h.isHermitian_lap.eigenvectorBasis j) :=
    fun i ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hterm, orthonormal_iff_ite.mp h.isHermitian_lap.eigenvectorBasis.orthonormal _ j]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem eq_of_toEuclideanLin_eigenvectorBasis_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {M N : Matrix ι ι ℝ}
    (h : ∀ j : ι, M.toEuclideanLin (q j) = N.toEuclideanLin (q j)) : M = N := by
  refine eq_of_forall_toEuclideanLin_eq fun x ↦ ?_
  rw [← q.sum_repr x]
  have hlin : ∀ P : Matrix ι ι ℝ,
      P.toEuclideanLin (∑ j : ι, q.repr x j • q j) =
        ∑ j : ι, q.repr x j • P.toEuclideanLin (q j) := fun P ↦ by
    have hs := map_sum (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (fun j ↦ q.repr x j • q j) Finset.univ
    simp only [Matrix.toEuclideanCLM_apply, map_smul] at hs; exact hs
  rw [hlin M, hlin N]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

private theorem spectralLapPinv_identities
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    spectralLapPinv h * (Aᵀ * R * A) = consensusMat n d ∧
      (Aᵀ * R * A) * spectralLapPinv h = consensusMat n d ∧
      consensusMat n d * spectralLapPinv h = spectralLapPinv h := by
  refine ⟨eq_of_toEuclideanLin_eigenvectorBasis_eq h.isHermitian_lap.eigenvectorBasis fun j ↦ ?_,
    eq_of_toEuclideanLin_eigenvectorBasis_eq h.isHermitian_lap.eigenvectorBasis fun j ↦ ?_,
    eq_of_toEuclideanLin_eigenvectorBasis_eq h.isHermitian_lap.eigenvectorBasis fun j ↦ ?_⟩
  · rw [toEuclideanLin_mul, h.toEuclideanLin_eigenvectorBasis_lap j, map_smul,
      toEuclideanLin_spectralLapPinv_eigenvectorBasis h j, smul_smul]
    rcases h.lap_eigenvalue_dichotomy j with ⟨h0, hK0⟩ | ⟨hne, _, _, hK1⟩
    · rw [h0, zero_mul, zero_smul, hK0]
    · rw [mul_inv_cancel₀ hne, one_smul, hK1]
  · rw [toEuclideanLin_mul, toEuclideanLin_spectralLapPinv_eigenvectorBasis h j, map_smul,
      h.toEuclideanLin_eigenvectorBasis_lap j, smul_smul]
    rcases h.lap_eigenvalue_dichotomy j with ⟨h0, hK0⟩ | ⟨hne, _, _, hK1⟩
    · rw [h0, inv_zero, zero_mul, zero_smul, hK0]
    · rw [inv_mul_cancel₀ hne, one_smul, hK1]
  · rw [toEuclideanLin_mul, toEuclideanLin_spectralLapPinv_eigenvectorBasis h j, map_smul]
    rcases h.lap_eigenvalue_dichotomy j with ⟨h0, _⟩ | ⟨_, _, _, hK1⟩
    · rw [h0, inv_zero, zero_smul, zero_smul]
    · rw [hK1]

private theorem lapPinv_eq_spectralLapPinv
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) : lapPinv A R = spectralLapPinv h := by
  obtain ⟨hQL, hLQ, hKQ⟩ := spectralLapPinv_identities h
  rw [lapPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  exact ⟨by rw [hLQ, h.consensusMat_mul_lap], by rw [hQL, hKQ],
    by rw [hLQ]; exact isHermitian_consensusMat n d,
    by rw [hQL]; exact isHermitian_consensusMat n d⟩

/-- Symmetry of `lapPinv A R` under `HasSpectralGap`. -/
theorem HasSpectralGap.isSymm_lapPinv (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (lapPinv A R).IsSymm := by rw [lapPinv_eq_spectralLapPinv h]; exact isSymm_spectralLapPinv h

/-- Left pseudoinverse identity `lapPinv A R * (Aᵀ * R * A) = consensusMat n d`. -/
theorem HasSpectralGap.lapPinv_mul_lap (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    lapPinv A R * (Aᵀ * R * A) = consensusMat n d := by
  rw [lapPinv_eq_spectralLapPinv h]; exact (spectralLapPinv_identities h).1

/-- Right pseudoinverse identity `(Aᵀ * R * A) * lapPinv A R = consensusMat n d`. -/
theorem HasSpectralGap.lap_mul_lapPinv (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    (Aᵀ * R * A) * lapPinv A R = consensusMat n d := by
  rw [lapPinv_eq_spectralLapPinv h]; exact (spectralLapPinv_identities h).2.1

/-- Left consensus invariance `consensusMat n d * lapPinv A R = lapPinv A R`. -/
theorem HasSpectralGap.consensusMat_mul_lapPinv
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    consensusMat n d * lapPinv A R = lapPinv A R := by
  rw [lapPinv_eq_spectralLapPinv h]; exact (spectralLapPinv_identities h).2.2

/-- Right consensus invariance `lapPinv A R * consensusMat n d = lapPinv A R`. -/
theorem HasSpectralGap.lapPinv_mul_consensusMat
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    lapPinv A R * consensusMat n d = lapPinv A R := by
  have hT := congrArg Matrix.transpose h.consensusMat_mul_lapPinv
  rwa [Matrix.transpose_mul, h.isSymm_lapPinv.eq, (isSymm_consensusMat n d).eq] at hT

private theorem weightedNormSq_lapPinv_expansion
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R)).weightedNormSq x =
      ∑ i : Fin n × Fin d,
        (h.isHermitian_lap.eigenvalues i)⁻¹ *
          (h.isHermitian_lap.eigenvectorBasis.repr x i) ^ 2 := by
  let q := h.isHermitian_lap.eigenvectorBasis
  have heig_Q : ∀ i,
      (lapPinv A R).toEuclideanLin (q i) = (h.isHermitian_lap.eigenvalues i)⁻¹ • q i :=
    fun i ↦ by
      rw [lapPinv_eq_spectralLapPinv h]; exact toEuclideanLin_spectralLapPinv_eigenvectorBasis h i
  have hrepr_Q := repr_toEuclideanLin_of_diag_on_basis q h.isSymm_lapPinv heig_Q x
  rw [matWeightedNormSq_eq_inner,
    ← q.repr.inner_map_map x ((lapPinv A R).toEuclideanLin x), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hrepr_Q i]; ring

/-- Lower Loewner bound `ρ_max⁻¹ • consensusMat n d ≼ lapPinv A R`. -/
theorem HasSpectralGap.inv_rho_max_le_lapPinv
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    ρ_max⁻¹ • consensusMat n d ≤ lapPinv A R := by
  rw [matrix_le_iff_matWeightedNormSq_le ((isSymm_consensusMat n d).smul _) h.isSymm_lapPinv]
  intro x; obtain ⟨hK, _, _, _, _⟩ := h.spectral_lap_consensus_expansions 0 x
  rw [matWeightedNormSq_smul_mat, hK, weightedNormSq_lapPinv_expansion h x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨hne, hmin, hmax, _⟩
  · simp [h0]
  · simp only [hne, ↓reduceIte, one_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (h.1.trans_le hmin) hmax) (sq_nonneg _)

/-- Upper Loewner bound `lapPinv A R ≼ ρ_min⁻¹ • consensusMat n d`. -/
theorem HasSpectralGap.lapPinv_le_inv_rho_min
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) :
    lapPinv A R ≤ ρ_min⁻¹ • consensusMat n d := by
  rw [matrix_le_iff_matWeightedNormSq_le h.isSymm_lapPinv ((isSymm_consensusMat n d).smul _)]
  intro x; obtain ⟨hK, _, _, _, _⟩ := h.spectral_lap_consensus_expansions 0 x
  rw [matWeightedNormSq_smul_mat, hK, weightedNormSq_lapPinv_expansion h x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases h.lap_eigenvalue_dichotomy i with ⟨h0, _⟩ | ⟨hne, hmin, _, _⟩
  · simp [h0]
  · simp only [hne, ↓reduceIte, one_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h.1 hmin) (sq_nonneg _)

/-- Positive semidefiniteness of `lapPinv A R` under `HasSpectralGap`. -/
theorem HasSpectralGap.posSemidef_lapPinv
    (h : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) : (lapPinv A R).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    ((Matrix.nonneg_iff_posSemidef.mpr
        ((posSemidef_consensusMat n d).smul (inv_nonneg.mpr h.rho_max_pos.le))).trans
      h.inv_rho_max_le_lapPinv)

end SpectralGapAndPinv

/-! ### 3. Noise Variance and Mean-Square Smoothness -/

/-- Network-averaged local gradient variance
$\bar{\sigma}^2 := \frac{1}{n} \sum_{i=1}^n \sigma_i^2$. -/
def avgVar {n : ℕ} (σ : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, σ i ^ 2

/-- Definitional unfolding of `avgVar`. -/
theorem avgVar_def {n : ℕ} (σ : Fin n → ℝ) : avgVar σ = (n : ℝ)⁻¹ * ∑ i : Fin n, σ i ^ 2 := rfl

/-- Nonnegativity of `avgVar σ`. -/
theorem avgVar_nonneg {n : ℕ} (σ : Fin n → ℝ) : 0 ≤ avgVar σ := by rw [avgVar_def]; positivity

/-- Sum identity `(n : ℝ) * avgVar σ = ∑ i : Fin n, σ i ^ 2` for `0 < n`. -/
theorem mul_avgVar_eq_sum {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) :
    (n : ℝ) * avgVar σ = ∑ i : Fin n, σ i ^ 2 := by
  rw [avgVar_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Unbiased per-agent stochastic gradients with bounded variance $\sigma_i^2$ under marginal data
distributions $P_i$. -/
def HasBoundedGradVar {n d : ℕ} {Ξ_i : Fin n → Type*} [∀ i, MeasurableSpace (Ξ_i i)]
    (P_i : ∀ i, Measure (Ξ_i i))
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → ℝ) : Prop :=
  (∀ i, Measurable (Function.uncurry (stocGrad i))) ∧
    (∀ i z, Integrable (stocGrad i z) (P_i i)) ∧
    (∀ i z, ∫ ξ, stocGrad i z ξ ∂(P_i i) = gradf i z) ∧
    (∀ i z, Integrable (fun ξ ↦ ‖stocGrad i z ξ - gradf i z‖ ^ 2) (P_i i)) ∧
    (∀ i, 0 ≤ σ i) ∧
    ∀ i z, ∫ ξ, ‖stocGrad i z ξ - gradf i z‖ ^ 2 ∂(P_i i) ≤ σ i ^ 2

section BoundedGradVar

variable {n d : ℕ} {Ξ_i : Fin n → Type*} [∀ i, MeasurableSpace (Ξ_i i)]
  {P_i : ∀ i, Measure (Ξ_i i)}
  {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
  {σ : Fin n → ℝ}

/-- Definitional unfolding of `HasBoundedGradVar`. -/
theorem hasBoundedGradVar_def (P_i : ∀ i, Measure (Ξ_i i))
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → ℝ) :
    HasBoundedGradVar P_i gradf stocGrad σ =
      ((∀ i, Measurable (Function.uncurry (stocGrad i))) ∧
        (∀ i z, Integrable (stocGrad i z) (P_i i)) ∧
        (∀ i z, ∫ ξ, stocGrad i z ξ ∂(P_i i) = gradf i z) ∧
        (∀ i z, Integrable (fun ξ ↦ ‖stocGrad i z ξ - gradf i z‖ ^ 2) (P_i i)) ∧
        (∀ i, 0 ≤ σ i) ∧
        ∀ i z, ∫ ξ, ‖stocGrad i z ξ - gradf i z‖ ^ 2 ∂(P_i i) ≤ σ i ^ 2) := rfl

/-- Characterization of `HasBoundedGradVar`. -/
@[simp, grind =] theorem hasBoundedGradVar_iff :
    HasBoundedGradVar P_i gradf stocGrad σ ↔
      (∀ i, Measurable (Function.uncurry (stocGrad i))) ∧
        (∀ i z, Integrable (stocGrad i z) (P_i i)) ∧
        (∀ i z, ∫ ξ, stocGrad i z ξ ∂(P_i i) = gradf i z) ∧
        (∀ i z, Integrable (fun ξ ↦ ‖stocGrad i z ξ - gradf i z‖ ^ 2) (P_i i)) ∧
        (∀ i, 0 ≤ σ i) ∧
        ∀ i z, ∫ ξ, ‖stocGrad i z ξ - gradf i z‖ ^ 2 ∂(P_i i) ≤ σ i ^ 2 := Iff.rfl

/-- Sample measurability of `ξ ↦ stocGrad i z ξ` for fixed `z`. -/
theorem HasBoundedGradVar.measurable_sample (h : HasBoundedGradVar P_i gradf stocGrad σ)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin d)) : Measurable (stocGrad i z) :=
  (h.1 i).of_uncurry_left

/-- Integrability of `stackedStocGrad stocGrad x` on `Measure.pi P_i`. -/
theorem HasBoundedGradVar.integrable_stackedStocGrad [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ ↦ stackedStocGrad stocGrad x ζ) (Measure.pi P_i) :=
  Papers.arxiv_2410_18774.integrable_stackedStocGrad P_i h.2.1 x

/-- Unbiasedness `∫ ζ, (stackedStocGrad stocGrad x ζ - stackedGrad gradf x) ∂(Measure.pi P_i) = 0`.
-/
theorem HasBoundedGradVar.integral_stackedStocGrad_sub_eq_zero [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ, (stackedStocGrad stocGrad x ζ - stackedGrad gradf x) ∂(Measure.pi P_i) = 0 := by
  rw [integral_sub (h.integrable_stackedStocGrad x) (integrable_const _),
    integral_stackedStocGrad_eq_stackedGrad P_i h.2.1 h.2.2.1 x,
    integral_const, probReal_univ, one_smul, sub_self]

omit [∀ i, MeasurableSpace (Ξ_i i)] in
private theorem norm_stackedStocGrad_sub_sq_eq (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (fun ζ : ∀ i, Ξ_i i ↦ ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2) =
      fun ζ ↦ ∑ i : Fin n, ‖stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i)‖ ^ 2 := by
  ext ζ; rw [norm_sq_eq_sum_agentBlock]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [agentBlock_sub, agentBlock_stackedStocGrad, agentBlock_stackedGrad]

/-- Integrability of `‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2` on `Measure.pi P_i`.
-/
theorem HasBoundedGradVar.integrable_norm_stackedStocGrad_sub_sq
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ ↦ ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2)
      (Measure.pi P_i) := by
  rw [norm_stackedStocGrad_sub_sq_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi P_i i (h.2.2.2.1 i (agentBlock x i))

/-- Stacked gradient noise variance bound
`∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 ∂(Measure.pi P_i) ≤ ∑ i, σ i ^ 2`.
-/
theorem HasBoundedGradVar.integral_norm_stackedStocGrad_sub_sq_le
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedGrad gradf x‖ ^ 2 ∂(Measure.pi P_i) ≤
      ∑ i : Fin n, σ i ^ 2 := by
  rw [norm_stackedStocGrad_sub_sq_eq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi P_i i (h.2.2.2.1 i (agentBlock x i))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_eval_pi P_i i (h.2.2.2.1 i (agentBlock x i))]
  exact h.2.2.2.2.2 i (agentBlock x i)

/-- Variance bound for the sum of independent per-agent gradient errors:
`∫ ζ, ‖∑ i, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2 ∂(Measure.pi P_i) ≤
∑ i, σ i ^ 2`. -/
theorem HasBoundedGradVar.integral_norm_sum_stocGrad_sub_sq_le [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ : ∀ i, Ξ_i i,
        ‖∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2
        ∂(Measure.pi P_i) ≤
      ∑ i : Fin n, σ i ^ 2 := by
  let δ : ∀ i : Fin n, Ξ_i i → EuclideanSpace ℝ (Fin d) :=
    fun i ξ ↦ stocGrad i (agentBlock x i) ξ - gradf i (agentBlock x i)
  have hδ_int : ∀ i, Integrable (δ i) (P_i i) :=
    fun i ↦ (h.2.1 i (agentBlock x i)).sub (integrable_const _)
  have hind_all : iIndepFun (fun i (ζ : ∀ l, Ξ_i l) ↦ δ i (ζ i)) (Measure.pi P_i) :=
    iIndepFun_pi fun i ↦ (hδ_int i).aemeasurable
  have hpair : ∀ i j : Fin n,
      Integrable (fun ζ : ∀ l, Ξ_i l ↦ inner ℝ (δ i (ζ i)) (δ j (ζ j))) (Measure.pi P_i) := by
    intro i j; by_cases hij : i = j
    · subst hij; simpa only [real_inner_self_eq_norm_sq] using
        integrable_eval_pi P_i i (h.2.2.2.1 i (agentBlock x i))
    · exact (hind_all.indepFun hij).integrable_bilin (integrable_eval_pi P_i i (hδ_int i))
        (integrable_eval_pi P_i j (hδ_int j)) (innerSL ℝ)
  have hoff : ∀ i j : Fin n, i ≠ j →
      ∫ ζ : ∀ l, Ξ_i l, inner ℝ (δ i (ζ i)) (δ j (ζ j)) ∂(Measure.pi P_i) = 0 := by
    intro i j hij
    have hbilin := (hind_all.indepFun hij).integral_bilin (integrable_eval_pi P_i i (hδ_int i))
      (integrable_eval_pi P_i j (hδ_int j)) (innerSL ℝ)
    have hi0 : ∫ ζ : ∀ l, Ξ_i l, δ i (ζ i) ∂(Measure.pi P_i) = 0 := by
      rw [integral_eval_pi P_i i (hδ_int i)]; dsimp only [δ]
      rw [integral_sub (h.2.1 i _) (integrable_const _), h.2.2.1 i _,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [hi0, map_zero, zero_apply] at hbilin; exact hbilin
  have hexp : (fun ζ : ∀ i, Ξ_i i ↦ ‖∑ i : Fin n, δ i (ζ i)‖ ^ 2) =
      fun ζ ↦ ∑ i : Fin n, ∑ j : Fin n, inner ℝ (δ i (ζ i)) (δ j (ζ j)) := by
    ext ζ; rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_sum Finset.univ _ _
  change ∫ ζ, ‖∑ i : Fin n, δ i (ζ i)‖ ^ 2 ∂(Measure.pi P_i) ≤ _
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hpair i j]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hpair i j, Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
    rw [integral_eval_pi P_i i (h.2.2.2.1 i (agentBlock x i))]
    exact h.2.2.2.2.2 i (agentBlock x i)
  · intro j _ hji; exact hoff i j hji.symm
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Linear-speedup variance bound for the network average of `stackedStocGrad`:
`∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedGrad gradf x)‖ ^ 2 ∂(Measure.pi P_i)
≤ avgVar σ / (n : ℝ)`. -/
theorem HasBoundedGradVar.integral_norm_netAvg_stackedStocGrad_sub_sq_le
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (_hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedGrad gradf x)‖ ^ 2
        ∂(Measure.pi P_i) ≤
      avgVar σ / (n : ℝ) := by
  have heq : (fun ζ : ∀ i, Ξ_i i ↦
        ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedGrad gradf x)‖ ^ 2) =
      fun ζ ↦ ((n : ℝ)⁻¹) ^ 2 *
        ‖∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2 := by
    ext ζ
    rw [netAvg_stackedStocGrad, netAvg_stackedGrad, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [heq, integral_const_mul]
  calc ((n : ℝ)⁻¹) ^ 2 * ∫ ζ,
        ‖∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2
        ∂(Measure.pi P_i)
      ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, σ i ^ 2 :=
        mul_le_mul_of_nonneg_left (h.integral_norm_sum_stocGrad_sub_sq_le x) (sq_nonneg _)
    _ = avgVar σ / (n : ℝ) := by rw [avgVar_def]; ring

/-- Unscaled `avgVar σ` upper bound on the network-average stochastic gradient variance. -/
theorem HasBoundedGradVar.integral_norm_netAvg_stackedStocGrad_sub_sq_le_avgVar
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedGrad gradf x)‖ ^ 2
        ∂(Measure.pi P_i) ≤
      avgVar σ :=
  (h.integral_norm_netAvg_stackedStocGrad_sub_sq_le hn x).trans
    (div_le_self (avgVar_nonneg σ) (Nat.one_le_cast.mpr hn))

end BoundedGradVar

/-- Random binary edge-coordinate mask predicate: measurable map into $\mathbb{R}^\iota$ taking
binary $\{0, 1\}$ values at every realization. -/
def IsRandomMask {Ξ_a ι : Type*} [MeasurableSpace Ξ_a] (mask : Ξ_a → ι → ℝ) : Prop :=
  Measurable mask ∧ ∀ ω_a, IsBinaryMask (mask ω_a)

/-- Expected diagonal selection matrix $\mathbf{R} := \mathbb{E}_{\omega_a \sim P_a}
[\mathbf{I}(\xi_a)]$. -/
def expectedMask {Ξ_a ι : Type*} [MeasurableSpace Ξ_a] [DecidableEq ι]
    (P_a : Measure Ξ_a) (mask : Ξ_a → ι → ℝ) : Matrix ι ι ℝ :=
  maskDiag fun e ↦ ∫ ω_a, mask ω_a e ∂P_a

/-- Definitional unfolding of `expectedMask`. -/
theorem expectedMask_def {Ξ_a ι : Type*} [MeasurableSpace Ξ_a] [DecidableEq ι]
    (P_a : Measure Ξ_a) (mask : Ξ_a → ι → ℝ) :
    expectedMask P_a mask = maskDiag fun e ↦ ∫ ω_a, mask ω_a e ∂P_a := rfl

/-- Entrywise evaluation of `expectedMask`. -/
@[simp, grind =] theorem expectedMask_apply {Ξ_a ι : Type*} [MeasurableSpace Ξ_a] [DecidableEq ι]
    (P_a : Measure Ξ_a) (mask : Ξ_a → ι → ℝ) (i j : ι) :
    expectedMask P_a mask i j = if i = j then ∫ ω_a, mask ω_a i ∂P_a else 0 := by
  rw [expectedMask_def, maskDiag_apply]

/-- Symmetry of `expectedMask P_a mask`. -/
theorem isSymm_expectedMask {Ξ_a ι : Type*} [MeasurableSpace Ξ_a] [DecidableEq ι]
    (P_a : Measure Ξ_a) (mask : Ξ_a → ι → ℝ) : (expectedMask P_a mask).IsSymm := isSymm_maskDiag _

section RandomMaskAPI

variable {Ξ_a ι κ : Type*} [MeasurableSpace Ξ_a] {mask : Ξ_a → ι → ℝ}

/-- Definitional unfolding of `IsRandomMask`. -/
theorem isRandomMask_def (mask : Ξ_a → ι → ℝ) :
    IsRandomMask mask = (Measurable mask ∧ ∀ ω_a, IsBinaryMask (mask ω_a)) := rfl

/-- Characterization of `IsRandomMask`. -/
@[simp, grind =] theorem isRandomMask_iff :
    IsRandomMask mask ↔ Measurable mask ∧ ∀ ω_a, IsBinaryMask (mask ω_a) := Iff.rfl

/-- Under any finite measure `P_a`, each binary coordinate `ω_a ↦ mask ω_a e` is integrable. -/
theorem IsRandomMask.integrable_coord (P_a : Measure Ξ_a) [IsFiniteMeasure P_a]
    (h : IsRandomMask mask) (e : ι) : Integrable (fun ω_a ↦ mask ω_a e) P_a := by
  refine (integrable_const (1 : ℝ)).mono' ((measurable_pi_apply e).comp h.1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω_a ↦ ?_)
  rw [Real.norm_of_nonneg ((h.2 ω_a).nonneg e)]; exact (h.2 ω_a).le_one e

/-- Bochner integrability of `ω_a ↦ (randIncidence A (mask ω_a)).toEuclideanLin x`. -/
theorem IsRandomMask.integrable_toEuclideanLin_randIncidence [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P_a : Measure Ξ_a) [IsFiniteMeasure P_a]
    (h : IsRandomMask mask) (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    Integrable (fun ω_a ↦ (randIncidence A (mask ω_a)).toEuclideanLin x) P_a := by
  refine integrable_euclideanSpace_of_coord fun e ↦ ?_
  simp only [randIncidence_def, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
  exact (h.integrable_coord P_a e).mul_const (A.toEuclideanLin x e)

/-- Expectation of `(randIncidence A (mask ω_a)).toEuclideanLin x` equals
`(expectedMask P_a mask * A).toEuclideanLin x`. -/
theorem IsRandomMask.integral_toEuclideanLin_randIncidence [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P_a : Measure Ξ_a) [IsFiniteMeasure P_a]
    (h : IsRandomMask mask) (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ∫ ω_a, (randIncidence A (mask ω_a)).toEuclideanLin x ∂P_a =
      (expectedMask P_a mask * A).toEuclideanLin x := by
  ext e
  rw [integral_euclideanSpace_apply P_a (h.integrable_toEuclideanLin_randIncidence P_a A x) e]
  simp only [randIncidence_def, expectedMask_def, toEuclideanLin_mul, toEuclideanLin_maskDiag_apply]
  rw [integral_mul_const]

/-- Bochner integrability of `ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x`. -/
theorem IsRandomMask.integrable_toEuclideanLin_transpose_randIncidence [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P_a : Measure Ξ_a) [IsFiniteMeasure P_a]
    (h : IsRandomMask mask) (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    Integrable (fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x) P_a := by
  have heq : (fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x) =
      fun ω_a ↦ Aᵀ.toEuclideanLin.toContinuousLinearMap
        ((randIncidence A (mask ω_a)).toEuclideanLin x) :=
    funext fun _ ↦ toEuclideanLin_mul _ _ _
  rw [heq]
  exact Aᵀ.toEuclideanLin.toContinuousLinearMap.integrable_comp
    (h.integrable_toEuclideanLin_randIncidence P_a A x)

/-- Expectation identity
`∫ ω_a, (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x ∂P_a =
(Aᵀ * expectedMask P_a mask * A).toEuclideanLin x`. -/
theorem IsRandomMask.integral_toEuclideanLin_transpose_randIncidence [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P_a : Measure Ξ_a) [IsFiniteMeasure P_a]
    (h : IsRandomMask mask) (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ∫ ω_a, (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x ∂P_a =
      (Aᵀ * expectedMask P_a mask * A).toEuclideanLin x := by
  have heq : (fun ω_a ↦ (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x) =
      fun ω_a ↦ Aᵀ.toEuclideanLin ((randIncidence A (mask ω_a)).toEuclideanLin x) :=
    funext fun _ ↦ toEuclideanLin_mul _ _ _
  rw [heq, integral_toEuclideanLin P_a Aᵀ (h.integrable_toEuclideanLin_randIncidence P_a A x),
    h.integral_toEuclideanLin_randIncidence P_a A x, ← toEuclideanLin_mul, Matrix.mul_assoc]

end RandomMaskAPI

/-- Bounded random-graph Laplacian variance: `mask` is a measurable binary mask, `0 ≤ σ_A`, and
$\mathbb{E}[\|\mathbf{A}(\xi_a)^\top \mathbf{A}\mathbf{x} -
\mathbf{A}^\top \mathbf{R}\mathbf{A}\mathbf{x}\|^2] \le \sigma_A^2 \|\mathbf{x}\|_{\mathbf{K}}^2$.
-/
def HasBoundedGraphVar {Ξ_a E : Type*} [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E] {n d : ℕ}
    (P_a : Measure Ξ_a) (mask : Ξ_a → E × Fin d → ℝ)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (σ_A : ℝ) : Prop :=
  IsRandomMask mask ∧ 0 ≤ σ_A ∧
    ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
      ∫ ω_a, ‖((randIncidence A (mask ω_a))ᵀ * A -
        Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2 ∂P_a ≤
        σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x

section BoundedGraphVarAPI

variable {Ξ_a E : Type*} [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E] {n d : ℕ}
  {P_a : Measure Ξ_a} {mask : Ξ_a → E × Fin d → ℝ}
  {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {σ_A : ℝ}

/-- Definitional unfolding of `HasBoundedGraphVar`. -/
theorem hasBoundedGraphVar_def (P_a : Measure Ξ_a) (mask : Ξ_a → E × Fin d → ℝ)
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ) (σ_A : ℝ) :
    HasBoundedGraphVar P_a mask A σ_A =
      (IsRandomMask mask ∧ 0 ≤ σ_A ∧
        ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
          ∫ ω_a, ‖((randIncidence A (mask ω_a))ᵀ * A -
            Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2 ∂P_a ≤
            σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) := rfl

/-- Characterization of `HasBoundedGraphVar`. -/
@[simp, grind =] theorem hasBoundedGraphVar_iff :
    HasBoundedGraphVar P_a mask A σ_A ↔
      IsRandomMask mask ∧ 0 ≤ σ_A ∧
        ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
          ∫ ω_a, ‖((randIncidence A (mask ω_a))ᵀ * A -
            Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2 ∂P_a ≤
            σ_A ^ 2 *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := Iff.rfl

/-- Symmetric `Aᵀ * randIncidence A (mask ω_a)` form of the random-Laplacian variance inequality.
-/
theorem HasBoundedGraphVar.integral_norm_transpose_randIncidence_sub_sq_le
    (h : HasBoundedGraphVar P_a mask A σ_A) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ω_a, ‖(Aᵀ * randIncidence A (mask ω_a) -
      Aᵀ * expectedMask P_a mask * A).toEuclideanLin x‖ ^ 2 ∂P_a ≤
      σ_A ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
  simp_rw [← randIncidence_transpose_mul]; exact h.2.2 x

/-- Expectation of `(Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x` under
`HasBoundedGraphVar`. -/
theorem HasBoundedGraphVar.integral_toEuclideanLin_transpose_randIncidence [IsFiniteMeasure P_a]
    (h : HasBoundedGraphVar P_a mask A σ_A) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ω_a, (Aᵀ * randIncidence A (mask ω_a)).toEuclideanLin x ∂P_a =
      (Aᵀ * expectedMask P_a mask * A).toEuclideanLin x :=
  h.1.integral_toEuclideanLin_transpose_randIncidence P_a A x

end BoundedGraphVarAPI

/-- Mean-square sample smoothness of per-agent stochastic gradient maps: $0 \le L_s$,
square-integrability of sample differences, and
$\mathbb{E}_{\xi \sim P_i}[\|\nabla f_i(\mathbf{x}; \xi) - \nabla f_i(\mathbf{y}; \xi)\|^2] \le
L_s^2 \|\mathbf{x} - \mathbf{y}\|^2$. -/
def HasSampleSmoothness {n d : ℕ} {Ξ_i : Fin n → Type*} [∀ i, MeasurableSpace (Ξ_i i)]
    (P_i : ∀ i, Measure (Ξ_i i)) (L_s : ℝ)
    (stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ L_s ∧
    (∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ ↦ ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2) (P_i i)) ∧
    ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
      ∫ ξ, ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2 ∂(P_i i) ≤ L_s ^ 2 * ‖x - y‖ ^ 2

section SampleSmoothnessAPI

variable {n d : ℕ} {Ξ_i : Fin n → Type*} [∀ i, MeasurableSpace (Ξ_i i)]
  {P_i : ∀ i, Measure (Ξ_i i)} {L_s : ℝ}
  {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}

/-- Definitional unfolding of `HasSampleSmoothness`. -/
theorem hasSampleSmoothness_def (P_i : ∀ i, Measure (Ξ_i i)) (L_s : ℝ)
    (stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)) :
    HasSampleSmoothness P_i L_s stocGrad =
      (0 ≤ L_s ∧
        (∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ ↦ ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2) (P_i i)) ∧
        ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          ∫ ξ, ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2 ∂(P_i i) ≤ L_s ^ 2 * ‖x - y‖ ^ 2) := rfl

/-- Characterization of `HasSampleSmoothness`. -/
@[simp, grind =] theorem hasSampleSmoothness_iff :
    HasSampleSmoothness P_i L_s stocGrad ↔
      0 ≤ L_s ∧
        (∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ ↦ ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2) (P_i i)) ∧
        ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          ∫ ξ, ‖stocGrad i x ξ - stocGrad i y ξ‖ ^ 2 ∂(P_i i) ≤ L_s ^ 2 * ‖x - y‖ ^ 2 := Iff.rfl

omit [∀ i, MeasurableSpace (Ξ_i i)] in
private theorem norm_stackedStocGrad_diff_sq_eq (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    (fun ζ : ∀ i, Ξ_i i ↦
      ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2) =
      fun ζ ↦ ∑ i : Fin n, ‖stocGrad i (agentBlock x i) (ζ i) -
        stocGrad i (agentBlock y i) (ζ i)‖ ^ 2 := by
  ext ζ; rw [norm_sq_eq_sum_agentBlock]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [agentBlock_sub, agentBlock_stackedStocGrad, agentBlock_stackedStocGrad]

/-- Integrability of `‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2` on
`Measure.pi P_i`. -/
theorem HasSampleSmoothness.integrable_norm_stackedStocGrad_diff_sq
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasSampleSmoothness P_i L_s stocGrad) (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ ↦ ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2)
      (Measure.pi P_i) := by
  rw [norm_stackedStocGrad_diff_sq_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi P_i i (h.2.1 i (agentBlock x i) (agentBlock y i))

/-- Joint stacked mean-square smoothness bound on `Measure.pi P_i`:
`∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
L_s ^ 2 * ‖x - y‖ ^ 2`. -/
theorem HasSampleSmoothness.integral_norm_stackedStocGrad_diff_sq_le
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasSampleSmoothness P_i L_s stocGrad) (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2 ∂(Measure.pi P_i) ≤
      L_s ^ 2 * ‖x - y‖ ^ 2 := by
  rw [norm_stackedStocGrad_diff_sq_eq, integral_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi P_i i (h.2.1 i (agentBlock x i) (agentBlock y i)),
    norm_sq_eq_sum_agentBlock, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_eval_pi P_i i (h.2.1 i (agentBlock x i) (agentBlock y i)), agentBlock_sub]
  exact h.2.2 i (agentBlock x i) (agentBlock y i)

/-- Network-average mean-square smoothness bound on `Measure.pi P_i`:
`∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedStocGrad stocGrad y ζ)‖ ^ 2
∂(Measure.pi P_i) ≤ (L_s ^ 2 / (n : ℝ)) * ‖x - y‖ ^ 2`. -/
theorem HasSampleSmoothness.integral_norm_netAvg_stackedStocGrad_diff_sq_le
    [∀ i, IsProbabilityMeasure (P_i i)]
    (h : HasSampleSmoothness P_i L_s stocGrad) (hn : 0 < n)
    (x y : EuclideanSpace ℝ (Fin n × Fin d)) (hm : ∀ i z, Measurable (stocGrad i z)) :
    ∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedStocGrad stocGrad y ζ)‖ ^ 2
        ∂(Measure.pi P_i) ≤
      (L_s ^ 2 / (n : ℝ)) * ‖x - y‖ ^ 2 := by
  have havg_meas : ∀ w : EuclideanSpace ℝ (Fin n × Fin d),
      Measurable (fun ζ : ∀ i, Ξ_i i ↦ netAvg (stackedStocGrad stocGrad w ζ)) := fun w ↦ by
    simp_rw [netAvg_stackedStocGrad]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (hm i (agentBlock w i)).comp (measurable_pi_apply i)).const_smul ((n : ℝ)⁻¹)
  have hpw : ∀ ζ : ∀ i, Ξ_i i,
      ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedStocGrad stocGrad y ζ)‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2 :=
    fun ζ ↦ by rw [← netAvg_sub]; exact norm_netAvg_sq_le hn _
  have hint : Integrable (fun ζ : ∀ i, Ξ_i i ↦
      ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedStocGrad stocGrad y ζ)‖ ^ 2)
      (Measure.pi P_i) := by
    refine ((h.integrable_norm_stackedStocGrad_diff_sq x y).const_mul (n : ℝ)⁻¹).mono'
      (((continuous_pow 2).comp continuous_norm).measurable.comp
        ((havg_meas x).sub (havg_meas y))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ζ
  calc ∫ ζ, ‖netAvg (stackedStocGrad stocGrad x ζ) - netAvg (stackedStocGrad stocGrad y ζ)‖ ^ 2
        ∂(Measure.pi P_i)
      ≤ ∫ ζ, (n : ℝ)⁻¹ * ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2
          ∂(Measure.pi P_i) :=
        integral_mono hint ((h.integrable_norm_stackedStocGrad_diff_sq x y).const_mul _) hpw
    _ = (n : ℝ)⁻¹ * ∫ ζ, ‖stackedStocGrad stocGrad x ζ - stackedStocGrad stocGrad y ζ‖ ^ 2
          ∂(Measure.pi P_i) := integral_const_mul _ _
    _ ≤ (n : ℝ)⁻¹ * (L_s ^ 2 * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h.integral_norm_stackedStocGrad_diff_sq_le x y) (by positivity)
    _ = (L_s ^ 2 / (n : ℝ)) * ‖x - y‖ ^ 2 := by ring

end SampleSmoothnessAPI

end Papers.arxiv_2410_18774

end
