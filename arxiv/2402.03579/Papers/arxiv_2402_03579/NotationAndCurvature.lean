module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vysogorets, Anna Dawid, Julia Kempe,
   "Deconstructing the Goldilocks Zone of Neural Network Initialization", arXiv:2402.03579 (v2),
   https://arxiv.org/abs/2402.03579. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.EffectiveRank
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.Order.Chebyshev

/-!
# Preliminaries, Softmax with Temperature, Positive Curvature, and Centered Covariance

This module formalizes the foundational definitions and basic spectral inequalities from
Section `\ref{Sec:Notation}`, Section `\ref{Sec:Features}`, and Appendix `\ref{App:Limit}` of
Vysogorets, Dawid, and Kempe (`arXiv:2402.03579v2`):

1. **Temperature-scaled softmax and cross-entropy** (`\eqref{eq:p-logits}`): `softmaxTemp`,
   `crossEntropyLoss`, `logitsCrossEntropy`, positivity, normalization, and scaling invariance.
2. **Positive homogeneity**: `IsHomogeneous` for $L$-homogeneous maps
   $f(\alpha\theta) = \alpha^L f(\theta)$.
3. **Positive curvature** (`\eqref{Eq:positive-curvature}`): `positiveCurvature`, scale invariance,
   orthogonal invariance, connection to `Matrix.effectiveRank`, eigenvalue ratio formula, and
   rank-$r$ PSD bounds $1 \le \mathrm{Tr}(H)/\|H\|_F \le \sqrt{r}$.
4. **Softmax Hessian factor** `simplexCenteredCov` ($\mathrm{diag}(p) - pp^\top$) and $\Gamma_p$
   (`gammaP`): PSDness, trace, rank upper bound $K - 1$, one-hot vanishing, bounds
   $1 \le \Gamma_p \le \sqrt{K-1}$, uniform attainment $\Gamma_p = \sqrt{K-1}$, and exact
   squared formula `\eqref{Eq:Gamma_sq}`.

## Main declarations

* `Papers.arxiv_2402_03579.softmaxTemp`: softmax $\sigma_T(z)$ at temperature $T$.
* `Papers.arxiv_2402_03579.crossEntropyLoss`, `Papers.arxiv_2402_03579.logitsCrossEntropy`.
* `Papers.arxiv_2402_03579.IsHomogeneous`.
* `Papers.arxiv_2402_03579.positiveCurvature`, `positiveCurvature_posSemidef_bounds`.
* `Papers.arxiv_2402_03579.simplexCenteredCov`, `Papers.arxiv_2402_03579.gammaP`,
  `gammaP_bounds`, `gammaP_uniform`, `gammaP_sq_eq`.

## Source correspondence

* `main.tex` (`arXiv:2402.03579v2`):
  Section `\ref{Sec:Notation}` (`\eqref{eq:p-logits}`, `\eqref{Eq:positive-curvature}`),
  Section `\ref{Sec:Features}` (PSD rank bound, $\Gamma_p \in [1, \sqrt{K-1}]$),
  Appendix `\ref{App:Limit}` (`\eqref{Eq:Gamma_sq}`).

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2402_03579

/-! ### 1. Temperature-Scaled Softmax and Cross-Entropy Loss -/

section SoftmaxCrossEntropy

variable {K : ℕ}

/-- Softmax probability vector $\sigma_T(z)$ with temperature parameter `T` on `K` classes,
defined via `Finset.softmax`. -/
def softmaxTemp (T : ℝ) (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  (Finset.univ : Finset (Fin K)).softmax (fun c ↦ z c / T) k

theorem softmaxTemp_def (T : ℝ) (z : Fin K → ℝ) :
    softmaxTemp T z = fun k ↦ (Finset.univ : Finset (Fin K)).softmax (fun c ↦ z c / T) k := by
  unfold softmaxTemp
  rfl

@[simp, grind =]
theorem softmaxTemp_apply (T : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    softmaxTemp T z k = Real.exp (z k / T) / ∑ c : Fin K, Real.exp (z c / T) := by
  unfold softmaxTemp
  simp [Finset.softmax_apply]

theorem softmaxTemp_one (z : Fin K → ℝ) :
    softmaxTemp 1 z = (Finset.univ : Finset (Fin K)).softmax z := by
  ext k
  simp [Finset.softmax_apply]

theorem softmaxTemp_nonneg (T : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    0 ≤ softmaxTemp T z k := by
  unfold softmaxTemp
  exact Finset.softmax_nonneg _ _ _

theorem softmaxTemp_pos (hK : 0 < K) (T : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    0 < softmaxTemp T z k := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  unfold softmaxTemp
  exact Finset.softmax_pos Finset.univ_nonempty _ _

theorem softmaxTemp_le_one (T : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    softmaxTemp T z k ≤ 1 := by
  unfold softmaxTemp
  exact Finset.softmax_le_one _ (Finset.mem_univ k)

theorem sum_softmaxTemp (hK : 0 < K) (T : ℝ) (z : Fin K → ℝ) :
    ∑ k : Fin K, softmaxTemp T z k = 1 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  unfold softmaxTemp
  exact Finset.sum_softmax Finset.univ_nonempty _

theorem isSimplexWeightOn_softmaxTemp (hK : 0 < K) (T : ℝ) (z : Fin K → ℝ) :
    (Finset.univ : Finset (Fin K)).IsSimplexWeightOn (softmaxTemp T z) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  unfold softmaxTemp
  exact Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _

theorem softmaxTemp_smul_eq {c T : ℝ} (hc : c ≠ 0) (z : Fin K → ℝ) :
    softmaxTemp (c * T) (c • z) = softmaxTemp T z := by
  ext k
  simp [softmaxTemp_apply, mul_div_mul_left _ _ hc]

theorem softmaxTemp_zero_logits (hK : 0 < K) (T : ℝ) (k : Fin K) :
    softmaxTemp T (0 : Fin K → ℝ) k = (K : ℝ)⁻¹ := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [softmaxTemp_def]
  simpa [Fintype.card_fin] using
    Finset.softmax_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin K)).Nonempty) 0 k

/-- Cross-entropy loss $\ell(p, y) = -\log p_y$ for a probability vector `p` and target `y`. -/
def crossEntropyLoss (p : Fin K → ℝ) (y : Fin K) : ℝ :=
  -Real.log (p y)

theorem crossEntropyLoss_def (p : Fin K → ℝ) (y : Fin K) :
    crossEntropyLoss p y = -Real.log (p y) := by
  unfold crossEntropyLoss
  rfl

@[simp, grind =]
theorem crossEntropyLoss_apply (p : Fin K → ℝ) (y : Fin K) :
    crossEntropyLoss p y = -Real.log (p y) := by
  unfold crossEntropyLoss
  rfl

/-- Composite cross-entropy loss of logit vector `z` at temperature `T` and target `y`. -/
def logitsCrossEntropy (T : ℝ) (y : Fin K) (z : Fin K → ℝ) : ℝ :=
  crossEntropyLoss (softmaxTemp T z) y

theorem logitsCrossEntropy_def (T : ℝ) (y : Fin K) (z : Fin K → ℝ) :
    logitsCrossEntropy T y z = -Real.log (softmaxTemp T z y) := by
  unfold logitsCrossEntropy
  rw [crossEntropyLoss_def]

@[simp, grind =]
theorem logitsCrossEntropy_apply (T : ℝ) (y : Fin K) (z : Fin K → ℝ) :
    logitsCrossEntropy T y z = -Real.log (softmaxTemp T z y) := by
  rw [logitsCrossEntropy_def]

theorem logitsCrossEntropy_eq_logSumExp_sub (hK : 0 < K) (T : ℝ) (y : Fin K) (z : Fin K → ℝ) :
    logitsCrossEntropy T y z =
      (Finset.univ : Finset (Fin K)).logSumExp (fun c ↦ z c / T) - z y / T := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [logitsCrossEntropy_apply, softmaxTemp_def,
    Finset.log_softmax Finset.univ_nonempty (fun c ↦ z c / T) y]
  ring

theorem logitsCrossEntropy_smul_eq {c T : ℝ} (hc : c ≠ 0) (y : Fin K) (z : Fin K → ℝ) :
    logitsCrossEntropy (c * T) y (c • z) = logitsCrossEntropy T y z := by
  simp only [logitsCrossEntropy_apply, softmaxTemp_smul_eq hc]

end SoftmaxCrossEntropy

/-! ### 2. Positive Homogeneity -/

section Homogeneity

/-- A map `f : E → F` between real vector spaces is positively `L`-homogeneous if
`f (α • θ) = α ^ L • f θ` for all `α > 0` and all `θ : E`. -/
def IsHomogeneous {E F : Type*} [SMul ℝ E] [SMul ℝ F] (L : ℕ) (f : E → F) : Prop :=
  ∀ ⦃α : ℝ⦄, 0 < α → ∀ θ : E, f (α • θ) = (α ^ L) • f θ

theorem isHomogeneous_def {E F : Type*} [SMul ℝ E] [SMul ℝ F] (L : ℕ) (f : E → F) :
    IsHomogeneous L f = (∀ ⦃α : ℝ⦄, 0 < α → ∀ θ : E, f (α • θ) = (α ^ L) • f θ) := by
  unfold IsHomogeneous
  rfl

@[simp, grind =]
theorem isHomogeneous_iff {E F : Type*} [SMul ℝ E] [SMul ℝ F] (L : ℕ) (f : E → F) :
    IsHomogeneous L f ↔ ∀ ⦃α : ℝ⦄, 0 < α → ∀ θ : E, f (α • θ) = (α ^ L) • f θ := by
  unfold IsHomogeneous
  rfl

end Homogeneity

/-! ### 3. Positive Curvature of Symmetric Matrices -/

section PositiveCurvature

variable {n : Type*} [Fintype n]

/-- Positive curvature $\mathrm{Tr}(H) / \|H\|_F$ of a square real matrix `H` using the
canonical Frobenius norm `Matrix.frobeniusNormedAddCommGroup`. Evaluates to `0` when `H = 0`. -/
def positiveCurvature (H : Matrix n n ℝ) : ℝ :=
  H.trace / ‖H‖

theorem positiveCurvature_def (H : Matrix n n ℝ) :
    positiveCurvature H = H.trace / ‖H‖ := by
  unfold positiveCurvature
  rfl

@[simp, grind =]
theorem positiveCurvature_zero : positiveCurvature (0 : Matrix n n ℝ) = 0 := by
  simp [positiveCurvature_def]

theorem frobenius_norm_sq_eq_trace_transpose_mul (H : Matrix n n ℝ) :
    ‖H‖ ^ 2 = (Hᵀ * H).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem frobenius_norm_eq_sqrt_trace_mul_of_isHermitian {H : Matrix n n ℝ}
    (hH : H.IsHermitian) :
    ‖H‖ = Real.sqrt (H * H).trace := by
  have hsq : ‖H‖ ^ 2 = (H * H).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg H)]

theorem positiveCurvature_eq_trace_div_sqrt_trace_sq {H : Matrix n n ℝ}
    (hH : H.IsHermitian) :
    positiveCurvature H = H.trace / Real.sqrt (H * H).trace := by
  rw [positiveCurvature_def, frobenius_norm_eq_sqrt_trace_mul_of_isHermitian hH]

theorem sq_positiveCurvature_eq_effectiveRank {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    positiveCurvature H ^ 2 = Matrix.effectiveRank H := by
  rw [positiveCurvature_eq_trace_div_sqrt_trace_sq hH, Matrix.effectiveRank_def, div_pow,
    Real.sq_sqrt]
  have hsq : ‖H‖ ^ 2 = (H * H).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  rw [← hsq]
  exact sq_nonneg _

theorem positiveCurvature_smul_pos {c : ℝ} (hc : 0 < c) (H : Matrix n n ℝ) :
    positiveCurvature (c • H) = positiveCurvature H := by
  rw [positiveCurvature_def, positiveCurvature_def, Matrix.trace_smul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

theorem positiveCurvature_unitary_conj [DecidableEq n] {Q H : Matrix n n ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup n ℝ) :
    positiveCurvature (Q * H * Qᵀ) = positiveCurvature H := by
  have hQ' : Qᵀ * Q = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hnorm : ‖Q * H * Qᵀ‖ = ‖H‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_norm_unitary_conj ⟨Q, hQ⟩ H
  rw [positiveCurvature_def, positiveCurvature_def, hnorm, Matrix.trace_mul_cycle, hQ',
    Matrix.one_mul]

theorem positiveCurvature_orth_conj [DecidableEq n] {Q H : Matrix n n ℝ}
    (hQTQ : Qᵀ * Q = 1) :
    positiveCurvature (Qᵀ * H * Q) = positiveCurvature H := by
  have hQmem : Qᵀ ∈ Matrix.unitaryGroup n ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hQTQ
  simpa only [Matrix.transpose_transpose] using positiveCurvature_unitary_conj (H := H) hQmem

theorem positiveCurvature_eq_sum_div_sqrt_sum_sq_eigenvalues [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    positiveCurvature H =
      (∑ i : n, hH.eigenvalues i) / Real.sqrt (∑ i : n, hH.eigenvalues i ^ 2) := by
  rw [positiveCurvature_eq_trace_div_sqrt_trace_sq hH, hH.trace_eq_sum_eigenvalues]
  congr 2
  have hspec := hH.spectral_theorem
  have hmul : H * H = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
    rw [map_mul, ← hspec]
  rw [hmul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [sq]

theorem positiveCurvature_nonneg_of_posSemidef {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 ≤ positiveCurvature H :=
  div_nonneg hH.trace_nonneg (norm_nonneg _)

/-- For any nonzero real positive-semidefinite matrix `H`, its positive curvature satisfies
`1 ≤ positiveCurvature H ≤ √(H.rank)`. -/
theorem positiveCurvature_posSemidef_bounds {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (hHne : H ≠ 0) :
    1 ≤ positiveCurvature H ∧ positiveCurvature H ≤ Real.sqrt (H.rank : ℝ) := by
  classical
  have htr_pos : 0 < H.trace := by
    refine hH.trace_nonneg.lt_of_ne' fun h0 ↦ ?_
    exact hHne ((Matrix.PosSemidef.trace_eq_zero_iff hH).mp h0)
  have hpc_nn : 0 ≤ positiveCurvature H := positiveCurvature_nonneg_of_posSemidef hH
  have hsq : positiveCurvature H ^ 2 = Matrix.effectiveRank H :=
    sq_positiveCurvature_eq_effectiveRank hH.isHermitian
  have hone_sq : (1 : ℝ) ^ 2 ≤ positiveCurvature H ^ 2 := by
    rw [one_pow, hsq]
    exact hH.one_le_effectiveRank htr_pos
  have hrank_sq : positiveCurvature H ^ 2 ≤ (H.rank : ℝ) := by
    rw [hsq]
    exact hH.effectiveRank_le_rank
  refine ⟨?_, ?_⟩
  · nlinarith [hpc_nn]
  · exact Real.le_sqrt_of_sq_le hrank_sq

end PositiveCurvature

/-! ### 4. Centered Covariance Matrix `diag(p) - p p^T` and `Γ_p` -/

section SimplexCenteredCov

variable {K : ℕ}

/-- The matrix $\mathrm{diag}(p) - p p^\top \in \mathbb{R}^{K \times K}$ appearing as the
logit Hessian of cross-entropy and in the Gauss–Newton G-term. -/
def simplexCenteredCov (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal p - Matrix.vecMulVec p p

theorem simplexCenteredCov_def (p : Fin K → ℝ) :
    simplexCenteredCov p = Matrix.diagonal p - Matrix.vecMulVec p p := by
  unfold simplexCenteredCov
  rfl

@[simp, grind =]
theorem simplexCenteredCov_apply (p : Fin K → ℝ) (i j : Fin K) :
    simplexCenteredCov p i j = (if i = j then p i else 0) - p i * p j := by
  rw [simplexCenteredCov_def]
  simp [Matrix.diagonal_apply, Matrix.vecMulVec_apply]

theorem simplexCenteredCov_isSymm (p : Fin K → ℝ) : (simplexCenteredCov p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, simplexCenteredCov_apply, simplexCenteredCov_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, mul_comm]

theorem simplexCenteredCov_isHermitian (p : Fin K → ℝ) : (simplexCenteredCov p).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, simplexCenteredCov_apply, simplexCenteredCov_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, mul_comm]

theorem trace_simplexCenteredCov (p : Fin K → ℝ) :
    (simplexCenteredCov p).trace = ∑ k : Fin K, p k - ∑ k : Fin K, p k ^ 2 := by
  simp [simplexCenteredCov_def, Matrix.trace, Matrix.vecMulVec_apply, sq, Finset.sum_sub_distrib]

theorem trace_simplexCenteredCov_of_sum_eq_one {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    (simplexCenteredCov p).trace = 1 - ∑ k : Fin K, p k ^ 2 := by
  rw [trace_simplexCenteredCov, hp]

theorem simplexCenteredCov_posSemidef_of_sum_le_one {p : Fin K → ℝ}
    (hp_nn : ∀ k : Fin K, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k ≤ 1) :
    (simplexCenteredCov p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (simplexCenteredCov_isHermitian p)
    fun v ↦ ?_
  rw [star_trivial]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun k ↦ Real.sqrt (p k)) (fun k ↦ Real.sqrt (p k) * v k)
  have h1 : (∑ k : Fin K, Real.sqrt (p k) * (Real.sqrt (p k) * v k)) ^ 2 =
      (∑ k : Fin K, p k * v k) ^ 2 := by
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nn k)]
  have h2 : ∑ k : Fin K, Real.sqrt (p k) ^ 2 = ∑ k : Fin K, p k :=
    Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hp_nn k)
  have h3 : ∑ k : Fin K, (Real.sqrt (p k) * v k) ^ 2 = ∑ k : Fin K, p k * v k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hp_nn k)]
  rw [h1, h2, h3] at hcs
  have hquad : v ⬝ᵥ (simplexCenteredCov p) *ᵥ v =
      ∑ k : Fin K, p k * v k ^ 2 - (∑ k : Fin K, p k * v k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, simplexCenteredCov_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
      ring
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hsum_v2_nn : 0 ≤ ∑ k : Fin K, p k * v k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  have hle : (∑ k : Fin K, p k * v k) ^ 2 ≤ ∑ k : Fin K, p k * v k ^ 2 :=
    hcs.trans (mul_le_of_le_one_left hsum_v2_nn hp_sum)
  linarith

theorem simplexCenteredCov_posSemidef {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p) :
    (simplexCenteredCov p).PosSemidef :=
  simplexCenteredCov_posSemidef_of_sum_le_one (fun k ↦ hp.1 k (Finset.mem_univ k)) hp.2.le

theorem simplexCenteredCov_mulVec_one {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    simplexCenteredCov p *ᵥ (1 : Fin K → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, simplexCenteredCov_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, hp, mul_one, sub_self]

theorem rank_simplexCenteredCov_le (hK : 0 < K) {p : Fin K → ℝ} (hp : ∑ k : Fin K, p k = 1) :
    (simplexCenteredCov p).rank ≤ K - 1 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  have hker : (1 : Fin K → ℝ) ∈ LinearMap.ker (simplexCenteredCov p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact simplexCenteredCov_mulVec_one hp
  have h1ne : (1 : Fin K → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hK⟩
    simp at this
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (simplexCenteredCov p).mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, hker⟩, by simp [h1ne]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (simplexCenteredCov p).mulVecLin
  rw [Module.finrank_fin_fun] at hrk
  have hr_eq : (simplexCenteredCov p).rank =
      Module.finrank ℝ (LinearMap.range (simplexCenteredCov p).mulVecLin) := by
    rw [Matrix.rank_eq_finrank_range_toLin (simplexCenteredCov p)
      (Pi.basisFun ℝ (Fin K)) (Pi.basisFun ℝ (Fin K)),
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  omega

@[simp]
theorem simplexCenteredCov_oneHot (c : Fin K) :
    simplexCenteredCov (Pi.single c (1 : ℝ)) = 0 := by
  ext i j
  simp only [simplexCenteredCov_apply, Pi.single_apply, Matrix.zero_apply]
  by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj, Ne.symm]

theorem trace_simplexCenteredCov_pos_of_ne_oneHot {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (hne : ∀ c : Fin K, p ≠ Pi.single c 1) :
    0 < (simplexCenteredCov p).trace := by
  have htr : (simplexCenteredCov p).trace = ∑ k : Fin K, p k * (1 - p k) := by
    rw [trace_simplexCenteredCov]
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
  have hp_le : ∀ k : Fin K, p k ≤ 1 := fun k ↦ by
    have := Finset.single_le_sum (fun j hj ↦ hp.1 j hj) (Finset.mem_univ k)
    linarith [hp.2]
  have hterm_nn : ∀ k : Fin K, 0 ≤ p k * (1 - p k) := fun k ↦
    mul_nonneg (hp.1 k (Finset.mem_univ k)) (sub_nonneg.mpr (hp_le k))
  have hnn : 0 ≤ (simplexCenteredCov p).trace := htr ▸ Finset.sum_nonneg fun k _ ↦ hterm_nn k
  refine hnn.lt_of_ne' fun h0 ↦ ?_
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k] at h0
  have hex : ∃ c : Fin K, p c = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ k : Fin K, p k = 0 := fun k ↦ by
      rcases mul_eq_zero.mp (h0 k (Finset.mem_univ k)) with hk0 | hk1
      · exact hk0
      · exfalso; exact hnone k (by linarith)
    have hsum0 : ∑ k : Fin K, p k = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
    linarith [hp.2]
  obtain ⟨c, hpc⟩ := hex
  apply hne c
  ext k
  by_cases hk : k = c
  · simp [hk, hpc]
  · have hsum2 : p c + p k ≤ ∑ j : Fin K, p j := by
      have hsub : ({c, k} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      simpa [Finset.sum_pair (Ne.symm hk)] using
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hp.1 j hj
    have hpk0 : p k ≤ 0 := by linarith [hp.2, hpc]
    have hpk_ge := hp.1 k (Finset.mem_univ k)
    simp [hk, le_antisymm hpk0 hpk_ge]

theorem simplexCenteredCov_ne_zero_of_ne_oneHot {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (hne : ∀ c : Fin K, p ≠ Pi.single c 1) :
    simplexCenteredCov p ≠ 0 := by
  intro h0
  have htr := trace_simplexCenteredCov_pos_of_ne_oneHot hp hne
  rw [h0, Matrix.trace_zero] at htr
  exact lt_irrefl 0 htr

/-- Positive curvature $\Gamma_p := \mathrm{Tr}(\mathrm{diag}(p)-pp^\top) /
\|\mathrm{diag}(p)-pp^\top\|_F$ of the softmax covariance matrix. -/
def gammaP (p : Fin K → ℝ) : ℝ :=
  positiveCurvature (simplexCenteredCov p)

theorem gammaP_def (p : Fin K → ℝ) :
    gammaP p = positiveCurvature (simplexCenteredCov p) := by
  unfold gammaP
  rfl

/-- For any non-one-hot probability vector `p` over `K` classes, `1 ≤ Γ_p ≤ √(K - 1)`. -/
theorem gammaP_bounds (hK : 0 < K) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (hne : ∀ c : Fin K, p ≠ Pi.single c 1) :
    1 ≤ gammaP p ∧ gammaP p ≤ Real.sqrt ((K - 1 : ℕ) : ℝ) := by
  have hpsd := simplexCenteredCov_posSemidef hp
  have hne0 := simplexCenteredCov_ne_zero_of_ne_oneHot hp hne
  have hbd := positiveCurvature_posSemidef_bounds hpsd hne0
  have hrk : ((simplexCenteredCov p).rank : ℝ) ≤ ((K - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (rank_simplexCenteredCov_le hK hp.2)
  exact ⟨hbd.1, hbd.2.trans (Real.sqrt_le_sqrt hrk)⟩

theorem simplexCenteredCov_uniform_mul_self (K : ℕ) :
    let u : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
    simplexCenteredCov u * simplexCenteredCov u = (K : ℝ)⁻¹ • simplexCenteredCov u := by
  by_cases hK : K = 0
  · subst hK; ext i; exact Fin.elim0 i
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  ext i j
  simp only [Matrix.mul_apply, simplexCenteredCov_apply, Matrix.smul_apply, smul_eq_mul]
  have hconst : ∑ k : Fin K,
      ((if i = k then (K : ℝ)⁻¹ else 0) - (K : ℝ)⁻¹ * (K : ℝ)⁻¹) *
        ((if k = j then (K : ℝ)⁻¹ else 0) - (K : ℝ)⁻¹ * (K : ℝ)⁻¹) =
      (if i = j then (K : ℝ)⁻¹ * (K : ℝ)⁻¹ else 0) -
        (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K : ℝ)⁻¹ := by
    simp only [sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [hKpos]
      ring
    · simp only [hij, ↓reduceIte]
      field_simp [hKpos]
      ring
  rw [hconst]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- For the uniform distribution $p_k = 1/K$ over $K \ge 2$ classes, $\Gamma_p = \sqrt{K - 1}$. -/
theorem gammaP_uniform {K : ℕ} (hK : 2 ≤ K) :
    gammaP (fun _ : Fin K ↦ (K : ℝ)⁻¹) = Real.sqrt ((K - 1 : ℕ) : ℝ) := by
  set u : Fin K → ℝ := fun _ ↦ (K : ℝ)⁻¹
  have hKpos : (0 : ℝ) < K := by positivity
  have htr : (simplexCenteredCov u).trace = ((K - 1 : ℕ) : ℝ) / K := by
    rw [trace_simplexCenteredCov]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp [hKpos.ne']
  have hAA : (simplexCenteredCov u * simplexCenteredCov u).trace =
      (K : ℝ)⁻¹ * (((K - 1 : ℕ) : ℝ) / K) := by
    rw [simplexCenteredCov_uniform_mul_self K, Matrix.trace_smul, smul_eq_mul, htr]
  have hsq : gammaP u ^ 2 = ((K - 1 : ℕ) : ℝ) := by
    rw [gammaP_def, sq_positiveCurvature_eq_effectiveRank (simplexCenteredCov_isHermitian u),
      Matrix.effectiveRank_def, htr, hAA]
    have hK1ne : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hKpos.ne', hK1ne]
  have htr_nn : 0 ≤ (simplexCenteredCov u).trace := by rw [htr]; positivity
  have hpc_nn : 0 ≤ gammaP u := div_nonneg htr_nn (norm_nonneg _)
  rw [← Real.sqrt_sq hpc_nn, hsq]

/-- Exact rational expression `\eqref{Eq:Gamma_sq}` for $\Gamma_p^2$ in terms of coordinates
$p_k$. -/
theorem gammaP_sq_eq (p : Fin K → ℝ) :
    gammaP p ^ 2 =
      (∑ k : Fin K, p k - ∑ k : Fin K, p k ^ 2) ^ 2 /
        (∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
          ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2) := by
  rw [gammaP_def, positiveCurvature_def, div_pow, trace_simplexCenteredCov]
  have hnorm_sq : ‖simplexCenteredCov p‖ ^ 2 =
      ∑ k : Fin K, (p k - p k ^ 2) ^ 2 +
        ∑ k : Fin K, ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 := by
    have hsq : ‖simplexCenteredCov p‖ ^ 2 =
        ∑ k : Fin K, ∑ c : Fin K, (simplexCenteredCov p k c) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [← sq]
    rw [hsq]
    have hrow : ∀ k : Fin K,
        ∑ c : Fin K, (simplexCenteredCov p k c) ^ 2 =
          (p k - p k ^ 2) ^ 2 + ∑ c ∈ Finset.univ.erase k, p k ^ 2 * p c ^ 2 := fun k ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp [simplexCenteredCov_apply, sq]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hck : k ≠ c := (Finset.mem_erase.mp hc).1.symm
        simp [simplexCenteredCov_apply, hck, mul_pow]
    simp_rw [hrow, Finset.sum_add_distrib]
  rw [hnorm_sq]

end SimplexCenteredCov

end Papers.arxiv_2402_03579
