module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Space-Variant Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2404.16900 (v1),
   https://arxiv.org/abs/2404.16900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2404_16900.Model

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Reconstructor Composition, Elastic Loss, and Chambolle–Pock Solver

Formalization of the two-stage reconstructor pipeline, elastic training loss
(`2d_psireconstructors.tex`, `fig:GraphicalAbstract`), and the Chambolle–Pock primal–dual hybrid
gradient solver (`3_Algorithms.tex`) for the space-variant weighted Total Variation model under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `3_Algorithms.tex`, the derived conjugate and proximal formulas contain typographical slips
(a $3/2$ factor in $F_1^*$, elementwise $q \le \lambda w$ and $|D \bar{x}|$ in $F_2^*$ and
Algorithm 1, and $+M^T z$ in the primal–dual gap). This module formalizes the mathematically
exact conjugates, proximal operators, dual-first Algorithm 1 updates, primal–dual gap, saddle
existence via Fenchel–Rockafellar duality, and global convergence under
$\tau \sigma \|M\|^2 < 1$.

## Main declarations

- Reconstructors and elastic loss: `composedReconstructor`, `elasticLoss`, `elasticLoss_nonneg`,
  `elasticLoss_zero`, `elasticLoss_one`, `elasticLoss_eq_zero_iff`,
  `elasticLoss_composedReconstructor`.
- Split operators and potentials: `DualVec`, `dualGradIso`, `stackedOp`, `stackedGradOp`,
  `norm_stackedOp_eq_norm_stackedGradOp`, `stackedOp_adjoint_apply`, `G_primal`, `F₁_fidelity`,
  `F₂_weightedTV`, `F_dual`, `nonposCone`, `dualTVBall`.
- Conjugates and proximal maps: `fenchelConjugate_G_primal`, `proximalOp_G_primal`,
  `fenchelConjugate_F₁_fidelity`, `proximalOp_fenchelConjugate_F₁_fidelity`,
  `fenchelConjugate_F₂_weightedTV`, `proximalOp_fenchelConjugate_F₂_weightedTV`,
  `fenchelConjugate_F_dual`, `proximalOp_fenchelConjugate_F_dual`.
- Algorithm 1, primal–dual gap, and convergence: `cpGeneralStep`, `cpAlgoStep`, `cpAlgoIter`,
  `cpAlgoIter_eq_chambollePockDualFirstIter`, `primalDualGap`, `primalDualGap_nonneg`,
  `primalDualGap_eq_zero_iff_mem_zeroSet`, `exists_saddle_of_mem_minSet`,
  `tendsto_cpAlgoIter_of_nonempty_minSet`, `tendsto_cpAlgoIter_of_ker_eq_bot`,
  `tendsto_cpAlgoIter_of_stackedGradOp_step`, `tendsto_cpAlgoIter_spaceVariant`.

## Source correspondence

- `2d_psireconstructors.tex` (`fig:GraphicalAbstract`)
- `3_Algorithms.tex`

## Formalization Notes

See `README.md#formalization-notes` (Items 2–4: exact quadratic conjugate factor $1/2$ and
$1 + \sigma$ denominator in $F_1^*$, Euclidean block-ball conjugate/projection and signed gradient
in $F_2^*$ and `algo1`, and negated adjoint $-\mathbf{M}^T \mathbf{z}$ in `eq:primal_dual_gap`).
-/

public section

namespace Papers.arxiv_2404_16900

open Filter Metric MonotoneOperator Optimization Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Two-Stage Reconstructors and Elastic Training Loss -/

section ElasticLoss

/-- Composition $\Psi(\mathbf{y}^\delta) = \Psi_2(\Psi_1(\mathbf{y}^\delta))$ of a baseline
sinogram-to-image reconstructor $\Psi_1$ and an image-enhancement operator $\Psi_2$. -/
def composedReconstructor {m n : ℕ} (Psi₁ : SinoVec m → ImageVec n)
    (Psi₂ : ImageVec n → ImageVec n) : SinoVec m → ImageVec n :=
  Psi₂ ∘ Psi₁

/-- Evaluation formula for `composedReconstructor`. -/
@[simp, grind =]
theorem composedReconstructor_apply {m n : ℕ} (Psi₁ : SinoVec m → ImageVec n)
    (Psi₂ : ImageVec n → ImageVec n) (y : SinoVec m) :
    composedReconstructor Psi₁ Psi₂ y = Psi₂ (Psi₁ y) := (rfl)

/-- The **elastic training loss**:
$\sum_{j=1}^M \bigl(\alpha \| |\mathbf{D}\mathbf{x}_j^{GT}| -
|\mathbf{D}\Psi_\Theta(\mathbf{y}_j^\delta)| \|_2^2 +
(1 - \alpha) \| \mathbf{x}_j^{GT} - \Psi_\Theta(\mathbf{y}_j^\delta) \|_2^2\bigr)$. -/
noncomputable def elasticLoss {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (alpha : ℝ)
    (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) : ℝ :=
  ∑ j : Fin M,
    (alpha * ‖gradMag Dh Dv (xGT j) - gradMag Dh Dv (PsiTheta theta (y j))‖ ^ 2 +
      (1 - alpha) * ‖xGT j - PsiTheta theta (y j)‖ ^ 2)

/-- Pointwise evaluation formula for `elasticLoss`. -/
@[simp, grind =]
theorem elasticLoss_apply {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (alpha : ℝ)
    (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) :
    elasticLoss Dh Dv alpha xGT y PsiTheta theta =
      ∑ j : Fin M,
        (alpha * ‖gradMag Dh Dv (xGT j) - gradMag Dh Dv (PsiTheta theta (y j))‖ ^ 2 +
          (1 - alpha) * ‖xGT j - PsiTheta theta (y j)‖ ^ 2) := (rfl)

/-- For $\alpha \in [0, 1]$, `elasticLoss` is nonnegative. -/
theorem elasticLoss_nonneg {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {alpha : ℝ} (hα : alpha ∈ Set.Icc (0 : ℝ) 1)
    (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) :
    0 ≤ elasticLoss Dh Dv alpha xGT y PsiTheta theta := by
  rw [elasticLoss_apply]
  exact Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg hα.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg _))

/-- At $\alpha = 0$, `elasticLoss` reduces to pure image-space squared error. -/
theorem elasticLoss_zero {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) :
    elasticLoss Dh Dv 0 xGT y PsiTheta theta =
      ∑ j : Fin M, ‖xGT j - PsiTheta theta (y j)‖ ^ 2 := by
  simp

/-- At $\alpha = 1$, `elasticLoss` reduces to pure gradient-magnitude squared error. -/
theorem elasticLoss_one {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) :
    elasticLoss Dh Dv 1 xGT y PsiTheta theta =
      ∑ j : Fin M, ‖gradMag Dh Dv (xGT j) - gradMag Dh Dv (PsiTheta theta (y j))‖ ^ 2 := by
  simp

/-- For $\alpha \in (0, 1)$, `elasticLoss` vanishes if and only if
$\Psi_\Theta(\mathbf{y}_j^\delta) = \mathbf{x}_j^{GT}$ for all $j$. -/
theorem elasticLoss_eq_zero_iff {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {alpha : ℝ} (hα : alpha ∈ Set.Ioo (0 : ℝ) 1)
    (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (PsiTheta : Θ → SinoVec m → ImageVec n) (theta : Θ) :
    elasticLoss Dh Dv alpha xGT y PsiTheta theta = 0 ↔
      ∀ j : Fin M, PsiTheta theta (y j) = xGT j := by
  rw [elasticLoss_apply, Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h j ↦ ?_, fun h j _ ↦ by simp [h j]⟩
    have hj := h j (Finset.mem_univ j)
    have h1 : 0 ≤ alpha * ‖gradMag Dh Dv (xGT j) - gradMag Dh Dv (PsiTheta theta (y j))‖ ^ 2 :=
      mul_nonneg hα.1.le (sq_nonneg _)
    have h2 : 0 ≤ (1 - alpha) * ‖xGT j - PsiTheta theta (y j)‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hα.2.le) (sq_nonneg _)
    have hsq0 : ‖xGT j - PsiTheta theta (y j)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (sub_pos.mpr hα.2).ne'
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  · intro j _
    exact add_nonneg (mul_nonneg hα.1.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hα.2.le) (sq_nonneg _))

/-- Evaluation of `elasticLoss` on a composed reconstructor $\Psi_\Theta \circ \Psi_1$. -/
theorem elasticLoss_composedReconstructor {m n M : ℕ} {Θ : Type*}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (alpha : ℝ)
    (xGT : Fin M → ImageVec n) (y : Fin M → SinoVec m)
    (Psi₁ : SinoVec m → ImageVec n) (Psi₂ : Θ → ImageVec n → ImageVec n) (theta : Θ) :
    elasticLoss Dh Dv alpha xGT y (fun t ↦ composedReconstructor Psi₁ (Psi₂ t)) theta =
      ∑ j : Fin M,
        (alpha * ‖gradMag Dh Dv (xGT j) - gradMag Dh Dv (Psi₂ theta (Psi₁ (y j)))‖ ^ 2 +
          (1 - alpha) * ‖xGT j - Psi₂ theta (Psi₁ (y j))‖ ^ 2) := by
  simp

end ElasticLoss

/-! ### 2. Stacked Operator $\mathbf{M} = [\mathbf{K}; \mathbf{D}]$ and Split Potentials -/

section SplitModel

/-- The canonical Hilbert dual product space $\mathbb{R}^m \times (\mathbb{R}^2)^n$ matching
`gradBlock` and block $\ell_{2,1}$ regularization. -/
abbrev DualVec (m n : ℕ) := WithLp 2 (SinoVec m × BlockGradVec n)

/-- Isometric identification between the flat dual product $\mathbb{R}^m \times \mathbb{R}^{2n}$
and the block-grouped dual space `DualVec m n`. -/
noncomputable def dualGradIso (m n : ℕ) :
    WithLp 2 (SinoVec m × DualGradVec n) ≃ₗᵢ[ℝ] DualVec m n where
  toFun z := WithLp.toLp 2 (z.ofLp.1, dualToBlock n z.ofLp.2)
  invFun z := WithLp.toLp 2 (z.ofLp.1, (dualToBlock n).symm z.ofLp.2)
  left_inv z := by apply WithLp.ofLp_injective; ext <;> simp
  right_inv z := by apply WithLp.ofLp_injective; ext <;> simp
  map_add' z₁ z₂ := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' c z := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp [(dualToBlock n).norm_map]

/-- Evaluation formula for `dualGradIso`. -/
@[simp, grind =]
theorem dualGradIso_apply (m n : ℕ) (z : WithLp 2 (SinoVec m × DualGradVec n)) :
    dualGradIso m n z = WithLp.toLp 2 (z.ofLp.1, dualToBlock n z.ofLp.2) := (rfl)

/-- Inverse evaluation formula for `dualGradIso`. -/
@[simp, grind =]
theorem dualGradIso_symm_apply (m n : ℕ) (z : DualVec m n) :
    (dualGradIso m n).symm z =
      WithLp.toLp 2 (z.ofLp.1, (dualToBlock n).symm z.ofLp.2) := (rfl)

/-- The stacked linear operator $\mathbf{M} = [\mathbf{K}; \mathbf{D}]$ mapping
`ImageVec n` into `DualVec m n`. -/
noncomputable def stackedOp {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) : ImageVec n →L[ℝ] DualVec m n :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SinoVec m) (BlockGradVec n)
  e.symm.toContinuousLinearMap.comp (K.prod (gradBlock Dh Dv))

/-- Evaluation formula for `stackedOp`. -/
@[simp, grind =]
theorem stackedOp_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    stackedOp K Dh Dv x = WithLp.toLp 2 (K x, gradBlock Dh Dv x) := (rfl)

/-- The flat stacked linear operator $\mathbf{M} = [\mathbf{K}; \mathbf{D}]$ mapping
`ImageVec n` into `WithLp 2 (SinoVec m × DualGradVec n)`. -/
noncomputable def stackedGradOp {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    ImageVec n →L[ℝ] WithLp 2 (SinoVec m × DualGradVec n) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SinoVec m) (DualGradVec n)
  e.symm.toContinuousLinearMap.comp (K.prod (grad2D Dh Dv))

/-- Evaluation formula for `stackedGradOp`. -/
@[simp, grind =]
theorem stackedGradOp_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    stackedGradOp K Dh Dv x = WithLp.toLp 2 (K x, grad2D Dh Dv x) := (rfl)

/-- Relating `stackedOp` and `stackedGradOp` via `dualGradIso`. -/
theorem dualGradIso_stackedGradOp {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x : ImageVec n) :
    dualGradIso m n (stackedGradOp K Dh Dv x) = stackedOp K Dh Dv x := by
  rw [dualGradIso_apply, stackedGradOp_apply, stackedOp_apply]; rfl

/-- `stackedOp` and `stackedGradOp` have identical operator norms. -/
theorem norm_stackedOp_eq_norm_stackedGradOp {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    ‖stackedOp K Dh Dv‖ = ‖stackedGradOp K Dh Dv‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← dualGradIso_stackedGradOp K Dh Dv x, (dualGradIso m n).norm_map]
    exact (stackedGradOp K Dh Dv).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [show ‖stackedGradOp K Dh Dv x‖ = ‖stackedOp K Dh Dv x‖ by
      rw [← dualGradIso_stackedGradOp K Dh Dv x, (dualGradIso m n).norm_map]]
    exact (stackedOp K Dh Dv).le_opNorm x

/-- Adjoint formula for `stackedOp`:
$\mathbf{M}^T(\mathbf{p}, \mathbf{q}) = \mathbf{K}^T \mathbf{p} + \mathbf{D}^T \mathbf{q}$. -/
theorem stackedOp_adjoint_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (z : DualVec m n) :
    (stackedOp K Dh Dv).adjoint z =
      K.adjoint z.ofLp.1 + (gradBlock Dh Dv).adjoint z.ofLp.2 := by
  apply ext_inner_left ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    stackedOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp]

/-- Componentwise adjoint formula for `gradBlock`:
$\mathbf{D}^T \mathbf{q} = \mathbf{D}_h^T \mathbf{q}_h + \mathbf{D}_v^T \mathbf{q}_v$. -/
theorem gradBlock_adjoint_apply {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (q : BlockGradVec n) :
    (gradBlock Dh Dv).adjoint q =
      Dh.adjoint (WithLp.toLp 2 (fun i : Fin n ↦ (q.ofLp i).ofLp 0)) +
        Dv.adjoint (WithLp.toLp 2 (fun i : Fin n ↦ (q.ofLp i).ofLp 1)) := by
  apply ext_inner_left ℝ; intro x
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  have hsum : ∀ i : Fin n,
      ⟪(gradBlock Dh Dv x).ofLp i, q.ofLp i⟫_ℝ =
        ⟪(Dh x).ofLp i, (q.ofLp i).ofLp 0⟫_ℝ + ⟪(Dv x).ofLp i, (q.ofLp i).ofLp 1⟫_ℝ := by
    intro i
    rw [PiLp.inner_apply, Fin.sum_univ_two, gradBlock_apply]
    simp [RCLike.inner_apply]
  simp_rw [hsum, Finset.sum_add_distrib]

/-- Explicit split adjoint formula for `stackedOp`. -/
theorem stackedOp_adjoint_eq_components {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (z : DualVec m n) :
    (stackedOp K Dh Dv).adjoint z =
      K.adjoint z.ofLp.1 +
        Dh.adjoint (WithLp.toLp 2 (fun i : Fin n ↦ (z.ofLp.2.ofLp i).ofLp 0)) +
        Dv.adjoint (WithLp.toLp 2 (fun i : Fin n ↦ (z.ofLp.2.ofLp i).ofLp 1)) := by
  rw [stackedOp_adjoint_apply, gradBlock_adjoint_apply, add_assoc]

/-- The primal indicator potential $G(\mathbf{x}) = \iota_{\mathcal{X}}(\mathbf{x})$ on
`ImageVec n`. -/
noncomputable def G_primal (n : ℕ) : ImageVec n → EReal :=
  VariationalAnalysis.charIndicator (nonnegOrthant n)

/-- Definitional unfolding of `G_primal`. -/
theorem G_primal_def (n : ℕ) :
    G_primal n = VariationalAnalysis.charIndicator (nonnegOrthant n) := (rfl)

/-- Pointwise evaluation formula for `G_primal`. -/
@[simp, grind =]
theorem G_primal_apply (n : ℕ) (x : ImageVec n) :
    G_primal n x = VariationalAnalysis.charIndicator (nonnegOrthant n) x := (rfl)

/-- `G_primal n` is proper. -/
theorem isProperPotential_G_primal (n : ℕ) : IsProperPotential (G_primal n) :=
  ⟨fun z ↦ charIndicator_ne_bot (nonnegOrthant n) z, 0, by simp [G_primal_apply]⟩

/-- `G_primal n` has a convex real epigraph. -/
theorem convex_epigraph_G_primal (n : ℕ) :
    Convex ℝ {q : ImageVec n × ℝ | G_primal n q.1 ≤ q.2} := by
  simpa [G_primal_def] using
    (convex_epigraph_charIndicator_iff (E := ImageVec n) (S := nonnegOrthant n)).mpr
      (convex_nonnegOrthant n)

/-- `G_primal n` is lower semicontinuous. -/
theorem lowerSemicontinuous_G_primal (n : ℕ) : LowerSemicontinuous (G_primal n) := by
  simpa [G_primal_def] using
    (lowerSemicontinuous_charIndicator_iff (E := ImageVec n) (S := nonnegOrthant n)).mpr
      (isClosed_nonnegOrthant n)

/-- The fidelity potential $F_1(\mathbf{p}) = \frac{1}{2} \|\mathbf{p} - \mathbf{y}^\delta\|_2^2$
on `SinoVec m`. -/
noncomputable def F₁_fidelity {m : ℕ} (y : SinoVec m) (p : SinoVec m) : EReal :=
  (((1 / 2 : ℝ) * ‖p - y‖ ^ 2 : ℝ) : EReal)

/-- Pointwise evaluation formula for `F₁_fidelity`. -/
@[simp, grind =]
theorem F₁_fidelity_apply {m : ℕ} (y p : SinoVec m) :
    F₁_fidelity y p = (((1 / 2 : ℝ) * ‖p - y‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- `F₁_fidelity y` is proper. -/
theorem isProperPotential_F₁_fidelity {m : ℕ} (y : SinoVec m) :
    IsProperPotential (F₁_fidelity y) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- `F₁_fidelity y` has a convex real epigraph. -/
theorem convex_epigraph_F₁_fidelity {m : ℕ} (y : SinoVec m) :
    Convex ℝ {q : SinoVec m × ℝ | F₁_fidelity y q.1 ≤ q.2} := by
  have hconv : ConvexOn ℝ Set.univ (fun p : SinoVec m ↦ (1 / 2 : ℝ) * ‖p - y‖ ^ 2) := by
    refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hvec : (a • p₁ + b • p₂) - y = a • (p₁ - y) + b • (p₂ - y) := by
      calc (a • p₁ + b • p₂) - y = (a • p₁ + b • p₂) - (a + b) • y := by rw [hab, one_smul]
        _ = a • (p₁ - y) + b • (p₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
    have htri : ‖(a • p₁ + b • p₂) - y‖ ≤ a * ‖p₁ - y‖ + b * ‖p₂ - y‖ := by
      rw [hvec]
      exact (norm_add_le _ _).trans_eq <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖(a • p₁ + b • p₂) - y‖ ^ 2 ≤ a * ‖p₁ - y‖ ^ 2 + b * ‖p₂ - y‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖p₁ - y‖ ^ 2 + b * ‖p₂ - y‖ ^ 2 - (a * ‖p₁ - y‖ + b * ‖p₂ - y‖) ^ 2 =
          a * b * (‖p₁ - y‖ - ‖p₂ - y‖) ^ 2 := by
        linear_combination (a * ‖p₁ - y‖ ^ 2 + b * ‖p₂ - y‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖p₁ - y‖ - ‖p₂ - y‖), mul_nonneg ha hb]
    nlinarith
  convert hconv.convex_epigraph using 1
  ext ⟨p, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, F₁_fidelity_apply, EReal.coe_le_coe_iff]

/-- `F₁_fidelity y` is lower semicontinuous. -/
theorem lowerSemicontinuous_F₁_fidelity {m : ℕ} (y : SinoVec m) :
    LowerSemicontinuous (F₁_fidelity y) :=
  (continuous_coe_real_ereal.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).lowerSemicontinuous

/-- The weighted group-$\ell_{2,1}$ dual potential
$F_2(\mathbf{q}) = \lambda \sum_{i=1}^n w_i \|\mathbf{q}_i\|_2$ on `BlockGradVec n`. -/
noncomputable def F₂_weightedTV {n : ℕ} (lam : ℝ) (w : ImageVec n)
    (q : BlockGradVec n) : EReal :=
  ((lam * ∑ i : Fin n, w.ofLp i * ‖q.ofLp i‖ : ℝ) : EReal)

/-- Pointwise evaluation formula for `F₂_weightedTV`. -/
@[simp, grind =]
theorem F₂_weightedTV_apply {n : ℕ} (lam : ℝ) (w : ImageVec n) (q : BlockGradVec n) :
    F₂_weightedTV lam w q = ((lam * ∑ i : Fin n, w.ofLp i * ‖q.ofLp i‖ : ℝ) : EReal) := (rfl)

/-- `F₂_weightedTV lam w` is proper. -/
theorem isProperPotential_F₂_weightedTV {n : ℕ} (lam : ℝ) (w : ImageVec n) :
    IsProperPotential (F₂_weightedTV lam w) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convexOn_weightedTV_block {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) :
    ConvexOn ℝ Set.univ (fun q : BlockGradVec n ↦ lam * ∑ i : Fin n, w.ofLp i * ‖q.ofLp i‖) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsum : ∑ i : Fin n, w.ofLp i * ‖(a • q₁ + b • q₂).ofLp i‖ ≤
      a * ∑ i : Fin n, w.ofLp i * ‖q₁.ofLp i‖ + b * ∑ i : Fin n, w.ofLp i * ‖q₂.ofLp i‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : ‖(a • q₁ + b • q₂).ofLp i‖ ≤ a * ‖q₁.ofLp i‖ + b * ‖q₂.ofLp i‖ := by
      simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
          norm_add_le (a • q₁.ofLp i) (b • q₂.ofLp i)
    calc w.ofLp i * ‖(a • q₁ + b • q₂).ofLp i‖
        ≤ w.ofLp i * (a * ‖q₁.ofLp i‖ + b * ‖q₂.ofLp i‖) := mul_le_mul_of_nonneg_left htri (hw i)
      _ = a * (w.ofLp i * ‖q₁.ofLp i‖) + b * (w.ofLp i * ‖q₂.ofLp i‖) := by ring
  calc lam * ∑ i : Fin n, w.ofLp i * ‖(a • q₁ + b • q₂).ofLp i‖
      ≤ lam * (a * ∑ i : Fin n, w.ofLp i * ‖q₁.ofLp i‖ +
          b * ∑ i : Fin n, w.ofLp i * ‖q₂.ofLp i‖) := mul_le_mul_of_nonneg_left hsum hlam
    _ = a * (lam * ∑ i : Fin n, w.ofLp i * ‖q₁.ofLp i‖) +
          b * (lam * ∑ i : Fin n, w.ofLp i * ‖q₂.ofLp i‖) := by ring

/-- `F₂_weightedTV lam w` has a convex real epigraph when `0 ≤ lam` and `0 ≤ w_i` for all `i`. -/
theorem convex_epigraph_F₂_weightedTV {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) :
    Convex ℝ {q : BlockGradVec n × ℝ | F₂_weightedTV lam w q.1 ≤ q.2} := by
  convert (convexOn_weightedTV_block hlam hw).convex_epigraph using 1
  ext ⟨q, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, F₂_weightedTV_apply, EReal.coe_le_coe_iff]

/-- `F₂_weightedTV lam w` is lower semicontinuous. -/
theorem lowerSemicontinuous_F₂_weightedTV {n : ℕ} (lam : ℝ) (w : ImageVec n) :
    LowerSemicontinuous (F₂_weightedTV lam w) := by
  have hcont : Continuous fun q : BlockGradVec n ↦
      lam * ∑ i : Fin n, w.ofLp i * ‖q.ofLp i‖ := by
    have hterm : ∀ i : Fin n, Continuous fun q : BlockGradVec n ↦ w.ofLp i * ‖q.ofLp i‖ :=
      fun i ↦ continuous_const.mul (continuous_norm.comp
        ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
    fun_prop
  exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

/-- The composite dual potential $F(\mathbf{p}, \mathbf{q}) = F_1(\mathbf{p}) + F_2(\mathbf{q})$
on `DualVec m n`. -/
noncomputable def F_dual {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (z : DualVec m n) : EReal :=
  F₁_fidelity y z.ofLp.1 + F₂_weightedTV lam w z.ofLp.2

/-- Pointwise evaluation formula for `F_dual`. -/
@[simp, grind =]
theorem F_dual_apply {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m) (z : DualVec m n) :
    F_dual lam w y z = F₁_fidelity y z.ofLp.1 + F₂_weightedTV lam w z.ofLp.2 := (rfl)

/-- Real-valued representation of `F_dual`. -/
theorem F_dual_eq_coe {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m) (z : DualVec m n) :
    F_dual lam w y z =
      (((1 / 2 : ℝ) * ‖z.ofLp.1 - y‖ ^ 2 +
        lam * ∑ i : Fin n, w.ofLp i * ‖z.ofLp.2.ofLp i‖ : ℝ) : EReal) := by
  rw [F_dual_apply, F₁_fidelity_apply, F₂_weightedTV_apply, ← EReal.coe_add]

/-- Continuity of the real-valued functional underlying `F_dual`. -/
theorem continuous_toReal_F_dual {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m) :
    Continuous (fun z : DualVec m n ↦
      (1 / 2 : ℝ) * ‖z.ofLp.1 - y‖ ^ 2 + lam * ∑ i : Fin n, w.ofLp i * ‖z.ofLp.2.ofLp i‖) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SinoVec m) (BlockGradVec n)
  have hz1 : Continuous fun z : DualVec m n ↦ z.ofLp.1 := continuous_fst.comp e.continuous
  have hz2 : Continuous fun z : DualVec m n ↦ z.ofLp.2 := continuous_snd.comp e.continuous
  have hterm : ∀ i : Fin n, Continuous fun z : DualVec m n ↦ w.ofLp i * ‖z.ofLp.2.ofLp i‖ :=
    fun i ↦ continuous_const.mul (continuous_norm.comp
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hz2)))
  fun_prop

/-- `F_dual lam w y` is proper. -/
theorem isProperPotential_F_dual {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m) :
    IsProperPotential (F_dual lam w y) :=
  ⟨fun z ↦ by rw [F_dual_eq_coe]; exact EReal.coe_ne_bot _,
    0, by rw [F_dual_eq_coe]; exact EReal.coe_ne_top _⟩

/-- `F_dual lam w y` has a convex real epigraph when `0 ≤ lam` and `0 ≤ w_i` for all `i`. -/
theorem convex_epigraph_F_dual {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m) :
    Convex ℝ {q : DualVec m n × ℝ | F_dual lam w y q.1 ≤ q.2} := by
  have h1 : ConvexOn ℝ Set.univ (fun z : DualVec m n ↦ (1 / 2 : ℝ) * ‖z.ofLp.1 - y‖ ^ 2) := by
    have hf := convexOn_fidelity (ContinuousLinearMap.id ℝ (SinoVec m)) y
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simpa [fidelity_def] using hf.2 (Set.mem_univ z₁.ofLp.1) (Set.mem_univ z₂.ofLp.1) ha hb hab
  have h2 : ConvexOn ℝ Set.univ
      (fun z : DualVec m n ↦ lam * ∑ i : Fin n, w.ofLp i * ‖z.ofLp.2.ofLp i‖) := by
    have hf := convexOn_weightedTV_block hlam hw
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simpa using hf.2 (Set.mem_univ z₁.ofLp.2) (Set.mem_univ z₂.ofLp.2) ha hb hab
  convert (h1.add h2).convex_epigraph using 1
  ext ⟨z, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Pi.add_apply, F_dual_eq_coe,
    EReal.coe_le_coe_iff]

/-- `F_dual lam w y` is lower semicontinuous. -/
theorem lowerSemicontinuous_F_dual {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m) :
    LowerSemicontinuous (F_dual lam w y) := by
  have heq : F_dual lam w y = fun z : DualVec m n ↦
      (((1 / 2 : ℝ) * ‖z.ofLp.1 - y‖ ^ 2 +
        lam * ∑ i : Fin n, w.ofLp i * ‖z.ofLp.2.ofLp i‖ : ℝ) : EReal) :=
    funext (F_dual_eq_coe lam w y)
  rw [heq]
  exact (continuous_coe_real_ereal.comp (continuous_toReal_F_dual lam w y)).lowerSemicontinuous

/-- `F_dual lam w y (stackedOp K Dh Dv x)` equals `weightedObjective K Dh Dv lam w y x`. -/
theorem F_dual_stackedOp_eq {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) (x : ImageVec n) :
    F_dual lam w y (stackedOp K Dh Dv x) = (weightedObjective K Dh Dv lam w y x : EReal) := by
  rw [F_dual_eq_coe, weightedObjective_def, fidelity_def, weightedTV_def]
  simp only [stackedOp_apply, WithLp.ofLp_toLp]
  have hsum : ∑ i : Fin n, w.ofLp i * ‖(gradBlock Dh Dv x).ofLp i‖ =
      ∑ i : Fin n, w.ofLp i * (gradMag Dh Dv x).ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [gradMag_eq_norm_gradBlock]
  rw [hsum]

/-- **Split objective identification**:
$G(\mathbf{x}) + F(\mathbf{M}\mathbf{x})$ equals `weightedObjective` plus indicator of
`nonnegOrthant n`. -/
theorem G_primal_add_F_dual_stackedOp_eq {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) (x : ImageVec n) :
    G_primal n x + F_dual lam w y (stackedOp K Dh Dv x) =
      (weightedObjective K Dh Dv lam w y x : EReal) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x := by
  rw [G_primal_apply, F_dual_stackedOp_eq, add_comm]

/-- On `nonnegOrthant n`, `G_primal n x + F_dual lam w y (stackedOp K Dh Dv x)` equals
`(weightedObjective K Dh Dv lam w y x : EReal)`. -/
theorem G_primal_add_F_dual_stackedOp_eq_of_mem {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) {x : ImageVec n} (hx : x ∈ nonnegOrthant n) :
    G_primal n x + F_dual lam w y (stackedOp K Dh Dv x) =
      (weightedObjective K Dh Dv lam w y x : EReal) := by
  rw [G_primal_add_F_dual_stackedOp_eq, charIndicator_of_mem hx, add_zero]

/-- Outside `nonnegOrthant n`, `G_primal n x + F_dual lam w y (stackedOp K Dh Dv x)`
equals `⊤`. -/
theorem G_primal_add_F_dual_stackedOp_eq_of_notMem {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n)
    (y : SinoVec m) {x : ImageVec n} (hx : x ∉ nonnegOrthant n) :
    G_primal n x + F_dual lam w y (stackedOp K Dh Dv x) = ⊤ := by
  rw [G_primal_add_F_dual_stackedOp_eq, charIndicator_of_notMem hx,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

end SplitModel

/-! ### 3. Repaired Fenchel Conjugates and Proximal Operators -/

section ConjugatesAndProx

private lemma eq_top_of_forall_coe_lt {x : EReal} (h : ∀ r : ℝ, (r : EReal) < x) : x = ⊤ := by
  cases x with
  | bot => exact absurd (h 0) (by simp)
  | coe a => exact absurd (h (a + 1)) (not_lt.mpr (EReal.coe_le_coe_iff.mpr (lt_add_one a).le))
  | top => rfl

/-- The nonpositive orthant cone $\{ \mathbf{u} \in \mathbb{R}^n \mid \forall i,\, u_i \le 0 \}$,
supporting the conjugate $G^*$ of `G_primal n`. -/
def nonposCone (n : ℕ) : Set (ImageVec n) :=
  {u : ImageVec n | ∀ i : Fin n, u.ofLp i ≤ 0}

/-- Membership characterization for `nonposCone`. -/
@[simp, grind =]
theorem mem_nonposCone_iff {n : ℕ} {u : ImageVec n} :
    u ∈ nonposCone n ↔ ∀ i : Fin n, u.ofLp i ≤ 0 := Iff.rfl

/-- Exact conjugate of `G_primal n`:
$G^*(\mathbf{u}) = \iota_{\{\mathbf{u} \le \mathbf{0}\}}(\mathbf{u})$. -/
theorem fenchelConjugate_G_primal (n : ℕ) (u : ImageVec n) :
    TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n) u =
      VariationalAnalysis.charIndicator (nonposCone n) u := by
  classical
  rw [G_primal_def, fenchelConjugate_charIndicator, supportFun_apply]
  by_cases hu : u ∈ nonposCone n
  · rw [charIndicator_of_mem hu]
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) ?_
    · rw [EReal.coe_nonpos, innerₗ_apply_apply, PiLp.inner_apply]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonpos_of_nonpos_of_nonneg (hu i) (hx i)
    · simpa using
        le_biSup (f := fun x : ImageVec n ↦ ((innerₗ (ImageVec n) x u : ℝ) : EReal))
          (zero_mem_nonnegOrthant n)
  · rw [charIndicator_of_notMem hu, mem_nonposCone_iff] at *
    push Not at hu
    obtain ⟨i₀, hi₀⟩ := hu
    refine eq_top_of_forall_coe_lt fun r ↦ ?_
    let t : ℝ := max 0 ((r + 1) / u.ofLp i₀)
    let x : ImageVec n := WithLp.toLp 2 (Pi.single i₀ t)
    have hx : x ∈ nonnegOrthant n := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [x, hi, t]
    have hinner : innerₗ (ImageVec n) x u = t * u.ofLp i₀ := by
      rw [innerₗ_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i₀]
      · simp [x, mul_comm]
      · intro j _ hj; simp [x, hj]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hgt : r < t * u.ofLp i₀ := by
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 ((r + 1) / u.ofLp i₀)) hi₀.le
      rw [div_mul_cancel₀ _ hi₀.ne'] at h2; linarith
    have hle := le_biSup (f := fun z : ImageVec n ↦ ((innerₗ (ImageVec n) z u : ℝ) : EReal)) hx
    rw [hinner] at hle
    exact (EReal.coe_lt_coe_iff.mpr hgt).trans_le hle

/-- **Exact proximal operator of `G_primal n`**:
$\mathrm{prox}_{\tau G}(\mathbf{x}) = \mathcal{P}_+(\mathbf{x})$ for $\tau > 0$. -/
theorem proximalOp_G_primal {n : ℕ} {τ : ℝ≥0} (hτ : 0 < τ) (x : ImageVec n) :
    VariationalAnalysis.proximalOp (G_primal n) τ x = nonnegProj x := by
  symm
  rw [eq_proximalOp_iff_mem_subdifferential (isProperPotential_G_primal n)
    (convex_epigraph_G_primal n) (lowerSemicontinuous_G_primal n) hτ,
    G_primal_def, mem_subdifferential_charIndicator_iff]
  refine ⟨nonnegProj_mem_nonnegOrthant x, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
  have hmetric := (mem_nearestPts_iff_inner_le_zero_of_convex (convex_nonnegOrthant n)).mp
    (isMetricProj_nonnegOrthant n x)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg τ)) (hmetric.2 z hz)

/-- **Exact Fenchel conjugate of $F_1$**:
$F_1^*(\mathbf{p}) = \langle \mathbf{p}, \mathbf{y}^\delta \rangle +
\frac{1}{2} \|\mathbf{p}\|_2^2$. -/
theorem fenchelConjugate_F₁_fidelity {m : ℕ} (y p : SinoVec m) :
    TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) p =
      ((⟪p, y⟫_ℝ + (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun p' ↦ ?_) ?_
  · rw [F₁_fidelity_apply, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnorm : ‖p' - (y + p)‖ ^ 2 = ‖p' - y‖ ^ 2 - 2 * ⟪p' - y, p⟫_ℝ + ‖p‖ ^ 2 := by
      rw [show p' - (y + p) = (p' - y) - p by abel, norm_sub_sq_real]
    have hinner : ⟪p', p⟫_ℝ = ⟪p' - y, p⟫_ℝ + ⟪p, y⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm y p]; ring
    linarith [sq_nonneg ‖p' - (y + p)‖]
  · have hle := le_iSup
      (fun p' : SinoVec m ↦ (innerₗ (SinoVec m) p' p : EReal) - F₁_fidelity y p') (y + p)
    have hval : innerₗ (SinoVec m) (y + p) p - ((1 / 2 : ℝ) * ‖(y + p) - y‖ ^ 2) =
        ⟪p, y⟫_ℝ + (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      rw [add_sub_cancel_left, innerₗ_apply_apply, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm y p]; ring
    rwa [F₁_fidelity_apply, ← EReal.coe_sub, hval] at hle

/-- **Exact proximal operator of $F_1^*$**:
$\mathrm{prox}_{\sigma F_1^*}(\mathbf{p}) =
\frac{\mathbf{p} - \sigma \mathbf{y}^\delta}{1 + \sigma}$ for $\sigma > 0$. -/
theorem proximalOp_fenchelConjugate_F₁_fidelity {m : ℕ} (y : SinoVec m) {σ : ℝ≥0} (hσ : 0 < σ)
    (p : SinoVec m) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y)) σ p =
      ((1 + (σ : ℝ))⁻¹) • (p - (σ : ℝ) • y) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hreg := fenchelConjugate_innerₗ_regularity (isProperPotential_F₁_fidelity y)
    (convex_epigraph_F₁_fidelity y) (lowerSemicontinuous_F₁_fidelity y)
  symm
  rw [eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
    funext (fenchelConjugate_F₁_fidelity y), TauCeti.mem_subdifferential_coe_iff]
  intro u
  set p' : SinoVec m := ((1 + (σ : ℝ))⁻¹) • (p - (σ : ℝ) • y)
  have h1s : (1 + (σ : ℝ)) ≠ 0 := by positivity
  have hgrad : (σ : ℝ)⁻¹ • (p - p') = y + p' := by
    have hsm : p' + (σ : ℝ) • p' = p - (σ : ℝ) • y := by
      have h1 : (1 + (σ : ℝ)) • p' = p - (σ : ℝ) • y := by
        dsimp only [p']; rw [smul_smul, mul_inv_cancel₀ h1s, one_smul]
      rwa [add_smul, one_smul] at h1
    have hsub : p - p' = (σ : ℝ) • (y + p') := by
      rw [smul_add, show (σ : ℝ) • p' = (p - (σ : ℝ) • y) - p' from eq_sub_of_add_eq' hsm]
      abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
  rw [innerₗ_apply_apply, hgrad, inner_add_right, inner_sub_left, inner_sub_left]
  have hnorm : ‖u‖ ^ 2 = ‖p'‖ ^ 2 + 2 * ⟪u - p', p'⟫_ℝ + ‖u - p'‖ ^ 2 := by
    conv_lhs => rw [show u = p' + (u - p') by abel]
    rw [norm_add_sq_real p' (u - p'), real_inner_comm p' (u - p')]
  rw [inner_sub_left] at hnorm
  linarith [sq_nonneg ‖u - p'‖]

/-- Dual block-Euclidean ball $\{ \mathbf{q} \in (\mathbb{R}^2)^n \mid
\forall i,\, \|\mathbf{q}_i\|_2 \le \lambda w_i \}$ supporting $F_2^*$. -/
def dualTVBall {n : ℕ} (lam : ℝ) (w : ImageVec n) : Set (BlockGradVec n) :=
  {q : BlockGradVec n | ∀ i : Fin n, ‖q.ofLp i‖ ≤ lam * w.ofLp i}

/-- Membership characterization for `dualTVBall`. -/
@[simp, grind =]
theorem mem_dualTVBall_iff {n : ℕ} {lam : ℝ} {w : ImageVec n} {q : BlockGradVec n} :
    q ∈ dualTVBall lam w ↔ ∀ i : Fin n, ‖q.ofLp i‖ ≤ lam * w.ofLp i := Iff.rfl

private lemma block_blowup_term {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) {q : BlockGradVec n}
    {i₀ : Fin n} (hi₀ : lam * w.ofLp i₀ < ‖q.ofLp i₀‖) (r : ℝ) :
    ∃ q' : BlockGradVec n,
      r < innerₗ (BlockGradVec n) q' q - lam * ∑ i : Fin n, w.ofLp i * ‖q'.ofLp i‖ := by
  have hq_pos : 0 < ‖q.ofLp i₀‖ := (mul_nonneg hlam (hw i₀)).trans_lt hi₀
  have hdiff_pos : 0 < ‖q.ofLp i₀‖ - lam * w.ofLp i₀ := sub_pos.mpr hi₀
  let t : ℝ := max 0 ((r + 1) / (‖q.ofLp i₀‖ - lam * w.ofLp i₀))
  let q' : BlockGradVec n := WithLp.toLp 2 (Pi.single i₀ ((t / ‖q.ofLp i₀‖) • q.ofLp i₀))
  have hq'_norm : ‖q'.ofLp i₀‖ = t := by
    simp only [q', Pi.single_eq_same, norm_smul]
    rw [Real.norm_of_nonneg (div_nonneg (le_max_left _ _) hq_pos.le)]
    exact div_mul_cancel₀ t hq_pos.ne'
  have hinner : innerₗ (BlockGradVec n) q' q = t * ‖q.ofLp i₀‖ := by
    rw [innerₗ_apply_apply, PiLp.inner_apply, Finset.sum_eq_single i₀]
    · simp only [q', Pi.single_eq_same, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hq_pos.ne']
    · intro j _ hj; simp [q', hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hpen : lam * ∑ i : Fin n, w.ofLp i * ‖q'.ofLp i‖ = t * (lam * w.ofLp i₀) := by
    rw [Finset.sum_eq_single i₀]
    · rw [hq'_norm]; ring
    · intro j _ hj; simp [q', hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  refine ⟨q', ?_⟩
  rw [hinner, hpen, ← mul_sub]
  have h2 := mul_le_mul_of_nonneg_right
    (le_max_right 0 ((r + 1) / (‖q.ofLp i₀‖ - lam * w.ofLp i₀))) hdiff_pos.le
  rw [div_mul_cancel₀ _ hdiff_pos.ne'] at h2; linarith

/-- **Exact Fenchel conjugate of $F_2$**:
$F_2^*(\mathbf{q}) = \iota_{\{\forall i,\, \|\mathbf{q}_i\|_2 \le \lambda w_i\}}(\mathbf{q})$. -/
theorem fenchelConjugate_F₂_weightedTV {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (q : BlockGradVec n) :
    TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w) q =
      VariationalAnalysis.charIndicator (dualTVBall lam w) q := by
  classical
  rw [TauCeti.fenchelConjugate_apply]
  by_cases hq : q ∈ dualTVBall lam w
  · rw [charIndicator_of_mem hq]
    refine le_antisymm (iSup_le fun q' ↦ ?_)
      (by simpa [F₂_weightedTV_apply] using le_iSup (fun q' : BlockGradVec n ↦
        (innerₗ (BlockGradVec n) q' q : EReal) - F₂_weightedTV lam w q') 0)
    rw [F₂_weightedTV_apply, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos,
      PiLp.inner_apply, Finset.mul_sum, sub_nonpos]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)) |>.trans_eq (by ring)
  · rw [charIndicator_of_notMem hq, mem_dualTVBall_iff] at *
    push Not at hq
    obtain ⟨i₀, hi₀⟩ := hq
    refine eq_top_of_forall_coe_lt fun r ↦ ?_
    obtain ⟨q', hq'⟩ := block_blowup_term hlam hw hi₀ r
    have hle := le_iSup (fun v : BlockGradVec n ↦
      (innerₗ (BlockGradVec n) v q : EReal) - F₂_weightedTV lam w v) q'
    rw [F₂_weightedTV_apply, ← EReal.coe_sub] at hle
    exact (EReal.coe_lt_coe_iff.mpr hq').trans_le hle

private lemma proj_block_ball_mem {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (q : BlockGradVec n) :
    WithLp.toLp 2 (fun i : Fin n ↦
      ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖q.ofLp i‖) • q.ofLp i) ∈ dualTVBall lam w := by
  intro i; simp only
  set r := lam * w.ofLp i
  have hr : 0 ≤ r := mul_nonneg hlam (hw i)
  rcases le_or_gt ‖q.ofLp i‖ r with hle | hlt
  · rw [max_eq_left hle]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [div_self hr0, one_smul]; exact hle
  · have hpos : 0 < ‖q.ofLp i‖ := hr.trans_lt hlt
    rw [max_eq_right hlt.le, norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ _ hpos.ne']

private lemma inner_sub_proj_block_ball_nonpos {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (q z : BlockGradVec n)
    (hz : z ∈ dualTVBall lam w) (i : Fin n) :
    ⟪z.ofLp i - ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖q.ofLp i‖) • q.ofLp i,
      q.ofLp i - ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖q.ofLp i‖) • q.ofLp i⟫_ℝ ≤ 0 := by
  set r := lam * w.ofLp i
  have hr : 0 ≤ r := mul_nonneg hlam (hw i)
  set p := (r / max r ‖q.ofLp i‖) • q.ofLp i
  rcases le_or_gt ‖q.ofLp i‖ r with hle | hlt
  · have hp : p = q.ofLp i := by
      dsimp only [p]; rw [max_eq_left hle]
      by_cases hr0 : r = 0
      · simp [norm_le_zero_iff.mp (hle.trans_eq hr0)]
      · rw [div_self hr0, one_smul]
    rw [hp, sub_self, inner_zero_right]
  · have hpos : 0 < ‖q.ofLp i‖ := hr.trans_lt hlt
    have hmax : max r ‖q.ofLp i‖ = ‖q.ofLp i‖ := max_eq_right hlt.le
    have hq_sub : q.ofLp i - p = (1 - r / ‖q.ofLp i‖) • q.ofLp i := by
      dsimp only [p]; rw [hmax, sub_smul, one_smul]
    have hzp : ⟪z.ofLp i - p, q.ofLp i⟫_ℝ ≤ 0 := by
      dsimp only [p]
      rw [hmax, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcs := real_inner_le_norm (z.ofLp i) (q.ofLp i)
      have hmul := mul_le_mul_of_nonneg_right (hz i) hpos.le
      have hsimp : r / ‖q.ofLp i‖ * ‖q.ofLp i‖ ^ 2 = r * ‖q.ofLp i‖ := by field_simp [hpos.ne']
      linarith
    rw [hq_sub, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ((div_lt_one hpos).mpr hlt)).le hzp

/-- **Exact proximal operator of $F_2^*$**:
$\mathrm{prox}_{\sigma F_2^*}(\mathbf{q})_i =
\frac{\lambda w_i}{\max(\lambda w_i, \|\mathbf{q}_i\|_2)} \mathbf{q}_i$ for $\sigma > 0$. -/
theorem proximalOp_fenchelConjugate_F₂_weightedTV {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) {σ : ℝ≥0} (hσ : 0 < σ)
    (q : BlockGradVec n) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w)) σ q =
      WithLp.toLp 2 (fun i : Fin n ↦
        ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖q.ofLp i‖) • q.ofLp i) := by
  have hreg := fenchelConjugate_innerₗ_regularity (isProperPotential_F₂_weightedTV lam w)
    (convex_epigraph_F₂_weightedTV hlam hw) (lowerSemicontinuous_F₂_weightedTV lam w)
  symm
  rw [eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
    funext (fenchelConjugate_F₂_weightedTV hlam hw), mem_subdifferential_charIndicator_iff]
  refine ⟨proj_block_ball_mem hlam hw q, fun z hz ↦ ?_⟩
  rw [innerₗ_apply_apply, real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg σ)) ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simpa only [WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply] using
    inner_sub_proj_block_ball_nonpos hlam hw q z hz i

/-- **Exact conjugate of the composite dual potential `F_dual`**:
$F^*(\mathbf{p}, \mathbf{q}) = F_1^*(\mathbf{p}) + F_2^*(\mathbf{q})$. -/
theorem fenchelConjugate_F_dual {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m) (z : DualVec m n) :
    TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z =
      TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) z.ofLp.1 +
        TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w) z.ofLp.2 := by
  classical
  set p := z.ofLp.1
  set q := z.ofLp.2
  rw [fenchelConjugate_F₁_fidelity, fenchelConjugate_F₂_weightedTV hlam hw]
  refine le_antisymm ?_ ?_
  · rw [← fenchelConjugate_F₁_fidelity y p, ← fenchelConjugate_F₂_weightedTV hlam hw q]
    refine TauCeti.fenchelConjugate_le (innerₗ (DualVec m n)) fun z' ↦ ?_
    rw [F_dual_apply, F₁_fidelity_apply, F₂_weightedTV_apply, innerₗ_apply_apply,
      WithLp.prod_inner_apply, ← EReal.coe_add, ← EReal.coe_sub]
    have hsplit : (⟪z'.ofLp.1, p⟫_ℝ + ⟪z'.ofLp.2, q⟫_ℝ) -
        ((1 / 2 : ℝ) * ‖z'.ofLp.1 - y‖ ^ 2 +
          lam * ∑ i : Fin n, w.ofLp i * ‖z'.ofLp.2.ofLp i‖) =
        (⟪z'.ofLp.1, p⟫_ℝ - (1 / 2 : ℝ) * ‖z'.ofLp.1 - y‖ ^ 2) +
          (⟪z'.ofLp.2, q⟫_ℝ - lam * ∑ i : Fin n, w.ofLp i * ‖z'.ofLp.2.ofLp i‖) := by ring
    rw [hsplit, EReal.coe_add]
    have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) z'.ofLp.1 p
    have h2 := TauCeti.sub_le_fenchelConjugate (innerₗ (BlockGradVec n))
      (F₂_weightedTV lam w) z'.ofLp.2 q
    rw [F₁_fidelity_apply, innerₗ_apply_apply, ← EReal.coe_sub] at h1
    rw [F₂_weightedTV_apply, innerₗ_apply_apply, ← EReal.coe_sub] at h2
    exact add_le_add h1 h2
  · by_cases hq : q ∈ dualTVBall lam w
    · rw [charIndicator_of_mem hq, add_zero]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)
        (WithLp.toLp 2 (y + p, (0 : BlockGradVec n))) z
      rw [F_dual_eq_coe, innerₗ_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
        ← EReal.coe_sub] at hle
      have hval : (⟪y + p, p⟫_ℝ + ⟪(0 : BlockGradVec n), q⟫_ℝ) -
          ((1 / 2 : ℝ) * ‖(y + p) - y‖ ^ 2 +
            lam * ∑ i : Fin n, w.ofLp i * ‖(0 : BlockGradVec n).ofLp i‖) =
          ⟪p, y⟫_ℝ + (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
        simp only [inner_zero_left, add_zero, add_sub_cancel_left, WithLp.ofLp_zero,
          Pi.zero_apply, norm_zero, mul_zero, Finset.sum_const_zero, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_comm y p]
        ring
      rwa [hval] at hle
    · rw [charIndicator_of_notMem hq, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [mem_dualTVBall_iff] at hq
      push Not at hq
      obtain ⟨i₀, hi₀⟩ := hq
      refine (eq_top_of_forall_coe_lt fun r ↦ ?_).ge
      let c₀ : ℝ := (1 / 2 : ℝ) * ‖(0 : SinoVec m) - y‖ ^ 2
      obtain ⟨q', hq'⟩ := block_blowup_term hlam hw hi₀ (r + c₀)
      let z' : DualVec m n := WithLp.toLp 2 (0, q')
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z' z
      rw [F_dual_eq_coe, innerₗ_apply_apply, WithLp.prod_inner_apply, ← EReal.coe_sub] at hle
      have hval : (⟪z'.ofLp.1, p⟫_ℝ + ⟪z'.ofLp.2, q⟫_ℝ) -
          ((1 / 2 : ℝ) * ‖z'.ofLp.1 - y‖ ^ 2 +
            lam * ∑ i : Fin n, w.ofLp i * ‖z'.ofLp.2.ofLp i‖) =
          (innerₗ (BlockGradVec n) q' q -
            lam * ∑ i : Fin n, w.ofLp i * ‖q'.ofLp i‖) - c₀ := by
        simp only [z', inner_zero_left, zero_add, innerₗ_apply_apply]
        dsimp only [c₀]; ring
      rw [hval] at hle
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle

/-- Closed-form expression for `fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)`. -/
theorem fenchelConjugate_F_dual_explicit {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m) (z : DualVec m n) :
    TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z =
      ((⟪z.ofLp.1, y⟫_ℝ + (1 / 2 : ℝ) * ‖z.ofLp.1‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (dualTVBall lam w) z.ofLp.2 := by
  rw [fenchelConjugate_F_dual hlam hw, fenchelConjugate_F₁_fidelity,
    fenchelConjugate_F₂_weightedTV hlam hw]

/-- Product-separable proximal operator of `F_dual*`. -/
theorem proximalOp_fenchelConjugate_F_dual_eq_prod {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m) {σ : ℝ≥0} (hσ : 0 < σ)
    (z : DualVec m n) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)) σ z =
      WithLp.toLp 2
        (VariationalAnalysis.proximalOp
          (TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y)) σ z.ofLp.1,
         VariationalAnalysis.proximalOp
          (TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w)) σ
          z.ofLp.2) := by
  have hreg := fenchelConjugate_innerₗ_regularity (isProperPotential_F_dual lam w y)
    (convex_epigraph_F_dual hlam hw y) (lowerSemicontinuous_F_dual lam w y)
  have hreg1 := fenchelConjugate_innerₗ_regularity (isProperPotential_F₁_fidelity y)
    (convex_epigraph_F₁_fidelity y) (lowerSemicontinuous_F₁_fidelity y)
  have hreg2 := fenchelConjugate_innerₗ_regularity (isProperPotential_F₂_weightedTV lam w)
    (convex_epigraph_F₂_weightedTV hlam hw) (lowerSemicontinuous_F₂_weightedTV lam w)
  symm
  rw [eq_proximalOp_iff_mem_subdifferential hreg.1 hreg.2.1 hreg.2.2 hσ,
    TauCeti.mem_subdifferential_iff]
  set pNew := VariationalAnalysis.proximalOp
    (TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y)) σ z.ofLp.1
  set qNew := VariationalAnalysis.proximalOp
    (TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w)) σ z.ofLp.2
  have hsub1 := smul_sub_proximalOp_mem_subdifferential hreg1.1 hreg1.2.1 hreg1.2.2 hσ z.ofLp.1
  have hsub2 := smul_sub_proximalOp_mem_subdifferential hreg2.1 hreg2.2.1 hreg2.2.2 hσ z.ofLp.2
  rw [fenchelConjugate_F_dual hlam hw]
  refine ⟨EReal.add_ne_bot_iff.mpr ⟨TauCeti.ne_bot_of_mem_subdifferential _ hsub1,
      TauCeti.ne_bot_of_mem_subdifferential _ hsub2⟩,
    EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential _ hsub1)
      (TauCeti.ne_top_of_mem_subdifferential _ hsub2),
    fun z' ↦ ?_⟩
  rw [fenchelConjugate_F_dual hlam hw, innerₗ_apply_apply, WithLp.prod_inner_apply]
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ (SinoVec m)) hsub1 z'.ofLp.1
  have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ (BlockGradVec n)) hsub2 z'.ofLp.2
  simp only [innerₗ_apply_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd] at h1 h2 ⊢
  calc TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) pNew +
        TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w) qNew +
        (⟪z'.ofLp.1 - pNew, (σ : ℝ)⁻¹ • (z.ofLp.1 - pNew)⟫_ℝ +
          ⟪z'.ofLp.2 - qNew, (σ : ℝ)⁻¹ • (z.ofLp.2 - qNew)⟫_ℝ : ℝ)
      = (TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) pNew +
          ((⟪z'.ofLp.1 - pNew, (σ : ℝ)⁻¹ • (z.ofLp.1 - pNew)⟫_ℝ : ℝ) : EReal)) +
        (TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w) qNew +
          ((⟪z'.ofLp.2 - qNew, (σ : ℝ)⁻¹ • (z.ofLp.2 - qNew)⟫_ℝ : ℝ) : EReal)) := by
        rw [EReal.coe_add]; abel
    _ ≤ TauCeti.fenchelConjugate (innerₗ (SinoVec m)) (F₁_fidelity y) z'.ofLp.1 +
          TauCeti.fenchelConjugate (innerₗ (BlockGradVec n)) (F₂_weightedTV lam w) z'.ofLp.2 :=
        add_le_add h1 h2

/-- Closed-form proximal operator of `F_dual*`. -/
theorem proximalOp_fenchelConjugate_F_dual {m n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m) {σ : ℝ≥0} (hσ : 0 < σ)
    (z : DualVec m n) :
    VariationalAnalysis.proximalOp
        (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)) σ z =
      WithLp.toLp 2
        (((1 + (σ : ℝ))⁻¹) • (z.ofLp.1 - (σ : ℝ) • y),
         WithLp.toLp 2 (fun i : Fin n ↦
          ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖z.ofLp.2.ofLp i‖) • z.ofLp.2.ofLp i)) := by
  rw [proximalOp_fenchelConjugate_F_dual_eq_prod hlam hw y hσ z,
    proximalOp_fenchelConjugate_F₁_fidelity y hσ,
    proximalOp_fenchelConjugate_F₂_weightedTV hlam hw hσ]

end ConjugatesAndProx

/-! ### 4. Repaired Algorithm 1, Primal-Dual Gap, Saddle Existence, and Convergence -/

section AlgorithmAndConvergence

/-- One dual-first Chambolle–Pock primal–dual step with general inertia parameter $\beta \in
\mathbb{R}$ (`\bar{x}^{(k+1)} = x^{(k+1)} + \beta (x^{(k+1)} - x^{(k)})`) on state `(x, xBar, z)`
in `ImageVec n × ImageVec n × DualVec m n`. -/
noncomputable def cpGeneralStep {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ beta : ℝ) (s : ImageVec n × ImageVec n × DualVec m n) :
    ImageVec n × ImageVec n × DualVec m n :=
  let pNew : SinoVec m := (1 + σ)⁻¹ • (s.2.2.ofLp.1 + σ • (K s.2.1 - y))
  let qArg : BlockGradVec n := s.2.2.ofLp.2 + σ • gradBlock Dh Dv s.2.1
  let qNew : BlockGradVec n := WithLp.toLp 2 (fun i : Fin n ↦
    ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖qArg.ofLp i‖) • qArg.ofLp i)
  let xNew : ImageVec n :=
    nonnegProj (s.1 - τ • (K.adjoint pNew + (gradBlock Dh Dv).adjoint qNew))
  (xNew, xNew + beta • (xNew - s.1), WithLp.toLp 2 (pNew, qNew))

/-- Evaluation formula for `cpGeneralStep`. -/
@[simp, grind =]
theorem cpGeneralStep_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ beta : ℝ) (s : ImageVec n × ImageVec n × DualVec m n) :
    cpGeneralStep K Dh Dv lam w y τ σ beta s =
      let pNew : SinoVec m := (1 + σ)⁻¹ • (s.2.2.ofLp.1 + σ • (K s.2.1 - y))
      let qArg : BlockGradVec n := s.2.2.ofLp.2 + σ • gradBlock Dh Dv s.2.1
      let qNew : BlockGradVec n := WithLp.toLp 2 (fun i : Fin n ↦
        ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖qArg.ofLp i‖) • qArg.ofLp i)
      let xNew : ImageVec n :=
        nonnegProj (s.1 - τ • (K.adjoint pNew + (gradBlock Dh Dv).adjoint qNew))
      (xNew, xNew + beta • (xNew - s.1), WithLp.toLp 2 (pNew, qNew)) := (rfl)

/-- One dual-first Chambolle–Pock primal–dual step ($\beta = 1$) on state `(x, xBar, z)` in
`ImageVec n × ImageVec n × DualVec m n`. -/
noncomputable def cpAlgoStep {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (s : ImageVec n × ImageVec n × DualVec m n) :
    ImageVec n × ImageVec n × DualVec m n :=
  let pNew : SinoVec m := (1 + σ)⁻¹ • (s.2.2.ofLp.1 + σ • (K s.2.1 - y))
  let qArg : BlockGradVec n := s.2.2.ofLp.2 + σ • gradBlock Dh Dv s.2.1
  let qNew : BlockGradVec n := WithLp.toLp 2 (fun i : Fin n ↦
    ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖qArg.ofLp i‖) • qArg.ofLp i)
  let xNew : ImageVec n :=
    nonnegProj (s.1 - τ • (K.adjoint pNew + (gradBlock Dh Dv).adjoint qNew))
  (xNew, (2 : ℝ) • xNew - s.1, WithLp.toLp 2 (pNew, qNew))

/-- Evaluation formula for `cpAlgoStep`. -/
@[simp, grind =]
theorem cpAlgoStep_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (s : ImageVec n × ImageVec n × DualVec m n) :
    cpAlgoStep K Dh Dv lam w y τ σ s =
      let pNew : SinoVec m := (1 + σ)⁻¹ • (s.2.2.ofLp.1 + σ • (K s.2.1 - y))
      let qArg : BlockGradVec n := s.2.2.ofLp.2 + σ • gradBlock Dh Dv s.2.1
      let qNew : BlockGradVec n := WithLp.toLp 2 (fun i : Fin n ↦
        ((lam * w.ofLp i) / max (lam * w.ofLp i) ‖qArg.ofLp i‖) • qArg.ofLp i)
      let xNew : ImageVec n :=
        nonnegProj (s.1 - τ • (K.adjoint pNew + (gradBlock Dh Dv).adjoint qNew))
      (xNew, (2 : ℝ) • xNew - s.1, WithLp.toLp 2 (pNew, qNew)) := (rfl)

/-- At inertia $\beta = 1$, `cpGeneralStep` coincides with `cpAlgoStep`. -/
theorem cpGeneralStep_one {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (s : ImageVec n × ImageVec n × DualVec m n) :
    cpGeneralStep K Dh Dv lam w y τ σ 1 s = cpAlgoStep K Dh Dv lam w y τ σ s := by
  rw [cpGeneralStep_apply, cpAlgoStep_apply]
  dsimp only
  congr 1; congr 1
  module

/-- Sequence of dual-first Chambolle–Pock primal–dual iterates initialized at
`(x₀, x₀, (p₀, q₀))`. -/
noncomputable def cpAlgoIter {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) (k : ℕ) :
    ImageVec n × ImageVec n × DualVec m n :=
  (cpAlgoStep K Dh Dv lam w y τ σ)^[k] (x₀, x₀, WithLp.toLp 2 (p₀, q₀))

/-- Zero-th iterate of `cpAlgoIter`. -/
@[simp, grind =]
theorem cpAlgoIter_zero {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) :
    cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ 0 = (x₀, x₀, WithLp.toLp 2 (p₀, q₀)) := (rfl)

/-- Successor step for `cpAlgoIter`. -/
@[simp, grind =]
theorem cpAlgoIter_succ {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (τ σ : ℝ) (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) (k : ℕ) :
    cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ (k + 1) =
      cpAlgoStep K Dh Dv lam w y τ σ (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k) :=
  Function.iterate_succ_apply' (cpAlgoStep K Dh Dv lam w y τ σ) k
    (x₀, x₀, WithLp.toLp 2 (p₀, q₀))

/-- Exact coincidence of `cpAlgoStep` with `Optimization.chambollePockDualFirstStep`. -/
theorem cpAlgoStep_eq_chambollePockDualFirstStep {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam) {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i)
    (y : SinoVec m) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (s : ImageVec n × ImageVec n × DualVec m n) :
    cpAlgoStep K Dh Dv lam w y τ σ s =
      Optimization.chambollePockDualFirstStep (G_primal n)
        (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
        (stackedOp K Dh Dv) τ σ s := by
  have hτ_pos : (0 : ℝ≥0) < Real.toNNReal τ := Real.toNNReal_pos.mpr hτ
  have hσ_pos : (0 : ℝ≥0) < Real.toNNReal σ := Real.toNNReal_pos.mpr hσ
  have hσ_coe : (Real.toNNReal σ : ℝ) = σ := Real.coe_toNNReal σ hσ.le
  rw [chambollePockDualFirstStep_apply]
  dsimp only
  rw [proximalOp_fenchelConjugate_F_dual hlam hw y hσ_pos, hσ_coe,
    proximalOp_G_primal hτ_pos, stackedOp_adjoint_apply, WithLp.ofLp_toLp]
  have hp_arg : (s.2.2 + σ • stackedOp K Dh Dv s.2.1).ofLp.1 - σ • y =
      s.2.2.ofLp.1 + σ • (K s.2.1 - y) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, stackedOp_apply, Prod.fst_add,
      Prod.smul_fst, smul_sub]; abel
  have hq_arg : (s.2.2 + σ • stackedOp K Dh Dv s.2.1).ofLp.2 =
      s.2.2.ofLp.2 + σ • gradBlock Dh Dv s.2.1 := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, stackedOp_apply, Prod.snd_add, Prod.smul_snd]
  rw [hp_arg, hq_arg]; rfl

/-- For all $k \in \mathbb{N}$, `cpAlgoIter` coincides identically with
`Optimization.chambollePockDualFirstIter` applied to `G_primal`, `F_dual*`, and `stackedOp`. -/
theorem cpAlgoIter_eq_chambollePockDualFirstIter {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 ≤ lam) {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i)
    (y : SinoVec m) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) (k : ℕ) :
    cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k =
      Optimization.chambollePockDualFirstIter (G_primal n)
        (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
        (stackedOp K Dh Dv) τ σ x₀ (WithLp.toLp 2 (p₀, q₀)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cpAlgoIter_succ, chambollePockDualFirstIter_succ, ih]
    exact cpAlgoStep_eq_chambollePockDualFirstStep K Dh Dv hlam hw y hτ hσ _

/-- **Primal–Dual Gap**:
$\mathrm{PDG}(\mathbf{x}, \mathbf{z}) =
G(\mathbf{x}) + F(\mathbf{M}\mathbf{x}) + G^*(-\mathbf{M}^T \mathbf{z}) + F^*(\mathbf{z})$. -/
noncomputable def primalDualGap {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (x : ImageVec n) (z : DualVec m n) : EReal :=
  G_primal n x + F_dual lam w y (stackedOp K Dh Dv x) +
    TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n)
      (-(stackedOp K Dh Dv).adjoint z) +
    TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z

/-- Pointwise evaluation formula for `primalDualGap`. -/
@[simp, grind =]
theorem primalDualGap_apply {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (x : ImageVec n) (z : DualVec m n) :
    primalDualGap K Dh Dv lam w y x z =
      G_primal n x + F_dual lam w y (stackedOp K Dh Dv x) +
        TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n)
          (-(stackedOp K Dh Dv).adjoint z) +
        TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z := (rfl)

private lemma G_primal_ne_bot (n : ℕ) (x : ImageVec n) : G_primal n x ≠ ⊥ :=
  charIndicator_ne_bot (nonnegOrthant n) x

private lemma G_primal_conj_ne_bot (n : ℕ) (u : ImageVec n) :
    TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n) u ≠ ⊥ := by
  rw [fenchelConjugate_G_primal]; exact charIndicator_ne_bot (nonposCone n) u

private lemma F_dual_ne_bot {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (v : DualVec m n) : F_dual lam w y v ≠ ⊥ :=
  (isProperPotential_F_dual lam w y).ne_bot v

private lemma F_dual_conj_ne_bot {m n : ℕ} (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (z : DualVec m n) :
    TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ (DualVec m n))
    (f := F_dual lam w y) (x := 0) (by rw [F_dual_eq_coe]; exact EReal.coe_ne_top _) z

/-- Explicit value of `primalDualGap` on the primal-dual feasible domain. -/
theorem primalDualGap_of_mem {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m)
    {x : ImageVec n} (hx : x ∈ nonnegOrthant n)
    {z : DualVec m n} (hz_cone : -(stackedOp K Dh Dv).adjoint z ∈ nonposCone n)
    (hz_ball : z.ofLp.2 ∈ dualTVBall lam w) :
    primalDualGap K Dh Dv lam w y x z =
      ((weightedObjective K Dh Dv lam w y x + ⟪z.ofLp.1, y⟫_ℝ +
        (1 / 2 : ℝ) * ‖z.ofLp.1‖ ^ 2 : ℝ) : EReal) := by
  rw [primalDualGap_apply, G_primal_apply, charIndicator_of_mem hx, zero_add,
    F_dual_stackedOp_eq, fenchelConjugate_G_primal, charIndicator_of_mem hz_cone, add_zero,
    fenchelConjugate_F_dual_explicit hlam hw, charIndicator_of_mem hz_ball, add_zero,
    ← EReal.coe_add]
  congr 1; ring

private lemma primalDualGap_split {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (x : ImageVec n) (z : DualVec m n) :
    primalDualGap K Dh Dv lam w y x z =
      (G_primal n x +
        TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n)
          (-(stackedOp K Dh Dv).adjoint z)) +
      (F_dual lam w y (stackedOp K Dh Dv x) +
        TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z) := by
  rw [primalDualGap_apply, add_assoc (G_primal n x + _)]
  exact add_add_add_comm _ _ _ _

/-- **Nonnegativity of the Primal–Dual Gap**: `0 ≤ primalDualGap ... x z` for all `x, z`. -/
theorem primalDualGap_nonneg {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (lam : ℝ) (w : ImageVec n) (y : SinoVec m)
    (x : ImageVec n) (z : DualVec m n) :
    0 ≤ primalDualGap K Dh Dv lam w y x z := by
  set M := stackedOp K Dh Dv
  have h1 := TauCeti.le_add_fenchelConjugate (innerₗ (ImageVec n))
    (G_primal_ne_bot n x) (G_primal_conj_ne_bot n (-M.adjoint z))
  have h2 := TauCeti.le_add_fenchelConjugate (innerₗ (DualVec m n))
    (F_dual_ne_bot lam w y (M x)) (F_dual_conj_ne_bot lam w y z)
  have hinner : innerₗ (ImageVec n) x (-M.adjoint z) + innerₗ (DualVec m n) (M x) z = 0 := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right]; ring
  have hsum := add_le_add h1 h2
  rw [← EReal.coe_add, hinner, EReal.coe_zero] at hsum
  exact hsum.trans_eq (primalDualGap_split K Dh Dv lam w y x z).symm

/-- **Zero-gap saddle equivalence**: `primalDualGap K Dh Dv lam w y x z = 0` if and only if
`(x, z)` is a zero of `Optimization.chambollePockKKTOp`. -/
theorem primalDualGap_eq_zero_iff_mem_zeroSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m)
    (x : ImageVec n) (z : DualVec m n) :
    primalDualGap K Dh Dv lam w y x z = 0 ↔
      WithLp.toLp 2 (x, z) ∈ MonotoneOperator.zeroSet
        (Optimization.chambollePockKKTOp (G_primal n)
          (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
          (stackedOp K Dh Dv)) := by
  set M := stackedOp K Dh Dv
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_F_dual hlam hw y) (lowerSemicontinuous_F_dual lam w y)
    (F_dual_ne_bot lam w y)
  have hflip : TauCeti.fenchelConjugate (innerₗ (DualVec m n)).flip
      (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)) (M x) =
      F_dual lam w y (M x) := by
    simpa only [flip_innerₗ] using congrFun hbiconj (M x)
  rw [mem_zeroSet_chambollePockKKTOp_iff, WithLp.ofLp_toLp]
  have hsubF : M x ∈ TauCeti.subdifferential (innerₗ (DualVec m n))
      (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)) z ↔
      z ∈ TauCeti.subdifferential (innerₗ (DualVec m n)) (F_dual lam w y) (M x) := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (DualVec m n)) hflip
  rw [hsubF, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    primalDualGap_split K Dh Dv lam w y x z]
  set A : EReal :=
    G_primal n x + TauCeti.fenchelConjugate (innerₗ (ImageVec n)) (G_primal n) (-M.adjoint z)
  set B : EReal :=
    F_dual lam w y (M x) + TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y) z
  have hA_bot : A ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨G_primal_ne_bot n x, G_primal_conj_ne_bot n _⟩
  have hB_bot : B ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨F_dual_ne_bot lam w y (M x), F_dual_conj_ne_bot lam w y z⟩
  have h1 := TauCeti.le_add_fenchelConjugate (innerₗ (ImageVec n))
    (G_primal_ne_bot n x) (G_primal_conj_ne_bot n (-M.adjoint z))
  have h2 := TauCeti.le_add_fenchelConjugate (innerₗ (DualVec m n))
    (F_dual_ne_bot lam w y (M x)) (F_dual_conj_ne_bot lam w y z)
  have hinner : innerₗ (ImageVec n) x (-M.adjoint z) + innerₗ (DualVec m n) (M x) z = 0 := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right]; ring
  constructor
  · intro hAB
    have hA_top : A ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot hB_bot] at hAB; exact EReal.coe_ne_top 0 hAB.symm
    have hB_top : B ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot hA_bot] at hAB; exact EReal.coe_ne_top 0 hAB.symm
    have hA_eq : A = (A.toReal : EReal) := (EReal.coe_toReal hA_top hA_bot).symm
    have hB_eq : B = (B.toReal : EReal) := (EReal.coe_toReal hB_top hB_bot).symm
    change ((innerₗ (ImageVec n) x (-M.adjoint z) : ℝ) : EReal) ≤ A at h1
    change ((innerₗ (DualVec m n) (M x) z : ℝ) : EReal) ≤ B at h2
    rw [hA_eq, EReal.coe_le_coe_iff] at h1
    rw [hB_eq, EReal.coe_le_coe_iff] at h2
    have hrAB : A.toReal + B.toReal = 0 := by
      rw [hA_eq, hB_eq, ← EReal.coe_add] at hAB; exact EReal.coe_eq_coe_iff.mp hAB
    exact ⟨by rw [hA_eq, EReal.coe_eq_coe_iff]; linarith,
      by rw [hB_eq, EReal.coe_eq_coe_iff]; linarith⟩
  · rintro ⟨hA, hB⟩
    rw [hA, hB, ← EReal.coe_add, hinner, EReal.coe_zero]

/-- **Saddle-point existence from primal optimality via Fenchel–Rockafellar**: any primal
minimizer $\mathbf{x}^* \in \mathcal{M}$ lifts to a saddle KKT zero
$(\mathbf{x}^*, \mathbf{z}^*) \in \mathrm{zer}(\mathcal{T})$. -/
theorem exists_saddle_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m)
    {xStar : ImageVec n} (hxStar : xStar ∈ minSet (weightedObjective K Dh Dv lam w y)) :
    ∃ zStar : DualVec m n,
      WithLp.toLp 2 (xStar, zStar) ∈ MonotoneOperator.zeroSet
        (Optimization.chambollePockKKTOp (G_primal n)
          (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
          (stackedOp K Dh Dv)) := by
  have hfermat : (0 : ImageVec n) ∈ TauCeti.subdifferential (innerₗ (ImageVec n))
      (fun x ↦ (weightedObjective K Dh Dv lam w y x : EReal) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x) xStar :=
    (isMinOn_coe_iff_zero_mem_subdifferential_add_charIndicator (innerₗ (ImageVec n))
      hxStar.1).mp hxStar.2
  have heq_sum :
      (fun x : ImageVec n ↦ (weightedObjective K Dh Dv lam w y x : EReal) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x) =
      (fun x : ImageVec n ↦ G_primal n x + F_dual lam w y (stackedOp K Dh Dv x)) := by
    ext x; rw [add_comm, G_primal_def, F_dual_stackedOp_eq]
  rw [heq_sum] at hfermat
  have hqual : ∃ x₀ : ImageVec n, G_primal n x₀ ≠ ⊤ ∧
      F_dual lam w y (stackedOp K Dh Dv x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ v in 𝓝 (stackedOp K Dh Dv x₀), F_dual lam w y v ≤ (M : EReal) := by
    let f_real : DualVec m n → ℝ := fun v ↦
      (1 / 2 : ℝ) * ‖v.ofLp.1 - y‖ ^ 2 + lam * ∑ i : Fin n, w.ofLp i * ‖v.ofLp.2.ofLp i‖
    refine ⟨0, by simp [G_primal_apply], ?_, f_real (stackedOp K Dh Dv 0) + 1, ?_⟩
    · rw [F_dual_eq_coe]; exact EReal.coe_ne_top _
    · have hev : ∀ᶠ v in 𝓝 (stackedOp K Dh Dv 0),
          f_real v < f_real (stackedOp K Dh Dv 0) + 1 :=
        (continuous_toReal_F_dual lam w y).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [hev] with v hv
      rw [F_dual_eq_coe, EReal.coe_le_coe_iff]
      exact hv.le
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq (stackedOp K Dh Dv)
    (convex_epigraph_G_primal n) (convex_epigraph_F_dual hlam hw y)
    (G_primal_ne_bot n) (F_dual_ne_bot lam w y) hqual xStar] at hfermat
  rcases Set.mem_add.mp hfermat with ⟨u, hu, _, ⟨zStar, hzStar, rfl⟩, hu_eq⟩
  rw [eq_neg_of_add_eq_zero_left hu_eq] at hu
  have hzStar_conj : stackedOp K Dh Dv xStar ∈ TauCeti.subdifferential (innerₗ (DualVec m n))
      (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y)) zStar := by
    simpa only [flip_innerₗ] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ (DualVec m n)) hzStar
  exact ⟨zStar, mem_zeroSet_chambollePockKKTOp_iff.mpr ⟨hu, hzStar_conj⟩⟩

/-- Nonemptiness of the Chambolle–Pock KKT saddle set whenever `minSet` is nonempty. -/
theorem nonempty_zeroSet_of_nonempty_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m)
    (hmin : (minSet (weightedObjective K Dh Dv lam w y)).Nonempty) :
    (MonotoneOperator.zeroSet
      (Optimization.chambollePockKKTOp (G_primal n)
        (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
        (stackedOp K Dh Dv))).Nonempty := by
  obtain ⟨xStar, hxStar⟩ := hmin
  obtain ⟨zStar, hzStar⟩ := exists_saddle_of_mem_minSet K Dh Dv hlam hw y hxStar
  exact ⟨WithLp.toLp 2 (xStar, zStar), hzStar⟩

/-- **Global convergence of `cpAlgoIter`** under $\tau, \sigma > 0$,
$\tau \sigma \|\mathbf{M}\|^2 < 1$, and nonempty minimizer set: `cpAlgoIter` converges to a
saddle point $(\mathbf{x}^*, \mathbf{z}^*)$ with zero primal–dual gap whose primal component
minimizes `weightedObjective` on `nonnegOrthant n`. -/
theorem tendsto_cpAlgoIter_of_nonempty_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 ≤ w.ofLp i) (y : SinoVec m)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖stackedOp K Dh Dv‖ ^ 2 < 1)
    (hmin : (minSet (weightedObjective K Dh Dv lam w y)).Nonempty)
    (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) :
    ∃ (xStar : ImageVec n) (zStar : DualVec m n),
      xStar ∈ minSet (weightedObjective K Dh Dv lam w y) ∧
        primalDualGap K Dh Dv lam w y xStar zStar = 0 ∧
        WithLp.toLp 2 (xStar, zStar) ∈ MonotoneOperator.zeroSet
          (Optimization.chambollePockKKTOp (G_primal n)
            (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
            (stackedOp K Dh Dv)) ∧
        Tendsto (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀) atTop (𝓝 (xStar, xStar, zStar)) ∧
        Tendsto (fun k ↦ weightedObjective K Dh Dv lam w y
          (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k).1) atTop
          (𝓝 (weightedObjective K Dh Dv lam w y xStar)) := by
  classical
  have hF_prop := isProperPotential_G_primal n
  have hF_conv := convex_epigraph_G_primal n
  have hF_lsc := lowerSemicontinuous_G_primal n
  have hG_prop := isProperPotential_F_dual lam w y
  have hG_conv := convex_epigraph_F_dual hlam hw y
  have hG_lsc := lowerSemicontinuous_F_dual lam w y
  have hGStar := fenchelConjugate_innerₗ_regularity hG_prop hG_conv hG_lsc
  have hΛ := nonempty_zeroSet_of_nonempty_minSet K Dh Dv hlam hw y hmin
  obtain ⟨wStar, hwStar, hlim⟩ := tendsto_chambollePockDualFirstIter_zeroSet
    hF_prop hF_conv hF_lsc hGStar.1 hGStar.2.1 hGStar.2.2 hτ hσ hstep hΛ
    x₀ (WithLp.toLp 2 (p₀, q₀))
  have hlim_algo : Tendsto (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀) atTop
      (𝓝 (wStar.ofLp.1, wStar.ofLp.1, wStar.ofLp.2)) :=
    hlim.congr fun k ↦ (cpAlgoIter_eq_chambollePockDualFirstIter K Dh Dv hlam hw y hτ hσ
      x₀ p₀ q₀ k).symm
  have hmin_w := isMinOn_univ_iff.mp
    (isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp hG_prop hG_conv hG_lsc hwStar)
  have hxStar_mem : wStar.ofLp.1 ∈ nonnegOrthant n := by
    by_contra hnot
    have h0 := hmin_w 0
    rw [G_primal_add_F_dual_stackedOp_eq_of_notMem K Dh Dv lam w y hnot,
      G_primal_add_F_dual_stackedOp_eq_of_mem K Dh Dv lam w y (zero_mem_nonnegOrthant n),
      top_le_iff] at h0
    exact EReal.coe_ne_top _ h0
  have hxStar_min : wStar.ofLp.1 ∈ minSet (weightedObjective K Dh Dv lam w y) := by
    refine ⟨hxStar_mem, fun z hz ↦ ?_⟩
    have hz_le := hmin_w z
    rw [G_primal_add_F_dual_stackedOp_eq_of_mem K Dh Dv lam w y hxStar_mem,
      G_primal_add_F_dual_stackedOp_eq_of_mem K Dh Dv lam w y hz, EReal.coe_le_coe_iff] at hz_le
    exact hz_le
  have hpdg : primalDualGap K Dh Dv lam w y wStar.ofLp.1 wStar.ofLp.2 = 0 := by
    rw [primalDualGap_eq_zero_iff_mem_zeroSet K Dh Dv hlam hw y]
    simpa only [WithLp.toLp_ofLp] using hwStar
  have hlim_x : Tendsto (fun k ↦ (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k).1) atTop
      (𝓝 wStar.ofLp.1) := (continuous_fst.tendsto _).comp hlim_algo
  have hlim_obj : Tendsto (fun k ↦ weightedObjective K Dh Dv lam w y
      (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k).1) atTop
      (𝓝 (weightedObjective K Dh Dv lam w y wStar.ofLp.1)) :=
    ((continuous_weightedObjective K Dh Dv lam w y).tendsto wStar.ofLp.1).comp hlim_x
  refine ⟨wStar.ofLp.1, wStar.ofLp.2, hxStar_min, hpdg, ?_, hlim_algo, hlim_obj⟩
  simpa only [WithLp.toLp_ofLp] using hwStar

/-- **Global convergence under $\ker \mathbf{K} \cap \ker \mathbf{D} = \{0\}$**. -/
theorem tendsto_cpAlgoIter_of_ker_eq_bot {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 < w.ofLp i) (y : SinoVec m)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖stackedOp K Dh Dv‖ ^ 2 < 1)
    (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) :
    ∃ (xStar : ImageVec n) (zStar : DualVec m n),
      xStar ∈ minSet (weightedObjective K Dh Dv lam w y) ∧
        primalDualGap K Dh Dv lam w y xStar zStar = 0 ∧
        WithLp.toLp 2 (xStar, zStar) ∈ MonotoneOperator.zeroSet
          (Optimization.chambollePockKKTOp (G_primal n)
            (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
            (stackedOp K Dh Dv)) ∧
        Tendsto (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀) atTop (𝓝 (xStar, xStar, zStar)) ∧
        Tendsto (fun k ↦ weightedObjective K Dh Dv lam w y
          (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k).1) atTop
          (𝓝 (weightedObjective K Dh Dv lam w y xStar)) :=
  tendsto_cpAlgoIter_of_nonempty_minSet K Dh Dv hlam.le (fun i ↦ (hw i).le) y hτ hσ hstep
    (exists_isMinOn_weightedObjective K Dh Dv hlam hw y hker) x₀ p₀ q₀

/-- **Global convergence using $\|\mathbf{M}\| = \|[\mathbf{K}; \mathbf{D}]\|$**
(`stackedGradOp`). -/
theorem tendsto_cpAlgoIter_of_stackedGradOp_step {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam)
    {w : ImageVec n} (hw : ∀ i : Fin n, 0 < w.ofLp i) (y : SinoVec m)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖stackedGradOp K Dh Dv‖ ^ 2 < 1)
    (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) :
    ∃ (xStar : ImageVec n) (zStar : DualVec m n),
      xStar ∈ minSet (weightedObjective K Dh Dv lam w y) ∧
        primalDualGap K Dh Dv lam w y xStar zStar = 0 ∧
        WithLp.toLp 2 (xStar, zStar) ∈ MonotoneOperator.zeroSet
          (Optimization.chambollePockKKTOp (G_primal n)
            (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
            (stackedOp K Dh Dv)) ∧
        Tendsto (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀) atTop (𝓝 (xStar, xStar, zStar)) ∧
        Tendsto (fun k ↦ weightedObjective K Dh Dv lam w y
          (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀ k).1) atTop
          (𝓝 (weightedObjective K Dh Dv lam w y xStar)) :=
  tendsto_cpAlgoIter_of_ker_eq_bot K Dh Dv hlam hw y hker hτ hσ
    (by rwa [norm_stackedOp_eq_norm_stackedGradOp]) x₀ p₀ q₀

/-- **End-to-end $\Psi$-$\mathrm{W}\ell_1$ pipeline convergence** with space-variant weights
$\mathbf{w} = \mathbf{w}_\eta(\Psi(\mathbf{y}^\delta))$. -/
theorem tendsto_cpAlgoIter_spaceVariant {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam)
    (p : ℝ) {eta : ℝ} (heta : 0 < eta) (Psi : SinoVec m → ImageVec n) (y : SinoVec m)
    (hker : LinearMap.ker K.toLinearMap ⊓ LinearMap.ker (grad2D Dh Dv).toLinearMap = ⊥)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ * ‖stackedGradOp K Dh Dv‖ ^ 2 < 1)
    (x₀ : ImageVec n) (p₀ : SinoVec m) (q₀ : BlockGradVec n) :
    let w := spaceVariantWeights Dh Dv p eta (Psi y)
    ∃ (xStar : ImageVec n) (zStar : DualVec m n),
      xStar ∈ minSet (weightedObjective K Dh Dv lam w y) ∧
        primalDualGap K Dh Dv lam w y xStar zStar = 0 ∧
        WithLp.toLp 2 (xStar, zStar) ∈ MonotoneOperator.zeroSet
          (Optimization.chambollePockKKTOp (G_primal n)
            (TauCeti.fenchelConjugate (innerₗ (DualVec m n)) (F_dual lam w y))
            (stackedOp K Dh Dv)) ∧
        Tendsto (cpAlgoIter K Dh Dv lam w y τ σ x₀ p₀ q₀) atTop (𝓝 (xStar, xStar, zStar)) := by
  dsimp only
  obtain ⟨xStar, zStar, hmin, hpdg, hzero, hlim, _⟩ :=
    tendsto_cpAlgoIter_of_stackedGradOp_step K Dh Dv hlam
      (spaceVariantWeights_pos Dh Dv p heta (Psi y)) y hker hτ hσ hstep x₀ p₀ q₀
  exact ⟨xStar, zStar, hmin, hpdg, hzero, hlim⟩

end AlgorithmAndConvergence

end Papers.arxiv_2404_16900
