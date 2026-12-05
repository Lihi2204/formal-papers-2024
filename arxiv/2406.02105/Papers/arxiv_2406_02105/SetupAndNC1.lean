module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v1),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Problem Setup and Within-Class Variability Metric (NC1) for Kernels

This module formalizes Section 3 (Problem Setup), Section 4 (Within-Class Variability Metric NC1
for Kernels), and Appendix A of Vignesh Kothapalli and Tom Tirer, *"Can Kernel Methods Explain How
the Data Affects Neural Collapse?"* (`arXiv:2406.02105v1`).

## Main declarations

* `Papers.arxiv_2406_02105.totalSamples` and `Papers.arxiv_2406_02105.sampleFinEquiv`:
  total sample count $N = \sum_{c=1}^C n_c$ and order-preserving bijection between grouped
  class-sample pairs $(c, i)$ and flat indices $\{1, \dots, N\}$.
* `Papers.arxiv_2406_02105.TwoLayerFCN`, `Papers.arxiv_2406_02105.TwoLayerFCN.preAct`,
  `Papers.arxiv_2406_02105.TwoLayerFCN.hiddenAct`, `Papers.arxiv_2406_02105.TwoLayerFCN.eval`,
  `Papers.arxiv_2406_02105.mseObjective`, `Papers.arxiv_2406_02105.empiricalPreKernel`, and
  `Papers.arxiv_2406_02105.empiricalPostKernel`: two-layer fully connected neural network
  architecture, regularized mean-squared-error objective, and empirical layer-1 pre- and
  post-activation kernels.
* `Papers.arxiv_2406_02105.outerProd`, `Papers.arxiv_2406_02105.classMean`,
  `Papers.arxiv_2406_02105.globalMean`, `Papers.arxiv_2406_02105.withinClassCov`,
  `Papers.arxiv_2406_02105.betweenClassCov`, `Papers.arxiv_2406_02105.totalUncenteredCov`,
  `Papers.arxiv_2406_02105.betweenUncenteredCov`, `Papers.arxiv_2406_02105.globalMeanOuter`,
  and `Papers.arxiv_2406_02105.nc1Metric`: feature covariance matrices and the within-class
  variability collapse metric $\mathcal{N}\mathcal{C}_1(\mathbf{H})$.
* `Papers.arxiv_2406_02105.kernelTraceWithin`, `Papers.arxiv_2406_02105.kernelTraceBetween`,
  `Papers.arxiv_2406_02105.kernelNc1`, `Papers.arxiv_2406_02105.paperKernelTraceWithin`, and
  `Papers.arxiv_2406_02105.paperKernelTraceBetween`: exact general kernel trace formulas and
  their balanced-class specializations.
* `Papers.arxiv_2406_02105.trace_withinClassCov_eq_kernel`,
  `Papers.arxiv_2406_02105.trace_betweenClassCov_eq_kernel`, and
  `Papers.arxiv_2406_02105.nc1Metric_eq_kernelNc1`: exact kernel representations of
  $\mathrm{tr}(\mathbf{\Sigma}_W)$, $\mathrm{tr}(\mathbf{\Sigma}_B)$, and
  $\mathcal{N}\mathcal{C}_1(\mathbf{H})$ for arbitrary positive class sizes.
* `Papers.arxiv_2406_02105.totalUncenteredCov_eq_of_balanced`,
  `Papers.arxiv_2406_02105.betweenClassCov_eq_of_balanced`,
  `Papers.arxiv_2406_02105.trace_withinClassCov_eq_of_balanced`, and
  `Papers.arxiv_2406_02105.trace_betweenClassCov_eq_of_balanced`: covariance matrix identities
  and kernel trace formulas under balanced classes ($C n_c = N$).
* `Papers.arxiv_2406_02105.exists_imbalanced_thm_cov_trace_Q_counterexample`: explicit
  imbalanced two-class Euclidean counterexample demonstrating failure of the unweighted trace
  formulas when $C n_c \neq N$.

## Source correspondence

* Section 3 (`sec:setup`, Eqs. (1)–(4)): `totalSamples`, `sampleFinEquiv`, `TwoLayerFCN`,
  `TwoLayerFCN.preAct`, `TwoLayerFCN.hiddenAct`, `TwoLayerFCN.eval`, `frobeniusNormSq`,
  `mseObjective`, `empiricalPreKernel`, `empiricalPostKernel`.
* Section 4 (`sec:nc1_kernels`, Eqs. (5)–(9) & Theorem 4.1): `outerProd`, `classMean`,
  `globalMean`, `withinClassCov`, `betweenClassCov`, `totalUncenteredCov`, `betweenUncenteredCov`,
  `globalMeanOuter`, `nc1Metric`, `paperKernelTraceWithin`, `paperKernelTraceBetween`,
  `trace_withinClassCov_eq_of_balanced`, `trace_betweenClassCov_eq_of_balanced`.
* Appendix A (`app:thm:cov_trace_Q`, Eqs. (20)–(21)):
  `totalUncenteredCov_eq_withinClassCov_add_weighted`, `totalUncenteredCov_eq_of_balanced`,
  `betweenClassCov_eq_of_balanced`, and the general exact identities
  `trace_withinClassCov_eq_kernel`, `trace_betweenClassCov_eq_kernel`.

## Formalization Notes

In `arXiv:2406.02105v1`, Section 4 (Theorem 4.1) and Appendix A state the matrix decompositions
$\widetilde{\mathbf{\Sigma}}_T(\mathbf{H}) = \mathbf{\Sigma}_W(\mathbf{H}) +
\widetilde{\mathbf{\Sigma}}_B(\mathbf{H})$ and $\mathbf{\Sigma}_B(\mathbf{H}) =
\widetilde{\mathbf{\Sigma}}_B(\mathbf{H}) - \mathbf{\Sigma}_G(\mathbf{H})$ and the resulting
kernel trace formulas without explicitly stating the balanced-class assumption $n_c = N / C$ for
all $c \in [C]$. When class sizes are unequal, both matrix identities and both trace formulas
fail, and `paperKernelTraceWithin` and `paperKernelTraceBetween` can even take negative values
(`exists_imbalanced_thm_cov_trace_Q_counterexample`), whereas the exact weighted expressions
`kernelTraceWithin` and `kernelTraceBetween` hold for all positive class sizes.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Section 3: Grouped Dataset Indexing and Two-Layer FCN -/

/-- Total number of samples $N = \sum_{c} n_c$ across $C$ classes with per-class counts `n`. -/
def totalSamples {C : ℕ} (n : Fin C → ℕ) : ℕ :=
  ∑ c, n c

@[simp]
theorem totalSamples_zero (n : Fin 0 → ℕ) : totalSamples n = 0 :=
  rfl

theorem totalSamples_succ {C : ℕ} (n : Fin (C + 1) → ℕ) :
    totalSamples n = n 0 + totalSamples (fun c => n c.succ) :=
  Fin.sum_univ_succ n

theorem totalSamples_pos {C : ℕ} {n : Fin C → ℕ} (hC : 0 < C) (hn : ∀ c, 0 < n c) :
    0 < totalSamples n :=
  Finset.sum_pos (fun c _ => hn c)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hC))

theorem totalSamples_ne_zero {C : ℕ} {n : Fin C → ℕ} (hC : 0 < C) (hn : ∀ c, 0 < n c) :
    totalSamples n ≠ 0 :=
  (totalSamples_pos hC hn).ne'

theorem cast_totalSamples_ne_zero {C : ℕ} {n : Fin C → ℕ} (hC : 0 < C) (hn : ∀ c, 0 < n c) :
    (totalSamples n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (totalSamples_ne_zero hC hn)

/-- Order-preserving bijection between grouped class-sample pairs `(c : Fin C) × Fin (n c)`
and flat sample indices `Fin (totalSamples n)`. -/
def sampleFinEquiv : {C : ℕ} → (n : Fin C → ℕ) →
    ((c : Fin C) × Fin (n c)) ≃ Fin (totalSamples n)
  | 0, _ =>
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun i => Fin.elim0 i
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun i => Fin.elim0 i }
  | C + 1, n =>
    let e₁ : ((c : Fin (C + 1)) × Fin (n c)) ≃ Fin (n 0) ⊕ ((c : Fin C) × Fin (n c.succ)) :=
      { toFun := fun p =>
          Fin.cases (motive := fun c => Fin (n c) → Fin (n 0) ⊕ ((c : Fin C) × Fin (n c.succ)))
            Sum.inl (fun c x => Sum.inr ⟨c, x⟩) p.1 p.2
        invFun := fun s =>
          match s with
          | Sum.inl x => ⟨0, x⟩
          | Sum.inr ⟨c, x⟩ => ⟨c.succ, x⟩
        left_inv := fun ⟨c, x⟩ => by
          rcases c with ⟨_ | c, hc⟩ <;> rfl
        right_inv := fun s => by
          rcases s with x | ⟨c, x⟩ <;> rfl }
    let eCast : Fin (n 0 + totalSamples (fun c => n c.succ)) ≃ Fin (totalSamples n) :=
      { toFun := Fin.cast (totalSamples_succ n).symm
        invFun := Fin.cast (totalSamples_succ n)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    e₁.trans
      ((Equiv.sumCongr (Equiv.refl (Fin (n 0))) (sampleFinEquiv (fun c => n c.succ))).trans
        (finSumFinEquiv.trans eCast))

/-- Summing over flat indices `Fin (totalSamples n)` agrees with summing over grouped
class-sample pairs `(c : Fin C) × Fin (n c)`. -/
theorem sum_comp_sampleFinEquiv {C : ℕ} {β : Type*} [AddCommMonoid β] (n : Fin C → ℕ)
    (f : ((c : Fin C) × Fin (n c)) → β) :
    (∑ k : Fin (totalSamples n), f ((sampleFinEquiv n).symm k)) = ∑ p, f p :=
  Equiv.sum_comp (sampleFinEquiv n).symm f

/-- Two-layer fully connected neural network with input dimension `d₀`, hidden width `d₁`,
output dimension `d₂`, and pointwise activation function `φ : ℝ → ℝ`. -/
@[ext]
structure TwoLayerFCN (d₀ d₁ d₂ : ℕ) (φ : ℝ → ℝ) where
  /-- First-layer weight matrix. -/
  W₁ : Matrix (Fin d₁) (Fin d₀) ℝ
  /-- First-layer bias vector. -/
  b₁ : Fin d₁ → ℝ
  /-- Second-layer weight matrix. -/
  W₂ : Matrix (Fin d₂) (Fin d₁) ℝ
  /-- Second-layer bias vector. -/
  b₂ : Fin d₂ → ℝ

/-- Pre-activation feature vector $z(\mathbf{x}) = \mathbf{b}^{(1)} + \mathbf{W}^{(1)}\mathbf{x}$
of a two-layer FCN at input `x`. -/
def TwoLayerFCN.preAct {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 fun j => net.b₁ j + ∑ k, net.W₁ j k * x k

@[simp]
theorem TwoLayerFCN.preAct_apply {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) (j : Fin d₁) :
    net.preAct x j = net.b₁ j + ∑ k, net.W₁ j k * x k :=
  rfl

/-- Post-activation hidden feature vector $\phi(z(\mathbf{x}))$ of a two-layer FCN at input `x`. -/
def TwoLayerFCN.hiddenAct {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 fun j => φ (net.preAct x j)

@[simp]
theorem TwoLayerFCN.hiddenAct_apply {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) (j : Fin d₁) :
    net.hiddenAct x j = φ (net.preAct x j) :=
  rfl

/-- Network output vector $\hat{\mathbf{y}}(\mathbf{x}) = \mathbf{b}^{(2)} +
\mathbf{W}^{(2)}\phi(z(\mathbf{x}))$ of a two-layer FCN at input `x`. -/
def TwoLayerFCN.eval {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) : EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun i => net.b₂ i + ∑ j, net.W₂ i j * net.hiddenAct x j

@[simp]
theorem TwoLayerFCN.eval_apply {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x : EuclideanSpace ℝ (Fin d₀)) (i : Fin d₂) :
    net.eval x i = net.b₂ i + ∑ j, net.W₂ i j * net.hiddenAct x j :=
  rfl

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i, j} A_{ij}^2$ of a real matrix `A`. -/
def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

@[simp]
theorem frobeniusNormSq_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, A i j ^ 2 :=
  rfl

/-- The squared Frobenius norm of any real matrix is nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Regularized mean-squared-error objective for a two-layer FCN on grouped inputs `X` and
targets `Y` with weight-decay parameter `lam`. -/
def mseObjective {C d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (n : Fin C → ℕ)
    (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    (Y : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₂))
    (lam : ℝ) : ℝ :=
  (1 / (totalSamples n : ℝ)) * (∑ p, ‖net.eval (X p) - Y p‖ ^ 2) +
    lam * (frobeniusNormSq net.W₁ + (∑ j, net.b₁ j ^ 2) +
      frobeniusNormSq net.W₂ + (∑ i, net.b₂ i ^ 2))

theorem mseObjective_nonneg {C d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (n : Fin C → ℕ)
    (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (X : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₀))
    (Y : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d₂))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ mseObjective n net X Y lam := by
  unfold mseObjective
  have h1 : 0 ≤ (1 / (totalSamples n : ℝ)) * (∑ p, ‖net.eval (X p) - Y p‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ lam * (frobeniusNormSq net.W₁ + (∑ j, net.b₁ j ^ 2) +
      frobeniusNormSq net.W₂ + (∑ i, net.b₂ i ^ 2)) :=
    mul_nonneg hlam (add_nonneg (add_nonneg (add_nonneg (frobeniusNormSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (frobeniusNormSq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact add_nonneg h1 h2

/-- Empirical layer-1 pre-activation kernel $K^{(1)}(\mathbf{x}, \mathbf{x}') =
\langle z(\mathbf{x}), z(\mathbf{x}') \rangle$ of a two-layer FCN. -/
def empiricalPreKernel {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ⟪net.preAct x, net.preAct x'⟫_ℝ

@[simp]
theorem empiricalPreKernel_apply {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    empiricalPreKernel net x x' = ⟪net.preAct x, net.preAct x'⟫_ℝ :=
  rfl

/-- Empirical layer-1 post-activation kernel $Q^{(1)}(\mathbf{x}, \mathbf{x}') =
\langle \phi(z(\mathbf{x})), \phi(z(\mathbf{x}')) \rangle$ of a two-layer FCN. -/
def empiricalPostKernel {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ⟪net.hiddenAct x, net.hiddenAct x'⟫_ℝ

@[simp]
theorem empiricalPostKernel_apply {d₀ d₁ d₂ : ℕ} {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ)
    (x x' : EuclideanSpace ℝ (Fin d₀)) :
    empiricalPostKernel net x x' = ⟪net.hiddenAct x, net.hiddenAct x'⟫_ℝ :=
  rfl

/-- The Gram matrix `(i, j) ↦ ⟪f i, f j⟫_ℝ` of any family of Euclidean vectors is positive
semidefinite. -/
theorem posSemidef_inner_gram {ι : Type*} {d : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix.PosSemidef (fun i j => ⟪f i, f j⟫_ℝ) := by
  have heq : (fun i j => ⟪f i, f j⟫_ℝ) = ∑ k : Fin d, fun i j => star (f i k) * f j k := by
    ext i j
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [heq]
  exact Matrix.posSemidef_sum Finset.univ fun k _ => TauCeti.posSemidef_rankOne (fun i => f i k)

/-- The empirical layer-1 pre-activation kernel Gram matrix is positive semidefinite on any
sample family. -/
theorem posSemidef_empiricalPreKernel_gram {ι : Type*} {d₀ d₁ d₂ : ℕ}
    {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ) (X : ι → EuclideanSpace ℝ (Fin d₀)) :
    Matrix.PosSemidef (fun i j => empiricalPreKernel net (X i) (X j)) :=
  posSemidef_inner_gram fun i => net.preAct (X i)

/-- The empirical layer-1 post-activation kernel Gram matrix is positive semidefinite on any
sample family. -/
theorem posSemidef_empiricalPostKernel_gram {ι : Type*} {d₀ d₁ d₂ : ℕ}
    {φ : ℝ → ℝ} (net : TwoLayerFCN d₀ d₁ d₂ φ) (X : ι → EuclideanSpace ℝ (Fin d₀)) :
    Matrix.PosSemidef (fun i j => empiricalPostKernel net (X i) (X j)) :=
  posSemidef_inner_gram fun i => net.hiddenAct (X i)

/-! ### Section 4: Outer Products, Feature Covariances, and NC1 Metrics -/

/-- Outer product $\mathbf{u}\mathbf{v}^\top$ of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def outerProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

@[simp]
theorem outerProd_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd u v i j = u i * v j :=
  rfl

@[simp]
theorem trace_outerProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (outerProd u v) = ⟪u, v⟫_ℝ := by
  rw [outerProd, Matrix.trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem posSemidef_outerProd_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (outerProd u u).PosSemidef := by
  simpa [outerProd] using Matrix.posSemidef_vecMulVec_star_self u.ofLp

private theorem outerProd_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerProd 0 v = 0 := by
  ext i j
  simp [outerProd]

private theorem outerProd_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    outerProd u 0 = 0 := by
  ext i j
  simp [outerProd]

private theorem outerProd_add_left {d : ℕ} (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    outerProd (u₁ + u₂) v = outerProd u₁ v + outerProd u₂ v := by
  ext i j
  change (u₁ + u₂) i * v j = u₁ i * v j + u₂ i * v j
  rw [PiLp.add_apply]
  ring

private theorem outerProd_add_right {d : ℕ} (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    outerProd u (v₁ + v₂) = outerProd u v₁ + outerProd u v₂ := by
  ext i j
  change u i * (v₁ + v₂) j = u i * v₁ j + u i * v₂ j
  rw [PiLp.add_apply]
  ring

private theorem outerProd_sub_left {d : ℕ} (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    outerProd (u₁ - u₂) v = outerProd u₁ v - outerProd u₂ v := by
  ext i j
  change (u₁ - u₂) i * v j = u₁ i * v j - u₂ i * v j
  rw [PiLp.sub_apply]
  ring

private theorem outerProd_sub_right {d : ℕ} (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    outerProd u (v₁ - v₂) = outerProd u v₁ - outerProd u v₂ := by
  ext i j
  change u i * (v₁ - v₂) j = u i * v₁ j - u i * v₂ j
  rw [PiLp.sub_apply]
  ring

private theorem outerProd_smul_left {d : ℕ} (a : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd (a • u) v = a • outerProd u v := by
  ext i j
  change (a • u) i * v j = a * (u i * v j)
  rw [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem outerProd_smul_right {d : ℕ} (a : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd u (a • v) = a • outerProd u v := by
  ext i j
  change u i * (a • v) j = a * (u i * v j)
  rw [PiLp.smul_apply, smul_eq_mul]
  ring

private theorem outerProd_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    outerProd (∑ i ∈ s, f i) v = ∑ i ∈ s, outerProd (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [outerProd_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, outerProd_add_left, ih]

private theorem outerProd_sum_right {d : ℕ} {ι : Type*} (u : EuclideanSpace ℝ (Fin d))
    (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin d)) :
    outerProd u (∑ j ∈ s, g j) = ∑ j ∈ s, outerProd u (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [outerProd_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, outerProd_add_right, ih]

/-- Empirical mean $\overline{\mathbf{h}}^c = \frac{1}{n_c}\sum_{i=1}^{n_c} \mathbf{h}^{c,i}$
of feature vectors in class `c`. -/
def classMean {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (c : Fin C) : EuclideanSpace ℝ (Fin d) :=
  ((n c : ℝ)⁻¹) • ∑ i : Fin (n c), H ⟨c, i⟩

theorem classMean_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (c : Fin C) :
    classMean n H c = ((n c : ℝ)⁻¹) • ∑ i : Fin (n c), H ⟨c, i⟩ :=
  rfl

/-- Global empirical mean $\overline{\mathbf{h}}^G = \frac{1}{N}\sum_{c,i} \mathbf{h}^{c,i}$
across all samples. -/
def globalMean {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((totalSamples n : ℝ)⁻¹) • ∑ p, H p

theorem globalMean_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    globalMean n H = ((totalSamples n : ℝ)⁻¹) • ∑ p, H p :=
  rfl

/-- Within-class feature covariance matrix
$\mathbf{\Sigma}_W(\mathbf{H}) = \frac{1}{N}\sum_{c,i}
(\mathbf{h}^{c,i} - \overline{\mathbf{h}}^c)(\mathbf{h}^{c,i} - \overline{\mathbf{h}}^c)^\top$. -/
def withinClassCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((totalSamples n : ℝ)⁻¹) •
    ∑ p, outerProd (H p - classMean n H p.1) (H p - classMean n H p.1)

theorem withinClassCov_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    withinClassCov n H =
      ((totalSamples n : ℝ)⁻¹) •
        ∑ p, outerProd (H p - classMean n H p.1) (H p - classMean n H p.1) :=
  rfl

/-- Between-class feature covariance matrix
$\mathbf{\Sigma}_B(\mathbf{H}) = \frac{1}{C}\sum_{c=1}^C
(\overline{\mathbf{h}}^c - \overline{\mathbf{h}}^G)
(\overline{\mathbf{h}}^c - \overline{\mathbf{h}}^G)^\top$. -/
def betweenClassCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((C : ℝ)⁻¹) •
    ∑ c : Fin C, outerProd (classMean n H c - globalMean n H)
      (classMean n H c - globalMean n H)

theorem betweenClassCov_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    betweenClassCov n H =
      ((C : ℝ)⁻¹) •
        ∑ c : Fin C, outerProd (classMean n H c - globalMean n H)
          (classMean n H c - globalMean n H) :=
  rfl

/-- Total uncentered feature covariance matrix
$\widetilde{\mathbf{\Sigma}}_T(\mathbf{H}) = \frac{1}{N}\sum_{c,i}
\mathbf{h}^{c,i}\mathbf{h}^{c,i\top}$. -/
def totalUncenteredCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((totalSamples n : ℝ)⁻¹) • ∑ p, outerProd (H p) (H p)

theorem totalUncenteredCov_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    totalUncenteredCov n H = ((totalSamples n : ℝ)⁻¹) • ∑ p, outerProd (H p) (H p) :=
  rfl

/-- Uncentered between-class feature covariance matrix
$\widetilde{\mathbf{\Sigma}}_B(\mathbf{H}) = \frac{1}{C}\sum_{c=1}^C
\overline{\mathbf{h}}^c\overline{\mathbf{h}}^{c\top}$. -/
def betweenUncenteredCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((C : ℝ)⁻¹) • ∑ c : Fin C, outerProd (classMean n H c) (classMean n H c)

theorem betweenUncenteredCov_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    betweenUncenteredCov n H =
      ((C : ℝ)⁻¹) • ∑ c : Fin C, outerProd (classMean n H c) (classMean n H c) :=
  rfl

/-- Outer product $\mathbf{\Sigma}_G(\mathbf{H}) =
\overline{\mathbf{h}}^G\overline{\mathbf{h}}^{G\top}$ of the global feature mean. -/
def globalMeanOuter {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  outerProd (globalMean n H) (globalMean n H)

theorem globalMeanOuter_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    globalMeanOuter n H = outerProd (globalMean n H) (globalMean n H) :=
  rfl

/-- Within-class variability collapse metric
$\mathcal{N}\mathcal{C}_1(\mathbf{H}) = \mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H})) /
\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))$. -/
def nc1Metric {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.trace (withinClassCov n H) / Matrix.trace (betweenClassCov n H)

theorem nc1Metric_def {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    nc1Metric n H = Matrix.trace (withinClassCov n H) / Matrix.trace (betweenClassCov n H) :=
  rfl

/-- Exact kernel expression for $\mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H}))$ valid for arbitrary
positive class sizes:
$\frac{1}{N}\sum_p Q(X_p, X_p) - \frac{1}{N}\sum_{c=1}^C \frac{1}{n_c}
\sum_{i,j} Q(X_{c,i}, X_{c,j})$. -/
def kernelTraceWithin {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) : ℝ :=
  (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
    (1 / (totalSamples n : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ)) *
      ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)

/-- Exact kernel expression for $\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))$ valid for arbitrary
positive class sizes:
$\frac{1}{C}\sum_c \frac{1}{n_c^2}\sum_{i,j} Q(X_{c,i}, X_{c,j}) -
\frac{2}{CN}\sum_c \frac{1}{n_c}\sum_i \sum_p Q(X_{c,i}, X_p) +
\frac{1}{N^2}\sum_{p,q} Q(X_p, X_q)$. -/
def kernelTraceBetween {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) : ℝ :=
  (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
      ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
    (2 / ((C : ℝ) * (totalSamples n : ℝ))) *
      (∑ c : Fin C, (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ p, Q (X ⟨c, i⟩) (X p)) +
    (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q)

/-- Exact kernel-based within-class variability metric
`kernelTraceWithin n Q X / kernelTraceBetween n Q X`. -/
def kernelNc1 {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) : ℝ :=
  kernelTraceWithin n Q X / kernelTraceBetween n Q X

theorem kernelNc1_def {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) :
    kernelNc1 n Q X = kernelTraceWithin n Q X / kernelTraceBetween n Q X :=
  rfl

/-- Balanced-class kernel expression for $\mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H}))$:
$\frac{1}{N}\sum_{c,i} Q(X_{c,i}, X_{c,i}) -
\frac{1}{C}\sum_{c=1}^C \frac{1}{n_c^2}\sum_{i,j} Q(X_{c,i}, X_{c,j})$. -/
def paperKernelTraceWithin {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) : ℝ :=
  (1 / (totalSamples n : ℝ)) * (∑ p, Q (X p) (X p)) -
    (1 / (C : ℝ)) * ∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
      ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)

/-- Balanced-class kernel expression for $\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))$:
$\frac{1}{C}\sum_{c=1}^C \frac{1}{n_c^2}\sum_{i,j} Q(X_{c,i}, X_{c,j}) -
\frac{1}{N^2}\sum_{p,q} Q(X_p, X_q)$. -/
def paperKernelTraceBetween {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) : ℝ :=
  (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
      ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) -
    (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q)

/-! ### Positivity, Zero-Trace Characterization, and Scale Invariance -/

theorem posSemidef_withinClassCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    (withinClassCov n H).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun p _ =>
    posSemidef_outerProd_self (H p - classMean n H p.1)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem posSemidef_betweenClassCov {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    (betweenClassCov n H).PosSemidef :=
  (Matrix.posSemidef_sum Finset.univ fun c _ =>
    posSemidef_outerProd_self (classMean n H c - globalMean n H)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem trace_withinClassCov_nonneg {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ Matrix.trace (withinClassCov n H) :=
  Finset.sum_nonneg fun _ _ => (posSemidef_withinClassCov n H).diag_nonneg

theorem trace_betweenClassCov_nonneg {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ Matrix.trace (betweenClassCov n H) :=
  Finset.sum_nonneg fun _ _ => (posSemidef_betweenClassCov n H).diag_nonneg

theorem trace_withinClassCov_eq_zero_iff {C d : ℕ} {n : Fin C → ℕ}
    (hN : 0 < totalSamples n)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (withinClassCov n H) = 0 ↔ ∀ p, H p = classMean n H p.1 := by
  have hN_ne : (totalSamples n : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [withinClassCov, Matrix.trace_smul, smul_eq_mul, mul_eq_zero, or_iff_right hN_ne,
    Matrix.trace_sum]
  simp_rw [trace_outerProd, real_inner_self_eq_norm_sq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

theorem trace_betweenClassCov_eq_zero_iff {C d : ℕ} {n : Fin C → ℕ}
    (hC : 0 < C)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (betweenClassCov n H) = 0 ↔ ∀ c, classMean n H c = globalMean n H := by
  have hC_ne : (C : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hC.ne')
  rw [betweenClassCov, Matrix.trace_smul, smul_eq_mul, mul_eq_zero, or_iff_right hC_ne,
    Matrix.trace_sum]
  simp_rw [trace_outerProd, real_inner_self_eq_norm_sq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

private theorem classMean_smul {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (c : Fin C) :
    classMean n (fun p => α • H p) c = α • classMean n H c := by
  simp only [classMean, ← Finset.smul_sum, smul_comm ((n c : ℝ)⁻¹) α]

private theorem globalMean_smul {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) :
    globalMean n (fun p => α • H p) = α • globalMean n H := by
  simp only [globalMean, ← Finset.smul_sum, smul_comm ((totalSamples n : ℝ)⁻¹) α]

theorem nc1Metric_smul {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : α ≠ 0) :
    nc1Metric n (fun p => α • H p) = nc1Metric n H := by
  have hw : withinClassCov n (fun p => α • H p) = (α ^ 2) • withinClassCov n H := by
    simp only [withinClassCov, classMean_smul, ← smul_sub, outerProd_smul_left,
      outerProd_smul_right, ← Finset.smul_sum, smul_smul]
    congr 1
    ring
  have hb : betweenClassCov n (fun p => α • H p) = (α ^ 2) • betweenClassCov n H := by
    simp only [betweenClassCov, classMean_smul, globalMean_smul, ← smul_sub,
      outerProd_smul_left, outerProd_smul_right, ← Finset.smul_sum, smul_smul]
    congr 1
    ring
  simp only [nc1Metric, hw, hb, Matrix.trace_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hα)

theorem kernelNc1_smul {C : ℕ} {α : Type*} (n : Fin C → ℕ) (Q : α → α → ℝ)
    (X : ((c : Fin C) × Fin (n c)) → α) {s : ℝ} (hs : s ≠ 0) :
    kernelNc1 n (fun x y => s * Q x y) X = kernelNc1 n Q X := by
  have hw : kernelTraceWithin n (fun x y => s * Q x y) X = s * kernelTraceWithin n Q X := by
    simp only [kernelTraceWithin, ← Finset.mul_sum, mul_left_comm _ s]
    ring
  have hb : kernelTraceBetween n (fun x y => s * Q x y) X = s * kernelTraceBetween n Q X := by
    simp only [kernelTraceBetween, ← Finset.mul_sum, mul_left_comm _ s]
    ring
  simp only [kernelNc1, hw, hb]
  exact mul_div_mul_left _ _ hs

/-! ### Exact Covariance Decompositions and Kernel Trace Identities -/

private theorem sum_class_eq_nsmul_classMean {C d : ℕ} {n : Fin C → ℕ}
    (hn : ∀ c, 0 < n c)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    (∑ i : Fin (n c), H ⟨c, i⟩) = (n c : ℝ) • classMean n H c := by
  have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'
  rw [classMean, smul_smul, mul_inv_cancel₀ hnc, one_smul]

private theorem sum_class_sub_classMean_eq_zero {C d : ℕ} {n : Fin C → ℕ}
    (hn : ∀ c, 0 < n c)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    (∑ i : Fin (n c), (H ⟨c, i⟩ - classMean n H c)) = 0 := by
  rw [Finset.sum_sub_distrib, sum_class_eq_nsmul_classMean hn H c, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ (n c), sub_self]

/-- General decomposition of $\widetilde{\mathbf{\Sigma}}_T(\mathbf{H})$ into within-class
covariance plus sample-count-weighted class-mean outer products, valid for all positive class
sizes without requiring class balance. -/
theorem totalUncenteredCov_eq_withinClassCov_add_weighted {C d : ℕ} {n : Fin C → ℕ}
    (hn : ∀ c, 0 < n c)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    totalUncenteredCov n H =
      withinClassCov n H +
        ((totalSamples n : ℝ)⁻¹) •
          ∑ c : Fin C, (n c : ℝ) • outerProd (classMean n H c) (classMean n H c) := by
  have hclass (c : Fin C) :
      (∑ i : Fin (n c), outerProd (H ⟨c, i⟩) (H ⟨c, i⟩)) =
        (∑ i : Fin (n c), outerProd (H ⟨c, i⟩ - classMean n H c) (H ⟨c, i⟩ - classMean n H c)) +
          (n c : ℝ) • outerProd (classMean n H c) (classMean n H c) := by
    have hsplit (i : Fin (n c)) :
        outerProd (H ⟨c, i⟩) (H ⟨c, i⟩) =
          outerProd (H ⟨c, i⟩ - classMean n H c) (H ⟨c, i⟩ - classMean n H c) +
            outerProd (H ⟨c, i⟩ - classMean n H c) (classMean n H c) +
            outerProd (classMean n H c) (H ⟨c, i⟩ - classMean n H c) +
            outerProd (classMean n H c) (classMean n H c) := by
      have hid : H ⟨c, i⟩ = (H ⟨c, i⟩ - classMean n H c) + classMean n H c :=
        (sub_add_cancel _ _).symm
      conv_lhs => rw [hid]
      rw [outerProd_add_left, outerProd_add_right, outerProd_add_right]
      abel
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [← outerProd_sum_left, ← outerProd_sum_right, sum_class_sub_classMean_eq_zero hn H c,
      outerProd_zero_left, outerProd_zero_right, add_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ (n c)]
  rw [totalUncenteredCov, withinClassCov, ← smul_add]
  congr 1
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => hclass c

private theorem sum_inner_sub_classMean {C d : ℕ} {n : Fin C → ℕ}
    (hn : ∀ c, 0 < n c)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    (∑ i : Fin (n c), ⟪H ⟨c, i⟩ - classMean n H c, H ⟨c, i⟩ - classMean n H c⟫_ℝ) =
      (∑ i : Fin (n c), ⟪H ⟨c, i⟩, H ⟨c, i⟩⟫_ℝ) -
        (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ j : Fin (n c), ⟪H ⟨c, i⟩, H ⟨c, j⟩⟫_ℝ := by
  have hnc : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn c).ne'
  have hterm (i : Fin (n c)) :
      ⟪H ⟨c, i⟩ - classMean n H c, H ⟨c, i⟩ - classMean n H c⟫_ℝ =
        ⟪H ⟨c, i⟩, H ⟨c, i⟩⟫_ℝ - 2 * ⟪H ⟨c, i⟩, classMean n H c⟫_ℝ +
          ⟪classMean n H c, classMean n H c⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (classMean n H c)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← sum_inner, sum_class_eq_nsmul_classMean hn H c, real_inner_smul_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmean :
      (n c : ℝ) * ⟪classMean n H c, classMean n H c⟫_ℝ =
        (1 / (n c : ℝ)) * ∑ i : Fin (n c), ∑ j : Fin (n c), ⟪H ⟨c, i⟩, H ⟨c, j⟩⟫_ℝ := by
    rw [classMean, real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp_rw [inner_sum]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul, one_div]
  linarith

/-- Exact kernel formula for $\mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H}))$ valid for arbitrary
positive class sizes. -/
theorem trace_withinClassCov_eq_kernel {C d : ℕ} {α : Type*} {n : Fin C → ℕ}
    (hn : ∀ c, 0 < n c)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (withinClassCov n H) = kernelTraceWithin n Q X := by
  rw [withinClassCov, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp_rw [trace_outerProd]
  rw [Fintype.sum_sigma]
  simp_rw [sum_inner_sub_classMean hn H, Finset.sum_sub_distrib, mul_sub]
  rw [kernelTraceWithin, Fintype.sum_sigma (f := fun p => Q (X p) (X p))]
  simp_rw [hQ, one_div]

private theorem inner_classMean_self {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    ⟪classMean n H c, classMean n H c⟫_ℝ =
      (1 / (n c : ℝ) ^ 2) * ∑ i : Fin (n c), ∑ j : Fin (n c), ⟪H ⟨c, i⟩, H ⟨c, j⟩⟫_ℝ := by
  rw [classMean, real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  rw [← mul_assoc, one_div, ← mul_inv, ← sq]

private theorem inner_classMean_globalMean {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    ⟪classMean n H c, globalMean n H⟫_ℝ =
      (1 / (n c : ℝ)) * ((1 / (totalSamples n : ℝ)) *
        ∑ i : Fin (n c), ∑ p, ⟪H ⟨c, i⟩, H p⟫_ℝ) := by
  rw [classMean, globalMean, real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum, one_div]

private theorem inner_globalMean_self {C d : ℕ} (n : Fin C → ℕ)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    ⟪globalMean n H, globalMean n H⟫_ℝ =
      (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, ⟪H p, H q⟫_ℝ := by
  rw [globalMean, real_inner_smul_left, real_inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  rw [← mul_assoc, one_div, ← mul_inv, ← sq]

/-- Exact kernel formula for $\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))$ valid for arbitrary
positive class sizes. -/
theorem trace_betweenClassCov_eq_kernel {C d : ℕ} {α : Type*} {n : Fin C → ℕ}
    (hC : 0 < C)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (betweenClassCov n H) = kernelTraceBetween n Q X := by
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [betweenClassCov, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp_rw [trace_outerProd]
  have hterm (c : Fin C) :
      ⟪classMean n H c - globalMean n H, classMean n H c - globalMean n H⟫_ℝ =
        ⟪classMean n H c, classMean n H c⟫_ℝ - 2 * ⟪classMean n H c, globalMean n H⟫_ℝ +
          ⟪globalMean n H, globalMean n H⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (globalMean n H)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, mul_sub, ← mul_assoc (C : ℝ)⁻¹ (C : ℝ), inv_mul_cancel₀ hC_ne, one_mul]
  simp_rw [inner_classMean_self, inner_classMean_globalMean, inner_globalMean_self,
    kernelTraceBetween]
  simp_rw [hQ]
  congr 1
  congr 1
  · simp [one_div]
  · simp_rw [mul_left_comm (1 / (n _ : ℝ)) (1 / (totalSamples n : ℝ))]
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Exact kernel representation of $\mathcal{N}\mathcal{C}_1(\mathbf{H})$ valid for arbitrary
positive class sizes. -/
theorem nc1Metric_eq_kernelNc1 {C d : ℕ} {α : Type*} {n : Fin C → ℕ}
    (hC : 0 < C) (hn : ∀ c, 0 < n c)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    nc1Metric n H = kernelNc1 n Q X := by
  rw [nc1Metric, kernelNc1, trace_withinClassCov_eq_kernel hn hQ,
    trace_betweenClassCov_eq_kernel hC hQ]

/-! ### Appendix A & Theorem 4.1: Balanced-Class Identities -/

/-- Under balanced classes $C n_c = N$, the total uncentered covariance decomposes as
$\widetilde{\mathbf{\Sigma}}_T(\mathbf{H}) = \mathbf{\Sigma}_W(\mathbf{H}) +
\widetilde{\mathbf{\Sigma}}_B(\mathbf{H})$. -/
theorem totalUncenteredCov_eq_of_balanced {C d : ℕ} {n : Fin C → ℕ}
    (hC : 0 < C) (hn : ∀ c, 0 < n c)
    (hbal : ∀ c : Fin C, C * n c = totalSamples n)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    totalUncenteredCov n H = withinClassCov n H + betweenUncenteredCov n H := by
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hN_ne : (totalSamples n : ℝ) ≠ 0 := cast_totalSamples_ne_zero hC hn
  rw [totalUncenteredCov_eq_withinClassCov_add_weighted hn H, betweenUncenteredCov]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]
  congr 1
  have hbc : (C : ℝ) * (n c : ℝ) = (totalSamples n : ℝ) := by
    exact_mod_cast hbal c
  calc
    (totalSamples n : ℝ)⁻¹ * (n c : ℝ)
      = ((C : ℝ)⁻¹ * (C : ℝ)) * ((totalSamples n : ℝ)⁻¹ * (n c : ℝ)) := by
          rw [inv_mul_cancel₀ hC_ne, one_mul]
    _ = (C : ℝ)⁻¹ * ((totalSamples n : ℝ)⁻¹ * ((C : ℝ) * (n c : ℝ))) := by ring
    _ = (C : ℝ)⁻¹ * ((totalSamples n : ℝ)⁻¹ * (totalSamples n : ℝ)) := by rw [hbc]
    _ = (C : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hN_ne, mul_one]

/-- Under balanced classes $C n_c = N$, the between-class covariance satisfies
$\mathbf{\Sigma}_B(\mathbf{H}) = \widetilde{\mathbf{\Sigma}}_B(\mathbf{H}) -
\mathbf{\Sigma}_G(\mathbf{H})$. -/
theorem betweenClassCov_eq_of_balanced {C d : ℕ} {n : Fin C → ℕ}
    (hC : 0 < C)
    (hbal : ∀ c : Fin C, C * n c = totalSamples n)
    (H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)) :
    betweenClassCov n H = betweenUncenteredCov n H - globalMeanOuter n H := by
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have havg : ((C : ℝ)⁻¹) • ∑ c : Fin C, classMean n H c = globalMean n H := by
    rw [globalMean, Fintype.sum_sigma, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [classMean, smul_smul]
    congr 1
    have hbc : (C : ℝ) * (n c : ℝ) = (totalSamples n : ℝ) := by
      exact_mod_cast hbal c
    rw [← mul_inv_rev, mul_comm (n c : ℝ), hbc]
  have hterm (c : Fin C) :
      outerProd (classMean n H c - globalMean n H) (classMean n H c - globalMean n H) =
        outerProd (classMean n H c) (classMean n H c) -
          outerProd (classMean n H c) (globalMean n H) -
          outerProd (globalMean n H) (classMean n H c) +
          globalMeanOuter n H := by
    rw [outerProd_sub_left, outerProd_sub_right, outerProd_sub_right, globalMeanOuter]
    abel
  rw [betweenClassCov]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← outerProd_sum_left, ← outerProd_sum_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ C, smul_add, smul_sub, smul_sub,
    ← outerProd_smul_left, ← outerProd_smul_right, havg, smul_smul, inv_mul_cancel₀ hC_ne,
    one_smul, ← betweenUncenteredCov]
  change betweenUncenteredCov n H - globalMeanOuter n H - globalMeanOuter n H +
    globalMeanOuter n H = betweenUncenteredCov n H - globalMeanOuter n H
  abel

private theorem trace_betweenUncenteredCov_eq_kernel {C d : ℕ} {α : Type*} (n : Fin C → ℕ)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (betweenUncenteredCov n H) =
      (1 / (C : ℝ)) * (∑ c : Fin C, (1 / (n c : ℝ) ^ 2) *
        ∑ i : Fin (n c), ∑ j : Fin (n c), Q (X ⟨c, i⟩) (X ⟨c, j⟩)) := by
  rw [betweenUncenteredCov, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp_rw [trace_outerProd, inner_classMean_self, hQ, one_div]

private theorem trace_globalMeanOuter_eq_kernel {C d : ℕ} {α : Type*} (n : Fin C → ℕ)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (globalMeanOuter n H) =
      (1 / (totalSamples n : ℝ) ^ 2) * ∑ p, ∑ q, Q (X p) (X q) := by
  rw [globalMeanOuter, trace_outerProd, inner_globalMean_self]
  simp_rw [hQ]

/-- Under balanced classes $C n_c = N$, $\mathrm{tr}(\mathbf{\Sigma}_W(\mathbf{H}))$ equals
`paperKernelTraceWithin n Q X`. -/
theorem trace_withinClassCov_eq_of_balanced {C d : ℕ} {α : Type*} {n : Fin C → ℕ}
    (hC : 0 < C) (hn : ∀ c, 0 < n c)
    (hbal : ∀ c : Fin C, C * n c = totalSamples n)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (withinClassCov n H) = paperKernelTraceWithin n Q X := by
  have htot := congrArg Matrix.trace (totalUncenteredCov_eq_of_balanced hC hn hbal H)
  rw [Matrix.trace_add] at htot
  have htrT : Matrix.trace (totalUncenteredCov n H) =
      (1 / (totalSamples n : ℝ)) * ∑ p, Q (X p) (X p) := by
    rw [totalUncenteredCov, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    simp_rw [trace_outerProd, ← hQ, one_div]
  rw [paperKernelTraceWithin, ← htrT, ← trace_betweenUncenteredCov_eq_kernel n hQ]
  linarith

/-- Under balanced classes $C n_c = N$, $\mathrm{tr}(\mathbf{\Sigma}_B(\mathbf{H}))$ equals
`paperKernelTraceBetween n Q X`. -/
theorem trace_betweenClassCov_eq_of_balanced {C d : ℕ} {α : Type*} {n : Fin C → ℕ}
    (hC : 0 < C)
    (hbal : ∀ c : Fin C, C * n c = totalSamples n)
    {H : ((c : Fin C) × Fin (n c)) → EuclideanSpace ℝ (Fin d)}
    {Q : α → α → ℝ} {X : ((c : Fin C) × Fin (n c)) → α}
    (hQ : ∀ p q, Q (X p) (X q) = ⟪H p, H q⟫_ℝ) :
    Matrix.trace (betweenClassCov n H) = paperKernelTraceBetween n Q X := by
  have hbet := congrArg Matrix.trace (betweenClassCov_eq_of_balanced hC hbal H)
  rw [Matrix.trace_sub, trace_betweenUncenteredCov_eq_kernel n hQ,
    trace_globalMeanOuter_eq_kernel n hQ] at hbet
  exact hbet

/-! ### Imbalanced-Class Counterexample and Non-Vacuity Witnesses -/

/-- Concrete two-class imbalanced Euclidean counterexample (`C = 2`, `n = ![1, 2]`, `d = 1`)
showing that `paperKernelTraceWithin` and `paperKernelTraceBetween` fail when class sizes are
unequal and can take negative values (`-1 / 6` and `-4 / 9`). -/
theorem exists_imbalanced_thm_cov_trace_Q_counterexample :
    ∃ (n : Fin 2 → ℕ)
      (H H' : ((c : Fin 2) × Fin (n c)) → EuclideanSpace ℝ (Fin 1)),
      n = ![1, 2] ∧
      (∀ c, 0 < n c) ∧
      Matrix.trace (withinClassCov n H) = 0 ∧
      paperKernelTraceWithin n (fun x y => ⟪x, y⟫_ℝ) H = -1 / 6 ∧
      Matrix.trace (betweenClassCov n H') = 10 / 9 ∧
      paperKernelTraceBetween n (fun x y => ⟪x, y⟫_ℝ) H' = -4 / 9 := by
  let n : Fin 2 → ℕ := ![1, 2]
  let H : ((c : Fin 2) × Fin (n c)) → EuclideanSpace ℝ (Fin 1) :=
    fun p => ![(!₂[1] : EuclideanSpace ℝ (Fin 1)), (!₂[0] : EuclideanSpace ℝ (Fin 1))] p.1
  let H' : ((c : Fin 2) × Fin (n c)) → EuclideanSpace ℝ (Fin 1) :=
    fun p => ![(!₂[1] : EuclideanSpace ℝ (Fin 1)), (!₂[3] : EuclideanSpace ℝ (Fin 1))] p.1
  have hn : ∀ c, 0 < n c := by
    intro c
    fin_cases c <;> simp [n]
  have hN : totalSamples n = 3 := by
    simp [totalSamples, n, Fin.sum_univ_two]
  have h_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [mul_comm]
  have h_within : Matrix.trace (withinClassCov n H) = 0 := by
    rw [trace_withinClassCov_eq_kernel hn (fun _ _ => rfl)]
    dsimp only [kernelTraceWithin]
    simp_rw [h_inner_eq]
    simp [hN, Fintype.sum_sigma, Fin.sum_univ_two, H, n]
  have h_paper_within : paperKernelTraceWithin n (fun x y => ⟪x, y⟫_ℝ) H = -1 / 6 := by
    dsimp only [paperKernelTraceWithin]
    simp_rw [h_inner_eq]
    simp [hN, Fintype.sum_sigma, Fin.sum_univ_two, H, n]
    norm_num
  have h_between : Matrix.trace (betweenClassCov n H') = 10 / 9 := by
    rw [trace_betweenClassCov_eq_kernel (by decide : 0 < 2) (fun _ _ => rfl)]
    dsimp only [kernelTraceBetween]
    simp_rw [h_inner_eq]
    simp [hN, Fintype.sum_sigma, Fin.sum_univ_two, H', n]
    norm_num
  have h_paper_between : paperKernelTraceBetween n (fun x y => ⟪x, y⟫_ℝ) H' = -4 / 9 := by
    dsimp only [paperKernelTraceBetween]
    simp_rw [h_inner_eq]
    simp [hN, Fintype.sum_sigma, Fin.sum_univ_two, H', n]
    norm_num
  exact ⟨n, H, H', rfl, hn, h_within, h_paper_within, h_between, h_paper_between⟩

/-- Non-vacuity witness: a concrete two-layer ReLU FCN with `d₀ = 2`, `d₁ = 3`, `d₂ = 1`
and non-zero weights and biases evaluated on a concrete input vector. -/
theorem exists_nontrivial_twoLayerFCN_witness :
    ∃ (net : TwoLayerFCN 2 3 1 (fun t => max t 0)) (x : EuclideanSpace ℝ (Fin 2)),
      net.W₁ ≠ 0 ∧ net.W₂ ≠ 0 ∧
      net.eval x = !₂[3] ∧
      empiricalPreKernel net x x = 8 ∧
      empiricalPostKernel net x x = 8 := by
  let net : TwoLayerFCN 2 3 1 (fun t => max t 0) :=
    { W₁ := Matrix.of ![![1, 0], ![0, 1], ![1, -1]]
      b₁ := ![0, 1, -1]
      W₂ := Matrix.of ![![2, -1, 1]]
      b₂ := ![1] }
  let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  have hW₁ : net.W₁ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [net] at h00
  have hW₂ : net.W₂ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [net] at h00
  have heval : net.eval x = !₂[3] := by
    ext i
    fin_cases i
    simp [net, x, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have h_inner3 (u : EuclideanSpace ℝ (Fin 3)) :
      ⟪u, u⟫_ℝ = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [add_assoc]
  have hpre : empiricalPreKernel net x x = 8 := by
    rw [empiricalPreKernel, h_inner3]
    simp [net, x, Fin.sum_univ_two]
    norm_num
  have hpost : empiricalPostKernel net x x = 8 := by
    rw [empiricalPostKernel, h_inner3]
    simp [net, x, Fin.sum_univ_two]
    norm_num
  exact ⟨net, x, hW₁, hW₂, heval, hpre, hpost⟩

end Papers.arxiv_2406_02105
