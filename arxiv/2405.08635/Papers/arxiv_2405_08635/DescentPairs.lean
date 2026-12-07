module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Aragón-Artacho, Weiwei Cai,
   Yair Censor, Aviv Gibali, Chongyuan Shui, and David Torregrosa-Belén, "Approaches to iterative
   algorithms for solving nonlinear equations with an application in tomographic absorption
   spectroscopy", arXiv:2405.08635 (v1), https://arxiv.org/abs/2405.08635v1. Original paper
   copyright (c) 2024 the author(s) (supplied notice: (c) 2022 Communications in Optimization
   Theory), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Descent Pairs Algorithm for Diagonal-Linear Coupled Systems

This module formalizes the mathematical framework and algorithmic scheme for coupled nonlinear
operator systems $\beta_k(x, y) = b^k$ ($k \in \{1, \dots, W\}$) on $\mathbb{R}^M \times
\mathbb{R}^M$ in which each operator acts linearly on the second variable via a nonsingular
diagonal matrix $\mathrm{diag}(\widetilde{\beta}_k(x))$. Eliminating the linear variable $y$ via a
pivot equation $t$ reduces feasibility in $x$ to the single-variable ratio system
$\mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_k(x) = \mathrm{diag}(b^t)^{-1}b^k$
($k \neq t$) and motivates the sequential derivative-free Descent Pairs Algorithm (DPA).

## Main declarations

* `Papers.arxiv_2405_08635.nonzeroVec`, `Papers.arxiv_2405_08635.diagLin`,
  `Papers.arxiv_2405_08635.diagInvLin`: the set $\mathbb{R}_{\neq 0}^M$ of vectors with all
  nonzero components and the linear operators induced by $\mathrm{diag}(u)$ and
  $\mathrm{diag}(u)^{-1}$ on `EuclideanSpace ℝ (Fin M)`.
* `Papers.arxiv_2405_08635.IsDiagLinearSecond`: structural assumption $\beta_k(x, y) =
  \mathrm{diag}(\widetilde{\beta}_k(x)) y$ with $\widetilde{\beta}_k(x) \in \mathbb{R}_{\neq 0}^M$.
* `Papers.arxiv_2405_08635.IsDescentDirection`,
  `Papers.arxiv_2405_08635.lineDeriv_eq_inner_gradient`,
  `Papers.arxiv_2405_08635.tendsto_slope_eq_inner_gradient`,
  `Papers.arxiv_2405_08635.isDescentDirection_iff_lineDeriv`,
  `Papers.arxiv_2405_08635.IsDescentDirection.eventually_lt_nhdsGT`,
  `Papers.arxiv_2405_08635.not_isDescentDirection_zero`: descent directions on Euclidean space and
  the equivalence between inner-product gradient negativity, line-derivative negativity, and local
  strict decrease along positive rays.
* `Papers.arxiv_2405_08635.residualLeastSquares`,
  `Papers.arxiv_2405_08635.IsEverywhereDescentPair`,
  `Papers.arxiv_2405_08635.not_isEverywhereDescentPair_of_eq`,
  `Papers.arxiv_2405_08635.IsDescentPair`, `Papers.arxiv_2405_08635.IsDescentPairOn`:
  half-squared residual objective $\frac{1}{2}\|u - f(x)\|^2$ and descent-pair predicates.
* `Papers.arxiv_2405_08635.ratioOp`, `Papers.arxiv_2405_08635.ratioTarget`,
  `Papers.arxiv_2405_08635.ratioOp_self_eq_ratioTarget_self`,
  `Papers.arxiv_2405_08635.IsRatioDescentFamilyOn`: pivot-normalized ratio operators
  $f_k(x) = \mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_k(x)$, target ratios
  $u^k = \mathrm{diag}(b^t)^{-1}b^k$, and the family-level descent-pair condition.
* `Papers.arxiv_2405_08635.exists_sol_iff_forall_ratioOp_eq`,
  `Papers.arxiv_2405_08635.exists_nonzeroVec_sol_iff_forall_ratioOp_eq`,
  `Papers.arxiv_2405_08635.sol_snd_eq_diagInvLin`: exact reduction of the coupled $(x, y)$-system
  to the $(W - 1)$-equation ratio system in $x$ and uniqueness of the $y$-component at a solution.
* `Papers.arxiv_2405_08635.ratioLeastSquaresSum`,
  `Papers.arxiv_2405_08635.ratioLeastSquaresSum_eq_zero_iff`,
  `Papers.arxiv_2405_08635.isMinOn_ratioLeastSquaresSum_iff`: least-squares objective for the
  reduced $x$-system and characterization of its minimizers when a consistent solution exists.
* `Papers.arxiv_2405_08635.dpaXInnerStep`, `Papers.arxiv_2405_08635.dpaXSweep`,
  `Papers.arxiv_2405_08635.dpaYInnerStep`, `Papers.arxiv_2405_08635.dpaYSweep`,
  `Papers.arxiv_2405_08635.dpaStep`, `Papers.arxiv_2405_08635.dpaIter`,
  `Papers.arxiv_2405_08635.dpaXInnerStep_pivot_eq`,
  `Papers.arxiv_2405_08635.dpaStep_fixed_of_sol`,
  `Papers.arxiv_2405_08635.dpaIter_fixed_of_sol`,
  `Papers.arxiv_2405_08635.dpaYSweep_sub_sol_apply`,
  `Papers.arxiv_2405_08635.tendsto_dpaIter_snd_of_sol_fst`: the Descent Pairs Algorithm (DPA),
  fixed-point stability of system solutions, coordinatewise product contraction of the $y$-sweep,
  and linear convergence of $y^\ell \to y^*$ at a solution $x^*$.

## Source correspondence

* Section 3 (`COT_tem-_Rev_AFP_110524.tex` lines 445–591, `arXiv:2405.08635v1`):
  - Nonzero-component set $\mathbb{R}_{\neq 0}^M$ (line 454): `Papers.arxiv_2405_08635.nonzeroVec`.
  - Assumption 1 (lines 456–465): `Papers.arxiv_2405_08635.IsDiagLinearSecond`,
    `Papers.arxiv_2405_08635.diagLin`, `Papers.arxiv_2405_08635.diagInvLin`.
  - Definition 3.1(i) (lines 469–476): `Papers.arxiv_2405_08635.IsDescentDirection`,
    `Papers.arxiv_2405_08635.lineDeriv_eq_inner_gradient`,
    `Papers.arxiv_2405_08635.tendsto_slope_eq_inner_gradient`,
    `Papers.arxiv_2405_08635.isDescentDirection_iff_lineDeriv`,
    `Papers.arxiv_2405_08635.IsDescentDirection.eventually_lt_nhdsGT`.
  - Definition 3.1(ii) (lines 478–488): `Papers.arxiv_2405_08635.residualLeastSquares`,
    `Papers.arxiv_2405_08635.IsEverywhereDescentPair`,
    `Papers.arxiv_2405_08635.not_isEverywhereDescentPair_of_eq`,
    `Papers.arxiv_2405_08635.IsDescentPair`, `Papers.arxiv_2405_08635.IsDescentPairOn`.
  - Assumption 2 (lines 491–505): `Papers.arxiv_2405_08635.ratioOp`,
    `Papers.arxiv_2405_08635.ratioTarget`,
    `Papers.arxiv_2405_08635.ratioOp_self_eq_ratioTarget_self`,
    `Papers.arxiv_2405_08635.IsRatioDescentFamilyOn`.
  - Lemma 3.2 (lines 517–541): `Papers.arxiv_2405_08635.exists_sol_iff_forall_ratioOp_eq`,
    `Papers.arxiv_2405_08635.exists_nonzeroVec_sol_iff_forall_ratioOp_eq`,
    `Papers.arxiv_2405_08635.sol_snd_eq_diagInvLin`.
  - Reduced least-squares problem (lines 550–554): `Papers.arxiv_2405_08635.ratioLeastSquaresSum`,
    `Papers.arxiv_2405_08635.ratioLeastSquaresSum_nonneg`,
    `Papers.arxiv_2405_08635.ratioLeastSquaresSum_eq_zero_iff`,
    `Papers.arxiv_2405_08635.isMinOn_ratioLeastSquaresSum_iff`.
  - Algorithm 2 (lines 572–584): `Papers.arxiv_2405_08635.dpaXInnerStep`,
    `Papers.arxiv_2405_08635.dpaXSweep`, `Papers.arxiv_2405_08635.dpaYInnerStep`,
    `Papers.arxiv_2405_08635.dpaYSweep`, `Papers.arxiv_2405_08635.dpaStep`,
    `Papers.arxiv_2405_08635.dpaIter`, `Papers.arxiv_2405_08635.dpaXInnerStep_pivot_eq`,
    `Papers.arxiv_2405_08635.dpaStep_fixed_of_sol`,
    `Papers.arxiv_2405_08635.dpaIter_fixed_of_sol`,
    `Papers.arxiv_2405_08635.dpaYSweep_sub_sol_apply`,
    `Papers.arxiv_2405_08635.tendsto_dpaIter_snd_of_sol_fst`.
-/

public section

namespace Papers.arxiv_2405_08635

open Filter Set
open scoped Topology

noncomputable section

/-! ### Nonzero-component vectors and diagonal linear operators -/

/-- The subset $\mathbb{R}_{\neq 0}^M$ of `EuclideanSpace ℝ (Fin M)` consisting of vectors whose
coordinates are all nonzero. -/
@[expose]
def nonzeroVec (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {x | ∀ j, x j ≠ 0}

/-- Definitional characterization of `nonzeroVec`. -/
theorem nonzeroVec_def (M : ℕ) : nonzeroVec M = {x | ∀ j, x j ≠ 0} := rfl

@[simp, grind =]
theorem mem_nonzeroVec_iff {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} :
    x ∈ nonzeroVec M ↔ ∀ j, x j ≠ 0 := Iff.rfl

/-- The linear endomorphism of `EuclideanSpace ℝ (Fin M)` given by multiplication by the diagonal
matrix $\mathrm{diag}(u)$. -/
@[expose]
def diagLin {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanLin (Matrix.diagonal u.ofLp)

/-- Definitional characterization of `diagLin`. -/
theorem diagLin_def {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    diagLin u = Matrix.toEuclideanLin (Matrix.diagonal u.ofLp) := rfl

/-- The linear endomorphism of `EuclideanSpace ℝ (Fin M)` given by multiplication by the matrix
inverse $\mathrm{diag}(u)^{-1}$. -/
@[expose]
def diagInvLin {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanLin (Matrix.diagonal u.ofLp)⁻¹

/-- Definitional characterization of `diagInvLin`. -/
theorem diagInvLin_def {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    diagInvLin u = Matrix.toEuclideanLin (Matrix.diagonal u.ofLp)⁻¹ := rfl

@[simp, grind =]
theorem diagLin_apply {M : ℕ} (u y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    diagLin u y j = u j * y j := by
  simp [diagLin, Matrix.mulVec_diagonal]

private lemma inv_diagonal_of_mem_nonzeroVec {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ nonzeroVec M) :
    (Matrix.diagonal u.ofLp)⁻¹ = Matrix.diagonal (fun j ↦ (u j)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext j
  exact mul_inv_cancel₀ (hu j)

/-- For $u \in \mathbb{R}_{\neq 0}^M$, applying $\mathrm{diag}(u)^{-1}$ multiplies each coordinate
$j$ by $(u_j)^{-1}$. -/
theorem diagInvLin_apply_of_mem_nonzeroVec {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ nonzeroVec M) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    diagInvLin u y j = (u j)⁻¹ * y j := by
  rw [diagInvLin, inv_diagonal_of_mem_nonzeroVec hu]
  simp [Matrix.mulVec_diagonal]

/-- For $u \in \mathbb{R}_{\neq 0}^M$, $\mathrm{diag}(u)$ is a left inverse to
$\mathrm{diag}(u)^{-1}$ on `EuclideanSpace ℝ (Fin M)`. -/
theorem diagLin_diagInvLin {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ nonzeroVec M) (y : EuclideanSpace ℝ (Fin M)) :
    diagLin u (diagInvLin u y) = y := by
  ext j
  rw [diagLin_apply, diagInvLin_apply_of_mem_nonzeroVec hu, mul_inv_cancel_left₀ (hu j)]

/-- For $u \in \mathbb{R}_{\neq 0}^M$, $\mathrm{diag}(u)^{-1}$ is a left inverse to
$\mathrm{diag}(u)$ on `EuclideanSpace ℝ (Fin M)`. -/
theorem diagInvLin_diagLin {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ nonzeroVec M) (y : EuclideanSpace ℝ (Fin M)) :
    diagInvLin u (diagLin u y) = y := by
  ext j
  rw [diagInvLin_apply_of_mem_nonzeroVec hu, diagLin_apply, inv_mul_cancel_left₀ (hu j)]

/-- For $u \in \mathbb{R}_{\neq 0}^M$, every coordinate of $\mathrm{diag}(u)^{-1} u$ equals $1$. -/
theorem diagInvLin_self_apply {M : ℕ} {u : EuclideanSpace ℝ (Fin M)}
    (hu : u ∈ nonzeroVec M) (j : Fin M) :
    diagInvLin u u j = 1 := by
  rw [diagInvLin_apply_of_mem_nonzeroVec hu, inv_mul_cancel₀ (hu j)]

/-! ### Diagonal-linear structure in the second variable -/

/-- Structural condition stating that each operator $\beta_k(x, y)$ ($k \in \{1, \dots, W\}$) acts
linearly on $y$ via multiplication by the nonsingular diagonal matrix
$\mathrm{diag}(\widetilde{\beta}_k(x))$ with $\widetilde{\beta}_k(x) \in \mathbb{R}_{\neq 0}^M$. -/
@[expose]
def IsDiagLinearSecond {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ k x, βTilde k x ∈ nonzeroVec M) ∧ ∀ k x y, β k (x, y) = diagLin (βTilde k x) y

/-- Definitional characterization of `IsDiagLinearSecond`. -/
theorem isDiagLinearSecond_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) :
    IsDiagLinearSecond β βTilde =
      ((∀ k x, βTilde k x ∈ nonzeroVec M) ∧ ∀ k x y, β k (x, y) = diagLin (βTilde k x) y) := rfl

@[simp, grind =]
theorem isDiagLinearSecond_iff {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} :
    IsDiagLinearSecond β βTilde ↔
      (∀ k x, βTilde k x ∈ nonzeroVec M) ∧ ∀ k x y, β k (x, y) = diagLin (βTilde k x) y := Iff.rfl

/-! ### Descent directions on Euclidean space -/

/-- A vector $v \in \mathbb{R}^M$ is a descent direction for $g : \mathbb{R}^M \to \mathbb{R}$ at
$x \in \mathbb{R}^M$ if $g$ is Fréchet differentiable at $x$ and $\langle \nabla g(x), v \rangle
< 0$. -/
@[expose]
def IsDescentDirection {M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (x v : EuclideanSpace ℝ (Fin M)) : Prop :=
  DifferentiableAt ℝ g x ∧ inner ℝ (gradient g x) v < 0

/-- Definitional characterization of `IsDescentDirection`. -/
theorem isDescentDirection_def {M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (x v : EuclideanSpace ℝ (Fin M)) :
    IsDescentDirection g x v = (DifferentiableAt ℝ g x ∧ inner ℝ (gradient g x) v < 0) := rfl

@[simp, grind =]
theorem isDescentDirection_iff {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {x v : EuclideanSpace ℝ (Fin M)} :
    IsDescentDirection g x v ↔ DifferentiableAt ℝ g x ∧ inner ℝ (gradient g x) v < 0 := Iff.rfl

/-- If $g : \mathbb{R}^M \to \mathbb{R}$ is Fréchet differentiable at $x$, its line derivative at
$x$ along $v$ equals the Euclidean inner product $\langle \nabla g(x), v \rangle$. -/
theorem lineDeriv_eq_inner_gradient {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {x : EuclideanSpace ℝ (Fin M)} (hg : DifferentiableAt ℝ g x)
    (v : EuclideanSpace ℝ (Fin M)) :
    lineDeriv ℝ g x v = inner ℝ (gradient g x) v := by
  rw [hg.lineDeriv_eq_fderiv, inner_gradient_left]

/-- If $g : \mathbb{R}^M \to \mathbb{R}$ is Fréchet differentiable at $x$, the difference quotient
$(g(x + t v) - g(x)) / t$ converges to $\langle \nabla g(x), v \rangle$ as $t \to 0$, $t \neq 0$. -/
theorem tendsto_slope_eq_inner_gradient {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {x : EuclideanSpace ℝ (Fin M)} (hg : DifferentiableAt ℝ g x)
    (v : EuclideanSpace ℝ (Fin M)) :
    Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t) (𝓝[≠] 0)
      (𝓝 (inner ℝ (gradient g x) v)) := by
  have h := (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  rw [← inner_gradient_left] at h
  simpa only [smul_eq_mul, inv_mul_eq_div] using h

/-- Characterization of `IsDescentDirection` in terms of the line derivative $g'(x; v) < 0$. -/
theorem isDescentDirection_iff_lineDeriv {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {x v : EuclideanSpace ℝ (Fin M)} :
    IsDescentDirection g x v ↔ DifferentiableAt ℝ g x ∧ lineDeriv ℝ g x v < 0 := by
  rw [isDescentDirection_iff]
  exact and_congr_right fun hg ↦ by rw [lineDeriv_eq_inner_gradient hg]

/-- Moving from $x$ along a descent direction $v$ strictly decreases $g$ for all sufficiently small
positive step sizes $t > 0$. -/
theorem IsDescentDirection.eventually_lt_nhdsGT {M : ℕ} {g : EuclideanSpace ℝ (Fin M) → ℝ}
    {x v : EuclideanSpace ℝ (Fin M)} (h : IsDescentDirection g x v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, g (x + t • v) < g x := by
  obtain ⟨hg, hneg⟩ := h
  have hslope :
      Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t) (𝓝[>] 0)
        (𝓝 (inner ℝ (gradient g x) v)) :=
    (tendsto_slope_eq_inner_gradient hg v).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (g (x + t • v) - g x) / t < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have hmul : (g (x + t • v) - g x) / t * t < 0 * t := mul_lt_mul_of_pos_right ht htpos
  rw [div_mul_cancel₀ _ htpos.ne', zero_mul] at hmul
  linarith

/-- The zero vector is never a descent direction for any function at any point. -/
theorem not_isDescentDirection_zero {M : ℕ} (g : EuclideanSpace ℝ (Fin M) → ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    ¬ IsDescentDirection g x 0 := by
  simp

/-! ### Residual least-squares objectives, descent pairs, and ratio families -/

/-- The half-squared Euclidean residual objective $g(x) = \frac{1}{2}\|u - f(x)\|^2$ associated
with an operator $f : \mathbb{R}^M \to \mathbb{R}^N$ and target vector $u \in \mathbb{R}^N$. -/
@[expose]
def residualLeastSquares {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * ‖u - f x‖ ^ 2

/-- Definitional characterization of `residualLeastSquares`. -/
theorem residualLeastSquares_def {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N)) :
    residualLeastSquares f u = fun x ↦ (1 / 2 : ℝ) * ‖u - f x‖ ^ 2 := rfl

@[simp, grind =]
theorem residualLeastSquares_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin M)) :
    residualLeastSquares f u x = (1 / 2 : ℝ) * ‖u - f x‖ ^ 2 := rfl

/-- Symmetry of the residual norm: $\frac{1}{2}\|u - f(x)\|^2 = \frac{1}{2}\|f(x) - u\|^2$. -/
theorem residualLeastSquares_eq_norm_sub_comm {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin M)) :
    residualLeastSquares f u x = (1 / 2 : ℝ) * ‖f x - u‖ ^ 2 := by
  rw [residualLeastSquares_apply, norm_sub_rev]

/-- The half-squared residual objective is everywhere nonnegative. -/
theorem residualLeastSquares_nonneg {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin M)) :
    0 ≤ residualLeastSquares f u x := by
  rw [residualLeastSquares_apply]
  positivity

/-- The half-squared residual objective vanishes at $x$ if and only if $f(x) = u$. -/
theorem residualLeastSquares_eq_zero_iff {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N)} {x : EuclideanSpace ℝ (Fin M)} :
    residualLeastSquares f u x = 0 ↔ f x = u := by
  rw [residualLeastSquares_eq_norm_sub_comm]
  simp [sub_eq_zero]

/-- Literal everywhere descent-pair predicate requiring $u - f(x)$ to be a descent direction for
$\frac{1}{2}\|u - f(\cdot)\|^2$ at every $x \in \mathbb{R}^M$ without excluding solutions of
$f(x) = u$. -/
@[expose]
def IsEverywhereDescentPair {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ x, IsDescentDirection (residualLeastSquares f u) x (u - f x)

/-- Definitional characterization of `IsEverywhereDescentPair`. -/
theorem isEverywhereDescentPair_def {M : ℕ}
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) (u : EuclideanSpace ℝ (Fin M)) :
    IsEverywhereDescentPair f u =
      ∀ x, IsDescentDirection (residualLeastSquares f u) x (u - f x) := rfl

@[simp, grind =]
theorem isEverywhereDescentPair_iff {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {u : EuclideanSpace ℝ (Fin M)} :
    IsEverywhereDescentPair f u ↔
      ∀ x, IsDescentDirection (residualLeastSquares f u) x (u - f x) := Iff.rfl

/-- Whenever $f(x^*) = u$ admits a solution $x^*$, the unguarded predicate
`IsEverywhereDescentPair f u` cannot hold because the residual direction $u - f(x^*) = 0$ is not a
descent direction. -/
theorem not_isEverywhereDescentPair_of_eq {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {u xStar : EuclideanSpace ℝ (Fin M)} (hx : f xStar = u) :
    ¬ IsEverywhereDescentPair f u := by
  intro h
  have h0 := h xStar
  rw [hx, sub_self] at h0
  exact not_isDescentDirection_zero _ _ h0

/-- A self-map $f : \mathbb{R}^M \to \mathbb{R}^M$ and target $u \in \mathbb{R}^M$ form a descent
pair on $\mathbb{R}^M$ if $\frac{1}{2}\|u - f(\cdot)\|^2$ is differentiable everywhere and
$u - f(x)$ is a descent direction at every non-solution $x$ ($f(x) \neq u$). -/
@[expose]
def IsDescentPair {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ x, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
    ∀ x, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x)

/-- Definitional characterization of `IsDescentPair`. -/
theorem isDescentPair_def {M : ℕ} (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) :
    IsDescentPair f u =
      ((∀ x, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
        ∀ x, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x)) := rfl

@[simp, grind =]
theorem isDescentPair_iff {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {u : EuclideanSpace ℝ (Fin M)} :
    IsDescentPair f u ↔
      (∀ x, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
        ∀ x, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x) := Iff.rfl

/-- Domain-localized descent-pair predicate on $U \subseteq \mathbb{R}^M$: the residual objective
$\frac{1}{2}\|u - f(\cdot)\|^2$ is differentiable at every $x \in U$, and $u - f(x)$ is a descent
direction at every $x \in U$ with $f(x) \neq u$. -/
@[expose]
def IsDescentPairOn {M : ℕ} (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
    ∀ x ∈ U, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x)

/-- Definitional characterization of `IsDescentPairOn`. -/
theorem isDescentPairOn_def {M : ℕ} (U : Set (EuclideanSpace ℝ (Fin M)))
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)) (u : EuclideanSpace ℝ (Fin M)) :
    IsDescentPairOn U f u =
      ((∀ x ∈ U, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
        ∀ x ∈ U, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x)) := rfl

@[simp, grind =]
theorem isDescentPairOn_iff {M : ℕ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {u : EuclideanSpace ℝ (Fin M)} :
    IsDescentPairOn U f u ↔
      (∀ x ∈ U, DifferentiableAt ℝ (residualLeastSquares f u) x) ∧
        ∀ x ∈ U, f x ≠ u → IsDescentDirection (residualLeastSquares f u) x (u - f x) := Iff.rfl

/-- `IsDescentPairOn` on `Set.univ` coincides with global `IsDescentPair`. -/
theorem isDescentPairOn_univ_iff {M : ℕ}
    {f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)} {u : EuclideanSpace ℝ (Fin M)} :
    IsDescentPairOn Set.univ f u ↔ IsDescentPair f u := by simp

/-- Pivot-normalized ratio operator
$f_k(x) = \mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_k(x)$ for pivot index $t$ and
equation index $k$. -/
@[expose]
def ratioOp {M W : ℕ} (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (t k : Fin W) (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  diagInvLin (βTilde t x) (βTilde k x)

/-- Definitional characterization of `ratioOp`. -/
theorem ratioOp_def {M W : ℕ} (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (t k : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    ratioOp βTilde t k x = diagInvLin (βTilde t x) (βTilde k x) := rfl

@[simp, grind =]
theorem ratioOp_apply {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (t k : Fin W) (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    ratioOp βTilde t k x j = diagInvLin (βTilde t x) (βTilde k x) j := rfl

/-- Coordinatewise evaluation of `ratioOp` when
$\widetilde{\beta}_t(x) \in \mathbb{R}_{\neq 0}^M$. -/
theorem ratioOp_apply_of_mem_nonzeroVec {M W : ℕ}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {t : Fin W} (k : Fin W) {x : EuclideanSpace ℝ (Fin M)}
    (hβt : βTilde t x ∈ nonzeroVec M) (j : Fin M) :
    ratioOp βTilde t k x j = (βTilde t x j)⁻¹ * βTilde k x j :=
  diagInvLin_apply_of_mem_nonzeroVec hβt (βTilde k x) j

/-- Pivot-normalized target vector $u^k = \mathrm{diag}(b^t)^{-1} b^k$ for pivot index $t$ and
equation index $k$. -/
@[expose]
def ratioTarget {M W : ℕ} (b : Fin W → EuclideanSpace ℝ (Fin M)) (t k : Fin W) :
    EuclideanSpace ℝ (Fin M) :=
  diagInvLin (b t) (b k)

/-- Definitional characterization of `ratioTarget`. -/
theorem ratioTarget_def {M W : ℕ} (b : Fin W → EuclideanSpace ℝ (Fin M)) (t k : Fin W) :
    ratioTarget b t k = diagInvLin (b t) (b k) := rfl

@[simp, grind =]
theorem ratioTarget_apply {M W : ℕ} (b : Fin W → EuclideanSpace ℝ (Fin M)) (t k : Fin W)
    (j : Fin M) :
    ratioTarget b t k j = diagInvLin (b t) (b k) j := rfl

/-- Coordinatewise evaluation of `ratioTarget` when $b^t \in \mathbb{R}_{\neq 0}^M$. -/
theorem ratioTarget_apply_of_mem_nonzeroVec {M W : ℕ}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} (k : Fin W)
    (hbt : b t ∈ nonzeroVec M) (j : Fin M) :
    ratioTarget b t k j = (b t j)⁻¹ * b k j :=
  diagInvLin_apply_of_mem_nonzeroVec hbt (b k) j

/-- At the pivot index $k = t$, both `ratioOp` and `ratioTarget` evaluate to the all-ones vector
whenever $\widetilde{\beta}_t(x)$ and $b^t$ lie in $\mathbb{R}_{\neq 0}^M$, so the pivot equation
has identically zero residual. -/
theorem ratioOp_self_eq_ratioTarget_self {M W : ℕ}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {x : EuclideanSpace ℝ (Fin M)}
    (hβt : βTilde t x ∈ nonzeroVec M) (hbt : b t ∈ nonzeroVec M) :
    ratioOp βTilde t t x = ratioTarget b t t := by
  ext j
  rw [ratioOp_apply, ratioTarget_apply, diagInvLin_self_apply hβt, diagInvLin_self_apply hbt]

/-- Family-level descent-pair condition on $U \subseteq \mathbb{R}^M$ with pivot index $t$:
$b^t \in \mathbb{R}_{\neq 0}^M$, each non-pivot ratio pair $(f_k, u^k)$ ($k \neq t$) is a descent
pair on $U$, and for every $x \in U$ and every $k$, $(\beta_k(x, \cdot), b^k)$ is a descent pair on
$U$. -/
@[expose]
def IsRatioDescentFamilyOn {M W : ℕ} (U : Set (EuclideanSpace ℝ (Fin M)))
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) : Prop :=
  b t ∈ nonzeroVec M ∧
    (∀ k, k ≠ t → IsDescentPairOn U (ratioOp βTilde t k) (ratioTarget b t k)) ∧
    ∀ x ∈ U, ∀ k, IsDescentPairOn U (fun y ↦ β k (x, y)) (b k)

/-- Definitional characterization of `IsRatioDescentFamilyOn`. -/
theorem isRatioDescentFamilyOn_def {M W : ℕ} (U : Set (EuclideanSpace ℝ (Fin M)))
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) :
    IsRatioDescentFamilyOn U β βTilde b t =
      (b t ∈ nonzeroVec M ∧
        (∀ k, k ≠ t → IsDescentPairOn U (ratioOp βTilde t k) (ratioTarget b t k)) ∧
        ∀ x ∈ U, ∀ k, IsDescentPairOn U (fun y ↦ β k (x, y)) (b k)) := rfl

@[simp, grind =]
theorem isRatioDescentFamilyOn_iff {M W : ℕ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} :
    IsRatioDescentFamilyOn U β βTilde b t ↔
      b t ∈ nonzeroVec M ∧
        (∀ k, k ≠ t → IsDescentPairOn U (ratioOp βTilde t k) (ratioTarget b t k)) ∧
        ∀ x ∈ U, ∀ k, IsDescentPairOn U (fun y ↦ β k (x, y)) (b k) := Iff.rfl

/-! ### Reduction to the single-variable ratio system and least-squares formulation -/

/-- Under `IsDiagLinearSecond`, any pair $(x^*, y^*)$ satisfying the $t$-th equation
$\beta_t(x^*, y^*) = b^t$ has $y^*$ uniquely determined by
$y^* = \mathrm{diag}(\widetilde{\beta}_t(x^*))^{-1} b^t$. -/
theorem sol_snd_eq_diagInvLin {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hsol : β t (xStar, yStar) = b t) :
    yStar = diagInvLin (βTilde t xStar) (b t) := by
  rw [hβ.2 t xStar yStar] at hsol
  rw [← hsol, diagInvLin_diagLin (hβ.1 t xStar)]

private lemma ratioOp_eq_ratioTarget_of_sol {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hsol : ∀ k, β k (xStar, yStar) = b k) (k : Fin W) :
    ratioOp βTilde t k xStar = ratioTarget b t k := by
  ext j
  have hbt_eq : βTilde t xStar j * yStar j = b t j := by
    simpa [hβ.2 t xStar yStar] using congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (hsol t)
  have hbk_eq : βTilde k xStar j * yStar j = b k j := by
    simpa [hβ.2 k xStar yStar] using congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (hsol k)
  have hy_ne : yStar j ≠ 0 := fun hy0 ↦ hbt j (by rw [← hbt_eq, hy0, mul_zero])
  rw [ratioOp_apply_of_mem_nonzeroVec k (hβ.1 t xStar),
    ratioTarget_apply_of_mem_nonzeroVec k hbt, ← hbt_eq, ← hbk_eq, mul_inv]
  calc
    (βTilde t xStar j)⁻¹ * βTilde k xStar j =
        (βTilde t xStar j)⁻¹ * βTilde k xStar j * ((yStar j)⁻¹ * yStar j) := by
      rw [inv_mul_cancel₀ hy_ne, mul_one]
    _ = (βTilde t xStar j)⁻¹ * (yStar j)⁻¹ * (βTilde k xStar j * yStar j) := by ring

private lemma diagInvLin_sol_of_forall_ratioOp_eq {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {xStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hratio : ∀ k, k ≠ t → ratioOp βTilde t k xStar = ratioTarget b t k) :
    diagInvLin (βTilde t xStar) (b t) ∈ nonzeroVec M ∧
      ∀ k, β k (xStar, diagInvLin (βTilde t xStar) (b t)) = b k := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [diagInvLin_apply_of_mem_nonzeroVec (hβ.1 t xStar)]
    exact mul_ne_zero (inv_ne_zero (hβ.1 t xStar j)) (hbt j)
  · rw [hβ.2 k xStar]
    by_cases hkt : k = t
    · subst hkt; exact diagLin_diagInvLin (hβ.1 k xStar) (b k)
    · ext j
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (hratio k hkt)
      rw [ratioOp_apply_of_mem_nonzeroVec k (hβ.1 t xStar),
        ratioTarget_apply_of_mem_nonzeroVec k hbt] at hj
      rw [diagLin_apply, diagInvLin_apply_of_mem_nonzeroVec (hβ.1 t xStar)]
      calc
        βTilde k xStar j * ((βTilde t xStar j)⁻¹ * b t j) =
            ((βTilde t xStar j)⁻¹ * βTilde k xStar j) * b t j := by ring
        _ = (b t j)⁻¹ * b k j * b t j := by rw [hj]
        _ = b k j * ((b t j)⁻¹ * b t j) := by ring
        _ = b k j := by rw [inv_mul_cancel₀ (hbt j), mul_one]

/-- Under `IsDiagLinearSecond` and $b^t \in \mathbb{R}_{\neq 0}^M$, a point $x^* \in \mathbb{R}^M$
extends to a solution pair $(x^*, y^*) \in \mathbb{R}^M \times \mathbb{R}^M$ of $\beta_k(x^*, y^*) =
b^k$ for all $k$ if and only if $x^*$ solves the reduced ratio system
$\mathrm{diag}(\widetilde{\beta}_t(x^*))^{-1}\widetilde{\beta}_k(x^*) =
\mathrm{diag}(b^t)^{-1}b^k$ for all $k \neq t$. -/
theorem exists_sol_iff_forall_ratioOp_eq {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (xStar : EuclideanSpace ℝ (Fin M)) :
    (∃ yStar : EuclideanSpace ℝ (Fin M), ∀ k, β k (xStar, yStar) = b k) ↔
      ∀ k, k ≠ t → ratioOp βTilde t k xStar = ratioTarget b t k :=
  ⟨fun ⟨_, hsol⟩ k _ ↦ ratioOp_eq_ratioTarget_of_sol hβ hbt hsol k,
    fun hratio ↦ ⟨diagInvLin (βTilde t xStar) (b t),
      (diagInvLin_sol_of_forall_ratioOp_eq hβ hbt hratio).2⟩⟩

/-- Variant of `exists_sol_iff_forall_ratioOp_eq` restricting $y^*$ to $\mathbb{R}_{\neq 0}^M$:
under `IsDiagLinearSecond` and $b^t \in \mathbb{R}_{\neq 0}^M$, $x^*$ extends to a solution pair
$(x^*, y^*)$ with $y^* \in \mathbb{R}_{\neq 0}^M$ if and only if $x^*$ solves the reduced ratio
system for all $k \neq t$. -/
theorem exists_nonzeroVec_sol_iff_forall_ratioOp_eq {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (xStar : EuclideanSpace ℝ (Fin M)) :
    (∃ yStar ∈ nonzeroVec M, ∀ k, β k (xStar, yStar) = b k) ↔
      ∀ k, k ≠ t → ratioOp βTilde t k xStar = ratioTarget b t k :=
  ⟨fun ⟨_, _, hsol⟩ k _ ↦ ratioOp_eq_ratioTarget_of_sol hβ hbt hsol k,
    fun hratio ↦
      let h := diagInvLin_sol_of_forall_ratioOp_eq hβ hbt hratio
      ⟨diagInvLin (βTilde t xStar) (b t), h.1, h.2⟩⟩

/-- Summed least-squares objective
$\sum_{k \neq t} \frac{1}{2}\|\mathrm{diag}(\widetilde{\beta}_t(x))^{-1}\widetilde{\beta}_k(x) -
\mathrm{diag}(b^t)^{-1}b^k\|^2$ associated with the reduced $x$-system. -/
@[expose]
def ratioLeastSquaresSum {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ k ∈ Finset.univ.erase t, residualLeastSquares (ratioOp βTilde t k) (ratioTarget b t k) x

/-- Definitional characterization of `ratioLeastSquaresSum`. -/
theorem ratioLeastSquaresSum_def {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) :
    ratioLeastSquaresSum βTilde b t =
      fun x ↦
        ∑ k ∈ Finset.univ.erase t,
          residualLeastSquares (ratioOp βTilde t k) (ratioTarget b t k) x := rfl

@[simp, grind =]
theorem ratioLeastSquaresSum_apply {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    ratioLeastSquaresSum βTilde b t x =
      ∑ k ∈ Finset.univ.erase t,
        residualLeastSquares (ratioOp βTilde t k) (ratioTarget b t k) x := rfl

/-- The reduced least-squares objective `ratioLeastSquaresSum` is everywhere nonnegative. -/
theorem ratioLeastSquaresSum_nonneg {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    0 ≤ ratioLeastSquaresSum βTilde b t x :=
  Finset.sum_nonneg fun _ _ ↦ residualLeastSquares_nonneg _ _ _

/-- The reduced least-squares objective vanishes at $x$ if and only if $x$ satisfies every
non-pivot ratio equation $k \neq t$. -/
theorem ratioLeastSquaresSum_eq_zero_iff {M W : ℕ}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {x : EuclideanSpace ℝ (Fin M)} :
    ratioLeastSquaresSum βTilde b t x = 0 ↔
      ∀ k, k ≠ t → ratioOp βTilde t k x = ratioTarget b t k := by
  rw [ratioLeastSquaresSum_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ residualLeastSquares_nonneg _ _ _]
  simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, residualLeastSquares_eq_zero_iff]

/-- Whenever $U$ contains at least one solution $x_0$ of the reduced ratio system, a point $x^*$
minimizes `ratioLeastSquaresSum βTilde b t` over $U$ if and only if $x^*$ solves the reduced ratio
system for all $k \neq t$. -/
theorem isMinOn_ratioLeastSquaresSum_iff {M W : ℕ} {U : Set (EuclideanSpace ℝ (Fin M))}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {xStar : EuclideanSpace ℝ (Fin M)}
    (hsol : ∃ x₀ ∈ U, ∀ k, k ≠ t → ratioOp βTilde t k x₀ = ratioTarget b t k) :
    IsMinOn (ratioLeastSquaresSum βTilde b t) U xStar ↔
      ∀ k, k ≠ t → ratioOp βTilde t k xStar = ratioTarget b t k := by
  obtain ⟨x₀, hx₀U, hx₀⟩ := hsol
  have hx₀_zero : ratioLeastSquaresSum βTilde b t x₀ = 0 :=
    ratioLeastSquaresSum_eq_zero_iff.mpr hx₀
  rw [isMinOn_iff, ← ratioLeastSquaresSum_eq_zero_iff]
  refine ⟨fun hmin ↦
    le_antisymm ?_ (ratioLeastSquaresSum_nonneg βTilde b t xStar), fun hzero y _ ↦ ?_⟩
  · simpa only [hx₀_zero] using hmin x₀ hx₀U
  · rw [hzero]
    exact ratioLeastSquaresSum_nonneg βTilde b t y

/-! ### The Descent Pairs Algorithm (DPA) and convergence of the linear sweep -/

/-- Single inner $x$-update of the Descent Pairs Algorithm at equation index $q \in \{1, \dots, W\}$
with relaxation parameter $\lambda_x \in \mathbb{R}$. -/
@[expose]
def dpaXInnerStep {M W : ℕ} (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ) (q : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  x + lamX • (ratioTarget b t q - ratioOp βTilde t q x)

/-- Definitional characterization of `dpaXInnerStep`. -/
theorem dpaXInnerStep_def {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ) (q : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) :
    dpaXInnerStep βTilde b t lamX q x = x + lamX • (ratioTarget b t q - ratioOp βTilde t q x) := rfl

@[simp, grind =]
theorem dpaXInnerStep_apply {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ) (q : Fin W)
    (x : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    dpaXInnerStep βTilde b t lamX q x j =
      x j + lamX * (ratioTarget b t q j - ratioOp βTilde t q x j) := by simp [dpaXInnerStep]

/-- Full sequential inner $x$-sweep of the Descent Pairs Algorithm over $q = 0, \dots, W - 1$. -/
@[expose]
def dpaXSweep {M W : ℕ} (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ)
    (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  Fin.foldl W (fun xAcc q ↦ dpaXInnerStep βTilde b t lamX q xAcc) x

/-- Definitional characterization of `dpaXSweep`. -/
theorem dpaXSweep_def {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX : ℝ) (x : EuclideanSpace ℝ (Fin M)) :
    dpaXSweep βTilde b t lamX x =
      Fin.foldl W (fun xAcc q ↦ dpaXInnerStep βTilde b t lamX q xAcc) x := rfl

private lemma fin_foldl_fixed {α : Type*} :
    ∀ (n : ℕ) (f : α → Fin n → α) (a : α), (∀ q : Fin n, f a q = a) → Fin.foldl n f a = a
  | 0, _, a, _ => Fin.foldl_zero _ a
  | n + 1, f, a, hf => by
    rw [Fin.foldl_succ_last, fin_foldl_fixed n (fun x q ↦ f x q.castSucc) a (fun q ↦ hf q.castSucc),
      hf (Fin.last n)]

@[simp, grind =]
theorem dpaXSweep_zero_lamX {M W : ℕ}
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (x : EuclideanSpace ℝ (Fin M)) :
    dpaXSweep βTilde b t 0 x = x :=
  fin_foldl_fixed W _ x fun q ↦ by simp [dpaXInnerStep_def]

/-- Single inner $y$-update of the Descent Pairs Algorithm at equation index $q \in \{1, \dots, W\}$
given the updated vector $x^{\ell + 1}$ and relaxation parameter $\lambda_y \in \mathbb{R}$. -/
@[expose]
def dpaYInnerStep {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (q : Fin W) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  y + lamY • (b q - β q (xNext, y))

/-- Definitional characterization of `dpaYInnerStep`. -/
theorem dpaYInnerStep_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (q : Fin W) (y : EuclideanSpace ℝ (Fin M)) :
    dpaYInnerStep β xNext b lamY q y = y + lamY • (b q - β q (xNext, y)) := rfl

@[simp, grind =]
theorem dpaYInnerStep_apply {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (q : Fin W) (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    dpaYInnerStep β xNext b lamY q y j = y j + lamY * (b q j - β q (xNext, y) j) := by
  simp [dpaYInnerStep]

/-- Full sequential inner $y$-sweep of the Descent Pairs Algorithm over $q = 0, \dots, W - 1$. -/
@[expose]
def dpaYSweep {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (y : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  Fin.foldl W (fun yAcc q ↦ dpaYInnerStep β xNext b lamY q yAcc) y

/-- Definitional characterization of `dpaYSweep`. -/
theorem dpaYSweep_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    dpaYSweep β xNext b lamY y =
      Fin.foldl W (fun yAcc q ↦ dpaYInnerStep β xNext b lamY q yAcc) y := rfl

@[simp, grind =]
theorem dpaYSweep_zero {M : ℕ}
    (β : Fin 0 → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin 0 → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    dpaYSweep β xNext b lamY y = y := Fin.foldl_zero _ y

@[simp, grind =]
theorem dpaYSweep_succ {M W : ℕ}
    (β : Fin (W + 1) → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) →
      EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin (W + 1) → EuclideanSpace ℝ (Fin M))
    (lamY : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    dpaYSweep β xNext b lamY y =
      dpaYInnerStep β xNext b lamY (Fin.last W)
        (dpaYSweep (fun q ↦ β q.castSucc) xNext (fun q ↦ b q.castSucc) lamY y) :=
  Fin.foldl_succ_last _ y

@[simp, grind =]
theorem dpaYSweep_zero_lamY {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (xNext : EuclideanSpace ℝ (Fin M)) (b : Fin W → EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    dpaYSweep β xNext b 0 y = y :=
  fin_foldl_fixed W _ y fun q ↦ by simp [dpaYInnerStep_def]

/-- One full outer iteration $(x^\ell, y^\ell) \mapsto (x^{\ell + 1}, y^{\ell + 1})$ of the Descent
Pairs Algorithm. -/
@[expose]
def dpaStep {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) :=
  let xNext := dpaXSweep βTilde b t lamX p.1
  (xNext, dpaYSweep β xNext b lamY p.2)

/-- Definitional characterization of `dpaStep`. -/
theorem dpaStep_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    dpaStep β βTilde b t lamX lamY p =
      (dpaXSweep βTilde b t lamX p.1, dpaYSweep β (dpaXSweep βTilde b t lamX p.1) b lamY p.2) := rfl

@[simp, grind =]
theorem dpaStep_fst {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (dpaStep β βTilde b t lamX lamY p).1 = dpaXSweep βTilde b t lamX p.1 := rfl

@[simp, grind =]
theorem dpaStep_snd {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    (dpaStep β βTilde b t lamX lamY p).2 =
      dpaYSweep β (dpaXSweep βTilde b t lamX p.1) b lamY p.2 := rfl

/-- Sequence of iterates $(x^\ell, y^\ell)_{\ell \in \mathbb{N}}$ generated by the Descent Pairs
Algorithm starting from $p_0 = (x^0, y^0)$. -/
@[expose]
def dpaIter {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    ℕ → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)
  | 0 => p₀
  | ℓ + 1 => dpaStep β βTilde b t lamX lamY (dpaIter β βTilde b t lamX lamY p₀ ℓ)

@[simp, grind =]
theorem dpaIter_zero {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) :
    dpaIter β βTilde b t lamX lamY p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem dpaIter_succ {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    dpaIter β βTilde b t lamX lamY p₀ (ℓ + 1) =
      dpaStep β βTilde b t lamX lamY (dpaIter β βTilde b t lamX lamY p₀ ℓ) := rfl

/-- Equivalence between `dpaIter` and `Function.iterate` of `dpaStep`. -/
theorem dpaIter_def {M W : ℕ}
    (β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (b : Fin W → EuclideanSpace ℝ (Fin M)) (t : Fin W) (lamX lamY : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)) (ℓ : ℕ) :
    dpaIter β βTilde b t lamX lamY p₀ ℓ = (dpaStep β βTilde b t lamX lamY)^[ℓ] p₀ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [dpaIter_succ, ih, Function.iterate_succ_apply']

/-- At the pivot index $q = t$, the inner $x$-update `dpaXInnerStep` acts as the identity whenever
$\widetilde{\beta}_t(x) \in \mathbb{R}_{\neq 0}^M$ and $b^t \in \mathbb{R}_{\neq 0}^M$. -/
theorem dpaXInnerStep_pivot_eq {M W : ℕ}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {lamX : ℝ} {x : EuclideanSpace ℝ (Fin M)}
    (hβt : βTilde t x ∈ nonzeroVec M) (hbt : b t ∈ nonzeroVec M) :
    dpaXInnerStep βTilde b t lamX t x = x := by
  rw [dpaXInnerStep_def, ratioOp_self_eq_ratioTarget_self hβt hbt, sub_self, smul_zero, add_zero]

private lemma dpaXSweep_fixed_of_sol {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {lamX : ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hsol : ∀ k, β k (xStar, yStar) = b k) :
    dpaXSweep βTilde b t lamX xStar = xStar :=
  fin_foldl_fixed W _ xStar fun q ↦ by
    rw [dpaXInnerStep_def, ratioOp_eq_ratioTarget_of_sol hβ hbt hsol q, sub_self, smul_zero,
      add_zero]

/-- Under `IsDiagLinearSecond` and $b^t \in \mathbb{R}_{\neq 0}^M$, every solution pair
$(x^*, y^*)$ of $\beta_k(x^*, y^*) = b^k$ ($k \in \{1, \dots, W\}$) is a fixed point of
`dpaStep`. -/
theorem dpaStep_fixed_of_sol {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {lamX lamY : ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hsol : ∀ k, β k (xStar, yStar) = b k) :
    dpaStep β βTilde b t lamX lamY (xStar, yStar) = (xStar, yStar) := by
  have hx : dpaXSweep βTilde b t lamX xStar = xStar := dpaXSweep_fixed_of_sol hβ hbt hsol
  have hy : dpaYSweep β xStar b lamY yStar = yStar :=
    fin_foldl_fixed W _ yStar fun q ↦ by rw [dpaYInnerStep_def, hsol q, sub_self, smul_zero,
      add_zero]
  rw [dpaStep_def, hx, hy]

/-- Under `IsDiagLinearSecond` and $b^t \in \mathbb{R}_{\neq 0}^M$, every solution pair
$(x^*, y^*)$ of $\beta_k(x^*, y^*) = b^k$ ($k \in \{1, \dots, W\}$) remains fixed under all
iterations `dpaIter`. -/
theorem dpaIter_fixed_of_sol {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {lamX lamY : ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hsol : ∀ k, β k (xStar, yStar) = b k) (ℓ : ℕ) :
    dpaIter β βTilde b t lamX lamY (xStar, yStar) ℓ = (xStar, yStar) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [dpaIter_succ, ih, dpaStep_fixed_of_sol hβ hbt hsol]

/-- At a fixed solution first component $x^*$, one full $y$-sweep `dpaYSweep` multiplies each
error coordinate $(y - y^*)_j$ by $\prod_{q=1}^W (1 - \lambda_y \widetilde{\beta}_q(x^*)_j)$. -/
theorem dpaYSweep_sub_sol_apply {M W : ℕ}
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {lamY : ℝ} {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hsol : ∀ k, β k (xStar, yStar) = b k)
    (y : EuclideanSpace ℝ (Fin M)) (j : Fin M) :
    (dpaYSweep β xStar b lamY y - yStar) j =
      (∏ q : Fin W, (1 - lamY * βTilde q xStar j)) * (y - yStar) j := by
  induction W with
  | zero => simp
  | succ W ih =>
    have hβ' : IsDiagLinearSecond (fun q ↦ β q.castSucc) (fun q ↦ βTilde q.castSucc) :=
      ⟨fun q x ↦ hβ.1 q.castSucc x, fun q x z ↦ hβ.2 q.castSucc x z⟩
    let yMid := dpaYSweep (fun q ↦ β q.castSucc) xStar (fun q ↦ b q.castSucc) lamY y
    have hmid : (yMid - yStar) j =
        (∏ q : Fin W, (1 - lamY * βTilde q.castSucc xStar j)) * (y - yStar) j :=
      ih hβ' fun q ↦ hsol q.castSucc
    have hlast_b : b (Fin.last W) j = βTilde (Fin.last W) xStar j * yStar j := by
      simpa [hβ.2 (Fin.last W) xStar yStar] using
        (congr_arg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) (hsol (Fin.last W))).symm
    have hstep : (dpaYInnerStep β xStar b lamY (Fin.last W) yMid - yStar) j =
        (1 - lamY * βTilde (Fin.last W) xStar j) * (yMid - yStar) j := by
      rw [PiLp.sub_apply, dpaYInnerStep_apply, hlast_b, hβ.2 (Fin.last W) xStar yMid,
        diagLin_apply, PiLp.sub_apply]
      ring
    rw [dpaYSweep_succ, hstep, hmid, Fin.prod_univ_castSucc]
    ring

/-- When $W \ge 1$ (`[NeZero W]`), $(x^*, y^*)$ solves $\beta_k(x^*, y^*) = b^k$ under
`IsDiagLinearSecond` and $b^t \in \mathbb{R}_{\neq 0}^M$, and the relaxation parameter $\lambda_y$
satisfies $0 < \lambda_y \widetilde{\beta}_q(x^*)_j < 2$ for all $q$ and $j$, the second component
of `dpaIter` starting from $(x^*, y^0)$ converges to $y^*$ as $\ell \to \infty$. -/
theorem tendsto_dpaIter_snd_of_sol_fst {M W : ℕ} [NeZero W]
    {β : Fin W → EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {βTilde : Fin W → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {b : Fin W → EuclideanSpace ℝ (Fin M)} {t : Fin W} {lamX lamY : ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin M)}
    (hβ : IsDiagLinearSecond β βTilde) (hbt : b t ∈ nonzeroVec M)
    (hsol : ∀ k, β k (xStar, yStar) = b k)
    (hlamY : ∀ q j, 0 < lamY * βTilde q xStar j ∧ lamY * βTilde q xStar j < 2)
    (y₀ : EuclideanSpace ℝ (Fin M)) :
    Tendsto (fun ℓ ↦ (dpaIter β βTilde b t lamX lamY (xStar, y₀) ℓ).2) atTop (𝓝 yStar) := by
  have hfst : ∀ ℓ, (dpaIter β βTilde b t lamX lamY (xStar, y₀) ℓ).1 = xStar := fun ℓ ↦ by
    induction ℓ with
    | zero => rfl
    | succ ℓ ih => rw [dpaIter_succ, dpaStep_fst, ih, dpaXSweep_fixed_of_sol hβ hbt hsol]
  let ρ : Fin M → ℝ := fun j ↦ ∏ q : Fin W, (1 - lamY * βTilde q xStar j)
  have herr : ∀ ℓ j,
      ((dpaIter β βTilde b t lamX lamY (xStar, y₀) ℓ).2 - yStar) j = ρ j ^ ℓ * (y₀ - yStar) j := by
    intro ℓ
    induction ℓ with
    | zero => intro j; simp
    | succ ℓ ih =>
      intro j
      rw [dpaIter_succ, dpaStep_snd, hfst ℓ, dpaXSweep_fixed_of_sol hβ hbt hsol,
        dpaYSweep_sub_sol_apply hβ hsol _ j, ih j, pow_succ']
      ring
  have hcoord : ∀ j : Fin M,
      Tendsto (fun ℓ ↦ (dpaIter β βTilde b t lamX lamY (xStar, y₀) ℓ).2 j) atTop (𝓝 (yStar j)) := by
    intro j
    have habs : ∀ q : Fin W, |1 - lamY * βTilde q xStar j| < 1 := fun q ↦
      abs_lt.mpr ⟨by linarith [(hlamY q j).2], by linarith [(hlamY q j).1]⟩
    have hρ_lt : |ρ j| < 1 := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin W))]
      have hle : ∏ q ∈ Finset.univ.erase (0 : Fin W), |1 - lamY * βTilde q xStar j| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q _ ↦ (habs q).le
      exact (mul_le_of_le_one_right (abs_nonneg _) hle).trans_lt (habs 0)
    have hpow : Tendsto (fun ℓ ↦ ρ j ^ ℓ * (y₀ - yStar) j) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_lt).mul_const ((y₀ - yStar) j)
    refine (by simpa only [add_zero] using hpow.const_add (yStar j) :
        Tendsto (fun ℓ ↦ yStar j + ρ j ^ ℓ * (y₀ - yStar) j) atTop (𝓝 (yStar j))).congr fun ℓ ↦ ?_
    have hℓ := herr ℓ j; rw [PiLp.sub_apply] at hℓ; linarith
  exact (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)

end

end Papers.arxiv_2405_08635
