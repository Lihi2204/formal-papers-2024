module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilie Chouzenoux, Cecile Della Valle,
   Jean-Christophe Pesquet, "Stability Bounds for the Unfolded Forward-Backward Algorithm",
   arXiv:2412.17888, https://arxiv.org/abs/2412.17888, DOI:
   https://doi.org/10.1007/s10851-025-01258-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.CascadedAveraged
public import PaperLib.Analysis.Spectral.WeightedDiagonalBlock
public import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Model, Operator Background, and Virtual Network Architecture (`arXiv:2412.17888`)

Formalization of Sections 1–3 of E. Chouzenoux, C. Della Valle, and J.-C. Pesquet,
*Stability Bounds for the Unfolded Forward-Backward Algorithm* (`arXiv:2412.17888`),
comprising:

- **Variational problem, Algorithm 1, and unfolded forward-backward networks (Section 1)**:
  Tikhonov data-fidelity plus derivative objective $J_\tau$ (`tikhonovObj`), composite
  regularization objective (`varProblemObj`), exact Fréchet gradient identity for
  $\nabla J_\tau$ (`hasGradientAt_tikhonovObj`, `gradient_tikhonovObj`), equivalence between
  Algorithm 1 and the raw unfolded model (`tikhonovGradStep_eq_unfoldedRawStep`), and exact
  strong-convexity proximal rescaling connecting the raw unfolded network to the firmly
  nonexpansive form (`unfoldedRawNet_eq_unfoldedRescaledNet`).
- **Averaged and firmly nonexpansive operators (Section 2)**: full norm-residual
  characterization of $\alpha$-averagedness (`isAveraged_iff_norm_sub_sq_add_div_le`),
  $(\kappa + 1)/2$-averagedness of $\kappa$-contractions (`isAveraged_of_lipschitzWith_lt_one`),
  and firm nonexpansiveness of $\mathrm{prox}_{\gamma f}$ and
  $\mathrm{id} - \mathrm{prox}_{\gamma f}$ (`isFirmlyNonexpansive_proximalOp_and_sub`).
- **Virtual neural network with leakage factors (Section 3)**: `2 × 2` product-space block
  operators (`vnnBlockOp`, `vnnNonlinOp`, `vnnLayer`), exact multilayer equivalence with the
  leaky unfolded network (`vnnLayer_fst_eq_unfoldedLeakageNet`, `vnnLayer_snd_eq_etaProd_smul`),
  unit-leakage reduction (`unfoldedLeakageNet_eq_rescaled_of_eta_eq_one`), Remark 3.1
  inexactness identity (`remark3_1_inexact_step_identity`), and exact linear slice product
  formula (`linSlice_vnnBlockOp_eq`).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal

namespace UnfoldedFB

/-! ### Section 1: Variational Problem, Algorithm 1, and Rescaled Forward-Backward Model -/

section VariationalObjective

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Tikhonov-regularized quadratic objective
$J_\tau(x) = \frac{1}{2}\|Tx - y\|^2 + \frac{\tau}{2}\|Dx\|^2$. -/
noncomputable def tikhonovObj (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ : ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ‖T x - y‖ ^ 2 + (τ / 2 : ℝ) * ‖D x‖ ^ 2

/-- Definitional unfolding of `tikhonovObj`. -/
theorem tikhonovObj_def (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ : ℝ) (x : X) :
    tikhonovObj T D y τ x = (1 / 2 : ℝ) * ‖T x - y‖ ^ 2 + (τ / 2 : ℝ) * ‖D x‖ ^ 2 := rfl

/-- Composite variational objective $J_\tau(x) + \mu\, g(x)$ ($\tau > 0$, $\mu \ge 0$). -/
noncomputable def varProblemObj (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ μ : ℝ)
    (g : X → EReal) (x : X) : EReal :=
  (tikhonovObj T D y τ x : EReal) + (μ : EReal) * g x

/-- Definitional unfolding of `varProblemObj`. -/
theorem varProblemObj_def (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ μ : ℝ)
    (g : X → EReal) (x : X) :
    varProblemObj T D y τ μ g x = (tikhonovObj T D y τ x : EReal) + (μ : EReal) * g x := rfl

end VariationalObjective

section ScalarRescaledParams

/-- Layerwise strong-convexity modulus $\chi_n = \mu_n \overline{\chi}$. -/
def rescaledChi (μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) : ℝ := μ n * chiBar

/-- Definitional unfolding of `rescaledChi`. -/
theorem rescaledChi_def (μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) :
    rescaledChi μ chiBar n = μ n * chiBar := rfl

/-- Rescaled proximal step size $\frac{\lambda_n \mu_n}{1 + \lambda_n \chi_n}$ for the convex
core $g_0$. -/
noncomputable def rescaledProxStep (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (lam n * μ n / (1 + lam n * rescaledChi μ chiBar n))

/-- Definitional unfolding of `rescaledProxStep`. -/
theorem rescaledProxStep_def (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) :
    rescaledProxStep lam μ chiBar n =
      Real.toNNReal (lam n * μ n / (1 + lam n * rescaledChi μ chiBar n)) := rfl

/-- Rescaled proximal activation operator
$R_n = \mathrm{prox}_{\frac{\lambda_n \mu_n}{1 + \lambda_n \chi_n} g_0}$. -/
noncomputable def rescaledProxOp {X : Type*} [PseudoEMetricSpace X] (g₀ : X → EReal)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) : X → X :=
  VariationalAnalysis.proximalOp g₀ (rescaledProxStep lam μ chiBar n)

/-- Definitional unfolding of `rescaledProxOp`. -/
theorem rescaledProxOp_def {X : Type*} [PseudoEMetricSpace X] (g₀ : X → EReal)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) :
    rescaledProxOp g₀ lam μ chiBar n =
      VariationalAnalysis.proximalOp g₀ (rescaledProxStep lam μ chiBar n) := rfl

/-- Rescaled bias operator $V_n = \frac{\lambda_n}{1 + \lambda_n \chi_n} I$. -/
noncomputable def rescaledBiasOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) : X →L[ℝ] X :=
  (lam n / (1 + lam n * rescaledChi μ chiBar n)) • ContinuousLinearMap.id ℝ X

/-- Coordinate evaluation of `rescaledBiasOp`. -/
@[simp, grind =]
theorem rescaledBiasOp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) (b : X) :
    rescaledBiasOp lam μ chiBar n b =
      (lam n / (1 + lam n * rescaledChi μ chiBar n)) • b := rfl

end ScalarRescaledParams

section VariationalAndAlgorithm

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Exact gradient of the Tikhonov objective $J_\tau$:
$\nabla J_\tau(x) = T^*(T x - y) + \tau\, D^*(D x)$. -/
theorem hasGradientAt_tikhonovObj (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ : ℝ) (x : X) :
    HasGradientAt (tikhonovObj T D y τ) (T.adjoint (T x - y) + τ • D.adjoint (D x)) x := by
  have h1 : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖T z - y‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (T x - y)).comp T)) x :=
    ((T.hasFDerivAt.sub_const y).norm_sq).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun z ↦ (τ / 2 : ℝ) * ‖D z‖ ^ 2)
      ((τ / 2 : ℝ) • (2 • (innerSL ℝ (D x)).comp D)) x :=
    (D.hasFDerivAt.norm_sq).const_mul (τ / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfn : (fun z ↦ (1 / 2 : ℝ) * ‖T z - y‖ ^ 2 + (τ / 2 : ℝ) * ‖D z‖ ^ 2) =
      tikhonovObj T D y τ := rfl
  rw [← hfn]
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]
  ring

/-- Pointwise gradient formula for `tikhonovObj`. -/
theorem gradient_tikhonovObj (T : X →L[ℝ] Y) (D : X →L[ℝ] Z) (y : Y) (τ : ℝ) (x : X) :
    gradient (tikhonovObj T D y τ) x = T.adjoint (T x - y) + τ • D.adjoint (D x) :=
  (hasGradientAt_tikhonovObj T D y τ x).gradient

/-- Single layer of the raw unfolded forward-backward network:
$x \mapsto \mathrm{prox}_{\lambda_n \mu_n g}\bigl(x - \lambda_n(T^* T + D_n^* D_n)x +
\lambda_n b_0\bigr)$. -/
noncomputable def unfoldedRawStep (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g : X → EReal)
    (lam μ : ℕ → ℝ) (b₀ : X) (n : ℕ) (x : X) : X :=
  VariationalAnalysis.proximalOp g (Real.toNNReal (lam n * μ n))
    (x - lam n • (T.adjoint (T x) + (D n).adjoint (D n x)) + lam n • b₀)

/-- Definitional unfolding of `unfoldedRawStep`. -/
theorem unfoldedRawStep_def (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g : X → EReal)
    (lam μ : ℕ → ℝ) (b₀ : X) (n : ℕ) (x : X) :
    unfoldedRawStep T D g lam μ b₀ n x =
      VariationalAnalysis.proximalOp g (Real.toNNReal (lam n * μ n))
        (x - lam n • (T.adjoint (T x) + (D n).adjoint (D n x)) + lam n • b₀) := rfl

/-- Multi-layer recursion for the raw unfolded forward-backward network (`n = 0, 1, ..., m`). -/
noncomputable def unfoldedRawNet (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g : X → EReal)
    (lam μ : ℕ → ℝ) (b₀ x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => unfoldedRawStep T D g lam μ b₀ (n + 1) (unfoldedRawNet T D g lam μ b₀ x₀ n)

/-- Zero-layer value of `unfoldedRawNet`. -/
@[simp, grind =]
theorem unfoldedRawNet_zero (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g : X → EReal)
    (lam μ : ℕ → ℝ) (b₀ x₀ : X) :
    unfoldedRawNet T D g lam μ b₀ x₀ 0 = x₀ := rfl

/-- Successor-layer step of `unfoldedRawNet`. -/
@[simp, grind =]
theorem unfoldedRawNet_succ (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g : X → EReal)
    (lam μ : ℕ → ℝ) (b₀ x₀ : X) (n : ℕ) :
    unfoldedRawNet T D g lam μ b₀ x₀ (n + 1) =
      unfoldedRawStep T D g lam μ b₀ (n + 1) (unfoldedRawNet T D g lam μ b₀ x₀ n) := rfl

/-- Equivalence between the gradient step in Algorithm 1 with $D_n = \sqrt{\tau_n} D_0$
($\tau_n \ge 0$) and the linear pre-argument of the raw unfolded layer (`b₀ = T^* y`). -/
theorem tikhonovGradStep_eq_unfoldedRawStep (T : X →L[ℝ] Y) (D₀ : X →L[ℝ] Z)
    (g : X → EReal) (lam μ τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (y : Y) (n : ℕ) (x : X) :
    let D : ℕ → X →L[ℝ] Z := fun k ↦ Real.sqrt (τ k) • D₀
    VariationalAnalysis.proximalOp g (Real.toNNReal (lam n * μ n))
        (x - lam n • gradient (tikhonovObj T D₀ y (τ n)) x) =
      unfoldedRawStep T D g lam μ (T.adjoint y) n x := by
  intro D
  rw [gradient_tikhonovObj, unfoldedRawStep_def]
  congr 1
  have hD : (D n).adjoint (D n x) = τ n • D₀.adjoint (D₀ x) := by
    apply ext_inner_right ℝ
    intro w
    simp only [D, smul_apply, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_smul_right]
    rw [← mul_assoc, Real.mul_self_sqrt (hτ n)]
  rw [hD, map_sub]
  module

/-- Rescaled linear state operator
$W_n = \frac{1}{1 + \lambda_n \chi_n}\bigl(I - \lambda_n(T^* T + D_n^* D_n)\bigr)$. -/
noncomputable def rescaledStateOp (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) : X →L[ℝ] X :=
  (1 + lam n * rescaledChi μ chiBar n)⁻¹ •
    (ContinuousLinearMap.id ℝ X -
      lam n • (T.adjoint.comp T + (D n).adjoint.comp (D n)))

/-- Coordinate evaluation of `rescaledStateOp`. -/
@[simp, grind =]
theorem rescaledStateOp_apply (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (n : ℕ) (x : X) :
    rescaledStateOp T D lam μ chiBar n x =
      (1 + lam n * rescaledChi μ chiBar n)⁻¹ •
        (x - lam n • (T.adjoint (T x) + (D n).adjoint (D n x))) := rfl

/-- Multi-layer recursion for the rescaled unfolded model $x_n = R_n(W_n x_{n-1} + V_n b_0)$. -/
noncomputable def unfoldedRescaledNet (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g₀ : X → EReal)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (b₀ x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
      rescaledProxOp g₀ lam μ chiBar (n + 1)
        (rescaledStateOp T D lam μ chiBar (n + 1)
            (unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n) +
          rescaledBiasOp lam μ chiBar (n + 1) b₀)

/-- Zero-layer value of `unfoldedRescaledNet`. -/
@[simp, grind =]
theorem unfoldedRescaledNet_zero (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g₀ : X → EReal)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (b₀ x₀ : X) :
    unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ 0 = x₀ := rfl

/-- Successor-layer step of `unfoldedRescaledNet`. -/
@[simp, grind =]
theorem unfoldedRescaledNet_succ (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g₀ : X → EReal)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (b₀ x₀ : X) (n : ℕ) :
    unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ (n + 1) =
      rescaledProxOp g₀ lam μ chiBar (n + 1)
        (rescaledStateOp T D lam μ chiBar (n + 1)
            (unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n) +
          rescaledBiasOp lam μ chiBar (n + 1) b₀) := rfl

/-- Exact equivalence between the raw unfolded model and its strong-convexity rescaled form
when $g = g_0 + \overline{\chi}\,\frac{1}{2}\|\cdot\|^2$ ($g_0 \in \Gamma_0(\mathscr{X})$,
$\overline{\chi} \ge 0$, $\lambda_n, \mu_n > 0$). -/
theorem unfoldedRawNet_eq_unfoldedRescaledNet (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    {g g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀) {chiBar : ℝ} (hχ : 0 ≤ chiBar)
    (hg : ∀ z, g z = g₀ z + (chiBar : EReal) * VariationalAnalysis.halfNormSq z)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (b₀ x₀ : X) :
    ∀ n : ℕ, unfoldedRawNet T D g lam μ b₀ x₀ n =
      unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [unfoldedRawNet_succ, unfoldedRescaledNet_succ, ← ih]
    set x := unfoldedRawNet T D g lam μ b₀ x₀ k
    set τ : ℝ≥0 := Real.toNNReal (lam (k + 1))
    have hτ : 0 < τ := Real.toNNReal_pos.2 (hlam (k + 1))
    have hτcoe : (τ : ℝ) = lam (k + 1) := Real.coe_toNNReal _ (hlam (k + 1)).le
    have hmulNN : τ * Real.toNNReal (μ (k + 1)) = Real.toNNReal (lam (k + 1) * μ (k + 1)) := by
      ext
      rw [NNReal.coe_mul, hτcoe, Real.coe_toNNReal _ (hμ (k + 1)).le,
        Real.coe_toNNReal _ (mul_pos (hlam (k + 1)) (hμ (k + 1))).le]
    have hres := VariationalAnalysis.proximalOp_forwardBackward_rescaling hg₀ hg (hμ (k + 1)) hχ hτ
      (T.adjoint.comp T + (D (k + 1)).adjoint.comp (D (k + 1))).toLinearMap x b₀
    have hAx : (T.adjoint.comp T + (D (k + 1)).adjoint.comp (D (k + 1))).toLinearMap x =
        T.adjoint (T x) + (D (k + 1)).adjoint (D (k + 1) x) := rfl
    rw [hmulNN, hτcoe, hAx] at hres
    simpa only [unfoldedRawStep_def, rescaledProxOp_def, rescaledProxStep_def, rescaledChi_def,
      rescaledStateOp_apply, rescaledBiasOp_apply] using hres

end VariationalAndAlgorithm

/-! ### Section 2: Averagedness Characterization, Contractions, and Proximal Firm Nonexpansiveness
-/

section OperatorProperties

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Full equivalence characterizing $\alpha$-averagedness** on a real inner product space:
for $\alpha \in (0, 1)$, $S$ is $\alpha$-averaged iff
$\|Sx - Sy\|^2 + \frac{1 - \alpha}{\alpha}\|(I - S)x - (I - S)y\|^2 \le \|x - y\|^2$
for all $x, y \in \mathscr{X}$. -/
theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (S : X → X) :
    IsAveraged α S ↔
      ∀ x y : X, ‖S x - S y‖ ^ 2 + (1 - α) / α * ‖(x - S x) - (y - S y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  refine ⟨fun hS ↦ hS.norm_sub_sq_add_div_le, fun hle ↦ ?_⟩
  let N : X → X := fun x ↦ α⁻¹ • (S x - (1 - α) • x)
  have hα0 : α ≠ 0 := hα.1.ne'
  refine ⟨hα, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hNdiff : N x - N y = α⁻¹ • ((S x - S y) - (1 - α) • (x - y)) := by
      dsimp only [N]
      rw [← smul_sub]
      congr 1
      module
    have hS_eq : S x - S y = (1 - α) • (x - y) + α • (N x - N y) := by
      rw [hNdiff, smul_smul, mul_inv_cancel₀ hα0, one_smul]
      module
    have hI_eq : (x - S x) - (y - S y) = α • ((x - y) - (N x - N y)) := by
      rw [show (x - S x) - (y - S y) = (x - y) - (S x - S y) by abel, hS_eq]
      module
    have h1 : ‖S x - S y‖ ^ 2 = (1 - α) * ‖x - y‖ ^ 2 + α * ‖N x - N y‖ ^ 2 -
        α * (1 - α) * ‖(x - y) - (N x - N y)‖ ^ 2 := by
      rw [hS_eq, norm_one_sub_smul_add_smul_sq]
    have h2 : (1 - α) / α * ‖(x - S x) - (y - S y)‖ ^ 2 =
        α * (1 - α) * ‖(x - y) - (N x - N y)‖ ^ 2 := by
      rw [hI_eq, norm_smul, Real.norm_of_nonneg hα.1.le, mul_pow]
      field_simp [hα0]
    have hxy := hle x y
    rw [h1, h2] at hxy
    have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [hα.1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  · dsimp only [N]
    rw [smul_smul, mul_inv_cancel₀ hα0, one_smul]
    module

/-- Every $\kappa$-contraction ($\kappa \in (0, 1)$) on a real inner product space is
$(\kappa + 1)/2$-averaged. -/
theorem isAveraged_of_lipschitzWith_lt_one {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {S : X → X}
    (hS : ∀ x y : X, ‖S x - S y‖ ≤ κ * ‖x - y‖) :
    IsAveraged ((κ + 1) / 2) S := by
  set α : ℝ := (κ + 1) / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have h1m : 0 ≤ 1 - α := sub_nonneg.2 hα1.le
  let N : X → X := fun x ↦ α⁻¹ • (S x - (1 - α) • x)
  refine ⟨⟨hα0, hα1⟩, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hNdiff : N x - N y = α⁻¹ • ((S x - S y) - (1 - α) • (x - y)) := by
      dsimp only [N]
      rw [← smul_sub]
      congr 1
      module
    rw [hNdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα0.le)]
    calc α⁻¹ * ‖(S x - S y) - (1 - α) • (x - y)‖
        ≤ α⁻¹ * (‖S x - S y‖ + ‖(1 - α) • (x - y)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hα0.le)
      _ ≤ α⁻¹ * (κ * ‖x - y‖ + (1 - α) * ‖x - y‖) := by
          rw [norm_smul, Real.norm_of_nonneg h1m]
          exact mul_le_mul_of_nonneg_left (add_le_add (hS x y) le_rfl) (inv_nonneg.2 hα0.le)
      _ = α⁻¹ * ((κ + (1 - α)) * ‖x - y‖) := by ring
      _ = ‖x - y‖ := by
          have hsum : κ + (1 - α) = α := by dsimp [α]; ring
          rw [hsum, ← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
  · dsimp only [N]
    rw [smul_smul, mul_inv_cancel₀ hα0.ne', one_smul]
    module

/-- Both $\mathrm{prox}_{\gamma f}$ and $\mathrm{id} - \mathrm{prox}_{\gamma f}$ are firmly
nonexpansive for every $f \in \Gamma_0(\mathscr{X})$ on a complete real Hilbert space
($\gamma > 0$). -/
theorem isFirmlyNonexpansive_proximalOp_and_sub [CompleteSpace X] {f : X → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ≥0} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (VariationalAnalysis.proximalOp f γ) ∧
      IsFirmlyNonexpansive (fun x ↦ x - VariationalAnalysis.proximalOp f γ x) :=
  ⟨VariationalAnalysis.isFirmlyNonexpansive_proximalOp hf.isProperPotential
      hf.convex_epigraph hf.lowerSemicontinuous hγ,
    VariationalAnalysis.isFirmlyNonexpansive_id_sub_proximalOp hf.isProperPotential
      hf.convex_epigraph hf.lowerSemicontinuous hγ⟩

end OperatorProperties

/-! ### Section 3: Virtual Neural Network with Leakage Factor -/

section VirtualNetwork

section NonlinAndRange

variable {X E : Type*}

/-- Product-space nonlinear activation $Q_n(x, b) = (R_n x, b)$ on `WithLp 2 (X × E)`. -/
def vnnNonlinOp (R : X → X) (z : WithLp 2 (X × E)) : WithLp 2 (X × E) :=
  WithLp.toLp 2 (R z.fst, z.snd)

/-- Definitional unfolding of `vnnNonlinOp`. -/
theorem vnnNonlinOp_def (R : X → X) (z : WithLp 2 (X × E)) :
    vnnNonlinOp R z = WithLp.toLp 2 (R z.fst, z.snd) := rfl

@[simp, grind =]
theorem vnnNonlinOp_fst (R : X → X) (z : WithLp 2 (X × E)) :
    (vnnNonlinOp R z).fst = R z.fst := rfl

@[simp, grind =]
theorem vnnNonlinOp_snd (R : X → X) (z : WithLp 2 (X × E)) :
    (vnnNonlinOp R z).snd = z.snd := rfl

/-- Ordered product of leakage factors $\eta_{i,j} = \prod_{k=i}^j \eta_k$ for $j \ge i$
and $1$ for $j < i$. -/
def etaProd (η : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => if i = 0 then η 0 else 1
  | j + 1 => if j + 1 < i then 1 else η (j + 1) * etaProd η i j

/-- When $j < i$, `etaProd η i j = 1`. -/
theorem etaProd_of_lt (η : ℕ → ℝ) {i j : ℕ} (hji : j < i) : etaProd η i j = 1 := by
  cases j with
  | zero =>
    have hi : i ≠ 0 := by omega
    simp [etaProd, hi]
  | succ k => simp [etaProd, hji]

/-- Recurrence step `etaProd η i (j + 1) = η (j + 1) * etaProd η i j` for $i \le j + 1$. -/
theorem etaProd_succ_of_le (η : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j + 1) :
    etaProd η i (j + 1) = η (j + 1) * etaProd η i j := by
  rw [etaProd]
  split_ifs with h
  · omega
  · rfl

/-- Closed product form `etaProd η i j = ∏ k ∈ Finset.Icc i j, η k`. -/
theorem etaProd_eq_prod_Icc (η : ℕ → ℝ) (i j : ℕ) :
    etaProd η i j = ∏ k ∈ Finset.Icc i j, η k := by
  induction j with
  | zero =>
    by_cases hi : i = 0
    · subst hi; simp [etaProd]
    · have h0 : 0 < i := Nat.pos_of_ne_zero hi
      simp [etaProd, hi, h0]
  | succ k ih =>
    by_cases hij : k + 1 < i
    · rw [etaProd_of_lt η hij, Finset.Icc_eq_empty (Nat.not_le.mpr hij), Finset.prod_empty]
    · have hle : i ≤ k + 1 := Nat.not_lt.mp hij
      rw [etaProd_succ_of_le η hle, ih]
      have hIcc : Finset.Icc i (k + 1) = insert (k + 1) (Finset.Icc i k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc i k := by simp
      rw [hIcc, Finset.prod_insert hnot]

/-- Single-index specialization `etaProd η i i = η i`. -/
@[simp, grind =]
theorem etaProd_self (η : ℕ → ℝ) (i : ℕ) : etaProd η i i = η i := by
  simp [etaProd_eq_prod_Icc]

/-- Splitting multiplicative leakage products: $\eta_{i, j} \eta_{j+1, n} = \eta_{i, n}$
for all $i \le j \le n$. -/
theorem etaProd_mul_right (η : ℕ → ℝ) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    etaProd η i j * etaProd η (j + 1) n = etaProd η i n := by
  rw [etaProd_eq_prod_Icc, etaProd_eq_prod_Icc, etaProd_eq_prod_Icc]
  have hdisj : Disjoint (Finset.Icc i j) (Finset.Icc (j + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    omega
  have hunion : Finset.Icc i j ∪ Finset.Icc (j + 1) n = Finset.Icc i n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.prod_union hdisj, hunion]

end NonlinAndRange

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product-space linear block operator
$U_n = \begin{bmatrix} W_n & V_n \circ e \\ 0 & \eta_n \mathrm{id} \end{bmatrix}$
on `WithLp 2 (X × E)` (where `e : E ≃L[ℝ] X` identifies the weighted bias space $E$ with $X$). -/
noncomputable def vnnBlockOp (e : E ≃L[ℝ] X) (W V : X →L[ℝ] X) (η : ℝ) :
    WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E) :=
  ContinuousLinearMap.blockOp W (V.comp e.toContinuousLinearMap) 0
    (η • ContinuousLinearMap.id ℝ E)

/-- Definitional unfolding of `vnnBlockOp`. -/
theorem vnnBlockOp_def (e : E ≃L[ℝ] X) (W V : X →L[ℝ] X) (η : ℝ) :
    vnnBlockOp e W V η =
      ContinuousLinearMap.blockOp W (V.comp e.toContinuousLinearMap) 0
        (η • ContinuousLinearMap.id ℝ E) := rfl

/-- Evaluation formula for `vnnBlockOp`. -/
@[simp, grind =]
theorem vnnBlockOp_apply (e : E ≃L[ℝ] X) (W V : X →L[ℝ] X) (η : ℝ) (z : WithLp 2 (X × E)) :
    vnnBlockOp e W V η z = WithLp.toLp 2 (W z.fst + V (e z.snd), η • z.snd) := by
  simp [vnnBlockOp_def]

/-- Composition of $n$ virtual neural network layers $Q_n \circ U_n \circ \cdots \circ Q_1 \circ
U_1$ on `WithLp 2 (X × E)`. -/
noncomputable def vnnLayer (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (n : ℕ) (z₀ : WithLp 2 (X × E)) : WithLp 2 (X × E) :=
  cascadedLayer (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1)))
    (fun k ↦ vnnNonlinOp (R (k + 1))) n z₀

/-- Definitional unfolding of `vnnLayer`. -/
theorem vnnLayer_def (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (n : ℕ) (z₀ : WithLp 2 (X × E)) :
    vnnLayer e W V η R n z₀ =
      cascadedLayer (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1)))
        (fun k ↦ vnnNonlinOp (R (k + 1))) n z₀ := rfl

@[simp, grind =]
theorem vnnLayer_zero (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (z₀ : WithLp 2 (X × E)) :
    vnnLayer e W V η R 0 z₀ = z₀ := rfl

@[simp, grind =]
theorem vnnLayer_succ (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (n : ℕ) (z₀ : WithLp 2 (X × E)) :
    vnnLayer e W V η R (n + 1) z₀ =
      vnnNonlinOp (R (n + 1))
        (vnnBlockOp e (W (n + 1)) (V (n + 1)) (η (n + 1)) (vnnLayer e W V η R n z₀)) := rfl

/-- Ordered composition of state operators $W_{i,j} = W_j \circ \cdots \circ W_i$ for $j \ge i$
and $\mathrm{id}$ for $j < i$. -/
noncomputable def rangeProdW (W : ℕ → X →L[ℝ] X) (i : ℕ) : ℕ → X →L[ℝ] X
  | 0 => if i = 0 then W 0 else ContinuousLinearMap.id ℝ X
  | j + 1 => if j + 1 < i then ContinuousLinearMap.id ℝ X
      else (W (j + 1)).comp (rangeProdW W i j)

/-- Definitional unfolding of `rangeProdW` at `0`. -/
theorem rangeProdW_zero (W : ℕ → X →L[ℝ] X) (i : ℕ) :
    rangeProdW W i 0 = if i = 0 then W 0 else ContinuousLinearMap.id ℝ X := rfl

/-- Definitional unfolding of `rangeProdW` at `j + 1`. -/
theorem rangeProdW_succ (W : ℕ → X →L[ℝ] X) (i j : ℕ) :
    rangeProdW W i (j + 1) = if j + 1 < i then ContinuousLinearMap.id ℝ X
      else (W (j + 1)).comp (rangeProdW W i j) := rfl

/-- When $j < i$, `rangeProdW W i j = id`. -/
theorem rangeProdW_of_lt (W : ℕ → X →L[ℝ] X) {i j : ℕ} (hji : j < i) :
    rangeProdW W i j = ContinuousLinearMap.id ℝ X := by
  cases j with
  | zero =>
    have hi : i ≠ 0 := by omega
    simp [rangeProdW_zero, hi]
  | succ k => simp [rangeProdW_succ, hji]

/-- Extending `rangeProdW W i j` on the left by `W (j + 1)` whenever $i \le j + 1$. -/
theorem rangeProdW_succ_of_le (W : ℕ → X →L[ℝ] X) {i j : ℕ} (hij : i ≤ j + 1) :
    rangeProdW W i (j + 1) = (W (j + 1)).comp (rangeProdW W i j) := by
  rw [rangeProdW_succ]
  split_ifs with h
  · omega
  · rfl

/-- For $i \ge 1$, `rangeProdW W i i = W i`. -/
@[simp, grind =]
theorem rangeProdW_self (W : ℕ → X →L[ℝ] X) {i : ℕ} (hi : 1 ≤ i) :
    rangeProdW W i i = W i := by
  cases i with
  | zero => omega
  | succ k =>
    rw [rangeProdW_succ_of_le W (le_refl _), rangeProdW_of_lt W (Nat.lt_succ_self k),
      ContinuousLinearMap.comp_id]

/-- Accumulated cross-bias block operator
$\widetilde{W}_{i,n} = \sum_{j=i}^n \eta_{i,j-1} W_{j+1,n} V_j$. -/
noncomputable def leakageBiasOp (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (i n : ℕ) : X →L[ℝ] X :=
  ∑ j ∈ Finset.Icc i n, etaProd η i (j - 1) • ((rangeProdW W (j + 1) n).comp (V j))

/-- Definitional unfolding of `leakageBiasOp`. -/
theorem leakageBiasOp_def (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (i n : ℕ) :
    leakageBiasOp V W η i n =
      ∑ j ∈ Finset.Icc i n, etaProd η i (j - 1) • ((rangeProdW W (j + 1) n).comp (V j)) := rfl

/-- For $n < i$, `leakageBiasOp V W η i n = 0`. -/
theorem leakageBiasOp_of_lt (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) {i n : ℕ} (hni : n < i) :
    leakageBiasOp V W η i n = 0 := by
  simp [leakageBiasOp, Finset.Icc_eq_empty (Nat.not_le.mpr hni)]

/-- For $i \ge 1$, `leakageBiasOp V W η i i = V i`. -/
@[simp, grind =]
theorem leakageBiasOp_self (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    leakageBiasOp V W η i i = V i := by
  have hi_lt : i - 1 < i := Nat.sub_lt hi zero_lt_one
  simp [leakageBiasOp, etaProd_of_lt η hi_lt, rangeProdW_of_lt W (Nat.lt_succ_self i)]

/-- Step recurrence for `leakageBiasOp`: for $i \le n + 1$,
$\widetilde{W}_{i, n+1} = W_{n+1} \circ \widetilde{W}_{i, n} + \eta_{i, n} V_{n+1}$. -/
theorem leakageBiasOp_succ (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) {i n : ℕ}
    (hin : i ≤ n + 1) :
    leakageBiasOp V W η i (n + 1) =
      (W (n + 1)).comp (leakageBiasOp V W η i n) + etaProd η i n • V (n + 1) := by
  have hIcc : Finset.Icc i (n + 1) = insert (n + 1) (Finset.Icc i n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc i n := by simp
  rw [leakageBiasOp, hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel,
    rangeProdW_of_lt W (Nat.lt_succ_self (n + 1)), ContinuousLinearMap.id_comp, add_comm]
  congr 1
  ext x
  rw [leakageBiasOp, ContinuousLinearMap.comp_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hj).2
  rw [rangeProdW_succ_of_le W hj_le, ContinuousLinearMap.comp_apply]

/-- Equivalent explicit form of `leakageBiasOp` when $V_j = \frac{\lambda_j}{1 + \lambda_j \chi_j}
I$. -/
theorem leakageBiasOp_rescaled {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [CompleteSpace X] (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (lam μ : ℕ → ℝ) (chiBar : ℝ) (η : ℕ → ℝ) (i n : ℕ) :
    leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n =
      ∑ j ∈ Finset.Icc i n,
        (lam j / (1 + lam j * rescaledChi μ chiBar j) * etaProd η i (j - 1)) •
          rangeProdW (rescaledStateOp T D lam μ chiBar) (j + 1) n := by
  rw [leakageBiasOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext x
  simp [rescaledBiasOp_apply, smul_smul, mul_comm]

/-- Exact linear slice formula for the virtual neural network: for all $1 \le i \le n + 1$,
$\mathrm{linSlice}(U_{\cdot+1}, i - 1, n) = \begin{bmatrix} W_{i,n} & \widetilde{W}_{i,n} \circ e
\\ 0 & \eta_{i,n}\mathrm{id} \end{bmatrix}$. -/
theorem linSlice_vnnBlockOp_eq (e : E ≃L[ℝ] X) (V W : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    linSlice (fun k ↦ vnnBlockOp e (W (k + 1)) (V (k + 1)) (η (k + 1))) (i - 1) n =
      vnnBlockOp e (rangeProdW W i n) (leakageBiasOp V W η i n) (etaProd η i n) := by
  induction n with
  | zero =>
    have hi1 : i = 1 := by omega
    subst hi1
    simp only [Nat.sub_self, linSlice_self]
    rw [rangeProdW_of_lt W zero_lt_one, leakageBiasOp_of_lt V W η zero_lt_one, etaProd_of_lt η
      zero_lt_one, vnnBlockOp_def, ContinuousLinearMap.zero_comp, one_smul,
      ContinuousLinearMap.blockOp_id]
  | succ k ih =>
    rcases eq_or_lt_of_le hin with h_eq | hlt
    · have hk : i - 1 = k + 1 := by omega
      rw [hk, linSlice_self, rangeProdW_of_lt W (by omega),
        leakageBiasOp_of_lt V W η (by omega), etaProd_of_lt η (by omega),
        vnnBlockOp_def, ContinuousLinearMap.zero_comp, one_smul, ContinuousLinearMap.blockOp_id]
    · have hle_k : i ≤ k + 1 := Nat.lt_succ_iff.mp hlt
      have him : i - 1 ≤ k := by omega
      rw [linSlice_succ _ him, ih hle_k]
      apply ContinuousLinearMap.ext
      intro z
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.comp_apply, vnnBlockOp_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, rangeProdW_succ_of_le W hle_k,
          leakageBiasOp_succ V W η hle_k, add_apply, smul_apply, map_add, map_smul]
        module
      · simp only [ContinuousLinearMap.comp_apply, vnnBlockOp_apply, WithLp.toLp_snd,
          etaProd_succ_of_le η hle_k, smul_smul]

/-- Effective step bias operator $\widetilde{V}_n = \widetilde{V}_n(\eta)$ in the leaky unfolded
architecture: $\widetilde{V}_n = \eta_{1, n-1} V_n$. -/
noncomputable def leakageBiasStepOp (V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (n : ℕ) : X →L[ℝ] X :=
  etaProd η 1 (n - 1) • V n

/-- Definitional unfolding of `leakageBiasStepOp`. -/
theorem leakageBiasStepOp_def (V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (n : ℕ) :
    leakageBiasStepOp V η n = etaProd η 1 (n - 1) • V n := rfl

/-- Pointwise evaluation of `leakageBiasStepOp`. -/
theorem leakageBiasStepOp_apply (V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (n : ℕ) (b : X) :
    leakageBiasStepOp V η n b = etaProd η 1 (n - 1) • V n b := rfl

/-- Recursive leaky unfolded network (`x_n = R_n(W_n x_{n-1} + \widetilde{V}_n b_0)`). -/
noncomputable def unfoldedLeakageNet (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X)
    (b₀ x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 => R (n + 1)
      (W (n + 1) (unfoldedLeakageNet W V η R b₀ x₀ n) +
        leakageBiasStepOp V η (n + 1) b₀)

/-- Zero-layer value of `unfoldedLeakageNet`. -/
@[simp, grind =]
theorem unfoldedLeakageNet_zero (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X)
    (b₀ x₀ : X) : unfoldedLeakageNet W V η R b₀ x₀ 0 = x₀ := rfl

/-- Successor-layer step of `unfoldedLeakageNet`. -/
@[simp, grind =]
theorem unfoldedLeakageNet_succ (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X)
    (b₀ x₀ : X) (n : ℕ) :
    unfoldedLeakageNet W V η R b₀ x₀ (n + 1) =
      R (n + 1) (W (n + 1) (unfoldedLeakageNet W V η R b₀ x₀ n) +
        leakageBiasStepOp V η (n + 1) b₀) := rfl

/-- Cascading $n$ layers of the virtual network yields the leaky unfolded iterate in the first
coordinate and $(\eta_n \cdots \eta_1) b_0$ in the second coordinate. -/
theorem vnnLayer_eq_unfoldedLeakageNet (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (x₀ : X) (b₀ : E) :
    ∀ n : ℕ,
      vnnLayer e W V η R n (WithLp.toLp 2 (x₀, b₀)) =
        WithLp.toLp 2 (unfoldedLeakageNet W V η R (e b₀) x₀ n, etaProd η 1 n • b₀) := by
  intro n
  induction n with
  | zero =>
    simp [etaProd_of_lt η zero_lt_one]
  | succ k ih =>
    rw [vnnLayer_succ, ih, vnnBlockOp_apply, vnnNonlinOp_def, unfoldedLeakageNet_succ]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, leakageBiasStepOp, Nat.add_sub_cancel,
        map_smul, smul_apply]
    · simp only [WithLp.toLp_snd, smul_smul, etaProd_succ_of_le η (Nat.le_add_left 1 k)]

/-- First coordinate of the $n$-layer virtual network equals `unfoldedLeakageNet`. -/
theorem vnnLayer_fst_eq_unfoldedLeakageNet (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (x₀ : X) (b₀ : E) (n : ℕ) :
    (vnnLayer e W V η R n (WithLp.toLp 2 (x₀, b₀))).fst =
      unfoldedLeakageNet W V η R (e b₀) x₀ n := by
  rw [vnnLayer_eq_unfoldedLeakageNet]; rfl

/-- Second coordinate of the $n$-layer virtual network equals $\eta_{1,n} b_0$. -/
theorem vnnLayer_snd_eq_etaProd_smul (e : E ≃L[ℝ] X) (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ)
    (R : ℕ → X → X) (x₀ : X) (b₀ : E) (n : ℕ) :
    (vnnLayer e W V η R n (WithLp.toLp 2 (x₀, b₀))).snd = etaProd η 1 n • b₀ := by
  rw [vnnLayer_eq_unfoldedLeakageNet]; rfl

/-- Unit-leakage reduction: when $\eta_n = 1$ for all $n \ge 1$, `unfoldedLeakageNet` reduces to
the rescaled unfolded forward-backward network. -/
theorem unfoldedLeakageNet_eq_rescaled_of_eta_eq_one [CompleteSpace X]
    {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z) (g₀ : X → EReal) (lam μ : ℕ → ℝ) (chiBar : ℝ)
    {η : ℕ → ℝ} (hη : ∀ n, 1 ≤ n → η n = 1) (b₀ x₀ : X) :
    ∀ n : ℕ,
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
          (rescaledProxOp g₀ lam μ chiBar) b₀ x₀ n =
        unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [unfoldedLeakageNet_succ, unfoldedRescaledNet_succ, ih, leakageBiasStepOp,
      Nat.add_sub_cancel]
    have hprod1 : etaProd η 1 k = 1 := by
      rw [etaProd_eq_prod_Icc]
      exact Finset.prod_eq_one fun j hj ↦ hη j (Finset.mem_Icc.mp hj).1
    rw [hprod1, one_smul]

/-- **Remark 3.1 (gradient-step error interpretation of leakage)**:
at layer $n \ge 1$, the leaky bias argument equals the unperturbed forward-backward bias plus the
additive gradient error $e_n = \frac{\lambda_n}{1 + \lambda_n \chi_n}(\eta_{1, n-1} - 1) b_0$,
whose absolute error coefficients are summable whenever
$\sum_{n=2}^\infty \frac{\lambda_n}{1 + \lambda_n \chi_n} |\eta_{1, n-1} - 1| < \infty$. -/
theorem remark3_1_inexact_step_identity (lam μ : ℕ → ℝ) (chiBar : ℝ) (η : ℕ → ℝ)
    (W_n : X →L[ℝ] X) (x b₀ : X) (n : ℕ) :
    let e_n : X := (lam n / (1 + lam n * rescaledChi μ chiBar n) *
      (etaProd η 1 (n - 1) - 1)) • b₀
    W_n x + leakageBiasStepOp (rescaledBiasOp lam μ chiBar) η n b₀ =
      W_n x + rescaledBiasOp lam μ chiBar n b₀ + e_n := by
  intro e_n
  simp only [leakageBiasStepOp, smul_apply, rescaledBiasOp_apply, e_n, smul_smul]
  rw [add_assoc]
  congr 1
  rw [← add_smul]
  congr 1
  ring

end VirtualNetwork

end UnfoldedFB

end
