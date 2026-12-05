module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12733.JacobiInequality
public import Papers.arxiv_2407_12733.GradientBound

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Forward-in-Time Interior Hessian Bounds for Potential Lagrangian Mean Curvature Flow

Formalization of Section 4 (*Hessian bound*) of Arunima Bhattacharya, Micah Warren, and Daniel
Weser, *A Liouville type theorem for ancient Lagrangian mean curvature flows* (`arXiv:2407.12733`,
`arxiv.tex`, lines 402–596), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2407_12733.lagrangianKorevaarPhase`, `lagrangianKorevaarCutoff`,
  `lagrangianKorevaarWeight`, `lagrangianKorevaarTest`
- `Papers.arxiv_2407_12733.lagrangian_volumeRoot_bound_of_gradient_closedBall`,
  `lagrangian_hessian_bound_of_gradient`, `lagrangian_hessian_bound_of_gradient_zero_phase`,
  `lagrangian_hessian_bound_of_gradient_of_convexOn`
- `Papers.arxiv_2407_12733.lagrangianHessianBoundConst`,
  `lagrangian_hessian_bound_of_oscillation`,
  `lagrangian_hessian_bound_of_oscillation_of_convexOn`,
  `lagrangian_hessian_bound_fin2_witness`

## Source correspondence
Section 4 (`lines 402–596`) of `arxiv.tex`: Korevaar–Evans–Spruck
auxiliary functions (`lines 429–440`), Proposition 4.1 (`\label{Hb}`, `lines 407–554`), and
Proposition 4.2 (`\label{main}`, `lines 559–596`).

## Formalization Notes
Two minor intermediate display slips appear in Section 4 of `arxiv.tex` (neither changes the
qualitative statement of Proposition 4.2): (1) lines 434–435 write $f = e^{K\phi} - 1$ and
$\eta = f \circ \phi$ where $f(s) = e^{Ks} - 1$ is intended (as used throughout lines 473–493);
(2) line 592 writes $e(16)^n$ in the numerator when substituting $K = 1$ into Proposition 4.1,
whereas $e^{2nK}(\frac{2\alpha}{2\alpha - 3n})^n\big|_{K=1, \alpha = 8n/5} = e^{2n} 16^n$
(giving $\lambda_{\max}(\frac{1}{n}, 0) \le (\frac{4e}{e^{3/125} - 1})^n$).
-/

public section
noncomputable section
namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff Gradient MatrixOrder RealInnerProductSpace

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ
local notation "Hes[" u "," t "," x "]" => TauCeti.PDE.spatialHessianMatrix u t x
local notation "gInv[" S "]" => (graphicalLagrangianMetric S)⁻¹

/-! ### Korevaar–Evans–Spruck auxiliary functions -/
section KorevaarAux
/-- Uncut Korevaar–Evans–Spruck phase
$\psi(t, x) = \alpha \lVert \nabla u(t, x) \rVert^2 - \alpha \gamma + n t (1 - \lVert x \rVert^2)$.
-/
def lagrangianKorevaarPhase (n : ℕ) (α γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * ‖gradient (u t) x‖ ^ 2 - α * γ + (n : ℝ) * t * (1 - ‖x‖ ^ 2)
/-- Function-level unfolding of `lagrangianKorevaarPhase`. -/
theorem lagrangianKorevaarPhase_def (n : ℕ) (α γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    lagrangianKorevaarPhase n α γ u = fun t x ↦ α * ‖gradient (u t) x‖ ^ 2 - α * γ +
      (n : ℝ) * t * (1 - ‖x‖ ^ 2) := by ext t x; rw [lagrangianKorevaarPhase]
/-- Pointwise evaluation of `lagrangianKorevaarPhase`. -/
@[simp, grind =] theorem lagrangianKorevaarPhase_apply (n : ℕ) (α γ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianKorevaarPhase n α γ u t x = α * ‖gradient (u t) x‖ ^ 2 - α * γ +
      (n : ℝ) * t * (1 - ‖x‖ ^ 2) := by rw [lagrangianKorevaarPhase]
/-- Positive-part Korevaar cutoff $\phi(t, x) = \max(\psi(t, x), 0)$. -/
def lagrangianKorevaarCutoff (n : ℕ) (α γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := max (lagrangianKorevaarPhase n α γ u t x) 0
/-- Function-level unfolding of `lagrangianKorevaarCutoff`. -/
theorem lagrangianKorevaarCutoff_def (n : ℕ) (α γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    lagrangianKorevaarCutoff n α γ u = fun t x ↦ max (lagrangianKorevaarPhase n α γ u t x) 0 := by
  ext t x; rw [lagrangianKorevaarCutoff]
/-- Pointwise evaluation of `lagrangianKorevaarCutoff`. -/
@[simp, grind =] theorem lagrangianKorevaarCutoff_apply (n : ℕ) (α γ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianKorevaarCutoff n α γ u t x = max (lagrangianKorevaarPhase n α γ u t x) 0 := by
  rw [lagrangianKorevaarCutoff]
/-- Exponential Korevaar weight $\eta(t, x) = e^{K \phi(t, x)} - 1$. -/
def lagrangianKorevaarWeight (n : ℕ) (α γ K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (K * lagrangianKorevaarCutoff n α γ u t x) - 1
/-- Function-level unfolding of `lagrangianKorevaarWeight`. -/
theorem lagrangianKorevaarWeight_def (n : ℕ) (α γ K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    lagrangianKorevaarWeight n α γ K u = fun t x ↦
      Real.exp (K * lagrangianKorevaarCutoff n α γ u t x) - 1 := by
  ext t x; rw [lagrangianKorevaarWeight]
/-- Pointwise evaluation of `lagrangianKorevaarWeight`. -/
@[simp, grind =] theorem lagrangianKorevaarWeight_apply (n : ℕ) (α γ K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianKorevaarWeight n α γ K u t x =
      Real.exp (K * lagrangianKorevaarCutoff n α γ u t x) - 1 := by rw [lagrangianKorevaarWeight]
/-- Korevaar–Evans–Spruck test product $h(t, x) = \eta(t, x)\, b(t, x)$. -/
def lagrangianKorevaarTest (n : ℕ) (α γ K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangianKorevaarWeight n α γ K u t x * lagrangianPotentialVolumeRoot u t x
/-- Function-level unfolding of `lagrangianKorevaarTest`. -/
theorem lagrangianKorevaarTest_def (n : ℕ) (α γ K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    lagrangianKorevaarTest n α γ K u = fun t x ↦ lagrangianKorevaarWeight n α γ K u t x *
      lagrangianPotentialVolumeRoot u t x := by ext t x; rw [lagrangianKorevaarTest]
/-- Pointwise evaluation of `lagrangianKorevaarTest`. -/
@[simp, grind =] theorem lagrangianKorevaarTest_apply (n : ℕ) (α γ K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianKorevaarTest n α γ K u t x = lagrangianKorevaarWeight n α γ K u t x *
      lagrangianPotentialVolumeRoot u t x := by rw [lagrangianKorevaarTest]
end KorevaarAux

/-! ### Linearized operator calculus for the Korevaar test function -/
section KorevaarCalculus
variable {n : ℕ}

private lemma norm_sq_eq_sum_coord_sq (x : Euc[n]) : ‖x‖ ^ 2 = ∑ k : Fin n, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
private lemma slice_reg {f : ℝ → Euc[n] → ℝ} {t : ℝ} {x : Euc[n]}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (t, x)) :
    DifferentiableAt ℝ (fun s ↦ f s x) t ∧ ContDiffAt ℝ 2 (f t) x :=
  ⟨(hf.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp),
    (hf.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)⟩
private lemma real_spectral_eq {S : Mat[n]} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Mat[n]) * (hS.eigenvectorUnitary : Mat[n])ᵀ = 1 ∧
      (hS.eigenvectorUnitary : Mat[n])ᵀ * (hS.eigenvectorUnitary : Mat[n]) = 1 ∧
      S = (hS.eigenvectorUnitary : Mat[n]) * Matrix.diagonal hS.eigenvalues *
        (hS.eigenvectorUnitary : Mat[n])ᵀ := by
  have hstar : star (hS.eigenvectorUnitary : Mat[n]) = (hS.eigenvectorUnitary : Mat[n])ᵀ := rfl
  refine ⟨Unitary.coe_mul_star_self hS.eigenvectorUnitary,
    hstar ▸ Unitary.coe_star_mul_self hS.eigenvectorUnitary, ?_⟩
  simpa only [hstar, RCLike.ofReal_real_eq_id, Function.id_comp, Unitary.conjStarAlgAut_apply]
    using hS.spectral_theorem
private lemma contDiffAt_grad_coord {u : ℝ → Euc[n] → ℝ} {t : ℝ} {x : Euc[n]}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) (k : Fin n) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Euc[n] ↦ gradient (u q.1) q.2 k) (t, x) := by
  refine (contDiffAt_coordFDeriv hu (by simp) k).congr_of_eventuallyEq ?_
  filter_upwards [(hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)] with q hq
  rw [← fderiv_single_eq_gradient_apply,
    fderiv_space_eq_coordFDeriv (hq.differentiableAt one_ne_zero) k]
private lemma contDiffAt_lagrangianKorevaarPhase {α γ : ℝ} {u : ℝ → Euc[n] → ℝ} {t : ℝ}
    {x : Euc[n]} (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (lagrangianKorevaarPhase n α γ u)) (t, x) := by
  have hgrad := ContDiffAt.sum (s := (Finset.univ : Finset (Fin n))) fun k _ ↦
    (contDiffAt_grad_coord hu k).pow 2
  have hnorm2 : ContDiff ℝ ∞ (fun q : ℝ × Euc[n] ↦ ∑ k : Fin n, (q.2 k) ^ 2) :=
    ContDiff.sum fun k _ ↦
      ((EuclideanSpace.proj k : Euc[n] →L[ℝ] ℝ).contDiff.comp contDiff_snd).pow 2
  rw [show Function.uncurry (lagrangianKorevaarPhase n α γ u) = fun q ↦
      α * (∑ k : Fin n, (gradient (u q.1) q.2 k) ^ 2) - α * γ +
        (n : ℝ) * q.1 * (1 - ∑ k : Fin n, (q.2 k) ^ 2) by
    ext ⟨_, _⟩; simp [Function.uncurry, norm_sq_eq_sum_coord_sq]]
  exact ((contDiffAt_const.mul hgrad).sub contDiffAt_const).add
    ((contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_const.sub hnorm2.contDiffAt))
private lemma lagrangianParabolicOp_nonneg_of_localMax {u f : ℝ → Euc[n] → ℝ} {t₀ : ℝ}
    {x₀ : Euc[n]} (hf_sm : ContDiffAt ℝ ∞ (Function.uncurry f) (t₀, x₀))
    (hmax_x : IsLocalMax (f t₀) x₀) (hmax_t : IsLocalMaxOn (fun s ↦ f s x₀) (Set.Iic t₀) t₀) :
    gradient (f t₀) x₀ = 0 ∧ 0 ≤ lagrangianParabolicOp u f t₀ x₀ := by
  obtain ⟨hf_t, hf_x2⟩ := slice_reg hf_sm
  have hdt := hmax_t.hasDerivWithinAt_Iic_nonneg hf_t.hasDerivAt.hasDerivWithinAt
  have hA_qf : ∀ ξ : Euc[n], 0 ≤ gInv[Hes[u,t₀,x₀]].toQuadraticForm' ξ := fun ξ ↦ by
    simpa [Matrix.toQuadraticForm'_apply] using
      (posSemidef_inv_graphicalLagrangianMetric Hes[u,t₀,x₀]).dotProduct_mulVec_nonneg ξ
  have hhess_le : ∑ i : Fin n, ∑ j : Fin n, gInv[Hes[u,t₀,x₀]] i j * Hes[f,t₀,x₀] i j ≤ 0 := by
    simp only [TauCeti.PDE.spatialHessianMatrix_apply]
    exact TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hA_qf hf_x2 hmax_x
  rw [lagrangianParabolicOp_eq_sub_sum]
  exact ⟨by simp [gradient, hmax_x.fderiv_eq_zero], sub_nonneg.mpr (hhess_le.trans hdt)⟩
private lemma lagrangianParabolicOp_exp_sub_one (K : ℝ) {u ψ : ℝ → Euc[n] → ℝ} {t : ℝ}
    {x : Euc[n]} (hψ : ContDiffAt ℝ ∞ (Function.uncurry ψ) (t, x)) :
    lagrangianParabolicOp u (fun s y ↦ Real.exp (K * ψ s y) - 1) t x =
      K * Real.exp (K * ψ t x) * lagrangianParabolicOp u ψ t x -
        K ^ 2 * Real.exp (K * ψ t x) * lagrangianGradNormSq u ψ t x := by
  let η : ℝ → Euc[n] → ℝ := fun s y ↦ Real.exp (K * ψ s y) - 1
  obtain ⟨hψ_t, hψ_x2⟩ := slice_reg hψ
  have hdt : deriv (fun s ↦ η s x) t = K * Real.exp (K * ψ t x) * deriv (fun s ↦ ψ s x) t :=
    (((hψ_t.hasDerivAt.const_mul K).exp).sub_const 1).deriv.trans (by ring)
  have hf1 : fderiv ℝ (η t) =ᶠ[𝓝 x] fun y ↦ (K * Real.exp (K * ψ t y)) • fderiv ℝ (ψ t) y := by
    filter_upwards [hψ_x2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    rw [((((hy.differentiableAt (by decide)).hasFDerivAt.const_mul K).exp).sub_const 1).fderiv,
      smul_smul, mul_comm]
  have hcoeff : HasFDerivAt (fun y ↦ K * Real.exp (K * ψ t y))
      ((K ^ 2 * Real.exp (K * ψ t x)) • fderiv ℝ (ψ t) x) x :=
    ((((hψ_x2.differentiableAt (by decide)).hasFDerivAt.const_mul K).exp).const_mul K).congr_fderiv
      (by ext v; simp only [smul_apply, smul_eq_mul]; ring)
  have hfd2 := (hψ_x2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hhess : ∀ i j : Fin n, Hes[η,t,x] i j = K * Real.exp (K * ψ t x) * Hes[ψ,t,x] i j +
      K ^ 2 * Real.exp (K * ψ t x) * gradient (ψ t) x i * gradient (ψ t) x j := fun i j ↦ by
    rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply,
      ((hcoeff.smul hfd2.hasFDerivAt).congr_of_eventuallyEq hf1).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      fderiv_single_eq_gradient_apply]
  rw [lagrangianParabolicOp_eq_sub_sum, lagrangianParabolicOp_eq_sub_sum,
    lagrangianGradNormSq_eq_sum, hdt]; generalize gInv[Hes[u,t,x]] = G
  have hsum : (∑ i : Fin n, ∑ j : Fin n, G i j * Hes[η,t,x] i j) =
      K * Real.exp (K * ψ t x) * (∑ i : Fin n, ∑ j : Fin n, G i j * Hes[ψ,t,x] i j) +
      K ^ 2 * Real.exp (K * ψ t x) *
        (∑ i : Fin n, ∑ j : Fin n, G i j * gradient (ψ t) x i * gradient (ψ t) x j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hhess i j]; ring
  rw [hsum]; ring
private lemma lagrangianParabolicOp_const_mul_add (c : ℝ) {u f g : ℝ → Euc[n] → ℝ} {t : ℝ}
    {x : Euc[n]} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (t, x))
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (t, x)) :
    lagrangianParabolicOp u (fun s y ↦ c * f s y + g s y) t x =
      c * lagrangianParabolicOp u f t x + lagrangianParabolicOp u g t x := by
  obtain ⟨hf_t, hf_x2⟩ := slice_reg hf; obtain ⟨hg_t, hg_x2⟩ := slice_reg hg
  have hdt : deriv (fun s ↦ c * f s x + g s x) t =
      c * deriv (fun s ↦ f s x) t + deriv (fun s ↦ g s x) t :=
    ((hf_t.hasDerivAt.const_mul c).add hg_t.hasDerivAt).deriv
  have hf1 : fderiv ℝ (fun y ↦ c * f t y + g t y) =ᶠ[𝓝 x]
      fun y ↦ c • fderiv ℝ (f t) y + fderiv ℝ (g t) y := by
    filter_upwards [hf_x2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞),
      hg_x2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)] with y hyf hyg
    exact (((hyf.differentiableAt (by decide)).hasFDerivAt.const_mul c).add
      (hyg.differentiableAt (by decide)).hasFDerivAt).fderiv
  have hhess : Hes[fun s y ↦ c * f s y + g s y,t,x] = c • Hes[f,t,x] + Hes[g,t,x] := by
    have hdf2 := (hf_x2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hdg2 := (hg_x2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    ext i j; rw [TauCeti.PDE.spatialHessianMatrix_apply,
      (((hdf2.hasFDerivAt.const_smul c).add hdg2.hasFDerivAt).congr_of_eventuallyEq hf1).fderiv]
    simp [TauCeti.PDE.spatialHessianMatrix_apply]
  rw [lagrangianParabolicOp_def, lagrangianParabolicOp_def, lagrangianParabolicOp_def, hdt, hhess,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
private lemma lagrangianParabolicOp_korevaarPhase {Θ₀ α γ : ℝ} {u : ℝ → Euc[n] → ℝ} {t : ℝ}
    {x : Euc[n]} (hu_sm : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_pde : ∀ᶠ y in 𝓝 x, deriv (fun s ↦ u s y) t = lagrangianHessianAngle Hes[u,t,y] - Θ₀) :
    lagrangianParabolicOp u (lagrangianKorevaarPhase n α γ u) t x =
      -2 * α * (gInv[Hes[u,t,x]] * (Hes[u,t,x] * Hes[u,t,x])).trace +
        (n : ℝ) * (1 - ‖x‖ ^ 2) + 2 * (n : ℝ) * t * (gInv[Hes[u,t,x]]).trace := by
  let v : Fin n → ℝ → Euc[n] → ℝ := fun k s y ↦ gradient (u s) y k
  let w : ℝ → Euc[n] → ℝ := fun s y ↦ -α * γ + (n : ℝ) * s * (1 - ‖y‖ ^ 2)
  have hv_cd : ∀ k, ContDiffAt ℝ ∞ (Function.uncurry (v k)) (t, x) :=
    fun k ↦ contDiffAt_grad_coord hu_sm k
  have hsum_cd : ContDiffAt ℝ ∞ (Function.uncurry fun s y ↦ ∑ k, v k s y * v k s y) (t, x) := by
    rw [show (Function.uncurry fun s y ↦ ∑ k : Fin n, v k s y * v k s y) =
        fun q ↦ ∑ k : Fin n, Function.uncurry (fun s y ↦ v k s y * v k s y) q by ext ⟨_, _⟩; rfl]
    exact ContDiffAt.sum fun k _ ↦ (hv_cd k).mul (hv_cd k)
  have hw_cd : ContDiffAt ℝ ∞ (Function.uncurry w) (t, x) := by
    have hnorm2 : ContDiff ℝ ∞ (fun q : ℝ × Euc[n] ↦ ∑ k : Fin n, (q.2 k) ^ 2) :=
      ContDiff.sum fun k _ ↦
        ((EuclideanSpace.proj k : Euc[n] →L[ℝ] ℝ).contDiff.comp contDiff_snd).pow 2
    rw [show Function.uncurry w = fun q ↦ -α * γ + (n : ℝ) * q.1 * (1 - ∑ k : Fin n, (q.2 k) ^ 2)
        by ext ⟨_, _⟩; simp [Function.uncurry, w, norm_sq_eq_sum_coord_sq]]
    exact contDiffAt_const.add
      ((contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_const.sub hnorm2.contDiffAt))
  have hψ_eq : lagrangianKorevaarPhase n α γ u =
      fun s y ↦ α * (∑ k, v k s y * v k s y) + w s y := by
    ext s y; rw [lagrangianKorevaarPhase_apply, norm_sq_eq_sum_coord_sq]
    dsimp only [v, w]; simp only [sq]; ring
  have hw_op : lagrangianParabolicOp u w t x =
      (n : ℝ) * (1 - ‖x‖ ^ 2) + 2 * (n : ℝ) * t * (gInv[Hes[u,t,x]]).trace := by
    have hdt : deriv (fun s ↦ w s x) t = (n : ℝ) * (1 - ‖x‖ ^ 2) :=
      ((((hasDerivAt_id' t).mul_const ((n : ℝ) * (1 - ‖x‖ ^ 2))).const_add
        (-α * γ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by dsimp only [w]; ring)).deriv.trans (one_mul _)
    let A : Mat[n] := (-2 * (n : ℝ) * t) • 1
    have hslice : w t = lagrangianQuadraticPotential A 0 (-α * γ + (n : ℝ) * t) 0 0 := by
      ext y; have hq : ∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j =
          (-2 * (n : ℝ) * t) * ‖y‖ ^ 2 := by
        rw [norm_sq_eq_sum_coord_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [A, Ne.symm hji]) (by simp)]
        simp only [A, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sq]; ring
      rw [lagrangianQuadraticPotential_apply, inner_zero_left, add_zero, mul_zero, add_zero, hq]
      dsimp only [w]; ring
    have hhess : Hes[w,t,x] = A := by
      ext i j; rw [TauCeti.PDE.spatialHessianMatrix_apply, hslice,
        ← TauCeti.PDE.spatialHessianMatrix_apply
          (lagrangianQuadraticPotential A 0 (-α * γ + (n : ℝ) * t) 0) 0 x i j,
        spatialHessianMatrix_lagrangianQuadraticPotential (Matrix.isSymm_one.smul _)]
    rw [lagrangianParabolicOp_def, hdt, hhess]; generalize gInv[Hes[u,t,x]] = G
    simp only [A, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring
  have hS_symm := TauCeti.PDE.spatialHessianMatrix_isSymm (slice_reg hu_sm).2
  have hgrad_coord : ∀ k i : Fin n, gradient (v k t) x i = Hes[u,t,x] i k := fun k i ↦ by
    have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) (t, x) := hu_sm.of_le (by simp)
    have hev : (fun y ↦ gradient (u t) y k) =ᶠ[𝓝 x]
        fun y ↦ coordFDeriv k (Function.uncurry u) (t, y) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hu2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with y hy
      dsimp only [id_eq] at hy; rw [← fderiv_single_eq_gradient_apply,
        fderiv_space_eq_coordFDeriv (p := (t, y)) (hy.differentiableAt (by decide)) k]
    rw [← fderiv_single_eq_gradient_apply, hev.fderiv_eq,
      spatialHessianMatrix_eq_coordFDeriv (p := (t, x)) hu2 i k]
    exact fderiv_space_eq_coordFDeriv (u := fun s y ↦ coordFDeriv k (Function.uncurry u) (s, y))
      (p := (t, x)) ((contDiffAt_coordFDeriv (m := 1) hu2 (by decide) k).differentiableAt
        one_ne_zero) i
  have hop_sum : ∀ s : Finset (Fin n),
      lagrangianParabolicOp u (fun τ y ↦ ∑ k ∈ s, v k τ y * v k τ y) t x =
        ∑ k ∈ s, lagrangianParabolicOp u (fun τ y ↦ v k τ y * v k τ y) t x := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => exact lagrangianParabolicOp_zero u t x
    | @insert a s has ih =>
      have hcd : ContDiffAt ℝ ∞ (Function.uncurry fun τ y ↦ ∑ k ∈ s, v k τ y * v k τ y) (t, x) := by
        rw [show (Function.uncurry fun τ y ↦ ∑ k ∈ s, v k τ y * v k τ y) =
            fun q ↦ ∑ k ∈ s, Function.uncurry (fun τ y ↦ v k τ y * v k τ y) q by ext ⟨_, _⟩; rfl]
        exact ContDiffAt.sum fun k _ ↦ (hv_cd k).mul (hv_cd k)
      rw [show (fun τ y ↦ ∑ k ∈ insert a s, v k τ y * v k τ y) =
          fun τ y ↦ 1 * (v a τ y * v a τ y) + ∑ k ∈ s, v k τ y * v k τ y by
            ext τ y; simp [Finset.sum_insert has],
        Finset.sum_insert has, lagrangianParabolicOp_const_mul_add 1 ((hv_cd a).mul (hv_cd a)) hcd,
        one_mul, ih]
  have hv_sq : ∀ k : Fin n, lagrangianParabolicOp u (fun s y ↦ v k s y * v k s y) t x =
      -2 * ∑ i : Fin n, ∑ j : Fin n, gInv[Hes[u,t,x]] i j * Hes[u,t,x] i k * Hes[u,t,x] j k :=
    fun k ↦ by
      obtain ⟨hv_t, hv_x2⟩ := slice_reg (hv_cd k)
      rw [lagrangianParabolicOp_mul hv_t hv_t hv_x2 hv_x2,
        lagrangianParabolicOp_gradient_coord_eq_zero hu_sm hu_pde k]
      simp only [hgrad_coord, zero_mul, sub_eq_neg_add, zero_add]; ring_nf
  rw [hψ_eq, lagrangianParabolicOp_const_mul_add α hsum_cd hw_cd, hop_sum Finset.univ,
    show (∑ k : Fin n, lagrangianParabolicOp u (fun s y ↦ v k s y * v k s y) t x) = _ from
      Finset.sum_congr rfl fun k _ ↦ hv_sq k, hw_op]
  generalize gInv[Hes[u,t,x]] = G; generalize hM : Hes[u,t,x] = M; rw [hM] at hS_symm
  have hsum_tr : (∑ k : Fin n, -2 * ∑ i : Fin n, ∑ j : Fin n, G i j * M i k * M j k) =
      -2 * (G * (M * M)).trace := by
    rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hS_symm.apply k i]; ring
  rw [hsum_tr]; ring
private lemma trace_inv_graphicalLagrangianMetric_spectral {S : Mat[n]} (hS : S.IsHermitian) :
    gInv[S].trace = ∑ i : Fin n, (1 + (hS.eigenvalues i) ^ 2)⁻¹ ∧ (gInv[S] * (S * S)).trace =
      ∑ i : Fin n, (hS.eigenvalues i) ^ 2 / (1 + (hS.eigenvalues i) ^ 2) := by
  let U : Mat[n] := hS.eigenvectorUnitary; let lam : Fin n → ℝ := hS.eigenvalues
  obtain ⟨hUU, hUtU, hS_spec⟩ := real_spectral_eq hS
  have hUtSU : Uᵀ * S * U = Matrix.diagonal lam := by
    calc Uᵀ * S * U = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by
          rw [congrArg (fun M ↦ Uᵀ * M * U) hS_spec]; dsimp only [U, lam]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hdiag_inv : gInv[Matrix.diagonal lam] = Matrix.diagonal (fun i ↦ (1 + (lam i) ^ 2)⁻¹) := by
    have hdg : graphicalLagrangianMetric (Matrix.diagonal lam) =
        Matrix.diagonal (fun i ↦ 1 + (lam i) ^ 2) := by
      ext i j; by_cases hij : i = j
      · subst hij; rw [graphicalLagrangianMetric_apply, Finset.sum_eq_single i
          (fun _ _ hki ↦ by simp [hki]) (by simp)]; simp [sq]
      · rw [graphicalLagrangianMetric_apply, Matrix.one_apply_ne hij,
          Matrix.diagonal_apply_ne _ hij, zero_add]
        exact Finset.sum_eq_zero fun k _ ↦ by by_cases hki : k = i <;> simp [hki, hij]
    rw [hdg]; exact Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ (1 + (lam i) ^ 2) * (1 + (lam i) ^ 2)⁻¹) = fun _ ↦ (1 : ℝ) by
        ext i; exact mul_inv_cancel₀ (by positivity), Matrix.diagonal_one])
  have htr_inv : gInv[S].trace = ∑ i : Fin n, (1 + (lam i) ^ 2)⁻¹ :=
    calc gInv[S].trace = ((U * Uᵀ) * gInv[S]).trace := by rw [hUU, Matrix.one_mul]
      _ = (Uᵀ * gInv[S] * U).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm U]
      _ = ∑ i : Fin n, (1 + (lam i) ^ 2)⁻¹ := by
          rw [← inv_graphicalLagrangianMetric_conj_orthogonal hUU, hUtSU, hdiag_inv,
            Matrix.trace_diagonal]
  have hprod : gInv[S] * (S * S) = 1 - gInv[S] := by
    have hg_eq : graphicalLagrangianMetric S = 1 + S * S := by
      rw [graphicalLagrangianMetric_def, (Matrix.isHermitian_iff_isSymm.mp hS).eq]
    have hmul1 : gInv[S] * graphicalLagrangianMetric S = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_graphicalLagrangianMetric_pos S).ne')
    conv at hmul1 => lhs; arg 2; rw [hg_eq]
    rw [Matrix.mul_add, Matrix.mul_one] at hmul1; exact eq_sub_of_add_eq' hmul1
  refine ⟨htr_inv, ?_⟩
  rw [hprod, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_inv,
    show (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [lam]
    have hpos : (0 : ℝ) < 1 + (hS.eigenvalues i) ^ 2 := by positivity
    field_simp [hpos.ne']; ring
end KorevaarCalculus

/-! ### Proposition 4.1: Interior Hessian bound from small gradient -/
section HessianFromGradient
/-- **Closed-cylinder Korevaar maximum principle**: for a smooth convex potential LMCF solution $u$
on $[0, \frac{1}{n}] \times \overline{B}_1(0)$ satisfying the PDE on
$(0, \frac{1}{n}] \times B_1(0)$ and $\lVert \nabla u \rVert^2 \le \gamma$ with
$\alpha > \frac{3n}{2}$, $\alpha \gamma < 1$, and $K > 0$,
$b(\frac{1}{n}, 0)^{2n} \le e^{2nK}(\frac{2\alpha}{2\alpha - 3n})^n /
(e^{K(1 - \alpha\gamma)} - 1)^{2n}$. -/
theorem lagrangian_volumeRoot_bound_of_gradient_closedBall {n : ℕ} (hn : 0 < n)
    {Θ₀ α γ K : ℝ} (hα : (3 * (n : ℝ)) / 2 < α) (hαγ : α * γ < 1) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, deriv (fun s ↦ u s x) t =
      lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu_grad : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.closedBall 0 1,
      ‖gradient (u t) x‖ ^ 2 ≤ γ) :
    lagrangianPotentialVolumeRoot u (1 / (n : ℝ)) 0 ^ (2 * n) ≤
      Real.exp (2 * (n : ℝ) * K) * (2 * α / (2 * α - 3 * (n : ℝ))) ^ n /
        (Real.exp (K * (1 - α * γ)) - 1) ^ (2 * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := by linarith only [hn_pos, hα]
  have h2α3n : 0 < 2 * α - 3 * (n : ℝ) := by linarith only [hα]
  let T : ℝ := 1 / (n : ℝ); have hT_pos : 0 < T := one_div_pos.mpr hn_pos
  have hnT : (n : ℝ) * T = 1 := mul_one_div_cancel hn_pos.ne'
  let Q : Set (ℝ × Euc[n]) := Set.Icc 0 T ×ˢ Metric.closedBall 0 1
  let ψ := lagrangianKorevaarPhase n α γ u; let ϕ := lagrangianKorevaarCutoff n α γ u
  let η := lagrangianKorevaarWeight n α γ K u; let b := lagrangianPotentialVolumeRoot u
  let h := lagrangianKorevaarTest n α γ K u
  have hp_top_mem : (T, (0 : Euc[n])) ∈ Q :=
    ⟨⟨hT_pos.le, le_rfl⟩, Metric.mem_closedBall_self zero_le_one⟩
  have hh_cont : ContinuousOn (Function.uncurry h) Q := fun p hp ↦ by
    have hψ_ca := (contDiffAt_lagrangianKorevaarPhase (n := n) (α := α) (γ := γ)
      (hu_sm p.1 hp.1 p.2 hp.2)).continuousAt
    exact (((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hψ_ca.max continuousAt_const))).sub continuousAt_const).mul
      (contDiffAt_lagrangianPotentialVolumeRoot
        (hu_sm p.1 hp.1 p.2 hp.2)).continuousAt).continuousWithinAt
  obtain ⟨⟨t₀, x₀⟩, hp₀_mem, hp₀_max⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).exists_isMaxOn ⟨(T, 0), hp_top_mem⟩ hh_cont
  have hp₀_le : ∀ p ∈ Q, h p.1 p.2 ≤ h t₀ x₀ := fun p hp ↦ isMaxOn_iff.mp hp₀_max p hp
  have hψ_top : 1 - α * γ ≤ ψ T 0 := by
    dsimp only [ψ]; rw [lagrangianKorevaarPhase_apply, norm_zero, hnT]
    have hnn := mul_nonneg hα_pos.le (sq_nonneg ‖gradient (u T) 0‖)
    linarith only [hnn, show (1 : ℝ) * (1 - 0 ^ 2) = 1 by norm_num]
  have hexp_pos : 0 < Real.exp (K * (1 - α * γ)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hK (sub_pos.mpr hαγ)))
  have hη_top : Real.exp (K * (1 - α * γ)) - 1 ≤ η T 0 := by
    dsimp only [η]; rw [lagrangianKorevaarWeight_apply, lagrangianKorevaarCutoff_apply]
    exact sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hψ_top.trans (le_max_left _ 0)) hK.le)) 1
  have hη₀_pos : 0 < η t₀ x₀ := pos_of_mul_pos_left (lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le hexp_pos hη_top) (lagrangianPotentialVolumeRoot_pos u T 0))
    (hp₀_le (T, 0) hp_top_mem)) (lagrangianPotentialVolumeRoot_pos u t₀ x₀).le
  have hψ₀_pos : 0 < ψ t₀ x₀ := by
    have hexp1 : 1 < Real.exp (K * ϕ t₀ x₀) := by
      have hη_eq : η t₀ x₀ = Real.exp (K * ϕ t₀ x₀) - 1 := lagrangianKorevaarWeight_apply ..
      linarith only [hη₀_pos, hη_eq]
    have hϕ_pos := pos_of_mul_pos_right (Real.one_lt_exp_iff.mp hexp1) hK.le
    have hϕ_eq : ϕ t₀ x₀ = max (ψ t₀ x₀) 0 := lagrangianKorevaarCutoff_apply ..
    rw [hϕ_eq] at hϕ_pos; exact (lt_max_iff.mp hϕ_pos).resolve_right (lt_irrefl 0)
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le hp₀_mem.1.1 with rfl | hpos
    · exfalso; dsimp only [ψ] at hψ₀_pos
      rw [lagrangianKorevaarPhase_apply, mul_zero, zero_mul, add_zero] at hψ₀_pos
      linarith only [hψ₀_pos,
        mul_le_mul_of_nonneg_left (hu_grad 0 ⟨le_rfl, hT_pos.le⟩ x₀ hp₀_mem.2) hα_pos.le]
    · exact hpos
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Euc[n]) 1 := by
    rw [mem_ball_zero_iff]
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hp₀_mem.2) with hlt | heq
    · exact hlt
    · exfalso; dsimp only [ψ] at hψ₀_pos
      rw [lagrangianKorevaarPhase_apply, heq, one_pow, sub_self, mul_zero, add_zero] at hψ₀_pos
      linarith only [hψ₀_pos,
        mul_le_mul_of_nonneg_left (hu_grad t₀ hp₀_mem.1 x₀ hp₀_mem.2) hα_pos.le]
  have hu₀_sm := hu_sm t₀ hp₀_mem.1 x₀ hp₀_mem.2
  have hψ₀_sm := contDiffAt_lagrangianKorevaarPhase (n := n) (α := α) (γ := γ) hu₀_sm
  have hpde_slice : ∀ᶠ y in 𝓝 x₀,
      deriv (fun s ↦ u s y) t₀ = lagrangianHessianAngle Hes[u,t₀,y] - Θ₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
    exact hu_pde t₀ ⟨ht₀_pos, hp₀_mem.1.2⟩ y hy
  have hLψ_nn : 0 ≤ lagrangianParabolicOp u ψ t₀ x₀ := by
    let η_sm : ℝ → Euc[n] → ℝ := fun s y ↦ Real.exp (K * ψ s y) - 1
    let h_sm : ℝ → Euc[n] → ℝ := fun s y ↦ η_sm s y * b s y
    have hb₀_sm := contDiffAt_lagrangianPotentialVolumeRoot hu₀_sm
    have hηsm_cd : ContDiffAt ℝ ∞ (Function.uncurry η_sm) (t₀, x₀) :=
      ((contDiffAt_const.mul hψ₀_sm).exp).sub contDiffAt_const
    have hev_η : Function.uncurry η =ᶠ[𝓝 (t₀, x₀)] Function.uncurry η_sm := by
      filter_upwards [hψ₀_sm.continuousAt.eventually (Ioi_mem_nhds hψ₀_pos)] with ⟨s, y⟩ hpos
      have hpos' : 0 ≤ ψ s y := hpos.le
      change lagrangianKorevaarWeight n α γ K u s y = Real.exp (K * ψ s y) - 1
      rw [lagrangianKorevaarWeight_apply, lagrangianKorevaarCutoff_apply]
      exact congrArg (fun z ↦ Real.exp (K * z) - 1) (max_eq_left hpos')
    have hev_h : Function.uncurry h =ᶠ[𝓝 (t₀, x₀)] Function.uncurry h_sm :=
      hev_η.mono fun ⟨s, y⟩ hs ↦ by
        change lagrangianKorevaarTest n α γ K u s y = η_sm s y * b s y
        rw [lagrangianKorevaarTest_apply]; exact congrArg (· * b s y) hs
    have hh_self : h t₀ x₀ = h_sm t₀ x₀ := hev_h.self_of_nhds
    have hmax_x : IsLocalMax (h_sm t₀) x₀ := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hev_h,
        Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy hy_ball
      change h_sm t₀ y ≤ h_sm t₀ x₀; have hy' : h t₀ y = h_sm t₀ y := hy
      rw [← hy', ← hh_self]; exact hp₀_le (t₀, y) ⟨hp₀_mem.1, Metric.ball_subset_closedBall hy_ball⟩
    have hmax_t : IsLocalMaxOn (fun s ↦ h_sm s x₀) (Set.Iic t₀) t₀ := by
      filter_upwards [((continuousAt_id.prodMk continuousAt_const).eventually hev_h).filter_mono
        nhdsWithin_le_nhds, Icc_mem_nhdsLE ht₀_pos] with s hs hs_Icc
      change h_sm s x₀ ≤ h_sm t₀ x₀; have hs' : h s x₀ = h_sm s x₀ := hs
      rw [← hs', ← hh_self]
      exact hp₀_le (s, x₀) ⟨⟨hs_Icc.1, hs_Icc.2.trans hp₀_mem.1.2⟩, hp₀_mem.2⟩
    have hhsm_cd : ContDiffAt ℝ ∞ (Function.uncurry h_sm) (t₀, x₀) := hηsm_cd.mul hb₀_sm
    obtain ⟨hgrad_hsm, hLhsm_nn⟩ :=
      lagrangianParabolicOp_nonneg_of_localMax (u := u) hhsm_cd hmax_x hmax_t
    have hjac := lagrangian_jacobi_inequality hn hu₀_sm hpde_slice
      (hu_psd t₀ hp₀_mem.1 x₀ hp₀_mem.2)
    obtain ⟨hη_t, hη_x2⟩ := slice_reg hηsm_cd; obtain ⟨hb_t, hb_x2⟩ := slice_reg hb₀_sm
    have hmul_id := lagrangianParabolicOp_mul_of_gradient_eq_zero (u := u) hη_t hb_t hη_x2 hb_x2
      hgrad_hsm (lagrangianPotentialVolumeRoot_pos u t₀ x₀).ne'
    have hηsm_pos : 0 < η_sm t₀ x₀ := by
      have hη_self : η t₀ x₀ = η_sm t₀ x₀ := hev_η.self_of_nhds; rwa [← hη_self]
    have hLη_nn : 0 ≤ lagrangianParabolicOp u η_sm t₀ x₀ := by
      change 0 ≤ lagrangianParabolicOp u h_sm t₀ x₀ at hLhsm_nn; rw [hmul_id] at hLhsm_nn
      exact nonneg_of_mul_nonneg_left
        (by linarith only [hLhsm_nn, mul_nonpos_of_nonneg_of_nonpos hηsm_pos.le hjac])
        (lagrangianPotentialVolumeRoot_pos u t₀ x₀)
    have hexp_chain := lagrangianParabolicOp_exp_sub_one K (u := u) hψ₀_sm
    change lagrangianParabolicOp u η_sm t₀ x₀ = _ at hexp_chain; rw [hexp_chain] at hLη_nn
    have hsq_nn : 0 ≤ K ^ 2 * Real.exp (K * ψ t₀ x₀) * lagrangianGradNormSq u ψ t₀ x₀ :=
      mul_nonneg (mul_nonneg (sq_nonneg K) (Real.exp_pos _).le)
        (lagrangianGradNormSq_nonneg u ψ t₀ x₀)
    exact nonneg_of_mul_nonneg_right
      (by linarith only [hLη_nn, hsq_nn]) (mul_pos hK (Real.exp_pos _))
  have hS : Hes[u,t₀,x₀].IsHermitian := (hu_psd t₀ hp₀_mem.1 x₀ hp₀_mem.2).isHermitian
  have hLψ_val : lagrangianParabolicOp u ψ t₀ x₀ =
      -2 * α * (∑ i : Fin n, (hS.eigenvalues i) ^ 2 / (1 + (hS.eigenvalues i) ^ 2)) +
        (n : ℝ) * (1 - ‖x₀‖ ^ 2) +
        2 * (n : ℝ) * t₀ * (∑ i : Fin n, (1 + (hS.eigenvalues i) ^ 2)⁻¹) := by
    obtain ⟨htr_inv, htr_sq⟩ := trace_inv_graphicalLagrangianMetric_spectral hS
    exact (lagrangianParabolicOp_korevaarPhase (n := n) (α := α) (γ := γ) hu₀_sm hpde_slice).trans
      (congrArg₂ (· + ·) (congrArg (· + (n : ℝ) * (1 - ‖x₀‖ ^ 2)) (congrArg (-2 * α * ·) htr_sq))
        (congrArg (2 * (n : ℝ) * t₀ * ·) htr_inv))
  rw [hLψ_val] at hLψ_nn
  have htr_inv_le : (∑ i : Fin n, (1 + (hS.eigenvalues i) ^ 2)⁻¹) ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ inv_le_one_of_one_le₀
      (by have hsq := sq_nonneg (hS.eigenvalues i); linarith only [hsq])).trans_eq (by simp)
  have hbar1 : (n : ℝ) * (1 - ‖x₀‖ ^ 2) ≤ (n : ℝ) :=
    mul_le_of_le_one_right hn_pos.le (by have hsq := sq_nonneg ‖x₀‖; linarith only [hsq])
  have hbar2 : 2 * (n : ℝ) * t₀ * (∑ i : Fin n, (1 + (hS.eigenvalues i) ^ 2)⁻¹) ≤ 2 * (n : ℝ) := by
    have ht₀_n : 2 * (n : ℝ) * t₀ ≤ 2 := by
      have hnt := (mul_le_mul_of_nonneg_left hp₀_mem.1.2 hn_pos.le).trans_eq hnT
      linarith only [hnt]
    exact (mul_le_mul_of_nonneg_right ht₀_n (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
      (mul_le_mul_of_nonneg_left htr_inv_le zero_le_two)
  have hsum_eig : 2 * α * ∑ i : Fin n, (hS.eigenvalues i) ^ 2 / (1 + (hS.eigenvalues i) ^ 2) ≤
      3 * (n : ℝ) := by linarith only [hLψ_nn, hbar1, hbar2]
  have heig_factor : ∀ i : Fin n, 1 + (hS.eigenvalues i) ^ 2 ≤ 2 * α / (2 * α - 3 * (n : ℝ)) :=
    fun i ↦ by
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin n ↦ (hS.eigenvalues j) ^ 2 / (1 + (hS.eigenvalues j) ^ 2))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      have h_i := (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hsum_eig
      have hd_pos : 0 < 1 + (hS.eigenvalues i) ^ 2 := by positivity
      rw [le_div_iff₀ h2α3n]
      have hmul := mul_le_mul_of_nonneg_right h_i hd_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hd_pos.ne'] at hmul
      linarith only [hmul, show (1 + (hS.eigenvalues i) ^ 2) * (2 * α - 3 * (n : ℝ)) =
        2 * α + (2 * α * (hS.eigenvalues i) ^ 2 - 3 * (n : ℝ) * (1 + (hS.eigenvalues i) ^ 2))
        by ring]
  have hb₀_pow : b t₀ x₀ ^ (2 * n) ≤ (2 * α / (2 * α - 3 * (n : ℝ))) ^ n := by
    have hv := lagrangianVolumeRoot_pow_two_mul_of_isHermitian hS
    rw [Fintype.card_fin] at hv; dsimp only [b]; rw [lagrangianPotentialVolumeRoot_def, hv]
    refine (?_ : _ ≤ ∏ _i : Fin n, (2 * α / (2 * α - 3 * (n : ℝ)))).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    gcongr with i; exact heig_factor i
  have hϕ₀_le_one : ϕ t₀ x₀ ≤ 1 := by
    dsimp only [ϕ]; rw [lagrangianKorevaarCutoff_apply]; refine max_le ?_ zero_le_one
    rw [lagrangianKorevaarPhase_apply]
    have h1 := mul_le_mul_of_nonneg_left (hu_grad t₀ hp₀_mem.1 x₀ hp₀_mem.2) hα_pos.le
    have hx_le : ‖x₀‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (norm_nonneg x₀) (mem_closedBall_zero_iff.mp hp₀_mem.2) 2
    have h2 : (n : ℝ) * t₀ * (1 - ‖x₀‖ ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₀_mem.1.2 hn_pos.le)
        (sub_nonneg.mpr hx_le)).trans
        (by rw [hnT, one_mul]; have hsq := sq_nonneg ‖x₀‖; linarith only [hsq])
    linarith only [h1, h2]
  have hη₀_le : η t₀ x₀ ≤ Real.exp K := by
    dsimp only [η]; rw [lagrangianKorevaarWeight_apply]
    linarith only [Real.exp_le_exp.mpr (mul_le_of_le_one_right hK.le hϕ₀_le_one)]
  have hbase_le : (Real.exp (K * (1 - α * γ)) - 1) * b T 0 ≤ Real.exp K * b t₀ x₀ :=
    calc (Real.exp (K * (1 - α * γ)) - 1) * b T 0
        ≤ η T 0 * b T 0 :=
            mul_le_mul_of_nonneg_right hη_top (lagrangianPotentialVolumeRoot_pos u T 0).le
      _ = h T 0 := (lagrangianKorevaarTest_apply n α γ K u T 0).symm
      _ ≤ h t₀ x₀ := hp₀_le (T, 0) hp_top_mem
      _ = η t₀ x₀ * b t₀ x₀ := lagrangianKorevaarTest_apply n α γ K u t₀ x₀
      _ ≤ Real.exp K * b t₀ x₀ :=
          mul_le_mul_of_nonneg_right hη₀_le (lagrangianPotentialVolumeRoot_pos u t₀ x₀).le
  have hpow_le := pow_le_pow_left₀
    (mul_nonneg hexp_pos.le (lagrangianPotentialVolumeRoot_pos u T 0).le) hbase_le (2 * n)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
    show ((2 * n : ℕ) : ℝ) * K = 2 * (n : ℝ) * K by push_cast; ring] at hpow_le
  rw [le_div_iff₀ (pow_pos hexp_pos (2 * n)), mul_comm]
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hb₀_pow (Real.exp_pos _).le)

private lemma parRescale_gradient_hessian_deriv {n : ℕ} {r : ℝ} (hr : 0 < r)
    {u : ℝ → Euc[n] → ℝ} {t : ℝ} {x : Euc[n]}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (r ^ 2 * t, r • x)) :
    let u_r : ℝ → Euc[n] → ℝ := fun s y ↦ (r ^ 2)⁻¹ * u (r ^ 2 * s) (r • y)
    ContDiffAt ℝ ∞ (Function.uncurry u_r) (t, x) ∧
      gradient (u_r t) x = r⁻¹ • gradient (u (r ^ 2 * t)) (r • x) ∧
      Hes[u_r,t,x] = Hes[u,r ^ 2 * t,r • x] ∧
      deriv (fun s ↦ u_r s x) t = deriv (fun s ↦ u s (r • x)) (r ^ 2 * t) := by
  intro u_r; have hr_ne : r ≠ 0 := hr.ne'; have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  let Φ : ℝ × Euc[n] → ℝ × Euc[n] := fun p ↦ (r ^ 2 * p.1, r • p.2)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul r)
  have huΦ : ContDiffAt ℝ ∞ (Function.uncurry u) (Φ (t, x)) := hu
  have hur_cd : ContDiffAt ℝ ∞ (Function.uncurry u_r) (t, x) :=
    contDiffAt_const.mul (huΦ.comp (t, x) hΦ_cd.contDiffAt)
  obtain ⟨hu_t, hu_x2⟩ := slice_reg hu; let S_clm := r • ContinuousLinearMap.id ℝ Euc[n]
  have hf1_ev : fderiv ℝ (u_r t) =ᶠ[𝓝 x] fun y ↦ r⁻¹ • fderiv ℝ (u (r ^ 2 * t)) (r • y) := by
    filter_upwards [S_clm.continuous.continuousAt.eventually
      (hu_x2.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞))] with y hy
    have hd : HasFDerivAt (u_r t)
        ((r ^ 2)⁻¹ • ((fderiv ℝ (u (r ^ 2 * t)) (r • y)).comp S_clm)) y :=
      (((hy.differentiableAt (by decide)).hasFDerivAt.comp y S_clm.hasFDerivAt).const_mul (r ^ 2)⁻¹)
    rw [hd.fderiv]; ext v
    simp only [S_clm, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]; field_simp [hr_ne]
  have hhess : Hes[u_r,t,x] = Hes[u,r ^ 2 * t,r • x] := by
    have hfd2 := (hu_x2.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd2 := (hfd2.hasFDerivAt.comp x S_clm.hasFDerivAt).const_smul r⁻¹
    ext i j; rw [TauCeti.PDE.spatialHessianMatrix_apply, TauCeti.PDE.spatialHessianMatrix_apply,
      (hd2.congr_of_eventuallyEq hf1_ev).fderiv]
    simp only [S_clm, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]; field_simp [hr_ne]
  have hmul_d : HasDerivAt (fun s : ℝ ↦ r ^ 2 * s) (r ^ 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (r ^ 2)
  exact ⟨hur_cd, by simp only [gradient, hf1_ev.self_of_nhds, map_smul], hhess,
    ((hu_t.hasDerivAt.comp t hmul_d).const_mul (r ^ 2)⁻¹).deriv.trans (by field_simp [hr2_ne])⟩

/-- **Forward-in-time interior Hessian bound from small gradient**: for smooth solutions of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $[0, \frac{1}{n}] \times B_1(0)$ with
positive-semidefinite spatial Hessian and $\lVert \nabla u \rVert^2 < \gamma$ where
$\alpha > \frac{3n}{2}$ and $\alpha \gamma < 1$, both $b(\frac{1}{n}, 0)^{2n}$ and
$1 + \lambda_i(\frac{1}{n}, 0)^2$ are bounded by
$e^{2nK}(\frac{2\alpha}{2\alpha - 3n})^n / (e^{K(1 - \alpha\gamma)} - 1)^{2n}$. -/
theorem lagrangian_hessian_bound_of_gradient {n : ℕ} (hn : 0 < n) {Θ₀ α γ K : ℝ}
    (hα : (3 * (n : ℝ)) / 2 < α) (hγ : 0 < γ) (hαγ : α * γ < 1) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, deriv (fun s ↦ u s x) t =
      lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu_grad : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, ‖gradient (u t) x‖ ^ 2 < γ) :
    let B := Real.exp (2 * (n : ℝ) * K) * (2 * α / (2 * α - 3 * (n : ℝ))) ^ n /
      (Real.exp (K * (1 - α * γ)) - 1) ^ (2 * n)
    lagrangianPotentialVolumeRoot u (1 / (n : ℝ)) 0 ^ (2 * n) ≤ B ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian) (i : Fin n),
        1 + (hH.eigenvalues i) ^ 2 ≤ B ∧ (hH.eigenvalues i) ^ 2 ≤ B) ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian),
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH.eigenvalues) ^ 2 ≤ B) := by
  intro B; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hαγ_pos : 0 < α * γ := mul_pos (by linarith) hγ
  have hsqrt_lt_one : Real.sqrt (α * γ) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa only [one_pow] using hαγ
  let T : ℝ := 1 / (n : ℝ); have hT_pos : 0 < T := one_div_pos.mpr hn_pos
  have hb_bound : lagrangianPotentialVolumeRoot u T 0 ^ (2 * n) ≤ B := by
    have hlhs_tend : Tendsto (fun r : ℝ ↦ lagrangianPotentialVolumeRoot u (r ^ 2 * T) 0 ^ (2 * n))
        (𝓝[<] 1) (𝓝 (lagrangianPotentialVolumeRoot u T 0 ^ (2 * n))) := by
      have hb_ca := (contDiffAt_lagrangianPotentialVolumeRoot
        (hu_sm T ⟨hT_pos.le, le_rfl⟩ 0 (Metric.mem_ball_self zero_lt_one))).continuousAt
      have harg : Continuous (fun r : ℝ ↦ (r ^ 2 * T, (0 : Euc[n]))) :=
        ((continuous_id.pow 2).mul continuous_const).prodMk continuous_const
      exact ((hb_ca.tendsto.comp (by simpa using harg.tendsto 1)).pow (2 * n)).mono_left
        nhdsWithin_le_nhds
    let rhs_fn : ℝ → ℝ := fun r ↦ Real.exp (2 * (n : ℝ) * K) *
      (2 * α / (2 * α - 3 * (n : ℝ))) ^ n / (Real.exp (K * (1 - α * (γ / r ^ 2))) - 1) ^ (2 * n)
    have hrhs_tend : Tendsto rhs_fn (𝓝[<] 1) (𝓝 B) := by
      have hexp_ne : (Real.exp (K * (1 - α * (γ / (1 : ℝ) ^ 2))) - 1) ^ (2 * n) ≠ 0 := by
        rw [one_pow, div_one]; exact pow_ne_zero (2 * n)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hK (by linarith)))).ne'
      have hinner_ca : ContinuousAt (fun r : ℝ ↦ K * (1 - α * (γ / r ^ 2))) 1 :=
        continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul
          (continuousAt_const.div ((continuousAt_id (x := (1 : ℝ))).pow 2) (by norm_num))))
      exact (show rhs_fn 1 = B by simp [rhs_fn, B]) ▸ (continuousAt_const.div
        (((Real.continuous_exp.continuousAt.comp hinner_ca).sub continuousAt_const).pow (2 * n))
        hexp_ne).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [Ioo_mem_nhdsLT hsqrt_lt_one] with r hr
    have hsqrt_pos := Real.sqrt_pos.mpr hαγ_pos; have hr_pos := hsqrt_pos.trans hr.1
    have hr2_gt : α * γ < r ^ 2 := by
      simpa only [Real.sq_sqrt hαγ_pos.le] using
        pow_lt_pow_left₀ hr.1 hsqrt_pos.le (by decide : 2 ≠ 0)
    have hr2_lt_one : r ^ 2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hr.2 hr_pos.le (by decide : 2 ≠ 0)
    let u_r : ℝ → Euc[n] → ℝ := fun s y ↦ (r ^ 2)⁻¹ * u (r ^ 2 * s) (r • y)
    have hmem_Pt : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Metric.closedBall (0 : Euc[n]) 1,
        r ^ 2 * s ∈ Set.Icc 0 T ∧ r • y ∈ Metric.ball 0 1 := fun s hs y hy ↦
      ⟨⟨mul_nonneg (sq_nonneg r) hs.1, (mul_le_mul_of_nonneg_right hr2_lt_one.le hs.1).trans
          (by simpa only [one_mul] using hs.2)⟩,
        by rw [mem_closedBall_zero_iff] at hy
           rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]
           linarith [mul_le_mul_of_nonneg_left hy hr_pos.le, hr.2]⟩
    have hur := fun s hs y hy ↦ parRescale_gradient_hessian_deriv hr_pos
      (hu_sm (r ^ 2 * s) (hmem_Pt s hs y hy).1 (r • y) (hmem_Pt s hs y hy).2)
    have hαγr : α * (γ / r ^ 2) < 1 := by rwa [← mul_div_assoc, div_lt_one (pow_pos hr_pos 2)]
    have hclosed := lagrangian_volumeRoot_bound_of_gradient_closedBall hn hα hαγr hK (u := u_r)
      (fun s hs y hy ↦ (hur s hs y hy).1)
      (fun s hs y hy ↦ (hur s hs y hy).2.2.1 ▸
        hu_psd _ (hmem_Pt s hs y hy).1 _ (hmem_Pt s hs y hy).2)
      (fun s hs y hy ↦ by
        have hy_cb := Metric.ball_subset_closedBall hy
        have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2⟩
        rw [(hur s hs_Icc y hy_cb).2.2.2, (hur s hs_Icc y hy_cb).2.2.1]
        exact hu_pde (r ^ 2 * s) ⟨mul_pos (pow_pos hr_pos 2) hs.1,
          (mul_lt_mul_of_pos_right hr2_lt_one hs.1).trans_le (by simpa using hs.2)⟩
          (r • y) (hmem_Pt s hs_Icc y hy_cb).2)
      (fun s hs y hy ↦ by
        rw [(hur s hs y hy).2.1, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le, mul_pow,
          inv_pow, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (hu_grad _ (hmem_Pt s hs y hy).1 _ (hmem_Pt s hs y hy).2).le (by positivity))
    have hb_eq :
        lagrangianPotentialVolumeRoot u_r T 0 = lagrangianPotentialVolumeRoot u (r ^ 2 * T) 0 := by
      rw [lagrangianPotentialVolumeRoot_def, lagrangianPotentialVolumeRoot_def,
        (hur T ⟨hT_pos.le, le_rfl⟩ 0 (Metric.mem_closedBall_self zero_le_one)).2.2.1, smul_zero]
    rwa [← hb_eq]
  have heig : ∀ (hH : Hes[u,T,0].IsHermitian) (i : Fin n),
      1 + (hH.eigenvalues i) ^ 2 ≤ B ∧ (hH.eigenvalues i) ^ 2 ≤ B := fun hH i ↦ by
    have h1 : 1 + (hH.eigenvalues i) ^ 2 ≤ B :=
      (one_add_eigenvalue_sq_le_lagrangianVolumeRoot_pow hH i).trans
        (by rw [Fintype.card_fin, ← lagrangianPotentialVolumeRoot_def]; exact hb_bound)
    exact ⟨h1, by linarith⟩
  refine ⟨hb_bound, heig, fun hH ↦ ?_⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH.eigenvalues
  rw [hi]; exact (heig hH i).2
/-- Zero-phase specialization of `lagrangian_hessian_bound_of_gradient`. -/
theorem lagrangian_hessian_bound_of_gradient_zero_phase {n : ℕ} (hn : 0 < n) {α γ K : ℝ}
    (hα : (3 * (n : ℝ)) / 2 < α) (hγ : 0 < γ) (hαγ : α * γ < 1) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      deriv (fun s ↦ u s x) t = lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x))
    (hu_grad : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, ‖gradient (u t) x‖ ^ 2 < γ) :
    let B := Real.exp (2 * (n : ℝ) * K) * (2 * α / (2 * α - 3 * (n : ℝ))) ^ n /
      (Real.exp (K * (1 - α * γ)) - 1) ^ (2 * n)
    lagrangianPotentialVolumeRoot u (1 / (n : ℝ)) 0 ^ (2 * n) ≤ B ∧
      (∀ (hH₀ : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian) (j : Fin n),
        1 + (hH₀.eigenvalues j) ^ 2 ≤ B ∧ (hH₀.eigenvalues j) ^ 2 ≤ B) ∧
      (∀ (hH₀ : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian),
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hH₀.eigenvalues) ^ 2 ≤ B) :=
  lagrangian_hessian_bound_of_gradient (Θ₀ := 0) hn hα hγ hαγ hK hu_sm hu_psd
    (fun t ht x hx ↦ by rw [hu_pde t ht x hx, sub_zero]) hu_grad
/-- **Interior Hessian bound from small gradient for spatially convex solutions**: smooth solutions
of $\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $[0, \frac{1}{n}] \times B_1(0)$ that are convex
on $B_1(0)$ at each $t \in [0, \frac{1}{n}]$ and satisfy $\lVert \nabla u \rVert^2 < \gamma$. -/
theorem lagrangian_hessian_bound_of_gradient_of_convexOn {n : ℕ} (hn : 0 < n) {Θ₀ α γ K : ℝ}
    (hα : (3 * (n : ℝ)) / 2 < α) (hγ : 0 < γ) (hαγ : α * γ < 1) (hK : 0 < K)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_conv : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ConvexOn ℝ (Metric.ball 0 1) (u t))
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, deriv (fun s ↦ u s x) t =
      lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu_grad : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1, ‖gradient (u t) x‖ ^ 2 < γ) :
    let B := Real.exp (2 * (n : ℝ) * K) * (2 * α / (2 * α - 3 * (n : ℝ))) ^ n /
      (Real.exp (K * (1 - α * γ)) - 1) ^ (2 * n)
    lagrangianPotentialVolumeRoot u (1 / (n : ℝ)) 0 ^ (2 * n) ≤ B ∧
      (∀ (hHc : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian) (k : Fin n),
        1 + (hHc.eigenvalues k) ^ 2 ≤ B ∧ (hHc.eigenvalues k) ^ 2 ≤ B) ∧
      (∀ (hHc : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian),
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hHc.eigenvalues) ^ 2 ≤ B) :=
  lagrangian_hessian_bound_of_gradient hn hα hγ hαγ hK hu_sm
    (fun t ht x hx ↦ spatialHessianMatrix_posSemidef_of_convexOn (hu_conv t ht)
      (Metric.isOpen_ball.mem_nhds hx) (slice_reg (hu_sm t ht x hx)).2) hu_pde hu_grad
end HessianFromGradient

/-! ### Explicit dimensional constant and interior Hessian bound from oscillation -/
section HessianFromOscillation
/-- Explicit dimensional Hessian bound constant $C(n) = (4 e / (e^{3/125} - 1))^n$. -/
def lagrangianHessianBoundConst (n : ℕ) : ℝ := (Real.exp 1 * 4 / (Real.exp (3 / 125) - 1)) ^ n
/-- Definitional unfolding of `lagrangianHessianBoundConst`. -/
theorem lagrangianHessianBoundConst_def (n : ℕ) :
    lagrangianHessianBoundConst n = (Real.exp 1 * 4 / (Real.exp (3 / 125) - 1)) ^ n := by
  rw [lagrangianHessianBoundConst]
/-- At $n = 0$, `lagrangianHessianBoundConst 0 = 1`. -/
@[simp, grind =] theorem lagrangianHessianBoundConst_zero : lagrangianHessianBoundConst 0 = 1 := by
  simp [lagrangianHessianBoundConst_def]
/-- `lagrangianHessianBoundConst n` is strictly positive for all $n$. -/
theorem lagrangianHessianBoundConst_pos (n : ℕ) : 0 < lagrangianHessianBoundConst n := by
  rw [lagrangianHessianBoundConst_def]
  exact pow_pos (div_pos (mul_pos (Real.exp_pos 1) (by norm_num))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))) n

private lemma arctan_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let g : ℝ → ℝ := fun y ↦ y - y ^ 3 / 3 + y ^ 5 / 5 - Real.arctan y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (y ^ 6 / (1 + y ^ 2)) y := fun y ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 3 / 3 + z ^ 5 / 5) (1 - y ^ 2 + y ^ 4) y :=
      ((hasDerivAt_id y).sub (((hasDerivAt_pow 3 y).div_const 3).congr_deriv (by ring))).add
        (((hasDerivAt_pow 5 y).div_const 5).congr_deriv (by ring))
    refine (hd1.sub (Real.hasDerivAt_arctan y)).congr_deriv ?_
    have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  have h0 : g 0 ≤ g x := monotone_of_deriv_nonneg
    (fun y ↦ (hg_deriv y).differentiableAt) (fun y ↦ by rw [(hg_deriv y).deriv]; positivity) hx
  simp only [g, Real.arctan_zero] at h0; linarith
private lemma oscillation_gradient_sq_lt {n : ℕ} (hn : 0 < n) :
    (1 / (9 * (n : ℝ))) * (2 + Real.arctan (Real.pi / (9 * (n : ℝ)))) ^ 2 <
      (61 / 100 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hx_lt : Real.pi / (9 * (n : ℝ)) < 7 / 20 := by
    linarith [div_le_div_of_nonneg_left Real.pi_pos.le (by positivity : (0 : ℝ) < 9)
      (by linarith : (9 : ℝ) ≤ 9 * (n : ℝ)), Real.pi_lt_d2]
  have harc_le : Real.arctan (Real.pi / (9 * (n : ℝ))) < 337 / 1000 := by
    linarith [Real.arctan_mono hx_lt.le, arctan_le_taylor5 (x := (7 / 20 : ℝ)) (by norm_num),
      show (7 / 20 : ℝ) - (7 / 20) ^ 3 / 3 + (7 / 20) ^ 5 / 5 < 337 / 1000 by norm_num]
  have harc_nn : 0 ≤ Real.arctan (Real.pi / (9 * (n : ℝ))) := by
    rw [← Real.arctan_zero]; exact Real.arctan_mono (by positivity)
  have hsq_lt : (2 + Real.arctan (Real.pi / (9 * (n : ℝ)))) ^ 2 < 549 / 100 :=
    (pow_lt_pow_left₀ (by linarith : 2 + Real.arctan (Real.pi / (9 * (n : ℝ))) < 2 + 337 / 1000)
      (by linarith) (by decide : 2 ≠ 0)).trans (by norm_num)
  exact (mul_lt_mul_of_pos_left hsq_lt (one_div_pos.mpr (by positivity))).trans_eq
    (by field_simp [hn_pos.ne']; ring)
private lemma oscillation_implies_grad_sq_lt {n : ℕ} (hn : 0 < n) (Θ₀ : ℝ) {u : ℝ → Euc[n] → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
        ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), Hes[u,t,x].PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
      deriv (fun s ↦ u s x) t = lagrangianHessianAngle Hes[u,t,x] - Θ₀)
    (hu0_bd : ∀ y ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), -1 ≤ u 0 y ∧ u 0 y ≤ 1) :
    ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)), ∀ x ∈ Metric.ball 0 1,
      ‖gradient (u t) x‖ ^ 2 < (61 / 100 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; let R : ℝ := 3 * Real.sqrt (n : ℝ)
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)
  have hR_sq : R ^ 2 = 9 * (n : ℝ) := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
  obtain ⟨_, hgrad_bd⟩ :=
    lagrangian_gradient_bound_of_oscillation_ball hn hR_pos Θ₀ hu_sm hu_psd hu_pde hu0_bd
  intro t ht x hx
  have hg_sq := pow_le_pow_left₀ (norm_nonneg _)
    (hgrad_bd t ht x (Metric.ball_subset_closedBall hx)) 2
  have hrhs_eq : ((1 / R) * ((1 - -1) + Real.arctan (Real.pi / R ^ 2))) ^ 2 =
      (1 / (9 * (n : ℝ))) * (2 + Real.arctan (Real.pi / (9 * (n : ℝ)))) ^ 2 := by
    rw [mul_pow, _root_.one_div_pow, hR_sq, show (1 : ℝ) - -1 = 2 by norm_num]
  exact (hg_sq.trans_eq hrhs_eq).trans_lt (oscillation_gradient_sq_lt hn)
private lemma loewner_and_entry_le_of_posSemidef_eigenvalues_le {n : ℕ} {S : Mat[n]} {C : ℝ}
    (hpsd : S.PosSemidef) (heig : ∀ i : Fin n, hpsd.isHermitian.eigenvalues i ≤ C) :
    S ≤ C • (1 : Mat[n]) ∧ ∀ i j : Fin n, |S i j| ≤ C := by
  let hH := hpsd.isHermitian; let U : Mat[n] := hH.eigenvectorUnitary
  obtain ⟨hUU, _, hS_spec⟩ := real_spectral_eq hH
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH
  have hdiff_psd : (C • (1 : Mat[n]) - S).PosSemidef := by
    have hC1 : C • (1 : Mat[n]) = Matrix.diagonal (fun _ ↦ C) := by
      ext a b; by_cases h : a = b <;> simp [h]
    have hdiff_eq : C • (1 : Mat[n]) - S =
        U * Matrix.diagonal (fun k ↦ C - hH.eigenvalues k) * Uᵀ :=
      calc C • (1 : Mat[n]) - S
          = U * (C • (1 : Mat[n])) * Uᵀ - U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hS_spec]
        _ = U * Matrix.diagonal (fun k ↦ C - hH.eigenvalues k) * Uᵀ := by
            rw [hC1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [hdiff_eq]
    exact (Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr (heig k)).mul_mul_conjTranspose_same U
  have hsingle : ∀ (M : Mat[n]) (a b : Fin n),
      Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b (1 : ℝ)) = M a b := fun M a b ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  refine ⟨Matrix.le_iff.mpr hdiff_psd, fun i j ↦ ?_⟩
  have hdiag_le : ∀ k : Fin n, S k k ≤ C := fun k ↦ by
    have hk := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single k 1)
    rw [star_trivial, hsingle] at hk
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hk
    linarith
  have hpm_sub := hpsd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hpm_add := hpsd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_add, dotProduct_sub, sub_dotProduct,
    dotProduct_add, add_dotProduct, hsingle] at hpm_sub hpm_add
  rw [hS_symm.apply i j] at hpm_sub hpm_add
  exact abs_le.mpr ⟨by linarith [hdiag_le i, hdiag_le j], by linarith [hdiag_le i, hdiag_le j]⟩
private lemma hessianBoundConst_sq_eq {n : ℕ} (hn : 0 < n) :
    let α : ℝ := (8 / 5 : ℝ) * (n : ℝ); let γ : ℝ := (61 / 100 : ℝ) / (n : ℝ)
    Real.exp (2 * (n : ℝ) * 1) * (2 * α / (2 * α - 3 * (n : ℝ))) ^ n /
      (Real.exp (1 * (1 - α * γ)) - 1) ^ (2 * n) = (lagrangianHessianBoundConst n) ^ 2 := by
  intro α γ; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h2α : 2 * α / (2 * α - 3 * (n : ℝ)) = 16 := by dsimp only [α]; field_simp [hn_ne]; ring
  have hαγ : α * γ = 122 / 125 := by dsimp only [α, γ]; field_simp [hn_ne]; ring
  have hexp2n : Real.exp (2 * (n : ℝ) * 1) = (Real.exp 1) ^ (2 * n) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h16 : (16 : ℝ) ^ n = (4 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [h2α, hexp2n, h16, hαγ, show (1 : ℝ) * (1 - 122 / 125) = 3 / 125 by norm_num,
    lagrangianHessianBoundConst_def, ← mul_pow, ← div_pow, pow_mul']

/-- **Forward-in-time interior Hessian bound from initial oscillation**: for smooth solutions of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $[0, \frac{1}{n}] \times B_{6\sqrt{n}+1}(0)$ with
positive-semidefinite spatial Hessian and $-1 \le u(0, \cdot) \le 1$, the spatial Hessian at
$(\frac{1}{n}, 0)$ satisfies $0 \le D^2_x u(\frac{1}{n}, 0) \le C(n) I_n$ and
$|D^2_x u(\frac{1}{n}, 0)_{ij}| \le C(n)$ with $C(n) = `lagrangianHessianBoundConst` n$. -/
theorem lagrangian_hessian_bound_of_oscillation {n : ℕ} (hn : 0 < n) (Θ₀ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
        ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_psd : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
        (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu0_bd : ∀ y ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), -1 ≤ u 0 y ∧ u 0 y ≤ 1) :
    (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).PosSemidef ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian) (i : Fin n),
        hH.eigenvalues i ≤ lagrangianHessianBoundConst n) ∧
      TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0 ≤
        lagrangianHessianBoundConst n • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i j : Fin n, |TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0 i j| ≤
        lagrangianHessianBoundConst n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_pos : 0 < 3 * Real.sqrt (n : ℝ) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)
  have hball_sub : Metric.ball (0 : Euc[n]) 1 ⊆ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1) :=
    Metric.ball_subset_ball (by linarith)
  let α : ℝ := (8 / 5 : ℝ) * (n : ℝ); let γ : ℝ := (61 / 100 : ℝ) / (n : ℝ)
  have hα : (3 * (n : ℝ)) / 2 < α := by dsimp only [α]; linarith
  have hαγ : α * γ < 1 := by
    have heq : α * γ = 122 / 125 := by dsimp only [α, γ]; field_simp [hn_pos.ne']; ring
    rw [heq]; norm_num
  obtain ⟨_, heig_sq, _⟩ := lagrangian_hessian_bound_of_gradient hn hα
    (div_pos (by norm_num) hn_pos) hαγ zero_lt_one (fun t ht x hx ↦ hu_sm t ht x (hball_sub hx))
    (fun t ht x hx ↦ hu_psd t ht x (hball_sub hx)) (fun t ht x hx ↦ hu_pde t ht x (hball_sub hx))
    (oscillation_implies_grad_sq_lt hn Θ₀ hu_sm hu_psd hu_pde hu0_bd)
  have hpsd_top :=
    hu_psd (1 / (n : ℝ)) ⟨by positivity, le_rfl⟩ 0 (Metric.mem_ball_self (by positivity))
  have heig_le : ∀ (hH : Hes[u,1 / (n : ℝ),0].IsHermitian) (i : Fin n),
      hH.eigenvalues i ≤ lagrangianHessianBoundConst n := fun hH i ↦
    (abs_le_of_sq_le_sq' ((heig_sq hH i).2.trans_eq (hessianBoundConst_sq_eq hn))
      (lagrangianHessianBoundConst_pos n).le).2
  obtain ⟨hloew, hentry⟩ :=
    loewner_and_entry_le_of_posSemidef_eigenvalues_le hpsd_top (heig_le hpsd_top.isHermitian)
  exact ⟨hpsd_top, heig_le, hloew, hentry⟩
/-- **Forward-in-time interior Hessian bound for spatially convex solutions**: smooth spatially
convex solutions on $[0, \frac{1}{n}] \times B_{6\sqrt{n}+1}(0)$ with $-1 \le u(0, \cdot) \le 1$. -/
theorem lagrangian_hessian_bound_of_oscillation_of_convexOn {n : ℕ} (hn : 0 < n) (Θ₀ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1),
        ContDiffAt ℝ ∞ (Function.uncurry u) (t, x))
    (hu_conv : ∀ t ∈ Set.Icc 0 (1 / (n : ℝ)),
      ConvexOn ℝ (Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1)) (u t))
    (hu_pde : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)),
      ∀ x ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hu0_bd : ∀ y ∈ Metric.ball 0 (2 * (3 * Real.sqrt (n : ℝ)) + 1), -1 ≤ u 0 y ∧ u 0 y ≤ 1) :
    (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).PosSemidef ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0).IsHermitian) (i : Fin n),
        hH.eigenvalues i ≤ lagrangianHessianBoundConst n) ∧
      TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0 ≤
        lagrangianHessianBoundConst n • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i j : Fin n, |TauCeti.PDE.spatialHessianMatrix u (1 / (n : ℝ)) 0 i j| ≤
        lagrangianHessianBoundConst n) :=
  lagrangian_hessian_bound_of_oscillation hn Θ₀ hu_sm
    (fun t ht x hx ↦ spatialHessianMatrix_posSemidef_of_convexOn (hu_conv t ht)
      (Metric.isOpen_ball.mem_nhds hx) (slice_reg (hu_sm t ht x hx)).2) hu_pde hu0_bd
end HessianFromOscillation

/-! ### Active non-vacuity witness on `Fin 2` -/
section Fin2Witness
/-- **Active non-vacuity witness on `Fin 2`**: the smooth strictly positive-definite anisotropic
quadratic potential with $A = \mathrm{diag}(\frac{1}{50}, \frac{1}{25})$ and
$b_0 = \frac{1}{50} e_0$ on $\mathbb{R} \times \mathbb{R}^2$ actively satisfies all hypotheses of
both `lagrangian_hessian_bound_of_gradient_of_convexOn` and
`lagrangian_hessian_bound_of_oscillation_of_convexOn` with strictly positive-definite Hessian at
$(\frac{1}{2}, 0)$. -/
theorem lagrangian_hessian_bound_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 50, 1 / 25]
    let b₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 50)
    let u := lagrangianQuadraticPotential A b₀ (-9 / 10) 0
    (TauCeti.PDE.spatialHessianMatrix u (1 / (2 : ℝ)) 0).PosDef ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * (3 * Real.sqrt 2) + 1),
        -1 ≤ u 0 y ∧ u 0 y ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖gradient (u t) x‖ ^ 2 < 61 / 200) ∧
      lagrangianPotentialVolumeRoot u (1 / (2 : ℝ)) 0 ^ 4 ≤ (lagrangianHessianBoundConst 2) ^ 2 ∧
      TauCeti.PDE.spatialHessianMatrix u (1 / (2 : ℝ)) 0 ≤
        lagrangianHessianBoundConst 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ i j : Fin 2, |TauCeti.PDE.spatialHessianMatrix u (1 / (2 : ℝ)) 0 i j| ≤
        lagrangianHessianBoundConst 2) := by
  intro A b₀ u
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal ![1 / 50, 1 / 25]
  have hA_pd : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsm : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_lagrangianQuadraticPotential A b₀ (-9 / 10) 0
  have hhess : ∀ t x, Hes[u,t,x] = A :=
    fun t x ↦ spatialHessianMatrix_lagrangianQuadraticPotential hA_symm b₀ (-9 / 10) 0 t x
  have hpde : ∀ t x, deriv (fun s ↦ u s x) t = lagrangianHessianAngle Hes[u,t,x] - 0 :=
    fun t x ↦ by rw [deriv_time_lagrangianQuadraticPotential, hhess]
  have hconv_ball : ∀ r t : ℝ, ConvexOn ℝ (Metric.ball 0 r) (u t) := fun r t ↦ by
    have hcont : ContinuousOn (u t) (Metric.closedBall 0 r) :=
      (hsm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine (convexOn_closedBall_of_hessianMatrix_posSemidef hcont fun y _ ↦
      ⟨(slice_reg hsm.contDiffAt).2, ?_⟩).subset Metric.ball_subset_closedBall (convex_ball 0 r)
    change
      (TauCeti.PDE.hessianMatrix (lagrangianQuadraticPotential A b₀ (-9 / 10) 0 t) y).PosSemidef
    rw [hessianMatrix_lagrangianQuadraticPotential hA_symm]; exact hA_pd.posSemidef
  have hu0_bd : ∀ y ∈ Metric.ball (0 : Euc[2]) (2 * (3 * Real.sqrt (2 : ℝ)) + 1),
      -1 ≤ u 0 y ∧ u 0 y ≤ 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy
    have hsqrt2 : Real.sqrt 2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_lt : (y 0) ^ 2 + (y 1) ^ 2 < (19 / 2) ^ 2 := by
      simpa only [norm_sq_eq_sum_coord_sq, Fin.sum_univ_two] using
        pow_lt_pow_left₀ (by linarith : ‖y‖ < 19 / 2) (norm_nonneg y) (by decide : 2 ≠ 0)
    have hu0_eq : u 0 y =
        -9 / 10 + (1 / 50) * y 0 + (1 / 100) * (y 0) ^ 2 + (1 / 50) * (y 1) ^ 2 := by
      dsimp only [u]; rw [lagrangianQuadraticPotential_apply]
      simp only [b₀, A, Fin.sum_univ_two, EuclideanSpace.inner_single_left, starRingEnd_apply,
        star_trivial, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        add_zero]; norm_num; ring
    rw [hu0_eq]; exact ⟨by nlinarith [sq_nonneg (y 0 + 1), sq_nonneg (y 1)],
      by nlinarith [sq_nonneg (y 0 - 1)]⟩
  have hgrad_raw := oscillation_implies_grad_sq_lt (n := 2) (by decide) 0 (u := u)
    (fun _ _ _ _ ↦ hsm.contDiffAt) (fun t _ x _ ↦ hhess t x ▸ hA_pd.posSemidef)
    (fun t _ x _ ↦ hpde t x) (by simpa only [Nat.cast_ofNat] using hu0_bd)
  have hgrad_bd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ x ∈ Metric.ball (0 : Euc[2]) 1,
      ‖gradient (u t) x‖ ^ 2 < 61 / 200 := fun t ht x hx ↦ by
    simpa only [Nat.cast_ofNat, show (61 / 100 : ℝ) / 2 = 61 / 200 by norm_num] using
      hgrad_raw t (by simpa only [Nat.cast_ofNat] using ht) x hx
  have hprop41 := lagrangian_hessian_bound_of_gradient_of_convexOn (n := 2) (by decide)
    (Θ₀ := 0) (α := (8 / 5 : ℝ) * ((2 : ℕ) : ℝ)) (γ := (61 / 100 : ℝ) / ((2 : ℕ) : ℝ)) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) zero_lt_one (u := u) (fun _ _ _ _ ↦ hsm.contDiffAt)
    (fun t _ ↦ hconv_ball 1 t) (fun t _ x _ ↦ hpde t x)
    (by simpa only [Nat.cast_ofNat, show (61 / 100 : ℝ) / 2 = 61 / 200 by norm_num] using hgrad_bd)
  have hprop42 := lagrangian_hessian_bound_of_oscillation_of_convexOn (n := 2) (by decide) 0
    (u := u) (fun _ _ _ _ ↦ hsm.contDiffAt) (fun t _ ↦ hconv_ball _ t) (fun t _ x _ ↦ hpde t x)
    (by simpa only [Nat.cast_ofNat] using hu0_bd)
  refine ⟨by rw [hhess]; exact hA_pd, hu0_bd, hgrad_bd, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      hprop41.1.trans_eq (hessianBoundConst_sq_eq (n := 2) (by decide))
  · simpa only [Nat.cast_ofNat] using hprop42.2.2.1
  · simpa only [Nat.cast_ofNat] using hprop42.2.2.2
end Fin2Witness

end Papers.arxiv_2407_12733
end
