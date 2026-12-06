module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LimitedMemoryBFGS
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2409_16971.Preliminaries

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Instances.Matrix

/-!
# Generalized Variance-Reduced Proximal Quasi-Newton Convergence (arXiv:2409.16971)

Section 4.3 from Song, Wang, Yuan, and Yue, *A Single-Loop
Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth Convex Optimization*
(`arXiv:2409.16971v3`, bundled source `arxiv.tex`), together with reusable finite-sum variance
and independent conditional-expectation lemmas.

## Main declarations

* `Papers.arxiv_2409_16971.HasVarianceReducedGrad`, `vrLyapunov`, `vrLyapunov_nonneg`,
  `apply_isMinOn_ne_top`, `compositeObj_toReal_sub_nonneg`.
* `Papers.arxiv_2409_16971.scaledProx_fixedPoint_of_isMinOn`,
  `continuousOn_scaledProx_uncurry`, `stronglyMeasurable_scaledProx_gradStep`,
  `integral_inner_sub_grad_eq_zero`.
* `Papers.arxiv_2409_16971.integral_vrLyapunov_step_le`, `periodic_lyapunov_contraction`,
  `stepsize_le_div_of_vr_condition`, `vr_linear_convergence`, `vr_linear_convergence_identity`.
* `Papers.arxiv_2409_16971.not_thm2_without_stepsize_bound`, `not_thm2_with_phi0_rhs`.
* `Papers.arxiv_2409_16971.avg_norm_sub_avg_sq`, `avg_norm_sub_avg_sq_le`,
  `condExp_indep_uniform`, `condExp_indep_bernoulli`.

## Source correspondence (`arxiv.tex`)

* Section 4.3, Eq. (4.27), Assumption 4.8: `HasVarianceReducedGrad`, `vrLyapunov`.
* Theorem 4.10 (repaired) and Remark 4.11 (`m₁ = m₂ = 1`):
  `integral_vrLyapunov_step_le`, `periodic_lyapunov_contraction`, `vr_linear_convergence`,
  `vr_linear_convergence_identity`.
* Counterexamples for Theorem 4.10:
  `not_thm2_without_stepsize_bound`, `not_thm2_with_phi0_rhs`.

## Formalization notes

In `arxiv.tex` (`arXiv:2409.16971v3`), the statement of Theorem 4.10 omits the
step-size upper bound `η ≤ m₁ / L` invoked in its proof. `not_thm2_without_stepsize_bound`
exhibits an explicit strongly convex quadratic on `ℝ²` satisfying every stated hypothesis
(including the compact L-BFGS update at `k = r = 6`) for which the claimed bound fails
(`3645 / 1024 < 4251528`).
`vr_linear_convergence` establishes the repaired theorem with `η ≤ m₁ / L` and `∫ V₀`, and
`stepsize_le_div_of_vr_condition` notes that `η ≤ m₁ / L` is automatic when `L ≤ a`. Note that
`arxiv.tex` already prints `V₀` on the right-hand side of Theorem 4.10; `not_thm2_with_phi0_rhs`
documents why `V₀` (rather than `φ₀`, as appeared in an earlier manuscript draft) is required even
when `η ≤ m₁ / L` holds (`0 < 1 / 8`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. Variance-Reduced Stochastic Gradient Assumption and Lyapunov Functional -/

section VarianceReductionDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι]

/-- General variance-reduced stochastic gradient assumption on a filtration `ℱ`: nonnegative
constants `a, b, c ≥ 0`, contraction rate `γ ∈ (0, 1]`, nonnegative adapted sequence `ξ`,
integrability, unbiasedness `μP[v k | ℱ k] =ᵐ grad_f (x k)`, conditional variance bound
`μP[‖v k - grad_f (x k)‖² | ℱ k] ≤ᵐ a (F(x k) - F*) + b ξ k`, and `ξ`-contraction
`μP[ξ (k + 1) | ℱ k] ≤ᵐ (1 - γ) ξ k + c (F(x k) - F*)`. -/
@[expose]
def HasVarianceReducedGrad (μP : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : EuclideanSpace ℝ ι → ℝ)
    (grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → EReal)
    (xStar : EuclideanSpace ℝ ι) (x v : ℕ → Ω → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → ℝ)
    (a b c γ : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < γ ∧ γ ≤ 1 ∧ (∀ k ω, 0 ≤ ξ k ω) ∧
    (∀ k, StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (ξ k)) ∧
    (∀ k, Integrable (v k) μP ∧ Integrable (fun ω ↦ grad_f (x k ω)) μP ∧
      Integrable (fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2) μP ∧ Integrable (ξ k) μP ∧
      Integrable (fun ω ↦ (compositeObj f h (x k ω)).toReal) μP) ∧
    (∀ k, μP[v k | ℱ k] =ᵐ[μP] fun ω ↦ grad_f (x k ω)) ∧
    (∀ k, μP[fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μP]
      fun ω ↦ a * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal) +
        b * ξ k ω) ∧
    (∀ k, μP[ξ (k + 1) | ℱ k] ≤ᵐ[μP]
      fun ω ↦ (1 - γ) * ξ k ω +
        c * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal))

theorem hasVarianceReducedGrad_def (μP : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (f : EuclideanSpace ℝ ι → ℝ) (grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (xStar : EuclideanSpace ℝ ι)
    (x v : ℕ → Ω → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → ℝ) (a b c γ : ℝ) :
    HasVarianceReducedGrad μP ℱ f grad_f h xStar x v ξ a b c γ =
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < γ ∧ γ ≤ 1 ∧ (∀ k ω, 0 ≤ ξ k ω) ∧
        (∀ k, StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (ξ k)) ∧
        (∀ k, Integrable (v k) μP ∧ Integrable (fun ω ↦ grad_f (x k ω)) μP ∧
          Integrable (fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2) μP ∧ Integrable (ξ k) μP ∧
          Integrable (fun ω ↦ (compositeObj f h (x k ω)).toReal) μP) ∧
        (∀ k, μP[v k | ℱ k] =ᵐ[μP] fun ω ↦ grad_f (x k ω)) ∧
        (∀ k, μP[fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μP]
          fun ω ↦ a * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal) +
            b * ξ k ω) ∧
        (∀ k, μP[ξ (k + 1) | ℱ k] ≤ᵐ[μP]
          fun ω ↦ (1 - γ) * ξ k ω +
            c * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal))) := rfl

@[simp, grind =] theorem hasVarianceReducedGrad_iff {μP : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {f : EuclideanSpace ℝ ι → ℝ} {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    {x v : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ} {a b c γ : ℝ} :
    HasVarianceReducedGrad μP ℱ f grad_f h xStar x v ξ a b c γ ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < γ ∧ γ ≤ 1 ∧ (∀ k ω, 0 ≤ ξ k ω) ∧
        (∀ k, StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (ξ k)) ∧
        (∀ k, Integrable (v k) μP ∧ Integrable (fun ω ↦ grad_f (x k ω)) μP ∧
          Integrable (fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2) μP ∧ Integrable (ξ k) μP ∧
          Integrable (fun ω ↦ (compositeObj f h (x k ω)).toReal) μP) ∧
        (∀ k, μP[v k | ℱ k] =ᵐ[μP] fun ω ↦ grad_f (x k ω)) ∧
        (∀ k, μP[fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[μP]
          fun ω ↦ a * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal) +
            b * ξ k ω) ∧
        (∀ k, μP[ξ (k + 1) | ℱ k] ≤ᵐ[μP]
          fun ω ↦ (1 - γ) * ξ k ω +
            c * ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal)) := Iff.rfl

omit [Fintype ι] in
/-- Any global minimizer of `compositeObj f h` lies in the effective domain of a proper `h`. -/
theorem apply_isMinOn_ne_top {f : EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    (hh_prop : TauCeti.IsProper h) {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj f h) Set.univ xStar) : h xStar ≠ ⊤ := by
  intro htop; obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  have hle : (⊤ : EReal) ≤ compositeObj f h x₀ := by
    have h1 := hmin (mem_univ x₀); rwa [compositeObj_eq_top_iff.2 htop] at h1
  exact hx₀ (compositeObj_eq_top_iff.1 (top_le_iff.1 hle))

omit [Fintype ι] in
/-- Nonnegativity of `(compositeObj f h x).toReal - (compositeObj f h xStar).toReal` on the
effective domain of a proper `h` minimized at `xStar`. -/
theorem compositeObj_toReal_sub_nonneg {f : EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    {xStar x : EuclideanSpace ℝ ι} (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hx : h x ≠ ⊤) : 0 ≤ (compositeObj f h x).toReal - (compositeObj f h xStar).toReal :=
  sub_nonneg.2 (EReal.toReal_le_toReal (hmin (mem_univ x))
    (compositeObj_eq_bot_iff.not.2 (hh_prop.ne_bot xStar)) (compositeObj_eq_top_iff.not.2 hx))

variable [DecidableEq ι]

/-- Lyapunov functional `V(B, x, ξ) = ‖x - xStar‖_B² + A η² ξ + 2 η (F(x) - F(xStar))`. -/
@[expose]
def vrLyapunov (f : EuclideanSpace ℝ ι → ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (xStar : EuclideanSpace ℝ ι) (A η : ℝ) (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (ξ : ℝ) : ℝ :=
  Matrix.weightedNorm B (x - xStar) ^ 2 + A * η ^ 2 * ξ +
    2 * η * ((compositeObj f h x).toReal - (compositeObj f h xStar).toReal)

theorem vrLyapunov_def (f : EuclideanSpace ℝ ι → ℝ) (h : EuclideanSpace ℝ ι → EReal)
    (xStar : EuclideanSpace ℝ ι) (A η : ℝ) (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (ξ : ℝ) :
    vrLyapunov f h xStar A η B x ξ =
      Matrix.weightedNorm B (x - xStar) ^ 2 + A * η ^ 2 * ξ +
        2 * η * ((compositeObj f h x).toReal - (compositeObj f h xStar).toReal) := rfl

/-- Nonnegativity of `vrLyapunov` when `0 ≤ A`, `0 ≤ η`, `0 ≤ ξ`, and `x` lies in the effective
domain of a proper `h` minimized at `xStar`. -/
theorem vrLyapunov_nonneg {f : EuclideanSpace ℝ ι → ℝ} {h : EuclideanSpace ℝ ι → EReal}
    (hh_prop : TauCeti.IsProper h) {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj f h) Set.univ xStar) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η)
    (B : Matrix ι ι ℝ) {x : EuclideanSpace ℝ ι} (hx : h x ≠ ⊤) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ vrLyapunov f h xStar A η B x ξ := by
  rw [vrLyapunov_def]
  linarith [sq_nonneg (Matrix.weightedNorm B (x - xStar)),
    show (0 : ℝ) ≤ A * η ^ 2 * ξ by positivity,
    mul_nonneg (show (0 : ℝ) ≤ 2 * η by positivity)
      (compositeObj_toReal_sub_nonneg hh_prop hmin hx)]

end VarianceReductionDefs

/-! ### 2. Fixed-Point Property, Continuity, Measurability, and Cross-Term Orthogonality -/

section ProxContinuityAndOrthogonality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, B.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma weightedNorm_sq_ge_smul_of_loewner {m₁ : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) (v : EuclideanSpace ℝ ι) :
    m₁ * ‖v‖ ^ 2 ≤ Matrix.weightedNorm B v ^ 2 := by
  have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (Matrix.le_iff.1 hm₁B)).2 v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  rw [Matrix.weightedNorm_sq_of_posSemidef hB.posSemidef, inner_toEuclideanLin_eq_dotProduct,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [star_trivial] using hq

private lemma weightedNorm_sq_le_smul_of_loewner {m₂ : ℝ} {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ)) (v : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B v ^ 2 ≤ m₂ * ‖v‖ ^ 2 := by
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (Matrix.le_iff.1 hBm₂)).2 v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  rw [Matrix.weightedNorm_sq_of_posSemidef hB, inner_toEuclideanLin_eq_dotProduct,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simpa only [star_trivial] using hq

/-- Fixed-point characterization of `scaledProx` at a global minimizer `xStar` of `compositeObj f h`
for convex differentiable `f` with Fréchet gradient `grad_f`, positive definite `B`, and `0 < η`.
-/
theorem scaledProx_fixedPoint_of_isMinOn {f : EuclideanSpace ℝ ι → ℝ}
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : EuclideanSpace ℝ ι → EReal}
    {B : Matrix ι ι ℝ} {η : ℝ} {xStar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (grad_f x)) x)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj f h) Set.univ xStar) (hB : B.PosDef) (hη : 0 < η) :
    scaledProx B η h (xStar - η • B⁻¹.toEuclideanLin (grad_f xStar)) = xStar := by
  have hneg : -(grad_f xStar) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) h xStar :=
    (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hh_prop hh_conv hf_conv
      hf_deriv xStar).2 fun z ↦ hmin (mem_univ z)
  have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin (grad_f xStar)) = grad_f xStar := by
    rw [← Matrix.mul_toEuclideanLin_apply,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have harg : (η⁻¹ • B).toEuclideanLin
      ((xStar - η • B⁻¹.toEuclideanLin (grad_f xStar)) - xStar) = -(grad_f xStar) := by
    rw [sub_sub_cancel_left, map_neg, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ hη.ne', one_smul, hBBinv]
  rw [scaledProx_def]
  exact ((TauCeti.eq_variableMetricProx_iff_mem_subdifferential (hB.smul (inv_pos.2 hη))
    hh_prop hh_conv hh_lsc).2 (harg ▸ hneg)).symm

private lemma continuous_toEuclideanLin_uncurry :
    Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ p.1.toEuclideanLin p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
    (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_snd))

/-- Joint continuity of `(B, z) ↦ scaledProx B η h z` on `{B | m₁ • 1 ≤ B ∧ B ≤ m₂ • 1} × ℝ^ι`
for `0 < m₁`, `0 < η`, and proper convex l.s.c. `h`. -/
theorem continuousOn_scaledProx_uncurry {m₁ m₂ η : ℝ} (hm₁ : 0 < m₁) (hη : 0 < η)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) :
    ContinuousOn (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ scaledProx p.1 η h p.2)
      ({B : Matrix ι ι ℝ | m₁ • (1 : Matrix ι ι ℝ) ≤ B ∧ B ≤ m₂ • (1 : Matrix ι ι ℝ)} ×ˢ
        Set.univ) := by
  intro ⟨B₂, z₂⟩ hmem
  have hB₂ := Matrix.posDef_of_smul_one_le hm₁ hmem.1.1
  set p₂ := scaledProx B₂ η h z₂
  have hbound : ∀ q ∈ {B : Matrix ι ι ℝ | m₁ • (1 : Matrix ι ι ℝ) ≤ B ∧
      B ≤ m₂ • (1 : Matrix ι ι ℝ)} ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι)),
      ‖scaledProx q.1 η h q.2 - p₂‖ ≤ m₁⁻¹ *
        (‖q.1.toEuclideanLin (q.2 - z₂)‖ + ‖(q.1 - B₂).toEuclideanLin (z₂ - p₂)‖) := by
    rintro ⟨B₁, z₁⟩ hq
    have hB₁ := Matrix.posDef_of_smul_one_le hm₁ hq.1.1
    set p₁ := scaledProx B₁ η h z₁
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (scaledProx_mem_subdifferential hB₂ hη hh_prop hh_conv hh_lsc z₂)
      (scaledProx_mem_subdifferential hB₁ hη hh_prop hh_conv hh_lsc z₁)
    simp only [innerₗ_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hmono
    have hle := nonneg_of_mul_nonneg_right (by linarith [hmono] :
      0 ≤ η⁻¹ * (⟪p₁ - p₂, B₁.toEuclideanLin (z₁ - p₁)⟫_ℝ -
        ⟪p₁ - p₂, B₂.toEuclideanLin (z₂ - p₂)⟫_ℝ)) (inv_pos.2 hη)
    rw [← inner_sub_right, show B₁.toEuclideanLin (z₁ - p₁) - B₂.toEuclideanLin (z₂ - p₂) =
        B₁.toEuclideanLin (z₁ - z₂) + (B₁ - B₂).toEuclideanLin (z₂ - p₂) -
          B₁.toEuclideanLin (p₁ - p₂) by simp only [map_sub, LinearMap.sub_apply]; abel,
      inner_sub_right, ← Matrix.weightedNorm_sq_of_posSemidef hB₁.posSemidef] at hle
    have hcs : m₁ * ‖p₁ - p₂‖ ^ 2 ≤ ‖p₁ - p₂‖ *
        (‖B₁.toEuclideanLin (z₁ - z₂)‖ + ‖(B₁ - B₂).toEuclideanLin (z₂ - p₂)‖) :=
      (weightedNorm_sq_ge_smul_of_loewner hm₁ hq.1.1 (p₁ - p₂)).trans
        ((by linarith : Matrix.weightedNorm B₁ (p₁ - p₂) ^ 2 ≤
          ⟪p₁ - p₂, B₁.toEuclideanLin (z₁ - z₂) + (B₁ - B₂).toEuclideanLin (z₂ - p₂)⟫_ℝ).trans
          ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
            (norm_nonneg _))))
    by_cases hp : ‖p₁ - p₂‖ = 0
    · rw [hp]; positivity
    · rw [sq, mul_left_comm] at hcs
      have hdiv := le_of_mul_le_mul_left hcs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp))
      exact (le_inv_mul_iff₀ hm₁).2 (by linarith)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall hbound) ?_
  have hc : Continuous (fun q : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      m₁⁻¹ * (‖q.1.toEuclideanLin (q.2 - z₂)‖ + ‖(q.1 - B₂).toEuclideanLin (z₂ - p₂)‖)) :=
    continuous_const.mul ((continuous_toEuclideanLin_uncurry.comp (continuous_fst.prodMk
      (continuous_snd.sub continuous_const))).norm.add (continuous_toEuclideanLin_uncurry.comp
        ((continuous_fst.sub continuous_const).prodMk continuous_const)).norm)
  have ht := hc.continuousAt (x := (B₂, z₂))
  simp only [ContinuousAt, sub_self, map_zero, LinearMap.zero_apply, norm_zero, add_zero,
    mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

omit [Fintype ι] [DecidableEq ι] in
private lemma stronglyMeasurable_comp_of_continuousOn {Ω X Y : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {S : Set X} {f : X → Y} (hf : ContinuousOn f S) {g : Ω → X}
    (hg : StronglyMeasurable[m] g) (hgS : ∀ ω, g ω ∈ S) :
    StronglyMeasurable[m] (fun ω ↦ f (g ω)) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU ↦ ?_)
  have hopen_sub : IsOpen ((S.domRestrict f) ⁻¹' U) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.1 hf)
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨V, hV, hSV⟩ := hopen_sub
  have hpre : (fun ω ↦ f (g ω)) ⁻¹' U = g ⁻¹' V := by
    ext ω
    exact (show (⟨g ω, hgS ω⟩ : S) ∈ (S.domRestrict f) ⁻¹' U ↔
      (⟨g ω, hgS ω⟩ : S) ∈ Subtype.val ⁻¹' V by rw [hSV])
  rw [hpre]
  exact hg.measurable hV.measurableSet

/-- Measurability of the full-gradient scaled proximal step
`ω ↦ scaledProx (B ω) η h (x ω - η • (B ω)⁻¹.toEuclideanLin (grad_f (x ω)))` with respect to any
σ-algebra `m` making `B` and `x` strongly measurable, under uniform Loewner bounds on `B` and
continuity of `grad_f`. -/
theorem stronglyMeasurable_scaledProx_gradStep {Ω : Type*} {m : MeasurableSpace Ω}
    {m₁ m₂ η : ℝ} (hm₁ : 0 < m₁) (hη : 0 < η)
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_cont : Continuous grad_f)
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {B : Ω → Matrix ι ι ℝ} {x : Ω → EuclideanSpace ℝ ι}
    (hB_meas : StronglyMeasurable[m] B) (hx_meas : StronglyMeasurable[m] x)
    (hB_lo : ∀ ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B ω) (hB_hi : ∀ ω, B ω ≤ m₂ • (1 : Matrix ι ι ℝ)) :
    StronglyMeasurable[m] (fun ω ↦ scaledProx (B ω) η h
      (x ω - η • (B ω)⁻¹.toEuclideanLin (grad_f (x ω)))) := by
  let S : Set (Matrix ι ι ℝ × EuclideanSpace ℝ ι) :=
    {M : Matrix ι ι ℝ | m₁ • (1 : Matrix ι ι ℝ) ≤ M ∧ M ≤ m₂ • (1 : Matrix ι ι ℝ)} ×ˢ Set.univ
  have hinv : ContinuousOn (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ p.1⁻¹) S := by
    intro ⟨M, z⟩ hp
    have hdet : M.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.posDef_of_smul_one_le hm₁ hp.1.1).isUnit).ne_zero
    have hri : ContinuousAt (Ring.inverse : ℝ → ℝ) M.det :=
      (continuousAt_inv₀ hdet).congr (Eventually.of_forall fun r ↦ (Ring.inverse_eq_inv r).symm)
    exact ((continuousAt_matrix_inv M hri).comp continuousAt_fst).continuousWithinAt
  have hstep_cont : ContinuousOn (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      (p.1, p.2 - η • p.1⁻¹.toEuclideanLin (grad_f p.2))) S :=
    continuousOn_fst.prodMk (continuousOn_snd.sub
      ((continuous_toEuclideanLin_uncurry.comp_continuousOn
        (hinv.prodMk (hgrad_cont.comp_continuousOn continuousOn_snd))).const_smul η))
  have hcomp_cont := (continuousOn_scaledProx_uncurry hm₁ hη hh_prop hh_conv hh_lsc).comp
    hstep_cont fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have _ : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    @PseudoEMetricSpace.pseudoMetrizableSpace (ι → ι → ℝ) inferInstance
  have hres := stronglyMeasurable_comp_of_continuousOn hcomp_cont (hB_meas.prodMk hx_meas)
    fun ω ↦ ⟨⟨hB_lo ω, hB_hi ω⟩, mem_univ _⟩
  exact hres

private lemma integrable_inner_of_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V : Ω → E}
    (hU_meas : AEStronglyMeasurable U μP) (hV_meas : AEStronglyMeasurable V μP)
    (hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μP) (hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μP) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μP := by
  refine ((hU_sq.add hV_sq).div_const 2).mono'
    (continuous_inner.comp_aestronglyMeasurable (hU_meas.prodMk hV_meas))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  nlinarith [abs_real_inner_le_norm (U ω) (V ω), sq_nonneg (‖U ω‖ - ‖V ω‖)]

/-- Cross-term orthogonality: if `v` is conditionally unbiased for `grad_f ∘ x` given `m`, `Y` is
`m`-strongly measurable, and both `‖v - grad_f ∘ x‖²` and `‖Y‖²` are integrable, then
`∫ ω, ⟪v ω - grad_f (x ω), Y ω⟫_ℝ ∂μP = 0`. -/
theorem integral_inner_sub_grad_eq_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ mΩ) {grad_f : E → E} {x v Y : Ω → E}
    (hunb : μP[v | m] =ᵐ[μP] fun ω ↦ grad_f (x ω)) (hY : StronglyMeasurable[m] Y)
    (hv_int : Integrable v μP) (hgrad_int : Integrable (fun ω ↦ grad_f (x ω)) μP)
    (herr_sq : Integrable (fun ω ↦ ‖v ω - grad_f (x ω)‖ ^ 2) μP)
    (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μP) :
    ∫ ω, ⟪v ω - grad_f (x ω), Y ω⟫_ℝ ∂μP = 0 := by
  let Δ : Ω → E := v - fun ω ↦ grad_f (x ω)
  have hΔ_int : Integrable Δ μP := hv_int.sub hgrad_int
  have hgrad_ce := condExp_of_aestronglyMeasurable' hm
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr hunb) hgrad_int
  have hcond_Δ : μP[Δ | m] =ᵐ[μP] fun _ ↦ (0 : E) := by
    filter_upwards [condExp_sub hv_int hgrad_int m, hunb, hgrad_ce] with ω h1 h2 h3
    simp only [Δ, Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3, sub_self]
  have hinner_int := integrable_inner_of_sq hΔ_int.aestronglyMeasurable
    (hY.mono hm).aestronglyMeasurable herr_sq hY_sq
  have hce : μP[fun ω ↦ ⟪Δ ω, Y ω⟫_ℝ | m] =ᵐ[μP] fun _ ↦ (0 : ℝ) := by
    have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hY hinner_int hΔ_int
    filter_upwards [hpull, hcond_Δ] with ω h1 h2
    change μP[fun ω ↦ (innerSL ℝ) (Δ ω) (Y ω) | m] ω = 0
    rw [h1, h2, map_zero, zero_apply]
  change ∫ ω, ⟪Δ ω, Y ω⟫_ℝ ∂μP = 0
  rw [← integral_condExp hm, integral_congr_ae hce, integral_zero]

end ProxContinuityAndOrthogonality

/-! ### 3. One-Step Lyapunov Contraction and Periodic Metric-Switch Induction -/

section LyapunovContraction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma norm_scaledProx_gradStep_sub_star_le {L m₁ m₂ η : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → EReal} {B : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B)
    (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ)) (hη : 0 < η) (x : EuclideanSpace ℝ ι) :
    ‖scaledProx B η h (x - η • B⁻¹.toEuclideanLin (grad_f x)) - xStar‖ ≤
      (m₂ / m₁) * (1 + η * L / m₁) * ‖x - xStar‖ := by
  have hB := Matrix.posDef_of_smul_one_le hm₁ hm₁B
  have hprox := norm_scaledProx_sub_le_of_loewner hm₁ hm₁B hBm₂ hη hh_prop hh_conv hh_lsc
    (x - η • B⁻¹.toEuclideanLin (grad_f x)) (xStar - η • B⁻¹.toEuclideanLin (grad_f xStar))
  rw [scaledProx_fixedPoint_of_isMinOn hf_conv hf_sm.hasFDerivAt hh_prop hh_conv hh_lsc hmin hB hη,
    show (x - η • B⁻¹.toEuclideanLin (grad_f x)) - (xStar - η • B⁻¹.toEuclideanLin (grad_f xStar)) =
      (x - xStar) - η • B⁻¹.toEuclideanLin (grad_f x - grad_f xStar) by
        rw [map_sub, smul_sub]; abel] at hprox
  have h1 := norm_sub_le (x - xStar) (η • B⁻¹.toEuclideanLin (grad_f x - grad_f xStar))
  rw [norm_smul, Real.norm_of_nonneg hη.le] at h1
  have h2 := mul_le_mul_of_nonneg_left ((norm_inv_toEuclideanLin_le_of_loewner hm₁ hm₁B _).trans
    (mul_le_mul_of_nonneg_left (hf_sm.lipschitz x xStar) (inv_nonneg.2 hm₁.le))) hη.le
  have hinner : ‖(x - xStar) - η • B⁻¹.toEuclideanLin (grad_f x - grad_f xStar)‖ ≤
      (1 + η * L / m₁) * ‖x - xStar‖ := by
    linarith [show η * (m₁⁻¹ * (L * ‖x - xStar‖)) = (η * L / m₁) * ‖x - xStar‖ by ring]
  exact hprox.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinner (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le))

private lemma integrable_weightedNorm_sq {μP : Measure Ω} {m₂ : ℝ} {B : Ω → Matrix ι ι ℝ}
    {u : Ω → EuclideanSpace ℝ ι} (hB_meas : StronglyMeasurable B) (hu_meas : StronglyMeasurable u)
    (hB_pd : ∀ ω, (B ω).PosDef) (hB_hi : ∀ ω, B ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μP) :
    Integrable (fun ω ↦ Matrix.weightedNorm (B ω) (u ω) ^ 2) μP := by
  have heq : (fun ω ↦ Matrix.weightedNorm (B ω) (u ω) ^ 2) =
      fun ω ↦ ⟪u ω, (B ω).toEuclideanLin (u ω)⟫_ℝ :=
    funext fun ω ↦ Matrix.weightedNorm_sq_of_posSemidef (hB_pd ω).posSemidef (u ω)
  rw [heq]
  refine (hu_sq.const_mul m₂).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hu_meas.aestronglyMeasurable.prodMk
        (continuous_toEuclideanLin_uncurry.comp_aestronglyMeasurable
          (hB_meas.aestronglyMeasurable.prodMk hu_meas.aestronglyMeasurable))))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [← Matrix.weightedNorm_sq_of_posSemidef (hB_pd ω).posSemidef (u ω),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact weightedNorm_sq_le_smul_of_loewner (hB_pd ω).posSemidef (hB_hi ω) (u ω)

private lemma integrable_norm_sub_star_sq_succ {μP : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {L m₁ m₂ η : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : ℕ → Ω → Matrix ι ι ℝ}
    {x v : ℕ → Ω → EuclideanSpace ℝ ι} {k : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η)
    (hB_lo : ∀ ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω)
    (hB_hi : ∀ ω, B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hx_next_meas : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)))
    (hstep : ∀ ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin (v k ω)))
    (hx_sq : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP)
    (herr_sq : Integrable (fun ω ↦ ‖v k ω - grad_f (x k ω)‖ ^ 2) μP) :
    Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μP := by
  let C₁ : ℝ := (m₂ / m₁ ^ 2) * η; let C₂ : ℝ := (m₂ / m₁) * (1 + η * L / m₁)
  refine ((herr_sq.const_mul (2 * C₁ ^ 2)).add (hx_sq.const_mul (2 * C₂ ^ 2))).mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable
      ((hx_next_meas.mono (ℱ.le (k + 1))).sub stronglyMeasurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  set xBar := scaledProx (B k ω) η h (x k ω - η • (B k ω)⁻¹.toEuclideanLin (grad_f (x k ω)))
  have h1 : ‖x (k + 1) ω - xBar‖ ≤ C₁ * ‖v k ω - grad_f (x k ω)‖ := by
    rw [hstep ω]
    have hprox := norm_scaledProx_sub_le_of_loewner hm₁ (hB_lo ω) (hB_hi ω) hη hh_prop hh_conv
      hh_lsc (x k ω - η • (B k ω)⁻¹.toEuclideanLin (v k ω))
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin (grad_f (x k ω)))
    rw [show (x k ω - η • (B k ω)⁻¹.toEuclideanLin (v k ω)) -
        (x k ω - η • (B k ω)⁻¹.toEuclideanLin (grad_f (x k ω))) =
        -(η • (B k ω)⁻¹.toEuclideanLin (v k ω - grad_f (x k ω))) by rw [map_sub, smul_sub]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le] at hprox
    exact (hprox.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_inv_toEuclideanLin_le_of_loewner hm₁ (hB_lo ω) _) hη.le)
      (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le))).trans_eq (by dsimp only [C₁]; field_simp)
  have h2 := norm_scaledProx_gradStep_sub_star_le hf_conv hf_sm hh_prop hh_conv hh_lsc hmin
    hm₁ hm₁₂ (hB_lo ω) (hB_hi ω) hη (x k ω)
  have htri : ‖x (k + 1) ω - xStar‖ ≤ ‖x (k + 1) ω - xBar‖ + ‖xBar - xStar‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x (k + 1) ω - xBar) (xBar - xStar)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add h1 h2)) 2
  nlinarith [sq_nonneg (C₁ * ‖v k ω - grad_f (x k ω)‖ - C₂ * ‖x k ω - xStar‖)]

omit [Fintype ι] [DecidableEq ι] in
private lemma integral_le_of_condExp_le_add {μP : Measure Ω} [IsProbabilityMeasure μP]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z U V : Ω → ℝ} {α β : ℝ}
    (hU : Integrable U μP) (hV : Integrable V μP)
    (hle : μP[Z | m] ≤ᵐ[μP] fun ω ↦ α * U ω + β * V ω) :
    ∫ ω, Z ω ∂μP ≤ α * ∫ ω, U ω ∂μP + β * ∫ ω, V ω ∂μP := by
  have h := integral_mono_ae integrable_condExp ((hU.const_mul α).add (hV.const_mul β)) hle
  rw [integral_condExp hm, integral_add' (hU.const_mul α) (hV.const_mul β),
    integral_const_mul, integral_const_mul] at h
  exact h

/-- One-step expected Lyapunov contraction under `HasVarianceReducedGrad`, uniform Loewner bounds
`m₁ • 1 ≤ B k ≤ m₂ • 1`, and step size `η ≤ m₁ / L`. -/
theorem integral_vrLyapunov_step_le {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ}
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : ℕ → Ω → Matrix ι ι ℝ}
    {x v : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ}
    {μ L m₁ m₂ A η a b c γ ρ : ℝ} {k : ℕ}
    (hμ : 0 ≤ μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η) (hηL : η ≤ m₁ / L) (hA : 0 < A)
    (hρ₁ : 1 - η * μ / m₂ ≤ ρ)
    (hρ₂ : 2 * b * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - γ ≤ ρ)
    (hρ₃ : (2 * a * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * c) * η ≤ 2 * ρ)
    (hB_meas : StronglyMeasurable[ℱ k] (B k))
    (hB_lo : ∀ ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω)
    (hB_hi : ∀ ω, B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hvr : HasVarianceReducedGrad μP ℱ f grad_f h xStar x v ξ a b c γ)
    (hstep : ∀ ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin (v k ω)))
    (hx_top : ∀ ω, h (x k ω) ≠ ⊤)
    (hx_sq : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP) :
    ∫ ω, vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP ≤
      ρ * ∫ ω, vrLyapunov f h xStar A η (B k ω) (x k ω) (ξ k ω) ∂μP := by
  obtain ⟨_, _, _, _, _, hξ_nn, hmeas, hint, hunb, hvar, hxi⟩ := hasVarianceReducedGrad_iff.1 hvr
  have hf_conv : ConvexOn ℝ Set.univ f :=
    hf_sc.convexOn (fun _ ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg _))
  have hxStar : h xStar ≠ ⊤ := apply_isMinOn_ne_top hh_prop hmin
  have hB_pd : ∀ ω, (B k ω).PosDef := fun ω ↦ Matrix.posDef_of_smul_one_le hm₁ (hB_lo ω)
  have hx_next_sq := integrable_norm_sub_star_sq_succ hf_conv hf_sm hh_prop hh_conv hh_lsc
    hmin hm₁ hm₁₂ hη hB_lo hB_hi (hmeas (k + 1)).1 hstep hx_sq (hint k).2.2.1
  let xBar : Ω → EuclideanSpace ℝ ι := fun ω ↦ scaledProx (B k ω) η h
    (x k ω - η • (B k ω)⁻¹.toEuclideanLin (grad_f (x k ω)))
  have hgrad_cont : Continuous grad_f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun u w ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hf_sm.lipschitz u w).continuous
  have hxBar_meas : StronglyMeasurable[ℱ k] xBar :=
    stronglyMeasurable_scaledProx_gradStep hm₁ hη hgrad_cont hh_prop hh_conv hh_lsc
      hB_meas (hmeas k).1 hB_lo hB_hi
  have hxBar_sq : Integrable (fun ω ↦ ‖xBar ω - xStar‖ ^ 2) μP := by
    let C₂ : ℝ := (m₂ / m₁) * (1 + η * L / m₁)
    refine (hx_sq.const_mul (C₂ ^ 2)).mono'
      ((continuous_norm.pow 2).comp_aestronglyMeasurable
        ((hxBar_meas.mono (ℱ.le k)).sub stronglyMeasurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_scaledProx_gradStep_sub_star_le hf_conv hf_sm
      hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ (hB_lo ω) (hB_hi ω) hη (x k ω)) 2).trans_eq
      (by dsimp only [C₂]; ring)
  have hcross_zero : ∫ ω, ⟪v k ω - grad_f (x k ω), xBar ω - xStar⟫_ℝ ∂μP = 0 :=
    integral_inner_sub_grad_eq_zero (ℱ.le k) (hunb k)
      (hxBar_meas.sub stronglyMeasurable_const) (hint k).1 (hint k).2.1 (hint k).2.2.1 hxBar_sq
  have hcross_int : Integrable (fun ω ↦ ⟪v k ω - grad_f (x k ω), xBar ω - xStar⟫_ℝ) μP :=
    integrable_inner_of_sq ((hint k).1.sub (hint k).2.1).aestronglyMeasurable
      ((hxBar_meas.mono (ℱ.le k)).sub stronglyMeasurable_const).aestronglyMeasurable
      (hint k).2.2.1 hxBar_sq
  have hwn_k : Integrable (fun ω ↦ Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2) μP :=
    integrable_weightedNorm_sq (hB_meas.mono (ℱ.le k))
      (((hmeas k).1.mono (ℱ.le k)).sub stronglyMeasurable_const) hB_pd hB_hi hx_sq
  have hwn_next : Integrable (fun ω ↦ Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar) ^ 2) μP :=
    integrable_weightedNorm_sq (hB_meas.mono (ℱ.le k))
      (((hmeas (k + 1)).1.mono (ℱ.le (k + 1))).sub stronglyMeasurable_const) hB_pd hB_hi hx_next_sq
  have hF_k : Integrable (fun ω ↦ (compositeObj f h (x k ω)).toReal -
      (compositeObj f h xStar).toReal) μP :=
    (hint k).2.2.2.2.sub (integrable_const (compositeObj f h xStar).toReal)
  have hF_next : Integrable (fun ω ↦ (compositeObj f h (x (k + 1) ω)).toReal -
      (compositeObj f h xStar).toReal) μP :=
    (hint (k + 1)).2.2.2.2.sub (integrable_const (compositeObj f h xStar).toReal)
  have hpt : ∀ ω, Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar) ^ 2 +
      2 * η * ((compositeObj f h (x (k + 1) ω)).toReal - (compositeObj f h xStar).toReal) ≤
      (1 - η * μ / m₂) * Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 +
        (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * ‖v k ω - grad_f (x k ω)‖ ^ 2 -
        2 * η * ⟪v k ω - grad_f (x k ω), xBar ω - xStar⟫_ℝ := fun ω ↦ by
    have h1 : Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar) ^ 2 ≤
        (1 - μ * η / m₂) * Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 +
          2 * η * ((compositeObj f h xStar).toReal - (compositeObj f h (x (k + 1) ω)).toReal) -
          2 * η * ⟪v k ω - grad_f (x k ω), x (k + 1) ω - xStar⟫_ℝ := by
      rw [hstep ω]
      exact weightedNorm_sub_star_sq_le hμ hL hf_sc hf_sm hh_prop hh_conv hh_lsc
        hm₁ (hB_lo ω) (hB_hi ω) hη hηL (x k ω) (v k ω) xStar hxStar
    have h2 : (-2 : ℝ) * η * ⟪v k ω - grad_f (x k ω), x (k + 1) ω - xStar⟫_ℝ ≤
        (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * ‖v k ω - grad_f (x k ω)‖ ^ 2 -
          2 * η * ⟪v k ω - grad_f (x k ω), xBar ω - xStar⟫_ℝ := by
      rw [hstep ω]
      exact neg_two_mul_inner_delta_le hh_prop hh_conv hh_lsc hm₁ (hB_lo ω) (hB_hi ω) hη
        (x k ω) (v k ω) xStar
    rw [mul_comm μ η] at h1
    linarith [
      show 2 * η * ((compositeObj f h xStar).toReal - (compositeObj f h (x (k + 1) ω)).toReal) =
        -(2 * η * ((compositeObj f h (x (k + 1) ω)).toReal - (compositeObj f h xStar).toReal)) by
        ring,
      show (-2 : ℝ) * η * ⟪v k ω - grad_f (x k ω), x (k + 1) ω - xStar⟫_ℝ =
        -(2 * η * ⟪v k ω - grad_f (x k ω), x (k + 1) ω - xStar⟫_ℝ) by ring]
  have hint_step := integral_mono (hwn_next.add (hF_next.const_mul (2 * η)))
    (((hwn_k.const_mul (1 - η * μ / m₂)).add ((hint k).2.2.1.const_mul
      ((2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2))).sub (hcross_int.const_mul (2 * η))) hpt
  rw [integral_add' hwn_next (hF_next.const_mul _),
    integral_sub' ((hwn_k.const_mul _).add ((hint k).2.2.1.const_mul _)) (hcross_int.const_mul _),
    integral_add' (hwn_k.const_mul _) ((hint k).2.2.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcross_zero, mul_zero, sub_zero] at hint_step
  have hvar_int := integral_le_of_condExp_le_add (ℱ.le k) hF_k (hint k).2.2.2.1 (hvar k)
  have hxi_int := integral_le_of_condExp_le_add (ℱ.le k) (hint k).2.2.2.1 hF_k (hxi k)
  have hwn_xi_next : Integrable (fun ω ↦ Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar) ^ 2 +
      A * η ^ 2 * ξ (k + 1) ω) μP := hwn_next.add ((hint (k + 1)).2.2.2.1.const_mul _)
  have hwn_xi_k : Integrable (fun ω ↦ Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 +
      A * η ^ 2 * ξ k ω) μP := hwn_k.add ((hint k).2.2.2.1.const_mul _)
  simp only [vrLyapunov_def]
  rw [integral_add hwn_xi_next (hF_next.const_mul _),
    integral_add hwn_next ((hint (k + 1)).2.2.2.1.const_mul _),
    integral_add hwn_xi_k (hF_k.const_mul _),
    integral_add hwn_k ((hint k).2.2.2.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  set In := ∫ ω, Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 ∂μP
  set IF := ∫ ω, ((compositeObj f h (x k ω)).toReal - (compositeObj f h xStar).toReal) ∂μP
  set Iξ := ∫ ω, ξ k ω ∂μP
  have hIn_nn : 0 ≤ In := integral_nonneg fun _ ↦ sq_nonneg _
  have hIF_nn : 0 ≤ IF :=
    integral_nonneg fun ω ↦ compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top ω)
  have hIξ_nn : 0 ≤ Iξ := integral_nonneg fun ω ↦ hξ_nn k ω
  have hsqrt_pos : 0 < Real.sqrt m₁ := Real.sqrt_pos.2 hm₁
  have hcoeff1 : (1 - η * μ / m₂) * In ≤ ρ * In := mul_le_mul_of_nonneg_right hρ₁ hIn_nn
  have hcoeff2 : (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * (b * Iξ) +
      A * η ^ 2 * ((1 - γ) * Iξ) ≤ ρ * (A * η ^ 2 * Iξ) := by
    rw [show (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * (b * Iξ) +
        A * η ^ 2 * ((1 - γ) * Iξ) =
      (2 * b * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - γ) * (A * η ^ 2 * Iξ) by
        field_simp [hA.ne', hm₁.ne', hsqrt_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_right hρ₂ (by positivity)
  have hcoeff3 : (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * (a * IF) +
      A * η ^ 2 * (c * IF) ≤ ρ * (2 * η * IF) := by
    rw [show (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2 * (a * IF) +
        A * η ^ 2 * (c * IF) =
      ((2 * a * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * c) * η) * (η * IF) by ring]
    exact (mul_le_mul_of_nonneg_right hρ₃ (mul_nonneg hη.le hIF_nn)).trans_eq (by ring)
  have hm₂_nn : 0 ≤ m₂ := hm₁.le.trans hm₁₂
  have hvar_scaled := mul_le_mul_of_nonneg_left hvar_int
    (by positivity : (0 : ℝ) ≤ (2 * Real.sqrt m₂ / (m₁ * Real.sqrt m₁)) * η ^ 2)
  have hxi_scaled :=
    mul_le_mul_of_nonneg_left hxi_int (by positivity : (0 : ℝ) ≤ A * η ^ 2)
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Scalar periodic metric-switch induction: if a nonnegative sequence `E : ℕ → ℝ` contracts by `ρ`
on non-switch steps (`¬(r ∣ k + 1)`) and by `(m₂ / m₁) * ρ` on switch steps (`r ∣ k + 1`), then
`E k` satisfies the exact block bound, the floored-block bound, and the continuous-exponent bound
whenever `(m₂ / m₁) ^ (1 / r) * ρ < 1`. -/
theorem periodic_lyapunov_contraction {E : ℕ → ℝ} {r : ℕ} {m₁ m₂ ρ : ℝ}
    (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hE_nn : ∀ k, 0 ≤ E k) (hsame : ∀ k, ¬(r ∣ k + 1) → E (k + 1) ≤ ρ * E k)
    (hswitch : ∀ k, r ∣ k + 1 → E (k + 1) ≤ (m₂ / m₁) * ρ * E k) :
    (∀ k, E k ≤ (m₂ / m₁) ^ (k / r) * ρ ^ k * E 0) ∧
    (∀ k, E k ≤ ((m₂ / m₁) * ρ ^ r) ^ (k / r) * E 0) ∧
    ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ < 1 →
      ∀ k, E k ≤ ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ) ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ * E 0) := by
  have h1 : ∀ k, E k ≤ (m₂ / m₁) ^ (k / r) * ρ ^ k * E 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_div]
      by_cases hd : r ∣ k + 1
      · simp only [hd, ↓reduceIte]
        calc E (k + 1) ≤ (m₂ / m₁) * ρ * E k := hswitch k hd
          _ ≤ (m₂ / m₁) * ρ * ((m₂ / m₁) ^ (k / r) * ρ ^ k * E 0) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (m₂ / m₁) ^ (k / r + 1) * ρ ^ (k + 1) * E 0 := by rw [pow_succ, pow_succ]; ring
      · simp only [hd, ↓reduceIte, add_zero]
        calc E (k + 1) ≤ ρ * E k := hsame k hd
          _ ≤ ρ * ((m₂ / m₁) ^ (k / r) * ρ ^ k * E 0) := mul_le_mul_of_nonneg_left ih hρ_pos.le
          _ = (m₂ / m₁) ^ (k / r) * ρ ^ (k + 1) * E 0 := by rw [pow_succ]; ring
  have h2 : ∀ k, E k ≤ ((m₂ / m₁) * ρ ^ r) ^ (k / r) * E 0 := fun k ↦ by
    have hpow : ρ ^ k = (ρ ^ r) ^ (k / r) * ρ ^ (k % r) := by
      conv_lhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul]
    calc E k ≤ (m₂ / m₁) ^ (k / r) * ρ ^ k * E 0 := h1 k
      _ = ((m₂ / m₁) * ρ ^ r) ^ (k / r) * E 0 * ρ ^ (k % r) := by rw [hpow, mul_pow]; ring
      _ ≤ ((m₂ / m₁) * ρ ^ r) ^ (k / r) * E 0 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_pos.le hρ_le)
            (mul_nonneg (by positivity) (hE_nn 0))
      _ = ((m₂ / m₁) * ρ ^ r) ^ (k / r) * E 0 := mul_one _
  refine ⟨h1, h2, fun hq_lt k ↦ ?_⟩
  set q : ℝ := (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have hqr : q ^ r = (m₂ / m₁) * ρ ^ r := by
    rw [mul_pow, ← Real.rpow_natCast ((m₂ / m₁) ^ (1 / (r : ℝ))) r,
      ← Real.rpow_mul (div_nonneg hm₂.le hm₁.le), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hc_pos : 0 < (m₂ / m₁) * ρ ^ r := by positivity
  have hpow_le : q ^ (r * (k / r) + r) ≤ q ^ k := pow_le_pow_of_le_one (by positivity) hq_lt.le
    (by have := Nat.div_add_mod k r; have := Nat.mod_lt k hr; omega)
  rw [pow_add, pow_mul, hqr] at hpow_le
  have hblock : ((m₂ / m₁) * ρ ^ r) ^ (k / r) ≤ q ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.2 hc_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one] at hmul
  exact (h2 k).trans (mul_le_mul_of_nonneg_right hblock (hE_nn 0))

omit [Fintype ι] [DecidableEq ι] in
/-- Whenever `L ≤ a` (e.g. L-SVRG and SAGA with `a = 4 L`), the parameter condition
`(2 a √m₂ / (m₁ √m₁) + A c) η ≤ 2 ρ` with `ρ ≤ 1` and `m₁ ≤ m₂` automatically enforces
`η ≤ m₁ / L`. -/
theorem stepsize_le_div_of_vr_condition {L m₁ m₂ A a c η ρ : ℝ}
    (hL : 0 < L) (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hLa : L ≤ a) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hη : 0 < η) (hρ : ρ ≤ 1)
    (hcond : (2 * a * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * c) * η ≤ 2 * ρ) :
    η ≤ m₁ / L := by
  have hsqrt_pos : 0 < Real.sqrt m₁ := Real.sqrt_pos.2 hm₁
  have hsqrt_le : Real.sqrt m₁ ≤ Real.sqrt m₂ := Real.sqrt_le_sqrt hm₁₂
  have hnum : 2 * L * Real.sqrt m₁ ≤ 2 * a * Real.sqrt m₂ :=
    mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by linarith)
  have h1 : 2 * L * Real.sqrt m₁ / (m₁ * Real.sqrt m₁) ≤
      2 * a * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * c := by
    linarith [div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ m₁ * Real.sqrt m₁),
      mul_nonneg hA hc]
  have h2 : (2 * L / m₁) * η ≤ 2 := by
    rw [← show 2 * L * Real.sqrt m₁ / (m₁ * Real.sqrt m₁) = 2 * L / m₁ by
      field_simp [hm₁.ne', hsqrt_pos.ne']]
    exact (mul_le_mul_of_nonneg_right h1 hη.le).trans (hcond.trans (by linarith))
  rw [le_div_iff₀ hL]
  have hmul := mul_le_mul_of_nonneg_left h2 hm₁.le
  rw [show m₁ * (2 * L / m₁ * η) = 2 * (η * L) by field_simp [hm₁.ne']] at hmul
  linarith

end LyapunovContraction

/-! ### 4. Repaired Generalized Linear Convergence and Identity-Metric Reduction -/

section MainConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repaired linear convergence of generalized variance-reduced proximal quasi-Newton methods
with periodic Hessian updates every `r` steps: explicitly includes `η ≤ m₁ / L` and `∫ V₀`,
yielding the exact block bound, the floored-block bound `((m₂ / m₁) * ρ ^ r) ^ (k / r) * ∫ V₀`,
and the continuous-exponent bound for all `k`. -/
theorem vr_linear_convergence {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ}
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {B : ℕ → Ω → Matrix ι ι ℝ}
    {x v : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ}
    {r : ℕ} {μ L m₁ m₂ A η a b c γ ρ : ℝ}
    (hr : 0 < r) (hμ : 0 ≤ μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η) (hηL : η ≤ m₁ / L) (hA : 0 < A)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ₁ : 1 - η * μ / m₂ ≤ ρ)
    (hρ₂ : 2 * b * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - γ ≤ ρ)
    (hρ₃ : (2 * a * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * c) * η ≤ 2 * ρ)
    (hcontr : (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ < 1)
    (hB_meas : ∀ k, StronglyMeasurable[ℱ k] (B k))
    (hB_bounds : ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω ∧ B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hB_const : ∀ k ω, ¬(r ∣ k + 1) → B (k + 1) ω = B k ω)
    (hvr : HasVarianceReducedGrad μP ℱ f grad_f h xStar x v ξ a b c γ)
    (hstep : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin (v k ω)))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤)
    (hx₀_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μP) :
    ∀ k : ℕ,
      ∫ ω, vrLyapunov f h xStar A η (B k ω) (x k ω) (ξ k ω) ∂μP ≤
        (m₂ / m₁) ^ (k / r) * ρ ^ k *
          ∫ ω, vrLyapunov f h xStar A η (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP ∧
      ∫ ω, vrLyapunov f h xStar A η (B k ω) (x k ω) (ξ k ω) ∂μP ≤
        ((m₂ / m₁) * ρ ^ r) ^ (k / r) *
          ∫ ω, vrLyapunov f h xStar A η (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP ∧
      ∫ ω, vrLyapunov f h xStar A η (B k ω) (x k ω) (ξ k ω) ∂μP ≤
        ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ) ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ *
          ∫ ω, vrLyapunov f h xStar A η (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP := by
  obtain ⟨_, _, _, _, _, hξ_nn, hmeas, hint, _, _, _⟩ := hasVarianceReducedGrad_iff.1 hvr
  have hf_conv : ConvexOn ℝ Set.univ f :=
    hf_sc.convexOn (fun _ ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg _))
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω; rw [hstep k ω]
      exact apply_scaledProx_ne_top (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds k ω).1)
        hη hh_prop hh_conv hh_lsc _
  have hx_sq : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP := fun k ↦ by
    induction k with
    | zero => exact hx₀_sq
    | succ k ih =>
      exact integrable_norm_sub_star_sq_succ hf_conv hf_sm hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ hη
        (fun ω ↦ (hB_bounds k ω).1) (fun ω ↦ (hB_bounds k ω).2) (hmeas (k + 1)).1 (hstep k) ih
        (hint k).2.2.1
  let E : ℕ → ℝ := fun k ↦ ∫ ω, vrLyapunov f h xStar A η (B k ω) (x k ω) (ξ k ω) ∂μP
  have hE_nn : ∀ k, 0 ≤ E k := fun k ↦
    integral_nonneg fun ω ↦ vrLyapunov_nonneg hh_prop hmin hA.le hη.le _ (hx_top k ω) (hξ_nn k ω)
  have hV_int : ∀ j k, Integrable (fun ω ↦ vrLyapunov f h xStar A η (B j ω) (x k ω) (ξ k ω)) μP :=
    fun j k ↦ ((integrable_weightedNorm_sq ((hB_meas j).mono (ℱ.le j))
      (((hmeas k).1.mono (ℱ.le k)).sub stronglyMeasurable_const)
      (fun ω ↦ Matrix.posDef_of_smul_one_le hm₁ (hB_bounds j ω).1)
      (fun ω ↦ (hB_bounds j ω).2) (hx_sq k)).add
      ((hint k).2.2.2.1.const_mul (A * η ^ 2))).add
      (((hint k).2.2.2.2.sub (integrable_const _)).const_mul (2 * η))
  have hstep_k : ∀ k, ∫ ω, vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP ≤
      ρ * E k := fun k ↦
    integral_vrLyapunov_step_le hμ hL hf_sc hf_sm hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ hη hηL hA
      hρ₁ hρ₂ hρ₃ (hB_meas k) (fun ω ↦ (hB_bounds k ω).1) (fun ω ↦ (hB_bounds k ω).2) hvr
      (hstep k) (hx_top k) (hx_sq k)
  have hsame : ∀ k, ¬(r ∣ k + 1) → E (k + 1) ≤ ρ * E k := fun k hd ↦ by
    rw [show E (k + 1) = ∫ ω, vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP from
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hB_const k ω hd])]
    exact hstep_k k
  have hswitch : ∀ k, r ∣ k + 1 → E (k + 1) ≤ (m₂ / m₁) * ρ * E k := fun k _ ↦ by
    have hpt : ∀ ω, vrLyapunov f h xStar A η (B (k + 1) ω) (x (k + 1) ω) (ξ (k + 1) ω) ≤
        (m₂ / m₁) * vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) := fun ω ↦ by
      simp only [vrLyapunov_def]
      have hlo := weightedNorm_sq_ge_smul_of_loewner hm₁ (hB_bounds k ω).1 (x (k + 1) ω - xStar)
      have hhi := weightedNorm_sq_le_smul_of_loewner
        (Matrix.posDef_of_smul_one_le hm₁ (hB_bounds (k + 1) ω).1).posSemidef
        (hB_bounds (k + 1) ω).2 (x (k + 1) ω - xStar)
      have hwn : Matrix.weightedNorm (B (k + 1) ω) (x (k + 1) ω - xStar) ^ 2 ≤
          (m₂ / m₁) * Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]; have := hm₁.trans_le hm₁₂; nlinarith
      nlinarith [(one_le_div hm₁).2 hm₁₂, mul_nonneg (by positivity : (0 : ℝ) ≤ A * η ^ 2)
        (hξ_nn (k + 1) ω), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)
        (compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top (k + 1) ω))]
    calc E (k + 1)
        ≤ ∫ ω, (m₂ / m₁) * vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP :=
          integral_mono (hV_int (k + 1) (k + 1)) ((hV_int k (k + 1)).const_mul _) hpt
      _ = (m₂ / m₁) * ∫ ω, vrLyapunov f h xStar A η (B k ω) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP :=
          integral_const_mul _ _
      _ ≤ (m₂ / m₁) * (ρ * E k) :=
          mul_le_mul_of_nonneg_left (hstep_k k) (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le)
      _ = (m₂ / m₁) * ρ * E k := by ring
  obtain ⟨h1, h2, h3⟩ := periodic_lyapunov_contraction hr hm₁ (hm₁.trans_le hm₁₂) hρ_pos hρ_lt.le
    hE_nn hsame hswitch
  exact fun k ↦ ⟨h1 k, h2 k, h3 hcontr k⟩

/-- Identity-metric specialization (`m₁ = m₂ = 1`, `B k = 1`) of generalized variance-reduced
proximal linear convergence: `∫ V_k ≤ ρ ^ k * ∫ V_0` for all `k`. -/
theorem vr_linear_convergence_identity {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ}
    {grad_f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : EuclideanSpace ℝ ι → EReal}
    {xStar : EuclideanSpace ℝ ι} {x v : ℕ → Ω → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → ℝ}
    {μ L A η a b c γ ρ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f grad_f)
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hmin : IsMinOn (compositeObj f h) Set.univ xStar)
    (hη : 0 < η) (hηL : η ≤ 1 / L) (hA : 0 < A) (hρ_nn : 0 ≤ ρ)
    (hρ₁ : 1 - η * μ ≤ ρ) (hρ₂ : 2 * b / A + 1 - γ ≤ ρ) (hρ₃ : (2 * a + A * c) * η ≤ 2 * ρ)
    (hvr : HasVarianceReducedGrad μP ℱ f grad_f h xStar x v ξ a b c γ)
    (hstep : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h (x k ω - η • v k ω))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤)
    (hx₀_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μP) :
    ∀ k : ℕ,
      ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x k ω) (ξ k ω) ∂μP ≤
        ρ ^ k * ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x 0 ω) (ξ 0 ω) ∂μP := by
  obtain ⟨_, _, _, _, _, _, hmeas, hint, _, _, _⟩ := hasVarianceReducedGrad_iff.1 hvr
  have hf_conv : ConvexOn ℝ Set.univ f :=
    hf_sc.convexOn (fun _ ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg _))
  have hstep' : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h
      (x k ω - η • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin (v k ω)) := fun k ω ↦ by
    simpa only [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      using hstep k ω
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω; rw [hstep k ω]
      exact apply_scaledProx_ne_top Matrix.PosDef.one hη hh_prop hh_conv hh_lsc _
  have hx_sq : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP := fun k ↦ by
    induction k with
    | zero => exact hx₀_sq
    | succ k ih =>
      exact integrable_norm_sub_star_sq_succ (B := fun _ _ ↦ (1 : Matrix ι ι ℝ)) hf_conv hf_sm
        hh_prop hh_conv hh_lsc hmin zero_lt_one le_rfl hη (fun _ ↦ by simp) (fun _ ↦ by simp)
        (hmeas (k + 1)).1 (hstep' k) ih (hint k).2.2.1
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    have h1 := integral_vrLyapunov_step_le (B := fun _ _ ↦ (1 : Matrix ι ι ℝ)) hμ hL hf_sc hf_sm
      hh_prop hh_conv hh_lsc hmin zero_lt_one le_rfl hη hηL hA (by simpa using hρ₁)
      (by simpa using hρ₂) (by simpa using hρ₃) stronglyMeasurable_const (fun _ ↦ by simp)
      (fun _ ↦ by simp) hvr (hstep' k) (hx_top k) (hx_sq k)
    calc ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x (k + 1) ω) (ξ (k + 1) ω) ∂μP
        ≤ ρ * ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x k ω) (ξ k ω) ∂μP := h1
      _ ≤ ρ * (ρ ^ k * ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x 0 ω) (ξ 0 ω) ∂μP) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = ρ ^ (k + 1) * ∫ ω, vrLyapunov f h xStar A η (1 : Matrix ι ι ℝ) (x 0 ω) (ξ 0 ω) ∂μP := by
          rw [pow_succ]; ring

end MainConvergence

/-! ### 5. Counterexample Without the Step-Size Bound (`η ≤ m₁ / L`) -/

section Counterexample

private def ceQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2

private def ceDiag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]

private lemma ceQuad_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceQuad (innerSL ℝ (ceDiag.toEuclideanLin x)) x := by
  have hd := (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ).hasFDerivAt (x := x).pow 2).const_mul (1 / 2 : ℝ)).add
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ).hasFDerivAt (x := x).pow 2).const_mul (2 : ℝ))
  refine hd.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, ceDiag,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma ceQuad_contDiff : ContDiff ℝ 2 ceQuad :=
  (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).const_smul
    (1 / 2 : ℝ)).add (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ).contDiff.pow 2).const_smul (2 : ℝ))

private lemma ceQuad_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ceQuad x = ceDiag.toEuclideanLin x := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (ceDiag.toEuclideanLin x) =
      innerSL ℝ (ceDiag.toEuclideanLin x) := by ext w; simp
  exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ ceQuad_hasFDerivAt x)).gradient

private lemma ceQuad_hessian (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix ceQuad x = ceDiag := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (innerSL ℝ).comp ceDiag.toEuclideanLin.toContinuousLinearMap
  have hfderiv : fderiv ℝ ceQuad = fun z ↦ L z := funext fun z ↦ (ceQuad_hasFDerivAt z).fderiv
  ext j k
  rw [Optimization.hessianMatrix_apply, hfderiv, L.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ceDiag,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    EuclideanSpace.single, PiLp.single_apply, Matrix.diagonal_apply]
  fin_cases j <;> fin_cases k <;> simp

private lemma scaledProx_zero_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {η : ℝ} (hη : 0 < η) (z : EuclideanSpace ℝ ι) :
    scaledProx B η (fun _ ↦ (0 : EReal)) z = z := by
  have hprop : TauCeti.IsProper (fun _ : EuclideanSpace ℝ ι ↦ (0 : EReal)) :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (0 : EReal) ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢; nlinarith
  have hmem : (η⁻¹ • B).toEuclideanLin (z - z) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun _ ↦ (0 : EReal)) z := by
    rw [sub_self, map_zero, TauCeti.mem_subdifferential_iff]
    exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun _ ↦ by simp⟩
  rw [scaledProx_def]
  exact ((TauCeti.eq_variableMetricProx_iff_mem_subdifferential (hB.smul (inv_pos.2 hη))
    hprop hconv continuous_const.lowerSemicontinuous).2 hmem).symm

/-- Counterexample showing that the literal statement of the generalized convergence theorem
without the step-size bound `η ≤ m₁ / L` fails: on `f(x) = (1/2) x₀² + 2 x₁²` (`μ = 1, L = 4`),
`h = 0`, `r = 6`, `η = 1`, `A = 1`, `m₁ = 1`, `m₂ = 4`, `v_k = ∇f(x_k)`, `a = b = c = 0`,
`γ = 1`, `ξ_k = 0`, `B_k = 1` (`k < 6`), `B_k = 4 • 1` (`k ≥ 6`, agreeing with
`Optimization.lbfgsCompact` at `k = 6`), every stated hypothesis holds while the claimed bound
at `k = 6` fails (`3645 / 1024 < 4251528`). -/
theorem not_thm2_without_stepsize_bound :
    let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * x.ofLp 0 ^ 2 + 2 * x.ofLp 1 ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ (0 : EReal)
    let μP : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
    let B : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k _ ↦ if k < 6 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (4 : ℝ) • 1
    let x : ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ if k ≤ 6 then WithLp.toLp 2 ![0, (-3 : ℝ) ^ k] else 0
    let v : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ gradient (avgObj f_comp) (x k ω)
    let ξ : ℕ → Unit → ℝ := fun _ _ ↦ 0
    let xBar₁ : EuclideanSpace ℝ (Fin 2) := (6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()
    let s₁ : Fin 2 → ℝ := xBar₁.ofLp
    let y₁ : Fin 2 → ℝ := Optimization.hessianMatrix (avgObj f_comp) xBar₁ *ᵥ s₁
    let σ₀ : ℝ := Optimization.lbfgsInitScale s₁ y₁
    let ρ : ℝ :=
      max (1 - (1 : ℝ) * 1 / 4) (2 * 0 * Real.sqrt 4 / (1 * 1 * Real.sqrt 1) + 1 - 1)
    HasBoundedSubsampleHessian f_comp 1 4 ∧
      TauCeti.IsProper h ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | h p.1 ≤ p.2} ∧
      LowerSemicontinuous h ∧ IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 ∧
      HasVarianceReducedGrad μP ℱ (avgObj f_comp) (gradient (avgObj f_comp)) h 0 x v ξ 0 0 0 1 ∧
      (∀ k ω, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B k ω ∧
        B k ω ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ k ω, ¬(6 ∣ k + 1) → B (k + 1) ω = B k ω) ∧
      (∀ k, StronglyMeasurable[ℱ k] (B k)) ∧
      (∀ k ω, x (k + 1) ω = scaledProx (B k ω) 1 h
        (x k ω - (1 : ℝ) • (B k ω)⁻¹.toEuclideanLin (v k ω))) ∧
      B 6 () = Optimization.lbfgsCompact σ₀ ![s₁] ![y₁] ∧
      (0 < ρ ∧ ρ < 1 ∧ (2 * 0 * Real.sqrt 4 / (1 * Real.sqrt 1) + 1 * 0) * 1 ≤ 2 * ρ ∧
        ((4 : ℝ) / 1) ^ (1 / (6 : ℝ)) * ρ < 1) ∧
      (((4 : ℝ) / 1) * ρ ^ 6) ^ (6 / 6) *
          ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP <
        ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 6 ω) (x 6 ω) (ξ 6 ω) ∂μP := by
  dsimp only
  let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ ceQuad
  let h : EuclideanSpace ℝ (Fin 2) → EReal := fun _ ↦ (0 : EReal)
  let μP : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  let B : ℕ → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k _ ↦ if k < 6 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (4 : ℝ) • 1
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 2) :=
    fun k _ ↦ if k ≤ 6 then WithLp.toLp 2 ![0, (-3 : ℝ) ^ k] else 0
  let v : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ gradient (avgObj f_comp) (x k ω)
  let ξ : ℕ → Unit → ℝ := fun _ _ ↦ 0
  have havg_eq : avgObj f_comp = ceQuad := funext fun z ↦ by simp [avgObj_def, f_comp]
  have hsub_eq : ∀ S : Finset (Fin 1), S.Nonempty → subsampleObj f_comp S = ceQuad := fun S hS ↦ by
    have hS1 : S = {0} := by
      ext i; rw [Fin.eq_zero i]
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ by
        obtain ⟨j, hj⟩ := hS; rwa [Fin.eq_zero j] at hj⟩
    rw [hS1]; exact funext fun z ↦ subsampleObj_singleton f_comp 0 z
  have hH : HasBoundedSubsampleHessian f_comp 1 4 := by
    refine hasBoundedSubsampleHessian_iff.2 ⟨zero_lt_one, by norm_num, fun _ ↦ ceQuad_contDiff,
      fun S hS z ↦ ?_⟩
    rw [hsub_eq S hS, ceQuad_hessian, Matrix.le_iff, Matrix.le_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsym1 : (ceDiag - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ceDiag])
    have hsym2 : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ceDiag).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ceDiag])
    refine ⟨⟨hsym1, fun u ↦ ?_⟩, ⟨hsym2, fun u ↦ ?_⟩⟩ <;>
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ceDiag,
        dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | h p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢; nlinarith
  have hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 := fun z _ ↦ by
    change compositeObj (avgObj f_comp) h 0 ≤ compositeObj (avgObj f_comp) h z
    rw [compositeObj_def, compositeObj_def, havg_eq]
    simp only [h, add_zero, EReal.coe_le_coe_iff, ceQuad, WithLp.ofLp_zero, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
  have htop_meas : ∀ {E : Type} [TopologicalSpace E] (g : Unit → E) (k : ℕ),
      StronglyMeasurable[ℱ k] g := fun g _ ↦ by
    rw [show g = fun _ ↦ g () from funext fun ω ↦ by cases ω; rfl]; exact stronglyMeasurable_const
  have hvr : HasVarianceReducedGrad μP ℱ (avgObj f_comp) (gradient (avgObj f_comp)) h 0
      x v ξ 0 0 0 1 := by
    refine hasVarianceReducedGrad_iff.2 ⟨le_rfl, le_rfl, le_rfl, zero_lt_one, le_rfl,
      fun _ _ ↦ le_rfl, fun k ↦ ⟨htop_meas (x k) k, htop_meas (ξ k) k⟩,
      fun k ↦ ⟨integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp),
        integrable_dirac (by simp), integrable_dirac (by simp)⟩,
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k) (htop_meas (v k) k)
          (integrable_dirac (by simp))],
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k)
          (htop_meas (fun ω ↦ ‖v k ω - gradient (avgObj f_comp) (x k ω)‖ ^ 2) k)
          (integrable_dirac (by simp))]; simp [v, ξ],
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k) (htop_meas (ξ (k + 1)) k)
          (integrable_dirac (by simp))]; simp [ξ]⟩
  have hB_bounds : ∀ k ω, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ B k ω ∧
      B k ω ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k _ ↦ by
    have h14 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (4 : ℝ) • 1 := by
      rw [Matrix.le_iff, show (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • 1 =
        (3 : ℝ) • 1 by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num]
      exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
    have h1_4 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (4 : ℝ) • 1 := by simpa only [one_smul] using h14
    dsimp only [B]; split_ifs
    · exact ⟨by simp, h1_4⟩
    · exact ⟨h14, le_rfl⟩
  have hB_const : ∀ k ω, ¬(6 ∣ k + 1) → B (k + 1) ω = B k ω := fun k _ hd ↦ by
    dsimp only [B]; split_ifs with h1 h2 h2
    · rfl
    · omega
    · exact absurd (show 6 ∣ k + 1 by omega) hd
    · rfl
  have hstep : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) 1 h
      (x k ω - (1 : ℝ) • (B k ω)⁻¹.toEuclideanLin (v k ω)) := fun k ω ↦ by
    rw [scaledProx_zero_eq_self (Matrix.posDef_of_smul_one_le zero_lt_one (hB_bounds k ω).1)
      zero_lt_one, one_smul]
    simp only [v, havg_eq, ceQuad_gradient, B, x]
    by_cases hk : k < 6
    · simp only [hk, show k + 1 ≤ 6 by omega, show k ≤ 6 by omega, ↓reduceIte, inv_one,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      ext i; fin_cases i
      · simp [ceDiag, Matrix.mulVec_diagonal]
      · simp [ceDiag, Matrix.mulVec_diagonal, pow_succ]; ring
    · have hinv4 : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (4 : ℝ)⁻¹ • 1 :=
        Matrix.inv_eq_right_inv (by simp [smul_smul])
      by_cases hk6 : k = 6
      · subst hk6
        simp only [lt_self_iff_false, ↓reduceIte, le_refl, show ¬(7 ≤ 6) by omega, hinv4]
        ext i; fin_cases i <;>
          simp [ceDiag, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      · simp only [hk, show ¬(k + 1 ≤ 6) by omega, show ¬(k ≤ 6) by omega, ↓reduceIte,
          map_zero, sub_self]
  have hlbfgs : B 6 () = Optimization.lbfgsCompact
      (Optimization.lbfgsInitScale (((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()).ofLp)
        (Optimization.hessianMatrix (avgObj f_comp) ((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()) *ᵥ
          ((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()).ofLp))
      ![((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()).ofLp]
      ![Optimization.hessianMatrix (avgObj f_comp) ((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()) *ᵥ
          ((6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()).ofLp] := by
    set xBar₁ := (6 : ℝ)⁻¹ • ∑ j ∈ Finset.Icc 1 6, x j ()
    have hxBar₁ : xBar₁.ofLp = ![0, (91 : ℝ)] := by
      have hsum : (∑ j ∈ Finset.Icc 1 6, x j ()).ofLp = ![0, (546 : ℝ)] := by
        ext i
        fin_cases i <;> simp [x, Finset.sum_Icc_succ_top]
        norm_num
      ext i
      fin_cases i <;> simp [xBar₁, hsum]
      norm_num
    set s₁ := xBar₁.ofLp; set y₁ := Optimization.hessianMatrix (avgObj f_comp) xBar₁ *ᵥ s₁
    have hy₁ : y₁ = ![0, (364 : ℝ)] := by
      rw [show y₁ = ceDiag *ᵥ s₁ by simp only [y₁, havg_eq, ceQuad_hessian], hxBar₁]
      ext i
      fin_cases i <;> simp [ceDiag, Matrix.mulVec_diagonal]
      norm_num
    have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by
      have := congr_fun h0 1; rw [hxBar₁] at this; norm_num at this
    have hys₁ : 0 < y₁ ⬝ᵥ s₁ := by rw [hy₁, hxBar₁, dotProduct, Fin.sum_univ_two]; norm_num
    have hσ₀ : Optimization.lbfgsInitScale s₁ y₁ = 4 := by
      rw [Optimization.lbfgsInitScale_def, hy₁, hxBar₁, dotProduct, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
    rw [hσ₀, Optimization.lbfgsCompact_eq_lbfgsPrimal (by norm_num)
      (fun j ↦ by rw [Fin.eq_zero j]; exact hs₁_ne)
      (fun j ↦ by rw [Fin.eq_zero j]; exact hys₁),
      Optimization.lbfgsPrimal_succ, Optimization.lbfgsPrimal_zero]
    change B 6 () = Optimization.bfgsUpdate ((4 : ℝ) • 1) s₁ y₁
    rw [Optimization.bfgsUpdate_def]
    have hBs : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ s₁ = y₁ := by
      rw [hxBar₁, hy₁, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      fin_cases i <;> simp
      norm_num
    rw [hBs, dotProduct_comm s₁ y₁, sub_add_cancel]; simp [B]
  have hρ_eq : max (1 - (1 : ℝ) * 1 / 4) (2 * 0 * Real.sqrt 4 / (1 * 1 * Real.sqrt 1) + 1 - 1) =
      (3 / 4 : ℝ) := by norm_num
  have hcontr : ((4 : ℝ) / 1) ^ (1 / (6 : ℝ)) * (3 / 4 : ℝ) < 1 := by
    have hpow6 : (((4 : ℝ) / 1) ^ (1 / (6 : ℝ)) * (3 / 4 : ℝ)) ^ 6 < 1 ^ 6 := by
      rw [mul_pow, ← Real.rpow_natCast (((4 : ℝ) / 1) ^ (1 / (6 : ℝ))) 6,
        ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hge; push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ zero_le_one hge 6) hpow6
  have hV0 : ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP = 5 := by
    rw [integral_dirac]; simp only [vrLyapunov_def, B, x, ξ, havg_eq, h, compositeObj_def,
      add_zero, EReal.toReal_coe, mul_zero]
    rw [show (if (0 : ℕ) < 6 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (4 : ℝ) • 1) = 1 by simp,
      show (if (0 : ℕ) ≤ 6 then WithLp.toLp 2 ![0, (-3 : ℝ) ^ 0] else 0) =
        WithLp.toLp 2 ![0, 1] by simp, sub_zero, Matrix.weightedNorm_one,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [ceQuad]; norm_num
  have hV6 : ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 6 ω) (x 6 ω) (ξ 6 ω) ∂μP = 4251528 := by
    rw [integral_dirac]; simp only [vrLyapunov_def, B, x, ξ, havg_eq, h, compositeObj_def,
      add_zero, EReal.toReal_coe, mul_zero]
    rw [show (if (6 : ℕ) < 6 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else (4 : ℝ) • 1) =
        (4 : ℝ) • 1 by simp,
      show (if (6 : ℕ) ≤ 6 then WithLp.toLp 2 ![0, (-3 : ℝ) ^ 6] else 0) =
        WithLp.toLp 2 ![0, 729] by norm_num, sub_zero,
      Matrix.weightedNorm_sq_of_posSemidef (Matrix.PosDef.one.posSemidef.smul (by norm_num))]
    simp only [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      ceQuad]
    norm_num
  have hfail : (((4 : ℝ) / 1) * (3 / 4 : ℝ) ^ 6) ^ (6 / 6) * 5 < 4251528 := by norm_num
  refine ⟨hH, hh_prop, hh_conv, continuous_const.lowerSemicontinuous, hmin, hvr, hB_bounds,
    hB_const, fun k ↦ htop_meas (B k) k, hstep, hlbfgs, ?_, ?_⟩
  · rw [hρ_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hcontr⟩
  · change (((4 : ℝ) / 1) *
        max (1 - (1 : ℝ) * 1 / 4) (2 * 0 * Real.sqrt 4 / (1 * 1 * Real.sqrt 1) + 1 - 1) ^ 6) ^
          (6 / 6) *
        ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 0 ω) (x 0 ω) (ξ 0 ω) ∂μP <
      ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 1 (B 6 ω) (x 6 ω) (ξ 6 ω) ∂μP
    rw [hρ_eq, hV0, hV6]; exact hfail

private def cePhiQuad (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * x.ofLp 0 ^ 2

private lemma cePhiQuad_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cePhiQuad (innerSL ℝ x) x := by
  have hd := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
    ℝ).hasFDerivAt (x := x).pow 2).const_mul (1 / 2 : ℝ)
  refine hd.congr_fderiv ?_
  ext u
  simp only [smul_apply, EuclideanSpace.proj, PiLp.proj_apply, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

private lemma cePhiQuad_contDiff : ContDiff ℝ 2 cePhiQuad :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2).const_smul
    (1 / 2 : ℝ)

private lemma cePhiQuad_hessian (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMatrix cePhiQuad x = 1 := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := innerSL ℝ
  have hfderiv : fderiv ℝ cePhiQuad = fun z ↦ L z :=
    funext fun z ↦ (cePhiQuad_hasFDerivAt z).fderiv
  ext j k
  rw [Optimization.hessianMatrix_apply, hfderiv, L.fderiv]
  fin_cases j
  fin_cases k
  change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ = 1
  simp

/-- Counterexample showing that writing `φ₀`
(`‖x₀ - x*‖_{B₀}² + A η² (F(w₀) - F*) + 2 η (F(x₀) - F*)`) instead of `V₀` on the right-hand side
of Theorem 4.10 (`arxiv.tex` already uses `V₀`, whereas an earlier manuscript
draft printed `φ₀`) fails even when the step-size bound
`η ≤ m₁ / L` holds: on `f(x) = (1/2) x₀²` (`μ = L = 1`), `h = 0`, `m₁ = m₂ = 1`, `B_k = 1`,
`r = 1`, `A = 1`, `η = 1 / 2 ≤ m₁ / L = 1`, `x_k = w_0 = 0 = x*`, `v_k = ∇f(x_k) = 0`, and
`ξ_k = (1 / 2) ^ k` (`a = b = c = 0`, `γ = 1 / 2`, `ρ = 1 / 2`), every hypothesis holds while
`φ₀ = 0 < 1 / 8 = ∫ V_1`. -/
theorem not_thm2_with_phi0_rhs :
    let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x.ofLp 0 ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
    let μP : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
      Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
    let B : ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let v : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ gradient (avgObj f_comp) (x k ω)
    let ξ : ℕ → Unit → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ k
    let ρ : ℝ :=
      max (1 - (1 / 2 : ℝ) * 1 / 1) (2 * 0 * Real.sqrt 1 / (1 * 1 * Real.sqrt 1) + 1 - 1 / 2)
    let phi₀ : Unit → ℝ := fun ω ↦ vrLyapunov (avgObj f_comp) h 0 1 (1 / 2) (B 0 ω) (x 0 ω)
      ((compositeObj (avgObj f_comp) h (x 0 ω)).toReal -
        (compositeObj (avgObj f_comp) h 0).toReal)
    HasBoundedSubsampleHessian f_comp 1 1 ∧
      TauCeti.IsProper h ∧ Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} ∧
      LowerSemicontinuous h ∧ IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 ∧
      HasVarianceReducedGrad μP ℱ (avgObj f_comp) (gradient (avgObj f_comp)) h 0
        x v ξ 0 0 0 (1 / 2) ∧
      (∀ k ω, (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ B k ω ∧
        B k ω ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ k ω, ¬(1 ∣ k + 1) → B (k + 1) ω = B k ω) ∧
      (∀ k, StronglyMeasurable[ℱ k] (B k)) ∧
      (∀ k ω, x (k + 1) ω = scaledProx (B k ω) (1 / 2) h
        (x k ω - (1 / 2 : ℝ) • (B k ω)⁻¹.toEuclideanLin (v k ω))) ∧
      ((1 / 2 : ℝ) ≤ 1 / 1 ∧ 0 < ρ ∧ ρ < 1 ∧
        (2 * 0 * Real.sqrt 1 / (1 * Real.sqrt 1) + 1 * 0) * (1 / 2) ≤ 2 * ρ ∧
        ((1 : ℝ) / 1) ^ (1 / (1 : ℝ)) * ρ < 1) ∧
      (((1 : ℝ) / 1) * ρ ^ 1) ^ (1 / 1) * ∫ ω, phi₀ ω ∂μP <
        ∫ ω, vrLyapunov (avgObj f_comp) h 0 1 (1 / 2) (B 1 ω) (x 1 ω) (ξ 1 ω) ∂μP := by
  dsimp only
  let f_comp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ cePhiQuad
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ (0 : EReal)
  let μP : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  let B : ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let v : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ gradient (avgObj f_comp) (x k ω)
  let ξ : ℕ → Unit → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ k
  have havg_eq : avgObj f_comp = cePhiQuad := funext fun z ↦ by simp [avgObj_def, f_comp]
  have hsub_eq : ∀ S : Finset (Fin 1), S.Nonempty → subsampleObj f_comp S = cePhiQuad :=
    fun S hS ↦ by
      have hS1 : S = {0} := by
        ext i; rw [Fin.eq_zero i]
        exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ by
          obtain ⟨j, hj⟩ := hS; rwa [Fin.eq_zero j] at hj⟩
      rw [hS1]; exact funext fun z ↦ subsampleObj_singleton f_comp 0 z
  have hH : HasBoundedSubsampleHessian f_comp 1 1 := by
    refine hasBoundedSubsampleHessian_iff.2 ⟨zero_lt_one, zero_lt_one, fun _ ↦ cePhiQuad_contDiff,
      fun S hS z ↦ ?_⟩
    rw [hsub_eq S hS, cePhiQuad_hessian, one_smul]
    exact ⟨le_rfl, le_rfl⟩
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩
  have hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    nlinarith
  have hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ 0 := fun z _ ↦ by
    change compositeObj (avgObj f_comp) h 0 ≤ compositeObj (avgObj f_comp) h z
    rw [compositeObj_def, compositeObj_def, havg_eq]
    simp only [h, add_zero, EReal.coe_le_coe_iff, cePhiQuad, WithLp.ofLp_zero, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hgrad0 : gradient cePhiQuad 0 = 0 := by
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) 0 = innerSL ℝ 0 := by
      ext w; simp
    exact (hasGradientAt_iff_hasFDerivAt.2 (hdual ▸ cePhiQuad_hasFDerivAt 0)).gradient
  have htop_meas : ∀ {E : Type} [TopologicalSpace E] (g : Unit → E) (k : ℕ),
      StronglyMeasurable[ℱ k] g := fun g _ ↦ by
    rw [show g = fun _ ↦ g () from funext fun ω ↦ by cases ω; rfl]
    exact stronglyMeasurable_const
  have hvr : HasVarianceReducedGrad μP ℱ (avgObj f_comp) (gradient (avgObj f_comp)) h 0
      x v ξ 0 0 0 (1 / 2) := by
    refine hasVarianceReducedGrad_iff.2 ⟨le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
      fun k _ ↦ by positivity, fun k ↦ ⟨htop_meas (x k) k, htop_meas (ξ k) k⟩,
      fun k ↦ ⟨integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp),
        integrable_dirac (by simp), integrable_dirac (by simp)⟩,
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k) (htop_meas (v k) k)
          (integrable_dirac (by simp))],
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k)
          (htop_meas (fun ω ↦ ‖v k ω - gradient (avgObj f_comp) (x k ω)‖ ^ 2) k)
          (integrable_dirac (by simp))]
        simp [v],
      fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [condExp_of_stronglyMeasurable (ℱ.le k) (htop_meas (ξ (k + 1)) k)
          (integrable_dirac (by simp))]
        simp only [ξ, pow_succ]
        linarith⟩
  have hstep : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) (1 / 2) h
      (x k ω - (1 / 2 : ℝ) • (B k ω)⁻¹.toEuclideanLin (v k ω)) := fun k ω ↦ by
    rw [scaledProx_zero_eq_self Matrix.PosDef.one (by norm_num)]
    simp [x, v, havg_eq, hgrad0]
  have hρ_eq : max (1 - (1 / 2 : ℝ) * 1 / 1)
      (2 * 0 * Real.sqrt 1 / (1 * 1 * Real.sqrt 1) + 1 - 1 / 2) = (1 / 2 : ℝ) := by norm_num
  refine ⟨hH, hh_prop, hh_conv, continuous_const.lowerSemicontinuous, hmin, hvr,
    fun _ _ ↦ ⟨by simp, by simp⟩, fun _ _ _ ↦ rfl, fun k ↦ htop_meas (B k) k,
    hstep, ?_, ?_⟩
  · rw [hρ_eq]; norm_num
  · rw [integral_dirac, integral_dirac]
    simp only [vrLyapunov_def, compositeObj_def, add_zero, sub_self,
      Matrix.weightedNorm_one, norm_zero]
    norm_num

end Counterexample

/-! ### 6. Reusable Finite-Sum Variance and Independent Conditional-Expectation Helpers -/

section ProbabilityHelpers

/-- Deterministic finite-sum variance identity on an inner product space:
`n⁻¹ ∑_i ‖u i - ū‖² = n⁻¹ ∑_i ‖u i‖² - ‖ū‖²` where `ū = n⁻¹ • ∑_j u j`. -/
theorem avg_norm_sub_avg_sq {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - (n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 - ‖(n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 := by
  set m : E := (n : ℝ)⁻¹ • ∑ j : Fin n, u j
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsum : ∑ i : Fin n, ‖u i - m‖ ^ 2 =
      ∑ i : Fin n, ‖u i‖ ^ 2 - 2 * ⟪∑ i : Fin n, u i, m⟫_ℝ + (n : ℝ) * ‖m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinner : (n : ℝ)⁻¹ * ⟪∑ i : Fin n, u i, m⟫_ℝ = ‖m‖ ^ 2 := by
    rw [← real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hsum, mul_add, mul_sub, show (n : ℝ)⁻¹ * (2 * ⟪∑ i : Fin n, u i, m⟫_ℝ) =
      2 * ((n : ℝ)⁻¹ * ⟪∑ i : Fin n, u i, m⟫_ℝ) by ring,
    hinner, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]; ring

/-- Deterministic finite-sum second-moment bound: `n⁻¹ ∑_i ‖u i - ū‖² ≤ n⁻¹ ∑_i ‖u i‖²`. -/
theorem avg_norm_sub_avg_sq_le {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - (n : ℝ)⁻¹ • ∑ j : Fin n, u j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
  rw [avg_norm_sub_avg_sq]; linarith [sq_nonneg ‖(n : ℝ)⁻¹ • ∑ j : Fin n, u j‖]

private lemma condExp_indicator_of_indep {Ω E : Type*} {m₁ m mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm₁ : m₁ ≤ mΩ) (hm : m ≤ mΩ) (hind : Indep m₁ m μP)
    {A : Set Ω} (hA : MeasurableSet[m₁] A) {Y : Ω → E}
    (hY_meas : StronglyMeasurable[m] Y) (hY_int : Integrable Y μP) :
    μP[A.indicator Y | m] =ᵐ[μP] fun ω ↦ μP.real A • Y ω := by
  have heq : A.indicator Y = (A.indicator (fun _ ↦ (1 : ℝ))) • Y := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have hind_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μP :=
    (integrable_const (1 : ℝ)).indicator (hm₁ A hA)
  have hprod_int : Integrable ((A.indicator (fun _ ↦ (1 : ℝ))) • Y) μP :=
    heq ▸ hY_int.indicator (hm₁ A hA)
  have hpull := condExp_smul_of_aestronglyMeasurable_right hind_int hprod_int
    hY_meas.aestronglyMeasurable
  have hindep := condExp_indep_eq hm₁ hm
    ((stronglyMeasurable_const : StronglyMeasurable[m₁] (fun _ : Ω ↦ (1 : ℝ))).indicator hA) hind
  rw [heq]
  filter_upwards [hpull, hindep] with ω h1 h2
  change μP[(A.indicator fun _ ↦ (1 : ℝ)) • Y | m] ω = μP.real A • Y ω
  rw [h1]
  change μP[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω • Y ω = μP.real A • Y ω
  rw [h2]
  change (∫ x, A.indicator (1 : Ω → ℝ) x ∂μP) • Y ω = μP.real A • Y ω
  rw [integral_indicator_one (hm₁ A hA)]

/-- Conditional expectation of `ω ↦ g (i ω) ω` for an `m`-independent uniform index
`i : Ω → Fin n` and `m`-measurable integrable branches `g : Fin n → Ω → E`:
`μP[fun ω ↦ g (i ω) ω | m] =ᵐ fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω`. -/
theorem condExp_indep_uniform {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (hm : m ≤ mΩ) {i : Ω → Fin n} (hi : Measurable i)
    (hind : Indep (MeasurableSpace.comap i inferInstance) m μP)
    (hunif : ∀ j : Fin n, μP (i ⁻¹' {j}) = (n : ENNReal)⁻¹)
    {g : Fin n → Ω → E} (hg_meas : ∀ j, StronglyMeasurable[m] (g j))
    (hg_int : ∀ j, Integrable (g j) μP) :
    μP[fun ω ↦ g (i ω) ω | m] =ᵐ[μP] fun ω ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω := by
  have hdecomp : (fun ω ↦ g (i ω) ω) =
      ∑ j : Fin n, (i ⁻¹' ({j} : Set (Fin n))).indicator (g j) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (i ω)]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ (i ω)) h
  have hsum := condExp_finsetSum (s := Finset.univ)
    (fun j _ ↦ (hg_int j).indicator (hi (measurableSet_singleton j))) m
  have hall : ∀ᵐ ω ∂μP, ∀ j : Fin n,
      μP[(i ⁻¹' ({j} : Set (Fin n))).indicator (g j) | m] ω = (n : ℝ)⁻¹ • g j ω :=
    ae_all_iff.2 fun j ↦ by
      filter_upwards [condExp_indicator_of_indep hi.comap_le hm hind
        ⟨{j}, measurableSet_singleton j, rfl⟩ (hg_meas j) (hg_int j)] with ω hω
      rw [hω, Measure.real, hunif j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hdecomp]
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ h2 j

/-- Conditional expectation of a Bernoulli-gated random variable `if b ω then Y ω else Z ω` for an
`m`-independent `b : Ω → Bool` with `μP (b ⁻¹' {true}) = ENNReal.ofReal p` (`0 ≤ p`):
`μP[fun ω ↦ if b ω then Y ω else Z ω | m] =ᵐ fun ω ↦ p * Y ω + (1 - p) * Z ω`. -/
theorem condExp_indep_bernoulli {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (hm : m ≤ mΩ) {b : Ω → Bool} (hb : Measurable b)
    (hind : Indep (MeasurableSpace.comap b inferInstance) m μP)
    {p : ℝ} (hp0 : 0 ≤ p) (hprob : μP (b ⁻¹' {true}) = ENNReal.ofReal p)
    {Y Z : Ω → ℝ} (hY_meas : StronglyMeasurable[m] Y) (hZ_meas : StronglyMeasurable[m] Z)
    (hY_int : Integrable Y μP) (hZ_int : Integrable Z μP) :
    μP[fun ω ↦ if b ω then Y ω else Z ω | m] =ᵐ[μP] fun ω ↦ p * Y ω + (1 - p) * Z ω := by
  have hdecomp : (fun ω ↦ if b ω then Y ω else Z ω) =
      (b ⁻¹' {true}).indicator Y + (b ⁻¹' {false}).indicator Z := by
    ext ω; cases h : b ω <;> simp [h]
  have hreal_t : μP.real (b ⁻¹' {true}) = p := by
    rw [Measure.real, hprob, ENNReal.toReal_ofReal hp0]
  have hreal_f : μP.real (b ⁻¹' {false}) = 1 - p := by
    rw [show b ⁻¹' {false} = (b ⁻¹' {true})ᶜ by ext ω; cases h : b ω <;> simp [h],
      probReal_compl_eq_one_sub (hb (measurableSet_singleton true)), hreal_t]
  have hadd := condExp_add (hY_int.indicator (hb (measurableSet_singleton true)))
    (hZ_int.indicator (hb (measurableSet_singleton false))) m
  have ht := condExp_indicator_of_indep hb.comap_le hm hind
    ⟨{true}, measurableSet_singleton true, rfl⟩ hY_meas hY_int
  have hf := condExp_indicator_of_indep hb.comap_le hm hind
    ⟨{false}, measurableSet_singleton false, rfl⟩ hZ_meas hZ_int
  rw [hdecomp]
  filter_upwards [hadd, ht, hf] with ω h1 h2 h3
  simp only [Pi.add_apply] at h1; rw [h1, h2, h3, hreal_t, hreal_f, smul_eq_mul, smul_eq_mul]

end ProbabilityHelpers

end Papers.arxiv_2409_16971
