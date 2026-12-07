module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Liu, "Numerical Ergodicity of
   Stochastic Allen--Cahn Equation driven by Multiplicative White Noise", arXiv:2408.02935v2,
   https://arxiv.org/abs/2408.02935v2, DOI: https://doi.org/10.4208/cmr.2024-0042. Original paper
   copyright (c) 2024-2025 Zhihui Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02935.Defs
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.Composition.Power
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Solvability of the DIEG Scheme and Markov Chain Preliminaries (`arXiv:2408.02935v2`)

Formalizes Section 2.2 (Lemma 2.1, eqs. (DIEG), (2.14), (2.15), (2.17), (2.18), and (2.19)) and
Section 2.3 (eqs. (2.20) and (2.21)) of Zhihui Liu, *"Numerical Ergodicity of Stochastic Allen--Cahn
Equation driven by Multiplicative White Noise"* (`arXiv:2408.02935v2`):

1. **Strong monotonicity, bijectivity, and open-mapping property of $\hat F$** (Section 2.2,
   Lemma 2.1):
   - Exact inner product expansion `inner_sub_implicitDriftOp_eq` and strong monotonicity estimate
     `inner_sub_implicitDriftOp_ge` with modulus $C_0 = 1 + \tau(\lambda_1 - K_1) =
     1 - (K_1 - \lambda_1)\tau$.
   - Lower Lipschitz bound `norm_sub_implicitDriftOp_ge` (eq. (2.18)).
   - Injectivity `injective_implicitDriftOp`, Minty surjectivity `surjective_implicitDriftOp`,
     and bijectivity `bijective_implicitDriftOp` whenever $(K_1 - \lambda_1)\tau < 1$ (under the
     necessary continuity guard `Continuous f`).
   - Ball inclusions `ball_subset_image_implicitDriftOp` and
     `ball_subset_image_div_implicitDriftOp` (eq. (2.19)), open-mapping
     theorem `isOpenMap_implicitDriftOp`, and homeomorphism packaging `implicitDriftHomeomorph`.
   - Equivalence of the one-step (DIEG) scheme with $\hat F(X^N_{j+1}) = X^N_j + \eta_j$
     (eq. (2.17)), unique pathwise solvability `existsUnique_dieg_step`, counterexample
     `lemma2_1_counterexample_discontinuous_drift` showing continuity of $f$ is indispensable,
     equivalence with the one-step mild form `dieg_step_iff_mild_step` (eq. (2.14)), and the
     $j$-step iterated mild sum `dieg_iterated_mild_sum` (eq. (2.15)).
2. **DIEG Markov transition kernel, semigroup, invariant measures, and ergodicity** (Section 2.3):
   - One-step explicit Gaussian distribution `diegStepGaussian` with mean $x$ and covariance
     $\tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$, and its positive definiteness
     `posDef_smul_galerkinDiffusionCov` under Assumption 2.2.
   - DIEG Markov transition kernel `diegTransitionKernel` (eq. (2.20)), its
     `IsMarkovKernel` instance, and the image representation
     `diegTransitionKernel_apply_measurableSet` (eq. (3.5)).
   - $n$-step Markov semigroup `diegMarkovSemigroup`, path-law expectation representation via
     `TauCeti.Probability.markovChainLaw`, invariant probability measure characterizations,
     Cesàro $L^2(\mu)$ ergodic limit `HasCesaroL2ErgodicLimit` (eq. (2.21)),
     `IsErgodicInvariantMeasure`, and `IsUniquelyErgodicKernel` (proving that a unique invariant
     probability measure is automatically ergodic).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2408_02935

/-! ### 1. Section 2.2 — Lemma 2.1: Bijectivity and Openness of $\hat F$ -/

/-- Difference expansion for the implicit drift operator $\hat F$:
$\hat F(x) - \hat F(y) = (x - y) - \tau \Delta_N(x - y) -
\tau (\mathcal{P}_N F(x) - \mathcal{P}_N F(y))$. -/
theorem implicitDriftOp_sub (f : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x y : GalerkinSpace N) :
    implicitDriftOp f τ x - implicitDriftOp f τ y =
      (x - y) - τ • galerkinLaplacian (x - y) -
        τ • (projNemytskiiDrift f x - projNemytskiiDrift f y) := by
  rw [implicitDriftOp_def, implicitDriftOp_def, galerkinLaplacian_sub, smul_sub, smul_sub]
  abel

/-- Inner product expansion for $\hat F(x) - \hat F(y)$ against $x - y$ (Section 2.2,
lines 340–342):
$\langle \hat F(x) - \hat F(y), x - y \rangle = \|x - y\|^2 + \tau \|\nabla(x - y)\|^2 -
\tau \, {}_1\langle x - y, \mathcal{P}_N F(x) - \mathcal{P}_N F(y) \rangle_{-1}$. -/
theorem inner_sub_implicitDriftOp_eq (f : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x y : GalerkinSpace N) :
    ⟪implicitDriftOp f τ x - implicitDriftOp f τ y, x - y⟫_ℝ =
      ‖x - y‖ ^ 2 + τ * (gradNorm (x - y)) ^ 2 -
        τ * sobolevDualPairing (x - y) (projNemytskiiDrift f x - projNemytskiiDrift f y) := by
  rw [implicitDriftOp_sub, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_left, inner_galerkinLaplacian_self,
    sobolevDualPairing_apply, real_inner_comm (projNemytskiiDrift f x - projNemytskiiDrift f y)]
  ring

/-- Strong monotonicity of $\hat F$ on $V_N$ (Lemma 2.1, lines 340–345):
under the one-sided Lipschitz condition (2.5) and $\tau \ge 0$,
$\langle \hat F(x) - \hat F(y), x - y \rangle \ge (1 + \tau(\lambda_1 - K_1)) \|x - y\|^2$. -/
theorem inner_sub_implicitDriftOp_ge {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (x y : GalerkinSpace N) :
    (1 + τ * (lambdaOne - K₁)) * ‖x - y‖ ^ 2 ≤
      ⟪implicitDriftOp f τ x - implicitDriftOp f τ y, x - y⟫_ℝ := by
  rw [inner_sub_implicitDriftOp_eq]
  have hpoin := mul_le_mul_of_nonneg_left (poincare_ineq (x - y)) hτ
  have hlip := mul_le_mul_of_nonneg_left
    (sobolevDualPairing_sub_projNemytskiiDrift_le hf hmon x y) hτ
  linarith

/-- Symmetric form of strong monotonicity of $\hat F$ with $x - y$ in the first slot:
$\langle x - y, \hat F(x) - \hat F(y) \rangle \ge (1 + \tau(\lambda_1 - K_1)) \|x - y\|^2$. -/
theorem inner_right_sub_implicitDriftOp_ge {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (x y : GalerkinSpace N) :
    (1 + τ * (lambdaOne - K₁)) * ‖x - y‖ ^ 2 ≤
      ⟪x - y, implicitDriftOp f τ x - implicitDriftOp f τ y⟫_ℝ := by
  rw [real_inner_comm]
  exact inner_sub_implicitDriftOp_ge hf hmon hτ x y

/-- Lower Lipschitz estimate (2.18) (Lemma 2.1 lines 350–356):
$\|\hat F(x) - \hat F(y)\| \ge (1 + \tau(\lambda_1 - K_1)) \|x - y\|$ for all $x, y \in V_N$. -/
theorem norm_sub_implicitDriftOp_ge {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (x y : GalerkinSpace N) :
    (1 + τ * (lambdaOne - K₁)) * ‖x - y‖ ≤
      ‖implicitDriftOp f τ x - implicitDriftOp f τ y‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact norm_nonneg _
  · have hmono := inner_sub_implicitDriftOp_ge hf hmon hτ x y
    have hcs := real_inner_le_norm (implicitDriftOp f τ x - implicitDriftOp f τ y) (x - y)
    have hmul : ((1 + τ * (lambdaOne - K₁)) * ‖x - y‖) * ‖x - y‖ ≤
        ‖implicitDriftOp f τ x - implicitDriftOp f τ y‖ * ‖x - y‖ := by
      calc ((1 + τ * (lambdaOne - K₁)) * ‖x - y‖) * ‖x - y‖
          = (1 + τ * (lambdaOne - K₁)) * ‖x - y‖ ^ 2 := by ring
        _ ≤ ⟪implicitDriftOp f τ x - implicitDriftOp f τ y, x - y⟫_ℝ := hmono
        _ ≤ ‖implicitDriftOp f τ x - implicitDriftOp f τ y‖ * ‖x - y‖ := hcs
    exact le_of_mul_le_mul_right hmul hpos

/-- Injectivity of $\hat F : V_N \to V_N$ under $(K_1 - \lambda_1)\tau < 1$
(i.e. $1 + \tau(\lambda_1 - K_1) > 0$). -/
theorem injective_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    Function.Injective (implicitDriftOp f τ (N := N)) := by
  intro x y hxy
  have hle := norm_sub_implicitDriftOp_ge hf hmon hτ x y
  rw [hxy, sub_self, norm_zero] at hle
  have h0 : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hstep
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Surjectivity of $\hat F : V_N \to V_N$ under $(K_1 - \lambda_1)\tau < 1$ (Lemma 2.1,
line 346), proved via Minty's theorem on the continuous monotone operator
$B(x) = C_0^{-1} \hat F(x) - x$ where $C_0 = 1 + \tau(\lambda_1 - K_1) > 0$. -/
theorem surjective_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    Function.Surjective (implicitDriftOp f τ (N := N)) := by
  intro z
  let c : ℝ := 1 + τ * (lambdaOne - K₁)
  have hc : 0 < c := hstep
  let B : GalerkinSpace N → GalerkinSpace N := fun x ↦ c⁻¹ • implicitDriftOp f τ x - x
  have hB_mono : IsMonotoneOperator B := by
    rw [isMonotoneOperator_iff]
    intro x y
    have hsub : B x - B y =
        c⁻¹ • (implicitDriftOp f τ x - implicitDriftOp f τ y) - (x - y) := by
      simp only [B, smul_sub]
      abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg]
    have hge := inner_sub_implicitDriftOp_ge hf hmon hτ x y
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hc.le)
    rwa [inv_mul_cancel_left₀ hc.ne'] at hmul
  have hB_cont : Continuous B :=
    ((continuous_implicitDriftOp hf τ N).const_smul c⁻¹).sub continuous_id
  have hB_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun B) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hB_mono hB_cont
  obtain ⟨x, hx⟩ := hB_max.surjective_id_add (c⁻¹ • z)
  rw [MonotoneOperator.mem_ofFun_iff] at hx
  refine ⟨x, ?_⟩
  have h1 : c⁻¹ • implicitDriftOp f τ x = c⁻¹ • z := by
    have h2 : c⁻¹ • z - x + x = B x + x := congrArg (· + x) hx
    simpa [B, sub_add_cancel] using h2.symm
  have h3 := congrArg (c • ·) h1
  simpa [smul_inv_smul₀ hc.ne'] using h3

/-- **Lemma 2.1 (Part 1: Bijectivity of $\hat F$)** (lines 331–346):
under the one-sided Lipschitz condition (2.5), continuity of $f$,
$(K_1 - \lambda_1)\tau < 1$ (equivalently $1 + \tau(\lambda_1 - K_1) > 0$), and $\tau \ge 0$,
the implicit operator $\hat F : V_N \to V_N$ is bijective. -/
theorem bijective_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    Function.Bijective (implicitDriftOp f τ (N := N)) :=
  ⟨injective_implicitDriftOp hf hmon hτ hstep N,
    surjective_implicitDriftOp hf hmon hτ hstep N⟩

/-- Multiplicative form of the open ball inclusion (2.19) (lines 358–360): for every $x \in V_N$
and $r \in \mathbb{R}$,
$B(\hat F(x), (1 + \tau(\lambda_1 - K_1)) r) \subseteq \hat F(B(x, r))$. -/
theorem ball_subset_image_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (x : GalerkinSpace N) (r : ℝ) :
    Metric.ball (implicitDriftOp f τ x) ((1 + τ * (lambdaOne - K₁)) * r) ⊆
      implicitDriftOp f τ '' Metric.ball x r := by
  intro y hy
  obtain ⟨x', rfl⟩ := surjective_implicitDriftOp hf hmon hτ hstep N y
  refine ⟨x', ?_, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  have hle := norm_sub_implicitDriftOp_ge hf hmon hτ x' x
  exact lt_of_mul_lt_mul_left (hle.trans_lt hy) hstep.le

/-- Quotient form of the open ball inclusion (2.19) (lines 358–360):
$B(\hat F(x), r) \subseteq \hat F(B(x, r / C_0))$ where $C_0 = 1 + \tau(\lambda_1 - K_1) > 0$. -/
theorem ball_subset_image_div_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (x : GalerkinSpace N) (r : ℝ) :
    Metric.ball (implicitDriftOp f τ x) r ⊆
      implicitDriftOp f τ '' Metric.ball x (r / (1 + τ * (lambdaOne - K₁))) := by
  have hr : r = (1 + τ * (lambdaOne - K₁)) * (r / (1 + τ * (lambdaOne - K₁))) :=
    (mul_div_cancel₀ r hstep.ne').symm
  conv_lhs => rw [hr]
  exact ball_subset_image_implicitDriftOp hf hmon hτ hstep x (r / (1 + τ * (lambdaOne - K₁)))

/-- **Lemma 2.1 (Part 2: Open-mapping property of $\hat F$)** (lines 333, 348–364): under condition
(2.5), continuity of $f$, $(K_1 - \lambda_1)\tau < 1$, and $\tau \ge 0$, $\hat F : V_N \to V_N$ is
an open map. -/
theorem isOpenMap_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    IsOpenMap (implicitDriftOp f τ (N := N)) := by
  intro U hU
  rw [Metric.isOpen_iff] at hU ⊢
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨r, hr, hball⟩ := hU x hxU
  refine ⟨(1 + τ * (lambdaOne - K₁)) * r, mul_pos hstep hr, ?_⟩
  exact (ball_subset_image_implicitDriftOp hf hmon hτ hstep x r).trans (Set.image_mono hball)

/-- The implicit drift operator $\hat F : V_N \to V_N$ packaged as a homeomorphism
`GalerkinSpace N ≃ₜ GalerkinSpace N` under $(K_1 - \lambda_1)\tau < 1$ (Lemma 2.1). -/
noncomputable def implicitDriftHomeomorph {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    GalerkinSpace N ≃ₜ GalerkinSpace N where
  toEquiv := Equiv.ofBijective (implicitDriftOp f τ (N := N))
    (bijective_implicitDriftOp hf hmon hτ hstep N)
  continuous_toFun := continuous_implicitDriftOp hf τ N
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    change IsOpen ((Equiv.ofBijective (implicitDriftOp f τ (N := N))
      (bijective_implicitDriftOp hf hmon hτ hstep N)).symm ⁻¹' U)
    rw [← Equiv.image_eq_preimage_symm]
    exact isOpenMap_implicitDriftOp hf hmon hτ hstep N U hU

@[simp]
theorem implicitDriftHomeomorph_apply {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (x : GalerkinSpace N) :
    implicitDriftHomeomorph hf hmon hτ hstep N x = implicitDriftOp f τ x := by rfl

@[simp]
theorem implicitDriftHomeomorph_symm_apply {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (x : GalerkinSpace N) :
    (implicitDriftHomeomorph hf hmon hτ hstep N).symm (implicitDriftOp f τ x) = x :=
  (implicitDriftHomeomorph hf hmon hτ hstep N).symm_apply_apply x

@[simp]
theorem implicitDriftOp_implicitDriftHomeomorph_symm {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (y : GalerkinSpace N) :
    implicitDriftOp f τ ((implicitDriftHomeomorph hf hmon hτ hstep N).symm y) = y :=
  (implicitDriftHomeomorph hf hmon hτ hstep N).apply_symm_apply y

theorem implicitDriftHomeomorph_symm_apply_eq_iff {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} {x y : GalerkinSpace N} :
    (implicitDriftHomeomorph hf hmon hτ hstep N).symm y = x ↔ implicitDriftOp f τ x = y :=
  ⟨fun h ↦ by rw [← h, implicitDriftOp_implicitDriftHomeomorph_symm],
    fun h ↦ by rw [← h, implicitDriftHomeomorph_symm_apply]⟩

theorem preimage_implicitDriftHomeomorph_symm {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (A : Set (GalerkinSpace N)) :
    ⇑(implicitDriftHomeomorph hf hmon hτ hstep N).symm ⁻¹' A = implicitDriftOp f τ '' A := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hy ↦ ⟨(implicitDriftHomeomorph hf hmon hτ hstep N).symm y, hy,
    implicitDriftOp_implicitDriftHomeomorph_symm hf hmon hτ hstep N y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, implicitDriftHomeomorph_symm_apply]⟩

/-- Lipschitz norm bound for $\hat F^{-1}$:
$\|\hat F^{-1}(y_1) - \hat F^{-1}(y_2)\| \le (1 + \tau(\lambda_1 - K_1))^{-1} \|y_1 - y_2\|$. -/
theorem norm_sub_implicitDriftHomeomorph_symm_le {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (y₁ y₂ : GalerkinSpace N) :
    ‖(implicitDriftHomeomorph hf hmon hτ hstep N).symm y₁ -
        (implicitDriftHomeomorph hf hmon hτ hstep N).symm y₂‖ ≤
      (1 + τ * (lambdaOne - K₁))⁻¹ * ‖y₁ - y₂‖ := by
  have hge := norm_sub_implicitDriftOp_ge hf hmon hτ
    ((implicitDriftHomeomorph hf hmon hτ hstep N).symm y₁)
    ((implicitDriftHomeomorph hf hmon hτ hstep N).symm y₂)
  rw [implicitDriftOp_implicitDriftHomeomorph_symm,
    implicitDriftOp_implicitDriftHomeomorph_symm] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hstep.le)
  rwa [inv_mul_cancel_left₀ hstep.ne'] at hmul

/-- Lipschitz continuity of $\hat F^{-1}$ with constant $(1 + \tau(\lambda_1 - K_1))^{-1}$. -/
theorem lipschitzWith_implicitDriftHomeomorph_symm {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    LipschitzWith (Real.toNNReal (1 + τ * (lambdaOne - K₁))⁻¹)
      (implicitDriftHomeomorph hf hmon hτ hstep N).symm := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hstep.le), dist_eq_norm, dist_eq_norm]
  exact norm_sub_implicitDriftHomeomorph_symm_le hf hmon hτ hstep y₁ y₂

/-! ### 2. Pathwise Solvability of (DIEG), Mild Form (2.14), and Iterated Sum (2.15) -/

/-- Equivalence between the one-step (DIEG) equation (line 298) and the implicit
operator equation $\hat F(X^N_{j+1}) = X^N_j + \eta_j$ (2.17). -/
theorem dieg_step_iff_implicitDriftOp_eq (f : ℝ → ℝ) (τ : ℝ) {N : ℕ}
    (x y η : GalerkinSpace N) :
    y = x + τ • galerkinLaplacian y + τ • projNemytskiiDrift f y + η ↔
      implicitDriftOp f τ y = x + η := by
  rw [implicitDriftOp_def]
  constructor <;> intro h
  · calc y - τ • galerkinLaplacian y - τ • projNemytskiiDrift f y
        = (x + τ • galerkinLaplacian y + τ • projNemytskiiDrift f y + η) -
            τ • galerkinLaplacian y - τ • projNemytskiiDrift f y := by rw [← h]
      _ = x + η := by abel
  · calc y = (y - τ • galerkinLaplacian y - τ • projNemytskiiDrift f y) +
            τ • galerkinLaplacian y + τ • projNemytskiiDrift f y := by abel
      _ = (x + η) + τ • galerkinLaplacian y + τ • projNemytskiiDrift f y := by rw [h]
      _ = x + τ • galerkinLaplacian y + τ • projNemytskiiDrift f y + η := by abel

/-- Unique solvability of $\hat F(y) = z$ on $V_N$ under $(K_1 - \lambda_1)\tau < 1$. -/
theorem existsUnique_implicitDriftOp_eq {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (z : GalerkinSpace N) :
    ∃! y : GalerkinSpace N, implicitDriftOp f τ y = z :=
  (bijective_implicitDriftOp hf hmon hτ hstep N).existsUnique z

/-- **Unique pathwise solvability of the (DIEG) scheme** (Lemma 2.1, line 332): for every current
state $x = X^N_j \in V_N$ and noise increment $\eta = \mathcal{P}_N G(X^N_j) \delta_j W \in V_N$,
there exists a unique next state $y = X^N_{j+1} \in V_N$ solving
$y = x + \tau \Delta_N y + \tau \mathcal{P}_N F(y) + \eta$. -/
theorem existsUnique_dieg_step {f : ℝ → ℝ} (hf : Continuous f) {K₁ : ℝ}
    (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (x η : GalerkinSpace N) :
    ∃! y : GalerkinSpace N,
      y = x + τ • galerkinLaplacian y + τ • projNemytskiiDrift f y + η := by
  simp_rw [dieg_step_iff_implicitDriftOp_eq]
  exact existsUnique_implicitDriftOp_eq hf hmon hτ hstep (x + η)

/-- Counterexample showing that continuity of $f$ is strictly necessary in Lemma 2.1
(`24.12.2.tex:331-334`) and Assumption 2.1 (`24.12.2.tex:232-241`): the bounded monotone drift
$f(\xi) = -\mathrm{sgn}(\xi)$ satisfies the one-sided Lipschitz condition (2.5) with
$K_1 = 0$, the coercivity condition (2.6) with $K_2 = K_3 = 0$, the polynomial growth condition
(2.7) with $K_4 = 0, K_5 = 1, q = 1$, and $(K_1 - \lambda_1)\tau < 1$ for $\tau = 1 / 2$, yet for
$N = 1$ the implicit operator $\hat F$ is neither surjective nor an open map, and the DIEG step
equation has no solution for small nonzero right-hand sides. -/
theorem lemma2_1_counterexample_discontinuous_drift :
    ∃ f : ℝ → ℝ,
      HasOneSidedLipschitz f 0 ∧
      HasDriftCoercivity f 0 0 ∧
      HasPolynomialGrowth f 0 1 1 ∧
      (0 : ℝ) < (1 / 2 : ℝ) ∧
      0 < 1 + (1 / 2 : ℝ) * (lambdaOne - 0) ∧
      ¬ Function.Surjective (implicitDriftOp f (1 / 2 : ℝ) (N := 1)) ∧
      ¬ IsOpenMap (implicitDriftOp f (1 / 2 : ℝ) (N := 1)) ∧
      ∃ z : GalerkinSpace 1, ¬ ∃ y : GalerkinSpace 1,
        y = 0 + (1 / 2 : ℝ) • galerkinLaplacian y +
          (1 / 2 : ℝ) • projNemytskiiDrift f y + z := by
  let f : ℝ → ℝ := fun ξ ↦ if 0 < ξ then -1 else if ξ < 0 then 1 else 0
  have hmon : HasOneSidedLipschitz f 0 := by
    rw [hasOneSidedLipschitz_iff]
    intro ξ η
    simp only [f, zero_mul]
    split_ifs <;> nlinarith
  have hcoe : HasDriftCoercivity f 0 0 := by
    rw [hasDriftCoercivity_iff]
    intro ξ
    simp only [f, zero_mul, zero_add]
    split_ifs <;> nlinarith
  have hgro : HasPolynomialGrowth f 0 1 1 := by
    rw [hasPolynomialGrowth_iff]
    refine ⟨le_rfl, fun ξ ↦ ?_⟩
    simp only [f, zero_mul, zero_add]
    split_ifs <;> norm_num
  have hτ : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hstep : 0 < 1 + (1 / 2 : ℝ) * (lambdaOne - 0) := by linarith [lambdaOne_pos]
  let I₀ : ℝ := ∫ ξ in (0 : ℝ)..1, dirichletEigenfun 0 ξ
  have hI₀_pos : 0 < I₀ := by
    refine intervalIntegral.integral_pos zero_lt_one
      (continuous_dirichletEigenfun 0).continuousOn (fun ξ hξ ↦ ?_) ⟨1 / 2, ?_, ?_⟩
    · rw [dirichletEigenfun_def]
      simp only [Nat.cast_zero, zero_add, one_mul]
      refine mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
      · nlinarith [Real.pi_pos, hξ.1]
      · nlinarith [Real.pi_pos, hξ.2]
    · constructor <;> norm_num
    · rw [dirichletEigenfun_def]
      have harg : ((0 : ℕ) + 1 : ℝ) * Real.pi * (1 / 2) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two, mul_one]
      positivity
  have h_eigen_pos : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, 0 < dirichletEigenfun 0 ξ := by
    intro ξ hξ
    rw [dirichletEigenfun_def]
    simp only [Nat.cast_zero, zero_add, one_mul]
    refine mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · nlinarith [Real.pi_pos, hξ.1]
    · nlinarith [Real.pi_pos, hξ.2]
  have h_gap : ∀ y : GalerkinSpace 1,
      implicitDriftOp f (1 / 2 : ℝ) y 0 = 0 ∨
      (1 / 2 : ℝ) * I₀ < |implicitDriftOp f (1 / 2 : ℝ) y 0| := by
    intro y
    have hgal : ∀ ξ, galerkinFun y ξ = y 0 * dirichletEigenfun 0 ξ := fun ξ ↦ by
      simp [galerkinFun_def]
    rcases lt_trichotomy (y 0) 0 with hy_neg | hy_zero | hy_pos
    · right
      have hproj : projNemytskiiDrift f y 0 = I₀ := by
        rw [projNemytskiiDrift_apply]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hξ
        dsimp only
        rw [hgal ξ]
        rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
        · simp [f]
        rcases eq_or_lt_of_le hξ.2 with rfl | hξ1
        · simp [f]
        have he := h_eigen_pos ξ ⟨hξ0, hξ1⟩
        have hprod : y 0 * dirichletEigenfun 0 ξ < 0 := mul_neg_of_neg_of_pos hy_neg he
        simp [f, hprod.not_gt, hprod]
      simp only [implicitDriftOp_apply, hproj, Fin.val_zero, dirichletEigenvalue_zero]
      have hval : (1 + (1 / 2 : ℝ) * lambdaOne) * y 0 - (1 / 2 : ℝ) * I₀ <
          -((1 / 2 : ℝ) * I₀) := by
        nlinarith [lambdaOne_pos]
      have hneg : (1 + (1 / 2 : ℝ) * lambdaOne) * y 0 - (1 / 2 : ℝ) * I₀ < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    · left
      simp only [implicitDriftOp_apply, hy_zero, mul_zero, zero_sub, projNemytskiiDrift_apply,
        Fin.val_zero]
      have hzero_int : ∫ ξ in (0 : ℝ)..1,
          f (galerkinFun y ξ) * dirichletEigenfun 0 ξ = 0 := by
        have hcongr : EqOn (fun ξ ↦ f (galerkinFun y ξ) * dirichletEigenfun 0 ξ) (fun _ ↦ 0)
            (Set.uIcc 0 1) := fun ξ _ ↦ by
          dsimp only
          rw [hgal ξ, hy_zero, zero_mul]
          simp [f]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hzero_int, mul_zero, neg_zero]
    · right
      have hproj : projNemytskiiDrift f y 0 = -I₀ := by
        rw [projNemytskiiDrift_apply, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hξ
        dsimp only
        rw [hgal ξ]
        rcases eq_or_lt_of_le hξ.1 with rfl | hξ0
        · simp [f]
        rcases eq_or_lt_of_le hξ.2 with rfl | hξ1
        · simp [f]
        have he := h_eigen_pos ξ ⟨hξ0, hξ1⟩
        have hprod : 0 < y 0 * dirichletEigenfun 0 ξ := mul_pos hy_pos he
        simp [f, hprod]
      simp only [implicitDriftOp_apply, hproj, Fin.val_zero, dirichletEigenvalue_zero]
      have hval : (1 / 2 : ℝ) * I₀ <
          (1 + (1 / 2 : ℝ) * lambdaOne) * y 0 - (1 / 2 : ℝ) * (-I₀) := by
        nlinarith [lambdaOne_pos]
      have hpos : 0 < (1 + (1 / 2 : ℝ) * lambdaOne) * y 0 - (1 / 2 : ℝ) * (-I₀) := by linarith
      rw [abs_of_pos hpos]
      exact hval
  have h_not_mem : ∀ c : ℝ, 0 < c → c ≤ (1 / 2 : ℝ) * I₀ →
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : GalerkinSpace 1) ∉
        Set.range (implicitDriftOp f (1 / 2 : ℝ) (N := 1)) := by
    intro c hc0 hc_le ⟨y, hy⟩
    have hy0 := congrArg (fun v : GalerkinSpace 1 ↦ v 0) hy
    change implicitDriftOp f (1 / 2 : ℝ) y 0 = c at hy0
    rcases h_gap y with h0 | hgt
    · linarith
    · rw [hy0, abs_of_pos hc0] at hgt
      linarith
  let z : GalerkinSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 4 : ℝ) * I₀
  have hz_not : z ∉ Set.range (implicitDriftOp f (1 / 2 : ℝ) (N := 1)) :=
    h_not_mem ((1 / 4 : ℝ) * I₀) (by linarith) (by linarith)
  refine ⟨f, hmon, hcoe, hgro, hτ, hstep, ?_, ?_, z, ?_⟩
  · intro hsurj
    exact hz_not (hsurj z)
  · intro hopen
    have h0_mem : (0 : GalerkinSpace 1) ∈ implicitDriftOp f (1 / 2 : ℝ) (N := 1) '' Set.univ := by
      refine ⟨0, Set.mem_univ _, ?_⟩
      ext k
      rw [Fin.eq_zero k, implicitDriftOp_apply, projNemytskiiDrift_apply]
      simp [galerkinFun_zero, f]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen Set.univ isOpen_univ) 0 h0_mem
    let c : ℝ := min (r / 2) ((1 / 4 : ℝ) * I₀)
    have hc_pos : 0 < c := lt_min (by linarith) (by linarith)
    have hc_lt_r : c < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hc_le_I : c ≤ (1 / 2 : ℝ) * I₀ := (min_le_right _ _).trans (by linarith)
    let w : GalerkinSpace 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ c
    have hw_ball : w ∈ Metric.ball (0 : GalerkinSpace 1) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖w‖ = c := by
        rw [EuclideanSpace.norm_eq]
        simp [w, Real.sqrt_sq hc_pos.le]
      rwa [hnorm]
    obtain ⟨y, -, hy⟩ := hball hw_ball
    exact h_not_mem c hc_pos hc_le_I ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    rw [dieg_step_iff_implicitDriftOp_eq, zero_add] at hy
    exact hz_not ⟨y, hy⟩

/-- Equivalence of the implicit step $\hat F(y) = x + \xi$ (2.17) with the
one-step mild resolvent formulation (2.14) (lines 306–312):
$y = S_{N,\tau} x + \tau S_{N,\tau} \mathcal{P}_N F(y) + S_{N,\tau} \xi$. -/
theorem dieg_step_iff_mild_step (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (x y ξ : GalerkinSpace N) :
    implicitDriftOp f τ y = x + ξ ↔
      y = diegSemigroup τ x +
        τ • diegSemigroup τ (projNemytskiiDrift f y) + diegSemigroup τ ξ := by
  rw [implicitDriftOp_def]
  constructor <;> intro h
  · have h1 : y - τ • galerkinLaplacian y = x + τ • projNemytskiiDrift f y + ξ := by
      calc y - τ • galerkinLaplacian y
          = (y - τ • galerkinLaplacian y - τ • projNemytskiiDrift f y) +
              τ • projNemytskiiDrift f y := by abel
        _ = (x + ξ) + τ • projNemytskiiDrift f y := by rw [h]
        _ = x + τ • projNemytskiiDrift f y + ξ := by abel
    have h2 := congrArg (diegSemigroup τ) h1
    rwa [diegSemigroup_sub_smul_galerkinLaplacian hτ, diegSemigroup_add, diegSemigroup_add,
      diegSemigroup_smul] at h2
  · have h1 : y = diegSemigroup τ (x + τ • projNemytskiiDrift f y + ξ) := by
      rw [diegSemigroup_add, diegSemigroup_add, diegSemigroup_smul]
      exact h
    have h2 : y - τ • galerkinLaplacian y = x + τ • projNemytskiiDrift f y + ξ := by
      calc y - τ • galerkinLaplacian y
          = diegSemigroup τ (x + τ • projNemytskiiDrift f y + ξ) -
              τ • galerkinLaplacian (diegSemigroup τ (x + τ • projNemytskiiDrift f y + ξ)) := by
            rw [← h1]
        _ = x + τ • projNemytskiiDrift f y + ξ :=
            sub_smul_galerkinLaplacian_diegSemigroup hτ _
    calc y - τ • galerkinLaplacian y - τ • projNemytskiiDrift f y
        = (x + τ • projNemytskiiDrift f y + ξ) - τ • projNemytskiiDrift f y := by rw [h2]
      _ = x + ξ := by abel

private theorem diegSemigroup_sum {ι : Type*} (τ : ℝ) {N : ℕ} (s : Finset ι)
    (v : ι → GalerkinSpace N) :
    diegSemigroup τ (∑ i ∈ s, v i) = ∑ i ∈ s, diegSemigroup τ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, diegSemigroup_add, ih, Finset.sum_insert ha]

/-- **Iterated mild sum representation of (DIEG)** (2.15) (lines 314–319):
if $(X_m)_{m \in \mathbb{N}}$ satisfies the one-step mild DIEG recursion (2.14)
with noise increments $(\xi_m)_{m \in \mathbb{N}}$, then for every $j \in \mathbb{N}$,
$$X_j = S_{N,\tau}^j X_0 + \tau \sum_{k=0}^{j-1} S_{N,\tau}^{j-k} \mathcal{P}_N F(X_{k+1}) +
\sum_{k=0}^{j-1} S_{N,\tau}^{j-k} \xi_k.$$ -/
theorem dieg_iterated_mild_sum {f : ℝ → ℝ} (τ : ℝ) {N : ℕ}
    (X ξ : ℕ → GalerkinSpace N)
    (hstep : ∀ m : ℕ, X (m + 1) = diegSemigroup τ (X m) +
      τ • diegSemigroup τ (projNemytskiiDrift f (X (m + 1))) + diegSemigroup τ (ξ m))
    (j : ℕ) :
    X j = (diegSemigroup τ)^[j] (X 0) +
      τ • ∑ k ∈ Finset.range j,
        (diegSemigroup τ)^[j - k] (projNemytskiiDrift f (X (k + 1))) +
      ∑ k ∈ Finset.range j, (diegSemigroup τ)^[j - k] (ξ k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hstep j, ih, diegSemigroup_add, diegSemigroup_add, diegSemigroup_smul,
      diegSemigroup_sum, diegSemigroup_sum, ← Function.iterate_succ_apply' (diegSemigroup τ) j]
    have hsum1 :
        (∑ k ∈ Finset.range j,
          diegSemigroup τ ((diegSemigroup τ)^[j - k] (projNemytskiiDrift f (X (k + 1))))) +
          diegSemigroup τ (projNemytskiiDrift f (X (j + 1))) =
        ∑ k ∈ Finset.range (j + 1),
          (diegSemigroup τ)^[j + 1 - k] (projNemytskiiDrift f (X (k + 1))) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Function.iterate_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Function.iterate_succ_apply' (diegSemigroup τ) (j - k),
        Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.mp hk))]
    have hsum2 :
        (∑ k ∈ Finset.range j, diegSemigroup τ ((diegSemigroup τ)^[j - k] (ξ k))) +
          diegSemigroup τ (ξ j) =
        ∑ k ∈ Finset.range (j + 1), (diegSemigroup τ)^[j + 1 - k] (ξ k) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Function.iterate_one]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Function.iterate_succ_apply' (diegSemigroup τ) (j - k),
        Nat.succ_sub (Nat.le_of_lt (Finset.mem_range.mp hk))]
    rw [← hsum1, ← hsum2, smul_add]
    abel

/-! ### 3. Section 2.3 — DIEG Markov Transition Kernel $P$, Semigroup $P_n$, and Ergodicity -/

/-- Positive semidefiniteness of the scaled Galerkin diffusion covariance matrix
$\tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ for $\tau \ge 0$. -/
theorem posSemidef_smul_galerkinDiffusionCov {g : ℝ → ℝ} (hg : Continuous g) {τ : ℝ}
    (hτ : 0 ≤ τ) {N : ℕ} (x : GalerkinSpace N) :
    (τ • galerkinDiffusionCov g x).PosSemidef :=
  (posSemidef_galerkinDiffusionCov hg x).smul hτ

/-- Positive definiteness of the scaled Galerkin diffusion covariance matrix
$\tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ for $\tau > 0$ under Assumption 2.2
(Proposition 3.2 lines 570–581). -/
theorem posDef_smul_galerkinDiffusionCov {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (x : GalerkinSpace N) :
    (τ • galerkinDiffusionCov g x).PosDef :=
  (posDef_galerkinDiffusionCov hg x).smul hτ

/-- The Gaussian distribution $\mathcal{N}(x, \tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top)$
on $V_N$ of the explicit right-hand side $x + \mathcal{P}_N G(x) \delta_0 W$ in (2.17) and (3.5). -/
noncomputable def diegStepGaussian (g : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x : GalerkinSpace N) :
    Measure (GalerkinSpace N) :=
  ProbabilityTheory.multivariateGaussian x (τ • galerkinDiffusionCov g x)

theorem diegStepGaussian_def (g : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x : GalerkinSpace N) :
    diegStepGaussian g τ x =
      ProbabilityTheory.multivariateGaussian x (τ • galerkinDiffusionCov g x) := by rfl

scoped instance instIsProbabilityMeasureDiegStepGaussian (g : ℝ → ℝ) (τ : ℝ) {N : ℕ}
    (x : GalerkinSpace N) :
    IsProbabilityMeasure (diegStepGaussian g τ x) := by
  rw [diegStepGaussian_def]
  infer_instance

/-- Measurability of the state-dependent Gaussian measure `x ↦ diegStepGaussian g τ x`. -/
theorem measurable_diegStepGaussian {g : ℝ → ℝ} (hg : Continuous g) (τ : ℝ) (N : ℕ) :
    Measurable (diegStepGaussian g τ (N := N)) := by
  have hpair : Measurable (fun x : GalerkinSpace N ↦ (x, τ • galerkinDiffusionCov g x)) :=
    (continuous_id.prodMk ((continuous_galerkinDiffusionCov hg N).const_smul τ)).measurable
  exact ProbabilityTheory.measurable_multivariateGaussian.comp hpair

/-- The Markov transition kernel $P : V_N \times \mathcal{B}(V_N) \to [0, 1]$ of the DIEG Markov
chain $\{X_n^N : n \in \mathbb{N}\}$ defined in (2.20):
$P(x, A) = \mathbb{P}(X_{n+1}^N \in A \mid X_n^N = x)$, obtained by pushing forward the Gaussian
law `diegStepGaussian g τ x` of $x + \mathcal{P}_N G(x)\delta_n W$ along $\hat F^{-1}$. -/
noncomputable def diegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    Kernel (GalerkinSpace N) (GalerkinSpace N) where
  toFun x := (diegStepGaussian g τ x).map
    (implicitDriftHomeomorph hf hmon hτ hstep N).symm
  measurable' :=
    (Measure.measurable_map _
      (implicitDriftHomeomorph hf hmon hτ hstep N).symm.continuous.measurable).comp
      (measurable_diegStepGaussian hg τ N)

@[simp]
theorem diegTransitionKernel_apply {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (x : GalerkinSpace N) :
    diegTransitionKernel hf g hg hmon hτ hstep N x =
      (diegStepGaussian g τ x).map (implicitDriftHomeomorph hf hmon hτ hstep N).symm := by rfl

scoped instance instIsMarkovKernelDiegTransitionKernel {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) :
    IsMarkovKernel (diegTransitionKernel hf g hg hmon hτ hstep N) :=
  ⟨fun x ↦ ⟨by
    rw [diegTransitionKernel_apply,
      Measure.map_apply (implicitDriftHomeomorph hf hmon hτ hstep N).symm.continuous.measurable
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

/-- Transition probability formula (3.5) (Proposition 3.2 lines 562–566):
for any measurable set $A \in \mathcal{B}(V_N)$,
$P(x, A) = \mu_{x, \tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top}(\hat F(A))$. -/
theorem diegTransitionKernel_apply_measurableSet {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (x : GalerkinSpace N)
    {A : Set (GalerkinSpace N)} (hA : MeasurableSet A) :
    diegTransitionKernel hf g hg hmon hτ hstep N x A =
      diegStepGaussian g τ x (implicitDriftOp f τ '' A) := by
  rw [diegTransitionKernel_apply,
    Measure.map_apply (implicitDriftHomeomorph hf hmon hτ hstep N).symm.continuous.measurable hA,
    preimage_implicitDriftHomeomorph_symm]

/-- The $n$-step Markov semigroup $(P_n \varphi)(x) := \mathbb{E}[\varphi(X^N_n) \mid X^N_0 = x] =
\int_{V_N} \varphi(y)\,(P^n x)(\mathrm{d}y)$ associated with the DIEG transition kernel $P$
(Section 2.3, line 378). -/
noncomputable def diegMarkovSemigroup {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (n : ℕ)
    (φ : GalerkinSpace N → ℝ) (x : GalerkinSpace N) : ℝ :=
  ∫ y, φ y ∂(((diegTransitionKernel hf g hg hmon hτ hstep N) ^ n) x)

theorem diegMarkovSemigroup_def {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (n : ℕ)
    (φ : GalerkinSpace N → ℝ) (x : GalerkinSpace N) :
    diegMarkovSemigroup hf g hg hmon hτ hstep N n φ x =
      ∫ y, φ y ∂(((diegTransitionKernel hf g hg hmon hτ hstep N) ^ n) x) := by rfl

@[simp]
theorem diegMarkovSemigroup_zero {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ)
    (φ : GalerkinSpace N → ℝ) (x : GalerkinSpace N) :
    diegMarkovSemigroup hf g hg hmon hτ hstep N 0 φ x = φ x := by
  rw [diegMarkovSemigroup_def, pow_zero]
  change ∫ y, φ y ∂(Kernel.id x) = φ x
  rw [Kernel.id_apply, integral_dirac]

@[simp]
theorem diegMarkovSemigroup_one {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ)
    (φ : GalerkinSpace N → ℝ) (x : GalerkinSpace N) :
    diegMarkovSemigroup hf g hg hmon hτ hstep N 1 φ x =
      ∫ y, φ y ∂(diegTransitionKernel hf g hg hmon hτ hstep N x) := by
  rw [diegMarkovSemigroup_def, pow_one]

/-- Path-law expectation identity (Section 2.3, line 378):
$(P_n \varphi)(x) = \mathbb{E}_x[\varphi(X^N_n)]$ where the trajectory law starting at $x$ is
`TauCeti.Probability.markovChainLaw (Measure.dirac x) (diegTransitionKernel ...)`. -/
theorem diegMarkovSemigroup_eq_integral_markovChainLaw {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) (N : ℕ) (n : ℕ)
    {φ : GalerkinSpace N → ℝ} (hφ : Measurable φ) (x : GalerkinSpace N) :
    diegMarkovSemigroup hf g hg hmon hτ hstep N n φ x =
      ∫ ω, φ (ω n) ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x)
        (diegTransitionKernel hf g hg hmon hτ hstep N)) := by
  let κ := diegTransitionKernel hf g hg hmon hτ hstep N
  have hmap : (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map (fun ω ↦ ω n) =
      (κ ^ n) x := by
    rw [← Kernel.markovChainKernel_apply,
      ← Kernel.map_apply _ (measurable_pi_apply n), Kernel.markovChainKernel_map_eval]
  rw [diegMarkovSemigroup_def]
  change ∫ y, φ y ∂((κ ^ n) x) = _
  rw [← hmap, integral_map (measurable_pi_apply n).aemeasurable hφ.aestronglyMeasurable]

/-- Setwise characterization of invariance of a measure $\mu$ for a transition kernel $\kappa$
(Section 2.3, line 387): $\kappa.\mathrm{Invariant}\,\mu$ holds if and only if
$\int_{V_N} \kappa(x, A)\,\mu(\mathrm{d}x) = \mu(A)$ for every measurable set $A$. -/
theorem kernel_invariant_iff_lintegral_eq {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (μ : Measure α) :
    κ.Invariant μ ↔ ∀ A : Set α, MeasurableSet A → ∫⁻ x, κ x A ∂μ = μ A := by
  rw [Kernel.Invariant, Measure.ext_iff]
  refine forall₂_congr fun A hA ↦ ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable κ)]

/-- Invariance of $\mu$ under $\kappa$ implies invariance under every iterate $\kappa^n$. -/
theorem kernel_invariant_pow {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {μ : Measure α}
    (hinv : κ.Invariant μ) (n : ℕ) : (κ ^ n).Invariant μ := by
  induction n with
  | zero =>
    rw [pow_zero, kernel_invariant_iff_lintegral_eq]
    intro A hA
    change ∫⁻ x, Kernel.id x A ∂μ = μ A
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hA]
    exact lintegral_indicator_one hA
  | succ n ih =>
    rw [pow_succ']
    exact hinv.comp ih

/-- Invariance of observable expectations under the DIEG Markov semigroup (Section 2.3,
lines 382–385): if $\mu$ is invariant for $P$, then for every $n \in \mathbb{N}$ and
$\mu$-integrable observable $\varphi : V_N \to \mathbb{R}$,
$\int_{V_N} (P_n \varphi)(x)\,\mu(\mathrm{d}x) = \int_{V_N} \varphi(x)\,\mu(\mathrm{d}x)$. -/
theorem integral_diegMarkovSemigroup_eq_of_invariant {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    {μ : Measure (GalerkinSpace N)}
    (hinv : (diegTransitionKernel hf g hg hmon hτ hstep N).Invariant μ) (n : ℕ)
    {φ : GalerkinSpace N → ℝ} (hφ : Integrable φ μ) :
    ∫ x, diegMarkovSemigroup hf g hg hmon hτ hstep N n φ x ∂μ = ∫ x, φ x ∂μ := by
  let κn : Kernel (GalerkinSpace N) (GalerkinSpace N) :=
    (diegTransitionKernel hf g hg hmon hτ hstep N) ^ n
  have hpow : κn.Invariant μ := kernel_invariant_pow hinv n
  have hbind : Integrable φ (μ.bind κn) := by rwa [hpow.def]
  have hint := Measure.integral_bind (Kernel.aemeasurable κn) hbind
  rw [hpow.def] at hint
  exact hint.symm

/-- One-step observable invariance (Section 2.3, lines 382–385):
$\int_{V_N} (P \varphi)(x)\,\mu(\mathrm{d}x) = \int_{V_N} \varphi(x)\,\mu(\mathrm{d}x)$ for
every invariant measure $\mu$ of $P$ and $\mu$-integrable $\varphi : V_N \to \mathbb{R}$. -/
theorem integral_diegMarkovSemigroup_one_eq_of_invariant {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    {μ : Measure (GalerkinSpace N)}
    (hinv : (diegTransitionKernel hf g hg hmon hτ hstep N).Invariant μ)
    {φ : GalerkinSpace N → ℝ} (hφ : Integrable φ μ) :
    ∫ x, diegMarkovSemigroup hf g hg hmon hτ hstep N 1 φ x ∂μ = ∫ x, φ x ∂μ :=
  integral_diegMarkovSemigroup_eq_of_invariant hf g hg hmon hτ hstep hinv 1 hφ

/-- A probability measure $\mu$ on $\alpha$ that is invariant under the Markov transition kernel
$\kappa$ (Section 2.3, lines 381–387). -/
structure IsInvariantProbMeasure {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (μ : Measure α) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  invariant : κ.Invariant μ

/-- The $m$-step Cesàro average $\frac{1}{m} \sum_{n=0}^{m-1} (P_n \varphi)(x)$ of an observable
$\varphi : \alpha \to \mathbb{R}$ under a transition kernel $\kappa$ (eq. (2.21)). -/
noncomputable def kernelCesaroAvg {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (m : ℕ) (φ : α → ℝ) (x : α) : ℝ :=
  (m : ℝ)⁻¹ * ∑ n ∈ Finset.range m, ∫ y, φ y ∂((κ ^ n) x)

theorem kernelCesaroAvg_def {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (m : ℕ) (φ : α → ℝ) (x : α) :
    kernelCesaroAvg κ m φ x =
      (m : ℝ)⁻¹ * ∑ n ∈ Finset.range m, ∫ y, φ y ∂((κ ^ n) x) := by rfl

/-- Equation (2.21): the Cesàro time averages
$\frac{1}{m} \sum_{n=0}^{m-1} P_n \varphi$ converge to $\mu(\varphi) = \int \varphi\,\mathrm{d}\mu$
in $L^2(\mu)$ as $m \to \infty$ for every $\varphi \in L^2(\mu)$. -/
def HasCesaroL2ErgodicLimit {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (μ : Measure α) : Prop :=
  ∀ φ : α → ℝ, MemLp φ 2 μ →
    Tendsto
      (fun m : ℕ ↦ ∫ x, (kernelCesaroAvg κ m φ x - ∫ y, φ y ∂μ) ^ 2 ∂μ)
      atTop (𝓝 0)

theorem hasCesaroL2ErgodicLimit_def {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (μ : Measure α) :
    HasCesaroL2ErgodicLimit κ μ =
      (∀ φ : α → ℝ, MemLp φ 2 μ →
        Tendsto
          (fun m : ℕ ↦ ∫ x, (kernelCesaroAvg κ m φ x - ∫ y, φ y ∂μ) ^ 2 ∂μ)
          atTop (𝓝 0)) := by rfl

/-- An invariant probability measure $\mu$ is **ergodic** for a Markov transition kernel $\kappa$
if every $\kappa$-almost-absorbing measurable set has $\mu$-measure $0$ or $1$ (Section 2.3,
lines 388–394). -/
structure IsErgodicInvariantMeasure {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (μ : Measure α) : Prop extends IsInvariantProbMeasure κ μ where
  measure_eq_zero_or_one :
    ∀ ⦃A : Set α⦄, κ.IsAEAbsorbing μ A → μ A = 0 ∨ μ A = 1

/-- A Markov transition kernel $\kappa$ is **uniquely ergodic** if it admits a unique invariant
probability measure (Section 2.3, line 394). -/
def IsUniquelyErgodicKernel {α : Type*} [MeasurableSpace α] (κ : Kernel α α) : Prop :=
  ∃! μ : Measure α, IsInvariantProbMeasure κ μ

theorem isUniquelyErgodicKernel_def {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    IsUniquelyErgodicKernel κ = ∃! μ : Measure α, IsInvariantProbMeasure κ μ := by rfl

@[simp]
theorem isUniquelyErgodicKernel_iff {α : Type*} [MeasurableSpace α] {κ : Kernel α α} :
    IsUniquelyErgodicKernel κ ↔ ∃! μ : Measure α, IsInvariantProbMeasure κ μ := by rfl

/-- If a Markov kernel $\kappa$ admits a unique invariant probability measure $\mu$, then $\mu$ is
ergodic (Section 2.3, line 394: *"if $\{X_n^N : n \in \mathbb{N}\}$ admits a unique invariant
measure, then it is ergodic; in this case, we call it uniquely ergodic"*). -/
theorem IsUniquelyErgodicKernel.isErgodicInvariantMeasure {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] (huniq : IsUniquelyErgodicKernel κ)
    {μ : Measure α} (hμ : IsInvariantProbMeasure κ μ) :
    IsErgodicInvariantMeasure κ μ := by
  refine ⟨hμ, fun A hA ↦ ?_⟩
  by_cases hμA : μ A = 0
  · exact Or.inl hμA
  · right
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have hA_top : μ A ≠ ⊤ := measure_ne_top μ A
    let ν : Measure α := (μ A)⁻¹ • μ.restrict A
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, smul_apply, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hμA hA_top
    have hν_inv : κ.Invariant ν := by
      rw [Kernel.Invariant, Measure.comp_smul,
        (hμ.invariant.restrict_of_isAEAbsorbing hA).def]
    have hν_eq : ν = μ := huniq.unique ⟨hν_prob, hν_inv⟩ hμ
    have heval : ν A = μ A := congrArg (· A) hν_eq
    have hνA : ν A = 1 := by
      simp only [ν, smul_apply, Measure.restrict_apply hA.measurableSet, Set.inter_self,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel hμA hA_top
    exact heval.symm.trans hνA

/-! ### 4. Ergodicity and Cesàro $L^2(\mu)$ Convergence (eq. (2.21)) -/

private lemma ae_of_ae_invariant_pow {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} {μ : Measure α} (hinv : κ.Invariant μ) (n : ℕ)
    {φ ψ : α → ℝ} (hφψ : φ =ᵐ[μ] ψ) :
    ∀ᵐ x ∂μ, φ =ᵐ[(κ ^ n) x] ψ := by
  let Z : Set α := toMeasurable μ {y | φ y ≠ ψ y}
  have hZ_meas : MeasurableSet Z := measurableSet_toMeasurable μ _
  have hZ_sub : {y | φ y ≠ ψ y} ⊆ Z := subset_toMeasurable μ _
  have hZ_null : μ Z = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hφψ
  have hlint : ∫⁻ x, (κ ^ n) x Z ∂μ = 0 := by
    have hpow := (kernel_invariant_iff_lintegral_eq (κ ^ n) μ).mp
      (kernel_invariant_pow hinv n) Z hZ_meas
    exact hpow.trans hZ_null
  have hae : ∀ᵐ x ∂μ, (κ ^ n) x Z = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe _ hZ_meas)).mp hlint
  filter_upwards [hae] with x hx
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun y hy ↦ hZ_sub hy) hx

private lemma kernel_integral_memLp_two {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} (hinv : κ.Invariant μ)
    {φ : α → ℝ} (hφ : MemLp φ 2 μ) :
    (∀ᵐ x ∂μ, Integrable φ (κ x)) ∧
      MemLp (fun x ↦ ∫ y, φ y ∂(κ x)) 2 μ ∧
      ∫ x, (∫ y, φ y ∂(κ x)) ^ 2 ∂μ ≤ ∫ y, φ y ^ 2 ∂μ := by
  let f : α → ℝ := hφ.aestronglyMeasurable.mk φ
  have hf_sm : StronglyMeasurable f := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hφf : φ =ᵐ[μ] f := hφ.aestronglyMeasurable.ae_eq_mk
  have hφf_κ : ∀ᵐ x ∂μ, φ =ᵐ[κ x] f := by
    simpa only [pow_one] using ae_of_ae_invariant_pow hinv 1 hφf
  have hφ2 : Integrable (fun y ↦ φ y ^ 2) μ := hφ.integrable_sq
  have hφ2_bind : Integrable (fun y ↦ φ y ^ 2) (κ ∘ₘ μ) := by
    rwa [hinv.def]
  obtain ⟨hκ_sq, hκ_int_norm⟩ := (Measure.integrable_comp_iff hφ2_bind.1).mp hφ2_bind
  have hκ_int : ∀ᵐ x ∂μ, Integrable φ (κ x) := by
    filter_upwards [hφf_κ, hκ_sq] with x hx_eq hx_sq
    have hx_asm : AEStronglyMeasurable φ (κ x) := hf_sm.aestronglyMeasurable.congr hx_eq.symm
    have hx_mem2 : MemLp φ 2 (κ x) := (memLp_two_iff_integrable_sq hx_asm).mpr hx_sq
    exact (memLp_one_iff_integrable.mp (hx_mem2.mono_exponent one_le_two))
  have hpt_sq : ∀ᵐ x ∂μ, (∫ y, φ y ∂(κ x)) ^ 2 ≤ ∫ y, φ y ^ 2 ∂(κ x) := by
    filter_upwards [hκ_int, hκ_sq] with x hx1 hx2
    let c : ℝ := ∫ y, φ y ∂(κ x)
    have hsub : Integrable (fun y ↦ φ y ^ 2 - (2 * c) * φ y) (κ x) :=
      hx2.sub (hx1.const_mul (2 * c))
    have hdiff_int : Integrable (fun y ↦ (φ y - c) ^ 2) (κ x) := by
      have hrew : (fun y ↦ (φ y - c) ^ 2) = fun y ↦ (φ y ^ 2 - (2 * c) * φ y) + c ^ 2 := by
        ext y; ring
      rw [hrew]
      exact hsub.add (integrable_const _)
    have hnn : 0 ≤ ∫ y, (φ y - c) ^ 2 ∂(κ x) :=
      integral_nonneg fun y ↦ sq_nonneg (φ y - c)
    have hexp : ∫ y, (φ y - c) ^ 2 ∂(κ x) = (∫ y, φ y ^ 2 ∂(κ x)) - c ^ 2 := by
      have hrew : (fun y ↦ (φ y - c) ^ 2) = fun y ↦ (φ y ^ 2 - (2 * c) * φ y) + c ^ 2 := by
        ext y; ring
      rw [hrew, integral_add hsub (integrable_const _),
        integral_sub hx2 (hx1.const_mul (2 * c)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      change (∫ y, φ y ^ 2 ∂(κ x)) - (2 * c) * c + c ^ 2 = _
      ring
    linarith
  have hκ_int_sq : Integrable (fun x ↦ ∫ y, φ y ^ 2 ∂(κ x)) μ := by
    refine hκ_int_norm.congr (Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact Real.norm_of_nonneg (sq_nonneg (φ y))
  have hP_asm : AEStronglyMeasurable (fun x ↦ ∫ y, φ y ∂(κ x)) μ := by
    refine ⟨fun x ↦ ∫ y, f y ∂(κ x), hf_sm.integral_kernel, ?_⟩
    filter_upwards [hφf_κ] with x hx
    exact integral_congr_ae hx
  have hP_sq_int : Integrable (fun x ↦ (∫ y, φ y ∂(κ x)) ^ 2) μ := by
    refine hκ_int_sq.mono' (hP_asm.pow 2) ?_
    filter_upwards [hpt_sq] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hP_mem2 : MemLp (fun x ↦ ∫ y, φ y ∂(κ x)) 2 μ :=
    (memLp_two_iff_integrable_sq hP_asm).mpr hP_sq_int
  have hbind_eq : ∫ x, ∫ y, φ y ^ 2 ∂(κ x) ∂μ = ∫ y, φ y ^ 2 ∂μ := by
    have hb := Measure.integral_bind (Kernel.aemeasurable κ) hφ2_bind
    rw [hinv.def] at hb
    exact hb.symm
  have hint_mono : ∫ x, (∫ y, φ y ∂(κ x)) ^ 2 ∂μ ≤ ∫ x, ∫ y, φ y ^ 2 ∂(κ x) ∂μ :=
    integral_mono_ae hP_sq_int hκ_int_sq hpt_sq
  exact ⟨hκ_int, hP_mem2, hint_mono.trans_eq hbind_eq⟩

private noncomputable def kernelMarkovOp {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} (hinv : κ.Invariant μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1.toLp (fun x ↦ ∫ y, u y ∂(κ x))
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hLHS := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp (u + v))).2.1
        have hRu := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1
        have hRv := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp v)).2.1
        have hRadd : (⇑((kernel_integral_memLp_two hinv (Lp.memLp u)).2.1.toLp
              (fun x ↦ ∫ y, u y ∂(κ x)) +
            (kernel_integral_memLp_two hinv (Lp.memLp v)).2.1.toLp
              (fun x ↦ ∫ y, v y ∂(κ x))) : α → ℝ) =ᵐ[μ]
            fun x ↦ (∫ y, u y ∂(κ x)) + ∫ y, v y ∂(κ x) :=
          (Lp.coeFn_add _ _).trans (hRu.add hRv)
        have huv_κ : ∀ᵐ x ∂μ, (⇑(u + v) : α → ℝ) =ᵐ[κ x] (⇑u : α → ℝ) + (⇑v : α → ℝ) := by
          simpa only [pow_one] using ae_of_ae_invariant_pow hinv 1 (Lp.coeFn_add u v)
        have hu_int := (kernel_integral_memLp_two hinv (Lp.memLp u)).1
        have hv_int := (kernel_integral_memLp_two hinv (Lp.memLp v)).1
        filter_upwards [hLHS, hRadd, huv_κ, hu_int, hv_int] with x hL hR hx hux hvx
        rw [hL, hR]
        change ∫ y, (u + v) y ∂(κ x) = (∫ y, u y ∂(κ x)) + ∫ y, v y ∂(κ x)
        rw [integral_congr_ae hx]
        exact integral_add hux hvx
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hLHS := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp (c • u))).2.1
        have hRu := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1
        have hRsmul : (⇑(c • (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1.toLp
              (fun x ↦ ∫ y, u y ∂(κ x))) : α → ℝ) =ᵐ[μ]
            fun x ↦ c * ∫ y, u y ∂(κ x) :=
          (Lp.coeFn_smul c _).trans (hRu.mono fun x hx ↦ by simp [hx])
        have hcu_κ : ∀ᵐ x ∂μ, (⇑(c • u) : α → ℝ) =ᵐ[κ x] c • (⇑u : α → ℝ) := by
          simpa only [pow_one] using ae_of_ae_invariant_pow hinv 1 (Lp.coeFn_smul c u)
        filter_upwards [hLHS, hRsmul, hcu_κ] with x hL hR hx
        simp only [RingHom.id_apply]
        rw [hL, hR]
        change ∫ y, (c • u) y ∂(κ x) = c * ∫ y, u y ∂(κ x)
        rw [integral_congr_ae hx]
        exact integral_smul c (⇑u) }
    1 fun u ↦ by
      rw [one_mul]
      set Tu := (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1.toLp (fun x ↦ ∫ y, u y ∂(κ x))
      have hTu_sq : ‖Tu‖ ^ 2 = ∫ x, (∫ y, u y ∂(κ x)) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp u)).2.1]
          with x hx
        change (Tu x) * (Tu x) = (∫ y, u y ∂(κ x)) ^ 2
        rw [hx, sq]
      have hu_sq : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change u x * u x = u x ^ 2
        rw [sq]
      have hle : ‖Tu‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [hTu_sq, hu_sq]
        exact (kernel_integral_memLp_two hinv (Lp.memLp u)).2.2
      change ‖Tu‖ ≤ ‖u‖
      nlinarith [norm_nonneg Tu, norm_nonneg u]

private lemma norm_kernelMarkovOp_le {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} (hinv : κ.Invariant μ) :
    ‖kernelMarkovOp hinv‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma iterate_kernelMarkovOp {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} [IsProbabilityMeasure μ]
    (hinv : κ.Invariant μ) {φ : α → ℝ} (hφ : MemLp φ 2 μ) (n : ℕ) :
    (⇑((kernelMarkovOp hinv)^[n] (hφ.toLp φ)) : α → ℝ) =ᵐ[μ] fun x ↦ ∫ y, φ y ∂((κ ^ n) x) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply]
    have hae := ae_of_ae_invariant_pow hinv 0 (MemLp.coeFn_toLp hφ)
    filter_upwards [hae] with x hx
    rw [pow_zero, Kernel.one_def, Kernel.id_apply] at hx ⊢
    rw [integral_congr_ae hx.symm, integral_dirac' _ _ (Lp.stronglyMeasurable (hφ.toLp φ))]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set v := (kernelMarkovOp hinv)^[n] (hφ.toLp φ)
    have hT : (⇑(kernelMarkovOp hinv v) : α → ℝ) =ᵐ[μ] fun x ↦ ∫ z, v z ∂(κ x) :=
      MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp v)).2.1
    have ih_κ : ∀ᵐ x ∂μ, (⇑v : α → ℝ) =ᵐ[κ x] fun z ↦ ∫ y, φ y ∂((κ ^ n) z) := by
      have h1 := ae_of_ae_invariant_pow hinv 1 ih
      rwa [pow_one] at h1
    have hpow_inv : (κ ^ (n + 1)).Invariant μ := kernel_invariant_pow hinv (n + 1)
    have hφ_int : Integrable φ ((κ ^ (n + 1) : Kernel α α) ∘ₘ μ) := by
      rw [hpow_inv.def]
      exact hφ.integrable one_le_two
    have hφ_κ : ∀ᵐ x ∂μ, Integrable φ ((κ ^ (n + 1)) x) :=
      ((Measure.integrable_comp_iff hφ_int.1).mp hφ_int).1
    filter_upwards [hT, ih_κ, hφ_κ] with x hTx hihx hφx
    rw [hTx, integral_congr_ae hihx]
    have hcomp_x : (κ ^ (n + 1)) x = ((κ ^ n) ∘ₖ κ) x := by
      rw [pow_succ]
      rfl
    rw [hcomp_x] at hφx ⊢
    exact (Kernel.integral_comp hφx).symm

private lemma eq_const_ae_of_eqLocus_kernelMarkovOp {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α}
    (herg : IsErgodicInvariantMeasure κ μ)
    {w : Lp ℝ 2 μ} (hw : w ∈ (kernelMarkovOp herg.invariant).eqLocus 1) :
    ∃ c : ℝ, (⇑w : α → ℝ) =ᵐ[μ] fun _ ↦ c := by
  have : IsProbabilityMeasure μ := herg.isProbabilityMeasure
  let hinv := herg.invariant
  let w₀ : α → ℝ := ⇑w
  have hw_sm : StronglyMeasurable w₀ := Lp.stronglyMeasurable w
  have hw_eq : w₀ =ᵐ[μ] fun x ↦ ∫ y, w₀ y ∂(κ x) := by
    have hfix : kernelMarkovOp hinv w = w := hw
    have h1 := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp w)).2.1
    change (⇑(kernelMarkovOp hinv w) : α → ℝ) =ᵐ[μ] fun x ↦ ∫ y, w₀ y ∂(κ x) at h1
    rw [hfix] at h1
    exact h1
  have hw2 : Integrable (fun y ↦ w₀ y ^ 2) μ := (Lp.memLp w).integrable_sq
  have hw2_bind : Integrable (fun y ↦ w₀ y ^ 2) (κ ∘ₘ μ) := by
    rwa [hinv.def]
  obtain ⟨hw_κ_sq, hw_norm_int⟩ := (Measure.integrable_comp_iff hw2_bind.1).mp hw2_bind
  have hw_κ_int : ∀ᵐ x ∂μ, Integrable w₀ (κ x) :=
    (kernel_integral_memLp_two hinv (Lp.memLp w)).1
  have hw_int_sq : Integrable (fun x ↦ ∫ y, w₀ y ^ 2 ∂(κ x)) μ := by
    refine hw_norm_int.congr (Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact Real.norm_of_nonneg (sq_nonneg (w₀ y))
  let D : α → ℝ := fun x ↦ (∫ y, w₀ y ^ 2 ∂(κ x)) - w₀ x ^ 2
  have hD_int : Integrable D μ := hw_int_sq.sub hw2
  have hD_eq : ∀ᵐ x ∂μ, D x = ∫ y, (w₀ y - w₀ x) ^ 2 ∂(κ x) := by
    filter_upwards [hw_eq, hw_κ_int, hw_κ_sq] with x hwx h1x h2x
    have hsub : Integrable (fun y ↦ w₀ y ^ 2 - (2 * w₀ x) * w₀ y) (κ x) :=
      h2x.sub (h1x.const_mul (2 * w₀ x))
    have hexp : (fun y ↦ (w₀ y - w₀ x) ^ 2) =
        fun y ↦ (w₀ y ^ 2 - (2 * w₀ x) * w₀ y) + w₀ x ^ 2 := by
      ext y; ring
    rw [hexp, integral_add hsub (integrable_const _),
      integral_sub h2x (h1x.const_mul (2 * w₀ x)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, ← hwx]
    dsimp [D]
    ring
  have hD_nn : 0 ≤ᵐ[μ] D := by
    filter_upwards [hD_eq] with x hx
    change 0 ≤ D x
    rw [hx]
    exact integral_nonneg fun y ↦ sq_nonneg (w₀ y - w₀ x)
  have hD_int_zero : ∫ x, D x ∂μ = 0 := by
    dsimp [D]
    rw [integral_sub hw_int_sq hw2]
    have hb : ∫ x, ∫ y, w₀ y ^ 2 ∂(κ x) ∂μ = ∫ y, w₀ y ^ 2 ∂μ := by
      have h1 := Measure.integral_bind (Kernel.aemeasurable κ) hw2_bind
      rw [hinv.def] at h1
      exact h1.symm
    rw [hb, sub_self]
  have hD_ae_zero : D =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hD_int_zero
  have hae_κ : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), w₀ y = w₀ x := by
    filter_upwards [hD_ae_zero, hD_eq, hw_κ_int, hw_κ_sq] with x hDx hEq h1x h2x
    have hsub : Integrable (fun y ↦ w₀ y ^ 2 - (2 * w₀ x) * w₀ y) (κ x) :=
      h2x.sub (h1x.const_mul (2 * w₀ x))
    have hint_diff : Integrable (fun y ↦ (w₀ y - w₀ x) ^ 2) (κ x) := by
      have hexp : (fun y ↦ (w₀ y - w₀ x) ^ 2) =
          fun y ↦ (w₀ y ^ 2 - (2 * w₀ x) * w₀ y) + w₀ x ^ 2 := by
        ext y; ring
      rw [hexp]
      exact hsub.add (integrable_const _)
    have hzero : ∫ y, (w₀ y - w₀ x) ^ 2 ∂(κ x) = 0 := by
      rw [← hEq]
      exact hDx
    have hsq_zero : (fun y ↦ (w₀ y - w₀ x) ^ 2) =ᵐ[κ x] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _)
        hint_diff).mp hzero
    filter_upwards [hsq_zero] with y hy
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  have hdichotomy : ∀ r : ℝ, μ {x | w₀ x ≤ r} = 0 ∨ μ {x | w₀ x ≤ r} = 1 := fun r ↦ by
    let Ar : Set α := {y | w₀ y ≤ r}
    have hAr : MeasurableSet Ar := measurableSet_le hw_sm.measurable measurable_const
    have hinv_set : κ.IsAEAbsorbing μ Ar := by
      refine ProbabilityTheory.Kernel.isAEAbsorbing_iff.mpr ⟨hAr, ?_⟩
      filter_upwards [hae_κ] with x hx
      by_cases hxr : w₀ x ≤ r
      · rw [Set.indicator_of_mem (show x ∈ Ar from hxr), Pi.one_apply]
        have hcompl : κ x Arᶜ = 0 := by
          rw [ae_iff] at hx
          refine measure_mono_null (fun y hy ↦ ?_) hx
          simp only [Ar, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
          linarith
        have hprob := prob_compl_eq_one_sub (μ := κ x) hAr
        rw [hcompl] at hprob
        exact prob_le_one.antisymm (tsub_eq_zero_iff_le.mp hprob.symm)
      · rw [Set.indicator_of_notMem (show x ∉ Ar from hxr)]
        rw [ae_iff] at hx
        refine measure_mono_null (fun y hy ↦ ?_) hx
        simp only [Ar, Set.mem_ofPred_eq, not_le] at hxr hy ⊢
        linarith
    exact herg.measure_eq_zero_or_one hinv_set
  let S : Set ℝ := {r : ℝ | μ {x | w₀ x ≤ r} = 1}
  have hS_ne : S.Nonempty := by
    have h_univ : (⋃ n : ℕ, {x | w₀ x ≤ (n : ℝ)}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (w₀ x)
    have h_mono : Monotone (fun n : ℕ ↦ {x | w₀ x ≤ (n : ℝ)}) := fun m n hmn x hx ↦ by
      change w₀ x ≤ (n : ℝ)
      exact le_trans hx (Nat.cast_le.mpr hmn)
    have htend : Tendsto (fun n : ℕ ↦ μ {x | w₀ x ≤ (n : ℝ)}) atTop (𝓝 (μ Set.univ)) := by
      rw [← h_univ]
      exact tendsto_measure_iUnion_atTop h_mono
    rw [measure_univ] at htend
    obtain ⟨n, hn⟩ := (htend.eventually_ne one_ne_zero).exists
    rcases hdichotomy (n : ℝ) with h0 | h1
    · exact False.elim (hn h0)
    · exact ⟨(n : ℝ), h1⟩
  have hS_bdd : BddBelow S := by
    have h_empty : (⋂ n : ℕ, {x | w₀ x ≤ -(n : ℝ)}) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-w₀ x)
      exact ⟨n, by linarith⟩
    have h_anti : Antitone (fun n : ℕ ↦ {x | w₀ x ≤ -(n : ℝ)}) := fun m n hmn x hx ↦ by
      change w₀ x ≤ -(m : ℝ)
      exact le_trans hx (neg_le_neg (Nat.cast_le.mpr hmn))
    have htend : Tendsto (fun n : ℕ ↦ μ {x | w₀ x ≤ -(n : ℝ)}) atTop (𝓝 (μ ∅)) := by
      rw [← h_empty]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_le hw_sm.measurable measurable_const).nullMeasurableSet) h_anti
        ⟨0, measure_ne_top μ _⟩
    rw [measure_empty] at htend
    obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds zero_lt_one)).exists
    refine ⟨-(n : ℝ), fun r hr ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmono : μ {x | w₀ x ≤ r} ≤ μ {x | w₀ x ≤ -(n : ℝ)} :=
      measure_mono fun x hx ↦ le_trans hx hlt.le
    rw [hr] at hmono
    exact (hn : μ {x | w₀ x ≤ -(n : ℝ)} < 1).not_ge hmono
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have h_gt : ∀ k : ℕ, μ {x | c + 1 / ((k : ℝ) + 1) < w₀ x} = 0 := fun k ↦ by
    have hk : c < c + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right c (by positivity)
    obtain ⟨r, hrS, hrc⟩ := exists_lt_of_csInf_lt hS_ne hk
    have hr1 : μ {x | w₀ x ≤ c + 1 / ((k : ℝ) + 1)} = 1 :=
      le_antisymm prob_le_one (hrS ▸ measure_mono fun x hx ↦ le_trans hx hrc.le)
    have hprob := prob_compl_eq_one_sub
      (μ := μ) (measurableSet_le hw_sm.measurable (measurable_const (a := c + 1 / ((k : ℝ) + 1))))
    have hset : ({x | w₀ x ≤ c + 1 / ((k : ℝ) + 1)}ᶜ) =
        {x | c + 1 / ((k : ℝ) + 1) < w₀ x} := by
      ext x; simp
    rw [hr1, tsub_self, hset] at hprob
    exact hprob
  have h_lt : ∀ k : ℕ, μ {x | w₀ x ≤ c - 1 / ((k : ℝ) + 1)} = 0 := fun k ↦ by
    have hk : c - 1 / ((k : ℝ) + 1) < c :=
      sub_lt_self c (by positivity : 0 < 1 / ((k : ℝ) + 1))
    have hnot : c - 1 / ((k : ℝ) + 1) ∉ S := fun hmem ↦ (csInf_le hS_bdd hmem).not_gt hk
    rcases hdichotomy (c - 1 / ((k : ℝ) + 1)) with h0 | h1
    · exact h0
    · exact False.elim (hnot h1)
  have h_null : μ {x | w₀ x ≠ c} = 0 := by
    have hsub : {x | w₀ x ≠ c} ⊆
        (⋃ k : ℕ, {x | c + 1 / ((k : ℝ) + 1) < w₀ x}) ∪
          (⋃ k : ℕ, {x | w₀ x ≤ c - 1 / ((k : ℝ) + 1)}) := by
      intro x hx
      rcases lt_trichotomy (w₀ x) c with hlt | heq | hgt
      · right
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        simp only [Set.mem_ofPred_eq]
        linarith
      · exact False.elim (hx heq)
      · left
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        simp only [Set.mem_ofPred_eq]
        linarith
    have hunion0 : μ ((⋃ k : ℕ, {x | c + 1 / ((k : ℝ) + 1) < w₀ x}) ∪
        (⋃ k : ℕ, {x | w₀ x ≤ c - 1 / ((k : ℝ) + 1)})) = 0 :=
      le_antisymm ((measure_union_le _ _).trans (by
        rw [measure_iUnion_null h_gt, measure_iUnion_null h_lt, zero_add])) zero_le
    exact measure_mono_null hsub hunion0
  exact ae_iff.mpr h_null

/-- **Ergodicity implies $L^2(\mu)$ Cesàro convergence** (Section 2.3, eq. (2.21)):
if $\mu$ is an ergodic invariant probability measure for a Markov transition
kernel $\kappa$, then for every $\varphi \in L^2(\mu)$, the Cesàro time averages
$\frac{1}{m}\sum_{n=0}^{m-1} P_n\varphi$ converge to $\int \varphi\,\mathrm{d}\mu$ in $L^2(\mu)$
as $m \to \infty$. -/
theorem IsErgodicInvariantMeasure.hasCesaroL2ErgodicLimit {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α}
    (herg : IsErgodicInvariantMeasure κ μ) :
    HasCesaroL2ErgodicLimit κ μ := by
  have : IsProbabilityMeasure μ := herg.isProbabilityMeasure
  let hinv := herg.invariant
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := kernelMarkovOp hinv
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hone_ae : (⇑oneLp : α → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hinner_one : ∀ v : Lp ℝ 2 μ, ⟪v, oneLp⟫_ℝ = ∫ x, v x ∂μ := fun v ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone_ae] with x hx
    simp [hx]
  have hT_one : ∀ v : Lp ℝ 2 μ, ⟪T v, oneLp⟫_ℝ = ⟪v, oneLp⟫_ℝ := fun v ↦ by
    rw [hinner_one, hinner_one]
    have hTv := MemLp.coeFn_toLp (kernel_integral_memLp_two hinv (Lp.memLp v)).2.1
    change ∫ x, (kernelMarkovOp hinv v : α → ℝ) x ∂μ = ∫ x, v x ∂μ
    change ∫ x, ((kernel_integral_memLp_two hinv (Lp.memLp v)).2.1.toLp
      (fun x ↦ ∫ y, v y ∂(κ x)) : α → ℝ) x ∂μ = ∫ x, v x ∂μ
    rw [integral_congr_ae hTv]
    have hv_int : Integrable (⇑v : α → ℝ) (μ.bind κ) := by
      rw [hinv.def]
      exact (Lp.memLp v).integrable one_le_two
    have hb := Measure.integral_bind (Kernel.aemeasurable κ) hv_int
    rw [hinv.def] at hb
    exact hb.symm
  have hT_iter_one : ∀ (v : Lp ℝ 2 μ) (n : ℕ), ⟪T^[n] v, oneLp⟫_ℝ = ⟪v, oneLp⟫_ℝ := fun v n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hT_one, ih]
  intro φ hφ
  let u : Lp ℝ 2 μ := hφ.toLp φ
  have hu_int : ⟪u, oneLp⟫_ℝ = ∫ y, φ y ∂μ := by
    rw [hinner_one]
    exact integral_congr_ae (MemLp.coeFn_toLp hφ)
  let p : (T.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) :=
    (T.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto u
  have htend := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    T (norm_kernelMarkovOp_le hinv) u
  have hinner_tend :=
    ((continuous_id.inner (continuous_const (y := oneLp)) (𝕜 := ℝ)).tendsto
      (p : Lp ℝ 2 μ)).comp htend
  have h_birk_one : ∀ m : ℕ, 1 ≤ m →
      ⟪birkhoffAverage ℝ T id m u, oneLp⟫_ℝ = ∫ y, φ y ∂μ := fun m hm ↦ by
    rw [birkhoffAverage, birkhoffSum]
    simp only [id_eq]
    rw [inner_smul_left, sum_inner]
    simp_rw [RCLike.conj_to_real, hT_iter_one u _, hu_int, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
  have hp_inner : ⟪(p : Lp ℝ 2 μ), oneLp⟫_ℝ = ∫ y, φ y ∂μ := by
    have hconst_tend : Tendsto (fun m : ℕ ↦ ⟪birkhoffAverage ℝ T id m u, oneLp⟫_ℝ)
        atTop (𝓝 (∫ y, φ y ∂μ)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (h_birk_one m hm).symm⟩)
    exact tendsto_nhds_unique hinner_tend hconst_tend
  obtain ⟨c, hpc⟩ := eq_const_ae_of_eqLocus_kernelMarkovOp herg p.2
  have hc_eq : c = ∫ y, φ y ∂μ := by
    have h1 : ⟪(p : Lp ℝ 2 μ), oneLp⟫_ℝ = c := by
      rw [hinner_one]
      have hint_c : ∫ x, ((p : Lp ℝ 2 μ) : α → ℝ) x ∂μ = ∫ _ : α, c ∂μ :=
        integral_congr_ae hpc
      rw [hint_c, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact h1.symm.trans hp_inner
  let mφ : ℝ := ∫ y, φ y ∂μ
  let mLp : Lp ℝ 2 μ := (memLp_const mφ).toLp (fun _ ↦ mφ)
  have hp_eq : (p : Lp ℝ 2 μ) = mLp := by
    apply Lp.ext
    filter_upwards [hpc, MemLp.coeFn_toLp (memLp_const mφ)] with x hx1 hx2
    rw [hx1, hx2, hc_eq]
  rw [hp_eq] at htend
  have hnorm_tend : Tendsto (fun m : ℕ ↦ ‖birkhoffAverage ℝ T id m u - mLp‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have h1 := ((htend.sub (tendsto_const_nhds (x := mLp))).norm.pow 2)
    simpa using h1
  refine hnorm_tend.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hbirk_ae : (⇑(birkhoffAverage ℝ T id m u) : α → ℝ) =ᵐ[μ] kernelCesaroAvg κ m φ := by
    have hsum_ae : (⇑(∑ n ∈ Finset.range m, T^[n] u) : α → ℝ) =ᵐ[μ]
        fun x ↦ ∑ n ∈ Finset.range m, (T^[n] u : α → ℝ) x :=
      Lp.coeFn_fun_finsetSum (Finset.range m) (fun n ↦ T^[n] u)
    have hsmul_ae : (⇑((m : ℝ)⁻¹ • ∑ n ∈ Finset.range m, T^[n] u) : α → ℝ) =ᵐ[μ]
        fun x ↦ (m : ℝ)⁻¹ * (⇑(∑ n ∈ Finset.range m, T^[n] u) : α → ℝ) x :=
      Lp.coeFn_smul (m : ℝ)⁻¹ _
    have hiter_all : ∀ᵐ x ∂μ, ∀ n ∈ Finset.range m,
        (T^[n] u : α → ℝ) x = ∫ y, φ y ∂((κ ^ n) x) :=
      (ae_all_iff.mpr fun n ↦ iterate_kernelMarkovOp hinv hφ n).mono
        fun x hx n _ ↦ hx n
    filter_upwards [hsmul_ae, hsum_ae, hiter_all] with x hsm hsu hit
    rw [birkhoffAverage, birkhoffSum]
    simp only [id_eq]
    rw [hsm, hsu]
    simp only [kernelCesaroAvg_def]
    congr 1
    exact Finset.sum_congr rfl fun n hn ↦ hit n hn
  have hdiff_ae : (⇑(birkhoffAverage ℝ T id m u - mLp) : α → ℝ) =ᵐ[μ]
      fun x ↦ kernelCesaroAvg κ m φ x - mφ := by
    filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ T id m u) mLp, hbirk_ae,
      MemLp.coeFn_toLp (memLp_const mφ)] with x hsub hb hmL
    rw [hsub, Pi.sub_apply, hb, hmL]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hdiff_ae] with x hx
  change (⇑(birkhoffAverage ℝ T id m u - mLp) : α → ℝ) x *
      (⇑(birkhoffAverage ℝ T id m u - mLp) : α → ℝ) x =
    (kernelCesaroAvg κ m φ x - mφ) ^ 2
  rw [hx, sq]

/-- **Unique ergodicity implies $L^2(\mu)$ Cesàro convergence** (Section 2.3, eq. (2.21)). -/
theorem IsUniquelyErgodicKernel.hasCesaroL2ErgodicLimit {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] (huniq : IsUniquelyErgodicKernel κ)
    {μ : Measure α} (hμ : IsInvariantProbMeasure κ μ) :
    HasCesaroL2ErgodicLimit κ μ :=
  (huniq.isErgodicInvariantMeasure hμ).hasCesaroL2ErgodicLimit

/-- Equivalence between `IsErgodicInvariantMeasure` and the $L^2(\mu)$ Cesàro ergodic limit
definition (eq. (2.21)) for any invariant probability measure $\mu$ of a Markov
kernel $\kappa$. -/
theorem isErgodicInvariantMeasure_iff_hasCesaroL2ErgodicLimit {α : Type*} [MeasurableSpace α]
    {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α}
    (hμ : IsInvariantProbMeasure κ μ) :
    IsErgodicInvariantMeasure κ μ ↔ HasCesaroL2ErgodicLimit κ μ := by
  refine ⟨fun herg ↦ herg.hasCesaroL2ErgodicLimit, fun hlim ↦ ⟨hμ, fun A hA ↦ ?_⟩⟩
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let φ : α → ℝ := A.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hA.measurableSet
  have hφ_mem : MemLp φ 2 μ :=
    MemLp.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ A <;> simp [φ, hx])
  have htend := hlim φ hφ_mem
  have havg_ae : ∀ m : ℕ, 1 ≤ m →
      (fun x ↦ (kernelCesaroAvg κ m φ x - ∫ y, φ y ∂μ) ^ 2) =ᵐ[μ]
        fun x ↦ (φ x - μ.real A) ^ 2 := fun m hm ↦ by
    have hpow_ae : ∀ n : ℕ, (fun x ↦ ∫ y, φ y ∂((κ ^ n) x)) =ᵐ[μ] φ := fun n ↦ by
      induction n with
      | zero =>
        refine Eventually.of_forall fun x ↦ ?_
        dsimp only
        rw [pow_zero, Kernel.one_def, Kernel.id_apply]
        exact integral_dirac' _ _ hφ_meas.stronglyMeasurable
      | succ n ih =>
        have hstep_ae : (fun x ↦ ∫ y, φ y ∂((κ ^ (n + 1)) x)) =ᵐ[μ]
            fun x ↦ ∫ z, (∫ y, φ y ∂((κ ^ n) z)) ∂(κ x) := by
          refine Eventually.of_forall fun x ↦ ?_
          dsimp only
          have hcomp_x : (κ ^ (n + 1)) x = ((κ ^ n) ∘ₖ κ) x := by
            rw [pow_succ]; rfl
          rw [hcomp_x]
          have hint_n1 : Integrable φ (((κ ^ n) ∘ₖ κ) x) :=
            Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ A <;> simp [φ, hy])
          exact Kernel.integral_comp hint_n1
        have ih_κ : ∀ᵐ x ∂μ, (fun z ↦ ∫ y, φ y ∂((κ ^ n) z)) =ᵐ[κ x] φ := by
          have h1 := ae_of_ae_invariant_pow hμ.invariant 1 ih
          rwa [pow_one] at h1
        have h1_ae : (fun x ↦ ∫ y, φ y ∂(κ x)) =ᵐ[μ] φ := by
          filter_upwards [hA.ae_apply_eq_indicator] with x hx
          dsimp [φ]
          rw [integral_indicator_one hA.measurableSet, measureReal_def, hx]
          by_cases hxA : x ∈ A <;> simp [hxA]
        filter_upwards [hstep_ae, ih_κ, h1_ae] with x hx1 hx2 hx3
        rw [hx1, integral_congr_ae hx2, hx3]
    have hall : ∀ᵐ x ∂μ, ∀ n ∈ Finset.range m, ∫ y, φ y ∂((κ ^ n) x) = φ x :=
      (ae_all_iff.mpr hpow_ae).mono fun x hx n _ ↦ hx n
    have hint_φ : ∫ y, φ y ∂μ = μ.real A := by
      dsimp [φ]
      rw [integral_indicator_one hA.measurableSet]
    filter_upwards [hall] with x hx
    rw [hint_φ, kernelCesaroAvg_def, Finset.sum_congr rfl hx, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]
  have hconst_int : ∀ m : ℕ, 1 ≤ m →
      ∫ x, (kernelCesaroAvg κ m φ x - ∫ y, φ y ∂μ) ^ 2 ∂μ =
        ∫ x, (φ x - μ.real A) ^ 2 ∂μ := fun m hm ↦
    integral_congr_ae (havg_ae m hm)
  have htend_const : Tendsto
      (fun m : ℕ ↦ ∫ x, (kernelCesaroAvg κ m φ x - ∫ y, φ y ∂μ) ^ 2 ∂μ)
      atTop (𝓝 (∫ x, (φ x - μ.real A) ^ 2 ∂μ)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ (hconst_int m hm).symm⟩)
  have hzero_int : ∫ x, (φ x - μ.real A) ^ 2 ∂μ = 0 := tendsto_nhds_unique htend_const htend
  have h_ae_eq : (fun x ↦ (φ x - μ.real A) ^ 2) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg _) ?_).mp
      hzero_int
    exact Integrable.of_bound ((hφ_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      4 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : |φ x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [φ, hx]
        have h2 : |μ.real A| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        have h3 : |φ x - μ.real A| ≤ 2 := (abs_sub _ _).trans (by linarith)
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2)
  have hφ_const : ∀ᵐ x ∂μ, φ x = μ.real A :=
    h_ae_eq.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  by_cases h0 : μ.real A = 0
  · left
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top μ A)
  · right
    have h_ae_mem : ∀ᵐ x ∂μ, x ∈ A := by
      filter_upwards [hφ_const] with x hx
      by_contra hxA
      simp [φ, hxA] at hx
      exact h0 hx.symm
    have h_ae_one : ∀ᵐ x ∂μ, φ x = 1 := h_ae_mem.mono fun x hx ↦ by simp [φ, hx]
    have hμA_real : μ.real A = 1 := by
      have : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
      obtain ⟨x, hx1, hx2⟩ := (hφ_const.and h_ae_one).exists
      exact hx1.symm.trans hx2
    rw [measureReal_def] at hμA_real
    exact (ENNReal.toReal_eq_one_iff (μ A)).mp hμA_real

end Papers.arxiv_2408_02935
