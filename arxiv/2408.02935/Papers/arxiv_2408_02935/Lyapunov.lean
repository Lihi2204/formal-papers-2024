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

public import Papers.arxiv_2408_02935.StochConv

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2408_02935.Solvability

/-!
# Lyapunov Structure of the DIEG Scheme (`arXiv:2408.02935v2`, Section 3.1)

Formalizes the Lyapunov analysis in Section 3.1 of Zhihui Liu, *"Numerical Ergodicity of Stochastic
Allen--Cahn Equation driven by Multiplicative White Noise"* (`arXiv:2408.02935v2`), building on
`Papers.arxiv_2408_02935.StochConv`:

1. **Transformed process $Y^N_j = X^N_j - W^N_j$ and eq. (3.4)**:
   - Shifted process `transformedProcess` and its one-step evolution equation
     `transformedProcess_step`.
   - Hilbert energy identity (`two_mul_inner_sub_self`, `transformedProcess_energy_identity`),
     pointwise and $L^2(0, 1)$ shifted drift dissipativity bounds (`two_mul_drift_shifted_le`,
     `two_mul_inner_projNemytskiiDrift_add_le`), and deterministic stepwise dissipation
     `transformedProcess_step_dissipation_le`.
2. **Inductive $L^2(\mu)$-integrability of DIEG iterates**:
   - Under `IsCondGaussianNoise` and initial $L^2(\mu)$ integrability, `memLp_dieg_iterates`,
     `integrable_norm_sq_dieg_iterates`, and `integrable_norm_sq_transformedProcess` prove that
     $X^N_j, Y^N_j \in L^2(\mu)$ for every step $j \in \mathbb{N}$ via the lower Lipschitz bound on
     $\hat F$.
3. **Proposition 3.1 (eq. (3.3)) and Remark 3.1**:
   - `dieg_lyapunov_moment_bound` establishes the shifted decay bound for $Y^N_j$, the
     $\tau$-uniform geometric second-moment bound with factor $2$, and the literal factor-1
     eq. (3.3) bound
     $\mathbb{E}[\|X^N_j\|^2] \le e^{-\gamma_1 j \tau} \mathbb{E}[\|X^N_0\|^2] + C_1$
     (with existential packaging `dieg_lyapunov_moment_bound_exists`).
   - `dieg_one_step_lyapunov_drift` formalizes Remark 3.1 for the quadratic Lyapunov function
     $V(x) = \|x\|^2$ (`lyapunovFun`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal Real Topology

namespace Papers.arxiv_2408_02935

private lemma integral_le_of_nonneg_of_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg : Integrable g μ) (hle : ∀ ω, f ω ≤ g ω) :
    ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hle
  · rw [integral_undef hf]
    exact integral_nonneg fun ω ↦ (hf_nn ω).trans (hle ω)

/-! ### 1. Transformed Process $Y^N_j$, Eq. (3.4), and Stepwise Dissipation -/

/-- The shifted process $Y^N_j := X^N_j - W^N_j \in V_N$ introduced in the proof of Proposition 3.1
(line 465). -/
def transformedProcess {N : ℕ} (X W : ℕ → GalerkinSpace N) (j : ℕ) : GalerkinSpace N :=
  X j - W j

theorem transformedProcess_def {N : ℕ} (X W : ℕ → GalerkinSpace N) (j : ℕ) :
    transformedProcess X W j = X j - W j := by rfl

@[simp]
theorem transformedProcess_apply {N : ℕ} (X W : ℕ → GalerkinSpace N) (j : ℕ) :
    transformedProcess X W j = X j - W j := by rfl

theorem transformedProcess_zero_discreteStochConv (τ : ℝ) {N : ℕ}
    (X η : ℕ → GalerkinSpace N) :
    transformedProcess X (discreteStochConv τ η) 0 = X 0 := by
  simp

/-- **Equation (3.4)**: if $X^N$ satisfies the DIEG step
$\hat F(X^N_{j+1}) = X^N_j + \eta_j$ and $W^N$ is `discreteStochConv τ η`, then for all
$j \in \mathbb{N}$ and $\tau \ge 0$,
$Y^N_{j+1} - Y^N_j = \tau \Delta_N Y^N_{j+1} + \tau \mathcal{P}_N F(Y^N_{j+1} + W^N_{j+1})$. -/
theorem transformedProcess_step {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (X η : ℕ → GalerkinSpace N) (j : ℕ)
    (hstep : implicitDriftOp f τ (X (j + 1)) = X j + η j) :
    let W := discreteStochConv τ η
    let Y := transformedProcess X W
    Y (j + 1) - Y j =
      τ • galerkinLaplacian (Y (j + 1)) +
        τ • projNemytskiiDrift f (Y (j + 1) + W (j + 1)) := by
  intro W Y
  have hW := sub_smul_galerkinLaplacian_discreteStochConv_succ hτ η j
  have hYW : Y (j + 1) + W (j + 1) = X (j + 1) := sub_add_cancel (X (j + 1)) (W (j + 1))
  rw [hYW]
  ext k
  have hkX := congrArg (fun u : GalerkinSpace N ↦ u k) hstep
  have hkW := congrArg (fun u : GalerkinSpace N ↦ u k) hW
  simp only [Y, W, transformedProcess_apply, implicitDriftOp_def, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, galerkinLaplacian_apply] at hkX hkW ⊢
  linarith

/-- Hilbert inner-product identity (line 480):
$2 \langle u - v, u \rangle = \|u\|^2 - \|v\|^2 + \|u - v\|^2$ for all $u, v \in V_N$. -/
theorem two_mul_inner_sub_self {N : ℕ} (u v : GalerkinSpace N) :
    2 * ⟪u - v, u⟫_ℝ = ‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2 := by
  have h1 := norm_sub_sq_real u v
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u v]
  linarith

/-- Halved Hilbert inner-product identity (line 480):
$\langle u - v, u \rangle = \frac{1}{2} (\|u\|^2 - \|v\|^2 + \|u - v\|^2)$. -/
theorem inner_sub_self_eq {N : ℕ} (u v : GalerkinSpace N) :
    ⟪u - v, u⟫_ℝ = (1 / 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2) := by
  linarith [two_mul_inner_sub_self u v]

/-- Energy identity obtained by testing eq. (3.4) with $Y^N_{j+1}$ (lines 485–489):
$\|Y^N_{j+1}\|^2 - \|Y^N_j\|^2 + \|Y^N_{j+1} - Y^N_j\|^2 + 2 \tau \|\nabla Y^N_{j+1}\|^2
= 2 \tau \langle Y^N_{j+1}, \mathcal{P}_N F(Y^N_{j+1} + W^N_{j+1}) \rangle$. -/
theorem transformedProcess_energy_identity {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (X η : ℕ → GalerkinSpace N) (j : ℕ)
    (hstep : implicitDriftOp f τ (X (j + 1)) = X j + η j) :
    let W := discreteStochConv τ η
    let Y := transformedProcess X W
    ‖Y (j + 1)‖ ^ 2 - ‖Y j‖ ^ 2 + ‖Y (j + 1) - Y j‖ ^ 2 +
      2 * τ * (gradNorm (Y (j + 1))) ^ 2 =
      2 * τ * ⟪Y (j + 1), projNemytskiiDrift f (Y (j + 1) + W (j + 1))⟫_ℝ := by
  intro W Y
  have hdiff : Y (j + 1) - Y j =
      τ • galerkinLaplacian (Y (j + 1)) +
        τ • projNemytskiiDrift f (Y (j + 1) + W (j + 1)) :=
    transformedProcess_step hτ X η j hstep
  have hinner : 2 * ⟪Y (j + 1) - Y j, Y (j + 1)⟫_ℝ =
      2 * ⟪τ • galerkinLaplacian (Y (j + 1)) +
        τ • projNemytskiiDrift f (Y (j + 1) + W (j + 1)), Y (j + 1)⟫_ℝ := by
    rw [hdiff]
  rw [two_mul_inner_sub_self, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, inner_galerkinLaplacian_self,
    real_inner_comm (Y (j + 1)) (projNemytskiiDrift f (Y (j + 1) + W (j + 1)))] at hinner
  linarith

/-- Explicit constant $C_0(K_2, K_3, K_4, K_5, \epsilon) > 0$ governing the shifted drift
dissipation estimate for $Y^N_{j+1}$. -/
noncomputable def driftDissipationConst (K₂ K₃ K₄ K₅ ε : ℝ) : ℝ :=
  4 * |K₄| + (8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2) + (4 * |K₃| + 2 * K₅ ^ 2 + 1)

theorem driftDissipationConst_def (K₂ K₃ K₄ K₅ ε : ℝ) :
    driftDissipationConst K₂ K₃ K₄ K₅ ε =
      4 * |K₄| + (8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2) + (4 * |K₃| + 2 * K₅ ^ 2 + 1) := by rfl

theorem driftDissipationConst_pos (K₂ K₃ K₄ K₅ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < driftDissipationConst K₂ K₃ K₄ K₅ ε := by
  rw [driftDissipationConst_def]
  positivity

/-- Pointwise shifted drift coercivity bound under `HasDriftCoercivity f K₂ K₃` (2.6) and
`HasPolynomialGrowth f K₄ K₅ p` (2.7): for any $\epsilon > 0$ and $y, w \in \mathbb{R}$,
$2 f(y + w) y \le (2 K_2 + \epsilon) y^2 + C_0 (|w|^{p + 1} + w^2 + 1)$. -/
theorem two_mul_drift_shifted_le {f : ℝ → ℝ} {K₂ K₃ K₄ K₅ p : ℝ}
    (hcoe : HasDriftCoercivity f K₂ K₃) (hgro : HasPolynomialGrowth f K₄ K₅ p)
    {ε : ℝ} (hε : 0 < ε) (y w : ℝ) :
    2 * (f (y + w) * y) ≤
      (2 * K₂ + ε) * y ^ 2 +
        driftDissipationConst K₂ K₃ K₄ K₅ ε * (|w| ^ (p + 1) + w ^ 2 + 1) := by
  have hcoe_pt := hasDriftCoercivity_iff.mp hcoe
  obtain ⟨hp1, hgro_pt⟩ := hasPolynomialGrowth_iff.mp hgro
  set x : ℝ := y + w
  have hy_eq : y = x - w := by dsimp [x]; ring
  have hp0 : 0 ≤ p := by linarith
  have h1 : 0 ≤ 4 * |K₄| * |w| ^ (p + 1) := by positivity
  have h2 : 0 ≤ (8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2) * w ^ 2 := by positivity
  have h3 : 0 ≤ 4 * |K₃| + 2 * K₅ ^ 2 + 1 := by positivity
  have hR_bound : 4 * |K₄| * |w| ^ (p + 1) +
      (8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2) * w ^ 2 + (4 * |K₃| + 2 * K₅ ^ 2 + 1) ≤
      driftDissipationConst K₂ K₃ K₄ K₅ ε * (|w| ^ (p + 1) + w ^ 2 + 1) := by
    rw [driftDissipationConst_def]
    have hA : 0 ≤ 4 * |K₄| := by positivity
    have hB : 0 ≤ 8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2 := by positivity
    have hC : 0 ≤ 4 * |K₃| + 2 * K₅ ^ 2 + 1 := by positivity
    have hwp : 0 ≤ |w| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg w) (p + 1)
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith
  have hcase : 2 * (f x * y) ≤ (2 * K₂ + ε) * y ^ 2 +
      (4 * |K₄| * |w| ^ (p + 1) +
        (8 * |K₂| + 4 * ε + K₂ ^ 2 / ε + 2) * w ^ 2 + (4 * |K₃| + 2 * K₅ ^ 2 + 1)) := by
    by_cases hxw : |w| ≤ |x|
    · by_cases hx0 : x = 0
      · have hw0 : w = 0 :=
          abs_eq_zero.mp (le_antisymm (by simpa [hx0] using hxw) (abs_nonneg w))
        have hy0 : y = 0 := by rw [hy_eq, hx0, hw0, sub_zero]
        rw [hy0, mul_zero, mul_zero, sq, mul_zero, mul_zero, zero_add]
        positivity
      · have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hwx_le : |x * w| ≤ x ^ 2 := by
          rw [abs_mul, ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left hxw (abs_nonneg x)
        have hxy_nn : 0 ≤ x * y := by
          rw [hy_eq, mul_sub]
          linarith [(abs_le.mp hwx_le).2]
        have hxy_le : x * y ≤ 2 * x ^ 2 := by
          rw [hy_eq, mul_sub]
          linarith [(abs_le.mp hwx_le).1]
        have hcoe_x := hcoe_pt x
        rw [sq_abs] at hcoe_x
        have hmul := mul_le_mul_of_nonneg_right hcoe_x hxy_nn
        have hK3 : K₃ * (x * y) ≤ 2 * |K₃| * x ^ 2 := by
          calc K₃ * (x * y) ≤ |K₃| * (x * y) :=
                mul_le_mul_of_nonneg_right (le_abs_self K₃) hxy_nn
            _ ≤ |K₃| * (2 * x ^ 2) :=
                mul_le_mul_of_nonneg_left hxy_le (abs_nonneg K₃)
            _ = 2 * |K₃| * x ^ 2 := by ring
        have hfx_x2 : x ^ 2 * (f x * y) ≤ x ^ 2 * (K₂ * (x * y) + 2 * |K₃|) := by
          calc x ^ 2 * (f x * y) = (f x * x) * (x * y) := by ring
            _ ≤ (K₂ * x ^ 2 + K₃) * (x * y) := hmul
            _ = x ^ 2 * (K₂ * (x * y)) + K₃ * (x * y) := by ring
            _ ≤ x ^ 2 * (K₂ * (x * y)) + 2 * |K₃| * x ^ 2 := by linarith
            _ = x ^ 2 * (K₂ * (x * y) + 2 * |K₃|) := by ring
        have hfx : f x * y ≤ K₂ * y ^ 2 + K₂ * (w * y) + 2 * |K₃| := by
          have hcancel := le_of_mul_le_mul_left hfx_x2 hx2_pos
          have hxy_expand : K₂ * (x * y) = K₂ * y ^ 2 + K₂ * (w * y) := by
            dsimp [x]; ring
          linarith
        have hyoung : 2 * (K₂ * (w * y)) ≤ ε * y ^ 2 + (K₂ ^ 2 / ε) * w ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt ε * y - (K₂ / Real.sqrt ε) * w) ^ 2 := sq_nonneg _
          have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          have hexp : (Real.sqrt ε * y - (K₂ / Real.sqrt ε) * w) ^ 2 =
              ε * y ^ 2 + (K₂ ^ 2 / ε) * w ^ 2 - 2 * (K₂ * (w * y)) := by
            calc (Real.sqrt ε * y - (K₂ / Real.sqrt ε) * w) ^ 2
                = (Real.sqrt ε) ^ 2 * y ^ 2 + (K₂ ^ 2 / (Real.sqrt ε) ^ 2) * w ^ 2 -
                    2 * (Real.sqrt ε * (K₂ / Real.sqrt ε)) * (w * y) := by ring
              _ = ε * y ^ 2 + (K₂ ^ 2 / ε) * w ^ 2 - 2 * (K₂ * (w * y)) := by
                  rw [Real.sq_sqrt hε.le, mul_div_cancel₀ _ hsqrt_ne]; ring
          linarith
        have h8K2 : 0 ≤ (8 * |K₂| + 4 * ε + 2) * w ^ 2 := by positivity
        have h2K5 : 0 ≤ 2 * K₅ ^ 2 + 1 := by positivity
        linarith
    · push Not at hxw
      have hy_abs : |y| ≤ 2 * |w| := by
        rw [hy_eq]
        have hsub : |x - w| ≤ |x| + |w| := abs_sub x w
        linarith
      have hy2_le : y ^ 2 ≤ 4 * w ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
        rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      have hK2_y2 : -(2 * K₂ + ε) * y ^ 2 ≤ (8 * |K₂| + 4 * ε) * w ^ 2 := by
        calc -(2 * K₂ + ε) * y ^ 2 ≤ (2 * |K₂| + ε) * y ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg y)
              linarith [neg_le_abs K₂]
          _ ≤ (2 * |K₂| + ε) * (4 * w ^ 2) :=
              mul_le_mul_of_nonneg_left hy2_le (by positivity)
          _ = (8 * |K₂| + 4 * ε) * w ^ 2 := by ring
      have hxp_le : |x| ^ p ≤ |w| ^ p :=
        Real.rpow_le_rpow (abs_nonneg x) hxw.le hp0
      have hfx_abs : |f x| ≤ |K₄| * |w| ^ p + |K₅| := by
        have h1 := hgro_pt x
        have h2 : K₄ * |x| ^ p ≤ |K₄| * |x| ^ p :=
          mul_le_mul_of_nonneg_right (le_abs_self K₄) (Real.rpow_nonneg (abs_nonneg x) p)
        have h3 : |K₄| * |x| ^ p ≤ |K₄| * |w| ^ p :=
          mul_le_mul_of_nonneg_left hxp_le (abs_nonneg K₄)
        have h4 : K₅ ≤ |K₅| := le_abs_self K₅
        linarith
      have hwp1 : |w| ^ p * |w| = |w| ^ (p + 1) :=
        (Real.rpow_add_one' (abs_nonneg w) (by linarith)).symm
      have h2fxy : 2 * (f x * y) ≤ 4 * |K₄| * |w| ^ (p + 1) + 2 * w ^ 2 + 2 * K₅ ^ 2 := by
        have h5 : 4 * |K₅| * |w| ≤ 2 * w ^ 2 + 2 * K₅ ^ 2 := by
          have hsq : 0 ≤ 2 * (|w| - |K₅|) ^ 2 := by positivity
          have hexp : 2 * (|w| - |K₅|) ^ 2 = 2 * w ^ 2 + 2 * K₅ ^ 2 - 4 * |K₅| * |w| := by
            calc 2 * (|w| - |K₅|) ^ 2 = 2 * |w| ^ 2 + 2 * |K₅| ^ 2 - 4 * |K₅| * |w| := by ring
              _ = 2 * w ^ 2 + 2 * K₅ ^ 2 - 4 * |K₅| * |w| := by rw [sq_abs, sq_abs]
          linarith
        calc 2 * (f x * y) ≤ 2 * |f x * y| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
          _ = 2 * (|f x| * |y|) := by rw [abs_mul]
          _ ≤ 2 * ((|K₄| * |w| ^ p + |K₅|) * (2 * |w|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hfx_abs hy_abs (abs_nonneg y) (by positivity)) zero_le_two
          _ = 4 * |K₄| * (|w| ^ p * |w|) + 4 * |K₅| * |w| := by ring
          _ = 4 * |K₄| * |w| ^ (p + 1) + 4 * |K₅| * |w| := by rw [hwp1]
          _ ≤ 4 * |K₄| * |w| ^ (p + 1) + 2 * w ^ 2 + 2 * K₅ ^ 2 := by linarith
      have hK2sq_nn : 0 ≤ (K₂ ^ 2 / ε) * w ^ 2 := by positivity
      have h4K3_nn : 0 ≤ 4 * |K₃| + 1 := by positivity
      linarith
  linarith

/-- Spatial $L^2(0, 1)$ inner-product bound for the shifted Nemytskii drift
$2 \langle y, \mathcal{P}_N F(y + w) \rangle$ on $V_N$: under `HasDriftCoercivity f K₂ K₃` and
`HasPolynomialGrowth f K₄ K₅ p`, for any $\epsilon > 0$ and $y, w \in V_N$,
$2 \langle y, \mathcal{P}_N F(y + w) \rangle \le (2 K_2 + \epsilon) \|y\|^2 +
C_0 (\|w\|_{L^{p+1}(0, 1)}^{p+1} + \|w\|^2 + 1)$. -/
theorem two_mul_inner_projNemytskiiDrift_add_le {f : ℝ → ℝ} (hf : Continuous f)
    {K₂ K₃ K₄ K₅ p : ℝ} (hcoe : HasDriftCoercivity f K₂ K₃)
    (hgro : HasPolynomialGrowth f K₄ K₅ p) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (y w : GalerkinSpace N) :
    2 * ⟪y, projNemytskiiDrift f (y + w)⟫_ℝ ≤
      (2 * K₂ + ε) * ‖y‖ ^ 2 +
        driftDissipationConst K₂ K₃ K₄ K₅ ε *
          (spatialLqNormPow (p + 1) w + ‖w‖ ^ 2 + 1) := by
  obtain ⟨hp1, _⟩ := hasPolynomialGrowth_iff.mp hgro
  rw [inner_projNemytskiiDrift hf, ← intervalIntegral.integral_const_mul,
    ← integral_galerkinFun_sq y, ← integral_galerkinFun_sq w, spatialLqNormPow_def]
  have hp1_nn : 0 ≤ p + 1 := by linarith
  have hint_lhs : IntervalIntegrable
      (fun ξ ↦ 2 * (galerkinFun y ξ * f (galerkinFun (y + w) ξ))) volume 0 1 :=
    (continuous_const.mul ((continuous_galerkinFun y).mul
      (hf.comp (continuous_galerkinFun (y + w))))).intervalIntegrable 0 1
  have hint_y2 : IntervalIntegrable (fun ξ ↦ (galerkinFun y ξ) ^ 2) volume 0 1 :=
    ((continuous_galerkinFun y).pow 2).intervalIntegrable 0 1
  have hint_wp : IntervalIntegrable (fun ξ ↦ |galerkinFun w ξ| ^ (p + 1)) volume 0 1 :=
    ((continuous_abs.comp (continuous_galerkinFun w)).rpow_const
      fun _ ↦ Or.inr hp1_nn).intervalIntegrable 0 1
  have hint_w2 : IntervalIntegrable (fun ξ ↦ (galerkinFun w ξ) ^ 2) volume 0 1 :=
    ((continuous_galerkinFun w).pow 2).intervalIntegrable 0 1
  set C₀ : ℝ := driftDissipationConst K₂ K₃ K₄ K₅ ε
  have hrhs_eq : (∫ ξ in (0 : ℝ)..1, ((2 * K₂ + ε) * (galerkinFun y ξ) ^ 2 +
        C₀ * (|galerkinFun w ξ| ^ (p + 1) + (galerkinFun w ξ) ^ 2 + 1))) =
      (2 * K₂ + ε) * (∫ ξ in (0 : ℝ)..1, (galerkinFun y ξ) ^ 2) +
        C₀ * ((∫ ξ in (0 : ℝ)..1, |galerkinFun w ξ| ^ (p + 1)) +
          (∫ ξ in (0 : ℝ)..1, (galerkinFun w ξ) ^ 2) + 1) := by
    rw [intervalIntegral.integral_add (hint_y2.const_mul _)
        (((hint_wp.add hint_w2).add intervalIntegrable_const).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_wp.add hint_w2) intervalIntegrable_const,
      intervalIntegral.integral_add hint_wp hint_w2, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  rw [← hrhs_eq]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
    ((hint_y2.const_mul _).add (((hint_wp.add hint_w2).add intervalIntegrable_const).const_mul _))
    fun ξ _ ↦ ?_
  rw [galerkinFun_add, mul_comm (galerkinFun y ξ)]
  exact two_mul_drift_shifted_le hcoe hgro hε (galerkinFun y ξ) (galerkinFun w ξ)

/-- Deterministic stepwise dissipation inequality for $Y^N_{j+1}$ (lines 482–520):
under `HasDriftCoercivity f K₂ K₃` and `HasPolynomialGrowth f K₄ K₅ p`, for any $\tau \ge 0$ and
$\epsilon > 0$,
$(1 + \tau (2 (\lambda_1 - K_2) - \epsilon)) \|Y^N_{j+1}\|^2 \le \|Y^N_j\|^2 +
\tau C_0 (\|W^N_{j+1}\|_{L^{p+1}(0, 1)}^{p+1} + \|W^N_{j+1}\|^2 + 1)$. -/
theorem transformedProcess_step_dissipation_le {f : ℝ → ℝ} (hf : Continuous f)
    {K₂ K₃ K₄ K₅ p : ℝ} (hcoe : HasDriftCoercivity f K₂ K₃)
    (hgro : HasPolynomialGrowth f K₄ K₅ p) {τ : ℝ} (hτ : 0 ≤ τ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (X η : ℕ → GalerkinSpace N) (j : ℕ)
    (hstep : implicitDriftOp f τ (X (j + 1)) = X j + η j) :
    let W := discreteStochConv τ η
    let Y := transformedProcess X W
    (1 + τ * (2 * (lambdaOne - K₂) - ε)) * ‖Y (j + 1)‖ ^ 2 ≤
      ‖Y j‖ ^ 2 +
        τ * driftDissipationConst K₂ K₃ K₄ K₅ ε *
          (spatialLqNormPow (p + 1) (W (j + 1)) + ‖W (j + 1)‖ ^ 2 + 1) := by
  intro W Y
  have henergy := transformedProcess_energy_identity hτ X η j hstep
  have hpoin := poincare_ineq (Y (j + 1))
  have hdrift := two_mul_inner_projNemytskiiDrift_add_le hf hcoe hgro hε (Y (j + 1)) (W (j + 1))
  have hdiff_sq : 0 ≤ ‖Y (j + 1) - Y j‖ ^ 2 := sq_nonneg _
  have hpoin_τ : 2 * τ * (lambdaOne * ‖Y (j + 1)‖ ^ 2) ≤ 2 * τ * (gradNorm (Y (j + 1))) ^ 2 :=
    mul_le_mul_of_nonneg_left hpoin (by positivity)
  have hdrift_τ := mul_le_mul_of_nonneg_left hdrift hτ
  linarith

/-- Stepwise geometric decay induction for $\mathbb{E}[\|Y^N_j\|^2]$ (lines 515–525):
if $(1 + \alpha \tau) a_{j+1} \le a_j + \tau M$ for all $j \in \mathbb{N}$ with $\alpha > 0$,
$\tau > 0$, and $M \ge 0$, then $a_j \le (1 + \alpha \tau)^{-j} a_0 + M / \alpha$ for all
$j \in \mathbb{N}$. -/
theorem geom_decay_of_step_recurrence {α τ M : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hM : 0 ≤ M)
    (a : ℕ → ℝ) (hstep : ∀ j : ℕ, (1 + α * τ) * a (j + 1) ≤ a j + τ * M) (j : ℕ) :
    a j ≤ ((1 + α * τ)⁻¹) ^ j * a 0 + M / α := by
  have h1ατ : 0 < 1 + α * τ := by positivity
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    have : 0 ≤ M / α := div_nonneg hM hα.le
    linarith
  | succ j ih =>
    have hrec : (1 + α * τ) * a (j + 1) ≤
        ((1 + α * τ)⁻¹) ^ j * a 0 + (1 + α * τ) * (M / α) := by
      have h1 := hstep j
      have halg : M / α + τ * M = (1 + α * τ) * (M / α) := by
        field_simp [hα.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrec (inv_pos.mpr h1ατ).le
    rw [inv_mul_cancel_left₀ h1ατ.ne', mul_add, ← mul_assoc, ← pow_succ',
      inv_mul_cancel_left₀ h1ατ.ne'] at hmul
    exact hmul

/-- Parallelogram / triangle norm-squared inequality on $V_N$:
$\|u + v\|^2 \le 2 \|u\|^2 + 2 \|v\|^2$. -/
theorem norm_add_sq_le_two_mul {N : ℕ} (u v : GalerkinSpace N) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  have h3 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith

/-- Weighted Young / Cauchy–Schwarz norm-squared inequality on $V_N$: for any $\delta > 0$,
$\|u + v\|^2 \le (1 + \delta) \|u\|^2 + (1 + \delta^{-1}) \|v\|^2$. -/
theorem norm_add_sq_le_weighted {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (u v : GalerkinSpace N) :
    ‖u + v‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 + (1 + δ⁻¹) * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsq : 0 ≤ (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖) ^ 2 =
      δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
    calc (Real.sqrt δ * ‖u‖ - (Real.sqrt δ)⁻¹ * ‖v‖) ^ 2
        = (Real.sqrt δ) ^ 2 * ‖u‖ ^ 2 + ((Real.sqrt δ) ^ 2)⁻¹ * ‖v‖ ^ 2 -
            2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (‖u‖ * ‖v‖) := by
          rw [sub_sq, mul_pow, mul_pow, inv_pow]; ring
      _ = δ * ‖u‖ ^ 2 + δ⁻¹ * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
          rw [Real.sq_sqrt hδ.le, mul_inv_cancel₀ hsqrt_ne]
          ring
  linarith

/-! ### 2. $L^2(\mu)$-Integrability of DIEG Iterates -/

/-- $L^2(\mu)$ membership of every DIEG iterate $X^N_j$ ($j \in \mathbb{N}$) when
$X^N_0 \in L^2(\mu)$, proved inductively from `IsCondGaussianNoise` and the lower Lipschitz
bound `norm_sub_implicitDriftOp_ge` for $\hat F$. -/
theorem memLp_dieg_iterates {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ : ℝ} (hf : Continuous f) (hmon : HasOneSidedLipschitz f K₁)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (j : ℕ) :
    MemLp (X j) 2 μ := by
  induction j with
  | zero =>
    have h_asm : AEStronglyMeasurable (X 0) μ :=
      ((hnoise.adapted_X 0).mono (ℱ.le 0) le_rfl).stronglyMeasurable.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm h_asm).mpr hX0
  | succ j ih =>
    let c : ℝ := 1 + τ * (lambdaOne - K₁)
    have hη_mem : MemLp (η j) 2 μ := by
      simpa using memLp_eta hg hbou hτ hnoise j (by norm_num : (0 : ℝ) ≤ 2)
    have hsum_mem : MemLp (fun ω ↦ c⁻¹ * (‖X j ω‖ + ‖η j ω‖) +
        c⁻¹ * ‖implicitDriftOp f τ (0 : GalerkinSpace N)‖) 2 μ :=
      ((ih.norm.add hη_mem.norm).const_mul c⁻¹).add
        (memLp_const (c⁻¹ * ‖implicitDriftOp f τ (0 : GalerkinSpace N)‖))
    have h_asm : AEStronglyMeasurable (X (j + 1)) μ :=
      ((hnoise.adapted_X (j + 1)).mono (ℱ.le (j + 1))
        le_rfl).stronglyMeasurable.aestronglyMeasurable
    refine hsum_mem.mono' h_asm (Eventually.of_forall fun ω ↦ ?_)
    have hge := norm_sub_implicitDriftOp_ge hf hmon hτ (X (j + 1) ω) 0
    rw [sub_zero, hstep j ω] at hge
    have htri : ‖X j ω + η j ω - implicitDriftOp f τ (0 : GalerkinSpace N)‖ ≤
        ‖X j ω‖ + ‖η j ω‖ + ‖implicitDriftOp f τ (0 : GalerkinSpace N)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hbound : ‖X (j + 1) ω‖ ≤
        c⁻¹ * (‖X j ω‖ + ‖η j ω‖) + c⁻¹ * ‖implicitDriftOp f τ (0 : GalerkinSpace N)‖ := by
      have hmul := mul_le_mul_of_nonneg_left (hge.trans htri) (inv_nonneg.mpr hstep_cond.le)
      change c⁻¹ * (c * ‖X (j + 1) ω‖) ≤ _ at hmul
      rw [inv_mul_cancel_left₀ hstep_cond.ne', mul_add] at hmul
      exact hmul
    exact hbound

/-- $L^2(\mu)$-integrability of $\|X^N_j\|^2$ for every step $j \in \mathbb{N}$ of the DIEG scheme
when $X^N_0 \in L^2(\mu)$. -/
theorem integrable_norm_sq_dieg_iterates {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ : ℝ} (hf : Continuous f) (hmon : HasOneSidedLipschitz f K₁)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (j : ℕ) :
    Integrable (fun ω ↦ ‖X j ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm
    ((hnoise.adapted_X j).mono (ℱ.le j) le_rfl).stronglyMeasurable.aestronglyMeasurable).mp
    (memLp_dieg_iterates hf hmon hg hbou hτ hstep_cond X η hstep hnoise hX0 j)

/-- $L^2(\mu)$-integrability of $\|Y^N_j\|^2 = \|X^N_j - W^N_j\|^2$ for every step
$j \in \mathbb{N}$. -/
theorem integrable_norm_sq_transformedProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ : ℝ} (hf : Continuous f) (hmon : HasOneSidedLipschitz f K₁)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {τ : ℝ} (hτ : 0 ≤ τ) (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) (j : ℕ) :
    Integrable (fun ω ↦ ‖transformedProcess (fun k ↦ X k ω)
      (discreteStochConv τ (fun k ↦ η k ω)) j‖ ^ 2) μ := by
  have hX := memLp_dieg_iterates hf hmon hg hbou hτ hstep_cond X η hstep hnoise hX0 j
  have hW : MemLp (fun ω ↦ discreteStochConv τ (fun k ↦ η k ω) j) 2 μ := by
    simpa using memLp_discreteStochConv hg hbou hτ hnoise j (by norm_num : (0 : ℝ) ≤ 2)
  have hY : MemLp (fun ω ↦ transformedProcess (fun k ↦ X k ω)
      (discreteStochConv τ (fun k ↦ η k ω)) j) 2 μ :=
    hX.sub hW
  exact (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY

/-! ### 3. Proposition 3.1 (eq. (3.3)) and Remark 3.1 -/

/-- **Proposition 3.1** (eq. (3.3)): Lyapunov second-moment
decay estimate for the DIEG scheme under Assumption 2.1 (`DriftAssumption`), bounded continuous
diffusion (`HasBoundedDiffusion`), and conditional Gaussian noise (`IsCondGaussianNoise`) with
$K_2 < \lambda_1$, $(K_1 - \lambda_1)\tau < 1$, and $X^N_0 \in L^2(\mu)$. Establishes:
1. the shifted decay bound for $Y^N_j = X^N_j - W^N_j$,
2. the $\tau$-uniform geometric decay bound $\mathbb{E}[\|X^N_j\|^2] \le
   (1 + \alpha \tau)^{-j}(2 \mathbb{E}[\|X^N_0\|^2]) + C$ with $C$ independent of $\tau, j, X_0$,
3. the literal factor-1 eq. (3.3) bound $\mathbb{E}[\|X^N_j\|^2] \le
   e^{-\gamma_1 j \tau} \mathbb{E}[\|X^N_0\|^2] + C_1$ where
   $\gamma_1 = \alpha / (2(1 + \alpha \tau)) > 0$. -/
theorem dieg_lyapunov_moment_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ p : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ p)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 2 * (lambdaOne - K₂))
    {τ : ℝ} (hτ : 0 < τ) (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    let α : ℝ := 2 * (lambdaOne - K₂) - ε
    let C₀ : ℝ := driftDissipationConst K₂ K₃ K₄ K₅ ε
    let M : ℝ := C₀ * ((2 * (N : ℝ)) ^ ((p + 1) / 2) * stochConvUniformConst (p + 1) 0 K₆ +
      stochConvUniformConst 2 0 K₆ + 1)
    let C : ℝ := 2 * (M / α) + 2 * stochConvUniformConst 2 0 K₆
    let γ₁ : ℝ := α / (2 * (1 + α * τ))
    let C₁ : ℝ := (1 + α * τ / 2) * (M / α) +
      (1 + (α * τ / 2)⁻¹) * stochConvUniformConst 2 0 K₆
    0 < α ∧ 0 < C ∧ 0 < γ₁ ∧ 0 < C₁ ∧
    ∀ j : ℕ,
      (∫ ω, ‖transformedProcess (fun k ↦ X k ω)
          (discreteStochConv τ (fun k ↦ η k ω)) j‖ ^ 2 ∂μ ≤
        ((1 + α * τ)⁻¹) ^ j * (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + M / α) ∧
      (∫ ω, ‖X j ω‖ ^ 2 ∂μ ≤
        ((1 + α * τ)⁻¹) ^ j * (2 * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + C) ∧
      (∫ ω, ‖X j ω‖ ^ 2 ∂μ ≤
        Real.exp (-γ₁ * ((j : ℝ) * τ)) * (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + C₁) := by
  intro α C₀ M C γ₁ C₁
  have hp2 : 2 ≤ p + 1 := by
    have hp1 := (hasPolynomialGrowth_iff.mp hf.polyGrowth).1
    linarith
  have hY_int : ∀ j, Integrable (fun ω ↦ ‖transformedProcess (fun k ↦ X k ω)
      (discreteStochConv τ (fun k ↦ η k ω)) j‖ ^ 2) μ :=
    integrable_norm_sq_transformedProcess hf.continuous_f hf.oneSidedLipschitz
      hg hbou hτ.le hstep_cond X η hstep hnoise hX0
  have hW_int : ∀ j, Integrable (fun ω ↦ ‖discreteStochConv τ (fun k ↦ η k ω) j‖ ^ 2) μ :=
    integrable_norm_sq_discreteStochConv hg hbou hτ.le hnoise
  have hWp_int : ∀ j, Integrable
      (fun ω ↦ spatialLqNormPow (p + 1) (discreteStochConv τ (fun k ↦ η k ω) j)) μ :=
    integrable_spatialLqNormPow_discreteStochConv hg hbou hτ.le (by linarith : 0 < p + 1) hnoise
  have hW_l2_le : ∀ j, ∫ ω, ‖discreteStochConv τ (fun k ↦ η k ω) j‖ ^ 2 ∂μ ≤
      stochConvUniformConst 2 0 K₆ := fun j ↦ by
    have h := (uniform_moment_bound_discreteStochConv hg hbou (by norm_num : (2 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) hτ X η j hnoise).2
    simpa [sobolevNorm_zero_exp, Real.rpow_two] using h
  have hW_lp_le : ∀ j, ∫ ω, spatialLqNormPow (p + 1)
      (discreteStochConv τ (fun k ↦ η k ω) j) ∂μ ≤
      (2 * (N : ℝ)) ^ ((p + 1) / 2) * stochConvUniformConst (p + 1) 0 K₆ := fun j ↦
    integral_spatialLqNormPow_discreteStochConv_le hg hbou hp2 hτ X η j hnoise
  have hα_pos : 0 < α := sub_pos.mpr hε_lt
  have hC₀_pos : 0 < C₀ := driftDissipationConst_pos K₂ K₃ K₄ K₅ hε_pos
  have hW2_pos : 0 < stochConvUniformConst 2 0 K₆ :=
    stochConvUniformConst_pos 2 (by norm_num) K₆
  have hWp_pos : 0 < stochConvUniformConst (p + 1) 0 K₆ :=
    stochConvUniformConst_pos (p + 1) (by norm_num) K₆
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have h1ατ : 0 < 1 + α * τ := by positivity
  have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; positivity
  have hδ_pos : 0 < α * τ / 2 := by positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨hα_pos, hC_pos, hγ₁_pos, hC₁_pos, fun j ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ ∫ ω, ‖transformedProcess (fun m ↦ X m ω)
    (discreteStochConv τ (fun m ↦ η m ω)) k‖ ^ 2 ∂μ
  have ha0 : a 0 = ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ := by
    dsimp [a]; simp only [transformedProcess_zero_discreteStochConv]
  have ha_rec : ∀ k : ℕ, (1 + α * τ) * a (k + 1) ≤ a k + τ * M := fun k ↦ by
    have hpt : ∀ ω,
        (1 + τ * α) * ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) (k + 1)‖ ^ 2 ≤
        ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) k‖ ^ 2 +
          τ * C₀ * (spatialLqNormPow (p + 1) (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) +
            ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 + 1) :=
      fun ω ↦ transformedProcess_step_dissipation_le hf.continuous_f hf.coercive hf.polyGrowth
        hτ.le hε_pos (fun m ↦ X m ω) (fun m ↦ η m ω) k (hstep k ω)
    have hint_L : Integrable (fun ω ↦ (1 + τ * α) *
        ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) (k + 1)‖ ^ 2) μ :=
      (hY_int (k + 1)).const_mul (1 + τ * α)
    have hint_W12 : Integrable (fun ω ↦
        spatialLqNormPow (p + 1) (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) +
          ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2) μ :=
      (hWp_int (k + 1)).add (hW_int (k + 1))
    have hint_Wsum : Integrable (fun ω ↦
        spatialLqNormPow (p + 1) (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) +
          ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 + 1) μ :=
      hint_W12.add (integrable_const 1)
    have hint_R : Integrable (fun ω ↦
        ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) k‖ ^ 2 +
          τ * C₀ * (spatialLqNormPow (p + 1) (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) +
            ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 + 1)) μ :=
      (hY_int k).add (hint_Wsum.const_mul (τ * C₀))
    have hint_le := integral_mono hint_L hint_R hpt
    have hsplit : (∫ ω, (spatialLqNormPow (p + 1)
            (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) +
          ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 + 1) ∂μ) =
        (∫ ω, spatialLqNormPow (p + 1) (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) ∂μ) +
          (∫ ω, ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 ∂μ) + 1 := by
      have hs1 := integral_add hint_W12 (integrable_const 1)
      have hs2 := integral_add (hWp_int (k + 1)) (hW_int (k + 1))
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hs1
      rw [hs1, hs2]
    rw [integral_const_mul, integral_add (hY_int k) (hint_Wsum.const_mul (τ * C₀)),
      integral_const_mul, hsplit] at hint_le
    have hW_bound : (∫ ω, spatialLqNormPow (p + 1)
          (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) ∂μ) +
        (∫ ω, ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 ∂μ) + 1 ≤
        (2 * (N : ℝ)) ^ ((p + 1) / 2) * stochConvUniformConst (p + 1) 0 K₆ +
          stochConvUniformConst 2 0 K₆ + 1 := by
      linarith [hW_lp_le (k + 1), hW_l2_le (k + 1)]
    have hτC₀_le : τ * C₀ * ((∫ ω, spatialLqNormPow (p + 1)
          (discreteStochConv τ (fun m ↦ η m ω) (k + 1)) ∂μ) +
        (∫ ω, ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 ∂μ) + 1) ≤ τ * M := by
      dsimp [M]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hW_bound (mul_nonneg hτ.le hC₀_pos.le)
    have hcomm : 1 + α * τ = 1 + τ * α := by ring
    dsimp [a]
    rw [hcomm]
    linarith
  have hY_decay : a j ≤ ((1 + α * τ)⁻¹) ^ j * (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + M / α := by
    rw [← ha0]
    exact geom_decay_of_step_recurrence hα_pos hτ hM_pos.le a ha_rec j
  have hX_two : ∫ ω, ‖X j ω‖ ^ 2 ∂μ ≤
      ((1 + α * τ)⁻¹) ^ j * (2 * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + C := by
    have hX_pt : ∀ ω, ‖X j ω‖ ^ 2 ≤
        2 * ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) j‖ ^ 2 +
          2 * ‖discreteStochConv τ (fun m ↦ η m ω) j‖ ^ 2 := fun ω ↦ by
      have hdecomp : X j ω =
          transformedProcess (fun m ↦ X m ω) (discreteStochConv τ (fun m ↦ η m ω)) j +
            discreteStochConv τ (fun m ↦ η m ω) j := by
        simp
      rw [hdecomp]
      exact norm_add_sq_le_two_mul _ _
    have hR_int : Integrable (fun ω ↦
        2 * ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) j‖ ^ 2 +
          2 * ‖discreteStochConv τ (fun m ↦ η m ω) j‖ ^ 2) μ :=
      ((hY_int j).const_mul 2).add ((hW_int j).const_mul 2)
    have hX_le := integral_le_of_nonneg_of_le (fun ω ↦ sq_nonneg _) hR_int hX_pt
    rw [integral_add ((hY_int j).const_mul 2) ((hW_int j).const_mul 2),
      integral_const_mul, integral_const_mul] at hX_le
    have hWj := hW_l2_le j
    dsimp [a, C] at hY_decay ⊢
    linarith
  refine ⟨hY_decay, hX_two, ?_⟩
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, one_mul]
    linarith
  | succ k =>
    set δ : ℝ := α * τ / 2
    have hX_pt : ∀ ω, ‖X (k + 1) ω‖ ^ 2 ≤
        (1 + δ) * ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) (k + 1)‖ ^ 2 +
          (1 + δ⁻¹) * ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 := fun ω ↦ by
      have hdecomp : X (k + 1) ω =
          transformedProcess (fun m ↦ X m ω) (discreteStochConv τ (fun m ↦ η m ω)) (k + 1) +
            discreteStochConv τ (fun m ↦ η m ω) (k + 1) := by
        simp
      rw [hdecomp]
      exact norm_add_sq_le_weighted hδ_pos _ _
    have hR_int : Integrable (fun ω ↦
        (1 + δ) * ‖transformedProcess (fun m ↦ X m ω)
          (discreteStochConv τ (fun m ↦ η m ω)) (k + 1)‖ ^ 2 +
          (1 + δ⁻¹) * ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2) μ :=
      ((hY_int (k + 1)).const_mul (1 + δ)).add ((hW_int (k + 1)).const_mul (1 + δ⁻¹))
    have hX_le := integral_le_of_nonneg_of_le (fun ω ↦ sq_nonneg _) hR_int hX_pt
    rw [integral_add ((hY_int (k + 1)).const_mul (1 + δ)) ((hW_int (k + 1)).const_mul (1 + δ⁻¹)),
      integral_const_mul, integral_const_mul] at hX_le
    have hcomb : ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂μ ≤
        (1 + δ) * (((1 + α * τ)⁻¹) ^ (k + 1) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + C₁ := by
      have hWk1 := hW_l2_le (k + 1)
      have h1 : (1 + δ) * a (k + 1) ≤
          (1 + δ) * (((1 + α * τ)⁻¹) ^ (k + 1) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ + M / α) :=
        mul_le_mul_of_nonneg_left hY_decay (by positivity)
      have h2 : (1 + δ⁻¹) * ∫ ω, ‖discreteStochConv τ (fun m ↦ η m ω) (k + 1)‖ ^ 2 ∂μ ≤
          (1 + δ⁻¹) * stochConvUniformConst 2 0 K₆ :=
        mul_le_mul_of_nonneg_left hWk1 (by positivity)
      dsimp [a, C₁, δ] at hX_le h1 h2 ⊢
      linarith
    have hstep1 : (1 + δ) * (1 + α * τ)⁻¹ ≤ Real.exp (-γ₁ * τ) := by
      have halg : (1 + δ) * (1 + α * τ)⁻¹ = -γ₁ * τ + 1 := by
        dsimp [δ, γ₁]
        field_simp [h1ατ.ne']
        ring
      rw [halg]
      exact Real.add_one_le_exp (-γ₁ * τ)
    have hstep2 : (1 + α * τ)⁻¹ ≤ Real.exp (-γ₁ * τ) := by
      have h1δ : 1 ≤ 1 + δ := by linarith
      have hsub : (1 + α * τ)⁻¹ ≤ (1 + δ) * (1 + α * τ)⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.mpr h1ατ.le) h1δ
      exact hsub.trans hstep1
    have hpow : (1 + δ) * ((1 + α * τ)⁻¹) ^ (k + 1) ≤
        Real.exp (-γ₁ * (((k + 1 : ℕ) : ℝ) * τ)) := by
      have hpow_k : ((1 + α * τ)⁻¹) ^ k ≤ (Real.exp (-γ₁ * τ)) ^ k :=
        pow_le_pow_left₀ (inv_nonneg.mpr h1ατ.le) hstep2 k
      calc (1 + δ) * ((1 + α * τ)⁻¹) ^ (k + 1)
          = ((1 + δ) * (1 + α * τ)⁻¹) * ((1 + α * τ)⁻¹) ^ k := by rw [pow_succ']; ring
        _ ≤ Real.exp (-γ₁ * τ) * (Real.exp (-γ₁ * τ)) ^ k :=
            mul_le_mul hstep1 hpow_k (pow_nonneg (inv_nonneg.mpr h1ατ.le) k)
              (Real.exp_pos _).le
        _ = Real.exp (-γ₁ * τ) * Real.exp ((k : ℝ) * (-γ₁ * τ)) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-γ₁ * (((k + 1 : ℕ) : ℝ) * τ)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
    have hX0_nn : 0 ≤ ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hpow hX0_nn
    linarith

/-- **Proposition 3.1 (Existential Statement)** (eq. (3.3)):
under Assumption 2.1 and condition (2.11) with $K_2 < \lambda_1$, for any
$N \in \mathbb{N}$, $\tau > 0$ with $(K_1 - \lambda_1)\tau < 1$, and $\mathcal{F}_0$-measurable
$X^N_0 \in L^2(\Omega; V_N)$, there exist $\gamma > 0$ and $C_\gamma > 0$ such that
$\mathbb{E}[\|X^N_j\|^2] \le e^{-\gamma j \tau} \mathbb{E}[\|X^N_0\|^2] + C_\gamma$ for all
$j \in \mathbb{N}$. -/
theorem dieg_lyapunov_moment_bound_exists {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ p : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ p)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    (hK₂ : K₂ < lambdaOne) {τ : ℝ} (hτ : 0 < τ)
    (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∃ γ > 0, ∃ C > 0, ∀ j : ℕ,
      ∫ ω, ‖X j ω‖ ^ 2 ∂μ ≤ Real.exp (-γ * ((j : ℝ) * τ)) * (∫ ω, ‖X 0 ω‖ ^ 2 ∂μ) + C := by
  have hε_pos : 0 < lambdaOne - K₂ := sub_pos.mpr hK₂
  have hε_lt : lambdaOne - K₂ < 2 * (lambdaOne - K₂) := by linarith
  obtain ⟨_, _, hγ₁_pos, hC₁_pos, hbound⟩ :=
    dieg_lyapunov_moment_bound hf hg hbou hε_pos hε_lt hτ hstep_cond X η hstep hnoise hX0
  exact ⟨_, hγ₁_pos, _, hC₁_pos, fun j ↦ (hbound j).2.2⟩

/-- The quadratic Lyapunov function $V(x) := \|x\|^2$ on $V_N$ (Remark 3.1, line 534). -/
noncomputable def lyapunovFun {N : ℕ} (x : GalerkinSpace N) : ℝ :=
  ‖x‖ ^ 2

theorem lyapunovFun_def {N : ℕ} (x : GalerkinSpace N) :
    lyapunovFun x = ‖x‖ ^ 2 := by rfl

@[simp]
theorem lyapunovFun_apply {N : ℕ} (x : GalerkinSpace N) :
    lyapunovFun x = ‖x‖ ^ 2 := by rfl

theorem lyapunovFun_nonneg {N : ℕ} (x : GalerkinSpace N) :
    0 ≤ lyapunovFun x := sq_nonneg ‖x‖

/-- **Remark 3.1** (lines 533–535): $V(x) = \|x\|^2$ serves as a Lyapunov function for the DIEG
scheme, satisfying the $\tau$-uniform geometric and exponential Lyapunov drift
bounds with factor $2$, as well as the literal factor-1 exponential drift inequality
$\mathbb{E}[V(X^N_j)] \le e^{-\gamma_1 j \tau} \mathbb{E}[V(X^N_0)] + C_1$ (eq. (3.3)). -/
theorem dieg_one_step_lyapunov_drift {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ p : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ p)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 2 * (lambdaOne - K₂))
    {τ : ℝ} (hτ : 0 < τ) (hstep_cond : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (X η : ℕ → Ω → GalerkinSpace N)
    (hstep : ∀ j ω, implicitDriftOp f τ (X (j + 1) ω) = X j ω + η j ω)
    (hnoise : IsCondGaussianNoise g τ ℱ X η μ)
    (hX0 : Integrable (fun ω ↦ lyapunovFun (X 0 ω)) μ) :
    let α : ℝ := 2 * (lambdaOne - K₂) - ε
    let γ : ℝ := α / (1 + α * τ)
    let C₀ : ℝ := driftDissipationConst K₂ K₃ K₄ K₅ ε
    let M : ℝ := C₀ * ((2 * (N : ℝ)) ^ ((p + 1) / 2) * stochConvUniformConst (p + 1) 0 K₆ +
      stochConvUniformConst 2 0 K₆ + 1)
    let C : ℝ := 2 * (M / α) + 2 * stochConvUniformConst 2 0 K₆
    let γ₁ : ℝ := α / (2 * (1 + α * τ))
    let C₁ : ℝ := (1 + α * τ / 2) * (M / α) +
      (1 + (α * τ / 2)⁻¹) * stochConvUniformConst 2 0 K₆
    0 < γ ∧ 0 < C ∧ 0 < γ₁ ∧ 0 < C₁ ∧
    ∀ j : ℕ,
      (∫ ω, lyapunovFun (X j ω) ∂μ ≤
        ((1 + α * τ)⁻¹) ^ j * (2 * ∫ ω, lyapunovFun (X 0 ω) ∂μ) + C) ∧
      (∫ ω, lyapunovFun (X j ω) ∂μ ≤
        Real.exp (-γ * ((j : ℝ) * τ)) * (2 * ∫ ω, lyapunovFun (X 0 ω) ∂μ) + C) ∧
      (∫ ω, lyapunovFun (X j ω) ∂μ ≤
        Real.exp (-γ₁ * ((j : ℝ) * τ)) * (∫ ω, lyapunovFun (X 0 ω) ∂μ) + C₁) := by
  intro α γ C₀ M C γ₁ C₁
  have hX0' : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ := by simpa [lyapunovFun_apply] using hX0
  obtain ⟨hα_pos, hC_pos, hγ₁_pos, hC₁_pos, hbound⟩ :=
    dieg_lyapunov_moment_bound hf hg hbou hε_pos hε_lt hτ hstep_cond X η hstep hnoise hX0'
  have h1ατ : 0 < 1 + α * τ := by positivity
  have hγ_pos : 0 < γ := div_pos hα_pos h1ατ
  refine ⟨hγ_pos, hC_pos, hγ₁_pos, hC₁_pos, fun j ↦ ?_⟩
  obtain ⟨_, hj_two, hj_one⟩ := hbound j
  simp only [lyapunovFun_apply]
  refine ⟨hj_two, hj_two.trans ?_, hj_one⟩
  have hV0_nn : 0 ≤ 2 * ∫ ω, ‖X 0 ω‖ ^ 2 ∂μ :=
    mul_nonneg zero_le_two (integral_nonneg fun ω ↦ sq_nonneg _)
  have hbase : (1 + α * τ)⁻¹ ≤ Real.exp (-γ * τ) := by
    have halg : (1 + α * τ)⁻¹ = -γ * τ + 1 := by
      dsimp [γ]; field_simp [h1ατ.ne']; ring
    rw [halg]
    exact Real.add_one_le_exp (-γ * τ)
  have hpow : ((1 + α * τ)⁻¹) ^ j ≤ Real.exp (-γ * ((j : ℝ) * τ)) := by
    calc ((1 + α * τ)⁻¹) ^ j ≤ (Real.exp (-γ * τ)) ^ j :=
          pow_le_pow_left₀ (inv_nonneg.mpr h1ατ.le) hbase j
      _ = Real.exp (-γ * ((j : ℝ) * τ)) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right hpow hV0_nn
  dsimp [C, M, C₀, α] at hmul ⊢
  linarith

end Papers.arxiv_2408_02935
