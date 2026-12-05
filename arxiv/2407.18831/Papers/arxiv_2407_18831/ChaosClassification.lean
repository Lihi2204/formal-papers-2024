module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Dynamics.Flow.ChaosIndicators.LagrangianDescriptors
public import PaperLib.Dynamics.Flow.ChaosIndicators.Sali
public import Papers.arxiv_2407_18831.ChirikovStandardMap
public import Papers.arxiv_2407_18831.DoublePendulum
public import Papers.arxiv_2407_18831.FourWellEquilibria
public import Papers.arxiv_2407_18831.HenonHeiles
public import Papers.arxiv_2407_18831.SupportVectorMachine

/-!
# Threshold-Free SVM Trajectory Classification via SALI and Lagrangian Descriptors

This module synthesizes Sections 2.1.1, 2.1.2, 2.3, 3, and Appendix A of Javier Jiménez López and
Víctor José García Garrido, *Learning the Chaotic and Regular Nature of Trajectories in Hamiltonian
Systems with Lagrangian descriptors* (`arXiv:2407.18831v1`,
`manuscript.tex`):

1. **SALI ground-truth classification and asymptotic decay regimes (Section 2.1.1)**:
   base-$10$ logarithmic thresholds $\log_{10}(\mathrm{SALI}) = -13$ for the Chirikov Standard
   Map and $\log_{10}(\mathrm{SALI}) = -8$ for the Hénon–Heiles Hamiltonian, equivalence with
   power-of-$10$ thresholds, and the asymptotic order
   versus chaos regimes for 2D symplectic maps and continuous
   Hamiltonian systems.
2. **Continuous and discrete $p = 1/2$ Lagrangian descriptors and ODE augmentation (Sec. 2.1.2)**:
   specialization of `Dynamics.ldPIntegrand`, `Dynamics.flowForwardLD`, and `Dynamics.discreteLD`
   to $p = 1/2$, scalar ODE augmentation $\frac{\mathrm{d}}{\mathrm{d}\tau}\mathcal{L}_f =
   \sum_i \sqrt{|v_i(\varphi_\tau(x_0))|}$, specialization to the double pendulum, four-well, and
   Hénon–Heiles vector fields, and discrete $p = 1/2$ LD on `csmEuclideanHomeomorph`.
3. **2D four-neighbor LD chaos indicators at $\sigma = 10^{-4}$ (Sec. 2.1.2)**:
   specialization of $D_L^2, R_L^2, C_L^2, S_L^2$ to uniform spacing
   $\sigma = 10^{-4}$ on `EuclideanSpace ℝ (Fin 2)`, four-neighbor expansion, affine vanishing,
   pairwise inequalities, and the $C^2$ continuum limit.
4. **Threshold-free 1D linear SVM trajectory classification (Sections 2.3 & 3)**:
   equivalence between energy-free 1D linear SVM decision rules on $S_L^2(\mathbf{x}_0)$ or
   $\log_{10}(S_L^2(\mathbf{x}_0))$ and threshold separation ($\tau_{\mathrm{SVM}} = -b / w_0$ or
   $\tau_{\mathrm{log}} = 10^{-b / w_0} > 0$), together with cross-system zero-Hinge-loss transfer
   from a training ensemble to target continuous or discrete systems.

## Main declarations

* `saliStdMapLogThreshold`, `saliHenonHeilesLogThreshold`, `isChaoticBySaliLog`,
  `isChaoticBySaliLog_iff_lt_rpow`, `sali_map_asymptotic_regimes`,
  `sali_contHam_asymptotic_regimes`: SALI ground-truth thresholds and map/flow asymptotics.
* `paperLDP`, `paperContLDIntegrand`, `paperContLDIntegrand_eq_sum_sqrt`,
  `hasDerivAt_paperFlowForwardLD`, `dpendLDIntegrand`, `fourWellLDIntegrand`,
  `henonHeilesLDIntegrand`, `csmDiscreteForwardLD`, `csmDiscreteLD`,
  `csmDiscreteLD_properties`: continuous and discrete $p = 1/2$ Lagrangian descriptors across the
  four dynamical systems.
* `paperGridSpacing`, `paperUniformGridStep`, `paperSL2`, `paperSL2_eq_four_neighbors`,
  `paperSL2_properties`: 2D four-neighbor LD indicators at $\sigma = 10^{-4}$.
* `svm1DUnit`, `svm1D_direct_threshold_equiv`, `svm1D_log10_threshold_equiv`,
  `crossSystem_svm1D_zero_hingeLoss_transfer`: energy-free 1D SVM threshold equivalence and
  cross-system classification transfer.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2407_18831
open PaperLib.Dynamics

/-! ### 1. SALI Ground-Truth Thresholds and Asymptotic Regimes (Section 2.1.1) -/

/-- Base-10 logarithmic SALI threshold `-13` used for the Chirikov Standard Map
(`\label{SALI_StdMap}`, line 126). -/
def saliStdMapLogThreshold : ℝ := -13

theorem saliStdMapLogThreshold_def : saliStdMapLogThreshold = -13 := rfl

/-- Base-10 logarithmic SALI threshold `-8` used for the Hénon–Heiles Hamiltonian
(`\label{SALI_HH_0p125}`, line 144). -/
def saliHenonHeilesLogThreshold : ℝ := -8

theorem saliHenonHeilesLogThreshold_def : saliHenonHeilesLogThreshold = -8 := rfl

/-- Ground-truth chaotic trajectory predicate `log₁₀(SALI) < τ` on the base-10 log scale. -/
def isChaoticBySaliLog (τ v : ℝ) : Prop := v < τ

theorem isChaoticBySaliLog_def (τ v : ℝ) : isChaoticBySaliLog τ v = (v < τ) := rfl

/-- For `s > 0`, `log₁₀(s) < τ` is equivalent to `s < 10 ^ τ`. -/
theorem isChaoticBySaliLog_iff_lt_rpow {τ s : ℝ} (hs : 0 < s) :
    isChaoticBySaliLog τ (Real.logb 10 s) ↔ s < (10 : ℝ) ^ τ := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  rw [isChaoticBySaliLog_def, Real.logb, div_lt_iff₀ hlog10, Real.log_lt_iff_lt_exp hs,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10) τ, mul_comm]

/-- Positive SALI values satisfy `log₁₀(SALI) ≤ log₁₀(√2)`, strictly above `-13` and `-8`. -/
theorem sali_upper_bound_above_paper_thresholds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E} (h : 0 < sali w₁ w₂) :
    saliStdMapLogThreshold < saliHenonHeilesLogThreshold ∧
      saliHenonHeilesLogThreshold < Real.logb 10 (Real.sqrt 2) ∧
      Real.logb 10 (sali w₁ w₂) ≤ Real.logb 10 (Real.sqrt 2) := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  have hsqrt : (10 : ℝ) ^ (-8 : ℝ) < Real.sqrt 2 := by
    have h1 : (10 : ℝ) ^ (-8 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact h1.trans h2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10) (-8 : ℝ)] at hsqrt
  have hm8 : saliHenonHeilesLogThreshold < Real.logb 10 (Real.sqrt 2) := by
    rw [saliHenonHeilesLogThreshold_def, Real.logb, lt_div_iff₀ hlog10,
      Real.lt_log_iff_exp_lt (Real.sqrt_pos.2 (by norm_num)), mul_comm]
    exact hsqrt
  exact ⟨by norm_num [saliStdMapLogThreshold_def, saliHenonHeilesLogThreshold_def], hm8,
    logb_ten_sali_le h⟩

/-- **Asymptotic SALI dichotomy for 2D symplectic maps (`\label{asymp_SALI_map}`, lines 108–115)**:
regular shear orbits decay polynomially like `n⁻²`, chaotic hyperbolic orbits with Lyapunov
exponent `μ₁ > 0` decay exponentially like `e^{-2 μ₁ n}`, and the Chirikov Standard Map satisfies
`csmOriginLyapunovExp K > 0` across all three simulated regimes `K ∈ {0.5, 0.971635, 1.5}`. -/
theorem sali_map_asymptotic_regimes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    (∀ {β : ℝ}, β ≠ 0 → ∀ (a₁ a₂ : ℝ) {b₁ b₂ : ℝ}, b₁ ≠ 0 → b₂ ≠ 0 →
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 *
          sali ((a₁ + (n : ℝ) * β * b₁) • e₁ + b₁ • e₂)
            ((a₂ + (n : ℝ) * β * b₂) • e₁ + b₂ • e₂))
        atTop (𝓝 (|a₂ / b₂ - a₁ / b₁| / β ^ 2))) ∧
    (∀ {μ₁ : ℝ}, 0 < μ₁ → ∀ {u₁ u₂ : ℝ}, u₁ ≠ 0 → u₂ ≠ 0 → ∀ (s₁ s₂ : ℝ) {r₁ r₂ : ℕ → E},
      Tendsto (fun n : ℕ ↦ Real.exp (μ₁ * (n : ℝ)) • r₁ n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ Real.exp (μ₁ * (n : ℝ)) • r₂ n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ ↦ Real.exp (2 * μ₁ * (n : ℝ)) *
          sali ((u₁ * Real.exp (μ₁ * (n : ℝ))) • e₁ + (s₁ * Real.exp (-μ₁ * (n : ℝ))) • e₂ + r₁ n)
            ((u₂ * Real.exp (μ₁ * (n : ℝ))) • e₁ + (s₂ * Real.exp (-μ₁ * (n : ℝ))) • e₂ + r₂ n))
        atTop (𝓝 |s₁ / u₁ - s₂ / u₂|)) ∧
    (∀ {K : ℝ}, K ∈ ({(0.5 : ℝ), 0.971635, 1.5} : Set ℝ) → 0 < csmOriginLyapunovExp K) :=
  ⟨by
      intro β hβ a₁ a₂ b₁ b₂ hb₁ hb₂
      exact tendsto_sq_mul_sali_shear he₁ he₂ horth hβ a₁ a₂ hb₁ hb₂,
    by
      intro μ₁ hμ₁ u₁ u₂ hu₁ hu₂ s₁ s₂ r₁ r₂ hr₁ hr₂
      exact tendsto_exp_two_mul_sali_hyperbolic_nat he₁ he₂ horth hμ₁ hu₁ hu₂ s₁ s₂ hr₁ hr₂,
    by intro K hK; exact (csm_paper_regimes hK).2.2.2.2.1⟩

/-- **Asymptotic SALI dichotomy for continuous Hamiltonian systems (`\label{asymp_SALI_contHam}`,
lines 116–123)**: regular trajectories on integrable action-angle tori converge to a positive
constant, while chaotic trajectories with splitting `μ₂ < μ₁` decay exponentially like
`e^{-(μ₁ - μ₂) t}`. -/
theorem sali_contHam_asymptotic_regimes {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) :
    (∀ {A : V → V} {δI₁ δI₂ : V} (δθ₁ δθ₂ : V), A δI₁ ≠ 0 → A δI₂ ≠ 0 →
      Tendsto (fun t : ℝ ↦ sali (δI₁, δθ₁ + t • A δI₁) (δI₂, δθ₂ + t • A δI₂))
        atTop (𝓝 (sali ((0 : V), A δI₁) ((0 : V), A δI₂)))) ∧
    (∀ {μ₁ μ₂ : ℝ}, μ₂ < μ₁ → ∀ {u₁ u₂ : ℝ}, u₁ ≠ 0 → u₂ ≠ 0 → ∀ (s₁ s₂ : ℝ) {r₁ r₂ : ℝ → E},
      Tendsto (fun t : ℝ ↦ Real.exp (-μ₂ * t) • r₁ t) atTop (𝓝 0) →
      Tendsto (fun t : ℝ ↦ Real.exp (-μ₂ * t) • r₂ t) atTop (𝓝 0) →
      Tendsto (fun t : ℝ ↦ Real.exp ((μ₁ - μ₂) * t) *
          sali ((u₁ * Real.exp (μ₁ * t)) • e₁ + (s₁ * Real.exp (μ₂ * t)) • e₂ + r₁ t)
            ((u₂ * Real.exp (μ₁ * t)) • e₁ + (s₂ * Real.exp (μ₂ * t)) • e₂ + r₂ t))
        atTop (𝓝 |s₁ / u₁ - s₂ / u₂|)) :=
  ⟨by intro A δI₁ δI₂ δθ₁ δθ₂ h₁ h₂; exact tendsto_sali_integrable_torus δθ₁ δθ₂ h₁ h₂,
    by
      intro μ₁ μ₂ hμ u₁ u₂ hu₁ hu₂ s₁ s₂ r₁ r₂ hr₁ hr₂
      exact tendsto_exp_mul_sali_hyperbolic he₁ he₂ horth hμ hu₁ hu₂ s₁ s₂ hr₁ hr₂⟩

/-! ### 2. Continuous & Discrete `p = 1/2` Lagrangian Descriptors (Section 2.1.2) -/

/-- The fractional exponent `p = 1 / 2` chosen in Section 2.1.2 (lines 191 and 203). -/
noncomputable def paperLDP : ℝ := 1 / 2

theorem paperLDP_def : paperLDP = 1 / 2 := rfl

/-- The autonomous `p = 1/2` Lagrangian descriptor integrand `∑ i, |v(x) i| ^ (1/2)` for a vector
field `v` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def paperContLDIntegrand {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ldPIntegrand paperLDP (fun y _ ↦ v y) x 0

theorem paperContLDIntegrand_eq_sum_sqrt {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    paperContLDIntegrand v x = ∑ i : Fin d, Real.sqrt |v x i| :=
  ldPIntegrand_half (fun y _ ↦ v y) x 0

theorem paperContLDIntegrand_nonneg {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ paperContLDIntegrand v x :=
  ldPIntegrand_nonneg paperLDP (fun y _ ↦ v y) x 0

theorem paperContLDIntegrand_eq_zero_iff {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    paperContLDIntegrand v x = 0 ↔ v x = 0 :=
  ldPIntegrand_eq_zero_iff (by norm_num [paperLDP_def] : (0 : ℝ) < paperLDP)

/-- **Scalar ODE augmentation for continuous `p = 1/2` Lagrangian descriptors (line 212)**:
along a continuous flow `τ ↦ φ τ x₀` of a continuous vector field `v`, the forward LD satisfies
`d/dτ ℒ_f(x₀, 0, τ) = ∑ i, √|v_i(φ_τ(x₀))|`, avoiding integration of variational equations. -/
theorem hasDerivAt_paperFlowForwardLD {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : Flow ℝ (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (hv : Continuous v) :
    HasDerivAt (fun s ↦ flowForwardLD (fun y _ ↦ paperContLDIntegrand v y) φ x₀ 0 s)
      (∑ i : Fin d, Real.sqrt |v (φ τ x₀) i|) τ := by
  have hflow : Continuous fun t : ℝ ↦ φ (t - 0) x₀ :=
    φ.cont'.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hcont : Continuous fun t : ℝ ↦ paperContLDIntegrand v (φ (t - 0) x₀) := by
    simp_rw [paperContLDIntegrand_eq_sum_sqrt]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact Real.continuous_sqrt.comp
      (continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp (hv.comp hflow)))
  simpa [zero_add, paperContLDIntegrand_eq_sum_sqrt] using
    hasDerivAt_flowForwardLD (F := fun y _ ↦ paperContLDIntegrand v y) 0 τ hcont

/-- Continuous `p = 1/2` LD integrand for the dimensionless double pendulum. -/
noncomputable def dpendLDIntegrand (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, (Real.sqrt |(dpendVectorField α σ z).1 i| + Real.sqrt |(dpendVectorField α σ z).2 i|)

/-- Continuous `p = 1/2` LD integrand for the four-well Hamiltonian. -/
noncomputable def fourWellLDIntegrand (α β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2,
    (Real.sqrt |(fourWellVectorField α β δ z).1 i| + Real.sqrt |(fourWellVectorField α β δ z).2 i|)

/-- Continuous `p = 1/2` LD integrand for the Hénon–Heiles Hamiltonian. -/
noncomputable def henonHeilesLDIntegrand
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2,
    (Real.sqrt |(henonHeilesVectorField z).1 i| + Real.sqrt |(henonHeilesVectorField z).2 i|)

/-- Each Hamiltonian `p = 1/2` LD integrand is nonnegative and vanishes iff the phase point is an
equilibrium of the repaired Hamiltonian vector field. -/
theorem hamiltonian_ldIntegrands_eq_zero_iff (α σ β δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (0 ≤ dpendLDIntegrand α σ z ∧ (dpendLDIntegrand α σ z = 0 ↔ dpendVectorField α σ z = 0)) ∧
    (0 ≤ fourWellLDIntegrand α β δ z ∧
      (fourWellLDIntegrand α β δ z = 0 ↔ fourWellVectorField α β δ z = 0)) ∧
    (0 ≤ henonHeilesLDIntegrand z ∧
      (henonHeilesLDIntegrand z = 0 ↔ henonHeilesVectorField z = 0)) := by
  have hiff (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      0 ≤ ∑ i : Fin 2, (Real.sqrt |w.1 i| + Real.sqrt |w.2 i|) ∧
        ((∑ i : Fin 2, (Real.sqrt |w.1 i| + Real.sqrt |w.2 i|)) = 0 ↔ w = 0) := by
    refine ⟨Finset.sum_nonneg fun i _ ↦ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    refine ⟨fun hall ↦ Prod.ext ?_ ?_, fun hw ↦ by simp [hw]⟩
    · ext i
      have hi := hall i (Finset.mem_univ i)
      have h0 : Real.sqrt |w.1 i| = 0 :=
        le_antisymm (by linarith [Real.sqrt_nonneg |w.2 i|]) (Real.sqrt_nonneg _)
      exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h0)
    · ext i
      have hi := hall i (Finset.mem_univ i)
      have h0 : Real.sqrt |w.2 i| = 0 :=
        le_antisymm (by linarith [Real.sqrt_nonneg |w.1 i|]) (Real.sqrt_nonneg _)
      exact abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h0)
  exact ⟨hiff _, hiff _, hiff _⟩

/-- Forward discrete `p = 1/2` Lagrangian descriptor for the Euclidean Chirikov Standard Map
(`csmEuclideanHomeomorph K`, Eq. `\label{DLD}`). -/
noncomputable def csmDiscreteForwardLD (K : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (N : ℕ) : ℝ :=
  discreteForwardLD paperLDP (csmEuclideanHomeomorph K).toEquiv x₀ N

/-- Bilateral discrete `p = 1/2` Lagrangian descriptor for the Euclidean Chirikov Standard Map
(`csmEuclideanHomeomorph K`, Eq. `\label{DLD}`, line 200). -/
noncomputable def csmDiscreteLD (K : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (N : ℕ) : ℝ :=
  discreteLD paperLDP (csmEuclideanHomeomorph K).toEquiv x₀ N

/-- Square-root expansion and continuity of `csmDiscreteLD K · N`, plus vanishing at the
hyperbolic fixed point `0`. -/
theorem csmDiscreteLD_properties (K : ℝ) (N : ℕ) :
    (∀ x₀, csmDiscreteLD K x₀ N =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∑ j : Fin 2,
        Real.sqrt |(((csmEuclideanHomeomorph K).toEquiv ^ (n + 1)) x₀) j -
          (((csmEuclideanHomeomorph K).toEquiv ^ n) x₀) j|) ∧
    Continuous (fun x₀ ↦ csmDiscreteLD K x₀ N) ∧
    csmDiscreteLD K 0 N = 0 := by
  have hfix : (csmEuclideanHomeomorph K).toEquiv 0 = 0 := by
    change csmEuclidean K 0 = 0
    ext i; fin_cases i <;> simp [csmEuclidean_def]
  exact ⟨fun x₀ ↦ discreteLD_half _ x₀ N,
    continuous_discreteLD_homeomorph (by norm_num [paperLDP_def]) (csmEuclideanHomeomorph K) N,
    discreteLD_eq_zero_of_fixed (by norm_num [paperLDP_def]) hfix N⟩

/-! ### 3. 2D Four-Neighbor LD Chaos Indicators at `σ = 10⁻⁴` (Section 2.1.2) -/

/-- The neighbor grid spacing `σ_i = 10⁻⁴` chosen in Section 2.1.2 (line 218). -/
def paperGridSpacing : ℝ := 1e-4

theorem paperGridSpacing_def : paperGridSpacing = 1e-4 := rfl

theorem paperGridSpacing_pos : 0 < paperGridSpacing := by norm_num [paperGridSpacing_def]

/-- Uniform 2D grid step vector `σ = (10⁻⁴, 10⁻⁴)` for `n = 2` phase-space slices. -/
def paperUniformGridStep : Fin 2 → ℝ := fun _ ↦ paperGridSpacing

/-- The second finite-difference LD chaos indicator `S_L^2(M; x₀)` at uniform neighbor spacing
`σ = 10⁻⁴` (`\label{ld_chaos_inds}`, line 224). -/
noncomputable def paperSL2 (M : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ldSecDiffIndicator M x₀ paperUniformGridStep

/-- Explicit 4-neighbor expansion of `paperSL2` on `EuclideanSpace ℝ (Fin 2)` using
`y₀± = x₀ ± σ e₀` and `y₁± = x₀ ± σ e₁`. -/
theorem paperSL2_eq_four_neighbors (M : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    paperSL2 M x₀ =
      (2 * paperGridSpacing ^ 2)⁻¹ *
        (|M (ldGridPos x₀ paperUniformGridStep 0) - 2 * M x₀ +
            M (ldGridNeg x₀ paperUniformGridStep 0)| +
          |M (ldGridPos x₀ paperUniformGridStep 1) - 2 * M x₀ +
            M (ldGridNeg x₀ paperUniformGridStep 1)|) := by
  rw [paperSL2, ldSecDiffIndicator_def, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, paperUniformGridStep, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Nonnegativity, affine vanishing, pairwise domination inequalities, and `C²` small-grid limit
for the 2D LD chaos indicators. -/
theorem paperSL2_properties :
    (∀ (M : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)), 0 ≤ paperSL2 M x₀) ∧
    (∀ (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      paperSL2 (fun x ↦ c + ℓ x) x₀ = 0) ∧
    (∀ {M : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}, 0 < M x₀ →
      ldRatioIndicator M x₀ paperUniformGridStep ≤ ldDiffIndicator M x₀ paperUniformGridStep ∧
      2 * M x₀ * ldRatioIndicator M x₀ paperUniformGridStep ≤
        paperGridSpacing ^ 2 * paperSL2 M x₀ ∧
      paperGridSpacing * ldCentDiffIndicator M x₀ paperUniformGridStep ≤
        M x₀ * ldDiffIndicator M x₀ paperUniformGridStep) ∧
    (∀ {M : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)},
      ContDiffAt ℝ 2 M x₀ →
      Tendsto (fun σ : ℝ ↦ ldSecDiffIndicator M x₀ (fun _ ↦ σ)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) *
          (|fderiv ℝ (fderiv ℝ M) x₀ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)| +
            |fderiv ℝ (fderiv ℝ M) x₀ (EuclideanSpace.single 1 1)
              (EuclideanSpace.single 1 1)|)))) := by
  refine ⟨fun M x₀ ↦ ldSecDiffIndicator_nonneg M x₀ _,
    fun c ℓ x₀ ↦ ldSecDiffIndicator_eq_zero_of_affine c ℓ x₀ _,
    fun hM ↦ ⟨ldRatioIndicator_le_ldDiffIndicator hM _,
      two_mul_mul_ldRatioIndicator_le_sq_mul_ldSecDiffIndicator paperGridSpacing_pos hM,
      mul_ldCentDiffIndicator_le_mul_ldDiffIndicator paperGridSpacing_pos hM⟩,
    fun hM ↦ ?_⟩
  simpa [Fin.sum_univ_two, one_div] using tendsto_ldSecDiffIndicator hM

/-! ### 4. Threshold-Free 1D Linear SVM Trajectory Classification (Sections 2.3 & 3) -/

/-- Canonical unit basis vector `e₁` in the 1D feature space `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def svm1DUnit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

theorem inner_svm1DUnit_self : ⟪svm1DUnit, svm1DUnit⟫ = 1 := by
  rw [PiLp.inner_apply]; simp [svm1DUnit]

/-- **Energy-free 1D linear SVM threshold equivalence on `S_L^2(x₀)`**: for `w₀ > 0`, the
single-layer SVM classifier `signBinary (w₀ s + b)` (and `{0, 1}` output
`binaryZeroOne (w₀ s + b)`) is equivalent to comparing `s` against `-b / w₀`. -/
theorem svm1D_direct_threshold_equiv {w₀ b s : ℝ} (hw : 0 < w₀) :
    (signBinary (linearNetworkScore (w₀ • svm1DUnit) b (s • svm1DUnit)) = 1 ↔ -b / w₀ ≤ s) ∧
    (binaryZeroOne (linearNetworkScore (w₀ • svm1DUnit) b (s • svm1DUnit)) = 1 ↔ -b / w₀ ≤ s) := by
  have hscore : linearNetworkScore (w₀ • svm1DUnit) b (s • svm1DUnit) = w₀ * s + b := by
    rw [linearNetworkScore_def, real_inner_smul_left, real_inner_smul_right,
      inner_svm1DUnit_self, mul_one]
  have hnonneg : 0 ≤ w₀ * s + b ↔ -b / w₀ ≤ s := by
    rw [div_le_iff₀ hw]; constructor <;> intro h <;> linarith
  refine ⟨?_, ?_⟩
  · rw [hscore]; by_cases h : 0 ≤ w₀ * s + b
    · rw [signBinary_of_nonneg h]; exact ⟨fun _ ↦ hnonneg.1 h, fun _ ↦ rfl⟩
    · rw [signBinary_of_neg (not_le.1 h)]
      exact ⟨fun h1 ↦ by norm_num at h1, fun hs ↦ absurd (hnonneg.2 hs) h⟩
  · rw [hscore]; by_cases h : 0 ≤ w₀ * s + b
    · rw [binaryZeroOne_of_nonneg h]; exact ⟨fun _ ↦ hnonneg.1 h, fun _ ↦ rfl⟩
    · rw [binaryZeroOne_of_neg (not_le.1 h)]
      exact ⟨fun h1 ↦ by norm_num at h1, fun hs ↦ absurd (hnonneg.2 hs) h⟩

/-- **Logarithmic `log₁₀(S_L^2(x₀))` SVM threshold equivalence (Sections 2.3 & 3)**: for `w₀ > 0`
and `s > 0`, classifying `log₁₀(s)` with `(w₀, b)` is equivalent to comparing `s` against the
strictly positive threshold `10 ^ (-b / w₀) > 0`, removing sensitivity to extreme values and
handling both continuous Hamiltonians and discrete maps without energy parameters. -/
theorem svm1D_log10_threshold_equiv {w₀ b s : ℝ} (hw : 0 < w₀) (hs : 0 < s) :
    0 < (10 : ℝ) ^ (-b / w₀) ∧
      (signBinary (linearNetworkScore (w₀ • svm1DUnit) b (Real.logb 10 s • svm1DUnit)) = 1 ↔
        (10 : ℝ) ^ (-b / w₀) ≤ s) := by
  have hpos : 0 < (10 : ℝ) ^ (-b / w₀) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  refine ⟨hpos, (svm1D_direct_threshold_equiv hw).1.trans ?_⟩
  rw [Real.logb, le_div_iff₀ hlog10, Real.le_log_iff_exp_le hs,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10) (-b / w₀), mul_comm]

/-- **Cross-system zero-Hinge-loss transfer theorem**: if a linear SVM `(w, b)` achieves zero
Hinge loss on a training ensemble `(xTrain, yTrain)` (e.g., double pendulum trajectories) and
any target ensemble `(xTest, yTest)` (`1 ≤ nTest`, e.g., four-well, Hénon–Heiles, or Chirikov
Standard Map trajectories) satisfies the margin separation `1 ≤ yTest j * (⟪w, xTest j⟫ + b)`,
then `(w, b)` achieves zero Hinge loss and exact binary label prediction on every trajectory in
the target ensemble. -/
theorem crossSystem_svm1D_zero_hingeLoss_transfer {nTrain nTest : ℕ}
    (hnTest : 1 ≤ nTest)
    (w : EuclideanSpace ℝ (Fin 1)) (b : ℝ)
    (xTrain : Fin nTrain → EuclideanSpace ℝ (Fin 1)) (yTrain : Fin nTrain → ℝ)
    (xTest : Fin nTest → EuclideanSpace ℝ (Fin 1)) (yTest : Fin nTest → ℝ)
    (htrain : hingeLoss w b xTrain yTrain = 0)
    (hyTest : ∀ j : Fin nTest, yTest j = 1 ∨ yTest j = -1)
    (hsepTest : ∀ j : Fin nTest, 1 ≤ yTest j * (⟪w, xTest j⟫ + b)) :
    hingeLoss w b xTrain yTrain = 0 ∧
      hingeLoss w b xTest yTest = 0 ∧
      ∀ j : Fin nTest, signBinary (linearNetworkScore w b (xTest j)) = yTest j := by
  refine ⟨htrain, (hingeLoss_eq_zero_iff hnTest w b xTest yTest).2 hsepTest, fun j ↦ ?_⟩
  have hj := hsepTest j
  rw [linearNetworkScore_def]
  rcases hyTest j with hy1 | hym1
  · rw [hy1, one_mul] at hj; rw [hy1, signBinary_of_nonneg (by linarith)]
  · rw [hym1, neg_one_mul] at hj; rw [hym1, signBinary_of_neg (by linarith)]

end Papers.arxiv_2407_18831
end
