module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Liu, "Numerical Ergodicity of
   Stochastic Allen--Cahn Equation driven by Multiplicative White Noise", arXiv:2408.02935,
   https://arxiv.org/abs/2408.02935, DOI: https://doi.org/10.4208/cmr.2024-0042. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02935.Ergodicity
public import TauCeti.Probability.Process.PathLaw.Filtration

import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Canonical DIEG Markov Chain Path Law and Section 4 Benchmark (`arXiv:2408.02935`)

Connects the Markov-kernel construction (`Solvability.lean`, `Ergodicity.lean`) with the
stochastic-convolution Lyapunov theory (`StochConv.lean`, `Lyapunov.lean`), and completes the
Section 4 numerical-experiment benchmark verification of Zhihui Liu, *"Numerical Ergodicity of
Stochastic Allen--Cahn Equation driven by Multiplicative White Noise"* (`arXiv:2408.02935`):

1. **Canonical path-space verification of `IsCondGaussianNoise`**:
   - `hasCondGaussianNoise_diegMarkovChain` proves that on the canonical Ionescu–Tulcea path space
     `(ℕ → GalerkinSpace N, markovChainLaw ν₀ κ, Filtration.piLE)`, the coordinate chain
     `X j ω = ω j` and implicit-residual noise increments
     `η j ω = implicitDriftOp f τ (ω (j + 1)) - ω j` satisfy `IsCondGaussianNoise g τ ℱ X η μ`.
   - `diegMarkovChain_lyapunov_moment_bound` applies Proposition 3.2 unconditionally to any initial
     probability law `ν₀` with finite second moment, yielding both the $\tau$-uniform geometric
     bound and the literal factor-1 eq. (3.3) exponential decay bound for `markovChainLaw ν₀ κ`.
2. **Complete Section 4 Allen–Cahn Benchmark Verification** (Section 4, lines 626–644):
   - Formalizes all three Section 4 initial data (`benchmarkInit₁`, `benchmarkInit₂`,
     `benchmarkInit₃`) and all three test observables (`benchmarkTestFun₁`, `benchmarkTestFun₂`,
     `benchmarkTestFun₃`), verifies Cesàro $L^2(\mu)$ convergence for the bounded continuous test
     observables (`benchmark_allenCahn_testFun_cesaro_limit`), and instantiates the canonical
     Lyapunov moment bound (`benchmark_dieg_lyapunov_moment_bound`) on $V_{10}$ with
     $\epsilon = 1/2$, $\tau = 1/20$, and $g(\xi) = 2 + \sin(\xi^2)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2408_02935

/-! ### 1. Canonical DIEG Markov Chain Path Law and Unconditional Lyapunov Bound -/

private lemma setLIntegral_comp_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {g : α → β} (hg : Measurable g) {s : Set β} (hs : MeasurableSet s)
    {φ : β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ a in g ⁻¹' s, φ (g a) ∂μ = ∫⁻ b in s, φ b ∂(μ.map g) := by
  rw [← lintegral_indicator (hg hs), ← lintegral_indicator hs,
    lintegral_map (hφ.indicator hs) hg]
  congr 1

private lemma map_sub_multivariateGaussian {N : ℕ} (x : GalerkinSpace N)
    (S : Matrix (Fin N) (Fin N) ℝ) :
    (multivariateGaussian x S).map (fun z : GalerkinSpace N ↦ z - x) =
      multivariateGaussian 0 S := by
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, multivariateGaussian]

/-- **Canonical conditional Gaussian noise law for the DIEG Markov chain**:
on the path measure `μ = markovChainLaw ν₀ (diegTransitionKernel hf g hg hmon hτ hstep N)` with
the canonical product filtration `Filtration.piLE`, the coordinate process `X j ω = ω j` and the
DIEG residual increments `η j ω = implicitDriftOp f τ (ω (j + 1)) - ω j` satisfy
`IsCondGaussianNoise g τ ℱ X η μ`. -/
theorem hasCondGaussianNoise_diegMarkovChain {f : ℝ → ℝ} (hf : Continuous f) (g : ℝ → ℝ)
    (hg : Continuous g) {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {τ : ℝ} (hτ : 0 ≤ τ)
    (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ} (ν₀ : Measure (GalerkinSpace N))
    [IsProbabilityMeasure ν₀] :
    IsCondGaussianNoise g τ (Filtration.piLE (X := fun _ : ℕ ↦ GalerkinSpace N))
      (fun j ω ↦ ω j) (fun j ω ↦ implicitDriftOp f τ (ω (j + 1)) - ω j)
      (TauCeti.Probability.markovChainLaw ν₀
        (diegTransitionKernel hf g hg hmon hτ hstep N)) where
  adapted_X := Filtration.adapted_piLE
  adapted_eta j := by
    let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ GalerkinSpace N)
    have h1 : Measurable[ℱ (j + 1)] (fun ω : ℕ → GalerkinSpace N ↦ ω (j + 1)) :=
      Filtration.adapted_piLE (j + 1)
    have h0 : Measurable[ℱ (j + 1)] (fun ω : ℕ → GalerkinSpace N ↦ ω j) :=
      (Filtration.adapted_piLE j).mono (ℱ.mono (Nat.le_succ j)) le_rfl
    exact (((continuous_implicitDriftOp hf τ N).measurable.comp h1).sub h0).stronglyMeasurable
  lintegral_set_eq j A hA φ hφ := by
    let κ := diegTransitionKernel hf g hg hmon hτ hstep N
    let μ := TauCeti.Probability.markovChainLaw ν₀ κ
    let pref : (ℕ → GalerkinSpace N) → (Fin (j + 1) → GalerkinSpace N) := fun ω i ↦ ω i.1
    let pairMap : (ℕ → GalerkinSpace N) →
        (Fin (j + 1) → GalerkinSpace N) × GalerkinSpace N :=
      fun ω ↦ (pref ω, ω (j + 1))
    have hpref_meas : Measurable pref := by fun_prop
    have hpair_meas : Measurable pairMap := by fun_prop
    rw [Filtration.piLE_eq_comap_prefix, MeasurableSpace.measurableSet_comap] at hA
    obtain ⟨B, hB, hBA⟩ := hA
    let F_pair : (Fin (j + 1) → GalerkinSpace N) × GalerkinSpace N → ℝ≥0∞ :=
      fun p ↦ φ (implicitDriftOp f τ p.2 - p.1 (Fin.last j))
    have hF_meas : Measurable F_pair :=
      hφ.comp (((continuous_implicitDriftOp hf τ N).measurable.comp measurable_snd).sub
        ((measurable_pi_apply (Fin.last j)).comp measurable_fst))
    have hpre_pair : pairMap ⁻¹' (B ×ˢ Set.univ) = A := by
      ext ω
      simp only [pairMap, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      rw [← hBA]
      rfl
    have hLHS_eq : (fun ω ↦ φ (implicitDriftOp f τ (ω (j + 1)) - ω j)) =
        fun ω ↦ F_pair (pairMap ω) := by
      ext ω
      rfl
    have hinner : ∀ w : Fin (j + 1) → GalerkinSpace N,
        ∫⁻ y in Set.univ, F_pair (w, y) ∂(κ (w (Fin.last j))) =
          ∫⁻ z, φ z ∂(multivariateGaussian 0
            (τ • galerkinDiffusionCov g (w (Fin.last j)))) := fun w ↦ by
      set x : GalerkinSpace N := w (Fin.last j)
      let ψ := (implicitDriftHomeomorph hf hmon hτ hstep N).symm
      rw [setLIntegral_univ]
      change ∫⁻ y, φ (implicitDriftOp f τ y - x) ∂(κ x) = _
      have hφ_sub : Measurable (fun y : GalerkinSpace N ↦ φ (implicitDriftOp f τ y - x)) :=
        hφ.comp ((continuous_implicitDriftOp hf τ N).measurable.sub measurable_const)
      rw [diegTransitionKernel_apply, diegStepGaussian_def,
        lintegral_map hφ_sub ψ.continuous.measurable]
      have hsub_z : (fun z : GalerkinSpace N ↦ φ (implicitDriftOp f τ (ψ z) - x)) =
          fun z : GalerkinSpace N ↦ φ (z - x) := by
        ext z
        simp only [ψ, implicitDriftOp_implicitDriftHomeomorph_symm]
      have hsub_meas : Measurable (fun z : GalerkinSpace N ↦ z - x) :=
        measurable_id.sub measurable_const
      rw [hsub_z, ← lintegral_map hφ hsub_meas, map_sub_multivariateGaussian]
    let G : (Fin (j + 1) → GalerkinSpace N) → ℝ≥0∞ :=
      fun w ↦ ∫⁻ z, φ z ∂(multivariateGaussian 0 (τ • galerkinDiffusionCov g (w (Fin.last j))))
    have hG_meas : Measurable G :=
      (Measure.measurable_lintegral hφ).comp
        (ProbabilityTheory.measurable_multivariateGaussian.comp (measurable_const.prodMk
          (((continuous_galerkinDiffusionCov hg N).const_smul τ).measurable.comp
            (measurable_pi_apply (Fin.last j)))))
    have hRHS_eq : (fun ω : ℕ → GalerkinSpace N ↦
        ∫⁻ z, φ z ∂(multivariateGaussian 0 (τ • galerkinDiffusionCov g (ω j)))) =
        fun ω ↦ G (pref ω) := by
      ext ω
      rfl
    calc ∫⁻ ω in A, φ (implicitDriftOp f τ (ω (j + 1)) - ω j) ∂μ
        = ∫⁻ ω in pairMap ⁻¹' (B ×ˢ Set.univ), F_pair (pairMap ω) ∂μ := by
          rw [hpre_pair, hLHS_eq]
      _ = ∫⁻ p in B ×ˢ Set.univ, F_pair p ∂(μ.map pairMap) :=
          setLIntegral_comp_preimage hpair_meas (hB.prod MeasurableSet.univ) hF_meas
      _ = ∫⁻ p in B ×ˢ Set.univ, F_pair p ∂((μ.map pref) ⊗ₘ
            (κ.comap (fun w : Fin (j + 1) → GalerkinSpace N ↦ w (Fin.last j))
              (measurable_pi_apply (Fin.last j)))) := by
          rw [TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν₀ κ j]
      _ = ∫⁻ w in B,
            ∫⁻ y in Set.univ, F_pair (w, y)
              ∂(κ.comap (fun w : Fin (j + 1) → GalerkinSpace N ↦ w (Fin.last j))
                (measurable_pi_apply (Fin.last j)) w)
            ∂(μ.map pref) :=
          Measure.setLIntegral_compProd hF_meas hB MeasurableSet.univ
      _ = ∫⁻ w in B, G w ∂(μ.map pref) := by
          refine setLIntegral_congr_fun hB fun w _ ↦ ?_
          rw [Kernel.comap_apply]
          exact hinner w
      _ = ∫⁻ ω in pref ⁻¹' B, G (pref ω) ∂μ :=
          (setLIntegral_comp_preimage hpref_meas hB hG_meas).symm
      _ = ∫⁻ ω in A,
            ∫⁻ z, φ z ∂(multivariateGaussian 0 (τ • galerkinDiffusionCov g (ω j))) ∂μ := by
          rw [hBA, hRHS_eq]

/-- **Unconditional Proposition 3.2 on the DIEG Markov Chain Path Law** (`\label{prop-lya}`,
eq. (3.3) `\label{lya}`): for any initial probability measure $\nu_0$ on $V_N$ with finite second
moment, the canonical DIEG Markov chain path measure `markovChainLaw ν₀ κ` satisfies both the
$\tau$-uniform Lyapunov second-moment bound with factor $2$ and the literal factor-1 eq. (3.3)
exponential decay bound in terms of $\int_{V_N} \|x_0\|^2\,\nu_0(\mathrm{d}x_0)$. -/
theorem diegMarkovChain_lyapunov_moment_bound {f : ℝ → ℝ} {K₁ K₂ K₃ K₄ K₅ p : ℝ}
    (hf : DriftAssumption f K₁ K₂ K₃ K₄ K₅ p)
    {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ} (hbou : HasBoundedDiffusion g K₆)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 2 * (lambdaOne - K₂))
    {τ : ℝ} (hτ : 0 < τ) (hstep : 0 < 1 + τ * (lambdaOne - K₁)) {N : ℕ}
    (ν₀ : Measure (GalerkinSpace N)) [IsProbabilityMeasure ν₀]
    (hν₀ : Integrable (fun x₀ : GalerkinSpace N ↦ ‖x₀‖ ^ 2) ν₀) :
    let κ := diegTransitionKernel hf.continuous_f g hg hf.oneSidedLipschitz hτ.le hstep N
    let μ := TauCeti.Probability.markovChainLaw ν₀ κ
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
      (∫ ω, ‖ω j‖ ^ 2 ∂μ ≤
        ((1 + α * τ)⁻¹) ^ j * (2 * ∫ x₀, ‖x₀‖ ^ 2 ∂ν₀) + C) ∧
      (∫ ω, ‖ω j‖ ^ 2 ∂μ ≤
        Real.exp (-γ₁ * ((j : ℝ) * τ)) * (∫ x₀, ‖x₀‖ ^ 2 ∂ν₀) + C₁) := by
  intro κ μ α C₀ M C γ₁ C₁
  have hnoise := hasCondGaussianNoise_diegMarkovChain hf.continuous_f g hg
    hf.oneSidedLipschitz hτ.le hstep ν₀
  have hmap0 : μ.map (fun ω : ℕ → GalerkinSpace N ↦ ω 0) = ν₀ :=
    TauCeti.Probability.markovChainLaw_map_eval_zero ν₀ κ
  have hX0_int : Integrable (fun ω : ℕ → GalerkinSpace N ↦ ‖ω 0‖ ^ 2) μ := by
    have h1 : Integrable (fun x₀ : GalerkinSpace N ↦ ‖x₀‖ ^ 2) (μ.map fun ω ↦ ω 0) := by
      rwa [hmap0]
    exact (integrable_map_measure h1.1 (measurable_pi_apply 0).aemeasurable).mp h1
  have hX0_eq : ∫ ω : ℕ → GalerkinSpace N, ‖ω 0‖ ^ 2 ∂μ = ∫ x₀ : GalerkinSpace N, ‖x₀‖ ^ 2 ∂ν₀ := by
    have h1 : Integrable (fun x₀ : GalerkinSpace N ↦ ‖x₀‖ ^ 2) (μ.map fun ω ↦ ω 0) := by
      rwa [hmap0]
    rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable h1.1]
  obtain ⟨hα_pos, hC_pos, hγ₁_pos, hC₁_pos, hbound⟩ :=
    dieg_lyapunov_moment_bound (μ := μ) hf hg hbou hε_pos hε_lt hτ hstep
      (fun j ω ↦ ω j) (fun j ω ↦ implicitDriftOp f τ (ω (j + 1)) - ω j)
      (fun j ω ↦ (add_sub_cancel _ _).symm) hnoise hX0_int
  refine ⟨hα_pos, hC_pos, hγ₁_pos, hC₁_pos, fun j ↦ ?_⟩
  obtain ⟨_, htwo, hone⟩ := hbound j
  rw [hX0_eq] at htwo hone
  exact ⟨htwo, hone⟩

/-! ### 2. Complete Section 4 Benchmark Verification (Initial Data, Observables, Lyapunov Bound) -/

/-- First Section 4 initial datum $X_0(\xi) = \sin(\pi \xi) = \frac{1}{\sqrt{2}} e_1(\xi) \in
V_{10}$ (line 628). -/
noncomputable def benchmarkInit₁ : GalerkinSpace 10 :=
  WithLp.toLp 2 fun k : Fin 10 ↦ if k.1 = 0 then (Real.sqrt 2)⁻¹ else 0

theorem galerkinFun_benchmarkInit₁ (ξ : ℝ) :
    galerkinFun benchmarkInit₁ ξ = Real.sin (Real.pi * ξ) := by
  rw [galerkinFun_def]
  have honly : ∀ k : Fin 10,
      benchmarkInit₁ k * dirichletEigenfun k.1 ξ =
        if k = (0 : Fin 10) then (Real.sqrt 2)⁻¹ * dirichletEigenfun 0 ξ else 0 := fun k ↦ by
    change (if k.1 = 0 then (Real.sqrt 2)⁻¹ else 0) * dirichletEigenfun k.1 ξ = _
    by_cases hk : k = (0 : Fin 10)
    · subst hk; simp
    · have hk1 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk, hk1]
  rw [Finset.sum_congr rfl fun k _ ↦ honly k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dirichletEigenfun_def]
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [Nat.cast_zero, zero_add, one_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]

/-- Second Section 4 initial datum
$X_0(\xi) = \sum_{k=1}^{10} \sin(k \pi \xi) = \frac{1}{\sqrt{2}} \sum_{k=1}^{10} e_k(\xi) \in
V_{10}$ (line 628). -/
noncomputable def benchmarkInit₂ : GalerkinSpace 10 :=
  WithLp.toLp 2 fun _ : Fin 10 ↦ (Real.sqrt 2)⁻¹

theorem galerkinFun_benchmarkInit₂ (ξ : ℝ) :
    galerkinFun benchmarkInit₂ ξ = ∑ k : Fin 10, Real.sin (((k : ℝ) + 1) * Real.pi * ξ) := by
  rw [galerkinFun_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Real.sqrt 2)⁻¹ * dirichletEigenfun k.1 ξ = _
  rw [dirichletEigenfun_def, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne',
    one_mul]

/-- Third Section 4 initial datum
$X_0(\xi) = -\sum_{k=1}^{10} \sin(k \pi \xi) \in V_{10}$ (line 628). -/
noncomputable def benchmarkInit₃ : GalerkinSpace 10 :=
  -benchmarkInit₂

theorem galerkinFun_benchmarkInit₃ (ξ : ℝ) :
    galerkinFun benchmarkInit₃ ξ = -∑ k : Fin 10, Real.sin (((k : ℝ) + 1) * Real.pi * ξ) := by
  rw [benchmarkInit₃, ← neg_one_smul ℝ benchmarkInit₂, galerkinFun_smul,
    galerkinFun_benchmarkInit₂]
  ring

/-- First Section 4 test observable $\phi_1(x) = e^{-\|x\|^2}$ (line 633). -/
noncomputable def benchmarkTestFun₁ (x : GalerkinSpace 10) : ℝ :=
  Real.exp (-(‖x‖ ^ 2))

theorem benchmarkTestFun₁_def (x : GalerkinSpace 10) :
    benchmarkTestFun₁ x = Real.exp (-(‖x‖ ^ 2)) := by rfl

@[simp]
theorem benchmarkTestFun₁_apply (x : GalerkinSpace 10) :
    benchmarkTestFun₁ x = Real.exp (-(‖x‖ ^ 2)) := by rfl

/-- Second Section 4 test observable $\phi_2(x) = \sin(\|x\|^2)$ (line 633). -/
noncomputable def benchmarkTestFun₂ (x : GalerkinSpace 10) : ℝ :=
  Real.sin (‖x‖ ^ 2)

theorem benchmarkTestFun₂_def (x : GalerkinSpace 10) :
    benchmarkTestFun₂ x = Real.sin (‖x‖ ^ 2) := by rfl

@[simp]
theorem benchmarkTestFun₂_apply (x : GalerkinSpace 10) :
    benchmarkTestFun₂ x = Real.sin (‖x‖ ^ 2) := by rfl

/-- Third Section 4 test observable $\phi_3(x) = \|x\|^2 = V(x)$ (line 633). -/
noncomputable def benchmarkTestFun₃ (x : GalerkinSpace 10) : ℝ :=
  ‖x‖ ^ 2

theorem benchmarkTestFun₃_def (x : GalerkinSpace 10) :
    benchmarkTestFun₃ x = ‖x‖ ^ 2 := by rfl

@[simp]
theorem benchmarkTestFun₃_apply (x : GalerkinSpace 10) :
    benchmarkTestFun₃ x = ‖x‖ ^ 2 := by rfl

theorem memLp_benchmarkTestFun₁ (μ : Measure (GalerkinSpace 10)) [IsProbabilityMeasure μ] :
    MemLp benchmarkTestFun₁ 2 μ := by
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_)
  · exact (Real.continuous_exp.comp
      ((continuous_pow 2).comp continuous_norm).neg).aestronglyMeasurable
  · rw [benchmarkTestFun₁_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem memLp_benchmarkTestFun₂ (μ : Measure (GalerkinSpace 10)) [IsProbabilityMeasure μ] :
    MemLp benchmarkTestFun₂ 2 μ := by
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_)
  · exact (Real.continuous_sin.comp ((continuous_pow 2).comp continuous_norm)).aestronglyMeasurable
  · rw [benchmarkTestFun₂_apply, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

/-- **Section 4 Benchmark Ergodic Limit on Bounded Observables $\phi_1, \phi_2$** (lines 626–644):
the unique invariant probability measure $\mu$ of the Section 4 Allen–Cahn DIEG Markov kernel
satisfies Cesàro $L^2(\mu)$ convergence for both $\phi_1(x) = e^{-\|x\|^2}$ and
$\phi_2(x) = \sin(\|x\|^2)$. -/
theorem benchmark_allenCahn_testFun_cesaro_limit :
    let κ := diegTransitionKernel (continuous_allenCahnDrift (1 / 2)) benchmarkDiffusion
      diffusionAssumption_benchmarkDiffusion.continuous_g
      (hasOneSidedLipschitz_allenCahnDrift (1 / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 20) benchmark_step_cond 10
    ∃ μ : Measure (GalerkinSpace 10),
      IsInvariantProbMeasure κ μ ∧
      (∀ ν : Measure (GalerkinSpace 10), IsInvariantProbMeasure κ ν → ν = μ) ∧
      Tendsto (fun m : ℕ ↦ ∫ x, (kernelCesaroAvg κ m benchmarkTestFun₁ x -
        ∫ y, benchmarkTestFun₁ y ∂μ) ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ ∫ x, (kernelCesaroAvg κ m benchmarkTestFun₂ x -
        ∫ y, benchmarkTestFun₂ y ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  intro κ
  obtain ⟨μ, hμ, huniq, -, hlim⟩ := benchmark_allenCahn_hasCesaroL2ErgodicLimit
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [hasCesaroL2ErgodicLimit_def] at hlim
  exact ⟨μ, hμ, huniq, hlim benchmarkTestFun₁ (memLp_benchmarkTestFun₁ μ),
    hlim benchmarkTestFun₂ (memLp_benchmarkTestFun₂ μ)⟩

/-- **Section 4 Benchmark Lyapunov Second-Moment Bound** (lines 626–644): for every deterministic
initial state $x_0 \in V_{10}$ (in particular each of the three Section 4 initial data
`benchmarkInit₁`, `benchmarkInit₂`, `benchmarkInit₃`), the Section 4 Allen–Cahn DIEG Markov chain
path measure `markovChainLaw (Measure.dirac x₀) κ` satisfies Proposition 3.2 unconditionally on
the test function $\phi_3(x) = \|x\|^2$. -/
theorem benchmark_dieg_lyapunov_moment_bound (x₀ : GalerkinSpace 10) :
    let κ := diegTransitionKernel (continuous_allenCahnDrift (1 / 2)) benchmarkDiffusion
      diffusionAssumption_benchmarkDiffusion.continuous_g
      (hasOneSidedLipschitz_allenCahnDrift (1 / 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 20) benchmark_step_cond 10
    let μ := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) κ
    let α : ℝ := 2 * (lambdaOne - (-1)) - 1
    let C₀ : ℝ := driftDissipationConst (-1)
      ((((1 / 2 : ℝ) ^ 2)⁻¹ - (-1)) ^ 2 / (4 * ((1 / 2 : ℝ) ^ 2)⁻¹))
      (2 * ((1 / 2 : ℝ) ^ 2)⁻¹) ((1 / 2 : ℝ) ^ 2)⁻¹ 1
    let M : ℝ := C₀ * ((2 * (10 : ℝ)) ^ ((3 + 1 : ℝ) / 2) * stochConvUniformConst (3 + 1) 0 3 +
      stochConvUniformConst 2 0 3 + 1)
    let C : ℝ := 2 * (M / α) + 2 * stochConvUniformConst 2 0 3
    let γ₁ : ℝ := α / (2 * (1 + α * (1 / 20)))
    let C₁ : ℝ := (1 + α * (1 / 20) / 2) * (M / α) +
      (1 + (α * (1 / 20) / 2)⁻¹) * stochConvUniformConst 2 0 3
    0 < α ∧ 0 < C ∧ 0 < γ₁ ∧ 0 < C₁ ∧
    ∀ j : ℕ,
      (∫ ω, benchmarkTestFun₃ (ω j) ∂μ ≤
        ((1 + α * (1 / 20))⁻¹) ^ j * (2 * benchmarkTestFun₃ x₀) + C) ∧
      (∫ ω, benchmarkTestFun₃ (ω j) ∂μ ≤
        Real.exp (-γ₁ * ((j : ℝ) * (1 / 20))) * benchmarkTestFun₃ x₀ + C₁) := by
  intro κ μ α C₀ M C γ₁ C₁
  have hK₂ : (-1 : ℝ) < lambdaOne := by linarith [lambdaOne_pos]
  have hε_pos : (0 : ℝ) < 1 := zero_lt_one
  have hε_lt : (1 : ℝ) < 2 * (lambdaOne - (-1)) := by linarith [lambdaOne_pos]
  have hdirac_int : Integrable (fun x : GalerkinSpace 10 ↦ ‖x‖ ^ 2) (Measure.dirac x₀) :=
    integrable_dirac (by simp)
  have hdirac_eq : ∫ x : GalerkinSpace 10, ‖x‖ ^ 2 ∂(Measure.dirac x₀) = ‖x₀‖ ^ 2 := by
    rw [integral_dirac]
  have hmc := diegMarkovChain_lyapunov_moment_bound
    (driftAssumption_allenCahnDrift (by norm_num : (1 / 2 : ℝ) ≠ 0) (-1))
    diffusionAssumption_benchmarkDiffusion.continuous_g
    diffusionAssumption_benchmarkDiffusion.hasBoundedDiffusion
    hε_pos hε_lt (by norm_num : (0 : ℝ) < 1 / 20) benchmark_step_cond (Measure.dirac x₀)
    hdirac_int
  dsimp only [κ, μ, α, C₀, M, C, γ₁, C₁]
  simpa only [benchmarkTestFun₃, hdirac_eq, Nat.cast_ofNat] using hmc

end Papers.arxiv_2408_02935
