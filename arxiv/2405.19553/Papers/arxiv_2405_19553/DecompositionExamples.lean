module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Soft-Decomposition Examples: Langevin Diffusion and Glauber Dynamics

This module formalizes the Langevin diffusion and Glauber dynamics subsections of Section 3.1 of
Holden Lee & Matheau Santana-Gijzen (`arXiv:2405.19553`, `main.tex:445–532`), verifying
Condition (2) of `Assumption \ref{a}` (the soft mixture generator / Dirichlet-form decomposition):

1. **Langevin diffusion (`Proposition \ref{LD:assumptions}`, `main.tex:465–487`)**:
   - `divFormGenerator_exp_neg_eq`: identifies `ProbabilityTheory.divFormGenerator` with unit
     diffusivity on a Gibbs density `c * exp (-g x)` as `Δ f - ⟨∇g, ∇f⟩`.
   - `integral_mul_divFormGenerator_withDensity`,
     `integral_mul_divFormGenerator_lebesgueDensityMeasure`: proves the Langevin
     integration-by-parts identity `⟨f, ℒ_π f⟩_Π = -∫ ‖eucGrad f x‖² dΠ` directly from
     `divFormGenerator_eq_eucDiv` and compact-support divergence vanishing.
   - `langevinDirichlet_mixtureMeasure_eq`, `divFormGenerator_langevin_mixture_eq`,
     `langevin_generator_mixture_eq`: proves exact equality
     `⟨f, ℒ_π f⟩_π = ∑ i, w i * ⟨f, ℒ_{π_i} f⟩_{π_i}` for mixtures of positive `C¹` densities on
     `ProbabilityTheory.lebesgueDensityMeasure`.
2. **Glauber dynamics on the hypercube `{0, 1}^d` (`Proposition \ref{glauber:assumptions}`,
   `main.tex:488–532`)**:
   - `flipCoord`: single-coordinate bit flip on `Fin d → Bool`.
   - `glauberFlipProb`, `glauberKernel`, `isMarkovKernel_glauberKernel`,
     `isReversible_glauberKernel`, `glauber_generator_mixture_le`: exact heat-bath Glauber kernel on
     `Fin d → Bool` with stationary distribution `p : (Fin d → Bool) → ℝ` (guarded cleanly when
     `p x + p (flipCoord x i) = 0`), reversibility, and the inequality
     `⟨f, (P - I) f⟩_p ≤ ∑ k, w k * ⟨f, (P_k - I) f⟩_{p_k}` via concavity of the harmonic
     conductance (the prose at `main.tex:505` writes equality while the proof at
     `main.tex:508–531` establishes `≤`; strict inequality holds generically, see
     `counterexample_glauber_strict_inequality` in `Verification.lean`).

Metropolis–Hastings (`Proposition \ref{MH:assumptions}`) is formalized in
`Papers.arxiv_2405_19553.MetropolisDecomposition`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_19553

/-! ### 1. Langevin Diffusion (`Proposition \ref{LD:assumptions}`) -/

section LangevinDecomposition

/-- For any positive scalar `c > 0` and differentiable potential `g`, the canonical divergence-form
generator `ProbabilityTheory.divFormGenerator` with density `y ↦ c * Real.exp (-g y)` and unit
diffusivity equals the overdamped Langevin generator `Δ f - ⟨∇g, ∇f⟩` (`main.tex:479`). -/
theorem divFormGenerator_exp_neg_eq {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {g f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    divFormGenerator (fun y ↦ c * Real.exp (-g y)) (fun _ ↦ 1) f x =
      -⟪eucGrad g x, eucGrad f x⟫ + eucLaplacian f x := by
  have hφ : DifferentiableAt ℝ (fun u : ℝ ↦ c * Real.exp (-u)) (g x) :=
    (differentiableAt_const c).mul (differentiableAt_id.neg.exp)
  have hderiv : deriv (fun u : ℝ ↦ c * Real.exp (-u)) (g x) = -(c * Real.exp (-g x)) := by
    have hd : HasDerivAt (fun u : ℝ ↦ c * Real.exp (-u)) (c * (Real.exp (-g x) * -1)) (g x) :=
      (hasDerivAt_id (g x)).neg.exp.const_mul c
    simpa [mul_assoc, mul_comm] using hd.deriv
  have hgrad : eucGrad (fun y ↦ c * Real.exp (-g y)) x =
      (-(c * Real.exp (-g x))) • eucGrad g x := by
    rw [eucGrad_comp_scalar hφ hg, hderiv]
  rw [divFormGenerator_apply, divFormDrift_apply, eucGrad_const, add_zero, hgrad, smul_smul]
  have hcoeff : ((1 : ℝ) / (c * Real.exp (-g x))) * -(c * Real.exp (-g x)) = -1 := by
    have hexp : Real.exp (-g x) ≠ 0 := Real.exp_ne_zero _
    field_simp [hc, hexp]
  rw [hcoeff, neg_one_smul, inner_neg_left, one_mul]

/-- Integration-by-parts identity for `ProbabilityTheory.divFormGenerator` against the unnormalized
measure `volume.withDensity (fun y ↦ ENNReal.ofReal (π y))` (`main.tex:479`):
for `π ∈ C¹(ℝ^d)` strictly positive and `f ∈ C_c²(ℝ^d)`,
`∫ x, f x * divFormGenerator π (fun _ ↦ 1) f x d(π dx) = -∫ x, ‖eucGrad f x‖² d(π dx)`. -/
theorem integral_mul_divFormGenerator_withDensity {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π) (hπ_pos : ∀ x, 0 < π x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, f x * divFormGenerator π (fun _ ↦ 1) f x
        ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (π y))) =
      -∫ x, ‖eucGrad f x‖ ^ 2
        ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (π y))) := by
  have hπ_meas : Measurable π := hπ_cd.continuous.measurable
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ f y * π y * eucPartial i f y) :=
    fun i ↦ (hf1.mul hπ_cd).mul (contDiff_one_eucPartial hf i)
  have hg_supp : ∀ i : Fin d, HasCompactSupport (fun y ↦ f y * π y * eucPartial i f y) :=
    fun _ ↦ (hfc.mul_right).mul_right
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (f y * π y) • eucGrad f y
  have hcoord_eq : ∀ i : Fin d, (fun y ↦ F y i) = fun y ↦ f y * π y * eucPartial i f y :=
    fun i ↦ by ext y; simp only [F, PiLp.smul_apply, smul_eq_mul, eucGrad_coord, mul_assoc]
  have hdiv_int_zero : ∫ x, eucDiv F x ∂volume = 0 := by
    simp_rw [eucDiv_apply, hcoord_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      rw [eucPartial_def]
      exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume) (hg_cd i)
        (hg_supp i) (EuclideanSpace.single i 1)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [eucPartial_def]
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) (hg_cd i)
        (hg_supp i) (EuclideanSpace.single i 1)
  have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      eucDiv F x =
        π x * ‖eucGrad f x‖ ^ 2 + π x * (f x * divFormGenerator π (fun _ ↦ 1) f x) := fun x ↦ by
    have hF_eq : F = fun y ↦ f y • (π y • eucGrad f y) := by ext y i; simp [F]; ring
    have hf_diff : DifferentiableAt ℝ f x := hf1.contDiffAt.differentiableAt one_ne_zero
    have hπ_diff : DifferentiableAt ℝ π x := hπ_cd.contDiffAt.differentiableAt one_ne_zero
    have hG_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (π y • eucGrad f y) i) x := fun i ↦ by
      have hcoord : (fun y ↦ (π y • eucGrad f y) i) = fun y ↦ π y * eucPartial i f y := by
        ext y; simp [smul_eq_mul, eucGrad_coord]
      rw [hcoord]
      exact hπ_diff.mul (((contDiff_one_eucPartial hf i).contDiffAt).differentiableAt one_ne_zero)
    rw [hF_eq, eucDiv_smul hf_diff hG_diff, inner_smul_right, real_inner_self_eq_norm_sq]
    have hgen := divFormGenerator_eq_eucDiv (π := π) (a := fun _ ↦ 1) (V := f) (x := x)
      (hπ_pos x).ne' hπ_diff (differentiableAt_const _) hf
    have hgen_mul : eucDiv (fun y ↦ π y • eucGrad f y) x =
        π x * divFormGenerator π (fun _ ↦ 1) f x := by
      have h1 : (fun y ↦ (π y * 1) • eucGrad f y) = fun y ↦ π y • eucGrad f y := by
        ext y i; simp
      rw [hgen, h1, ← mul_assoc, mul_inv_cancel₀ (hπ_pos x).ne', one_mul]
    rw [hgen_mul]
    ring
  have hsupp_grad : HasCompactSupport (fun x ↦ ‖eucGrad f x‖ ^ 2) := by
    refine (hfc.fderiv ℝ).mono fun x hx ↦ ?_
    simp only [Function.mem_support] at hx ⊢
    intro h0; apply hx
    have heq0 : eucGrad f x = 0 := by simp [eucGrad_def, h0]
    simp [heq0]
  have hint_grad : Integrable (fun x ↦ π x * ‖eucGrad f x‖ ^ 2) volume :=
    (hπ_cd.continuous.mul ((continuous_eucGrad hf1).norm.pow 2)).integrable_of_hasCompactSupport
      hsupp_grad.mul_left
  have hint_gen : Integrable (fun x ↦ π x * (f x * divFormGenerator π (fun _ ↦ 1) f x)) volume :=
    (hπ_cd.continuous.mul (hf1.continuous.mul
      (continuous_divFormGenerator hπ_cd hπ_pos contDiff_const hf))).integrable_of_hasCompactSupport
      ((hfc.mul_right).mul_left)
  simp_rw [hdiv_pt] at hdiv_int_zero
  rw [integral_add hint_grad hint_gen] at hdiv_int_zero
  rw [integral_withDensity_eq_integral_toReal_smul hπ_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hπ_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hLHS : (∫ x, (ENNReal.ofReal (π x)).toReal • (f x * divFormGenerator π (fun _ ↦ 1) f x)
      ∂volume) = ∫ x, π x * (f x * divFormGenerator π (fun _ ↦ 1) f x) ∂volume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hπ_pos x).le, smul_eq_mul])
  have hRHS : (∫ x, (ENNReal.ofReal (π x)).toReal • ‖eucGrad f x‖ ^ 2 ∂volume) =
      ∫ x, π x * ‖eucGrad f x‖ ^ 2 ∂volume :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hπ_pos x).le, smul_eq_mul])
  rw [hLHS, hRHS]
  linarith

/-- Normalized Langevin integration-by-parts identity on `ProbabilityTheory.lebesgueDensityMeasure`
(`main.tex:479`): for `π ∈ C¹(ℝ^d)` strictly positive and integrable, and `f ∈ C_c²(ℝ^d)`,
`∫ x, f x * divFormGenerator π (fun _ ↦ 1) f x d(lebesgueDensityMeasure π) =`
`-∫ x, ‖eucGrad f x‖² d(lebesgueDensityMeasure π)`. -/
theorem integral_mul_divFormGenerator_lebesgueDensityMeasure {d : ℕ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} (hπ_cd : ContDiff ℝ 1 π) (hπ_pos : ∀ x, 0 < π x)
    (hπ_int : Integrable π volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, f x * divFormGenerator π (fun _ ↦ 1) f x ∂(lebesgueDensityMeasure π) =
      -∫ x, ‖eucGrad f x‖ ^ 2 ∂(lebesgueDensityMeasure π) := by
  let Z : ℝ := ∫ y, π y ∂volume
  have hZ_pos : 0 < Z := integral_pos_of_continuous_pos hπ_cd.continuous hπ_pos hπ_int
  have hwd_smul : lebesgueDensityMeasure π =
      ENNReal.ofReal Z⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (π y)) := by
    rw [lebesgueDensityMeasure_def]
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul _ hπ_cd.continuous.measurable.ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
  rw [hwd_smul, integral_smul_measure, integral_smul_measure,
    integral_mul_divFormGenerator_withDensity hπ_cd hπ_pos hf hfc]
  simp only [smul_eq_mul, mul_neg]

/-- Finite mixtures of normalized densities match `mixtureMeasure` of `lebesgueDensityMeasure`. -/
theorem lebesgueDensityMeasure_mixture_eq {d M : ℕ} {w : Fin M → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin M, w i = 1)
    {πComp : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_meas : ∀ i, Measurable (πComp i)) (hπ_nn : ∀ i x, 0 ≤ πComp i x)
    (hπ_int : ∀ i, Integrable (πComp i) volume)
    (hπ_norm : ∀ i, ∫ x, πComp i x ∂volume = 1) :
    lebesgueDensityMeasure (fun x ↦ ∑ i : Fin M, w i * πComp i x) =
      mixtureMeasure w (fun i ↦ lebesgueDensityMeasure (πComp i)) := by
  have hZ_mix : ∫ x, (∑ i : Fin M, w i * πComp i x) ∂volume = 1 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hπ_int i).const_mul (w i)]
    simp_rw [integral_const_mul, hπ_norm, mul_one]
    exact hw_sum
  ext s hs
  rw [lebesgueDensityMeasure_def, hZ_mix, inv_one, withDensity_apply _ hs, mixtureMeasure_apply]
  have hterm : ∀ i : Fin M,
      ENNReal.ofReal (w i) * lebesgueDensityMeasure (πComp i) s =
        ∫⁻ x in s, ENNReal.ofReal (w i * πComp i x) ∂volume := fun i ↦ by
    rw [lebesgueDensityMeasure_def, hπ_norm i, inv_one, withDensity_apply _ hs]
    simp_rw [one_mul]
    rw [← lintegral_const_mul _ (hπ_meas i).ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul (hw_nn i)]
  simp_rw [hterm, one_mul]
  have hsum_eq : (fun x ↦ ENNReal.ofReal (∑ i : Fin M, w i * πComp i x)) =
      fun x ↦ ∑ i : Fin M, ENNReal.ofReal (w i * πComp i x) :=
    funext fun x ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hπ_nn i x)
  rw [hsum_eq]
  exact lintegral_finsetSum Finset.univ fun i _ ↦
    (measurable_const.mul (hπ_meas i)).ennreal_ofReal

/-- Linearity of the Euclidean Dirichlet energy `∫ ‖eucGrad f x‖² dμ` under finite mixture
measures `μ = mixtureMeasure w ν` (`Proposition \ref{LD:assumptions}`, `main.tex:479–482`). -/
theorem langevinDirichlet_mixtureMeasure_eq {d M : ℕ} {w : Fin M → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad_int : ∀ i, Integrable (fun x ↦ ‖eucGrad f x‖ ^ 2) (ν i)) :
    ∫ x, ‖eucGrad f x‖ ^ 2 ∂(mixtureMeasure w ν) =
      ∑ i : Fin M, w i * ∫ x, ‖eucGrad f x‖ ^ 2 ∂(ν i) := by
  rw [mixtureMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn i), smul_eq_mul]
  · intro i _
    exact (hgrad_int i).smul_measure ENNReal.ofReal_ne_top

/-- **Langevin Soft Decomposition (`Proposition \ref{LD:assumptions}`, `main.tex:465–487`)**:
abstract IBP form: if `μ = mixtureMeasure w ν` and `L`, `Lcomp` satisfy the Langevin IBP identity
`⟨f, L f⟩_μ = -∫ ‖eucGrad f x‖² dμ` and `⟨f, L_i f⟩_{ν_i} = -∫ ‖eucGrad f x‖² d(ν i)`, then
`⟨f, L f⟩_μ = ∑ i, w i * ⟨f, L_i f⟩_{ν_i}`. -/
theorem langevin_generator_mixture_eq {d M : ℕ} {w : Fin M → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d)))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lcomp : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgrad_int : ∀ i, Integrable (fun x ↦ ‖eucGrad f x‖ ^ 2) (ν i))
    (hibp : ∫ x, f x * L f x ∂(mixtureMeasure w ν) =
      -∫ x, ‖eucGrad f x‖ ^ 2 ∂(mixtureMeasure w ν))
    (hibp_comp : ∀ i, ∫ x, f x * Lcomp i f x ∂(ν i) =
      -∫ x, ‖eucGrad f x‖ ^ 2 ∂(ν i)) :
    ∫ x, f x * L f x ∂(mixtureMeasure w ν) =
      ∑ i : Fin M, w i * ∫ x, f x * Lcomp i f x ∂(ν i) := by
  rw [hibp, langevinDirichlet_mixtureMeasure_eq hw_nn ν hgrad_int, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hibp_comp i]
  ring

/-- **Canonical Langevin Soft Decomposition on `divFormGenerator`
(`Proposition \ref{LD:assumptions}`, `main.tex:465–487`)**:
for any finite convex mixture `π = ∑ i, w i • πComp i` of normalized positive `C¹` densities on
`EuclideanSpace ℝ (Fin d)` and any `f ∈ C_c²(ℝ^d)`, the canonical overdamped Langevin generators
`divFormGenerator π (fun _ ↦ 1)` and `divFormGenerator (πComp i) (fun _ ↦ 1)` satisfy Condition
(2) of `Assumption \ref{a}` with exact equality:
`⟨f, ℒ_π f⟩_{Π} = ∑ i, w i * ⟨f, ℒ_{π_i} f⟩_{Π_i}`. -/
theorem divFormGenerator_langevin_mixture_eq {d M : ℕ} {w : Fin M → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin M, w i = 1)
    {πComp : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_cd : ∀ i, ContDiff ℝ 1 (πComp i)) (hπ_pos : ∀ i x, 0 < πComp i x)
    (hπ_int : ∀ i, Integrable (πComp i) volume)
    (hπ_norm : ∀ i, ∫ x, πComp i x ∂volume = 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let π : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : Fin M, w i * πComp i x
    ∫ x, f x * divFormGenerator π (fun _ ↦ 1) f x ∂(lebesgueDensityMeasure π) =
      ∑ i : Fin M, w i *
        ∫ x, f x * divFormGenerator (πComp i) (fun _ ↦ 1) f x
          ∂(lebesgueDensityMeasure (πComp i)) := by
  intro π
  have hπ_cd_mix : ContDiff ℝ 1 π :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hπ_cd i)
  have hπ_pos_mix : ∀ x, 0 < π x := fun x ↦ by
    have hex : ∃ i : Fin M, 0 < w i := by
      by_contra h
      push Not at h
      have hw0 : ∀ i : Fin M, w i = 0 := fun i ↦ le_antisymm (h i) (hw_nn i)
      simp [hw0] at hw_sum
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (hπ_pos i₀ x))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw_nn i) (hπ_pos i x).le)
        (Finset.mem_univ i₀))
  have hπ_int_mix : Integrable π volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hπ_int i).const_mul (w i)
  have hmix : lebesgueDensityMeasure π =
      mixtureMeasure w (fun i ↦ lebesgueDensityMeasure (πComp i)) :=
    lebesgueDensityMeasure_mixture_eq hw_nn hw_sum (fun i ↦ (hπ_cd i).continuous.measurable)
      (fun i x ↦ (hπ_pos i x).le) hπ_int hπ_norm
  have hgrad_int : ∀ i, Integrable (fun x ↦ ‖eucGrad f x‖ ^ 2)
      (lebesgueDensityMeasure (πComp i)) := fun i ↦ by
    have : IsProbabilityMeasure (lebesgueDensityMeasure (πComp i)) :=
      isProbabilityMeasure_lebesgueDensityMeasure (hπ_cd i).continuous (hπ_pos i) (hπ_int i)
    have hcont : Continuous (fun x ↦ ‖eucGrad f x‖ ^ 2) :=
      (continuous_eucGrad (hf.of_le (by norm_num))).norm.pow 2
    have hsupp : HasCompactSupport (fun x ↦ ‖eucGrad f x‖ ^ 2) := by
      refine (hfc.fderiv ℝ).mono fun x hx ↦ ?_
      simp only [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      have heq0 : eucGrad f x = 0 := by simp [eucGrad_def, h0]
      simp [heq0]
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp
    refine Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hC x
  rw [hmix]
  exact langevin_generator_mixture_eq hw_nn (fun i ↦ lebesgueDensityMeasure (πComp i))
    (divFormGenerator π (fun _ ↦ 1)) (fun i ↦ divFormGenerator (πComp i) (fun _ ↦ 1))
    hgrad_int
    (hmix ▸ integral_mul_divFormGenerator_lebesgueDensityMeasure hπ_cd_mix hπ_pos_mix hπ_int_mix
      hf hfc)
    (fun i ↦ integral_mul_divFormGenerator_lebesgueDensityMeasure (hπ_cd i) (hπ_pos i) (hπ_int i)
      hf hfc)

end LangevinDecomposition

/-! ### 2. Glauber Dynamics on the Hypercube (`Proposition \ref{glauber:assumptions}`) -/

section GlauberDecomposition

/-- Flip coordinate `i` of a hypercube configuration `x : Fin d → Bool`. -/
def flipCoord {d : ℕ} (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)

lemma flipCoord_apply_same {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    flipCoord x i i = !x i := by
  simp [flipCoord]

lemma flipCoord_apply_ne {d : ℕ} (x : Fin d → Bool) {i j : Fin d} (hij : j ≠ i) :
    flipCoord x i j = x j := by
  simp [flipCoord, hij]

lemma flipCoord_involutive {d : ℕ} (i : Fin d) : Function.Involutive (fun x : Fin d → Bool ↦
    flipCoord x i) := fun x ↦ by
  ext j
  by_cases hji : j = i
  · subst hji; simp [flipCoord]
  · simp [flipCoord, hji]

lemma flipCoord_flipCoord {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    flipCoord (flipCoord x i) i = x :=
  flipCoord_involutive i x

/-- Single-site heat-bath flip probability `p(x^i) / (p(x) + p(x^i))` (taking `0` when both
`p x` and `p (flipCoord x i)` vanish). -/
def glauberFlipProb {d : ℕ} (p : (Fin d → Bool) → ℝ) (x : Fin d → Bool) (i : Fin d) : ℝ :=
  if p x + p (flipCoord x i) = 0 then 0 else p (flipCoord x i) / (p x + p (flipCoord x i))

lemma glauberFlipProb_def {d : ℕ} (p : (Fin d → Bool) → ℝ) (x : Fin d → Bool) (i : Fin d) :
    glauberFlipProb p x i =
      if p x + p (flipCoord x i) = 0 then 0
      else p (flipCoord x i) / (p x + p (flipCoord x i)) := by
  rw [glauberFlipProb]

lemma glauberFlipProb_nonneg {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : Fin d → Bool) (i : Fin d) : 0 ≤ glauberFlipProb p x i := by
  rw [glauberFlipProb]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hp _) (add_nonneg (hp _) (hp _))

lemma glauberFlipProb_le_one {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (x : Fin d → Bool) (i : Fin d) : glauberFlipProb p x i ≤ 1 := by
  rw [glauberFlipProb]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : 0 < p x + p (flipCoord x i) :=
      lt_of_le_of_ne (add_nonneg (hp _) (hp _)) (Ne.symm h0)
    exact (div_le_one hpos).mpr (by linarith [hp x])

lemma mul_glauberFlipProb_symm {d : ℕ} (p : (Fin d → Bool) → ℝ)
    (x : Fin d → Bool) (i : Fin d) :
    p x * glauberFlipProb p x i = p (flipCoord x i) * glauberFlipProb p (flipCoord x i) i := by
  rw [glauberFlipProb, glauberFlipProb, flipCoord_flipCoord]
  by_cases h0 : p x + p (flipCoord x i) = 0
  · have h0' : p (flipCoord x i) + p x = 0 := by linarith
    simp [h0, h0']
  · have h0' : p (flipCoord x i) + p x ≠ 0 := by intro h; exact h0 (by linarith)
    simp only [h0, h0', ↓reduceIte]
    rw [add_comm (p (flipCoord x i)) (p x)]
    ring

/-- Discrete probability measure on `Fin d → Bool` induced by a PMF `p`. -/
def hypercubeMeasure {d : ℕ} (p : (Fin d → Bool) → ℝ) : Measure (Fin d → Bool) :=
  ∑ x : Fin d → Bool, ENNReal.ofReal (p x) • Measure.dirac x

lemma hypercubeMeasure_def {d : ℕ} (p : (Fin d → Bool) → ℝ) :
    hypercubeMeasure p = ∑ x : Fin d → Bool, ENNReal.ofReal (p x) • Measure.dirac x := by
  rw [hypercubeMeasure]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma isProbabilityMeasure_hypercubeMeasure {d : ℕ} {p : (Fin d → Bool) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    IsProbabilityMeasure (hypercubeMeasure p) := by
  refine ⟨?_⟩
  rw [hypercubeMeasure, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp_nn x), hp_sum, ENNReal.ofReal_one]

lemma integral_hypercubeMeasure {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (f : (Fin d → Bool) → ℝ) :
    ∫ x, f x ∂(hypercubeMeasure p) = ∑ x, p x * f x := by
  rw [hypercubeMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul, integral_dirac]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Heat-bath Glauber dynamics transition kernel on `Fin d → Bool` (`main.tex:496–501`).
For `d > 0`, chooses a coordinate `i` uniformly in `Fin d`, flips `x i` with probability
`glauberFlipProb p x i`, and stays at `x` otherwise. -/
def glauberKernel {d : ℕ} (p : (Fin d → Bool) → ℝ) : Kernel (Fin d → Bool) (Fin d → Bool) :=
  Kernel.ofFunOfCountable fun x ↦
    if d = 0 then Measure.dirac x
    else
      (ENNReal.ofReal (1 / (d : ℝ))) •
        ∑ i : Fin d,
          (ENNReal.ofReal (glauberFlipProb p x i) • Measure.dirac (flipCoord x i) +
           ENNReal.ofReal (1 - glauberFlipProb p x i) • Measure.dirac x)

lemma glauberKernel_apply {d : ℕ} [NeZero d] (p : (Fin d → Bool) → ℝ) (x : Fin d → Bool) :
    glauberKernel p x =
      (ENNReal.ofReal (1 / (d : ℝ))) •
        ∑ i : Fin d,
          (ENNReal.ofReal (glauberFlipProb p x i) • Measure.dirac (flipCoord x i) +
           ENNReal.ofReal (1 - glauberFlipProb p x i) • Measure.dirac x) := by
  rw [glauberKernel]
  change (if d = 0 then Measure.dirac x
    else
      (ENNReal.ofReal (1 / (d : ℝ))) •
        ∑ i : Fin d,
          (ENNReal.ofReal (glauberFlipProb p x i) • Measure.dirac (flipCoord x i) +
           ENNReal.ofReal (1 - glauberFlipProb p x i) • Measure.dirac x)) = _
  simp [NeZero.ne d]

lemma isMarkovKernel_glauberKernel {d : ℕ} {p : (Fin d → Bool) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) :
    IsMarkovKernel (glauberKernel p) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [glauberKernel]
  change (if d = 0 then Measure.dirac x
    else
      (ENNReal.ofReal (1 / (d : ℝ))) •
        ∑ i : Fin d,
          (ENNReal.ofReal (glauberFlipProb p x i) • Measure.dirac (flipCoord x i) +
           ENNReal.ofReal (1 - glauberFlipProb p x i) • Measure.dirac x)) Set.univ = 1
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte, smul_apply, measure_finset_sum_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    have hterm : ∀ i : Fin d,
        ENNReal.ofReal (glauberFlipProb p x i) +
          ENNReal.ofReal (1 - glauberFlipProb p x i) = 1 := fun i ↦ by
      rw [← ENNReal.ofReal_add (glauberFlipProb_nonneg hp_nn x i)
        (sub_nonneg.mpr (glauberFlipProb_le_one hp_nn x i))]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hd_pos.ne', ENNReal.ofReal_one]

lemma markovStepOp_glauberKernel {d : ℕ} [NeZero d] {p : (Fin d → Bool) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (f : (Fin d → Bool) → ℝ) (x : Fin d → Bool) :
    markovStepOp (glauberKernel p) f x =
      (1 / (d : ℝ)) * ∑ i : Fin d,
        (glauberFlipProb p x i * f (flipCoord x i) + (1 - glauberFlipProb p x i) * f x) := by
  rw [markovStepOp_apply, glauberKernel_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : Integrable f
        (ENNReal.ofReal (glauberFlipProb p x i) • Measure.dirac (flipCoord x i)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable f (ENNReal.ofReal (1 - glauberFlipProb p x i) • Measure.dirac x) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (glauberFlipProb_nonneg hp_nn x i),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (glauberFlipProb_le_one hp_nn x i)),
      smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
  · intro i _
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Reversibility of heat-bath Glauber dynamics with respect to `hypercubeMeasure p`. -/
lemma isReversible_glauberKernel {d : ℕ} [NeZero d] {p : (Fin d → Bool) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) :
    (glauberKernel p).IsReversible (hypercubeMeasure p) := by
  classical
  intro A B _ _
  have heval : ∀ (S T : Set (Fin d → Bool)),
      ∫⁻ x in S, glauberKernel p x T ∂(hypercubeMeasure p) =
        ∑ x : Fin d → Bool, if x ∈ S then ENNReal.ofReal (p x) * glauberKernel p x T else 0 := by
    intro S T
    rw [← lintegral_indicator (MeasurableSet.of_discrete (s := S)), hypercubeMeasure,
      lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]
  rw [heval A B, heval B A]
  have hterm : ∀ (S T : Set (Fin d → Bool)),
      (∑ x : Fin d → Bool, if x ∈ S then ENNReal.ofReal (p x) * glauberKernel p x T else 0) =
        ENNReal.ofReal (1 / (d : ℝ)) * ∑ i : Fin d,
          ((∑ x : Fin d → Bool, if x ∈ S ∧ flipCoord x i ∈ T then
              ENNReal.ofReal (p x * glauberFlipProb p x i) else 0) +
           (∑ x : Fin d → Bool, if x ∈ S ∧ x ∈ T then
              ENNReal.ofReal (p x * (1 - glauberFlipProb p x i)) else 0)) := by
    intro S T
    have hexpand : ∀ x : Fin d → Bool,
        (if x ∈ S then ENNReal.ofReal (p x) * glauberKernel p x T else 0) =
          ENNReal.ofReal (1 / (d : ℝ)) * ∑ i : Fin d,
            ((if x ∈ S ∧ flipCoord x i ∈ T then
                ENNReal.ofReal (p x * glauberFlipProb p x i) else 0) +
             (if x ∈ S ∧ x ∈ T then
                ENNReal.ofReal (p x * (1 - glauberFlipProb p x i)) else 0)) := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [hx, true_and, ↓reduceIte, glauberKernel_apply, smul_apply,
          measure_finset_sum_apply, add_apply, smul_eq_mul]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (p x)), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (hp_nn x), ← ENNReal.ofReal_mul (hp_nn x)]
        congr 1
        · by_cases hfx : flipCoord x i ∈ T
          · simp [hfx]
          · simp [Measure.dirac_apply, hfx]
        · by_cases hxT : x ∈ T
          · simp [hxT]
          · simp [Measure.dirac_apply, hxT]
      · simp [hx]
    simp_rw [hexpand, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
  rw [hterm A B, hterm B A]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  · refine Finset.sum_bij (fun x _ ↦ flipCoord x i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x _ y _ hxy
      simpa [flipCoord_flipCoord] using congrArg (fun z ↦ flipCoord z i) hxy
    · intro y _; exact ⟨flipCoord y i, Finset.mem_univ _, flipCoord_flipCoord y i⟩
    · intro x _
      rw [flipCoord_flipCoord, mul_glauberFlipProb_symm p x i]
      by_cases h1 : x ∈ A <;> by_cases h2 : flipCoord x i ∈ B <;> simp [h1, h2]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]

/-- Explicit edge-sum formula for the Glauber Dirichlet form (`main.tex:517–521`):
`-⟨f, (P - I) f⟩_p = (1 / (2 d)) ∑_{x, i} (f x - f (x^i))² p(x) glauberFlipProb p x i`. -/
lemma neg_inner_glauber_eq_edge_sum {d : ℕ} [NeZero d] {p : (Fin d → Bool) → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (f : (Fin d → Bool) → ℝ) :
    -(∫ x, f x * markovDiffGenerator (glauberKernel p) f x ∂(hypercubeMeasure p)) =
      (1 / (2 * (d : ℝ))) * ∑ x : Fin d → Bool, ∑ i : Fin d,
        (f x - f (flipCoord x i)) ^ 2 * (p x * glauberFlipProb p x i) := by
  rw [integral_hypercubeMeasure hp_nn]
  have hgen : ∀ x, markovDiffGenerator (glauberKernel p) f x =
      (1 / (d : ℝ)) * ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x) := fun x ↦ by
    rw [markovDiffGenerator_apply, markovStepOp_glauberKernel hp_nn f x]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have h1 : f x = (1 / (d : ℝ)) * ∑ _i : Fin d, f x := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_ne]
    conv_rhs => rw [show ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x) =
      ∑ i : Fin d, ((glauberFlipProb p x i * f (flipCoord x i) +
        (1 - glauberFlipProb p x i) * f x) - f x) from
      Finset.sum_congr rfl fun i _ ↦ by ring]
    rw [Finset.sum_sub_distrib, mul_sub, ← h1]
  simp_rw [hgen]
  have hLHS : -(∑ x : Fin d → Bool,
        p x * (f x * ((1 / (d : ℝ)) *
          ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x)))) =
      (1 / (d : ℝ)) * ∑ i : Fin d, ∑ x : Fin d → Bool,
        f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i) := by
    rw [← Finset.sum_neg_distrib]
    have hstep : ∀ x : Fin d → Bool,
        -(p x * (f x * ((1 / (d : ℝ)) *
            ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x)))) =
          (1 / (d : ℝ)) * ∑ i : Fin d,
            f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i) := fun x ↦ by
      rw [show -(p x * (f x * ((1 / (d : ℝ)) *
            ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x)))) =
          (1 / (d : ℝ)) * ((-(p x * f x)) *
            ∑ i : Fin d, glauberFlipProb p x i * (f (flipCoord x i) - f x)) by ring,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hLHS]
  have hsymm : ∀ i : Fin d,
      2 * (∑ x : Fin d → Bool,
        f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i)) =
      ∑ x : Fin d → Bool,
        (f x - f (flipCoord x i)) ^ 2 * (p x * glauberFlipProb p x i) := fun i ↦ by
    have hbij : ∑ x : Fin d → Bool,
          f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i) =
        ∑ x : Fin d → Bool,
          f (flipCoord x i) * (f (flipCoord x i) - f x) * (p x * glauberFlipProb p x i) := by
      refine Finset.sum_bij (fun x _ ↦ flipCoord x i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro x _ y _ hxy
        simpa [flipCoord_flipCoord] using congrArg (fun z ↦ flipCoord z i) hxy
      · intro y _; exact ⟨flipCoord y i, Finset.mem_univ _, flipCoord_flipCoord y i⟩
      · intro x _
        rw [flipCoord_flipCoord, mul_glauberFlipProb_symm p x i]
    calc 2 * (∑ x : Fin d → Bool,
            f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i))
        = (∑ x : Fin d → Bool,
            f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i)) +
          (∑ x : Fin d → Bool,
            f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i)) := by ring
      _ = (∑ x : Fin d → Bool,
            f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i)) +
          (∑ x : Fin d → Bool,
            f (flipCoord x i) * (f (flipCoord x i) - f x) * (p x * glauberFlipProb p x i)) := by
            rw [hbij]
      _ = ∑ x : Fin d → Bool,
            (f x - f (flipCoord x i)) ^ 2 * (p x * glauberFlipProb p x i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hsum_eq : ∑ x : Fin d → Bool, ∑ i : Fin d,
        (f x - f (flipCoord x i)) ^ 2 * (p x * glauberFlipProb p x i) =
      2 * ∑ i : Fin d, ∑ x : Fin d → Bool,
        f x * (f x - f (flipCoord x i)) * (p x * glauberFlipProb p x i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (hsymm i).symm
  rw [hsum_eq]
  ring

/-- Core algebraic inequality underlying `Proposition \ref{glauber:assumptions}` (`main.tex:524`):
for nonnegative `u_k, v_k ≥ 0`,
`∑_k (u_k v_k / (u_k + v_k)) ≤ (∑_k u_k)(∑_k v_k) / (∑_k (u_k + v_k))`
(with `0 / 0 = 0`), i.e., concavity of the harmonic mean `(u, v) ↦ u v / (u + v)` (equivalently
weighted Chebyshev on oppositely ordered sequences `a_k = u_k / (u_k + v_k)` and `b_k = 1 - a_k`).
-/
private lemma sum_harmonic_prod_le {M : ℕ} {u v : Fin M → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) :
    (∑ k : Fin M, if u k + v k = 0 then 0 else u k * v k / (u k + v k)) ≤
      if ∑ k, (u k + v k) = 0 then 0 else (∑ k, u k) * (∑ k, v k) / ∑ k, (u k + v k) := by
  by_cases hS : ∑ k : Fin M, (u k + v k) = 0
  · simp only [hS, ↓reduceIte]
    have hzero : ∀ k : Fin M, u k + v k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ add_nonneg (hu j) (hv j)).mp hS k
        (Finset.mem_univ k)
    simp [hzero]
  · simp only [hS, ↓reduceIte]
    have hS_pos : 0 < ∑ k : Fin M, (u k + v k) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ add_nonneg (hu k) (hv k)) (Ne.symm hS)
    rw [le_div_iff₀ hS_pos]
    let A : ℝ := ∑ k, u k
    let B : ℝ := ∑ k, v k
    let S : ℝ := ∑ k, (u k + v k)
    have hS_eq : S = A + B := Finset.sum_add_distrib
    have hterm_id : ∀ k : Fin M,
        (if u k + v k = 0 then 0 else u k * v k / (u k + v k)) * S ≤
          u k * B + v k * A - (u k + v k) * (A * B / S) := fun k ↦ by
      by_cases hk : u k + v k = 0
      · have huk : u k = 0 := by linarith [hu k, hv k]
        have hvk : v k = 0 := by linarith [hu k, hv k]
        simp [huk, hvk]
      · simp only [hk, ↓reduceIte]
        have hk_pos : 0 < u k + v k := lt_of_le_of_ne (add_nonneg (hu k) (hv k)) (Ne.symm hk)
        have hsq : 0 ≤ (u k * B - v k * A) ^ 2 / ((u k + v k) * S) :=
          div_nonneg (sq_nonneg _) (mul_pos hk_pos hS_pos).le
        have halg : (u k * B + v k * A - (u k + v k) * (A * B / S)) -
            (u k * v k / (u k + v k)) * S =
            (u k * B - v k * A) ^ 2 / ((u k + v k) * S) := by
          have hAB : A + B ≠ 0 := by rwa [← hS_eq]
          rw [hS_eq]
          field_simp [hk_pos.ne', hAB]
          ring
        linarith
    have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_id k
    rw [← Finset.sum_mul] at hsum_le
    have hRHS : (∑ k : Fin M, (u k * B + v k * A - (u k + v k) * (A * B / S))) = A * B := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : ∑ k : Fin M, u k = A := rfl
      have h2 : ∑ k : Fin M, v k = B := rfl
      have h3 : (∑ k : Fin M, u k) + ∑ k : Fin M, v k = S := hS_eq.symm
      rw [h3, h1, h2, mul_div_cancel₀ _ hS_pos.ne']
      ring
    linarith

/-- **Glauber Soft Decomposition (`Proposition \ref{glauber:assumptions}`, `main.tex:504–532`)**:
for a mixture distribution `p x = ∑ k, w k * pComp k x` on the hypercube `Fin d → Bool`, the
heat-bath Glauber dynamics generator `L = P - I` satisfies Condition (2) of `Assumption \ref{a}`:
`⟨f, (P - I) f⟩_p ≤ ∑ k, w k * ⟨f, (P_k - I) f⟩_{p_k}`. -/
theorem glauber_generator_mixture_le {d M : ℕ} [NeZero d] {w : Fin M → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) {pComp : Fin M → (Fin d → Bool) → ℝ}
    (hp_nn : ∀ k x, 0 ≤ pComp k x) (f : (Fin d → Bool) → ℝ) :
    let p : (Fin d → Bool) → ℝ := fun x ↦ ∑ k, w k * pComp k x
    ∫ x, f x * markovDiffGenerator (glauberKernel p) f x ∂(hypercubeMeasure p) ≤
      ∑ k : Fin M, w k *
        ∫ x, f x * markovDiffGenerator (glauberKernel (pComp k)) f x
          ∂(hypercubeMeasure (pComp k)) := by
  intro p
  have hp_mix_nn : ∀ x, 0 ≤ p x := fun x ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (hp_nn k x)
  suffices hdir :
      ∑ k : Fin M, w k *
          (-(∫ x, f x * markovDiffGenerator (glauberKernel (pComp k)) f x
              ∂(hypercubeMeasure (pComp k)))) ≤
        -(∫ x, f x * markovDiffGenerator (glauberKernel p) f x ∂(hypercubeMeasure p)) by
    simp only [mul_neg, Finset.sum_neg_distrib] at hdir
    linarith
  rw [neg_inner_glauber_eq_edge_sum hp_mix_nn f]
  have hcomp_dir : ∀ k : Fin M,
      -(∫ x, f x * markovDiffGenerator (glauberKernel (pComp k)) f x
          ∂(hypercubeMeasure (pComp k))) =
        (1 / (2 * (d : ℝ))) * ∑ x : Fin d → Bool, ∑ i : Fin d,
          (f x - f (flipCoord x i)) ^ 2 * (pComp k x * glauberFlipProb (pComp k) x i) := fun k ↦
    neg_inner_glauber_eq_edge_sum (hp_nn k) f
  simp_rw [hcomp_dir, ← mul_assoc, mul_comm _ (1 / (2 * (d : ℝ))), mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hlhs_swap : ∑ k : Fin M, w k * ∑ x : Fin d → Bool, ∑ i : Fin d,
        (f x - f (flipCoord x i)) ^ 2 * (pComp k x * glauberFlipProb (pComp k) x i) =
      ∑ x : Fin d → Bool, ∑ i : Fin d, (f x - f (flipCoord x i)) ^ 2 *
        ∑ k : Fin M, w k * (pComp k x * glauberFlipProb (pComp k) x i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs_swap]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let u : Fin M → ℝ := fun k ↦ w k * pComp k x
  let v : Fin M → ℝ := fun k ↦ w k * pComp k (flipCoord x i)
  have hu : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (hw_nn k) (hp_nn k x)
  have hv : ∀ k, 0 ≤ v k := fun k ↦ mul_nonneg (hw_nn k) (hp_nn k (flipCoord x i))
  have h1 : ∀ k : Fin M,
      w k * (pComp k x * glauberFlipProb (pComp k) x i) =
        if u k + v k = 0 then 0 else u k * v k / (u k + v k) := fun k ↦ by
    dsimp only [u, v, glauberFlipProb]
    by_cases hw0 : w k = 0
    · simp [hw0]
    · have hw_pos : 0 < w k := lt_of_le_of_ne (hw_nn k) (Ne.symm hw0)
      by_cases hp0 : pComp k x + pComp k (flipCoord x i) = 0
      · have huv0 : w k * pComp k x + w k * pComp k (flipCoord x i) = 0 := by
          rw [← mul_add, hp0, mul_zero]
        simp [hp0, huv0]
      · have huv_ne : w k * pComp k x + w k * pComp k (flipCoord x i) ≠ 0 := by
          rw [← mul_add]; exact mul_ne_zero hw_pos.ne' hp0
        simp only [hp0, huv_ne, ↓reduceIte]
        field_simp [hw_pos.ne', hp0]
  have h2 : p x * glauberFlipProb p x i =
      if ∑ k, (u k + v k) = 0 then 0 else (∑ k, u k) * (∑ k, v k) / ∑ k, (u k + v k) := by
    have hsum_uv : ∑ k : Fin M, (u k + v k) = p x + p (flipCoord x i) := Finset.sum_add_distrib
    rw [hsum_uv, glauberFlipProb]
    split_ifs with h0
    · simp
    · dsimp only [u, v, p]
      exact (mul_div_assoc _ _ _).symm
  simp_rw [h1]
  rw [h2]
  exact sum_harmonic_prod_le hu hv

end GlauberDecomposition

end Papers.arxiv_2405_19553
