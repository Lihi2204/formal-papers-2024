module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.ProposalSplitting

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Reduced Radon–Nikodym Derivative of the Surrogate mMALA Proposal

Formalization of Section 5.4 (`sec_05.tex:89-98`) of Cao, O'Leary-Roseberry, and Ghattas
(`arXiv:2403.08220v2`):
1. The exact reduced Radon–Nikodym derivative `surrogateReducedRN` between the surrogate mMALA
   proposal and the pCN proposal, its strict positivity `surrogateReducedRN_pos`, and its pCN
   limit `surrogateReducedRN_eq_one_of_zero`.
2. Infinite-dimensional density theorem `surrogateReducedRN_is_density_wrt_pcn`, proving that
   reweighting the pCN proposal kernel by `surrogateReducedRN` reproduces the full-space
   surrogate mMALA Gaussian proposal `ProbabilityTheory.hilbertGaussian`.
3. Joint measurability `measurable_surrogateReducedRN_comp` for state-dependent surrogates.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2403_08220

/-! ### Reduced Radon–Nikodym Derivative with Respect to pCN -/

section ReducedRadonNikodym
variable {r : ℕ}
local notation "R_r" => EuclideanSpace ℝ (Fin r)

/-- Repaired reduced Radon–Nikodym derivative `\widetilde{\rho_{0,r}}` between the surrogate mMALA
proposal and the pCN proposal (`sec_05.tex:94-97`, using multiplicative determinant factor
`\times \prod_{j=1}^r √(d_j + 1)`). -/
def surrogateReducedRN (dt : ℝ) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r m₁ m₂ : R_r) : ℝ :=
  let s := pcnStepSize dt
  let mHat := (√(1 - s ^ 2))⁻¹ • (m₂ - s • m₁)
  let H_r := P_r ∘L diagOp d ∘L P_r†
  Real.exp
      (-(dt / 8) *
          ∑ j : Fin r, (d j + 1)⁻¹ * (d j * ((P_r†) m₁).ofLp j - ((P_r†) g_r).ofLp j) ^ 2 +
        (√dt / 2) * ⟪mHat, H_r m₁ - g_r⟫_ℝ - (1 / 2 : ℝ) * ⟪mHat, H_r mHat⟫_ℝ) *
    ∏ j : Fin r, √(d j + 1)

/-- Definitional unfolding of `surrogateReducedRN`. -/
theorem surrogateReducedRN_def (dt : ℝ) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r m₁ m₂ : R_r) :
    surrogateReducedRN dt P_r d g_r m₁ m₂ =
      Real.exp
          (-(dt / 8) *
              ∑ j : Fin r,
                (d j + 1)⁻¹ * (d j * ((P_r†) m₁).ofLp j - ((P_r†) g_r).ofLp j) ^ 2 +
            (√dt / 2) *
              ⟪(√(1 - pcnStepSize dt ^ 2))⁻¹ • (m₂ - pcnStepSize dt • m₁),
                (P_r ∘L diagOp d ∘L P_r†) m₁ - g_r⟫_ℝ -
            (1 / 2 : ℝ) *
              ⟪(√(1 - pcnStepSize dt ^ 2))⁻¹ • (m₂ - pcnStepSize dt • m₁),
                (P_r ∘L diagOp d ∘L P_r†)
                  ((√(1 - pcnStepSize dt ^ 2))⁻¹ • (m₂ - pcnStepSize dt • m₁))⟫_ℝ) *
        ∏ j : Fin r, √(d j + 1) := by rfl

/-- Strict positivity of `surrogateReducedRN` whenever `∀ j, 0 ≤ d j`. -/
theorem surrogateReducedRN_pos (dt : ℝ) (P_r : R_r →L[ℝ] R_r) {d : Fin r → ℝ}
    (hd : ∀ j, 0 ≤ d j) (g_r m₁ m₂ : R_r) :
    0 < surrogateReducedRN dt P_r d g_r m₁ m₂ := by
  rw [surrogateReducedRN_def]
  exact mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (by linarith [hd j]))

/-- Reduction of `surrogateReducedRN` to `1` when `d = 0` and `g_r = 0` (pCN limit). -/
theorem surrogateReducedRN_eq_one_of_zero (dt : ℝ) (P_r : R_r →L[ℝ] R_r) (m₁ m₂ : R_r) :
    surrogateReducedRN dt P_r 0 0 m₁ m₂ = 1 := by
  rw [surrogateReducedRN_def]
  have hD : diagOp (0 : Fin r → ℝ) = 0 := diagOp_zero
  simp [hD]

private lemma surrogateReducedRN_eq_prod (dt : ℝ) {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1)
    (d : Fin r → ℝ) (g_r m₁ m₂ : R_r) :
    let s := pcnStepSize dt
    let z := (P_r†) ((√(1 - s ^ 2))⁻¹ • (m₂ - s • m₁))
    let b : Fin r → ℝ := fun j ↦ d j * ((P_r†) m₁).ofLp j - ((P_r†) g_r).ofLp j
    surrogateReducedRN dt P_r d g_r m₁ m₂ =
      ∏ j : Fin r,
        √(d j + 1) *
          Real.exp
            (-(dt / 8) * (d j + 1)⁻¹ * b j ^ 2 + (√dt / 2) * b j * z.ofLp j -
              (1 / 2 : ℝ) * d j * z.ofLp j ^ 2) := by
  dsimp only
  set s := pcnStepSize dt
  set mHat := (√(1 - s ^ 2))⁻¹ • (m₂ - s • m₁)
  set z := (P_r†) mHat
  set b : Fin r → ℝ := fun j ↦ d j * ((P_r†) m₁).ofLp j - ((P_r†) g_r).ofLp j
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm, surrogateReducedRN_def]
  congr 2
  have h1 : ⟪mHat, (P_r ∘L diagOp d ∘L P_r†) m₁ - g_r⟫_ℝ = ∑ j : Fin r, b j * z.ofLp j := by
    have hgr : g_r = P_r ((P_r†) g_r) := by
      rw [← ContinuousLinearMap.comp_apply P_r (P_r†), orthogonal_comp_adjoint hP,
        one_apply_eq_self]
    conv_lhs =>
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hgr, ← map_sub]
    rw [← ContinuousLinearMap.adjoint_inner_left P_r, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, diagOp_apply_coord, RCLike.inner_apply,
      conj_trivial, b, z]
  have h2 : ⟪mHat, (P_r ∘L diagOp d ∘L P_r†) mHat⟫_ℝ = ∑ j : Fin r, d j * z.ofLp j ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left P_r, inner_diagOp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [z]; ring
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {T : α → β} (hT : Measurable T) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.map T).withDensity g = (μ.withDensity (g ∘ T)).map T := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hT hs, withDensity_apply _ (hT hs),
    setLIntegral_map hs hg hT]
  rfl

private lemma prod_withDensity_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {h : β → ℝ≥0∞} (hh : Measurable h) (hfin : ∀ y, h y ≠ ⊤) :
    (μ.prod ν).withDensity (fun p : α × β ↦ h p.2) = μ.prod (ν.withDensity h) := by
  have _ : SigmaFinite (ν.withDensity h) := SigmaFinite.withDensity_of_ne_top' hfin
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
  have hind : (s ×ˢ t).indicator (fun p : α × β ↦ h p.2) =
      fun p ↦ s.indicator (1 : α → ℝ≥0∞) p.1 * t.indicator h p.2 := funext fun p ↦ by
    by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ t <;> simp [h1, h2]
  have h1m : Measurable (s.indicator (1 : α → ℝ≥0∞)) := measurable_const.indicator hs
  have hpm : AEMeasurable (fun p : α × β ↦ s.indicator (1 : α → ℝ≥0∞) p.1 * t.indicator h p.2)
      (μ.prod ν) :=
    ((h1m.comp measurable_fst).mul ((hh.indicator ht).comp measurable_snd)).aemeasurable
  rw [hind, lintegral_prod _ hpm]
  simp_rw [lintegral_const_mul _ (hh.indicator ht)]
  rw [lintegral_mul_const _ h1m, lintegral_indicator_one hs,
    withDensity_apply _ ht, ← lintegral_indicator ht]

private lemma pi_withDensity_fin {r : ℕ} (μ : Fin r → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    {w : Fin r → ℝ → ℝ≥0∞} (hw : ∀ j, Measurable (w j)) (hfin : ∀ j x, w j x ≠ ⊤) :
    (Measure.pi μ).withDensity (fun z ↦ ∏ j : Fin r, w j (z j)) =
      Measure.pi (fun j ↦ (μ j).withDensity (w j)) := by
  have _ : ∀ j, SigmaFinite ((μ j).withDensity (w j)) :=
    fun j ↦ SigmaFinite.withDensity_of_ne_top' (hfin j)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun z : Fin r → ℝ ↦ ∏ j : Fin r, w j (z j)) =
      fun z ↦ ∏ j : Fin r, (s j).indicator (w j) (z j) := funext fun z ↦ by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun j _ ↦ (Set.indicator_of_mem (hz j trivial) (w j)).symm
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_univ_pi, not_forall] at hz
      obtain ⟨j₀, hj₀⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ (w j₀))).symm
  rw [hind, TauCeti.lintegral_fintype_prod_eq_prod μ fun j ↦ (hw j).indicator (hs j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [withDensity_apply _ (hs j), ← lintegral_indicator (hs j)]

private lemma gaussianReal_zero_one_withDensity_tilt {dt dj : ℝ} (hdt : 0 < dt) (hdj : 0 ≤ dj)
    (bj : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).withDensity
        (fun z ↦ ENNReal.ofReal
          (√(dj + 1) * Real.exp
            (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z - (1 / 2 : ℝ) * dj * z ^ 2))) =
      (ProbabilityTheory.gaussianReal 0 1).map
        (fun y ↦ (√dt / 2) * (dj + 1)⁻¹ * bj + (√(dj + 1))⁻¹ * y) := by
  have hpos : 0 < dj + 1 := by linarith
  let μj : ℝ := (√dt / 2) * (dj + 1)⁻¹ * bj
  let vj : ℝ≥0 := ⟨(dj + 1)⁻¹, inv_nonneg.mpr hpos.le⟩
  have hvj_coe : (vj : ℝ) = (dj + 1)⁻¹ := rfl
  have hvj : vj ≠ 0 := by
    intro h0; have : (vj : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h0
    exact (inv_pos.mpr hpos).ne' (hvj_coe ▸ this)
  have hpdf : ∀ z : ℝ,
      ProbabilityTheory.gaussianPDF 0 1 z *
          ENNReal.ofReal (√(dj + 1) * Real.exp
            (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z - (1 / 2 : ℝ) * dj * z ^ 2)) =
        ProbabilityTheory.gaussianPDF μj vj z := fun z ↦ by
    rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
      ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
    congr 1
    rw [ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal]
    have hpre : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * √(dj + 1) = (√(2 * π * (vj : ℝ)))⁻¹ := by
      have hsq : √(2 * π * (vj : ℝ)) = √(2 * π) * (√(dj + 1))⁻¹ := by
        rw [hvj_coe, Real.sqrt_mul (by positivity), Real.sqrt_inv]
      rw [NNReal.coe_one, mul_one, hsq, mul_inv, inv_inv]
    have hexp :
        -(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) +
            (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z - (1 / 2 : ℝ) * dj * z ^ 2) =
          -(z - μj) ^ 2 / (2 * (vj : ℝ)) := by
      have hdt_sq : √dt ^ 2 = dt := Real.sq_sqrt hdt.le
      dsimp only [μj]
      rw [NNReal.coe_one, hvj_coe]
      field_simp [hpos.ne']
      ring_nf
      rw [hdt_sq]
    calc (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) *
            (√(dj + 1) * Real.exp
              (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z - (1 / 2 : ℝ) * dj * z ^ 2))
        = ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * √(dj + 1)) *
            Real.exp (-(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) +
              (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z -
                (1 / 2 : ℝ) * dj * z ^ 2)) := by rw [Real.exp_add]; ring
      _ = (√(2 * π * (vj : ℝ)))⁻¹ * Real.exp (-(z - μj) ^ 2 / (2 * (vj : ℝ))) := by
          rw [hpre, hexp]
  have h1 : (ProbabilityTheory.gaussianReal 0 1).withDensity
      (fun z ↦ ENNReal.ofReal (√(dj + 1) * Real.exp
        (-(dt / 8) * (dj + 1)⁻¹ * bj ^ 2 + (√dt / 2) * bj * z - (1 / 2 : ℝ) * dj * z ^ 2))) =
      ProbabilityTheory.gaussianReal μj vj := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ProbabilityTheory.gaussianReal_of_var_ne_zero μj hvj,
      ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) (by fun_prop)]
    exact withDensity_congr_ae (ae_of_all _ fun z ↦ hpdf z)
  have h2 : (ProbabilityTheory.gaussianReal 0 1).map
      (fun y ↦ μj + (√(dj + 1))⁻¹ * y) = ProbabilityTheory.gaussianReal μj vj := by
    have hcomp : (fun y : ℝ ↦ μj + (√(dj + 1))⁻¹ * y) =
        (fun y : ℝ ↦ μj + y) ∘ (fun y : ℝ ↦ (√(dj + 1))⁻¹ * y) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; rw [hvj_coe]; simp [inv_pow, Real.sq_sqrt hpos.le]
  exact h1.trans h2.symm

private lemma pcnStepSize_identities {dt : ℝ} (hdt : 0 < dt) :
    0 < √(1 - pcnStepSize dt ^ 2) ∧
      √(1 - pcnStepSize dt ^ 2) * (√dt / 2) = 1 - pcnStepSize dt := by
  have hden : 0 < 4 + dt := by linarith
  have h1s : 1 - pcnStepSize dt ^ 2 = (4 * √dt / (4 + dt)) ^ 2 := by
    rw [pcnStepSize_def]
    have hdt_sq : √dt ^ 2 = dt := Real.sq_sqrt hdt.le
    field_simp [hden.ne']; nlinarith [hdt_sq]
  have hsqrt : √(1 - pcnStepSize dt ^ 2) = 4 * √dt / (4 + dt) := by
    rw [h1s, Real.sqrt_sq (by positivity)]
  refine ⟨by rw [hsqrt]; positivity, ?_⟩
  rw [hsqrt, pcnStepSize_def]
  have hdt_sq : √dt ^ 2 = dt := Real.sq_sqrt hdt.le
  field_simp [hden.ne']; nlinarith [hdt_sq]

/-- **Exact infinite-dimensional Radon–Nikodym theorem (`sec_05.tex:89-98`)**: reweighting the pCN
proposal `pcnProposalKernel C_pr (pcnStepSize dt) m₁` by `surrogateReducedRN` recovers the exact
full-space surrogate mMALA Gaussian proposal `hilbertGaussian`. -/
theorem surrogateReducedRN_is_density_wrt_pcn {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ)
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) (g_r : R_r)
    {dt : ℝ} (hdt : 0 < dt) (m₁ : M) :
    (pcnProposalKernel C_pr (pcnStepSize dt) m₁).withDensity
        (fun m₂ ↦ ENNReal.ofReal (surrogateReducedRN dt P_r d g_r (E_r m₁) (E_r m₂))) =
      ProbabilityTheory.hilbertGaussian
        (pcnStepSize dt • m₁ +
          (1 - pcnStepSize dt) • surrogateMmalaDrift C_pr ψ P_r d g_r E_r m₁)
        ((1 - pcnStepSize dt ^ 2) • surrogateLocalPostCov C_pr ψ P_r d E_r) := by
  set s := pcnStepSize dt
  have ⟨hc_pos, hc_mul⟩ := pcnStepSize_identities hdt
  set c := √(1 - s ^ 2)
  set Q := complProj C_pr ψ E_r
  set Ψ := paramDecoderM C_pr ψ
  let T : M × R_r → M := fun p ↦ s • m₁ + c • (Q p.1 + Ψ p.2)
  have hT_meas : Measurable T := by dsimp only [T]; fun_prop
  have hpcn_eq : pcnProposalKernel C_pr s m₁ =
      ((priorMeasure C_pr).prod (ProbabilityTheory.stdGaussian R_r)).map T := by
    conv_lhs =>
      rw [pcnProposalKernel_apply, ← map_splitSum_encoder_priorMeasure hPos htc hψ hExt,
        Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let b : Fin r → ℝ := fun j ↦ d j * ((P_r†) (E_r m₁)).ofLp j - ((P_r†) g_r).ofLp j
  let w : Fin r → ℝ → ℝ≥0∞ := fun j z ↦
    ENNReal.ofReal (√(d j + 1) * Real.exp
      (-(dt / 8) * (d j + 1)⁻¹ * b j ^ 2 + (√dt / 2) * b j * z - (1 / 2 : ℝ) * d j * z ^ 2))
  let h_xi : R_r → ℝ≥0∞ := fun ξ ↦ ∏ j : Fin r, w j (((P_r†) ξ).ofLp j)
  have hg_meas : Measurable
      (fun m₂ : M ↦ ENNReal.ofReal (surrogateReducedRN dt P_r d g_r (E_r m₁) (E_r m₂))) := by
    simp only [surrogateReducedRN_def]; fun_prop
  have hET (p : M × R_r) : E_r (T p) = s • E_r m₁ + c • p.2 := by
    have hEQ : E_r (Q p.1) = 0 := by
      rw [complProj_apply, map_sub, reducedProj_apply, ← ContinuousLinearMap.comp_apply E_r,
        encoderM_comp_paramDecoderM hψ hExt, one_apply_eq_self, sub_self]
    have hEΨ : E_r (Ψ p.2) = p.2 := by
      rw [← ContinuousLinearMap.comp_apply E_r Ψ, encoderM_comp_paramDecoderM hψ hExt,
        one_apply_eq_self]
    dsimp only [T]; rw [map_add, map_smul, map_smul, map_add, hEQ, zero_add, hEΨ]
  have hgT :
      (fun m₂ : M ↦ ENNReal.ofReal (surrogateReducedRN dt P_r d g_r (E_r m₁) (E_r m₂))) ∘ T =
        fun p : M × R_r ↦ h_xi p.2 := funext fun p ↦ by
    simp only [Function.comp_apply]
    have hmHat : c⁻¹ • (E_r (T p) - s • E_r m₁) = p.2 := by
      rw [hET p, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    rw [surrogateReducedRN_eq_prod dt hP d g_r (E_r m₁) (E_r (T p))]
    dsimp only
    rw [hmHat, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
  have hxi_meas : Measurable h_xi :=
    Finset.measurable_prod _ fun j _ ↦ by dsimp only [w]; fun_prop
  have hxi_fin : ∀ ξ, h_xi ξ ≠ ⊤ := fun ξ ↦
    ENNReal.prod_ne_top fun j _ ↦ ENNReal.ofReal_ne_top
  let U : R_r ≃ₗᵢ[ℝ] R_r := linearIsometryEquivOfOrthogonal P_r hP
  let φ : (Fin r → ℝ) → R_r := fun z ↦ U (WithLp.toLp 2 z)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin r → ℝ) → R_r) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable
  have hφ_meas : Measurable φ := U.continuous.measurable.comp htoLp_meas
  have hstd_eq : ProbabilityTheory.stdGaussian R_r =
      (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.gaussianReal 0 1).map φ := by
    rw [← ProbabilityTheory.stdGaussian_map U, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map U.continuous.measurable htoLp_meas]
    rfl
  let aff : (j : Fin r) → ℝ → ℝ :=
    fun j y ↦ (√dt / 2) * (d j + 1)⁻¹ * b j + (√(d j + 1))⁻¹ * y
  have haff_meas : ∀ j, Measurable (aff j) := fun j ↦ by dsimp only [aff]; fun_prop
  have haff_vec_meas : Measurable
      (fun ξ : R_r ↦ P_r (WithLp.toLp 2 (fun j ↦ aff j (ξ.ofLp j)))) :=
    P_r.continuous.measurable.comp <| htoLp_meas.comp <|
      measurable_pi_iff.mpr fun j ↦
        (haff_meas j).comp (EuclideanSpace.proj j).continuous.measurable
  have hstd_tilt : (ProbabilityTheory.stdGaussian R_r).withDensity h_xi =
      (ProbabilityTheory.stdGaussian R_r).map
        (fun ξ : R_r ↦ P_r (WithLp.toLp 2 (fun j ↦ aff j (ξ.ofLp j)))) := by
    have hcomp_w : h_xi ∘ φ = fun z : Fin r → ℝ ↦ ∏ j : Fin r, w j (z j) := funext fun z ↦ by
      simp only [Function.comp_apply, h_xi, φ, U, linearIsometryEquivOfOrthogonal_apply,
        ← ContinuousLinearMap.comp_apply (P_r†) P_r, hP, one_apply_eq_self]
    have hpi_map :
        Measure.pi (fun j : Fin r ↦ (ProbabilityTheory.gaussianReal 0 1).withDensity (w j)) =
          (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.gaussianReal 0 1).map
            (fun y j ↦ aff j (y j)) := by
      have hcoord : (fun j : Fin r ↦ (ProbabilityTheory.gaussianReal 0 1).withDensity (w j)) =
          fun j ↦ (ProbabilityTheory.gaussianReal 0 1).map (aff j) := funext fun j ↦
        gaussianReal_zero_one_withDensity_tilt hdt (hd j) (b j)
      rw [hcoord, Measure.pi_map_pi (fun j ↦ (haff_meas j).aemeasurable)]
    have haff_pi_meas : Measurable (fun y : Fin r → ℝ ↦ fun j ↦ aff j (y j)) :=
      measurable_pi_iff.mpr fun j ↦ (haff_meas j).comp (measurable_pi_apply j)
    conv_lhs =>
      rw [hstd_eq, withDensity_map _ hφ_meas hxi_meas, hcomp_w,
        pi_withDensity_fin (w := w) _ (fun j ↦ by dsimp only [w]; fun_prop)
          (fun j _ ↦ ENNReal.ofReal_ne_top),
        hpi_map, Measure.map_map hφ_meas haff_pi_meas]
    conv_rhs =>
      rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
        Measure.map_map haff_vec_meas htoLp_meas]
    congr 1; funext y
    simp only [Function.comp_apply, φ, U, linearIsometryEquivOfOrthogonal_apply]
  rw [hpcn_eq, withDensity_map _ hT_meas hg_meas, hgT,
    prod_withDensity_snd _ _ hxi_meas hxi_fin, hstd_tilt]
  have hprod_map :
      (priorMeasure C_pr).prod
          ((ProbabilityTheory.stdGaussian R_r).map
            (fun ξ : R_r ↦ P_r (WithLp.toLp 2 (fun j ↦ aff j (ξ.ofLp j))))) =
        ((priorMeasure C_pr).prod (ProbabilityTheory.stdGaussian R_r)).map
          (Prod.map id (fun ξ : R_r ↦ P_r (WithLp.toLp 2 (fun j ↦ aff j (ξ.ofLp j))))) := by
    conv_lhs => rw [← Measure.map_id (μ := priorMeasure C_pr)]
    exact Measure.map_prod_map _ _ measurable_id haff_vec_meas
  rw [hprod_map, Measure.map_map hT_meas (measurable_id.prodMap haff_vec_meas),
    ← surrogate_mmala_proposal_splitting hPos htc hψ hExt hP hd g_r hdt m₁]
  congr 1; funext p
  simp only [Function.comp_apply, T]
  dsimp only [Prod.map, id]
  have hm_split : s • m₁ = Q (s • m₁) + Ψ (s • E_r m₁) := by
    have hdecomp : reducedProj C_pr ψ E_r m₁ + Q m₁ = m₁ := by
      rw [← add_apply, reducedProj_add_complProj, one_apply_eq_self]
    rw [map_smul Q, map_smul Ψ, ← smul_add, add_comm, ← reducedProj_apply, hdecomp]
  have hred_eq : s • E_r m₁ + c • P_r (WithLp.toLp 2 (fun j ↦ aff j (p.2.ofLp j))) =
      surrogateReducedProposalMap P_r d g_r s (E_r m₁) p.2 := by
    have hEm : E_r m₁ = P_r ((P_r†) (E_r m₁)) := by
      rw [← ContinuousLinearMap.comp_apply P_r (P_r†), orthogonal_comp_adjoint hP,
        one_apply_eq_self]
    rw [surrogateReducedProposalMap_apply, ← map_sub P_r, ← map_add P_r]
    conv_lhs => rw [hEm]
    rw [← map_smul P_r, ← map_smul P_r, ← map_add P_r]
    congr 1; ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, diagOp_apply_coord, aff]
    have hpos : 0 < d j + 1 := by linarith [hd j]
    have h1s_nn : 0 ≤ 1 - s ^ 2 := by
      have hs_sq : s ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) (abs_pcnStepSize_lt_one hdt).le 2
      linarith
    have hsqrt_div : c * (√(d j + 1))⁻¹ = √((1 - s ^ 2) / (d j + 1)) := by
      rw [Real.sqrt_div h1s_nn, div_eq_mul_inv]
    calc s * ((P_r†) (E_r m₁)).ofLp j +
            c * ((√dt / 2) * (d j + 1)⁻¹ * b j + (√(d j + 1))⁻¹ * p.2.ofLp j)
        = s * ((P_r†) (E_r m₁)).ofLp j + (c * (√dt / 2)) * (d j + 1)⁻¹ * b j +
            (c * (√(d j + 1))⁻¹) * p.2.ofLp j := by ring
      _ = s * ((P_r†) (E_r m₁)).ofLp j + (1 - s) * (d j + 1)⁻¹ * b j +
            √((1 - s ^ 2) / (d j + 1)) * p.2.ofLp j := by rw [hc_mul, hsqrt_div]
      _ = (d j + s) / (d j + 1) * ((P_r†) (E_r m₁)).ofLp j -
            (1 - s) / (d j + 1) * ((P_r†) g_r).ofLp j +
            √((1 - s ^ 2) / (d j + 1)) * p.2.ofLp j := by
          dsimp only [b]; field_simp [hpos.ne']; ring
  calc s • m₁ + c • (Q p.1 + Ψ (P_r (WithLp.toLp 2 (fun j ↦ aff j (p.2.ofLp j)))))
      = Q (s • m₁) + Ψ (s • E_r m₁) +
          (c • Q p.1 + c • Ψ (P_r (WithLp.toLp 2 (fun j ↦ aff j (p.2.ofLp j))))) := by
          conv_lhs => rw [hm_split, smul_add]
    _ = (Q (s • m₁) + c • Q p.1) +
          (Ψ (s • E_r m₁) + c • Ψ (P_r (WithLp.toLp 2 (fun j ↦ aff j (p.2.ofLp j))))) := by abel
    _ = Q (s • m₁ + c • p.1) + Ψ (surrogateReducedProposalMap P_r d g_r s (E_r m₁) p.2) := by
          rw [← map_smul Q, ← map_add Q, ← map_smul Ψ, ← map_add Ψ, hred_eq]

private lemma measurable_uncurry_surrogateReducedRN (dt : ℝ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) :
    Measurable (fun p : R_r × R_r ↦
      surrogateReducedRN dt (P_r p.1) (d p.1) (g_r p.1) p.1 p.2) := by
  have hinner {a b : R_r × R_r → R_r} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : R_r × R_r ↦ ⟪a q, b q⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).measurable.comp (ha.prodMk hb)
  have hP_eval {a b : R_r × R_r → R_r} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : R_r × R_r ↦ P_r (a q) (b q)) := by
    have hsum : (fun q : R_r × R_r ↦ P_r (a q) (b q)) =
        fun q ↦ ∑ k : Fin r, (b q).ofLp k • P_r (a q) (EuclideanSpace.single k (1 : ℝ)) :=
      funext fun q ↦ by
        have hdecomp : b q = ∑ k : Fin r, (b q).ofLp k • EuclideanSpace.single k (1 : ℝ) := by
          ext j; simp [EuclideanSpace.single, Pi.single_apply]
        conv_lhs => rw [hdecomp, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hsum]
    exact Finset.measurable_sum _ fun k _ ↦
      ((EuclideanSpace.proj k).continuous.measurable.comp hb).smul
        ((hP_meas (EuclideanSpace.single k (1 : ℝ))).comp ha)
  have hPadj_eval {a b : R_r × R_r → R_r} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : R_r × R_r ↦ ((P_r (a q))†) (b q)) := by
    have hsum : (fun q : R_r × R_r ↦ ((P_r (a q))†) (b q)) =
        fun q ↦ ∑ j : Fin r,
          ⟪P_r (a q) (EuclideanSpace.single j (1 : ℝ)), b q⟫_ℝ •
            EuclideanSpace.single j (1 : ℝ) :=
      funext fun q ↦ by
        ext k
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Eq.symm <| (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
          (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans ?_
        · simp [EuclideanSpace.single, hjk.symm]
        · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            ← ContinuousLinearMap.adjoint_inner_right (P_r (a q)),
            EuclideanSpace.inner_single_left]
          simp [EuclideanSpace.single]
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ ↦
      (hinner ((hP_meas (EuclideanSpace.single j (1 : ℝ))).comp ha) hb).smul measurable_const
  have hdiag_eval {a b : R_r × R_r → R_r} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun q : R_r × R_r ↦ diagOp (d (a q)) (b q)) := by
    have hsum : (fun q : R_r × R_r ↦ diagOp (d (a q)) (b q)) =
        fun q ↦ ∑ j : Fin r, (d (a q) j * (b q).ofLp j) • EuclideanSpace.single j (1 : ℝ) :=
      funext fun q ↦ by
        ext k
        rw [diagOp_apply_coord, WithLp.ofLp_sum, Finset.sum_apply]
        refine Eq.symm <| (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
          (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans ?_
        · simp [EuclideanSpace.single, hjk.symm]
        · simp [EuclideanSpace.single]
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ ↦
      (((hd_meas j).comp ha).mul ((EuclideanSpace.proj j).continuous.measurable.comp hb)).smul
        measurable_const
  have hmHat : Measurable (fun p : R_r × R_r ↦
      (√(1 - pcnStepSize dt ^ 2))⁻¹ • (p.2 - pcnStepSize dt • p.1)) := by fun_prop
  have hH_m1 : Measurable (fun p : R_r × R_r ↦ (P_r p.1 ∘L diagOp (d p.1) ∘L (P_r p.1)†) p.1) :=
    hP_eval measurable_fst (hdiag_eval measurable_fst (hPadj_eval measurable_fst measurable_fst))
  have hH_mHat : Measurable (fun p : R_r × R_r ↦
      (P_r p.1 ∘L diagOp (d p.1) ∘L (P_r p.1)†)
        ((√(1 - pcnStepSize dt ^ 2))⁻¹ • (p.2 - pcnStepSize dt • p.1))) :=
    hP_eval measurable_fst (hdiag_eval measurable_fst (hPadj_eval measurable_fst hmHat))
  have hPadj_m1 : Measurable (fun p : R_r × R_r ↦ ((P_r p.1)†) p.1) :=
    hPadj_eval measurable_fst measurable_fst
  have hPadj_g : Measurable (fun p : R_r × R_r ↦ ((P_r p.1)†) (g_r p.1)) :=
    hPadj_eval measurable_fst (hg_meas.comp measurable_fst)
  simp only [surrogateReducedRN_def]
  have hsum_term : Measurable (fun p : R_r × R_r ↦
      ∑ j : Fin r,
        (d p.1 j + 1)⁻¹ *
          (d p.1 j * (((P_r p.1)†) p.1).ofLp j - (((P_r p.1)†) (g_r p.1)).ofLp j) ^ 2) :=
    Finset.measurable_sum _ fun j _ ↦
      ((((hd_meas j).comp measurable_fst).add measurable_const).inv).mul
        (((((hd_meas j).comp measurable_fst).mul
            ((EuclideanSpace.proj j).continuous.measurable.comp hPadj_m1)).sub
          ((EuclideanSpace.proj j).continuous.measurable.comp hPadj_g)).pow_const 2)
  have hprod_term : Measurable (fun p : R_r × R_r ↦ ∏ j : Fin r, √(d p.1 j + 1)) :=
    Finset.measurable_prod _ fun j _ ↦
      Real.continuous_sqrt.measurable.comp
        (((hd_meas j).comp measurable_fst).add measurable_const)
  have hlin_term : Measurable (fun p : R_r × R_r ↦
      ⟪(√(1 - pcnStepSize dt ^ 2))⁻¹ • (p.2 - pcnStepSize dt • p.1),
        (P_r p.1 ∘L diagOp (d p.1) ∘L (P_r p.1)†) p.1 - g_r p.1⟫_ℝ) :=
    hinner hmHat (hH_m1.sub (hg_meas.comp measurable_fst))
  have hquad_term : Measurable (fun p : R_r × R_r ↦
      ⟪(√(1 - pcnStepSize dt ^ 2))⁻¹ • (p.2 - pcnStepSize dt • p.1),
        (P_r p.1 ∘L diagOp (d p.1) ∘L (P_r p.1)†)
          ((√(1 - pcnStepSize dt ^ 2))⁻¹ • (p.2 - pcnStepSize dt • p.1))⟫_ℝ) :=
    hinner hmHat hH_mHat
  exact (Real.measurable_exp.comp
    (((measurable_const.mul hsum_term).add (measurable_const.mul hlin_term)).sub
      (measurable_const.mul hquad_term))).mul hprod_term

/-- Joint measurability of the state-dependent reduced Radon–Nikodym derivative composed with the
ambient encoder `E_r`. -/
theorem measurable_surrogateReducedRN_comp {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [MeasurableSpace M] [BorelSpace M] (dt : ℝ)
    {P_r : R_r → R_r →L[ℝ] R_r} (hP_meas : ∀ v : R_r, Measurable (fun z : R_r ↦ P_r z v))
    {d : R_r → Fin r → ℝ} (hd_meas : ∀ j : Fin r, Measurable (fun z : R_r ↦ d z j))
    {g_r : R_r → R_r} (hg_meas : Measurable g_r) (E_r : M →L[ℝ] R_r) :
    Measurable (fun p : M × M ↦
      surrogateReducedRN dt (P_r (E_r p.1)) (d (E_r p.1)) (g_r (E_r p.1))
        (E_r p.1) (E_r p.2)) := by
  let f : R_r × R_r → ℝ :=
    fun p ↦ surrogateReducedRN dt (P_r p.1) (d p.1) (g_r p.1) p.1 p.2
  let g : M × M → R_r × R_r := fun p ↦ (E_r p.1, E_r p.2)
  have hf : Measurable f := measurable_uncurry_surrogateReducedRN dt hP_meas hd_meas hg_meas
  have hg : Measurable g :=
    (E_r.continuous.measurable.comp measurable_fst).prodMk
      (E_r.continuous.measurable.comp measurable_snd)
  change Measurable (f ∘ g)
  exact hf.comp hg

end ReducedRadonNikodym

end Papers.arxiv_2403_08220

end
