module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Chakrabarty, Rajat Subhra Hazra,
   Moumanti Podder, "Largest eigenvalue of positive mean Gaussian matrices", arXiv:2409.05858,
   https://arxiv.org/abs/2409.05858. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Setup, Covariance Summability, and Gaussian Matrix Preliminaries

This module formalizes the probabilistic and random-matrix setup for Arijit Chakrabarty,
Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean Gaussian matrices"*
(`arXiv:2409.05858v2`), under standard Lean axioms:

1. **Stationary Gaussian fields on `ℤ × ℤ` and the covariance kernel `R(i, j)`**:
   shift-invariance of finite-dimensional distributions (`IsStationaryProcess`), equivalence with
   translation-invariant mean and covariance for Gaussian processes
   (`isStationaryProcess_iff_of_isGaussianProcess`), and basic identities for the covariance kernel
   `covKernel Z P i j = cov[Z (0, 0), Z (i, j); P]`.
2. **Absolute summability and asymptotic limit parameters `α`, `σ²`**:
   equivalence between double-index summability on `ℤ × ℤ` and iterated summability of `|R(i, j)|`
   (`summable_abs_covKernel_iff_iterated`), Fubini-type `tsum` identities, and the asymptotic shift
   `asymptoticMean` (`α`) and variance `asymptoticVar` (`σ²`).
3. **Centered field, symmetric Gaussian matrices, and top eigenvalue**:
   the centered field `centeredProcess` (`X_{ij} = Z_{ij} - θ`), the all-ones vector `onesVec` and
   rank-one matrix `allOnesMatrix`, the symmetric random matrix `symmGaussianMatrix`
   (`A_N(i, j) = Z_{ij} + Z_{ji}`), its expectation `expectedMatrix` (`E(A_N) = 2θ 1_N 1_N'`) and
   centering `centeredMatrix` (`W_N = A_N - E(A_N)`), the largest eigenvalue `largestEigenvalue`
   (`λ_1(A_N)`), quadratic-form expansions, and `AEMeasurable` lemmas.
4. **Gaussian linear combinations, four-point Isserlis/Wick moments, and independent benchmark**:
   Gaussian law and variance formulas for finite linear combinations of `centeredProcess`, the
   four-point Wick expectation and product-covariance identities, and the independent-entry Wigner
   benchmark realizing all standing setup hypotheses simultaneously on a nontrivial sample space.

## Main declarations

* `Papers.«arxiv-2409.05858».IsStationaryProcess`, `Papers.«arxiv-2409.05858».covKernel`,
  `Papers.«arxiv-2409.05858».isStationaryProcess_iff_of_isGaussianProcess`:
  finite-dimensional shift stationarity on `ℤ × ℤ` and covariance kernel identities.
* `Papers.«arxiv-2409.05858».summable_abs_covKernel_iff_iterated`,
  `Papers.«arxiv-2409.05858».asymptoticMean`, `Papers.«arxiv-2409.05858».asymptoticVar`:
  summability equivalences and the limit mean and variance parameters.
* `Papers.«arxiv-2409.05858».centeredProcess`, `Papers.«arxiv-2409.05858».onesVec`,
  `Papers.«arxiv-2409.05858».allOnesMatrix`, `Papers.«arxiv-2409.05858».symmGaussianMatrix`,
  `Papers.«arxiv-2409.05858».expectedMatrix`, `Papers.«arxiv-2409.05858».centeredMatrix`,
  `Papers.«arxiv-2409.05858».largestEigenvalue`:
  matrix ensemble carriers, rank-one mean decomposition, top eigenvalue, and measurability API.
* `Papers.«arxiv-2409.05858».hasLaw_sum_mul_centeredProcess`,
  `Papers.«arxiv-2409.05858».variance_sum_mul_centeredProcess_eq`,
  `Papers.«arxiv-2409.05858».integral_four_mul_centeredProcess`,
  `Papers.«arxiv-2409.05858».cov_mul_centeredProcess_mul_centeredProcess`:
  Gaussian linear combinations and four-point Wick moment and covariance formulas.
* `Papers.«arxiv-2409.05858».iidBenchmarkLaw`,
  `Papers.«arxiv-2409.05858».exists_nontrivial_stationary_gaussian_setup`:
  classical independent-entry Wigner special case and joint non-vacuity witness.

## Source correspondence

* `main.tex`, Section 2 (lines 109–156) and Section 3 (lines 158–171, 211–224, 317–323):
  stationary Gaussian process, covariance kernel `R(i, j)`, `(2.1)`, `(2.2)`, `(2.3)`, `(3.1)`,
  `(3.5)`, limit parameters `α` and `σ²`, and four-point Wick formula.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory Matrix Matrix.Norms.L2Operator
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_05858

/-! ### 1. Stationarity on `ℤ × ℤ` and the covariance kernel `R(i, j)` -/

section Stationarity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued random field `Z` indexed by `ℤ × ℤ` is stationary under `P` if all of its
finite-dimensional marginal distributions are invariant under lattice translations `p ↦ p + h`. -/
def IsStationaryProcess (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (I : Finset (ℤ × ℤ)) (h : ℤ × ℤ),
    P.map (fun ω (p : I) ↦ Z (p.1 + h) ω) = P.map (fun ω (p : I) ↦ Z p.1 ω)

/-- Definitional unfolding of `IsStationaryProcess`. -/
theorem isStationaryProcess_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsStationaryProcess Z P ↔
      ∀ (I : Finset (ℤ × ℤ)) (h : ℤ × ℤ),
        P.map (fun ω (p : I) ↦ Z (p.1 + h) ω) = P.map (fun ω (p : I) ↦ Z p.1 ω) := by rfl

/-- For a Gaussian process `Z` on `ℤ × ℤ`, shift stationarity of finite-dimensional distributions
is equivalent to constancy of the mean `E[Z_p] = E[Z_0]` and translation invariance of the
covariance `Cov(Z_p, Z_q) = Cov(Z_0, Z_{q - p})`. -/
theorem isStationaryProcess_iff_of_isGaussianProcess {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hZ : IsGaussianProcess Z P) :
    IsStationaryProcess Z P ↔
      (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = ∫ ω, Z 0 ω ∂P) ∧
        (∀ p q : ℤ × ℤ, cov[Z p, Z q; P] = cov[Z 0, Z (q - p); P]) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  constructor
  · intro hstat
    refine ⟨fun p ↦ ?_, fun p q ↦ ?_⟩
    · let I : Finset (ℤ × ℤ) := {0}
      let i₀ : I := ⟨0, by simp [I]⟩
      have ha₁ : AEMeasurable (fun ω (u : I) ↦ Z (u.1 + p) ω) P :=
        ((hZ.comp_right (· + p)).hasGaussianLaw I).aemeasurable
      have ha₀ : AEMeasurable (fun ω (u : I) ↦ Z u.1 ω) P :=
        (hZ.hasGaussianLaw I).aemeasurable
      have hint := congrArg (fun μ : Measure (I → ℝ) ↦ ∫ x, x i₀ ∂μ) (hstat I p)
      rw [integral_map ha₁ (measurable_pi_apply i₀).aestronglyMeasurable,
        integral_map ha₀ (measurable_pi_apply i₀).aestronglyMeasurable] at hint
      simpa [i₀] using hint
    · let I : Finset (ℤ × ℤ) := {0, q - p}
      let i₀ : I := ⟨0, by simp [I]⟩
      let iq : I := ⟨q - p, by simp [I]⟩
      have ha₁ : AEMeasurable (fun ω (u : I) ↦ Z (u.1 + p) ω) P :=
        ((hZ.comp_right (· + p)).hasGaussianLaw I).aemeasurable
      have ha₀ : AEMeasurable (fun ω (u : I) ↦ Z u.1 ω) P :=
        (hZ.hasGaussianLaw I).aemeasurable
      have hcov := congrArg
        (fun μ : Measure (I → ℝ) ↦ cov[fun x : I → ℝ ↦ x i₀, fun x : I → ℝ ↦ x iq; μ])
        (hstat I p)
      rw [covariance_map (measurable_pi_apply i₀).aestronglyMeasurable
          (measurable_pi_apply iq).aestronglyMeasurable ha₁,
        covariance_map (measurable_pi_apply i₀).aestronglyMeasurable
          (measurable_pi_apply iq).aestronglyMeasurable ha₀] at hcov
      simpa [Function.comp_def, i₀, iq, sub_add_cancel] using hcov
  · rintro ⟨hmean, hcov⟩ I h
    let f₁ : Ω → I → ℝ := fun ω (p : I) ↦ Z (p.1 + h) ω
    let f₀ : Ω → I → ℝ := fun ω (p : I) ↦ Z p.1 ω
    have hg₁ : HasGaussianLaw f₁ P := (hZ.comp_right (· + h)).hasGaussianLaw I
    have hg₀ : HasGaussianLaw f₀ P := hZ.hasGaussianLaw I
    apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
    have heLp_meas : Measurable ⇑eLp := eLp.continuous.measurable
    rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
    change (P.map f₁).map ⇑eLp = (P.map f₀).map ⇑eLp
    rw [heLp_meas.aemeasurable.map_map_of_aemeasurable hg₁.aemeasurable,
      heLp_meas.aemeasurable.map_map_of_aemeasurable hg₀.aemeasurable]
    have hgl₁ : HasGaussianLaw (⇑eLp ∘ f₁) P := hg₁.map_equiv eLp
    have hgl₀ : HasGaussianLaw (⇑eLp ∘ f₀) P := hg₀.map_equiv eLp
    have : IsGaussian (P.map (⇑eLp ∘ f₁)) := hgl₁.isGaussian_map
    have : IsGaussian (P.map (⇑eLp ∘ f₀)) := hgl₀.isGaussian_map
    apply IsGaussian.ext
    · ext i
      have hproj₁ := (EuclideanSpace.proj i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P.map (⇑eLp ∘ f₁)))
      have hproj₀ := (EuclideanSpace.proj i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P.map (⇑eLp ∘ f₀)))
      simp only [id_eq] at hproj₁ hproj₀ ⊢
      change EuclideanSpace.proj i (∫ x, x ∂P.map (⇑eLp ∘ f₁)) =
        EuclideanSpace.proj i (∫ x, x ∂P.map (⇑eLp ∘ f₀))
      rw [← hproj₁, ← hproj₀,
        integral_map hgl₁.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable,
        integral_map hgl₀.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
      simp only [Function.comp_apply, EuclideanSpace.coe_proj, eLp,
        PiLp.continuousLinearEquiv_symm_apply, f₁, f₀]
      rw [hmean (i.1 + h), hmean i.1]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hgl₁.aemeasurable,
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hgl₀.aemeasurable]
      have hproj₁ (k : I) :
          (fun u : EuclideanSpace ℝ I ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis k, u⟫) ∘
            (⇑eLp ∘ f₁) = Z (k.1 + h) := by ext ω; simp [eLp, f₁, PiLp.inner_apply]
      have hproj₀ (k : I) :
          (fun u : EuclideanSpace ℝ I ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis k, u⟫) ∘
            (⇑eLp ∘ f₀) = Z k.1 := by ext ω; simp [eLp, f₀, PiLp.inner_apply]
      rw [hproj₁ i, hproj₁ j, hproj₀ i, hproj₀ j, hcov (i.1 + h) (j.1 + h), hcov i.1 j.1,
        add_sub_add_right_eq_sub]

/-- The covariance kernel `R(i, j) = Cov(Z_{0, 0}, Z_{i, j})` of a random field `Z` on `ℤ × ℤ`. -/
noncomputable def covKernel (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (i j : ℤ) : ℝ :=
  cov[Z (0, 0), Z (i, j); P]

/-- Definitional unfolding of `covKernel`. -/
theorem covKernel_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (i j : ℤ) :
    covKernel Z P i j = cov[Z (0, 0), Z (i, j); P] := by rfl

variable {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- For a stationary Gaussian process `Z`, every site has expectation `θ` if and only if the origin
`(0, 0)` has expectation `θ`. -/
theorem integral_eq_of_isStationaryProcess {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) :
    (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ↔ ∫ ω, Z (0, 0) ω ∂P = θ := by
  have hm := ((isStationaryProcess_iff_of_isGaussianProcess hZ).mp hstat).1
  exact ⟨fun h ↦ h (0, 0), fun h0 p ↦ (hm p).trans h0⟩

/-- For a stationary Gaussian process `Z`, `Cov(Z_p, Z_q) = R(q_1 - p_1, q_2 - p_2)`. -/
theorem cov_eq_covKernel_sub_right (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (p q : ℤ × ℤ) : cov[Z p, Z q; P] = covKernel Z P (q.1 - p.1) (q.2 - p.2) :=
  ((isStationaryProcess_iff_of_isGaussianProcess hZ).mp hstat).2 p q

/-- For a stationary Gaussian process `Z`, `Cov(Z_p, Z_q) = R(p_1 - q_1, p_2 - q_2)`. -/
theorem cov_eq_covKernel_sub (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (p q : ℤ × ℤ) : cov[Z p, Z q; P] = covKernel Z P (p.1 - q.1) (p.2 - q.2) := by
  rw [covariance_comm, cov_eq_covKernel_sub_right hZ hstat]

/-- Reflection symmetry `R(-i, -j) = R(i, j)` of the covariance kernel of a stationary Gaussian
process on `ℤ × ℤ`. -/
theorem covKernel_neg (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (i j : ℤ) :
    covKernel Z P (-i) (-j) = covKernel Z P i j := by
  simpa [covKernel_def] using (cov_eq_covKernel_sub hZ hstat (0, 0) (i, j)).symm

/-- At `(0, 0)`, the covariance kernel of a Gaussian process equals the variance `Var(Z_{0, 0})`. -/
theorem covKernel_zero_zero (hZ : IsGaussianProcess Z P) :
    covKernel Z P 0 0 = Var[Z (0, 0); P] := covariance_self (hZ.aemeasurable (0, 0))

/-- The origin value `R(0, 0)` of `covKernel` is always nonnegative. -/
theorem covKernel_zero_zero_nonneg : 0 ≤ covKernel Z P 0 0 :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

end Stationarity

/-! ### 2. Summability API and asymptotic parameters `α`, `σ²` -/

section SummabilityAndParameters

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- Absolute summability of the covariance kernel on `ℤ × ℤ` is equivalent to summability of every
row `j ↦ |R(i, j)|` together with summability of the row sums `i ↦ ∑' j, |R(i, j)|`. -/
theorem summable_abs_covKernel_iff_iterated :
    Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ↔
      (∀ i : ℤ, Summable (fun j : ℤ ↦ |covKernel Z P i j|)) ∧
        Summable (fun i : ℤ ↦ ∑' j : ℤ, |covKernel Z P i j|) :=
  summable_prod_of_nonneg fun _ ↦ abs_nonneg _

/-- If `|R|` is summable on `ℤ × ℤ`, then `R` itself is summable on `ℤ × ℤ`. -/
theorem summable_covKernel_prod (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Summable (fun p : ℤ × ℤ ↦ covKernel Z P p.1 p.2) := hsum.of_abs

/-- Under absolute summability on `ℤ × ℤ`, each row `j ↦ |R(i, j)|` is summable. -/
theorem summable_abs_covKernel_snd (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (i : ℤ) : Summable (fun j : ℤ ↦ |covKernel Z P i j|) := hsum.prod_factor i

/-- Under absolute summability on `ℤ × ℤ`, each row `j ↦ R(i, j)` is summable. -/
theorem summable_covKernel_snd (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (i : ℤ) : Summable (fun j : ℤ ↦ covKernel Z P i j) :=
  (summable_abs_covKernel_snd hsum i).of_abs

/-- Under absolute summability on `ℤ × ℤ`, each column `i ↦ |R(i, j)|` is summable. -/
theorem summable_abs_covKernel_fst (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (j : ℤ) : Summable (fun i : ℤ ↦ |covKernel Z P i j|) := hsum.prod_symm.prod_factor j

/-- Under absolute summability on `ℤ × ℤ`, each column `i ↦ R(i, j)` is summable. -/
theorem summable_covKernel_fst (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (j : ℤ) : Summable (fun i : ℤ ↦ covKernel Z P i j) :=
  (summable_abs_covKernel_fst hsum j).of_abs

/-- Under absolute summability on `ℤ × ℤ`, the iterated row-sum series `i ↦ ∑' j, |R(i, j)|` is
summable. -/
theorem summable_tsum_abs_covKernel (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Summable (fun i : ℤ ↦ ∑' j : ℤ, |covKernel Z P i j|) := hsum.prod

/-- Under absolute summability on `ℤ × ℤ`, the iterated row-sum series `i ↦ ∑' j, R(i, j)` is
summable. -/
theorem summable_tsum_covKernel (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Summable (fun i : ℤ ↦ ∑' j : ℤ, covKernel Z P i j) := (summable_covKernel_prod hsum).prod

/-- Fubini identity equating the iterated sum `∑' i, ∑' j, R(i, j)` to the double sum over
`ℤ × ℤ`. -/
theorem tsum_covKernel_eq_tsum_prod (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = ∑' p : ℤ × ℤ, covKernel Z P p.1 p.2 :=
  (summable_covKernel_prod hsum).tsum_prod.symm

/-- Fubini identity equating the iterated sum `∑' i, ∑' j, |R(i, j)|` to the double sum over
`ℤ × ℤ`. -/
theorem tsum_abs_covKernel_eq_tsum_prod
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    (∑' i : ℤ, ∑' j : ℤ, |covKernel Z P i j|) = ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2| :=
  hsum.tsum_prod.symm

/-- Under absolute summability on `ℤ × ℤ`, the combined axis slice `i ↦ R(i, 0) + R(0, i)` is
summable. -/
theorem summable_covKernel_row_add_col
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Summable (fun i : ℤ ↦ covKernel Z P i 0 + covKernel Z P 0 i) :=
  (summable_covKernel_fst hsum 0).add (summable_covKernel_snd hsum 0)

/-- The asymptotic mean parameter `α = (2θ)⁻¹ ∑_{i ∈ ℤ} (R(i, 0) + R(0, i))` governing the
deterministic shift of `λ_1(A_N) - 2Nθ`. -/
noncomputable def asymptoticMean (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) : ℝ :=
  (2 * θ)⁻¹ * ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i)

/-- Definitional unfolding of `asymptoticMean`. -/
theorem asymptoticMean_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (θ : ℝ) :
    asymptoticMean Z P θ = (2 * θ)⁻¹ * ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i) := by rfl

/-- For `θ ≠ 0`, `2 * α * θ` recovers the axis-slice covariance sum
`∑' i : ℤ, (R(i, 0) + R(0, i))`. -/
theorem two_mul_asymptoticMean_mul_eq (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) {θ : ℝ} (hθ : θ ≠ 0) :
    2 * asymptoticMean Z P θ * θ = ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i) := by
  have h2θ : 2 * θ ≠ 0 := mul_ne_zero two_ne_zero hθ
  rw [asymptoticMean_def]
  calc
    2 * ((2 * θ)⁻¹ * ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i)) * θ =
        ((2 * θ) * (2 * θ)⁻¹) * ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i) := by ring
    _ = ∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i) := by rw [mul_inv_cancel₀ h2θ, one_mul]

/-- The asymptotic variance parameter `σ² = 4 ∑_{i ∈ ℤ} ∑_{j ∈ ℤ} R(i, j)` of `λ_1(A_N) - 2Nθ`. -/
noncomputable def asymptoticVar (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) : ℝ :=
  4 * ∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j

/-- Definitional unfolding of `asymptoticVar`. -/
theorem asymptoticVar_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    asymptoticVar Z P = 4 * ∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j := by rfl

/-- Under absolute summability on `ℤ × ℤ`, `asymptoticVar` equals four times the double sum of `R`
over `ℤ × ℤ`. -/
theorem asymptoticVar_eq_four_mul_tsum_prod
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    asymptoticVar Z P = 4 * ∑' p : ℤ × ℤ, covKernel Z P p.1 p.2 := by
  rw [asymptoticVar_def, tsum_covKernel_eq_tsum_prod hsum]

end SummabilityAndParameters

/-! ### 3. Centered process, symmetric Gaussian matrices, and top eigenvalue -/

section SamplewiseMatrices

/-- The centered random field `X_{ij} = Z_{ij} - θ` on `ℤ × ℤ`. -/
def centeredProcess {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ := Z p ω - θ

/-- Definitional unfolding of `centeredProcess`. -/
theorem centeredProcess_def {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) :
    centeredProcess Z θ = fun p ω ↦ Z p ω - θ := by rfl

/-- Pointwise evaluation of `centeredProcess`. -/
@[simp, grind =]
theorem centeredProcess_apply {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) (p : ℤ × ℤ) (ω : Ω) :
    centeredProcess Z θ p ω = Z p ω - θ := by rfl

/-- The all-ones vector `1_N ∈ ℝ^N`. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (N : ℕ) : onesVec N = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by rfl

/-- The Euclidean dot product `1_N ⬝ᵥ 1_N` equals `N`. -/
@[simp]
theorem onesVec_dotProduct_onesVec (N : ℕ) : onesVec N ⬝ᵥ onesVec N = (N : ℝ) := by
  simp [dotProduct]

/-- The `N × N` all-ones matrix `1_N 1_N'`. -/
def allOnesMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (N : ℕ) : allOnesMatrix N = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply (N : ℕ) (i j : Fin N) : allOnesMatrix N i j = 1 := by rfl

/-- The all-ones matrix is symmetric. -/
theorem isSymm_allOnesMatrix (N : ℕ) : (allOnesMatrix N).IsSymm := by ext i j; simp

/-- The all-ones matrix is real Hermitian. -/
theorem isHermitian_allOnesMatrix (N : ℕ) : (allOnesMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_allOnesMatrix N

/-- Action of `allOnesMatrix N` on an arbitrary vector `v : Fin N → ℝ`:
`(1_N 1_N') v = (1_N ⬝ᵥ v) • 1_N`. -/
theorem allOnesMatrix_mulVec (N : ℕ) (v : Fin N → ℝ) :
    allOnesMatrix N *ᵥ v = (onesVec N ⬝ᵥ v) • onesVec N := by ext i; simp [mulVec, dotProduct]

/-- `onesVec N` is an eigenvector of `allOnesMatrix N` with eigenvalue `N`. -/
theorem allOnesMatrix_mulVec_onesVec (N : ℕ) :
    allOnesMatrix N *ᵥ onesVec N = (N : ℝ) • onesVec N := by
  rw [allOnesMatrix_mulVec, onesVec_dotProduct_onesVec]

/-- Rank-one outer-product representation `allOnesMatrix N = vecMulVec (onesVec N) (onesVec N)`. -/
theorem allOnesMatrix_eq_vecMulVec_onesVec (N : ℕ) :
    allOnesMatrix N = vecMulVec (onesVec N) (onesVec N) := by ext i j; simp [vecMulVec_apply]

/-- The `N × N` symmetric random matrix `A_N(i, j) = Z_{i, j} + Z_{j, i}` (`1 ≤ i, j ≤ N`, indexed
by `0 ≤ i, j < N` via `(i : ℤ) + 1`). -/
def symmGaussianMatrix {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Z ((i : ℤ) + 1, (j : ℤ) + 1) ω + Z ((j : ℤ) + 1, (i : ℤ) + 1) ω

/-- Definitional unfolding of `symmGaussianMatrix`. -/
theorem symmGaussianMatrix_def {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    symmGaussianMatrix Z N ω = Matrix.of fun (i j : Fin N) ↦
      Z ((i : ℤ) + 1, (j : ℤ) + 1) ω + Z ((j : ℤ) + 1, (i : ℤ) + 1) ω := by rfl

/-- Entrywise evaluation of `symmGaussianMatrix`. -/
@[simp, grind =]
theorem symmGaussianMatrix_apply {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) (i j : Fin N) :
    symmGaussianMatrix Z N ω i j =
      Z ((i : ℤ) + 1, (j : ℤ) + 1) ω + Z ((j : ℤ) + 1, (i : ℤ) + 1) ω := by rfl

/-- Each realization of `symmGaussianMatrix` is symmetric. -/
theorem isSymm_symmGaussianMatrix {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (symmGaussianMatrix Z N ω).IsSymm := by ext i j; simp [add_comm]

/-- Each realization of `symmGaussianMatrix` is real Hermitian. -/
theorem isHermitian_symmGaussianMatrix {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    (symmGaussianMatrix Z N ω).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_symmGaussianMatrix Z N ω

/-- The largest eigenvalue `λ_1(A_N)` of `symmGaussianMatrix Z N ω`, defined via the `0`-th
zero-padded decreasing eigenvalue `Matrix.IsHermitian.nthEigenvalue`. -/
noncomputable def largestEigenvalue {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (isHermitian_symmGaussianMatrix Z N ω).nthEigenvalue 0

/-- Definitional unfolding of `largestEigenvalue`. -/
theorem largestEigenvalue_def {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    largestEigenvalue Z N ω = (isHermitian_symmGaussianMatrix Z N ω).nthEigenvalue 0 := by rfl

/-- For `0 < N`, `largestEigenvalue` coincides with `eigenvalues₀` at index `0`. -/
theorem largestEigenvalue_eq_eigenvalues₀ {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) {N : ℕ}
    (hN : 0 < N) (ω : Ω) :
    largestEigenvalue Z N ω =
      (isHermitian_symmGaussianMatrix Z N ω).eigenvalues₀ ⟨0, by simp [hN]⟩ :=
  (isHermitian_symmGaussianMatrix Z N ω).nthEigenvalue_of_lt (by simp [hN])

/-- At `N = 0`, `largestEigenvalue` takes the zero-padded value `0`. -/
@[simp]
theorem largestEigenvalue_zero {Ω : Type*} (Z : ℤ × ℤ → Ω → ℝ) (ω : Ω) :
    largestEigenvalue Z 0 ω = 0 :=
  (isHermitian_symmGaussianMatrix Z 0 ω).nthEigenvalue_of_le (by simp)

end SamplewiseMatrices

section MeasurableMatrices

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Subtracting a constant `θ` preserves the Gaussian-process property on `ℤ × ℤ`. -/
theorem isGaussianProcess_centeredProcess {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hZ : IsGaussianProcess Z P) (θ : ℝ) : IsGaussianProcess (centeredProcess Z θ) P where
  hasGaussianLaw I := by
    let g : Ω → I → ℝ := fun ω ↦ I.restrict (Z · ω)
    let shift : (I → ℝ) → (I → ℝ) := fun x ↦ x - fun _ ↦ θ
    have hg : HasGaussianLaw g P := hZ.hasGaussianLaw I
    have : IsGaussian (P.map g) := hg.isGaussian_map
    have hshift : Measurable shift := measurable_id.sub measurable_const
    have hcomp : (fun ω ↦ I.restrict (centeredProcess Z θ · ω)) = shift ∘ g := by ext ω i; rfl
    rw [hcomp]
    refine ⟨hshift.comp_aemeasurable hg.aemeasurable, ?_⟩
    rw [← hshift.aemeasurable.map_map_of_aemeasurable hg.aemeasurable]
    change IsGaussian ((P.map g).map fun x : I → ℝ ↦ x - fun _ ↦ θ)
    infer_instance

/-- Subtracting a constant `θ` preserves finite-dimensional shift stationarity for a Gaussian
process on `ℤ × ℤ`. -/
theorem isStationaryProcess_centeredProcess {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (θ : ℝ) :
    IsStationaryProcess (centeredProcess Z θ) P := by
  intro I h
  let shift : (I → ℝ) → (I → ℝ) := fun x ↦ x - fun _ ↦ θ
  have hshift : Measurable shift := measurable_id.sub measurable_const
  have ha₁ : AEMeasurable (fun ω (p : I) ↦ Z (p.1 + h) ω) P :=
    ((hZ.comp_right (· + h)).hasGaussianLaw I).aemeasurable
  have ha₀ : AEMeasurable (fun ω (p : I) ↦ Z p.1 ω) P := (hZ.hasGaussianLaw I).aemeasurable
  change P.map (shift ∘ fun ω (p : I) ↦ Z (p.1 + h) ω) = P.map (shift ∘ fun ω (p : I) ↦ Z p.1 ω)
  rw [← hshift.aemeasurable.map_map_of_aemeasurable ha₁,
    ← hshift.aemeasurable.map_map_of_aemeasurable ha₀, hstat I h]

/-- Each coordinate of `centeredProcess Z θ` has mean zero when `Z` has constant mean `θ`. -/
theorem integral_centeredProcess_eq_zero {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (p : ℤ × ℤ) :
    ∫ ω, centeredProcess Z θ p ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  simp only [centeredProcess_apply]
  rw [integral_sub (hZ.hasGaussianLaw_eval p).integrable (integrable_const θ), hmean p,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Subtracting `θ` leaves pairwise covariances unchanged. -/
theorem cov_centeredProcess_eq_cov {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hZ : IsGaussianProcess Z P) (θ : ℝ) (p q : ℤ × ℤ) :
    cov[centeredProcess Z θ p, centeredProcess Z θ q; P] = cov[Z p, Z q; P] := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  change cov[fun ω ↦ Z p ω - θ, fun ω ↦ Z q ω - θ; P] = cov[Z p, Z q; P]
  rw [covariance_sub_const_left (hZ.hasGaussianLaw_eval p).integrable,
    covariance_sub_const_right (hZ.hasGaussianLaw_eval q).integrable]

/-- For a stationary Gaussian process `Z`, the covariance of `centeredProcess` at `p, q` equals
`R(p_1 - q_1, p_2 - q_2)`. -/
theorem cov_centeredProcess_eq_covKernel_sub {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (θ : ℝ) (p q : ℤ × ℤ) :
    cov[centeredProcess Z θ p, centeredProcess Z θ q; P] =
      covKernel Z P (p.1 - q.1) (p.2 - q.2) := by
  rw [cov_centeredProcess_eq_cov hZ, cov_eq_covKernel_sub hZ hstat]

/-- The entrywise expectation matrix `E(A_N)` of `symmGaussianMatrix`. -/
noncomputable def expectedMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, symmGaussianMatrix Z N ω i j ∂P

/-- Definitional unfolding of `expectedMatrix`. -/
theorem expectedMatrix_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    expectedMatrix Z P N = Matrix.of fun i j ↦ ∫ ω, symmGaussianMatrix Z N ω i j ∂P := by rfl

/-- Entrywise evaluation of `expectedMatrix`. -/
@[simp, grind =]
theorem expectedMatrix_apply (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (i j : Fin N) :
    expectedMatrix Z P N i j = ∫ ω, symmGaussianMatrix Z N ω i j ∂P := by rfl

/-- The expectation matrix `expectedMatrix` is symmetric. -/
theorem isSymm_expectedMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    (expectedMatrix Z P N).IsSymm := by ext i j; simp [add_comm]

/-- The expectation matrix `expectedMatrix` is real Hermitian. -/
theorem isHermitian_expectedMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) :
    (expectedMatrix Z P N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_expectedMatrix Z P N

/-- The centered symmetric random matrix `W_N = A_N - E(A_N)`. -/
noncomputable def centeredMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  symmGaussianMatrix Z N ω - expectedMatrix Z P N

/-- Definitional unfolding of `centeredMatrix`. -/
theorem centeredMatrix_def (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (ω : Ω) :
    centeredMatrix Z P N ω = symmGaussianMatrix Z N ω - expectedMatrix Z P N := by rfl

/-- Entrywise evaluation of `centeredMatrix`. -/
@[simp, grind =]
theorem centeredMatrix_apply (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (ω : Ω) (i j : Fin N) :
    centeredMatrix Z P N ω i j = symmGaussianMatrix Z N ω i j - expectedMatrix Z P N i j := by rfl

/-- Each realization of `centeredMatrix` is symmetric. -/
theorem isSymm_centeredMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (ω : Ω) :
    (centeredMatrix Z P N ω).IsSymm :=
  (isSymm_symmGaussianMatrix Z N ω).sub (isSymm_expectedMatrix Z P N)

/-- Each realization of `centeredMatrix` is real Hermitian. -/
theorem isHermitian_centeredMatrix (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (N : ℕ) (ω : Ω) :
    (centeredMatrix Z P N ω).IsHermitian :=
  (isHermitian_symmGaussianMatrix Z N ω).sub (isHermitian_expectedMatrix Z P N)

variable {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- When `Z` is a Gaussian process with constant mean `θ`, `E(A_N) = (2θ) 1_N 1_N'`. -/
theorem expectedMatrix_eq_smul_allOnesMatrix {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) :
    expectedMatrix Z P N = (2 * θ) • allOnesMatrix N := by
  ext i j
  simp only [expectedMatrix_apply, symmGaussianMatrix_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one]
  rw [integral_add (hZ.hasGaussianLaw_eval _).integrable (hZ.hasGaussianLaw_eval _).integrable,
    hmean, hmean]
  ring

/-- When `Z` is a Gaussian process with constant mean `θ`, the `(i, j)`-entry of `W_N` equals
`X_{i+1, j+1} + X_{j+1, i+1}`. -/
theorem centeredMatrix_apply_eq_centeredProcess_add {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) (i j : Fin N) :
    centeredMatrix Z P N ω i j =
      centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω +
        centeredProcess Z θ ((j : ℤ) + 1, (i : ℤ) + 1) ω := by
  rw [centeredMatrix_apply, expectedMatrix_eq_smul_allOnesMatrix hZ hmean]
  simp only [symmGaussianMatrix_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul,
    centeredProcess_apply]
  ring

/-- Mean-subtraction identity `A_N - (2θ) 1_N 1_N' = W_N`. -/
theorem symmGaussianMatrix_sub_smul_allOnesMatrix_eq_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    symmGaussianMatrix Z N ω - (2 * θ) • allOnesMatrix N = centeredMatrix Z P N ω := by
  rw [centeredMatrix_def, expectedMatrix_eq_smul_allOnesMatrix hZ hmean]

/-- Rank-one perturbation decomposition `A_N = (2θ) 1_N 1_N' + W_N`. -/
theorem symmGaussianMatrix_eq_smul_allOnesMatrix_add_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    symmGaussianMatrix Z N ω = (2 * θ) • allOnesMatrix N + centeredMatrix Z P N ω := by
  rw [← symmGaussianMatrix_sub_smul_allOnesMatrix_eq_centeredMatrix hZ hmean, add_sub_cancel]

/-- Quadratic-form identity `x' W_N x = 2 ∑_{i, j} x_i x_j X_{i+1, j+1}` for any `x : Fin N → ℝ`. -/
theorem quadForm_centeredMatrix_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : Fin N → ℝ) (ω : Ω) :
    x ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x) =
      2 * ∑ i : Fin N, ∑ j : Fin N,
        x i * x j * centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω := by
  simp only [dotProduct, mulVec, centeredMatrix_apply_eq_centeredProcess_add hZ hmean,
    Finset.mul_sum]
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N,
        x i * (centeredProcess Z θ ((j : ℤ) + 1, (i : ℤ) + 1) ω * x j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        x i * (centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Specializing `quadForm_centeredMatrix_eq` to `onesVec N`:
`1_N' W_N 1_N = 2 ∑_{i, j} X_{i+1, j+1}`. -/
theorem onesVec_centeredMatrix_onesVec_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N) =
      2 * ∑ i : Fin N, ∑ j : Fin N, centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω := by
  simp [quadForm_centeredMatrix_eq hZ hmean]

/-- For a Gaussian process `Z`, `symmGaussianMatrix Z N` is `P`-almost-everywhere measurable. -/
theorem aemeasurable_symmGaussianMatrix (hZ : IsGaussianProcess Z P) (N : ℕ) :
    AEMeasurable (symmGaussianMatrix Z N) P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
    (hZ.aemeasurable ((i : ℤ) + 1, (j : ℤ) + 1)).add (hZ.aemeasurable ((j : ℤ) + 1, (i : ℤ) + 1))

/-- For a Gaussian process `Z`, `centeredMatrix Z P N` is `P`-almost-everywhere measurable. -/
theorem aemeasurable_centeredMatrix (hZ : IsGaussianProcess Z P) (N : ℕ) :
    AEMeasurable (centeredMatrix Z P N) P :=
  (aemeasurable_symmGaussianMatrix hZ N).sub_const (expectedMatrix Z P N)

/-- For a Gaussian process `Z`, `largestEigenvalue Z N` is `P`-almost-everywhere measurable. -/
theorem aemeasurable_largestEigenvalue (hZ : IsGaussianProcess Z P) (N : ℕ) :
    AEMeasurable (largestEigenvalue Z N) P := by
  refine (Matrix.aestronglyMeasurable_nthEigenvalue
    (fun ω ↦ isHermitian_symmGaussianMatrix Z N ω) (fun i j ↦ ?_) 0).aemeasurable
  exact ((hZ.aemeasurable ((i : ℤ) + 1, (j : ℤ) + 1)).add
    (hZ.aemeasurable ((j : ℤ) + 1, (i : ℤ) + 1))).aestronglyMeasurable

/-- For a Gaussian process `Z`, the Euclidean `L²` operator norm `ω ↦ ‖W_N(ω)‖` is
`P`-almost-everywhere measurable. -/
theorem aemeasurable_opNorm_centeredMatrix (hZ : IsGaussianProcess Z P) (N : ℕ) :
    AEMeasurable (fun ω ↦ ‖centeredMatrix Z P N ω‖) P :=
  continuous_norm.measurable.comp_aemeasurable (aemeasurable_centeredMatrix hZ N)

/-- For a Gaussian process `Z` and any deterministic vector `x : Fin N → ℝ`, the quadratic form
`ω ↦ x ⬝ᵥ (W_N(ω) *ᵥ x)` is `P`-almost-everywhere measurable. -/
theorem aemeasurable_quadForm_centeredMatrix (hZ : IsGaussianProcess Z P) (N : ℕ)
    (x : Fin N → ℝ) : AEMeasurable (fun ω ↦ x ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x)) P := by
  have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by fun_prop
  exact hcont.measurable.comp_aemeasurable (aemeasurable_centeredMatrix hZ N)

/-- For a Gaussian process `Z` and every power `k : ℕ`, `ω ↦ 1_N' W_N(ω)^k 1_N` is
`P`-almost-everywhere measurable. -/
theorem aemeasurable_onesVec_centeredMatrix_pow (hZ : IsGaussianProcess Z P) (N k : ℕ) :
    AEMeasurable (fun ω ↦ onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ k) *ᵥ onesVec N)) P := by
  have hcont :
      Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ onesVec N ⬝ᵥ ((M ^ k) *ᵥ onesVec N)) := by
    fun_prop
  exact hcont.measurable.comp_aemeasurable (aemeasurable_centeredMatrix hZ N)

end MeasurableMatrices

/-! ### 4. Gaussian linear combinations and 4-point Wick/Isserlis formulas -/

section GaussianMomentsAndWick

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- Every finite real linear combination of `centeredProcess Z θ` has a Gaussian law. -/
theorem hasGaussianLaw_sum_mul_centeredProcess (hZ : IsGaussianProcess Z P) (θ : ℝ)
    (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ p ∈ I, c p * centeredProcess Z θ p ω) P :=
  ((isGaussianProcess_centeredProcess hZ θ).smul c).hasGaussianLaw_fun_sum

/-- When `Z` has constant mean `θ`, every finite linear combination of `centeredProcess Z θ` has
expectation zero. -/
theorem integral_sum_mul_centeredProcess_eq_zero {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ) :
    (∫ ω, (∑ p ∈ I, c p * centeredProcess Z θ p ω) ∂P) = 0 := by
  have hX := isGaussianProcess_centeredProcess hZ θ
  rw [integral_finsetSum I fun p _ ↦ (hX.hasGaussianLaw_eval p).integrable.const_mul (c p)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_const_mul, integral_centeredProcess_eq_zero hZ hmean p, mul_zero]

/-- When `Z` is a Gaussian process with constant mean `θ`, every finite linear combination of
`centeredProcess Z θ` has law `gaussianReal 0 Var[·].toNNReal`. -/
theorem hasLaw_sum_mul_centeredProcess {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ) :
    HasLaw (fun ω ↦ ∑ p ∈ I, c p * centeredProcess Z θ p ω)
      (gaussianReal 0 (Var[fun ω ↦ ∑ p ∈ I, c p * centeredProcess Z θ p ω; P]).toNNReal) P := by
  have hg := hasGaussianLaw_sum_mul_centeredProcess hZ θ I c
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, integral_sum_mul_centeredProcess_eq_zero hZ hmean I c]

/-- Variance expansion of a finite linear combination of `centeredProcess` for a stationary
Gaussian process on `ℤ × ℤ`. -/
theorem variance_sum_mul_centeredProcess_eq (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (θ : ℝ) (I : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ) :
    Var[fun ω ↦ ∑ p ∈ I, c p * centeredProcess Z θ p ω; P] =
      ∑ p ∈ I, ∑ q ∈ I, c p * c q * covKernel Z P (p.1 - q.1) (p.2 - q.2) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hX := isGaussianProcess_centeredProcess hZ θ
  have hmem : ∀ p ∈ I, MemLp (fun ω ↦ c p * centeredProcess Z θ p ω) 2 P :=
    fun p _ ↦ (hX.hasGaussianLaw_eval p).memLp_two.const_mul (c p)
  rw [← covariance_self (hasGaussianLaw_sum_mul_centeredProcess hZ θ I c).aemeasurable,
    covariance_fun_sum_fun_sum' hmem hmem]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    cov_centeredProcess_eq_covKernel_sub hZ hstat]
  ring

private theorem integrable_pow_four_of_hasGaussianLaw [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ (X ω) ^ 4) P := by
  let m : ℝ := ∫ ω, X ω ∂P
  let s : ℝ := Real.sqrt ((Var[X; P]).toNNReal : ℝ)
  have hlin : (gaussianReal 0 1).map (fun z : ℝ ↦ s * z + m) =
      gaussianReal m (Var[X; P]).toNNReal := by
    rw [show (fun z : ℝ ↦ s * z + m) = (fun x : ℝ ↦ x + m) ∘ (fun z : ℝ ↦ s * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [s]
  have hexp' : (1 / 4 : ℝ) ∈ integrableExpSet (fun z : ℝ ↦ (1 : ℝ) * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff (1 : ℝ) (1 / 4 : ℝ)).mpr
      (by norm_num)
  have hexp : Integrable (fun z : ℝ ↦ Real.exp ((1 / 4 : ℝ) * z ^ 2)) (gaussianReal 0 1) :=
    hexp'.congr (Eventually.of_forall fun z ↦ by simp only [one_mul])
  have hpow4_std : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    refine (hexp.const_mul 64).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    have h1 : (1 / 4 : ℝ) * z ^ 2 / 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * z ^ 2 / 2) := by
      linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * z ^ 2 / 2)]
    have h2 : (((1 / 4 : ℝ) * z ^ 2) / 2 + 1) ^ 2 ≤
        (Real.exp ((1 / 4 : ℝ) * z ^ 2 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.exp ((1 / 4 : ℝ) * z ^ 2 / 2)) ^ 2 = Real.exp ((1 / 4 : ℝ) * z ^ 2) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) * z ^ 2)]
  have hcomp_int : Integrable (fun z : ℝ ↦ (s * z + m) ^ 4) (gaussianReal 0 1) := by
    refine ((hpow4_std.const_mul (8 * s ^ 4)).add (integrable_const (8 * m ^ 4))).mono'
      (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (s * z + m) ^ 4)]
    have hsq1 : (s * z + m) ^ 2 ≤ 2 * ((s * z) ^ 2 + m ^ 2) := by
      nlinarith [sq_nonneg (s * z - m)]
    have hsq2 : (s * z + m) ^ 4 ≤ 4 * ((s * z) ^ 2 + m ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
      linarith
    have hsq3 : ((s * z) ^ 2 + m ^ 2) ^ 2 ≤ 2 * ((s * z) ^ 4 + m ^ 4) := by
      nlinarith [sq_nonneg ((s * z) ^ 2 - m ^ 2)]
    have hmul : (s * z) ^ 4 = s ^ 4 * z ^ 4 := by ring
    change (s * z + m) ^ 4 ≤ 8 * s ^ 4 * z ^ 4 + 8 * m ^ 4
    linarith
  have hmap_int : Integrable (fun y : ℝ ↦ y ^ 4) (P.map X) := by
    rw [hX.map_eq_gaussianReal, ← hlin]
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun y : ℝ ↦ y ^ 4)).aestronglyMeasurable
      (by fun_prop : Measurable (fun z : ℝ ↦ s * z + m)).aemeasurable).mpr hcomp_int
  exact (integrable_map_measure
    (by fun_prop : Continuous (fun y : ℝ ↦ y ^ 4)).aestronglyMeasurable
    hX.aemeasurable).mp hmap_int

/-- The pointwise product of any two coordinates of `centeredProcess Z θ` belongs to `L²(P)`. -/
theorem memLp_two_mul_centeredProcess (hZ : IsGaussianProcess Z P) (θ : ℝ) (p₁ p₂ : ℤ × ℤ) :
    MemLp (fun ω ↦ centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω) 2 P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hX := isGaussianProcess_centeredProcess hZ θ
  have hint₁ := integrable_pow_four_of_hasGaussianLaw (hX.hasGaussianLaw_eval p₁)
  have hint₂ := integrable_pow_four_of_hasGaussianLaw (hX.hasGaussianLaw_eval p₂)
  have haesm : AEStronglyMeasurable
      (fun ω ↦ centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω) P :=
    ((hX.aemeasurable p₁).mul (hX.aemeasurable p₂)).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ (centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω) ^ 2) P := by
    refine (hint₁.add hint₂).mono' (haesm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    change centeredProcess Z θ p₁ ω ^ 2 * centeredProcess Z θ p₂ ω ^ 2 ≤
      centeredProcess Z θ p₁ ω ^ 4 + centeredProcess Z θ p₂ ω ^ 4
    have hnn : 0 ≤ centeredProcess Z θ p₁ ω ^ 2 * centeredProcess Z θ p₂ ω ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (centeredProcess Z θ p₁ ω ^ 2 - centeredProcess Z θ p₂ ω ^ 2)]
  exact (memLp_two_iff_integrable_sq haesm).mpr hint

/-- Two-point expectation identity `E[X_{p₁} X_{p₂}] = R(p₁.1 - p₂.1, p₁.2 - p₂.2)` for a
stationary Gaussian process `Z` with mean `θ`. -/
theorem integral_mul_centeredProcess_eq_covKernel {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (p₁ p₂ : ℤ × ℤ) :
    (∫ ω, centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω ∂P) =
      covKernel Z P (p₁.1 - p₂.1) (p₁.2 - p₂.2) := by
  rw [← cov_eq_covKernel_sub hZ hstat, covariance]
  simp only [hmean p₁, hmean p₂, centeredProcess_apply]

/-- Four-point Wick/Isserlis identity for `centeredProcess`: the fourth mixed moment equals the
sum over the three pairings of `covKernel`. -/
theorem integral_four_mul_centeredProcess {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (p₁ p₂ p₃ p₄ : ℤ × ℤ) :
    (∫ ω, centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω *
        centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω ∂P) =
      covKernel Z P (p₁.1 - p₂.1) (p₁.2 - p₂.2) *
        covKernel Z P (p₃.1 - p₄.1) (p₃.2 - p₄.2) +
      covKernel Z P (p₁.1 - p₃.1) (p₁.2 - p₃.2) *
        covKernel Z P (p₂.1 - p₄.1) (p₂.2 - p₄.2) +
      covKernel Z P (p₁.1 - p₄.1) (p₁.2 - p₄.2) *
        covKernel Z P (p₂.1 - p₃.1) (p₂.2 - p₃.2) := by
  let I : Finset (ℤ × ℤ) := {p₁, p₂, p₃, p₄}
  let g : Ω → I → ℝ := fun ω ↦ I.restrict (centeredProcess Z θ · ω)
  have hg : HasGaussianLaw g P := (isGaussianProcess_centeredProcess hZ θ).hasGaussianLaw I
  let μ : Measure (I → ℝ) := P.map g
  have : IsGaussian μ := hg.isGaussian_map
  have hμ_zero : μ[id] = 0 := by
    ext q
    have hproj := (ContinuousLinearMap.proj q : StrongDual ℝ (I → ℝ)).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := μ))
    simp only [id_eq] at hproj ⊢
    change (ContinuousLinearMap.proj q : StrongDual ℝ (I → ℝ)) (∫ x, x ∂μ) = 0
    rw [← hproj, integral_map hg.aemeasurable
      (ContinuousLinearMap.proj q : StrongDual ℝ (I → ℝ)).continuous.aestronglyMeasurable]
    exact integral_centeredProcess_eq_zero hZ hmean q.1
  let i₁ : I := ⟨p₁, by simp [I]⟩
  let i₂ : I := ⟨p₂, by simp [I]⟩
  let i₃ : I := ⟨p₃, by simp [I]⟩
  let i₄ : I := ⟨p₄, by simp [I]⟩
  let L₁ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj i₁
  let L₂ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj i₂
  let L₃ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj i₃
  let L₄ : StrongDual ℝ (I → ℝ) := ContinuousLinearMap.proj i₄
  have hwick := IsGaussian.integral_mul_mul_mul_sub_dual μ L₁ L₂ L₃ L₄
  rw [hμ_zero] at hwick
  simp only [sub_zero] at hwick
  have hcont : Continuous (fun x : I → ℝ ↦ L₁ x * L₂ x * L₃ x * L₄ x) := by fun_prop
  have hint_eq :
      (∫ x, L₁ x * L₂ x * L₃ x * L₄ x ∂μ) =
        ∫ ω, centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω *
          centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω ∂P := by
    rw [integral_map hg.aemeasurable hcont.aestronglyMeasurable]; rfl
  have hcov_dual (q₁ q₂ : I) :
      covarianceBilinDual μ (ContinuousLinearMap.proj q₁) (ContinuousLinearMap.proj q₂) =
        covKernel Z P (q₁.1.1 - q₂.1.1) (q₁.1.2 - q₂.1.2) := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covariance_map
        (ContinuousLinearMap.proj q₁ : StrongDual ℝ (I → ℝ)).continuous.aestronglyMeasurable
        (ContinuousLinearMap.proj q₂ : StrongDual ℝ (I → ℝ)).continuous.aestronglyMeasurable
        hg.aemeasurable]
    exact cov_centeredProcess_eq_covKernel_sub hZ hstat θ q₁.1 q₂.1
  rw [← hint_eq, hwick]
  simp only [L₁, L₂, L₃, L₄, hcov_dual, i₁, i₂, i₃, i₄]

/-- Covariance of two quadratic products `X_{p₁} X_{p₂}` and `X_{p₃} X_{p₄}`: the disconnected
`(p₁, p₂)(p₃, p₄)` pairing cancels, leaving the two cross-pairings. -/
theorem cov_mul_centeredProcess_mul_centeredProcess {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (p₁ p₂ p₃ p₄ : ℤ × ℤ) :
    cov[fun ω ↦ centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω,
        fun ω ↦ centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω; P] =
      covKernel Z P (p₁.1 - p₃.1) (p₁.2 - p₃.2) *
        covKernel Z P (p₂.1 - p₄.1) (p₂.2 - p₄.2) +
      covKernel Z P (p₁.1 - p₄.1) (p₁.2 - p₄.2) *
        covKernel Z P (p₂.1 - p₃.1) (p₂.2 - p₃.2) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [covariance_eq_sub (memLp_two_mul_centeredProcess hZ θ p₁ p₂)
    (memLp_two_mul_centeredProcess hZ θ p₃ p₄)]
  have hmul :
      (∫ ω, (centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω) *
          (centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω) ∂P) =
        ∫ ω, centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω *
          centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω ∂P := by
    congr 1 with ω; ring
  change (∫ ω, (centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω) *
      (centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω) ∂P) -
    (∫ ω, centeredProcess Z θ p₁ ω * centeredProcess Z θ p₂ ω ∂P) *
      (∫ ω, centeredProcess Z θ p₃ ω * centeredProcess Z θ p₄ ω ∂P) = _
  rw [hmul, integral_four_mul_centeredProcess hZ hstat hmean p₁ p₂ p₃ p₄,
    integral_mul_centeredProcess_eq_covKernel hZ hstat hmean p₁ p₂,
    integral_mul_centeredProcess_eq_covKernel hZ hstat hmean p₃ p₄]
  ring

end GaussianMomentsAndWick

/-! ### 5. Classical independent-entry Wigner benchmark and joint non-vacuity witness -/

section BenchmarkWitness

private theorem isCovarianceKernel_diagonal_sq (η : ℝ) :
    IsCovarianceKernel (fun p q : ℤ × ℤ ↦ if p = q then η ^ 2 / 2 else 0) := by
  intro I
  have heq : (Matrix.of fun i j : I ↦ if (i : ℤ × ℤ) = j then η ^ 2 / 2 else 0) =
      (η ^ 2 / 2) • (1 : Matrix I I ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact PosSemidef.one.smul (by positivity)

/-- Canonical coordinate law on `(ℤ × ℤ) → ℝ` of an independent Gaussian field with common mean
`θ` and site variance `η² / 2`, realizing the classical Wigner special case where off-diagonal
entries of `W_N` have variance `η²` and diagonal entries have variance `2η²`. -/
noncomputable def iidBenchmarkLaw (θ η : ℝ) : Measure ((ℤ × ℤ) → ℝ) :=
  gaussianProcessLaw (fun _ : ℤ × ℤ ↦ θ)
    (fun p q : ℤ × ℤ ↦ if p = q then η ^ 2 / 2 else 0) (isCovarianceKernel_diagonal_sq η)

/-- `iidBenchmarkLaw θ η` is a probability measure on `(ℤ × ℤ) → ℝ`. -/
instance instIsProbabilityMeasureIidBenchmarkLaw (θ η : ℝ) :
    IsProbabilityMeasure (iidBenchmarkLaw θ η) := by
  rw [iidBenchmarkLaw]; infer_instance

/-- Coordinate evaluation on `(ℤ × ℤ) → ℝ` is a Gaussian process under `iidBenchmarkLaw θ η`. -/
theorem isGaussianProcess_eval_iidBenchmarkLaw (θ η : ℝ) :
    IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (iidBenchmarkLaw θ η) :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Coordinate evaluation has constant mean `θ` under `iidBenchmarkLaw θ η`. -/
theorem integral_eval_iidBenchmarkLaw (θ η : ℝ) (p : ℤ × ℤ) :
    (∫ ω, ω p ∂iidBenchmarkLaw θ η) = θ :=
  integral_eval_gaussianProcessLaw _ _ _ p

/-- Coordinate evaluation is shift-stationary under `iidBenchmarkLaw θ η`. -/
theorem isStationaryProcess_eval_iidBenchmarkLaw (θ η : ℝ) :
    IsStationaryProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (iidBenchmarkLaw θ η) := by
  rw [isStationaryProcess_iff_of_isGaussianProcess (isGaussianProcess_eval_iidBenchmarkLaw θ η)]
  refine ⟨fun p ↦ by simp [integral_eval_iidBenchmarkLaw], fun p q ↦ ?_⟩
  simp only [iidBenchmarkLaw, covariance_eval_gaussianProcessLaw]
  have hpq : (p = q) ↔ ((0 : ℤ × ℤ) = q - p) := by
    rw [eq_comm (a := (0 : ℤ × ℤ)), sub_eq_zero, eq_comm]
  simp [hpq]

/-- Covariance kernel of the independent benchmark: `R(0, 0) = η² / 2` and `R(i, j) = 0` away
from the origin. -/
theorem covKernel_eval_iidBenchmarkLaw (θ η : ℝ) (i j : ℤ) :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (iidBenchmarkLaw θ η) i j =
      if i = 0 ∧ j = 0 then η ^ 2 / 2 else 0 := by
  rw [covKernel_def, iidBenchmarkLaw, covariance_eval_gaussianProcessLaw]
  have h0 : ((0, 0) = (i, j)) ↔ (i = 0 ∧ j = 0) := by simp [Prod.ext_iff, eq_comm]
  simp [h0]

/-- The covariance kernel of `iidBenchmarkLaw θ η` is absolutely summable on `ℤ × ℤ`. -/
theorem summable_abs_covKernel_iidBenchmarkLaw (θ η : ℝ) :
    Summable (fun p : ℤ × ℤ ↦
      |covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (iidBenchmarkLaw θ η) p.1 p.2|) := by
  refine summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦ ?_
  have hp0 : ¬ (p.1 = 0 ∧ p.2 = 0) := by
    rintro ⟨h1, h2⟩; exact hp (by simp [Prod.ext_iff, h1, h2])
  simp [covKernel_eval_iidBenchmarkLaw, hp0]

/-- In the independent Wigner benchmark, `asymptoticMean = (2θ)⁻¹ η²`. -/
theorem asymptoticMean_iidBenchmarkLaw (θ η : ℝ) :
    asymptoticMean (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (iidBenchmarkLaw θ η) θ =
      (2 * θ)⁻¹ * η ^ 2 := by
  rw [asymptoticMean_def, tsum_eq_single 0]
  · simp [covKernel_eval_iidBenchmarkLaw]
  · intro i hi; simp [covKernel_eval_iidBenchmarkLaw, hi]

/-- In the independent Wigner benchmark, `asymptoticVar = 2η²`. -/
theorem asymptoticVar_iidBenchmarkLaw (θ η : ℝ) :
    asymptoticVar (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (iidBenchmarkLaw θ η) = 2 * η ^ 2 := by
  rw [asymptoticVar_eq_four_mul_tsum_prod (summable_abs_covKernel_iidBenchmarkLaw θ η),
    tsum_eq_single (0, 0)]
  · simp [covKernel_eval_iidBenchmarkLaw]; ring
  · intro p hp
    have hp0 : ¬ (p.1 = 0 ∧ p.2 = 0) := by
      rintro ⟨h1, h2⟩; exact hp (by simp [Prod.ext_iff, h1, h2])
    simp [covKernel_eval_iidBenchmarkLaw, hp0]

/-- **Joint Non-Vacuity Witness**: for every positive mean `θ > 0` and nonzero scale `η ≠ 0`,
there exists a nontrivial probability space carrying a stationary Gaussian field on `ℤ × ℤ` with
mean `θ`, absolutely summable covariance kernel, and nonzero total covariance sum. -/
theorem exists_nontrivial_stationary_gaussian_setup {θ η : ℝ} (hθ : 0 < θ) (hη : η ≠ 0) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧ (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0 ∧
      0 < asymptoticMean Z P θ ∧ asymptoticVar Z P = 2 * η ^ 2 := by
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, iidBenchmarkLaw θ η, inferInstance,
    fun p ω ↦ ω p, isGaussianProcess_eval_iidBenchmarkLaw θ η,
    isStationaryProcess_eval_iidBenchmarkLaw θ η, integral_eval_iidBenchmarkLaw θ η,
    summable_abs_covKernel_iidBenchmarkLaw θ η, ?_, ?_, asymptoticVar_iidBenchmarkLaw θ η⟩
  · have hvar := asymptoticVar_iidBenchmarkLaw θ η
    rw [asymptoticVar_def] at hvar
    intro hzero; rw [hzero, mul_zero] at hvar
    exact (by positivity : (0 : ℝ) < 2 * η ^ 2).ne hvar
  · rw [asymptoticMean_iidBenchmarkLaw]; positivity

end BenchmarkWitness

end Papers.arxiv_2409_05858
