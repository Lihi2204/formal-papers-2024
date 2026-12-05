module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.Quasivariational.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2411_06838.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac

/-!
# Generalized Wasserstein Barycenters: One-Dimensional Quantile Theory and Examples

This module formalizes the one-dimensional theory and examples of Tornabene, Veneroni, and
Savaré, *Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`):
- Remark 3.2 on minimizing quadratic signed-measure energies over closed convex subsets of a real
  Hilbert space via `Variational.Quasivariational.hilbertProj`;
- The closed convex cone `monotoneQuantileCone` of nondecreasing quantile functions in `L²(0, 1)`
  and the one-dimensional Hilbert characterization of Theorem 3.1;
- Existence, uniqueness, and quantile-projection characterization of generalized Wasserstein
  barycenters on `𝒫₂(ℝ)` (Theorem 1.3);
- Discrete weighted barycenters on `𝒫₂(ℝ)` and the `W₂`-stability estimate of Lemma 3.4;
- Weight-inversion duality (Remark 3.5), the Gaussian-to-Dirac generalized barycenter example,
  and the sticky-particle generalized barycenter characterization from Section 1.1.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_06838

open PaperLib PaperLib.Variational

private instance instFactOneLeTwoOneDim : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨one_le_two⟩

private instance instFactTwoNeTopOneDim : Fact ((2 : ℝ≥0∞) ≠ ∞) :=
  ⟨by norm_num⟩

local notation "L2Ioo" => Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

section HilbertProjectionAndRemark

section Projection

private theorem norm_sub_hilbertProj_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x : X) {z : X} (hz : z ∈ K) :
    ‖Variational.Quasivariational.hilbertProj K hKne hKcl hKconv x - x‖ ≤ ‖z - x‖ := by
  have hmin := Variational.Quasivariational.constrainedProximal_minimizes K hKne hKcl hKconv
    (fun _ ↦ 0) (convexOn_const 0 convex_univ) lowerSemicontinuous_const x hz
  rw [← Variational.Quasivariational.hilbertProj_def] at hmin
  have hsq :
      ‖Variational.Quasivariational.hilbertProj K hKne hKcl hKconv x - x‖ ^ 2 ≤
        ‖z - x‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (Variational.Quasivariational.hilbertProj K hKne hKcl hKconv x - x),
    norm_nonneg (z - x)]

private theorem hilbertProj_eq_of_norm_sub_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x : X) {z : X} (hz : z ∈ K)
    (hzmin : ∀ w ∈ K, ‖z - x‖ ≤ ‖w - x‖) :
    z = Variational.Quasivariational.hilbertProj K hKne hKcl hKconv x := by
  set p := Variational.Quasivariational.hilbertProj K hKne hKcl hKconv x
  have hmem : p ∈ K := Variational.Quasivariational.hilbertProj_mem K hKne hKcl hKconv x
  have hvi : inner ℝ (x - p) (z - p) ≤ 0 :=
    Variational.Quasivariational.inner_sub_hilbertProj_le_zero K hKne hKcl hKconv x hz
  have hsplit : z - x = (z - p) - (x - p) := by abel
  have hsq_ge : ‖z - p‖ ^ 2 + ‖p - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real (z - p) (x - p), norm_sub_rev p x]
    rw [real_inner_comm] at hvi
    linarith
  have hsq_le : ‖z - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 := by
    have hle := hzmin p hmem
    nlinarith [norm_nonneg (z - x), norm_nonneg (p - x)]
  have hnorm0 : ‖z - p‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (z - p)]))

end Projection

section SignedHilbertEnergy

/-- The Bochner mean `x̄ := ∫ y dη⁺(y) - ∫ y dη⁻(y)` of a signed Borel measure `η` on a real
Hilbert space `X`. -/
def signedBochnerMean {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (η : SignedMeasure X) : X :=
  ∫ y, y ∂η.toJordanDecomposition.posPart - ∫ y, y ∂η.toJordanDecomposition.negPart

/-- Definitional unfolding lemma for `signedBochnerMean`. -/
theorem signedBochnerMean_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (η : SignedMeasure X) :
    signedBochnerMean η =
      ∫ y, y ∂η.toJordanDecomposition.posPart - ∫ y, y ∂η.toJordanDecomposition.negPart := by
  unfold signedBochnerMean
  rfl

/-- The variance offset `𝒞(η) := ∫ ‖y‖² dη⁺(y) - ∫ ‖y‖² dη⁻(y) - ‖x̄‖²` for a signed Borel
measure `η` on a real Hilbert space `X`. -/
def signedVarianceOffset {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (η : SignedMeasure X) : ℝ :=
  ∫ y, ‖y‖ ^ 2 ∂η.toJordanDecomposition.posPart -
    ∫ y, ‖y‖ ^ 2 ∂η.toJordanDecomposition.negPart - ‖signedBochnerMean η‖ ^ 2

/-- Definitional unfolding lemma for `signedVarianceOffset`. -/
theorem signedVarianceOffset_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (η : SignedMeasure X) :
    signedVarianceOffset η =
      ∫ y, ‖y‖ ^ 2 ∂η.toJordanDecomposition.posPart -
        ∫ y, ‖y‖ ^ 2 ∂η.toJordanDecomposition.negPart - ‖signedBochnerMean η‖ ^ 2 := by
  unfold signedVarianceOffset
  rfl

/-- The quadratic signed-measure energy `G(x) := ∫ ‖x - y‖² dη⁺(y) - ∫ ‖x - y‖² dη⁻(y)` on a
real Hilbert space `X`. -/
def hilbertSignedEnergy {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    (η : SignedMeasure X) (x : X) : ℝ :=
  ∫ y, ‖x - y‖ ^ 2 ∂η.toJordanDecomposition.posPart -
    ∫ y, ‖x - y‖ ^ 2 ∂η.toJordanDecomposition.negPart

/-- Definitional unfolding lemma for `hilbertSignedEnergy`. -/
theorem hilbertSignedEnergy_def {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    (η : SignedMeasure X) (x : X) :
    hilbertSignedEnergy η x =
      ∫ y, ‖x - y‖ ^ 2 ∂η.toJordanDecomposition.posPart -
        ∫ y, ‖x - y‖ ^ 2 ∂η.toJordanDecomposition.negPart := by
  unfold hilbertSignedEnergy
  rfl

private theorem integrable_id_of_integrable_norm_sq
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (h2 : Integrable (fun y : X ↦ ‖y‖ ^ 2) μ) :
    Integrable (id : X → X) μ := by
  refine ((integrable_const (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))).mono'
    aestronglyMeasurable_id (.of_forall fun y ↦ ?_)
  dsimp only [id, Pi.add_apply]
  nlinarith [sq_nonneg (‖y‖ - 1)]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private theorem integral_norm_sub_sq_eq {μ : Measure X} [IsFiniteMeasure μ]
    (h2 : Integrable (fun y : X ↦ ‖y‖ ^ 2) μ) (x : X) :
    ∫ y, ‖x - y‖ ^ 2 ∂μ =
      μ.real Set.univ * ‖x‖ ^ 2 - 2 * ⟪x, ∫ y, y ∂μ⟫ + ∫ y, ‖y‖ ^ 2 ∂μ := by
  have hid : Integrable (id : X → X) μ := integrable_id_of_integrable_norm_sq h2
  have hinner_int : Integrable (fun y : X ↦ ⟪x, y⟫) μ :=
    (innerSL ℝ x).integrable_comp hid
  have hinner_val : ∫ y, ⟪x, y⟫ ∂μ = ⟪x, ∫ y, y ∂μ⟫ :=
    (innerSL ℝ x).integral_comp_comm hid
  have hcongr : ∫ y, ‖x - y‖ ^ 2 ∂μ =
      ∫ y, ((‖x‖ ^ 2 - 2 * ⟪x, y⟫) + ‖y‖ ^ 2) ∂μ := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_sub_sq_real]
  have h1 : Integrable (fun y : X ↦ ‖x‖ ^ 2 - 2 * ⟪x, y⟫) μ :=
    (integrable_const (‖x‖ ^ 2)).sub (hinner_int.const_mul 2)
  rw [hcongr, integral_add h1 h2,
    integral_sub (integrable_const (‖x‖ ^ 2)) (hinner_int.const_mul 2),
    integral_const, smul_eq_mul, integral_const_mul, hinner_val]

/-- Quadratic expansion `G(x) = ‖x - x̄‖² + 𝒞(η)` for a signed Borel measure `η` on a real
Hilbert space `X` with `η(X) = 1` and `∫ ‖y‖² d|η|(y) < ∞`. -/
theorem hilbertSignedEnergy_eq_norm_sub_sq_add {η : SignedMeasure X}
    (hη1 : η Set.univ = 1)
    (hη2 : Integrable (fun y : X ↦ ‖y‖ ^ 2)
      (η.toJordanDecomposition.posPart + η.toJordanDecomposition.negPart))
    (x : X) :
    hilbertSignedEnergy η x =
      ‖x - signedBochnerMean η‖ ^ 2 + signedVarianceOffset η := by
  have : IsFiniteMeasure η.toJordanDecomposition.posPart :=
    η.toJordanDecomposition.posPart_finite
  have : IsFiniteMeasure η.toJordanDecomposition.negPart :=
    η.toJordanDecomposition.negPart_finite
  obtain ⟨hpos2, hneg2⟩ := integrable_add_measure.1 hη2
  have hmass :
      (η.toJordanDecomposition.posPart).real Set.univ -
        (η.toJordanDecomposition.negPart).real Set.univ = 1 := by
    have hj : η = η.toJordanDecomposition.posPart.toSignedMeasure -
        η.toJordanDecomposition.negPart.toSignedMeasure :=
      η.toSignedMeasure_toJordanDecomposition.symm
    have h1 : η Set.univ =
        (η.toJordanDecomposition.posPart).real Set.univ -
          (η.toJordanDecomposition.negPart).real Set.univ := by
      conv_lhs => rw [hj]
      rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
    linarith
  rw [hilbertSignedEnergy_def, integral_norm_sub_sq_eq hpos2 x,
    integral_norm_sub_sq_eq hneg2 x, signedVarianceOffset_def, signedBochnerMean_def,
    norm_sub_sq_real, inner_sub_right]
  have hmass' :
      ((η.toJordanDecomposition.posPart).real Set.univ -
        (η.toJordanDecomposition.negPart).real Set.univ) * ‖x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hmass, one_mul]
  linarith

/-- **Remark 3.2**: in a real Hilbert space `X`, if `K ⊆ X` is nonempty,
closed, and convex, and `η` is a signed Borel measure with `η(X) = 1` and `∫ ‖y‖² d|η|(y) < ∞`,
then `x* = P_K(x̄)` is the unique minimizer of `x ↦ ∫ ‖x - y‖² dη(y)` over `K`. -/
theorem existsUnique_minimizer_hilbert_signedEnergy {K : Set X}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {η : SignedMeasure X} (hη1 : η Set.univ = 1)
    (hη2 : Integrable (fun y : X ↦ ‖y‖ ^ 2)
      (η.toJordanDecomposition.posPart + η.toJordanDecomposition.negPart)) :
    let xstar := Quasivariational.hilbertProj K hKne hKcl hKconv (signedBochnerMean η)
    xstar ∈ K ∧
      (∀ z ∈ K, hilbertSignedEnergy η xstar ≤ hilbertSignedEnergy η z) ∧
      (∀ z ∈ K, (∀ w ∈ K, hilbertSignedEnergy η z ≤ hilbertSignedEnergy η w) → z = xstar) := by
  intro xstar
  refine ⟨Quasivariational.hilbertProj_mem K hKne hKcl hKconv _, fun z hz ↦ ?_,
    fun z hz hzmin ↦ ?_⟩
  · rw [hilbertSignedEnergy_eq_norm_sub_sq_add hη1 hη2 xstar,
      hilbertSignedEnergy_eq_norm_sub_sq_add hη1 hη2 z]
    have hle := norm_sub_hilbertProj_le hKne hKcl hKconv (signedBochnerMean η) hz
    nlinarith [norm_nonneg (xstar - signedBochnerMean η), norm_nonneg (z - signedBochnerMean η)]
  · refine hilbertProj_eq_of_norm_sub_le hKne hKcl hKconv (signedBochnerMean η) hz fun w hw ↦ ?_
    have hE := hzmin w hw
    rw [hilbertSignedEnergy_eq_norm_sub_sq_add hη1 hη2 z,
      hilbertSignedEnergy_eq_norm_sub_sq_add hη1 hη2 w] at hE
    nlinarith [norm_nonneg (z - signedBochnerMean η), norm_nonneg (w - signedBochnerMean η)]

end SignedHilbertEnergy

end HilbertProjectionAndRemark

section MonotoneQuantileConeAndTheorem31

/-- The cone `𝒦 ⊆ L²(0, 1)` of quantile functions of probability measures in `𝒫₂(ℝ)`, which
coincides with the set of `L²(0, 1)` classes admitting a monotone representative on `(0, 1)`. -/
def monotoneQuantileCone : Set L2Ioo :=
  Set.range (TauCeti.WassersteinSpace.quantileLp : TauCeti.WassersteinSpace 2 ℝ → L2Ioo)

/-- Definitional unfolding lemma for `monotoneQuantileCone`. -/
theorem monotoneQuantileCone_def :
    monotoneQuantileCone =
      Set.range (TauCeti.WassersteinSpace.quantileLp : TauCeti.WassersteinSpace 2 ℝ → L2Ioo) := by
  unfold monotoneQuantileCone
  rfl

/-- Characterization of membership in `monotoneQuantileCone` via a monotone representative on
`(0, 1)`. -/
theorem mem_monotoneQuantileCone_iff (f : L2Ioo) :
    f ∈ monotoneQuantileCone ↔
      ∃ g : ℝ → ℝ, MonotoneOn g (Set.Ioo 0 1) ∧
        f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  rw [monotoneQuantileCone_def, TauCeti.WassersteinSpace.range_quantileLp]
  rfl

/-- `monotoneQuantileCone` is nonempty. -/
theorem monotoneQuantileCone_nonempty : monotoneQuantileCone.Nonempty :=
  ⟨TauCeti.WassersteinSpace.quantileLp (zeroDirac : TauCeti.WassersteinSpace 2 ℝ), ⟨zeroDirac, rfl⟩⟩

/-- `monotoneQuantileCone` is closed in `L²(0, 1)`. -/
theorem isClosed_monotoneQuantileCone : IsClosed monotoneQuantileCone := by
  rw [monotoneQuantileCone_def]
  exact TauCeti.WassersteinSpace.isometry_quantileLp.isUniformInducing.isComplete_range.isClosed

/-- `monotoneQuantileCone` is convex in `L²(0, 1)`. -/
theorem convex_monotoneQuantileCone : Convex ℝ monotoneQuantileCone := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb _
  obtain ⟨g₁, hg₁, hfg₁⟩ := (mem_monotoneQuantileCone_iff f₁).1 hf₁
  obtain ⟨g₂, hg₂, hfg₂⟩ := (mem_monotoneQuantileCone_iff f₂).1 hf₂
  refine (mem_monotoneQuantileCone_iff (a • f₁ + b • f₂)).2
    ⟨fun t ↦ a * g₁ t + b * g₂ t, ?_, ?_⟩
  · intro s hs t ht hst
    exact add_le_add (mul_le_mul_of_nonneg_left (hg₁ hs ht hst) ha)
      (mul_le_mul_of_nonneg_left (hg₂ hs ht hst) hb)
  · filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
      hfg₁, hfg₂] with t hadd hsmul1 hsmul2 h1 h2
    rw [hadd, Pi.add_apply, hsmul1, Pi.smul_apply, hsmul2, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, h1, h2]

/-- **Theorem 3.1**: for any signed Borel measure `η` on `L²(0, 1)` (endowed
with its Borel σ-algebra) with `η(L²(0, 1)) = 1` and `∫ ‖g‖² d|η|(g) < ∞`, the orthogonal
projection `P_𝒦(∫ g dη(g))` onto `monotoneQuantileCone` is the unique minimizer of
`f ↦ ∫ ‖f - g‖² dη(g)` over `monotoneQuantileCone`. -/
theorem existsUnique_minimizer_l2_monotoneCone :
    let _ : MeasurableSpace L2Ioo := borel L2Ioo
    let _ : BorelSpace L2Ioo := ⟨rfl⟩
    ∀ {η : SignedMeasure L2Ioo}, η Set.univ = 1 →
      Integrable (fun g : L2Ioo ↦ ‖g‖ ^ 2)
        (η.toJordanDecomposition.posPart + η.toJordanDecomposition.negPart) →
      let fstar := Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
        isClosed_monotoneQuantileCone convex_monotoneQuantileCone (signedBochnerMean η)
      fstar ∈ monotoneQuantileCone ∧
        (∀ z ∈ monotoneQuantileCone, hilbertSignedEnergy η fstar ≤ hilbertSignedEnergy η z) ∧
        (∀ z ∈ monotoneQuantileCone,
          (∀ w ∈ monotoneQuantileCone, hilbertSignedEnergy η z ≤ hilbertSignedEnergy η w) →
            z = fstar) := by
  intro mL2 hBL2 η hη1 hη2 fstar
  exact existsUnique_minimizer_hilbert_signedEnergy monotoneQuantileCone_nonempty
    isClosed_monotoneQuantileCone convex_monotoneQuantileCone hη1 hη2

end MonotoneQuantileConeAndTheorem31

section Theorem13OneDimensional

/-- The Bochner mean quantile `∫ X_ν dλ⁺(ν) - ∫ X_ν dλ⁻(ν)` in `L²(0, 1)` associated with a
signed Borel measure `λ` on `𝒫₂(ℝ)`. -/
def quantileBochnerMean (lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)) : L2Ioo :=
  ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂posPart lam -
    ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂negPart lam

/-- Definitional unfolding lemma for `quantileBochnerMean`. -/
theorem quantileBochnerMean_def (lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)) :
    quantileBochnerMean lam =
      ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂posPart lam -
        ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂negPart lam := by
  unfold quantileBochnerMean
  rfl

/-- The quantile function of `zeroDirac` vanishes in `L²(0, 1)`. -/
@[simp]
theorem quantileLp_zeroDirac :
    TauCeti.WassersteinSpace.quantileLp (zeroDirac : TauCeti.WassersteinSpace 2 ℝ) = 0 := by
  refine Lp.ext ?_
  have hdir :
      (((zeroDirac : TauCeti.WassersteinSpace 2 ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac 0 := by
    rw [coe_zeroDirac]
    rfl
  filter_upwards [TauCeti.WassersteinSpace.coeFn_quantileLp
      (zeroDirac : TauCeti.WassersteinSpace 2 ℝ),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Ioo] with t ht hzero htIoo
  rw [ht, hdir, Measure.quantile_dirac 0 htIoo.1 htIoo.2.le, hzero, Pi.zero_apply]

/-- For every `ν ∈ 𝒫₂(ℝ)`, the squared `L²(0, 1)` norm of `quantileLp ν` equals `m₂²(ν)`. -/
theorem norm_quantileLp_sq_eq_secondMomentSq (ν : TauCeti.WassersteinSpace 2 ℝ) :
    ‖TauCeti.WassersteinSpace.quantileLp ν‖ ^ 2 = secondMomentSq ν := by
  rw [secondMomentSq_eq_dist_sq_dirac, ← TauCeti.WassersteinSpace.dist_quantileLp ν zeroDirac,
    quantileLp_zeroDirac, dist_zero_right]

private theorem stronglyMeasurable_quantileLp :
    StronglyMeasurable
      (TauCeti.WassersteinSpace.quantileLp : TauCeti.WassersteinSpace 2 ℝ → L2Ioo) := by
  have _ : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace (X := ℝ) (p := 2) (by norm_num)
  exact TauCeti.WassersteinSpace.isometry_quantileLp.continuous.stronglyMeasurable

private theorem integrable_quantileLp_posPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)}
    (hlam : HasFiniteSignedSecondMoment lam) :
    Integrable (fun ν : TauCeti.WassersteinSpace 2 ℝ ↦ TauCeti.WassersteinSpace.quantileLp ν)
      (posPart lam) := by
  refine ((integrable_const (1 / 2 : ℝ)).add (hlam.integrable_posPart.const_mul (1 / 2 : ℝ))).mono'
    stronglyMeasurable_quantileLp.aestronglyMeasurable (.of_forall fun ν ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsq := norm_quantileLp_sq_eq_secondMomentSq ν
  nlinarith [sq_nonneg (‖TauCeti.WassersteinSpace.quantileLp ν‖ - 1)]

private theorem integrable_quantileLp_negPart
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)}
    (hlam : HasFiniteSignedSecondMoment lam) :
    Integrable (fun ν : TauCeti.WassersteinSpace 2 ℝ ↦ TauCeti.WassersteinSpace.quantileLp ν)
      (negPart lam) := by
  refine ((integrable_const (1 / 2 : ℝ)).add (hlam.integrable_negPart.const_mul (1 / 2 : ℝ))).mono'
    stronglyMeasurable_quantileLp.aestronglyMeasurable (.of_forall fun ν ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsq := norm_quantileLp_sq_eq_secondMomentSq ν
  nlinarith [sq_nonneg (‖TauCeti.WassersteinSpace.quantileLp ν‖ - 1)]

private theorem integral_dist_sq_quantile_eq {μ : TauCeti.WassersteinSpace 2 ℝ}
    {m : Measure (TauCeti.WassersteinSpace 2 ℝ)} [IsFiniteMeasure m]
    (hm2 : Integrable secondMomentSq m)
    (hmq : Integrable (fun ν : TauCeti.WassersteinSpace 2 ℝ ↦ TauCeti.WassersteinSpace.quantileLp ν)
      m) :
    ∫ ν, dist μ ν ^ 2 ∂m =
      m.real Set.univ * ‖TauCeti.WassersteinSpace.quantileLp μ‖ ^ 2 -
        2 * ⟪TauCeti.WassersteinSpace.quantileLp μ,
          ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂m⟫ +
        ∫ ν, secondMomentSq ν ∂m := by
  set f := TauCeti.WassersteinSpace.quantileLp μ
  have hinner_int :
      Integrable (fun ν : TauCeti.WassersteinSpace 2 ℝ ↦
        ⟪f, TauCeti.WassersteinSpace.quantileLp ν⟫) m :=
    (innerSL ℝ f).integrable_comp hmq
  have hinner_val :
      ∫ ν, ⟪f, TauCeti.WassersteinSpace.quantileLp ν⟫ ∂m =
        ⟪f, ∫ ν, TauCeti.WassersteinSpace.quantileLp ν ∂m⟫ :=
    (innerSL ℝ f).integral_comp_comm hmq
  have hcongr :
      ∫ ν, dist μ ν ^ 2 ∂m =
        ∫ ν, ((‖f‖ ^ 2 - 2 * ⟪f, TauCeti.WassersteinSpace.quantileLp ν⟫) +
          secondMomentSq ν) ∂m := by
    refine integral_congr_ae (.of_forall fun ν ↦ ?_)
    dsimp only
    rw [← TauCeti.WassersteinSpace.dist_quantileLp μ ν, dist_eq_norm, norm_sub_sq_real,
      norm_quantileLp_sq_eq_secondMomentSq ν]
  have h1 :
      Integrable (fun ν : TauCeti.WassersteinSpace 2 ℝ ↦
        ‖f‖ ^ 2 - 2 * ⟪f, TauCeti.WassersteinSpace.quantileLp ν⟫) m :=
    (integrable_const (‖f‖ ^ 2)).sub (hinner_int.const_mul 2)
  rw [hcongr, integral_add h1 hm2,
    integral_sub (integrable_const (‖f‖ ^ 2)) (hinner_int.const_mul 2),
    integral_const, smul_eq_mul, integral_const_mul, hinner_val]

/-- Hilbert identity for the one-dimensional generalized barycenter energy:
`ℰ(μ) = ‖X_μ - ∫ X_ν dλ(ν)‖² + C(λ)`. -/
theorem barycenterEnergy_real_eq_norm_quantileLp_sub_sq_add
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    (μ : TauCeti.WassersteinSpace 2 ℝ) :
    barycenterEnergy lam μ =
      ‖TauCeti.WassersteinSpace.quantileLp μ - quantileBochnerMean lam‖ ^ 2 +
        (∫ ν, secondMomentSq ν ∂posPart lam - ∫ ν, secondMomentSq ν ∂negPart lam -
          ‖quantileBochnerMean lam‖ ^ 2) := by
  have hpos := integral_dist_sq_quantile_eq (μ := μ) hlam.integrable_posPart
    (integrable_quantileLp_posPart hlam)
  have hneg := integral_dist_sq_quantile_eq (μ := μ) hlam.integrable_negPart
    (integrable_quantileLp_negPart hlam)
  rw [barycenterEnergy_def, hpos, hneg, quantileBochnerMean_def, norm_sub_sq_real, inner_sub_right]
  have hmass' :
      ((posPart lam).real Set.univ - (negPart lam).real Set.univ) *
        ‖TauCeti.WassersteinSpace.quantileLp μ‖ ^ 2 =
      ‖TauCeti.WassersteinSpace.quantileLp μ‖ ^ 2 := by
    rw [← signedTotalMass_def, hmass, one_mul]
  linarith

/-- Any minimizer `μ̄ ∈ 𝒫₂(ℝ)` of `barycenterEnergy lam` (with `signedTotalMass lam = 1` and
`HasFiniteSignedSecondMoment lam`) satisfies `X_{μ̄} = P_𝒦(∫ X_ν dλ(ν))`. -/
theorem quantileLp_barycenter_eq
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    {μbar : TauCeti.WassersteinSpace 2 ℝ}
    (hmin : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      barycenterEnergy lam μbar ≤ barycenterEnergy lam μ) :
    TauCeti.WassersteinSpace.quantileLp μbar =
      Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
        isClosed_monotoneQuantileCone convex_monotoneQuantileCone (quantileBochnerMean lam) := by
  refine hilbertProj_eq_of_norm_sub_le monotoneQuantileCone_nonempty
    isClosed_monotoneQuantileCone convex_monotoneQuantileCone (quantileBochnerMean lam)
    ⟨μbar, rfl⟩ fun z hz ↦ ?_
  obtain ⟨μ, rfl⟩ := hz
  have hE := hmin μ
  rw [barycenterEnergy_real_eq_norm_quantileLp_sub_sq_add hmass hlam μbar,
    barycenterEnergy_real_eq_norm_quantileLp_sub_sq_add hmass hlam μ] at hE
  nlinarith [norm_nonneg (TauCeti.WassersteinSpace.quantileLp μbar - quantileBochnerMean lam),
    norm_nonneg (TauCeti.WassersteinSpace.quantileLp μ - quantileBochnerMean lam)]

/-- **Theorem 1.3**: if `λ` is a signed Borel measure on `𝒫₂(ℝ)` with
`λ(𝒫₂(ℝ)) = 1` and `∫ m₂²(ν) d|λ|(ν) < ∞`, then there exists a unique minimizer `μ̄ ∈ 𝒫₂(ℝ)` of
`barycenterEnergy lam`, and every minimizer is characterized by
`X_{μ̄} = P_𝒦(∫ X_ν dλ(ν))`. -/
theorem existsUnique_minimizer_barycenterEnergy_real
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 ℝ)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam) :
    (∃! μbar : TauCeti.WassersteinSpace 2 ℝ,
      ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        barycenterEnergy lam μbar ≤ barycenterEnergy lam μ) ∧
      ∀ μbar : TauCeti.WassersteinSpace 2 ℝ,
        (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
          barycenterEnergy lam μbar ≤ barycenterEnergy lam μ) →
        TauCeti.WassersteinSpace.quantileLp μbar =
          Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
            isClosed_monotoneQuantileCone convex_monotoneQuantileCone
            (quantileBochnerMean lam) := by
  set fstar := Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
    isClosed_monotoneQuantileCone convex_monotoneQuantileCone (quantileBochnerMean lam)
  obtain ⟨μbar, hμbar⟩ : fstar ∈ Set.range TauCeti.WassersteinSpace.quantileLp :=
    Quasivariational.hilbertProj_mem monotoneQuantileCone monotoneQuantileCone_nonempty
      isClosed_monotoneQuantileCone convex_monotoneQuantileCone (quantileBochnerMean lam)
  refine ⟨⟨μbar, fun μ ↦ ?_, fun μ' hmin' ↦ ?_⟩, fun _ hmin ↦
    quantileLp_barycenter_eq hmass hlam hmin⟩
  · rw [barycenterEnergy_real_eq_norm_quantileLp_sub_sq_add hmass hlam μbar,
      barycenterEnergy_real_eq_norm_quantileLp_sub_sq_add hmass hlam μ, hμbar]
    have hle := norm_sub_hilbertProj_le monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone
      convex_monotoneQuantileCone (quantileBochnerMean lam)
      (⟨μ, rfl⟩ : TauCeti.WassersteinSpace.quantileLp μ ∈ monotoneQuantileCone)
    nlinarith [norm_nonneg (fstar - quantileBochnerMean lam),
      norm_nonneg (TauCeti.WassersteinSpace.quantileLp μ - quantileBochnerMean lam)]
  · exact TauCeti.WassersteinSpace.isometry_quantileLp.injective
      ((quantileLp_barycenter_eq hmass hlam hmin').trans hμbar.symm)

end Theorem13OneDimensional

section DiscreteCaseAndStability

/-- The discrete generalized Wasserstein barycenter energy
`ℰ_w(μ) := ∑ i, w i * W₂²(μ, ν i)` for weights `w : Fin n → ℝ` and measures
`ν : Fin n → 𝒫₂(H)`. -/
def discreteBarycenterEnergy {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
    {n : ℕ} (w : Fin n → ℝ) (ν : Fin n → TauCeti.WassersteinSpace 2 H)
    (μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  ∑ i : Fin n, w i * dist μ (ν i) ^ 2

/-- Definitional unfolding lemma for `discreteBarycenterEnergy`. -/
theorem discreteBarycenterEnergy_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
    {n : ℕ} (w : Fin n → ℝ) (ν : Fin n → TauCeti.WassersteinSpace 2 H)
    (μ : TauCeti.WassersteinSpace 2 H) :
    discreteBarycenterEnergy w ν μ = ∑ i : Fin n, w i * dist μ (ν i) ^ 2 := by
  unfold discreteBarycenterEnergy
  rfl

/-- Hilbert expansion of the discrete generalized barycenter energy on `𝒫₂(ℝ)` when
`∑ i, w i = 1`:
`∑ i, w i * W₂²(μ, ν_i) = ‖X_μ - ∑ i, w_i X_{ν_i}‖² + C(w, ν)`. -/
theorem discreteBarycenterEnergy_real_eq_norm_sub_sq_add {n : ℕ}
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1)
    (ν : Fin n → TauCeti.WassersteinSpace 2 ℝ) (μ : TauCeti.WassersteinSpace 2 ℝ) :
    discreteBarycenterEnergy w ν μ =
      ‖TauCeti.WassersteinSpace.quantileLp μ -
        ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)‖ ^ 2 +
        (∑ i : Fin n, w i * secondMomentSq (ν i) -
          ‖∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)‖ ^ 2) := by
  set f := TauCeti.WassersteinSpace.quantileLp μ
  set g := ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)
  have hsum :
      ∑ i : Fin n, w i * dist μ (ν i) ^ 2 =
        (∑ i : Fin n, w i) * ‖f‖ ^ 2 -
          2 * ⟪f, g⟫ + ∑ i : Fin n, w i * secondMomentSq (ν i) := by
    have hterm : ∀ i : Fin n,
        w i * dist μ (ν i) ^ 2 =
          w i * ‖f‖ ^ 2 - 2 * ⟪f, w i • TauCeti.WassersteinSpace.quantileLp (ν i)⟫ +
            w i * secondMomentSq (ν i) := by
      intro i
      rw [← TauCeti.WassersteinSpace.dist_quantileLp μ (ν i), dist_eq_norm, norm_sub_sq_real,
        norm_quantileLp_sq_eq_secondMomentSq (ν i), inner_smul_right]
      ring
    have hinner_sum :
        ∑ i : Fin n, 2 * ⟪f, w i • TauCeti.WassersteinSpace.quantileLp (ν i)⟫ = 2 * ⟪f, g⟫ := by
      rw [← Finset.mul_sum, ← inner_sum]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hinner_sum]
  rw [discreteBarycenterEnergy_def, hsum, hw, one_mul, norm_sub_sq_real]
  ring

/-- Any minimizer `μ̄` of the discrete generalized barycenter energy `discreteBarycenterEnergy w ν`
(with `∑ i, w i = 1`) satisfies `X_{μ̄} = P_𝒦(∑ i, w_i X_{ν_i})`. -/
theorem quantileLp_discrete_barycenter_eq {n : ℕ}
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1)
    {ν : Fin n → TauCeti.WassersteinSpace 2 ℝ} {μbar : TauCeti.WassersteinSpace 2 ℝ}
    (hmin : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      discreteBarycenterEnergy w ν μbar ≤ discreteBarycenterEnergy w ν μ) :
    TauCeti.WassersteinSpace.quantileLp μbar =
      Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
        isClosed_monotoneQuantileCone convex_monotoneQuantileCone
        (∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)) := by
  refine hilbertProj_eq_of_norm_sub_le monotoneQuantileCone_nonempty
    isClosed_monotoneQuantileCone convex_monotoneQuantileCone
    (∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i))
    ⟨μbar, rfl⟩ fun z hz ↦ ?_
  obtain ⟨μ, rfl⟩ := hz
  have hE := hmin μ
  rw [discreteBarycenterEnergy_real_eq_norm_sub_sq_add hw ν μbar,
    discreteBarycenterEnergy_real_eq_norm_sub_sq_add hw ν μ] at hE
  nlinarith [norm_nonneg (TauCeti.WassersteinSpace.quantileLp μbar -
      ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)),
    norm_nonneg (TauCeti.WassersteinSpace.quantileLp μ -
      ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i))]

/-- Discrete specialization of Theorem 1.3 (`\eqref{eq:1d_charact}`): for weights `w : Fin n → ℝ`
with `∑ i, w i = 1` and measures `ν : Fin n → 𝒫₂(ℝ)`, there exists a unique minimizer `μ̄` of
`μ ↦ ∑ i, w i * W₂²(μ, ν_i)`, and every minimizer satisfies
`X_{μ̄} = P_𝒦(∑ i, w_i X_{ν_i})`. -/
theorem existsUnique_minimizer_discreteBarycenter_real {n : ℕ}
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1)
    (ν : Fin n → TauCeti.WassersteinSpace 2 ℝ) :
    (∃! μbar : TauCeti.WassersteinSpace 2 ℝ,
      ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        discreteBarycenterEnergy w ν μbar ≤ discreteBarycenterEnergy w ν μ) ∧
      ∀ μbar : TauCeti.WassersteinSpace 2 ℝ,
        (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
          discreteBarycenterEnergy w ν μbar ≤ discreteBarycenterEnergy w ν μ) →
        TauCeti.WassersteinSpace.quantileLp μbar =
          Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
            isClosed_monotoneQuantileCone convex_monotoneQuantileCone
            (∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)) := by
  set g := ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)
  set fstar := Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
    isClosed_monotoneQuantileCone convex_monotoneQuantileCone g
  obtain ⟨μbar, hμbar⟩ : fstar ∈ Set.range TauCeti.WassersteinSpace.quantileLp :=
    Quasivariational.hilbertProj_mem monotoneQuantileCone monotoneQuantileCone_nonempty
      isClosed_monotoneQuantileCone convex_monotoneQuantileCone g
  refine ⟨⟨μbar, fun μ ↦ ?_, fun μ' hmin' ↦ ?_⟩, fun _ hmin ↦
    quantileLp_discrete_barycenter_eq hw hmin⟩
  · rw [discreteBarycenterEnergy_real_eq_norm_sub_sq_add hw ν μbar,
      discreteBarycenterEnergy_real_eq_norm_sub_sq_add hw ν μ, hμbar]
    have hle := norm_sub_hilbertProj_le monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone
      convex_monotoneQuantileCone g
      (⟨μ, rfl⟩ : TauCeti.WassersteinSpace.quantileLp μ ∈ monotoneQuantileCone)
    nlinarith [norm_nonneg (fstar - g),
      norm_nonneg (TauCeti.WassersteinSpace.quantileLp μ - g)]
  · exact TauCeti.WassersteinSpace.isometry_quantileLp.injective
      ((quantileLp_discrete_barycenter_eq hw hmin').trans hμbar.symm)

/-- **Lemma 3.4**: stability of one-dimensional generalized Wasserstein
barycenters with respect to perturbations of the reference measures:
`W₂(μ, μ̃) ≤ ∑ i, |w_i| W₂(ν_i, ν̃_i)`. -/
theorem dist_discrete_barycenter_real_le {n : ℕ}
    {w : Fin n → ℝ} (hw : ∑ i : Fin n, w i = 1)
    {ν ν' : Fin n → TauCeti.WassersteinSpace 2 ℝ}
    {μ μ' : TauCeti.WassersteinSpace 2 ℝ}
    (hμ : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      discreteBarycenterEnergy w ν μ ≤ discreteBarycenterEnergy w ν ρ)
    (hμ' : ∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      discreteBarycenterEnergy w ν' μ' ≤ discreteBarycenterEnergy w ν' ρ) :
    dist μ μ' ≤ ∑ i : Fin n, |w i| * dist (ν i) (ν' i) := by
  rw [← TauCeti.WassersteinSpace.dist_quantileLp μ μ', dist_eq_norm,
    quantileLp_discrete_barycenter_eq hw hμ, quantileLp_discrete_barycenter_eq hw hμ']
  calc
    ‖Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
          isClosed_monotoneQuantileCone convex_monotoneQuantileCone
          (∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i)) -
        Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
          isClosed_monotoneQuantileCone convex_monotoneQuantileCone
          (∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν' i))‖
      ≤ ‖∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν i) -
          ∑ i : Fin n, w i • TauCeti.WassersteinSpace.quantileLp (ν' i)‖ :=
        Quasivariational.norm_hilbertProj_sub_le monotoneQuantileCone monotoneQuantileCone_nonempty
          isClosed_monotoneQuantileCone convex_monotoneQuantileCone _ _
    _ = ‖∑ i : Fin n,
          w i • (TauCeti.WassersteinSpace.quantileLp (ν i) -
            TauCeti.WassersteinSpace.quantileLp (ν' i))‖ := by
        rw [← Finset.sum_sub_distrib]
        refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [smul_sub]
    _ ≤ ∑ i : Fin n,
          ‖w i • (TauCeti.WassersteinSpace.quantileLp (ν i) -
            TauCeti.WassersteinSpace.quantileLp (ν' i))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin n, |w i| * dist (ν i) (ν' i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
          TauCeti.WassersteinSpace.dist_quantileLp]

end DiscreteCaseAndStability

section InversionGaussianExampleAndStickyParticles

/-- The two-point generalized Wasserstein barycenter energy
`w₁ W₂²(μ, ν₁) + w₂ W₂²(μ, ν₂)`. -/
def twoPointBarycenterEnergy {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
    (w₁ w₂ : ℝ) (ν₁ ν₂ μ : TauCeti.WassersteinSpace 2 H) : ℝ :=
  w₁ * dist μ ν₁ ^ 2 + w₂ * dist μ ν₂ ^ 2

/-- Definitional unfolding lemma for `twoPointBarycenterEnergy`. -/
theorem twoPointBarycenterEnergy_def {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
    (w₁ w₂ : ℝ) (ν₁ ν₂ μ : TauCeti.WassersteinSpace 2 H) :
    twoPointBarycenterEnergy w₁ w₂ ν₁ ν₂ μ = w₁ * dist μ ν₁ ^ 2 + w₂ * dist μ ν₂ ^ 2 := by
  unfold twoPointBarycenterEnergy
  rfl

/-- Equivalence between two-point generalized barycenter minimization with weights `w₁ + w₂ = 1` on
`𝒫₂(ℝ)` and the quantile-projection equation `X_{μ̄} = P_𝒦(w₁ X_{ν₁} + w₂ X_{ν₂})`. -/
theorem isTwoPointBarycenter_real_iff_quantileLp_eq
    {w₁ w₂ : ℝ} (hw : w₁ + w₂ = 1) (ν₁ ν₂ μbar : TauCeti.WassersteinSpace 2 ℝ) :
    (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      twoPointBarycenterEnergy w₁ w₂ ν₁ ν₂ μbar ≤ twoPointBarycenterEnergy w₁ w₂ ν₁ ν₂ μ) ↔
      TauCeti.WassersteinSpace.quantileLp μbar =
        Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
          isClosed_monotoneQuantileCone convex_monotoneQuantileCone
          (w₁ • TauCeti.WassersteinSpace.quantileLp ν₁ +
            w₂ • TauCeti.WassersteinSpace.quantileLp ν₂) := by
  let w : Fin 2 → ℝ := ![w₁, w₂]
  let ν : Fin 2 → TauCeti.WassersteinSpace 2 ℝ := ![ν₁, ν₂]
  have hw' : ∑ i : Fin 2, w i = 1 := by
    simp [w, Fin.sum_univ_two, hw]
  have hE : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      discreteBarycenterEnergy w ν μ = twoPointBarycenterEnergy w₁ w₂ ν₁ ν₂ μ := by
    intro μ
    simp [discreteBarycenterEnergy_def, twoPointBarycenterEnergy_def, w, ν, Fin.sum_univ_two]
  have hsum :
      (∑ i : Fin 2, w i • TauCeti.WassersteinSpace.quantileLp (ν i)) =
        w₁ • TauCeti.WassersteinSpace.quantileLp ν₁ +
          w₂ • TauCeti.WassersteinSpace.quantileLp ν₂ := by
    simp [w, ν, Fin.sum_univ_two]
  constructor
  · intro hmin
    have h := quantileLp_discrete_barycenter_eq hw' fun μ ↦ by
      rw [hE μbar, hE μ]
      exact hmin μ
    rwa [hsum] at h
  · intro hq μ
    obtain ⟨⟨μ0, hmin0, _⟩, hchar⟩ := existsUnique_minimizer_discreteBarycenter_real hw' ν
    have hq0 := hchar μ0 hmin0
    rw [hsum] at hq0
    have heq : μbar = μ0 :=
      TauCeti.WassersteinSpace.isometry_quantileLp.injective (hq.trans hq0.symm)
    rw [← hE μbar, ← hE μ, heq]
    exact hmin0 μ

/-- **Remark 3.5**: if `0 < l < 1` and `μ₂` is the Wasserstein barycenter
of `μ₁` and `μ₃` with weights `1 - l` and `l`, then
`X_{μ₃} = ((l - 1) / l) X_{μ₁} + (1 / l) X_{μ₂}` and `μ₃` is the unique generalized Wasserstein
barycenter of `μ₁` and `μ₂` with weights `(l - 1) / l` and `1 / l` (and symmetrically `μ₁` is
the unique generalized Wasserstein barycenter of `μ₂` and `μ₃` with weights `1 / (1 - l)` and
`-l / (1 - l)`). -/
theorem invert_barycenter_weights_real
    {μ₁ μ₂ μ₃ : TauCeti.WassersteinSpace 2 ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hbary : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      twoPointBarycenterEnergy (1 - l) l μ₁ μ₃ μ₂ ≤ twoPointBarycenterEnergy (1 - l) l μ₁ μ₃ μ) :
    TauCeti.WassersteinSpace.quantileLp μ₃ =
        ((l - 1) / l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
          (1 / l) • TauCeti.WassersteinSpace.quantileLp μ₂ ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ₃ ≤
          twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ) ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        (∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
          twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ ≤
            twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ ρ) → μ = μ₃) ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        twoPointBarycenterEnergy (1 / (1 - l)) (-l / (1 - l)) μ₂ μ₃ μ₁ ≤
          twoPointBarycenterEnergy (1 / (1 - l)) (-l / (1 - l)) μ₂ μ₃ μ) := by
  have hw0 : (1 - l) + l = 1 := by ring
  have hq2_proj := (isTwoPointBarycenter_real_iff_quantileLp_eq hw0 μ₁ μ₃ μ₂).1 hbary
  have hconv_mem :
      (1 - l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
        l • TauCeti.WassersteinSpace.quantileLp μ₃ ∈ monotoneQuantileCone :=
    convex_monotoneQuantileCone ⟨μ₁, rfl⟩ ⟨μ₃, rfl⟩ (sub_nonneg.2 hl1.le) hl0.le hw0
  have hq2 :
      TauCeti.WassersteinSpace.quantileLp μ₂ =
        (1 - l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
          l • TauCeti.WassersteinSpace.quantileLp μ₃ :=
    hq2_proj.trans (Quasivariational.hilbertProj_eq_self monotoneQuantileCone
      monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone convex_monotoneQuantileCone
      hconv_mem)
  have hlne : l ≠ 0 := hl0.ne'
  have h1lne : 1 - l ≠ 0 := sub_ne_zero.2 hl1.ne'
  have hq3 :
      TauCeti.WassersteinSpace.quantileLp μ₃ =
        ((l - 1) / l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
          (1 / l) • TauCeti.WassersteinSpace.quantileLp μ₂ := by
    rw [hq2, smul_add, smul_smul, smul_smul]
    have hc1 : (l - 1) / l + (1 / l) * (1 - l) = 0 := by field_simp [hlne]; ring
    have hc2 : (1 / l) * l = 1 := by field_simp [hlne]
    calc TauCeti.WassersteinSpace.quantileLp μ₃
        = (0 : ℝ) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            (1 : ℝ) • TauCeti.WassersteinSpace.quantileLp μ₃ := by simp
      _ = ((l - 1) / l + (1 / l) * (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            ((1 / l) * l) • TauCeti.WassersteinSpace.quantileLp μ₃ := by rw [hc1, hc2]
      _ = ((l - 1) / l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            ((1 / l) * (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            ((1 / l) * l) • TauCeti.WassersteinSpace.quantileLp μ₃ := by rw [add_smul]
      _ = ((l - 1) / l) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            (((1 / l) * (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₁ +
              ((1 / l) * l) • TauCeti.WassersteinSpace.quantileLp μ₃) := by abel
  have hq1 :
      TauCeti.WassersteinSpace.quantileLp μ₁ =
        (1 / (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₂ +
          (-l / (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₃ := by
    rw [hq2, smul_add, smul_smul, smul_smul]
    have hc1 : (1 / (1 - l)) * (1 - l) = 1 := by field_simp [h1lne]
    have hc2 : (1 / (1 - l)) * l + (-l / (1 - l)) = 0 := by field_simp [h1lne]; ring
    calc TauCeti.WassersteinSpace.quantileLp μ₁
        = (1 : ℝ) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            (0 : ℝ) • TauCeti.WassersteinSpace.quantileLp μ₃ := by simp
      _ = ((1 / (1 - l)) * (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            ((1 / (1 - l)) * l + (-l / (1 - l))) • TauCeti.WassersteinSpace.quantileLp μ₃ := by
          rw [hc1, hc2]
      _ = ((1 / (1 - l)) * (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₁ +
            ((1 / (1 - l)) * l) • TauCeti.WassersteinSpace.quantileLp μ₃ +
            (-l / (1 - l)) • TauCeti.WassersteinSpace.quantileLp μ₃ := by rw [add_smul]; abel
  have hw3 : (l - 1) / l + 1 / l = 1 := by field_simp [hlne]; ring
  have hw1 : 1 / (1 - l) + -l / (1 - l) = 1 := by field_simp [h1lne]; ring
  have hmin3 : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ₃ ≤
        twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ := by
    refine (isTwoPointBarycenter_real_iff_quantileLp_eq hw3 μ₁ μ₂ μ₃).2 ?_
    rw [← hq3]
    exact (Quasivariational.hilbertProj_eq_self monotoneQuantileCone
      monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone convex_monotoneQuantileCone
      (⟨μ₃, rfl⟩ : TauCeti.WassersteinSpace.quantileLp μ₃ ∈ monotoneQuantileCone)).symm
  have huniq3 : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      (∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
        twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ μ ≤
          twoPointBarycenterEnergy ((l - 1) / l) (1 / l) μ₁ μ₂ ρ) → μ = μ₃ := by
    intro μ hμmin
    have hqμ := (isTwoPointBarycenter_real_iff_quantileLp_eq hw3 μ₁ μ₂ μ).1 hμmin
    rw [← hq3, Quasivariational.hilbertProj_eq_self monotoneQuantileCone
      monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone convex_monotoneQuantileCone
      (⟨μ₃, rfl⟩ : TauCeti.WassersteinSpace.quantileLp μ₃ ∈ monotoneQuantileCone)] at hqμ
    exact TauCeti.WassersteinSpace.isometry_quantileLp.injective hqμ
  have hmin1 : ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
      twoPointBarycenterEnergy (1 / (1 - l)) (-l / (1 - l)) μ₂ μ₃ μ₁ ≤
        twoPointBarycenterEnergy (1 / (1 - l)) (-l / (1 - l)) μ₂ μ₃ μ := by
    refine (isTwoPointBarycenter_real_iff_quantileLp_eq hw1 μ₂ μ₃ μ₁).2 ?_
    rw [← hq1]
    exact (Quasivariational.hilbertProj_eq_self monotoneQuantileCone
      monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone convex_monotoneQuantileCone
      (⟨μ₁, rfl⟩ : TauCeti.WassersteinSpace.quantileLp μ₁ ∈ monotoneQuantileCone)).symm
  exact ⟨hq3, hmin3, huniq3, hmin1⟩

/-- Every one-dimensional Gaussian measure `gaussianReal m v` has finite second moment. -/
theorem hasFiniteMoment_two_gaussianReal (m : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment 2 (gaussianReal m v) := by
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  have hmem : MemLp id (2 : ℝ≥0∞) (gaussianReal m v) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  refine (memLp_congr_eNorm (measurable_const.edist measurable_id).aestronglyMeasurable
    hmem.aestronglyMeasurable (.of_forall fun y ↦ ?_)).2 hmem
  simp [eDist_eq_eNorm_sub]

/-- The one-dimensional Gaussian distribution `𝒩(m, v)` as an element of `𝒫₂(ℝ)`. -/
def gaussianWasserstein (m : ℝ) (v : ℝ≥0) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (⟨gaussianReal m v, inferInstance⟩ : ProbabilityMeasure ℝ)
    (hasFiniteMoment_two_gaussianReal m v)

/-- Definitional unfolding lemma for `gaussianWasserstein`. -/
theorem gaussianWasserstein_def (m : ℝ) (v : ℝ≥0) :
    gaussianWasserstein m v =
      TauCeti.WassersteinSpace.mk (⟨gaussianReal m v, inferInstance⟩ : ProbabilityMeasure ℝ)
        (hasFiniteMoment_two_gaussianReal m v) := by
  unfold gaussianWasserstein
  rfl

/-- The underlying probability measure of `gaussianWasserstein m v` is `gaussianReal m v`. -/
@[simp]
theorem coe_gaussianWasserstein (m : ℝ) (v : ℝ≥0) :
    ((gaussianWasserstein m v : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal m v := by
  unfold gaussianWasserstein
  erw [TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- The Dirac measure `δ_z` as an element of `𝒫₂(ℝ)`. -/
def diracWasserstein (z : ℝ) : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba z)
    (TauCeti.hasFiniteMoment_dirac 2 z)

/-- Definitional unfolding lemma for `diracWasserstein`. -/
theorem diracWasserstein_def (z : ℝ) :
    diracWasserstein z =
      TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba z)
        (TauCeti.hasFiniteMoment_dirac 2 z) := by
  unfold diracWasserstein
  rfl

/-- The underlying probability measure of `diracWasserstein z` is `diracProba z`. -/
@[simp]
theorem coe_diracWasserstein (z : ℝ) :
    ((diracWasserstein z : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac z := by
  unfold diracWasserstein
  erw [TauCeti.WassersteinSpace.coe_mk]
  rfl

/-- Affine scaling identity for the quantile function of `𝒩(m, σ²)` when `0 < σ`:
`X_{𝒩(m, σ²)}(u) = m + σ X_{𝒩(0, 1)}(u)` for all `u ∈ (0, 1)`. -/
theorem quantile_gaussianReal_eq_add_mul {m σ u : ℝ} (hσ : 0 < σ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩).quantile u =
      m + σ * (gaussianReal 0 1).quantile u := by
  have hmap :
      (gaussianReal 0 1).map (fun x : ℝ ↦ m + σ * x) =
        gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have hcomp :
        (fun x : ℝ ↦ m + σ * x) = (fun y : ℝ ↦ m + y) ∘ (fun x : ℝ ↦ σ * x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add m) (measurable_const_mul σ),
      gaussianReal_map_const_mul σ, gaussianReal_map_const_add m]
    simp only [mul_zero, zero_add, mul_one]
    rfl
  rw [← hmap]
  exact TauCeti.Probability.quantile_map_affine_pos hσ hu0 hu1

/-- **Subsection 3.2 Example** (Gaussian-to-Dirac generalized barycenter): for two one-dimensional
Gaussian measures `μ₁ = 𝒩(m₁, σ₁²)` and `μ₂ = 𝒩(m₂, σ₂²)` with `0 < σ₂ < σ₁`, setting
`l̄ = (σ₁ - σ₂) / σ₁ ∈ (0, 1)` and `z̄ = (σ₁ m₂ - σ₂ m₁) / (σ₁ - σ₂)`, the Dirac mass `δ_{z̄}`
is the unique generalized Wasserstein barycenter of `μ₁` and `μ₂` with weights `(l̄ - 1) / l̄ < 0`
and `1 / l̄ > 0`. -/
theorem dirac_is_unique_generalized_barycenter_of_gaussians
    {m₁ m₂ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hσ : σ₂ < σ₁) :
    let μ₁ := gaussianWasserstein m₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
    let μ₂ := gaussianWasserstein m₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
    let lbar := (σ₁ - σ₂) / σ₁
    let zbar := (σ₁ * m₂ - σ₂ * m₁) / (σ₁ - σ₂)
    let δz := diracWasserstein zbar
    (lbar - 1) / lbar < 0 ∧
      0 < 1 / lbar ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        twoPointBarycenterEnergy ((lbar - 1) / lbar) (1 / lbar) μ₁ μ₂ δz ≤
          twoPointBarycenterEnergy ((lbar - 1) / lbar) (1 / lbar) μ₁ μ₂ μ) ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        (∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
          twoPointBarycenterEnergy ((lbar - 1) / lbar) (1 / lbar) μ₁ μ₂ μ ≤
            twoPointBarycenterEnergy ((lbar - 1) / lbar) (1 / lbar) μ₁ μ₂ ρ) → μ = δz) := by
  intro μ₁ μ₂ lbar zbar δz
  have hσ₁ : 0 < σ₁ := hσ₂.trans hσ
  have hdiff : 0 < σ₁ - σ₂ := sub_pos.2 hσ
  have hl0 : 0 < lbar := div_pos hdiff hσ₁
  have hl1 : lbar < 1 := by
    rw [div_lt_one hσ₁]
    linarith
  have hw_neg : (lbar - 1) / lbar < 0 := div_neg_of_neg_of_pos (sub_neg.2 hl1) hl0
  have hw_pos : 0 < 1 / lbar := one_div_pos.2 hl0
  have hq_rel :
      TauCeti.WassersteinSpace.quantileLp μ₂ =
        (1 - lbar) • TauCeti.WassersteinSpace.quantileLp μ₁ +
          lbar • TauCeti.WassersteinSpace.quantileLp δz := by
    refine Lp.ext ?_
    filter_upwards [TauCeti.WassersteinSpace.coeFn_quantileLp μ₂,
      Lp.coeFn_add ((1 - lbar) • TauCeti.WassersteinSpace.quantileLp μ₁)
        (lbar • TauCeti.WassersteinSpace.quantileLp δz),
      Lp.coeFn_smul (1 - lbar) (TauCeti.WassersteinSpace.quantileLp μ₁),
      Lp.coeFn_smul lbar (TauCeti.WassersteinSpace.quantileLp δz),
      TauCeti.WassersteinSpace.coeFn_quantileLp μ₁,
      TauCeti.WassersteinSpace.coeFn_quantileLp δz,
      ae_restrict_mem measurableSet_Ioo] with u hqμ₂ hadd hsmul1 hsmul2 hqμ₁ hqδ hu
    rw [hadd, Pi.add_apply, hsmul1, Pi.smul_apply, hsmul2, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hqμ₂, hqμ₁, hqδ]
    dsimp only [μ₁, μ₂, δz]
    rw [coe_gaussianWasserstein m₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩,
      coe_gaussianWasserstein m₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩, coe_diracWasserstein zbar,
      quantile_gaussianReal_eq_add_mul hσ₂ hu.1 hu.2,
      quantile_gaussianReal_eq_add_mul hσ₁ hu.1 hu.2,
      Measure.quantile_dirac zbar hu.1 hu.2.le]
    dsimp only [lbar, zbar]
    field_simp [hσ₁.ne', hdiff.ne']
    ring
  have hbary :
      ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        twoPointBarycenterEnergy (1 - lbar) lbar μ₁ δz μ₂ ≤
          twoPointBarycenterEnergy (1 - lbar) lbar μ₁ δz μ := by
    refine (isTwoPointBarycenter_real_iff_quantileLp_eq (by ring : (1 - lbar) + lbar = 1)
      μ₁ δz μ₂).2 ?_
    rw [hq_rel]
    exact (Quasivariational.hilbertProj_eq_self monotoneQuantileCone
      monotoneQuantileCone_nonempty isClosed_monotoneQuantileCone convex_monotoneQuantileCone
      (convex_monotoneQuantileCone ⟨μ₁, rfl⟩ ⟨δz, rfl⟩
        (sub_nonneg.2 hl1.le) hl0.le (by ring))).symm
  obtain ⟨_, hmin, huniq, _⟩ := invert_barycenter_weights_real hl0 hl1 hbary
  exact ⟨hw_neg, hw_pos, hmin, huniq⟩

/-- **Section 1.1 Sticky-Particle Affine Projection Identity** (eqs. `\eqref{eq:sps}`–L268):
if `X_s = X_0 + s • V_0` with `s ≠ 0` in a real Hilbert space `X`, then for any nonempty closed
convex `K ⊆ X` and all `t : ℝ`,
`P_K(X_0 + t • V_0) = P_K((1 - t / s) • X_0 + (t / s) • X_s)`. -/
theorem stickyParticle_projection_eq_barycenter_formula
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {K : Set X} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {X₀ V₀ Xₛ : X} {s : ℝ} (hs : s ≠ 0) (hXs : Xₛ = X₀ + s • V₀) (t : ℝ) :
    Quasivariational.hilbertProj K hKne hKcl hKconv (X₀ + t • V₀) =
      Quasivariational.hilbertProj K hKne hKcl hKconv ((1 - t / s) • X₀ + (t / s) • Xₛ) := by
  congr 1
  rw [hXs, smul_add, smul_smul, div_mul_cancel₀ _ hs, sub_smul, one_smul]
  abel

/-- **Section 1.1 Sticky-Particle Generalized Barycenter Theorem** (`\eqref{eq:sps}`–L273):
if `ρ₀, ρₛ, ρₜ ∈ 𝒫₂(ℝ)` and `V₀ ∈ L²(0, 1)` satisfy `X_{ρₛ} = X_{ρ₀} + s • V₀` (`s ≠ 0`) and
`X_{ρₜ} = P_𝒦(X_{ρ₀} + t • V₀)`, then `ρₜ` is the unique minimizer of the generalized
two-point barycenter energy `(1 - t / s) W₂²(·, ρ₀) + (t / s) W₂²(·, ρₛ)` over `𝒫₂(ℝ)`. -/
theorem stickyParticle_isUnique_barycenter_real
    {ρ₀ ρₛ ρₜ : TauCeti.WassersteinSpace 2 ℝ} {V₀ : L2Ioo} {s t : ℝ} (hs : s ≠ 0)
    (hρₛ : TauCeti.WassersteinSpace.quantileLp ρₛ =
      TauCeti.WassersteinSpace.quantileLp ρ₀ + s • V₀)
    (hρₜ : TauCeti.WassersteinSpace.quantileLp ρₜ =
      Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
        isClosed_monotoneQuantileCone convex_monotoneQuantileCone
        (TauCeti.WassersteinSpace.quantileLp ρ₀ + t • V₀)) :
    (∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
      twoPointBarycenterEnergy (1 - t / s) (t / s) ρ₀ ρₛ ρₜ ≤
        twoPointBarycenterEnergy (1 - t / s) (t / s) ρ₀ ρₛ ρ) ∧
      ∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        (∀ ρ : TauCeti.WassersteinSpace 2 ℝ,
          twoPointBarycenterEnergy (1 - t / s) (t / s) ρ₀ ρₛ μ ≤
            twoPointBarycenterEnergy (1 - t / s) (t / s) ρ₀ ρₛ ρ) →
        μ = ρₜ := by
  have hw : (1 - t / s) + t / s = 1 := by ring
  have hproj :
      TauCeti.WassersteinSpace.quantileLp ρₜ =
        Quasivariational.hilbertProj monotoneQuantileCone monotoneQuantileCone_nonempty
          isClosed_monotoneQuantileCone convex_monotoneQuantileCone
          ((1 - t / s) • TauCeti.WassersteinSpace.quantileLp ρ₀ +
            (t / s) • TauCeti.WassersteinSpace.quantileLp ρₛ) := by
    rw [hρₜ, stickyParticle_projection_eq_barycenter_formula monotoneQuantileCone_nonempty
      isClosed_monotoneQuantileCone convex_monotoneQuantileCone hs hρₛ t]
  refine ⟨(isTwoPointBarycenter_real_iff_quantileLp_eq hw ρ₀ ρₛ ρₜ).2 hproj, fun μ hμ ↦ ?_⟩
  have hqμ := (isTwoPointBarycenter_real_iff_quantileLp_eq hw ρ₀ ρₛ μ).1 hμ
  exact TauCeti.WassersteinSpace.isometry_quantileLp.injective (hqμ.trans hproj.symm)

end InversionGaussianExampleAndStickyParticles

end Papers.arxiv_2411_06838
