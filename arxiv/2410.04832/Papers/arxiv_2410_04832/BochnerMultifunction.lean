module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04832.RadstromDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bochner Integral and Simple-Multifunction Approximation for Set-Valued Maps

This module formalizes the Bochner integral of $BC(X)$-valued multifunctions via the Rådström
embedding, cone-linearity, continuous linear pushforward, singleton integration, and the decoded
simple-multifunction approximation characterization from V. Kadets and O. Zavarzina, *"Strong Law
of Large Numbers for Random Sets in Banach spaces"*, `arXiv:2410.04832v1` (`arXiv:2410.04832`).

## Main declarations

- `Papers.arxiv_2410_04832.HasBochnerIntegral`,
  `Papers.arxiv_2410_04832.IsBochnerIntegrable`,
  `Papers.arxiv_2410_04832.bochnerIntegral`: Bochner integrability and integral
  $\int_\Omega F\, d\mu \in BC(X)$ via $R \circ F : \Omega \to Z(X)$, equivalence
  `isBochnerIntegrable_iff_integrable` on finite measure spaces, cone additivity and scalar
  multiplication, continuous linear operator pushforward `bochnerIntegral_map`, singleton
  integration `bochnerIntegral_singleton`, monotonicity `bochnerIntegral_mono`, and Hausdorff
  Lipschitz inequalities.
- `Papers.arxiv_2410_04832.IsSimpleMultifunction`,
  `Papers.arxiv_2410_04832.hasBochnerIntegral_finset_sum_indicator`,
  `Papers.arxiv_2410_04832.IsBochnerIntegrable.exists_simple_approx_tendsto_bochnerIntegral`,
  `Papers.arxiv_2410_04832.isBochnerIntegrable_iff_exists_simple_approx`: simple multifunctions
  $f = \sum_{i=1}^n U_i \mathbf{1}_{\Delta_i}$, their explicit Bochner integral
  $\sum_{i=1}^n \mu(\Delta_i) U_i$, and the decoded characterization of Bochner integrability via a
  Lebesgue-integrable norm majorant and a.e. simple-multifunction approximation.

## Source correspondence

- `main.tex` (`\label{prelim}`, `main.tex:207-221`):
  - `main.tex:209-211`: `HasBochnerIntegral`, `IsBochnerIntegrable`, `bochnerIntegral`,
    `isBochnerIntegrable_iff_integrable`, `bochnerIntegral_add`, `bochnerIntegral_finset_sum`,
    `bochnerIntegral_smul_of_nonneg`, `bochnerIntegral_map`, `bochnerIntegral_singleton`.
  - `main.tex:213-220`: `IsSimpleMultifunction`, `isSimpleMultifunction_iff_finite_range`,
    `hasBochnerIntegral_finset_sum_indicator`, `bochnerIntegral_finset_sum_indicator`,
    `IsBochnerIntegrable.exists_simple_approx_tendsto_bochnerIntegral`,
    `isBochnerIntegrable_iff_exists_simple_approx`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise

section BochnerIntegral

variable {Ω ι X Y : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Borel $\sigma$-algebra on `ClosedBoundedConvex X` equals the pullback of the Borel
$\sigma$-algebra on `RadstromSpace X` along `radstromEmb`. -/
theorem borel_closedBoundedConvex_eq_comap_radstromEmb :
    borel (ClosedBoundedConvex X) = (borel (RadstromSpace X)).comap radstromEmb := by
  change @borel (ClosedBoundedConvex X) (inferInstance : TopologicalSpace (ClosedBoundedConvex X)) =
    _
  rw [isometry_radstromEmb.isEmbedding.eq_induced]
  exact borel_comap

/-- $F : \Omega \to BC(X)$ has Bochner integral $A \in BC(X)$ if $R \circ F$ is Bochner integrable
with $\int_\Omega (R \circ F)\, d\mu = R(A)$. -/
def HasBochnerIntegral (F : Ω → ClosedBoundedConvex X) (A : ClosedBoundedConvex X)
    (μ : Measure Ω) : Prop :=
  Integrable (fun ω ↦ radstromEmb (F ω)) μ ∧ ∫ ω, radstromEmb (F ω) ∂μ = radstromEmb A

/-- Definitional unfolding of `HasBochnerIntegral`. -/
theorem hasBochnerIntegral_def (F : Ω → ClosedBoundedConvex X) (A : ClosedBoundedConvex X)
    (μ : Measure Ω) :
    HasBochnerIntegral F A μ =
      (Integrable (fun ω ↦ radstromEmb (F ω)) μ ∧ ∫ ω, radstromEmb (F ω) ∂μ = radstromEmb A) := by
  rfl

/-- Characterization of `HasBochnerIntegral`. -/
@[simp]
theorem hasBochnerIntegral_iff {F : Ω → ClosedBoundedConvex X} {A : ClosedBoundedConvex X}
    {μ : Measure Ω} :
    HasBochnerIntegral F A μ ↔
      Integrable (fun ω ↦ radstromEmb (F ω)) μ ∧ ∫ ω, radstromEmb (F ω) ∂μ = radstromEmb A := by
  rfl

/-- Uniqueness of the Bochner integral of a multifunction. -/
theorem HasBochnerIntegral.unique {F : Ω → ClosedBoundedConvex X} {A B : ClosedBoundedConvex X}
    {μ : Measure Ω} (hA : HasBochnerIntegral F A μ) (hB : HasBochnerIntegral F B μ) : A = B :=
  radstromEmb_injective (hA.2.symm.trans hB.2)

/-- Almost-everywhere congruence of `HasBochnerIntegral`. -/
theorem HasBochnerIntegral.congr_ae {F G : Ω → ClosedBoundedConvex X} {A : ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : HasBochnerIntegral F A μ) (hFG : F =ᵐ[μ] G) :
    HasBochnerIntegral G A μ := by
  have hR : (fun ω ↦ radstromEmb (F ω)) =ᵐ[μ] (fun ω ↦ radstromEmb (G ω)) :=
    hFG.mono fun _ h ↦ congrArg radstromEmb h
  exact ⟨hF.1.congr hR, (integral_congr_ae hR.symm).trans hF.2⟩

/-- $F : \Omega \to BC(X)$ is Bochner integrable if `HasBochnerIntegral F A μ` holds for some
$A$. -/
def IsBochnerIntegrable (F : Ω → ClosedBoundedConvex X) (μ : Measure Ω) : Prop :=
  ∃ A : ClosedBoundedConvex X, HasBochnerIntegral F A μ

/-- Definitional unfolding of `IsBochnerIntegrable`. -/
theorem isBochnerIntegrable_def (F : Ω → ClosedBoundedConvex X) (μ : Measure Ω) :
    IsBochnerIntegrable F μ = ∃ A : ClosedBoundedConvex X, HasBochnerIntegral F A μ := by rfl

/-- Unfolding equivalence for `IsBochnerIntegrable`. -/
theorem isBochnerIntegrable_iff {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} :
    IsBochnerIntegrable F μ ↔ ∃ A : ClosedBoundedConvex X, HasBochnerIntegral F A μ := by rfl

/-- Every Bochner-integrable multifunction has Bochner-integrable Rådström composition. -/
theorem IsBochnerIntegrable.integrable {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) : Integrable (fun ω ↦ radstromEmb (F ω)) μ :=
  let ⟨_, hA⟩ := hF; hA.1

/-- Almost-everywhere congruence for `IsBochnerIntegrable`. -/
theorem isBochnerIntegrable_congr_ae {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hFG : F =ᵐ[μ] G) : IsBochnerIntegrable F μ ↔ IsBochnerIntegrable G μ :=
  ⟨fun ⟨A, hA⟩ ↦ ⟨A, hA.congr_ae hFG⟩, fun ⟨A, hA⟩ ↦ ⟨A, hA.congr_ae hFG.symm⟩⟩

/-- On a finite measure space with complete $X$, `IsBochnerIntegrable F μ` holds iff $R \circ F$ is
Bochner integrable. -/
theorem isBochnerIntegrable_iff_integrable [CompleteSpace X] {F : Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsBochnerIntegrable F μ ↔ Integrable (fun ω ↦ radstromEmb (F ω)) μ := by
  refine ⟨IsBochnerIntegrable.integrable, fun hInt ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact ⟨0, hInt, by simp⟩
  · have h_ne_zero : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
    have h_ne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    let ν : Measure Ω := (μ Set.univ)⁻¹ • μ
    have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel h_ne_zero h_ne_top]⟩
    have hInt_ν : Integrable (fun ω ↦ radstromEmb (F ω)) ν :=
      hInt.smul_measure (ENNReal.inv_ne_top.mpr h_ne_zero)
    obtain ⟨B, hB⟩ : (∫ ω, radstromEmb (F ω) ∂ν) ∈ Set.range (radstromEmb (X := X)) :=
      Convex.integral_mem convex_range_radstromEmb isClosed_range_radstromEmb
        (Filter.Eventually.of_forall fun ω ↦ ⟨F ω, rfl⟩) hInt_ν
    let c : ℝ := μ.real Set.univ
    have hc_pos : 0 < c := ENNReal.toReal_pos h_ne_zero h_ne_top
    refine ⟨c • B, hInt, ?_⟩
    rw [radstromEmb_smul_of_nonneg hc_pos.le, hB]
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, smul_smul]
    change _ = (c * (μ Set.univ).toReal⁻¹) • ∫ ω, radstromEmb (F ω) ∂μ
    rw [show (μ Set.univ).toReal = c from rfl, mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- The Bochner integral $\int_\Omega F\, d\mu \in BC(X)$ (also denoting $E(F)$ on probability
spaces), returning `{0}` if $F$ is not Bochner integrable. -/
noncomputable def bochnerIntegral (F : Ω → ClosedBoundedConvex X) (μ : Measure Ω) :
    ClosedBoundedConvex X := by
  classical exact if h : ∃ A, HasBochnerIntegral F A μ then h.choose else 0

/-- Definitional unfolding of `bochnerIntegral`. -/
theorem bochnerIntegral_def (F : Ω → ClosedBoundedConvex X) (μ : Measure Ω) :
    bochnerIntegral F μ =
      (by classical exact if h : ∃ A, HasBochnerIntegral F A μ then h.choose else 0) := by rfl

/-- If `F` is Bochner integrable, then `bochnerIntegral F μ` satisfies `HasBochnerIntegral`. -/
theorem IsBochnerIntegrable.hasBochnerIntegral {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (h : IsBochnerIntegrable F μ) : HasBochnerIntegral F (bochnerIntegral F μ) μ := by
  have hex : ∃ A, HasBochnerIntegral F A μ := h
  rw [bochnerIntegral_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- If `HasBochnerIntegral F A μ`, then `bochnerIntegral F μ = A`. -/
theorem HasBochnerIntegral.bochnerIntegral_eq {F : Ω → ClosedBoundedConvex X}
    {A : ClosedBoundedConvex X} {μ : Measure Ω} (h : HasBochnerIntegral F A μ) :
    bochnerIntegral F μ = A :=
  (IsBochnerIntegrable.hasBochnerIntegral ⟨A, h⟩).unique h

/-- When `F` is not Bochner integrable, `bochnerIntegral F μ = 0`. -/
theorem bochnerIntegral_of_not_isBochnerIntegrable {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (h : ¬ IsBochnerIntegrable F μ) : bochnerIntegral F μ = 0 := by
  have hnot : ¬ ∃ A, HasBochnerIntegral F A μ := h
  rw [bochnerIntegral_def]
  simp only [hnot, ↓reduceDIte]

/-- `radstromEmb (bochnerIntegral F μ)` equals $\int_\Omega R(F(\omega))\, d\mu$ when integrable. -/
theorem IsBochnerIntegrable.radstromEmb_bochnerIntegral {F : Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (h : IsBochnerIntegrable F μ) :
    radstromEmb (bochnerIntegral F μ) = ∫ ω, radstromEmb (F ω) ∂μ :=
  h.hasBochnerIntegral.2.symm

/-- Unconditional Rådström identity `radstromEmb (bochnerIntegral F μ) = ∫ ω, radstromEmb (F ω) ∂μ`
on finite measure spaces with complete $X$. -/
theorem radstromEmb_bochnerIntegral [CompleteSpace X] (F : Ω → ClosedBoundedConvex X)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    radstromEmb (bochnerIntegral F μ) = ∫ ω, radstromEmb (F ω) ∂μ := by
  by_cases h : IsBochnerIntegrable F μ
  · exact h.radstromEmb_bochnerIntegral
  · have hnot : ¬ Integrable (fun ω ↦ radstromEmb (F ω)) μ :=
      fun hI ↦ h (isBochnerIntegrable_iff_integrable.mpr hI)
    rw [bochnerIntegral_of_not_isBochnerIntegrable h, radstromEmb_zero, integral_undef hnot]

/-- Evaluating an integrable multifunction at $x^* \in S_{X^*}$ commutes with integration. -/
theorem IsBochnerIntegrable.integral_radstromEmb_apply {F : Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : IsBochnerIntegrable F μ)
    (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    Integrable (fun ω ↦ radstromEmb (F ω) xStar) μ ∧
      ∫ ω, radstromEmb (F ω) xStar ∂μ = radstromEmb (bochnerIntegral F μ) xStar := by
  refine ⟨(BoundedContinuousFunction.evalCLM ℝ xStar).integrable_comp hF.integrable, ?_⟩
  simpa only [BoundedContinuousFunction.evalCLM_apply, ← hF.radstromEmb_bochnerIntegral] using
    (BoundedContinuousFunction.evalCLM ℝ xStar).integral_comp_comm hF.integrable

/-- Monotonicity of `bochnerIntegral` under $\mu$-a.e. subset inclusion. -/
theorem bochnerIntegral_mono {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) (hG : IsBochnerIntegrable G μ) (hle : ∀ᵐ ω ∂μ, F ω ≤ G ω) :
    bochnerIntegral F μ ≤ bochnerIntegral G μ := by
  rw [le_iff_radstromEmb_le]
  intro xStar
  change radstromEmb (bochnerIntegral F μ) xStar ≤ radstromEmb (bochnerIntegral G μ) xStar
  rw [← (hF.integral_radstromEmb_apply xStar).2, ← (hG.integral_radstromEmb_apply xStar).2]
  exact integral_mono_ae (hF.integral_radstromEmb_apply xStar).1
    (hG.integral_radstromEmb_apply xStar).1
    (hle.mono fun ω hω ↦ (le_iff_radstromEmb_le.mp hω) xStar)

/-- Almost-everywhere congruence of `bochnerIntegral`. -/
theorem bochnerIntegral_congr_ae {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hFG : F =ᵐ[μ] G) : bochnerIntegral F μ = bochnerIntegral G μ := by
  by_cases hF : IsBochnerIntegrable F μ
  · exact ((hF.hasBochnerIntegral).congr_ae hFG).bochnerIntegral_eq.symm
  · have hG : ¬ IsBochnerIntegrable G μ := fun h ↦ hF ((isBochnerIntegrable_congr_ae hFG).mpr h)
    rw [bochnerIntegral_of_not_isBochnerIntegrable hF,
      bochnerIntegral_of_not_isBochnerIntegrable hG]

/-- Integrating against the zero measure yields `{0}`. -/
@[simp]
theorem bochnerIntegral_zero_measure (F : Ω → ClosedBoundedConvex X) :
    bochnerIntegral F (0 : Measure Ω) = 0 :=
  HasBochnerIntegral.bochnerIntegral_eq ⟨integrable_zero_measure, by simp⟩

/-- Integrating the constant `{0}` multifunction yields `{0}`. -/
@[simp]
theorem bochnerIntegral_zero (μ : Measure Ω) :
    bochnerIntegral (fun _ ↦ (0 : ClosedBoundedConvex X)) μ = 0 :=
  HasBochnerIntegral.bochnerIntegral_eq
    ⟨by simpa only [radstromEmb_zero, ← Pi.zero_def] using
      integrable_zero Ω (RadstromSpace X) μ, by simp⟩

/-- Integrating a constant set `U` on a finite measure space gives `(μ.real Set.univ) • U`. -/
theorem hasBochnerIntegral_const (U : ClosedBoundedConvex X) (μ : Measure Ω) [IsFiniteMeasure μ] :
    HasBochnerIntegral (fun _ ↦ U) ((μ.real Set.univ) • U) μ :=
  ⟨integrable_const (radstromEmb U),
    by rw [integral_const, radstromEmb_smul_of_nonneg measureReal_nonneg]⟩

/-- Mathematical expectation of a constant random set `U` on a probability space equals `U`. -/
@[simp]
theorem bochnerIntegral_const (U : ClosedBoundedConvex X) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : bochnerIntegral (fun _ ↦ U) μ = U := by
  simpa only [probReal_univ, one_smul] using (hasBochnerIntegral_const U μ).bochnerIntegral_eq

/-- Additivity of `HasBochnerIntegral` under closure-Minkowski addition. -/
theorem HasBochnerIntegral.add {F G : Ω → ClosedBoundedConvex X} {A B : ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : HasBochnerIntegral F A μ) (hG : HasBochnerIntegral G B μ) :
    HasBochnerIntegral (fun ω ↦ F ω + G ω) (A + B) μ := by
  refine ⟨?_, ?_⟩
  · have hsum := hF.1.add hG.1
    convert hsum using 1
    funext ω
    exact radstromEmb_add (F ω) (G ω)
  · simp only [radstromEmb_add]
    rw [integral_add hF.1 hG.1, hF.2, hG.2]

/-- Closure-Minkowski sum of Bochner-integrable multifunctions is Bochner integrable. -/
theorem IsBochnerIntegrable.add {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) (hG : IsBochnerIntegrable G μ) :
    IsBochnerIntegrable (fun ω ↦ F ω + G ω) μ :=
  ⟨_, hF.hasBochnerIntegral.add hG.hasBochnerIntegral⟩

/-- Additivity of `bochnerIntegral` for Bochner-integrable multifunctions. -/
theorem bochnerIntegral_add {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) (hG : IsBochnerIntegrable G μ) :
    bochnerIntegral (fun ω ↦ F ω + G ω) μ = bochnerIntegral F μ + bochnerIntegral G μ :=
  (hF.hasBochnerIntegral.add hG.hasBochnerIntegral).bochnerIntegral_eq

/-- Finite closure-Minkowski sum of Bochner-integrable multifunctions is Bochner integrable. -/
theorem IsBochnerIntegrable.finset_sum {s : Finset ι} {F : ι → Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : ∀ i ∈ s, IsBochnerIntegrable (F i) μ) :
    IsBochnerIntegrable (fun ω ↦ ∑ i ∈ s, F i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simpa only [Finset.sum_empty, radstromEmb_zero, ← Pi.zero_def] using
      integrable_zero Ω (RadstromSpace X) μ, by simp⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hF a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- `bochnerIntegral` commutes with finite closure-Minkowski sums. -/
theorem bochnerIntegral_finset_sum {s : Finset ι} {F : ι → Ω → ClosedBoundedConvex X}
    {μ : Measure Ω} (hF : ∀ i ∈ s, IsBochnerIntegrable (F i) μ) :
    bochnerIntegral (fun ω ↦ ∑ i ∈ s, F i ω) μ = ∑ i ∈ s, bochnerIntegral (F i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 : IsBochnerIntegrable (fun ω ↦ ∑ i ∈ s, F i ω) μ :=
      IsBochnerIntegrable.finset_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [bochnerIntegral_add h1 h2, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Compatibility of `HasBochnerIntegral` with nonnegative scalar dilation (`0 ≤ c`). -/
theorem HasBochnerIntegral.smul_of_nonneg {F : Ω → ClosedBoundedConvex X}
    {A : ClosedBoundedConvex X} {μ : Measure Ω} {c : ℝ} (hc : 0 ≤ c)
    (hF : HasBochnerIntegral F A μ) : HasBochnerIntegral (fun ω ↦ c • F ω) (c • A) μ := by
  refine ⟨?_, ?_⟩
  · have hsm := hF.1.smul c
    convert hsm using 1
    funext ω
    exact radstromEmb_smul_of_nonneg hc (F ω)
  · simp only [radstromEmb_smul_of_nonneg hc, integral_smul, hF.2]

/-- Nonnegative scalar dilation preserves `IsBochnerIntegrable`. -/
theorem IsBochnerIntegrable.smul_of_nonneg {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    {c : ℝ} (hc : 0 ≤ c) (hF : IsBochnerIntegrable F μ) :
    IsBochnerIntegrable (fun ω ↦ c • F ω) μ :=
  ⟨_, hF.hasBochnerIntegral.smul_of_nonneg hc⟩

/-- `bochnerIntegral` commutes unconditionally with nonnegative real scalar dilation (`0 ≤ c`). -/
theorem bochnerIntegral_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (F : Ω → ClosedBoundedConvex X)
    (μ : Measure Ω) : bochnerIntegral (fun ω ↦ c • F ω) μ = c • bochnerIntegral F μ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_smul_closedBoundedConvex, bochnerIntegral_zero]
  · by_cases hF : IsBochnerIntegrable F μ
    · exact (hF.hasBochnerIntegral.smul_of_nonneg hc).bochnerIntegral_eq
    · have hnot : ¬ IsBochnerIntegrable (fun ω ↦ c • F ω) μ := fun hcF ↦
        hF (by simpa only [inv_smul_smul₀ hc_pos.ne'] using hcF.smul_of_nonneg (inv_nonneg.mpr hc))
      rw [bochnerIntegral_of_not_isBochnerIntegrable hnot,
        bochnerIntegral_of_not_isBochnerIntegrable hF, smul_zero]

/-- Bochner integral of an a.e.-nonnegative integrable scalar function multiplying `V`. -/
theorem hasBochnerIntegral_smul_const_of_nonneg {ψ : Ω → ℝ} {μ : Measure Ω}
    (hψ : Integrable ψ μ) (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ ψ ω) (V : ClosedBoundedConvex X) :
    HasBochnerIntegral (fun ω ↦ ψ ω • V) ((∫ ω, ψ ω ∂μ) • V) μ := by
  have hae : (fun ω ↦ radstromEmb (ψ ω • V)) =ᵐ[μ] (fun ω ↦ ψ ω • radstromEmb V) :=
    hnonneg.mono fun ω hω ↦ radstromEmb_smul_of_nonneg hω V
  refine ⟨(hψ.smul_const (radstromEmb V)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_smul_const,
    radstromEmb_smul_of_nonneg (integral_nonneg_of_ae hnonneg)]

/-- `bochnerIntegral` of `ω ↦ ψ ω • V` for an integrable a.e.-nonnegative scalar function `ψ`. -/
theorem bochnerIntegral_smul_const_of_nonneg {ψ : Ω → ℝ} {μ : Measure Ω}
    (hψ : Integrable ψ μ) (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ ψ ω) (V : ClosedBoundedConvex X) :
    bochnerIntegral (fun ω ↦ ψ ω • V) μ = (∫ ω, ψ ω ∂μ) • V :=
  (hasBochnerIntegral_smul_const_of_nonneg hψ hnonneg V).bochnerIntegral_eq

/-- Continuous linear operators commute with `HasBochnerIntegral`. -/
theorem HasBochnerIntegral.map (T : X →L[ℝ] Y) {F : Ω → ClosedBoundedConvex X}
    {A : ClosedBoundedConvex X} {μ : Measure Ω} (hF : HasBochnerIntegral F A μ) :
    HasBochnerIntegral (fun ω ↦ (F ω).map T) (A.map T) μ := by
  refine ⟨by simpa only [radstromPushforwardL_radstromEmb] using
    (radstromPushforwardL T).integrable_comp hF.1, ?_⟩
  calc
    ∫ ω, radstromEmb ((F ω).map T) ∂μ
      = ∫ ω, radstromPushforwardL T (radstromEmb (F ω)) ∂μ := by
          simp only [radstromPushforwardL_radstromEmb]
    _ = radstromPushforwardL T (∫ ω, radstromEmb (F ω) ∂μ) :=
          (radstromPushforwardL T).integral_comp_comm hF.1
    _ = radstromEmb (A.map T) := by rw [hF.2, radstromPushforwardL_radstromEmb]

/-- Continuous linear pushforward preserves `IsBochnerIntegrable`. -/
theorem IsBochnerIntegrable.map (T : X →L[ℝ] Y) {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) : IsBochnerIntegrable (fun ω ↦ (F ω).map T) μ :=
  ⟨_, hF.hasBochnerIntegral.map T⟩

/-- Continuous linear operators commute with `bochnerIntegral`. -/
theorem bochnerIntegral_map (T : X →L[ℝ] Y) {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) :
    bochnerIntegral (fun ω ↦ (F ω).map T) μ = (bochnerIntegral F μ).map T :=
  (hF.hasBochnerIntegral.map T).bochnerIntegral_eq

/-- Singleton multifunction `ω ↦ {φ ω}` of an integrable `φ : Ω → X` has integral `{∫ φ dμ}`. -/
theorem hasBochnerIntegral_singleton [CompleteSpace X] {φ : Ω → X} {μ : Measure Ω}
    (hφ : Integrable φ μ) :
    HasBochnerIntegral (fun ω ↦ ClosedBoundedConvex.singleton (φ ω))
      (ClosedBoundedConvex.singleton (∫ ω, φ ω ∂μ)) μ :=
  ⟨by simpa only [radstromEmb_singleton] using (singletonToRadstromL X).integrable_comp hφ,
    by simp only [radstromEmb_singleton]; exact (singletonToRadstromL X).integral_comp_comm hφ⟩

/-- `bochnerIntegral` of a singleton multifunction `ω ↦ {φ ω}` equals `{∫ ω, φ ω ∂μ}`. -/
theorem bochnerIntegral_singleton [CompleteSpace X] {φ : Ω → X} {μ : Measure Ω}
    (hφ : Integrable φ μ) :
    bochnerIntegral (fun ω ↦ ClosedBoundedConvex.singleton (φ ω)) μ =
      ClosedBoundedConvex.singleton (∫ ω, φ ω ∂μ) :=
  (hasBochnerIntegral_singleton hφ).bochnerIntegral_eq

/-- Norm inequality `normSet (bochnerIntegral F μ) ≤ ∫ ω, normSet (F ω) ∂μ`. -/
theorem normSet_bochnerIntegral_le {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) :
    ClosedBoundedConvex.normSet (bochnerIntegral F μ : Set X) ≤
      ∫ ω, ClosedBoundedConvex.normSet (F ω : Set X) ∂μ := by
  rw [← norm_radstromEmb, hF.radstromEmb_bochnerIntegral]
  simpa only [norm_radstromEmb] using norm_integral_le_integral_norm (fun ω ↦ radstromEmb (F ω))

/-- Hausdorff distance inequality `dist (bochnerIntegral F μ) (bochnerIntegral G μ) ≤ ∫ dist`. -/
theorem dist_bochnerIntegral_le {F G : Ω → ClosedBoundedConvex X} {μ : Measure Ω}
    (hF : IsBochnerIntegrable F μ) (hG : IsBochnerIntegrable G μ) :
    dist (bochnerIntegral F μ) (bochnerIntegral G μ) ≤ ∫ ω, dist (F ω) (G ω) ∂μ := by
  rw [← norm_radstromEmb_sub, hF.radstromEmb_bochnerIntegral, hG.radstromEmb_bochnerIntegral,
    ← integral_sub hF.integrable hG.integrable]
  simpa only [norm_radstromEmb_sub] using
    norm_integral_le_integral_norm (fun ω ↦ radstromEmb (F ω) - radstromEmb (G ω))

/-- A multifunction $F : \Omega \to BC(X)$ is a *simple multifunction* if it equals a finite sum
$\sum_{i=1}^n \mathbf{1}_{\Delta_i}(\omega) U_i$ with measurable $\Delta_i$ and $U_i \in BC(X)$. -/
def IsSimpleMultifunction (F : Ω → ClosedBoundedConvex X) : Prop :=
  ∃ (n : ℕ) (U : Fin n → ClosedBoundedConvex X) (Δ : Fin n → Set Ω),
    (∀ i, MeasurableSet (Δ i)) ∧
      ∀ ω, F ω = ∑ i : Fin n, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i

/-- Definitional unfolding of `IsSimpleMultifunction`. -/
theorem isSimpleMultifunction_def (F : Ω → ClosedBoundedConvex X) :
    IsSimpleMultifunction F =
      ∃ (n : ℕ) (U : Fin n → ClosedBoundedConvex X) (Δ : Fin n → Set Ω),
        (∀ i, MeasurableSet (Δ i)) ∧
          ∀ ω, F ω = ∑ i : Fin n, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i := by rfl

/-- Characterization of simple multifunctions via finite range and measurable singleton fibers. -/
theorem isSimpleMultifunction_iff_finite_range (F : Ω → ClosedBoundedConvex X) :
    IsSimpleMultifunction F ↔
      (Set.range F).Finite ∧ ∀ U : ClosedBoundedConvex X, MeasurableSet (F ⁻¹' {U}) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨n, U, Δ, hΔ, hF⟩
    let V : Finset (Fin n) → ClosedBoundedConvex X := fun S ↦ ∑ i ∈ S, U i
    let E : Finset (Fin n) → Set Ω := fun S ↦ (⋂ i ∈ S, Δ i) ∩ (⋂ i ∈ Sᶜ, (Δ i)ᶜ)
    have hE_meas : ∀ S : Finset (Fin n), MeasurableSet (E S) := fun S ↦
      (Finset.measurableSet_biInter S fun i _ ↦ hΔ i).inter
        (Finset.measurableSet_biInter Sᶜ fun i _ ↦ (hΔ i).compl)
    have hF_eq : ∀ ω, F ω = V (Finset.univ.filter fun i ↦ ω ∈ Δ i) := fun ω ↦ by
      rw [hF ω]; simp only [V, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : ω ∈ Δ i <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, zero_smul_closedBoundedConvex, hi]
    have hrange : (Set.range F).Finite :=
      (Set.finite_range V).subset fun _ ⟨ω, hω⟩ ↦
        ⟨Finset.univ.filter fun i ↦ ω ∈ Δ i, (hF_eq ω).symm.trans hω⟩
    refine ⟨hrange, fun W ↦ ?_⟩
    have hpre : F ⁻¹' {W} = ⋃ S ∈ Finset.univ.filter (fun S ↦ V S = W), E S := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hW ↦ ⟨Finset.univ.filter (fun i ↦ ω ∈ Δ i), (hF_eq ω).symm.trans hW, ?_⟩, ?_⟩
      · simp only [E, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_compl,
          Finset.mem_univ, true_and, Set.mem_compl_iff]
        exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
      · rintro ⟨S, rfl, hmem⟩
        have hS : Finset.univ.filter (fun i ↦ ω ∈ Δ i) = S := by
          ext i
          simp only [E, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
            Set.mem_compl_iff] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hω ↦ by_contra fun hnS ↦ hmem.2 i hnS hω, fun hiS ↦ hmem.1 i hiS⟩
        rw [hF_eq ω, hS]
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun S _ ↦ hE_meas S
  · rintro ⟨hfin, hmeas⟩
    let s := hfin.toFinset
    let e := s.equivFin.symm
    refine ⟨s.card, fun i ↦ (e i).1, fun i ↦ F ⁻¹' {(e i).1}, fun i ↦ hmeas _, fun ω ↦ ?_⟩
    have hmem : F ω ∈ s := hfin.mem_toFinset.mpr ⟨ω, rfl⟩
    let i₀ : Fin s.card := s.equivFin ⟨F ω, hmem⟩
    have hi₀ : (e i₀).1 = F ω := by simp [e, i₀]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      have h_out : ω ∉ F ⁻¹' {(e i).1} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hi₀]
        exact fun hval ↦ hne (e.injective (Subtype.ext hval.symm))
      simp [Set.indicator_of_notMem h_out, zero_smul_closedBoundedConvex]
    · intro habs; exact absurd (Finset.mem_univ i₀) habs

/-- Bochner integral of $\sum_{i \in s} \mathbf{1}_{\Delta_i} U_i$ equals
$\sum_{i \in s} \mu(\Delta_i) U_i$. -/
theorem hasBochnerIntegral_finset_sum_indicator (s : Finset ι) (U : ι → ClosedBoundedConvex X)
    {Δ : ι → Set Ω} (hΔ : ∀ i ∈ s, MeasurableSet (Δ i)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    HasBochnerIntegral
      (fun ω ↦ ∑ i ∈ s, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i)
      (∑ i ∈ s, (μ.real (Δ i)) • U i) μ := by
  have hterm : ∀ i ∈ s,
      HasBochnerIntegral (fun ω ↦ ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i)
        ((μ.real (Δ i)) • U i) μ := fun i hi ↦ by
    have h_int : Integrable ((Δ i).indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hΔ i hi)
    have h_nn : ∀ᵐ ω ∂μ, 0 ≤ (Δ i).indicator (fun _ : Ω ↦ (1 : ℝ)) ω :=
      Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have h_eq : ∫ ω, (Δ i).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂μ = μ.real (Δ i) := by
      rw [integral_indicator (hΔ i hi), setIntegral_const, smul_eq_mul, mul_one]
    simpa only [h_eq] using hasBochnerIntegral_smul_const_of_nonneg h_int h_nn (U i)
  have hsum : IsBochnerIntegrable
      (fun ω ↦ ∑ i ∈ s, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i) μ :=
    IsBochnerIntegrable.finset_sum fun i hi ↦ ⟨_, hterm i hi⟩
  have heq : bochnerIntegral
      (fun ω ↦ ∑ i ∈ s, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i) μ =
      ∑ i ∈ s, (μ.real (Δ i)) • U i := by
    rw [bochnerIntegral_finset_sum fun i hi ↦ ⟨_, hterm i hi⟩]
    exact Finset.sum_congr rfl fun i hi ↦ (hterm i hi).bochnerIntegral_eq
  exact heq ▸ hsum.hasBochnerIntegral

/-- `bochnerIntegral` of an explicit indicator-sum simple multifunction. -/
theorem bochnerIntegral_finset_sum_indicator (s : Finset ι) (U : ι → ClosedBoundedConvex X)
    {Δ : ι → Set Ω} (hΔ : ∀ i ∈ s, MeasurableSet (Δ i)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    bochnerIntegral (fun ω ↦ ∑ i ∈ s, ((Δ i).indicator (fun _ ↦ (1 : ℝ)) ω) • U i) μ =
      ∑ i ∈ s, (μ.real (Δ i)) • U i :=
  (hasBochnerIntegral_finset_sum_indicator s U hΔ μ).bochnerIntegral_eq

/-- Every simple multifunction is Bochner integrable on any finite measure space. -/
theorem IsSimpleMultifunction.isBochnerIntegrable {F : Ω → ClosedBoundedConvex X}
    (hF : IsSimpleMultifunction F) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsBochnerIntegrable F μ := by
  obtain ⟨n, U, Δ, hΔ, hFeq⟩ := hF
  exact ⟨_, (hasBochnerIntegral_finset_sum_indicator Finset.univ U (fun i _ ↦ hΔ i) μ).congr_ae
    (Filter.Eventually.of_forall fun ω ↦ (hFeq ω).symm)⟩

/-- Fiber-sum formula for the Bochner integral of a simple multifunction. -/
theorem IsSimpleMultifunction.bochnerIntegral_eq_sum {F : Ω → ClosedBoundedConvex X}
    (hF : IsSimpleMultifunction F) (μ : Measure Ω) [IsFiniteMeasure μ] :
    bochnerIntegral F μ =
      ∑ U ∈ ((isSimpleMultifunction_iff_finite_range F).mp hF).1.toFinset,
        (μ.real (F ⁻¹' {U})) • U := by
  classical
  obtain ⟨hfin, hmeas⟩ := (isSimpleMultifunction_iff_finite_range F).mp hF
  let s := hfin.toFinset
  have h_pt : ∀ ω, F ω = ∑ U ∈ s, ((F ⁻¹' {U}).indicator (fun _ ↦ (1 : ℝ)) ω) • U := fun ω ↦ by
    have hmem : F ω ∈ s := hfin.mem_toFinset.mpr ⟨ω, rfl⟩
    rw [Finset.sum_eq_single (F ω)]
    · simp
    · intro U _ hne
      have hout : ω ∉ F ⁻¹' {U} := fun h ↦ hne h.symm
      rw [Set.indicator_of_notMem hout, zero_smul_closedBoundedConvex]
    · intro habs; exact absurd hmem habs
  rw [bochnerIntegral_congr_ae (Filter.Eventually.of_forall h_pt)]
  exact bochnerIntegral_finset_sum_indicator s id (fun U _ ↦ hmeas U) μ

/-- **Strong simple-multifunction approximation**: any Bochner-integrable multifunction $F$ into a
normed space $X$ on a finite measure space admits simple multifunctions $F_n$ with
$\|F_n(\omega)\| \le 2 \|F(\omega)\|$, $F_n \to F$ $\mu$-a.e., and $\int F_n\, d\mu \to \int F\,
d\mu$. -/
theorem IsBochnerIntegrable.exists_simple_approx_tendsto_bochnerIntegral
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hF : IsBochnerIntegrable F μ) :
    ∃ F_seq : ℕ → Ω → ClosedBoundedConvex X,
      (∀ n, IsSimpleMultifunction (F_seq n)) ∧
      (∀ n ω, ClosedBoundedConvex.normSet (F_seq n ω : Set X) ≤
        2 * ClosedBoundedConvex.normSet (F ω : Set X)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ F_seq n ω) atTop (𝓝 (F ω))) ∧
      Tendsto (fun n ↦ bochnerIntegral (F_seq n) μ) atTop (𝓝 (bochnerIntegral F μ)) := by
  classical
  let mC : MeasurableSpace (ClosedBoundedConvex X) := borel (ClosedBoundedConvex X)
  have : BorelSpace (ClosedBoundedConvex X) := ⟨rfl⟩
  let _ : MeasurableSpace (RadstromSpace X) := borel (RadstromSpace X)
  have : BorelSpace (RadstromSpace X) := ⟨rfl⟩
  have hInt := hF.integrable
  let g := hInt.aestronglyMeasurable.mk (fun ω ↦ radstromEmb (F ω))
  have hg_sm : StronglyMeasurable g := hInt.aestronglyMeasurable.stronglyMeasurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hInt.aestronglyMeasurable.ae_eq_mk)
  let F₀ : Ω → ClosedBoundedConvex X := fun ω ↦ if ω ∈ N then 0 else F ω
  have hRF₀_eq : (fun ω ↦ radstromEmb (F₀ ω)) = Nᶜ.indicator g := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [F₀, hω]
    · simp [F₀, hω, show radstromEmb (F ω) = g ω from by_contra fun hne ↦ hω (hN_sub hne)]
  have hRF₀_sm : StronglyMeasurable (fun ω ↦ radstromEmb (F₀ ω)) :=
    hRF₀_eq ▸ hg_sm.indicator hN_meas.compl
  have h_meas_C : Measurable F₀ := by
    have h_meas_Z : Measurable (fun ω ↦ radstromEmb (F₀ ω)) := hRF₀_sm.measurable
    change @Measurable Ω (ClosedBoundedConvex X) _ (borel (ClosedBoundedConvex X)) F₀
    rw [borel_closedBoundedConvex_eq_comap_radstromEmb, measurable_iff_comap_le,
      MeasurableSpace.comap_comp]
    exact h_meas_Z.comap_le
  let S : Set (ClosedBoundedConvex X) := Set.range F₀ ∪ {0}
  have hS_sep : TopologicalSpace.SeparableSpace S := by
    have h_im_sep : TopologicalSpace.IsSeparable (radstromEmb '' S) := by
      have hSZ : radstromEmb '' S = Set.range (fun ω ↦ radstromEmb (F₀ ω)) ∪ {0} := by
        ext z; simp only [S, Set.image_union, Set.image_singleton, radstromEmb_zero,
          Set.mem_union, Set.mem_image, Set.mem_range]; aesop
      rw [hSZ]
      exact hRF₀_sm.isSeparable_range.union (Set.finite_singleton 0).isSeparable
    obtain ⟨t, hts, htc, hst⟩ := h_im_sep.exists_countable_dense_subset
    have hS_isSep : TopologicalSpace.IsSeparable S := by
      refine ⟨radstromEmb ⁻¹' t, htc.preimage radstromEmb_injective, fun a ha ↦ ?_⟩
      have him : radstromEmb '' (radstromEmb ⁻¹' t) = t :=
        Set.image_preimage_eq_of_subset (hts.trans (Set.image_subset_range _ _))
      rw [isometry_radstromEmb.isEmbedding.closure_eq_preimage_closure_image, him]
      exact hst ⟨a, ha, rfl⟩
    exact hS_isSep.separableSpace
  have h0S : (0 : ClosedBoundedConvex X) ∈ S := Set.mem_union_right _ (Set.mem_singleton 0)
  let sf : ℕ → SimpleFunc Ω (ClosedBoundedConvex X) :=
    fun n ↦ SimpleFunc.approxOn F₀ h_meas_C S 0 h0S n
  let F_seq : ℕ → Ω → ClosedBoundedConvex X := fun n ω ↦ sf n ω
  have hF_simple : ∀ n, IsSimpleMultifunction (F_seq n) := fun n ↦
    (isSimpleMultifunction_iff_finite_range _).mpr
      ⟨(sf n).finite_range, fun U ↦ (sf n).measurableSet_preimage {U}⟩
  have hF_bound : ∀ n ω, ClosedBoundedConvex.normSet (F_seq n ω : Set X) ≤
      2 * ClosedBoundedConvex.normSet (F ω : Set X) := fun n ω ↦ by
    dsimp only [F_seq, sf]
    have hed := SimpleFunc.edist_approxOn_y0_le h_meas_C h0S ω n
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg dist_nonneg),
      dist_zero_left_eq_normSet, dist_zero_left_eq_normSet, ← two_mul] at hed
    refine hed.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    dsimp only [F₀]; split_ifs
    · rw [ClosedBoundedConvex.coe_zero, normSet_zero_set]
      exact ClosedBoundedConvex.normSet_nonneg (F ω).nonempty (F ω).isBounded
    · exact le_rfl
  have hF_ae_eq : F₀ =ᵐ[μ] F := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun ω hne ↦ by_contra fun hnotN ↦ hne (by simp [F₀, hnotN])) hN_null
  have hF_tendsto_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F_seq n ω) atTop (𝓝 (F ω)) :=
    hF_ae_eq.mono fun ω hω ↦ hω ▸ SimpleFunc.tendsto_approxOn h_meas_C h0S
      (subset_closure (Set.mem_union_left _ (Set.mem_range_self ω)))
  have hInt_tendsto :
      Tendsto (fun n ↦ bochnerIntegral (F_seq n) μ) atTop (𝓝 (bochnerIntegral F μ)) := by
    have h_eq : (fun n ↦ radstromEmb (bochnerIntegral (F_seq n) μ)) =
        fun n ↦ ∫ ω, radstromEmb (F_seq n ω) ∂μ :=
      funext fun n ↦ ((hF_simple n).isBochnerIntegrable μ).radstromEmb_bochnerIntegral
    rw [isometry_radstromEmb.isEmbedding.tendsto_nhds_iff]
    change Tendsto (fun n ↦ radstromEmb (bochnerIntegral (F_seq n) μ)) atTop
      (𝓝 (radstromEmb (bochnerIntegral F μ)))
    rw [h_eq, hF.radstromEmb_bochnerIntegral]
    exact tendsto_integral_of_dominated_convergence
      (fun ω ↦ 2 * ‖radstromEmb (F ω)‖)
      (fun n ↦ ((hF_simple n).isBochnerIntegrable μ).integrable.aestronglyMeasurable)
      (hInt.norm.const_mul 2)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦
        by simpa only [norm_radstromEmb] using hF_bound n ω)
      (hF_tendsto_ae.mono fun ω hω ↦ isometry_radstromEmb.continuous.continuousAt.tendsto.comp hω)
  exact ⟨F_seq, hF_simple, hF_bound, hF_tendsto_ae, hInt_tendsto⟩

/-- **Decoded characterization of Bochner integrability**: on a finite measure space with complete
$X$, $F : \Omega \to BC(X)$ is Bochner integrable iff $\omega \mapsto \|F(\omega)\|$ admits an
integrable majorant and simple multifunctions converge $\mu$-a.e. to $F$. -/
theorem isBochnerIntegrable_iff_exists_simple_approx [CompleteSpace X]
    {F : Ω → ClosedBoundedConvex X} {μ : Measure Ω} [IsFiniteMeasure μ] :
    IsBochnerIntegrable F μ ↔
      (∃ g : Ω → ℝ, Integrable g μ ∧
        ∀ᵐ ω ∂μ, ClosedBoundedConvex.normSet (F ω : Set X) ≤ g ω) ∧
      (∃ F_seq : ℕ → Ω → ClosedBoundedConvex X,
        (∀ n, IsSimpleMultifunction (F_seq n)) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ F_seq n ω) atTop (𝓝 (F ω))) := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain ⟨F_seq, h_simp, _, h_ae, _⟩ := hF.exists_simple_approx_tendsto_bochnerIntegral
    exact ⟨⟨fun ω ↦ ‖radstromEmb (F ω)‖, hF.integrable.norm,
      Filter.Eventually.of_forall fun ω ↦ by simp [norm_radstromEmb]⟩, ⟨F_seq, h_simp, h_ae⟩⟩
  · rintro ⟨⟨g, hg_int, hg_bound⟩, ⟨F_seq, h_simp, h_ae⟩⟩
    rw [isBochnerIntegrable_iff_integrable]
    have haesm : AEStronglyMeasurable (fun ω ↦ radstromEmb (F ω)) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ ((h_simp n).isBochnerIntegrable μ).integrable.aestronglyMeasurable)
        (h_ae.mono fun ω hω ↦ isometry_radstromEmb.continuous.continuousAt.tendsto.comp hω)
    refine hg_int.mono' haesm ?_
    filter_upwards [hg_bound] with ω hω
    simpa only [norm_radstromEmb] using hω

end BochnerIntegral

end Papers.arxiv_2410_04832
