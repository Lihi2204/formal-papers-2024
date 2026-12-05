module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.MDPSetup
public import PaperLib.Probability.SublinearExpectation.Duality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coherent Risk Dual Representations and Measure-Theoretic Leibniz Calculus (`arXiv:2405.14749v3`)

Formalization of static coherent risk dual representations and dominated integral differentiation
supporting Yu, Xiao, and Ying (`arXiv:2405.14749v3`, Section 2.2, `root.tex:195–205`, and
Remark 3, `remark:Categorical-other`, `root.tex:474–482`), proved under standard Lean axioms:

1. **Coherent risk dual representation**: coherence of density-envelope risk functionals on bounded
   measurable random variables and `Lp ℝ ∞ μ₀`, exact finite-space `iff` characterization over
   closed bounded convex Radon–Nikodym envelopes, and general ordered-space sublinear-envelope
   duality.
2. **Measure-theoretic Leibniz differentiation**: dominated differentiation under the integral sign
   on open subsets of `ℝ` (proving `AEStronglyMeasurable` automatically via difference quotients),
   its normed-space Fréchet lift, and `PdfGradientBound` measurability, Lipschitz, and induced-law
   properties.
3. **Concrete non-degenerate witnesses**: instantiation of
   `isCoherentRiskMeasure_iff_dualEnvelope_fintype` and `hasDerivAt_integral_of_open_dominated` on
   `concretePdfGradientBound` and `concreteRiskEnvelopeSpec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Coherent Risk Dual Representation (Section 2.2, `root.tex:195–205`) -/

section DualRepresentation

/-- Density-normalized Radon–Nikodym weight simplex (for `remark:Categorical-other`,
`root.tex:474–482`). -/
def densitySimplex {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) (f_Z : Ω → ℝ) :
    Set (Ω → ℝ) :=
  {ξ | Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧ ∫ ω, ξ ω * f_Z ω ∂μ₀ = 1}

/-- Membership characterization for `densitySimplex`. -/
@[simp, grind =]
lemma mem_densitySimplex_iff {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω} {f_Z ξ : Ω → ℝ} :
    ξ ∈ densitySimplex μ₀ f_Z ↔
      Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧ ∫ ω, ξ ω * f_Z ω ∂μ₀ = 1 := by rfl

/-- Worst-case `ξ`-weighted expectation `sup_{ξ ∈ U} ∫ ξ f_Z Z dμ₀` (coherent risk dual). -/
def densityEnvelopeRisk {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) (f_Z : Ω → ℝ)
    (U : Set (Ω → ℝ)) (Z : Ω → ℝ) : ℝ :=
  sSup ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀) '' U)

/-- Pointwise evaluation of `densityEnvelopeRisk`. -/
@[simp, grind =]
lemma densityEnvelopeRisk_apply {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) (f_Z : Ω → ℝ)
    (U : Set (Ω → ℝ)) (Z : Ω → ℝ) :
    densityEnvelopeRisk μ₀ f_Z U Z =
      sSup ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀) '' U) := by rfl

/-- `densityEnvelopeRisk` respects `μ₀`-a.e. equality of random variables. -/
theorem densityEnvelopeRisk_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {f_Z : Ω → ℝ} {U : Set (Ω → ℝ)} {X Y : Ω → ℝ} (hXY : X =ᵐ[μ₀] Y) :
    densityEnvelopeRisk μ₀ f_Z U X = densityEnvelopeRisk μ₀ f_Z U Y := by
  rw [densityEnvelopeRisk_apply, densityEnvelopeRisk_apply]; congr 1; ext v
  simp only [Set.mem_image]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [integral_congr_ae (hXY.mono fun ω hω ↦ by rw [hω])]

/-- Bundled density-envelope risk functional on `Lp ℝ ∞ μ₀`. -/
def lpTopDensityEnvelopeRisk {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) (f_Z : Ω → ℝ)
    (U : Set (Ω → ℝ)) (Z : Lp ℝ ∞ μ₀) : ℝ :=
  densityEnvelopeRisk μ₀ f_Z U Z

/-- Pointwise evaluation of `lpTopDensityEnvelopeRisk`. -/
@[grind =]
lemma lpTopDensityEnvelopeRisk_apply {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    (f_Z : Ω → ℝ) (U : Set (Ω → ℝ)) (Z : Lp ℝ ∞ μ₀) :
    lpTopDensityEnvelopeRisk μ₀ f_Z U Z = densityEnvelopeRisk μ₀ f_Z U Z := by rfl

private lemma integrable_mul_of_mem_densitySimplex {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {f_Z ξ Z : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f_Z ω)
    (hξ : ξ ∈ densitySimplex μ₀ f_Z) (hZ_meas : AEStronglyMeasurable Z μ₀)
    {M : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ M) :
    Integrable (fun ω ↦ ξ ω * f_Z ω * Z ω) μ₀ ∧
      |∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀| ≤ max M 0 := by
  have hξf_int := integrable_of_integral_eq_one hξ.2.2
  have hξf_nn : ∀ ω, 0 ≤ ξ ω * f_Z ω := fun ω ↦ mul_nonneg (hξ.2.1 ω) (hf_nn ω)
  have hpt : ∀ᵐ ω ∂μ₀, ‖ξ ω * f_Z ω * Z ω‖ ≤ max M 0 * (ξ ω * f_Z ω) :=
    hZ_bdd.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hξf_nn ω), mul_comm]
      exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left M 0)) (hξf_nn ω)
  have hint :=
    (hξf_int.const_mul (max M 0)).mono' (hξf_int.aestronglyMeasurable.mul hZ_meas) hpt
  refine ⟨hint, ?_⟩
  calc |∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀|
      = ‖∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖ξ ω * f_Z ω * Z ω‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, max M 0 * (ξ ω * f_Z ω) ∂μ₀ :=
        integral_mono_ae hint.norm (hξf_int.const_mul _) hpt
    _ = max M 0 := by rw [integral_const_mul, hξ.2.2, mul_one]

private lemma bddAbove_densityEnvelope {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {f_Z : Ω → ℝ} {U : Set (Ω → ℝ)} (hf_nn : ∀ ω, 0 ≤ f_Z ω)
    (hU : U ⊆ densitySimplex μ₀ f_Z) {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ₀)
    (hZ_bdd : ∃ M, ∀ᵐ ω ∂μ₀, |Z ω| ≤ M) :
    BddAbove ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀) '' U) := by
  obtain ⟨M, hM⟩ := hZ_bdd; refine ⟨max M 0, ?_⟩; rintro _ ⟨ξ, hξU, rfl⟩
  exact (le_abs_self _).trans
    (integrable_mul_of_mem_densitySimplex hf_nn (hU hξU) hZ_meas hM).2

/-- **Coherence of density-envelope risk measures** (Section 2.2, `root.tex:196–202`):
for nonempty `U ⊆ densitySimplex μ₀ f_Z` (`f_Z ≥ 0`), `densityEnvelopeRisk` satisfies convexity,
monotonicity, cash translation, positive homogeneity, and subadditivity. -/
theorem coherentRisk_of_densityEnvelope {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {f_Z : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f_Z ω) {U : Set (Ω → ℝ)} (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ densitySimplex μ₀ f_Z)
    {X Y : Ω → ℝ} (hX_meas : AEStronglyMeasurable X μ₀) (hX_bdd : ∃ M, ∀ᵐ ω ∂μ₀, |X ω| ≤ M)
    (hY_meas : AEStronglyMeasurable Y μ₀) (hY_bdd : ∃ M, ∀ᵐ ω ∂μ₀, |Y ω| ≤ M) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      densityEnvelopeRisk μ₀ f_Z U (t • X + (1 - t) • Y) ≤
        t * densityEnvelopeRisk μ₀ f_Z U X + (1 - t) * densityEnvelopeRisk μ₀ f_Z U Y) ∧
    (X ≤ᵐ[μ₀] Y → densityEnvelopeRisk μ₀ f_Z U X ≤ densityEnvelopeRisk μ₀ f_Z U Y) ∧
    (∀ a : ℝ, densityEnvelopeRisk μ₀ f_Z U (fun ω ↦ X ω + a) =
      densityEnvelopeRisk μ₀ f_Z U X + a) ∧
    (∀ c : ℝ, 0 ≤ c → densityEnvelopeRisk μ₀ f_Z U (c • X) =
      c * densityEnvelopeRisk μ₀ f_Z U X) ∧
    (densityEnvelopeRisk μ₀ f_Z U (X + Y) ≤
      densityEnvelopeRisk μ₀ f_Z U X + densityEnvelopeRisk μ₀ f_Z U Y) := by
  obtain ⟨MX, hMX⟩ := hX_bdd; obtain ⟨MY, hMY⟩ := hY_bdd
  have hbX := bddAbove_densityEnvelope hf_nn hU_sub hX_meas ⟨MX, hMX⟩
  have hbY := bddAbove_densityEnvelope hf_nn hU_sub hY_meas ⟨MY, hMY⟩
  have hadd_sub : ∀ U' V' : Ω → ℝ,
      (∀ ξ ∈ U, Integrable (fun ω ↦ ξ ω * f_Z ω * U' ω) μ₀) →
      (∀ ξ ∈ U, Integrable (fun ω ↦ ξ ω * f_Z ω * V' ω) μ₀) →
      BddAbove ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * U' ω ∂μ₀) '' U) →
      BddAbove ((fun ξ : Ω → ℝ ↦ ∫ ω, ξ ω * f_Z ω * V' ω ∂μ₀) '' U) →
      densityEnvelopeRisk μ₀ f_Z U (U' + V') ≤
        densityEnvelopeRisk μ₀ f_Z U U' + densityEnvelopeRisk μ₀ f_Z U V' := by
    intro U' V' hiU hiV hbU hbV; rw [densityEnvelopeRisk_apply]
    refine csSup_le (Set.Nonempty.image _ hU_ne) ?_; rintro _ ⟨ξ, hξ, rfl⟩; dsimp only
    have hpt : (fun ω ↦ ξ ω * f_Z ω * (U' + V') ω) =
        fun ω ↦ ξ ω * f_Z ω * U' ω + ξ ω * f_Z ω * V' ω := by ext ω; simp; ring
    rw [hpt, integral_add (hiU ξ hξ) (hiV ξ hξ)]
    exact add_le_add (le_csSup hbU ⟨ξ, hξ, rfl⟩) (le_csSup hbV ⟨ξ, hξ, rfl⟩)
  have hsmul_bdd : ∀ (Z : Ω → ℝ) (MZ c : ℝ), 0 ≤ c → (∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ) →
      ∀ᵐ ω ∂μ₀, |(c • Z) ω| ≤ c * max MZ 0 := fun Z MZ c hc hZb ↦
    hZb.mono fun ω hω ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hω.trans (le_max_left MZ 0)) hc
  have hpos_hom : ∀ (Z : Ω → ℝ) (MZ : ℝ), AEStronglyMeasurable Z μ₀ →
      (∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ) → ∀ c : ℝ, 0 ≤ c →
      densityEnvelopeRisk μ₀ f_Z U (c • Z) = c * densityEnvelopeRisk μ₀ f_Z U Z := by
    intro Z MZ hZm hZb c hc
    have hbZ := bddAbove_densityEnvelope hf_nn hU_sub hZm ⟨MZ, hZb⟩
    have hbcZ := bddAbove_densityEnvelope hf_nn hU_sub (hZm.const_smul c)
      ⟨c * max MZ 0, hsmul_bdd Z MZ c hc hZb⟩
    have hmul : ∀ ξ : Ω → ℝ, ∫ ω, ξ ω * f_Z ω * (c • Z) ω ∂μ₀ =
        c * ∫ ω, ξ ω * f_Z ω * Z ω ∂μ₀ := fun ξ ↦ by
      rw [← integral_const_mul]; congr 1; ext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rcases hc.eq_or_lt with rfl | hc_pos
    · obtain ⟨ξ₀, hξ₀⟩ := hU_ne; rw [zero_mul, densityEnvelopeRisk_apply]
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨ξ₀, hξ₀⟩) ?_)
        (le_trans (by simp) (le_csSup hbcZ ⟨ξ₀, hξ₀, rfl⟩))
      rintro _ ⟨_, _, rfl⟩; simp
    · refine le_antisymm ?_ ?_
      · rw [densityEnvelopeRisk_apply]; refine csSup_le (Set.Nonempty.image _ hU_ne) ?_
        rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hmul ξ]
        exact mul_le_mul_of_nonneg_left (le_csSup hbZ ⟨ξ, hξ, rfl⟩) hc
      · rw [← le_inv_mul_iff₀ hc_pos, densityEnvelopeRisk_apply]
        refine csSup_le (Set.Nonempty.image _ hU_ne) ?_; rintro _ ⟨ξ, hξ, rfl⟩; dsimp only
        rw [le_inv_mul_iff₀ hc_pos, ← hmul ξ]; exact le_csSup hbcZ ⟨ξ, hξ, rfl⟩
  have hi : ∀ {Z : Ω → ℝ} {M : ℝ}, AEStronglyMeasurable Z μ₀ → (∀ᵐ ω ∂μ₀, |Z ω| ≤ M) →
      ∀ ξ ∈ U, Integrable (fun ω ↦ ξ ω * f_Z ω * Z ω) μ₀ := fun hZm hZb ξ hξ ↦
    (integrable_mul_of_mem_densitySimplex hf_nn (hU_sub hξ) hZm hZb).1
  refine ⟨?_, ?_, ?_, hpos_hom X MX hX_meas hMX, ?_⟩
  · intro t ht; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc densityEnvelopeRisk μ₀ f_Z U (t • X + (1 - t) • Y)
        ≤ densityEnvelopeRisk μ₀ f_Z U (t • X) +
            densityEnvelopeRisk μ₀ f_Z U ((1 - t) • Y) :=
          hadd_sub (t • X) ((1 - t) • Y)
            (hi (hX_meas.const_smul t) (hsmul_bdd X MX t ht.1 hMX))
            (hi (hY_meas.const_smul (1 - t)) (hsmul_bdd Y MY (1 - t) h1t hMY))
            (bddAbove_densityEnvelope hf_nn hU_sub (hX_meas.const_smul t)
              ⟨t * max MX 0, hsmul_bdd X MX t ht.1 hMX⟩)
            (bddAbove_densityEnvelope hf_nn hU_sub (hY_meas.const_smul (1 - t))
              ⟨(1 - t) * max MY 0, hsmul_bdd Y MY (1 - t) h1t hMY⟩)
      _ = t * densityEnvelopeRisk μ₀ f_Z U X +
            (1 - t) * densityEnvelopeRisk μ₀ f_Z U Y := by
          rw [hpos_hom X MX hX_meas hMX t ht.1, hpos_hom Y MY hY_meas hMY (1 - t) h1t]
  · intro hXY; rw [densityEnvelopeRisk_apply]; refine csSup_le (Set.Nonempty.image _ hU_ne) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    refine (integral_mono_ae (hi hX_meas hMX ξ hξ) (hi hY_meas hMY ξ hξ) ?_).trans
      (le_csSup hbY ⟨ξ, hξ, rfl⟩)
    exact hXY.mono fun ω hω ↦
      mul_le_mul_of_nonneg_left hω (mul_nonneg ((hU_sub hξ).2.1 ω) (hf_nn ω))
  · intro a
    have hbXa := bddAbove_densityEnvelope hf_nn hU_sub (hX_meas.add aestronglyMeasurable_const)
      ⟨MX + |a|, hMX.mono fun ω hω ↦ (abs_add_le _ _).trans (by linarith)⟩
    have hshift : ∀ ξ ∈ U, ∫ ω, ξ ω * f_Z ω * (X ω + a) ∂μ₀ =
        (∫ ω, ξ ω * f_Z ω * X ω ∂μ₀) + a := fun ξ hξ ↦ by
      have hξs := hU_sub hξ
      have hfn : (fun ω ↦ ξ ω * f_Z ω * (X ω + a)) =
          fun ω ↦ ξ ω * f_Z ω * X ω + a * (ξ ω * f_Z ω) := by ext ω; ring
      rw [hfn, integral_add (hi hX_meas hMX ξ hξ)
        ((integrable_of_integral_eq_one hξs.2.2).const_mul a), integral_const_mul,
        hξs.2.2, mul_one]
    refine le_antisymm ?_ ?_
    · rw [densityEnvelopeRisk_apply]; refine csSup_le (Set.Nonempty.image _ hU_ne) ?_
      rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hshift ξ hξ]
      exact add_le_add_left (le_csSup hbX ⟨ξ, hξ, rfl⟩) a
    · rw [← le_sub_iff_add_le, densityEnvelopeRisk_apply]
      refine csSup_le (Set.Nonempty.image _ hU_ne) ?_; rintro _ ⟨ξ, hξ, rfl⟩; dsimp only
      rw [le_sub_iff_add_le, ← hshift ξ hξ]; exact le_csSup hbXa ⟨ξ, hξ, rfl⟩
  · exact hadd_sub X Y (hi hX_meas hMX) (hi hY_meas hMY) hbX hbY

private lemma lp_top_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    (Z : Lp ℝ ∞ μ₀) : ∀ᵐ ω ∂μ₀, |Z ω| ≤ ‖Z‖ :=
  (Lp.ae_norm_le_norm_top Z).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω

/-- **Bundled `Lp ℝ ∞ μ₀` coherence** (Section 2.2, `root.tex:196–202`). -/
theorem isCoherentRiskMeasure_lpTopDensityEnvelopeRisk {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {f_Z : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f_Z ω) {U : Set (Ω → ℝ)}
    (hU_ne : U.Nonempty) (hU_sub : U ⊆ densitySimplex μ₀ f_Z) :
    IsCoherentRiskMeasure ((memLp_top_const (1 : ℝ)).toLp (fun _ ↦ 1))
      (lpTopDensityEnvelopeRisk μ₀ f_Z U) := by
  set u : Lp ℝ ∞ μ₀ := (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hu_ae : (u : Ω → ℝ) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_top_const (1 : ℝ))
  have hcoh := fun (X Y : Lp ℝ ∞ μ₀) ↦ coherentRisk_of_densityEnvelope hf_nn hU_ne hU_sub
    (Lp.aestronglyMeasurable X) ⟨‖X‖, lp_top_ae_abs_le X⟩
    (Lp.aestronglyMeasurable Y) ⟨‖Y‖, lp_top_ae_abs_le Y⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun X Y hXY ↦ (hcoh X Y).2.1 ((Lp.coeFn_le X Y).mpr hXY), fun X c ↦ ?_⟩,
    fun c hc X ↦ ?_, fun X Y ↦ ?_⟩
  · have hae : ((X + c • u : Lp ℝ ∞ μ₀) : Ω → ℝ) =ᵐ[μ₀] fun ω ↦ X ω + c := by
      filter_upwards [Lp.coeFn_add X (c • u), Lp.coeFn_smul c u, hu_ae] with ω hadd hsm hu
      simp only [hadd, Pi.add_apply, hsm, Pi.smul_apply, hu, smul_eq_mul, mul_one]
    rw [lpTopDensityEnvelopeRisk_apply, lpTopDensityEnvelopeRisk_apply,
      densityEnvelopeRisk_congr_ae hae, (hcoh X X).2.2.1 c]
  · rw [lpTopDensityEnvelopeRisk_apply, lpTopDensityEnvelopeRisk_apply,
      densityEnvelopeRisk_congr_ae (Lp.coeFn_smul c X), (hcoh X X).2.2.2.1 c hc]
  · rw [lpTopDensityEnvelopeRisk_apply, lpTopDensityEnvelopeRisk_apply,
      lpTopDensityEnvelopeRisk_apply, densityEnvelopeRisk_congr_ae (Lp.coeFn_add X Y)]
    exact (hcoh X Y).2.2.2.2

/-- On finite `Ω`, nonempty closed bounded `U ⊆ Ω → ℝ` attains `max_{ξ ∈ U} E_ξ[Z]`. -/
theorem exists_isGreatest_densityEnvelope_fintype {Ω : Type*} [Fintype Ω] (f_Z : Ω → ℝ)
    {U : Set (Ω → ℝ)} (hU_ne : U.Nonempty) (hU_closed : IsClosed U)
    (hU_bdd : Bornology.IsBounded U) (Z : Ω → ℝ) :
    ∃ ξ ∈ U, IsGreatest ((fun ξ' : Ω → ℝ ↦ ∑ ω, ξ' ω * f_Z ω * Z ω) '' U)
      (∑ ω, ξ ω * f_Z ω * Z ω) := by
  obtain ⟨ξ, hξ, hmax⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hU_closed hU_bdd).exists_isMaxOn hU_ne
      (show ContinuousOn (fun ξ' : Ω → ℝ ↦ ∑ ω, ξ' ω * f_Z ω * Z ω) U by fun_prop)
  exact ⟨ξ, hξ, ⟨ξ, hξ, rfl⟩, by rintro _ ⟨ξ', hξ', rfl⟩; exact hmax hξ'⟩

/-- **Exact dual-envelope characterization on finite spaces (`iff`)**:
for strictly positive `f_Z` on `[Fintype Ω]`, `IsCoherentRiskMeasure 1 ρ` iff there exists a
nonempty convex closed bounded `U ⊆ {ξ ≥ 0 | ∑ ξ f_Z = 1}` attaining `ρ Z`. -/
theorem isCoherentRiskMeasure_iff_dualEnvelope_fintype {Ω : Type*} [Fintype Ω]
    {f_Z : Ω → ℝ} (hf_pos : ∀ ω, 0 < f_Z ω) (ρ : (Ω → ℝ) → ℝ) :
    IsCoherentRiskMeasure (1 : Ω → ℝ) ρ ↔
      ∃ U : Set (Ω → ℝ), U.Nonempty ∧ Convex ℝ U ∧ IsClosed U ∧ Bornology.IsBounded U ∧
        U ⊆ {ξ | (∀ ω, 0 ≤ ξ ω) ∧ ∑ ω, ξ ω * f_Z ω = 1} ∧
        ∀ Z : Ω → ℝ, IsGreatest ((fun ξ : Ω → ℝ ↦ ∑ ω, ξ ω * f_Z ω * Z ω) '' U) (ρ Z) := by
  constructor
  · intro hρ; classical
    have hε := isSublinearExpectation_iff_isCoherentRiskMeasure.mpr hρ
    let U : Set (Ω → ℝ) := {ξ | (∀ ω, 0 ≤ ξ ω) ∧ (∑ ω, ξ ω * f_Z ω = 1) ∧
      ∀ Z : Ω → ℝ, ∑ ω, ξ ω * f_Z ω * Z ω ≤ ρ Z}
    have hmax : ∀ Z₀ : Ω → ℝ,
        IsGreatest ((fun ξ : Ω → ℝ ↦ ∑ ω, ξ ω * f_Z ω * Z₀ ω) '' U) (ρ Z₀) := fun Z₀ ↦ by
      obtain ⟨φ, hφ, hφZ₀⟩ := hε.exists_mem_dominatingExpectations_apply_eq Z₀
      rw [mem_dominatingExpectations_iff] at hφ
      let ξ : Ω → ℝ := fun ω ↦ φ (Pi.single ω 1) / f_Z ω
      have hφ_rep : ∀ X : Ω → ℝ, φ X = ∑ ω, ξ ω * f_Z ω * X ω := fun X ↦ by
        conv_lhs => rw [pi_eq_sum_univ' X]
        change φ.toLinearMap (∑ ω : Ω, X ω • Pi.single ω 1) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change X ω * φ (Pi.single ω 1) = (φ (Pi.single ω 1) / f_Z ω) * f_Z ω * X ω
        rw [div_mul_cancel₀ _ (hf_pos ω).ne', mul_comm]
      have hξ_nn : ∀ ω, 0 ≤ ξ ω := fun ω ↦ div_nonneg (by
        have h0 : (0 : Ω → ℝ) ≤ Pi.single ω 1 := fun ω' ↦ by
          by_cases h : ω' = ω <;> simp [h]
        simpa using OrderHomClass.mono φ h0) (hf_pos ω).le
      have hξ_sum : ∑ ω, ξ ω * f_Z ω = 1 := by
        have h1 := hφ_rep 1; simp only [Pi.one_apply, mul_one] at h1; rw [← h1, hφ.1]
      refine ⟨⟨ξ, ⟨hξ_nn, hξ_sum, fun Z ↦ (hφ_rep Z).symm.trans_le (hφ.2 Z)⟩,
        by dsimp only; rw [← hφ_rep Z₀, hφZ₀]⟩, ?_⟩
      rintro _ ⟨ξ', hξ', rfl⟩; exact hξ'.2.2 Z₀
    have hU_conv : Convex ℝ U := fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ by
      refine ⟨fun ω ↦ add_nonneg (mul_nonneg ha (h₁.1 ω)) (mul_nonneg hb (h₂.1 ω)), ?_,
        fun Z ↦ ?_⟩
      · have hfn : ∀ ω, (a • ξ₁ + b • ξ₂) ω * f_Z ω =
            a * (ξ₁ ω * f_Z ω) + b * (ξ₂ ω * f_Z ω) := fun ω ↦ by simp; ring
        simp_rw [hfn, Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2.1, h₂.2.1, mul_one, hab]
      · have hfn : ∀ ω, (a • ξ₁ + b • ξ₂) ω * f_Z ω * Z ω =
            a * (ξ₁ ω * f_Z ω * Z ω) + b * (ξ₂ ω * f_Z ω * Z ω) := fun ω ↦ by simp; ring
        simp_rw [hfn, Finset.sum_add_distrib, ← Finset.mul_sum]
        calc a * ∑ ω, ξ₁ ω * f_Z ω * Z ω + b * ∑ ω, ξ₂ ω * f_Z ω * Z ω
            ≤ a * ρ Z + b * ρ Z := add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 Z) ha)
                (mul_le_mul_of_nonneg_left (h₂.2.2 Z) hb)
          _ = ρ Z := by rw [← add_mul, hab, one_mul]
    have hU_closed : IsClosed U := by
      have heq : U = (⋂ ω : Ω, {ξ : Ω → ℝ | 0 ≤ ξ ω}) ∩
          {ξ : Ω → ℝ | ∑ ω, ξ ω * f_Z ω = 1} ∩
          (⋂ Z : Ω → ℝ, {ξ : Ω → ℝ | ∑ ω, ξ ω * f_Z ω * Z ω ≤ ρ Z}) := by
        ext ξ; simp [U, and_assoc]
      rw [heq]
      exact ((isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_apply ω)).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun Z ↦ isClosed_le (by fun_prop) continuous_const)
    have hU_bdd : Bornology.IsBounded U := by
      have hbox : IsCompact (Set.univ.pi fun ω : Ω ↦ Set.Icc (0 : ℝ) (f_Z ω)⁻¹) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      refine hbox.isBounded.subset fun ξ hξ ω _ ↦ ⟨hξ.1 ω, ?_⟩
      rw [← one_div]
      exact (le_div_iff₀ (hf_pos ω)).mpr (hξ.2.1 ▸ Finset.single_le_sum
        (fun ω' _ ↦ mul_nonneg (hξ.1 ω') (hf_pos ω').le) (Finset.mem_univ ω))
    obtain ⟨ξ₀, hξ₀, _⟩ := (hmax 0).1
    exact ⟨U, ⟨ξ₀, hξ₀⟩, hU_conv, hU_closed, hU_bdd, fun _ hξ ↦ ⟨hξ.1, hξ.2.1⟩, hmax⟩
  · rintro ⟨U, -, -, -, -, hU_sub, hmax⟩
    rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
    refine ⟨⟨fun Z₁ Z₂ hle ↦ ?_, fun Z c ↦ ?_⟩, fun c hc Z ↦ ?_, fun Z₁ Z₂ ↦ ?_⟩
    · obtain ⟨ξ, hξ, hρ₁⟩ := (hmax Z₁).1
      rw [← hρ₁]
      refine le_trans (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hle ω)
        (mul_nonneg ((hU_sub hξ).1 ω) (hf_pos ω).le)) ((hmax Z₂).2 ⟨ξ, hξ, rfl⟩)
    · have hshift : ∀ ξ ∈ U,
          ∑ ω, ξ ω * f_Z ω * (Z + c • (1 : Ω → ℝ)) ω = (∑ ω, ξ ω * f_Z ω * Z ω) + c :=
        fun ξ hξ ↦ by
          have hfn : ∀ ω, ξ ω * f_Z ω * (Z + c • (1 : Ω → ℝ)) ω =
              ξ ω * f_Z ω * Z ω + c * (ξ ω * f_Z ω) := fun ω ↦ by simp; ring
          simp_rw [hfn, Finset.sum_add_distrib, ← Finset.mul_sum, (hU_sub hξ).2, mul_one]
      apply le_antisymm
      · obtain ⟨ξ, hξ, hρ⟩ := (hmax (Z + c • (1 : Ω → ℝ))).1
        rw [← hρ]; dsimp only; rw [hshift ξ hξ]
        exact add_le_add ((hmax Z).2 ⟨ξ, hξ, rfl⟩) le_rfl
      · obtain ⟨ξ, hξ, hρ⟩ := (hmax Z).1
        rw [← hρ]; dsimp only; rw [← hshift ξ hξ]
        exact (hmax (Z + c • (1 : Ω → ℝ))).2 ⟨ξ, hξ, rfl⟩
    · have hscale : ∀ ξ ∈ U,
          ∑ ω, ξ ω * f_Z ω * (c • Z) ω = c * ∑ ω, ξ ω * f_Z ω * Z ω := fun ξ _ ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by ring
      apply le_antisymm
      · obtain ⟨ξ, hξ, hρ⟩ := (hmax (c • Z)).1
        rw [← hρ]; dsimp only; rw [hscale ξ hξ]
        exact mul_le_mul_of_nonneg_left ((hmax Z).2 ⟨ξ, hξ, rfl⟩) hc
      · obtain ⟨ξ, hξ, hρ⟩ := (hmax Z).1
        rw [← hρ]; dsimp only; rw [← hscale ξ hξ]
        exact (hmax (c • Z)).2 ⟨ξ, hξ, rfl⟩
    · obtain ⟨ξ, hξ, hρ⟩ := (hmax (Z₁ + Z₂)).1
      rw [← hρ]; dsimp only
      have hadd : ∑ ω, ξ ω * f_Z ω * (Z₁ + Z₂) ω =
          (∑ ω, ξ ω * f_Z ω * Z₁ ω) + ∑ ω, ξ ω * f_Z ω * Z₂ ω := by
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hadd]
      exact add_le_add ((hmax Z₁).2 ⟨ξ, hξ, rfl⟩) ((hmax Z₂).2 ⟨ξ, hξ, rfl⟩)

/-- **Sublinear-envelope duality** (general ordered-space characterization). -/
theorem isCoherentRiskMeasure_iff_sublinearEnvelope {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PartialOrder E] [IsOrderedAddMonoid E] (u : E) (ρ : E → ℝ) :
    IsCoherentRiskMeasure u ρ ↔
      ∃ 𝓜 : Set (E →ₚ[ℝ] ℝ), 𝓜.Nonempty ∧ (∀ φ ∈ 𝓜, φ u = 1) ∧
        (∀ x : E, BddAbove ((fun φ : E →ₚ[ℝ] ℝ ↦ φ x) '' 𝓜)) ∧
        ∀ x : E, ρ x = upperLinearEnvelope 𝓜 x := by
  constructor
  · intro hρ
    have hε := isSublinearExpectation_iff_isCoherentRiskMeasure.mpr hρ
    exact ⟨dominatingExpectations u ρ, hε.nonempty_dominatingExpectations,
      fun _ hφ ↦ (mem_dominatingExpectations_iff.mp hφ).1,
      bddAbove_image_dominatingExpectations u ρ,
      fun x ↦ hε.apply_eq_upperLinearEnvelope_dominatingExpectations x⟩
  · rintro ⟨𝓜, hne, hunit, hbdd, hρ⟩
    rw [show ρ = upperLinearEnvelope 𝓜 from funext hρ]
    exact isSublinearExpectation_iff_isCoherentRiskMeasure.mp
      (isSublinearExpectation_upperLinearEnvelope hne hunit hbdd)

end DualRepresentation

/-! ### 2. Measure-Theoretic Leibniz Differentiation -/

section MeasureTheoreticLeibniz

/-- **Folland's Measure-Theoretic Leibniz Rule** (a.e. version): on an open set `Θ ⊆ ℝ`,
dominated differentiation under the integral sign holds on `Θ` (proving
`AEStronglyMeasurable (f' θ) μ₀` automatically). -/
theorem hasDerivAt_integral_of_open_dominated {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {Θ : Set ℝ} (hΘ : IsOpen Θ) {f f' : ℝ → Ω → ℝ} {Γ : Ω → ℝ}
    (hf_int : ∀ θ ∈ Θ, Integrable (f θ) μ₀)
    (hf_deriv : ∀ᵐ ω ∂μ₀, ∀ θ ∈ Θ, HasDerivAt (fun t ↦ f t ω) (f' θ ω) θ)
    (hΓ_int : Integrable Γ μ₀)
    (hf'_bound : ∀ᵐ ω ∂μ₀, ∀ θ ∈ Θ, |f' θ ω| ≤ Γ ω) :
    ∀ θ ∈ Θ, Integrable (f' θ) μ₀ ∧
      HasDerivAt (fun t ↦ ∫ ω, f t ω ∂μ₀) (∫ ω, f' θ ω ∂μ₀) θ := by
  intro θ₀ hθ₀
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hΘ θ₀ hθ₀
  let δ : ℕ → ℝ := fun n ↦ ε / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hε_pos (by positivity)
  have hmem_step : ∀ n, θ₀ + δ n ∈ Θ := fun n ↦ hball (by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (hδ_pos n).le]
    exact div_lt_self hε_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ε * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (ε * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa only [δ, div_eq_mul_inv, mul_zero] using h0
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (Filter.Eventually.of_forall hδ_pos)
  have hf'_meas : AEStronglyMeasurable (f' θ₀) μ₀ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω ↦ (δ n)⁻¹ • (f (θ₀ + δ n) ω - f θ₀ ω))
      (fun n ↦ (((hf_int _ (hmem_step n)).aestronglyMeasurable.sub
        (hf_int _ hθ₀).aestronglyMeasurable).const_smul (δ n)⁻¹)) ?_
    filter_upwards [hf_deriv] with ω hω
    exact (hω θ₀ hθ₀).tendsto_slope_zero_right.comp hδ_tendsto
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (hΘ.mem_nhds hθ₀) ?_
    (hf_int θ₀ hθ₀) hf'_meas ?_ hΓ_int hf_deriv
  · filter_upwards [hΘ.mem_nhds hθ₀] with θ hθ; exact (hf_int θ hθ).aestronglyMeasurable
  · filter_upwards [hf'_bound] with ω hω θ hθ; rw [Real.norm_eq_abs]; exact hω θ hθ

/-- `deriv` equality form of `hasDerivAt_integral_of_open_dominated`. -/
theorem deriv_integral_of_open_dominated {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {Θ : Set ℝ} (hΘ : IsOpen Θ) {f f' : ℝ → Ω → ℝ} {Γ : Ω → ℝ}
    (hf_int : ∀ θ ∈ Θ, Integrable (f θ) μ₀)
    (hf_deriv : ∀ᵐ ω ∂μ₀, ∀ θ ∈ Θ, HasDerivAt (fun t ↦ f t ω) (f' θ ω) θ)
    (hΓ_int : Integrable Γ μ₀)
    (hf'_bound : ∀ᵐ ω ∂μ₀, ∀ θ ∈ Θ, |f' θ ω| ≤ Γ ω)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    deriv (fun t ↦ ∫ ω, f t ω ∂μ₀) θ = ∫ ω, f' θ ω ∂μ₀ :=
  ((hasDerivAt_integral_of_open_dominated hΘ hf_int hf_deriv hΓ_int hf'_bound θ hθ).2).deriv

/-- Verbatim pointwise-domination specialization of `hasDerivAt_integral_of_open_dominated`. -/
theorem hasDerivAt_integral_of_open_dominated_forall {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {Θ : Set ℝ} (hΘ : IsOpen Θ) {f f' : ℝ → Ω → ℝ} {Γ : Ω → ℝ}
    (hf_int : ∀ θ ∈ Θ, Integrable (f θ) μ₀)
    (hf_deriv : ∀ᵐ ω ∂μ₀, ∀ θ ∈ Θ, HasDerivAt (fun t ↦ f t ω) (f' θ ω) θ)
    (hΓ_int : Integrable Γ μ₀)
    (hf'_bound : ∀ ω, ∀ θ ∈ Θ, |f' θ ω| ≤ Γ ω) :
    ∀ θ ∈ Θ, HasDerivAt (fun t ↦ ∫ ω, f t ω ∂μ₀) (∫ ω, f' θ ω ∂μ₀) θ :=
  fun θ hθ ↦ (hasDerivAt_integral_of_open_dominated hΘ hf_int hf_deriv hΓ_int
    (ae_of_all _ hf'_bound) θ hθ).2

/-- Normed-space Fréchet lift of `hasDerivAt_integral_of_open_dominated` on an open set `S ⊆ Θ`. -/
theorem hasFDerivAt_integral_of_open_dominated {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω} {S : Set Θ} (hS : IsOpen S)
    {f : Θ → Ω → ℝ} {f' : Θ → Ω → Θ →L[ℝ] ℝ} {Γ : Ω → ℝ}
    (hf_int : ∀ θ ∈ S, Integrable (f θ) μ₀)
    (hf'_meas : ∀ θ ∈ S, AEStronglyMeasurable (f' θ) μ₀)
    (hf_deriv : ∀ᵐ ω ∂μ₀, ∀ θ ∈ S, HasFDerivAt (fun t ↦ f t ω) (f' θ ω) θ)
    (hΓ_int : Integrable Γ μ₀)
    (hf'_bound : ∀ᵐ ω ∂μ₀, ∀ θ ∈ S, ‖f' θ ω‖ ≤ Γ ω) :
    ∀ θ ∈ S, HasFDerivAt (fun t ↦ ∫ ω, f t ω ∂μ₀) (∫ ω, f' θ ω ∂μ₀) θ := fun θ₀ hθ₀ ↦
  hasFDerivAt_integral_of_dominated_of_fderiv_le (hS.mem_nhds hθ₀)
    (by filter_upwards [hS.mem_nhds hθ₀] with θ hθ; exact (hf_int θ hθ).aestronglyMeasurable)
    (hf_int θ₀ hθ₀) (hf'_meas θ₀ hθ₀) hf'_bound hΓ_int hf_deriv

/-- On any finite-dimensional parameter space `Θ`, `P.gradDensity θ₀` is `AEStronglyMeasurable`
with respect to `μ₀` via directional difference quotients along a basis. -/
theorem PdfGradientBound.aestronglyMeasurable_gradDensity {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    (P : PdfGradientBound Θ Ω μ₀) (θ₀ : Θ) :
    AEStronglyMeasurable (P.gradDensity θ₀) μ₀ := by
  let b := Module.finBasis ℝ Θ
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Filter.Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
  have hcoord_meas : ∀ k : Fin (Module.finrank ℝ Θ),
      AEStronglyMeasurable (fun ω ↦ P.gradDensity θ₀ ω (b k)) μ₀ := fun k ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω ↦ (δ n)⁻¹ • (P.density (θ₀ + δ n • b k) ω - P.density θ₀ ω))
      (fun n ↦ (((P.measurable_density _).sub (P.measurable_density _)).const_smul
        (δ n)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [P.hasFDerivAt_density] with ω hω
    have haff : HasDerivAt (fun t : ℝ ↦ θ₀ + t • b k) (b k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b k)).const_add θ₀
    have hω0 : HasFDerivAt (fun θ' ↦ P.density θ' ω) (P.gradDensity θ₀ ω)
        (θ₀ + (0 : ℝ) • b k) := by simpa only [zero_smul, add_zero] using hω θ₀
    have hline : HasDerivAt (fun t : ℝ ↦ P.density (θ₀ + t • b k) ω)
        (P.gradDensity θ₀ ω (b k)) 0 := by
      simpa only [Function.comp_def] using hω0.comp_hasDerivAt (0 : ℝ) haff
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero] using
      hline.tendsto_slope_zero_right.comp hδ_tendsto
  have hrep : P.gradDensity θ₀ = fun ω ↦
      ∑ k : Fin (Module.finrank ℝ Θ),
        (P.gradDensity θ₀ ω (b k)) • (b.coord k).toContinuousLinearMap := by
    ext ω v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, b.coord_apply, mul_comm]
  rw [hrep]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    (continuous_id.smul continuous_const).comp_aestronglyMeasurable (hcoord_meas k)

/-- Global mean-value Lipschitz bound `|P.density θ ω - P.density θ₀ ω| ≤ P.bound * ‖θ - θ₀‖`
almost everywhere under `P : PdfGradientBound Θ Ω μ₀`. -/
theorem PdfGradientBound.ae_abs_density_sub_le {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    (P : PdfGradientBound Θ Ω μ₀) (θ θ₀ : Θ) :
    ∀ᵐ ω ∂μ₀, |P.density θ ω - P.density θ₀ ω| ≤ P.bound * ‖θ - θ₀‖ := by
  filter_upwards [P.hasFDerivAt_density, P.norm_gradDensity_le] with ω hderiv hbound
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hderiv z).hasFDerivWithinAt) (fun z _ ↦ hbound z) (mem_univ θ₀) (mem_univ θ)

/-- Every `P.law θ` induced by `P : PdfGradientBound Θ Ω μ₀` is a probability measure. -/
theorem PdfGradientBound.isProbabilityMeasure_law {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    (P : PdfGradientBound Θ Ω μ₀) (θ : Θ) :
    IsProbabilityMeasure (P.law θ) := ⟨by
  rw [P.law_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_integral_eq_one (P.integral_density θ))
      (ae_of_all _ (P.density_nonneg θ)), P.integral_density θ, ENNReal.ofReal_one]⟩

/-- Integration against `P.law θ` equals `μ₀`-integration against `P.density θ`. -/
theorem PdfGradientBound.integral_law_eq {Θ Ω E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ₀ : Measure Ω} (P : PdfGradientBound Θ Ω μ₀) (θ : Θ) (g : Ω → E) :
    ∫ ω, g ω ∂(P.law θ) = ∫ ω, P.density θ ω • g ω ∂μ₀ := by
  rw [P.law_def, integral_withDensity_eq_integral_toReal_smul
    ((P.measurable_density θ).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (P.density_nonneg θ ω)])

end MeasureTheoreticLeibniz

/-! ### 3. Concrete Non-Degenerate Witnesses on `concretePdfGradientBound` -/

section ConcreteDualAndLeibnizWitnesses

/-- Non-degenerate witness of `isCoherentRiskMeasure_lpTopDensityEnvelopeRisk` and
`isCoherentRiskMeasure_iff_dualEnvelope_fintype` on `concretePdfGradientBound` and
`concreteRiskEnvelopeSpec`: for every `θ`, `fMix = (1/2) * (1/2 + density θ)` is strictly
positive, its CVaR (`α = 1/2`) envelope `UMix` contains distinct weights `1` and `ξ₀`, and
`isCoherentRiskMeasure_iff_dualEnvelope_fintype` characterizes the induced envelope risk. -/
theorem concretePdfGradientBound_dualEnvelope_witness (θ : ℝ) :
    let f := concretePdfGradientBound.density θ
    let fMix : Bool → ℝ := fun b ↦ (1 / 2 : ℝ) * (1 / 2 + f b)
    let U := concreteRiskEnvelopeSpec.envelope f
    let UMix := concreteRiskEnvelopeSpec.envelope fMix
    let ρ := densityEnvelopeRisk Measure.count fMix UMix
    IsCoherentRiskMeasure ((memLp_top_const (1 : ℝ)).toLp (fun _ ↦ 1))
        (lpTopDensityEnvelopeRisk Measure.count f U) ∧
      IsCoherentRiskMeasure (1 : Bool → ℝ) ρ ∧
      (∃ U' : Set (Bool → ℝ), U'.Nonempty ∧ Convex ℝ U' ∧ IsClosed U' ∧
        Bornology.IsBounded U' ∧
        U' ⊆ {ξ | (∀ b, 0 ≤ ξ b) ∧ ∑ b, ξ b * fMix b = 1} ∧
        ∀ Z : Bool → ℝ,
          IsGreatest ((fun ξ : Bool → ℝ ↦ ∑ b, ξ b * fMix b * Z b) '' U') (ρ Z)) ∧
      (∃ ξ₀ ∈ UMix, ξ₀ ≠ fun _ ↦ 1) := by
  intro f fMix U UMix ρ
  have hf_sum : ∑ b : Bool, f b = 1 := by
    simpa [integral_count] using concretePdfGradientBound.integral_density θ
  have hf_nn : ∀ b : Bool, 0 ≤ f b := concretePdfGradientBound.density_nonneg θ
  have hf_le : ∀ b : Bool, f b ≤ 1 := fun b ↦
    hf_sum ▸ Finset.single_le_sum (fun b' _ ↦ hf_nn b') (Finset.mem_univ b)
  have hfMix_pos : ∀ b : Bool, 0 < fMix b := fun b ↦ by have := hf_nn b; dsimp [fMix]; linarith
  have hfMix_bounds : ∀ b : Bool, (1 / 4 : ℝ) ≤ fMix b ∧ fMix b ≤ 3 / 4 := fun b ↦ by
    have := hf_nn b; have := hf_le b; dsimp [fMix]; constructor <;> linarith
  have hfMix_sum : fMix true + fMix false = 1 := by
    have hsum : f true + f false = 1 := by simpa [Fintype.sum_bool] using hf_sum
    simp only [fMix]; linarith
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 1, by
    dsimp only [U]; rw [concreteRiskEnvelopeSpec_envelope_eq, Set.mem_ofPred_eq]
    exact ⟨fun _ ↦ ⟨zero_le_one, one_le_two⟩,
      by simpa [one_mul] using concretePdfGradientBound.integral_density θ⟩⟩
  have hU_sub : U ⊆ densitySimplex Measure.count f := fun ξ hξ ↦ by
    dsimp only [U] at hξ; rw [concreteRiskEnvelopeSpec_envelope_eq, Set.mem_ofPred_eq] at hξ
    exact ⟨measurable_of_countable ξ, fun b ↦ (hξ.1 b).1, hξ.2⟩
  have hcoh_lp := isCoherentRiskMeasure_lpTopDensityEnvelopeRisk hf_nn hU_ne hU_sub
  have hUMix_eq : UMix = (⋂ b : Bool, (fun ξ : Bool → ℝ ↦ ξ b) ⁻¹' Set.Icc (0 : ℝ) 2) ∩
      {ξ : Bool → ℝ | ∑ b, ξ b * fMix b = 1} := by
    ext ξ; simp only [UMix, concreteRiskEnvelopeSpec_envelope_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, integral_count]
  have hUMix_ne : UMix.Nonempty := ⟨fun _ ↦ 1, by
    rw [hUMix_eq]
    exact ⟨Set.mem_iInter.mpr fun _ ↦ ⟨zero_le_one, one_le_two⟩, by
      simpa [Fintype.sum_bool] using hfMix_sum⟩⟩
  have hUMix_conv : Convex ℝ UMix := fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ by
    dsimp only [UMix] at h₁ h₂ ⊢
    rw [concreteRiskEnvelopeSpec_envelope_eq, Set.mem_ofPred_eq] at h₁ h₂ ⊢
    refine ⟨fun k ↦ ⟨add_nonneg (mul_nonneg ha (h₁.1 k).1) (mul_nonneg hb (h₂.1 k).1), ?_⟩, ?_⟩
    · calc (a • ξ₁ + b • ξ₂) k = a * ξ₁ k + b * ξ₂ k := rfl
        _ ≤ a * 2 + b * 2 := add_le_add
            (mul_le_mul_of_nonneg_left (h₁.1 k).2 ha) (mul_le_mul_of_nonneg_left (h₂.1 k).2 hb)
        _ = 2 := by rw [← add_mul, hab, one_mul]
    · rw [integral_count] at h₁ h₂ ⊢
      have hfn : ∀ k, (a • ξ₁ + b • ξ₂) k * fMix k =
          a * (ξ₁ k * fMix k) + b * (ξ₂ k * fMix k) := fun k ↦ by simp; ring
      simp_rw [hfn, Finset.sum_add_distrib, ← Finset.mul_sum, h₁.2, h₂.2, mul_one, hab]
  have hUMix_closed : IsClosed UMix := by
    rw [hUMix_eq]
    exact (isClosed_iInter fun b ↦
      isClosed_Icc.preimage (f := fun ξ : Bool → ℝ ↦ ξ b) (continuous_apply b)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hUMix_bdd : Bornology.IsBounded UMix := by
    have hbox : IsCompact (Set.univ.pi fun _ : Bool ↦ Set.Icc (0 : ℝ) 2) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.isBounded.subset fun ξ hξ b _ ↦ ?_
    rw [hUMix_eq] at hξ; exact Set.mem_iInter.mp hξ.1 b
  have hUMix_sub : UMix ⊆ {ξ | (∀ b, 0 ≤ ξ b) ∧ ∑ b, ξ b * fMix b = 1} := fun ξ hξ ↦ by
    rw [hUMix_eq] at hξ; exact ⟨fun b ↦ (Set.mem_iInter.mp hξ.1 b).1, hξ.2⟩
  have hmax : ∀ Z : Bool → ℝ,
      IsGreatest ((fun ξ : Bool → ℝ ↦ ∑ b, ξ b * fMix b * Z b) '' UMix) (ρ Z) := fun Z ↦ by
    obtain ⟨_, _, hmaxZ⟩ :=
      exists_isGreatest_densityEnvelope_fintype fMix hUMix_ne hUMix_closed hUMix_bdd Z
    have hsum : (fun ξ' : Bool → ℝ ↦ ∫ b, ξ' b * fMix b * Z b ∂Measure.count) =
        fun ξ' : Bool → ℝ ↦ ∑ b, ξ' b * fMix b * Z b := funext fun ξ' ↦ integral_count _
    dsimp only [ρ]; rwa [densityEnvelopeRisk_apply, hsum, hmaxZ.csSup_eq]
  have hcoh_mix := (isCoherentRiskMeasure_iff_dualEnvelope_fintype hfMix_pos ρ).mpr
    ⟨UMix, hUMix_ne, hUMix_conv, hUMix_closed, hUMix_bdd, hUMix_sub, hmax⟩
  let ξ₀ : Bool → ℝ := fun b ↦ 1 + (if b then fMix false else -fMix true) * (1 / 2)
  have hξ₀_mem : ξ₀ ∈ UMix := by
    rw [hUMix_eq]
    refine ⟨Set.mem_iInter.mpr fun b ↦ ?_, ?_⟩
    · cases b <;> simp only [Set.mem_preimage, Set.mem_Icc, ξ₀, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> linarith [(hfMix_bounds true).1, (hfMix_bounds true).2,
          (hfMix_bounds false).1, (hfMix_bounds false).2]
    · simp only [Set.mem_ofPred_eq, Fintype.sum_bool, ξ₀, ↓reduceIte, Bool.false_eq_true]
      linear_combination hfMix_sum
  have hξ₀_ne : ξ₀ ≠ fun _ ↦ 1 := fun heq ↦ by
    have hval := congrFun heq true
    simp only [ξ₀, ↓reduceIte] at hval; linarith [(hfMix_bounds false).1]
  exact ⟨hcoh_lp, hcoh_mix,
    (isCoherentRiskMeasure_iff_dualEnvelope_fintype hfMix_pos ρ).mp hcoh_mix,
    ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩⟩

/-- Non-degenerate witness of `hasDerivAt_integral_of_open_dominated`,
`deriv_integral_of_open_dominated`, `PdfGradientBound.isProbabilityMeasure_law`, and
`PdfGradientBound.integral_law_eq` on `concretePdfGradientBound`: for `Z = ![20, 60]`, the
expected return under `concretePdfGradientBound.law θ` is differentiable on `Set.Ioo (-2) 2`. -/
theorem concretePdfGradientBound_leibniz_witness :
    let Z : Bool → ℝ := fun b ↦ if b then 60 else 20
    (∀ θ : ℝ, IsProbabilityMeasure (concretePdfGradientBound.law θ)) ∧
      (∀ θ ∈ Set.Ioo (-2 : ℝ) 2,
        HasDerivAt (fun t ↦ ∫ b, Z b ∂(concretePdfGradientBound.law t))
          (∫ b, concretePdfGradientBound.gradDensity θ b 1 * Z b ∂Measure.count) θ) ∧
      deriv (fun t ↦ ∫ b, Z b ∂(concretePdfGradientBound.law t)) 0 =
        ∫ b, concretePdfGradientBound.gradDensity 0 b 1 * Z b ∂Measure.count := by
  intro Z
  have hlaw : (fun t ↦ ∫ b, Z b ∂(concretePdfGradientBound.law t)) =
      fun t ↦ ∫ b, concretePdfGradientBound.density t b * Z b ∂Measure.count :=
    funext fun t ↦ by simpa [smul_eq_mul] using concretePdfGradientBound.integral_law_eq t Z
  have hOpen : IsOpen (Set.Ioo (-2 : ℝ) 2) := isOpen_Ioo
  have hFDeriv : ∀ᵐ b ∂Measure.count, ∀ θ ∈ Set.Ioo (-2 : ℝ) 2,
      HasDerivAt (fun t ↦ concretePdfGradientBound.density t b * Z b)
        (concretePdfGradientBound.gradDensity θ b 1 * Z b) θ :=
    concretePdfGradientBound.hasFDerivAt_density.mono fun b hb θ _ ↦
      (hb θ).hasDerivAt.mul_const (Z b)
  have hBdd : ∀ᵐ b ∂Measure.count, ∀ θ ∈ Set.Ioo (-2 : ℝ) 2,
      |concretePdfGradientBound.gradDensity θ b 1 * Z b| ≤
        concretePdfGradientBound.bound * |Z b| :=
    concretePdfGradientBound.norm_gradDensity_le.mono fun b hb θ _ ↦ by
      rw [abs_mul]
      have h1 : |concretePdfGradientBound.gradDensity θ b 1| ≤ concretePdfGradientBound.bound := by
        have hle := (concretePdfGradientBound.gradDensity θ b).le_opNorm (1 : ℝ)
        rw [Real.norm_eq_abs, norm_one, mul_one] at hle; exact hle.trans (hb θ)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (Z b))
  have hderiv_all := hasDerivAt_integral_of_open_dominated hOpen
    (fun _ _ ↦ Integrable.of_finite) hFDeriv Integrable.of_finite hBdd
  refine ⟨concretePdfGradientBound.isProbabilityMeasure_law,
    fun θ hθ ↦ hlaw ▸ (hderiv_all θ hθ).2, ?_⟩
  rw [hlaw]
  exact deriv_integral_of_open_dominated hOpen (fun _ _ ↦ Integrable.of_finite) hFDeriv
    Integrable.of_finite hBdd (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2)

end ConcreteDualAndLeibnizWitnesses

end Papers.arxiv_2405_14749

end
