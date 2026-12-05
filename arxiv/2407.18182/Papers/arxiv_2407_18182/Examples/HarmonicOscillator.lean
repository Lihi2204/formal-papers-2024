module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Optimization.VariationalAnalysis.CompositeProximal
public import Papers.arxiv_2407_18182.Examples.Models
public import Papers.arxiv_2407_18182.GradientRegularity

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Uncertain Harmonic Oscillator Optimal Control Problem (Section 8.1)

Formalizes the uncertain harmonic oscillator benchmark problem of Melnikov and Milz
(`arXiv:2407.18182v2`, Section 8.1, inspired by Phelps,
Royset, and Gong 2016): the 5-dimensional hyperrectangle parameter space $\Xi$ with independent
uniform coordinates, affine rotational dynamics $\dot{x} = A(\xi_1) x + u + (\xi_2, \xi_3)^\top$,
terminal energy cost $\frac{1}{2}\|x(1, \xi)\|^2$, control regularizer
$\psi(u) = \frac{10^{-3}}{2}\|u\|_{L^2}^2 + \iota_{\{\|u_i\|_{L^\infty} \le 3\}}(u)$, joint
verification of all standing boundedness, properness, lower semicontinuity, strong convexity,
invariant compact tube, dynamical/cost regularity, and $L^2$-integrability assumptions,
convexity and strong convexity via affine trajectory linearity, unique existence of population and
SAA minimizers, and continuity, strong Bochner measurability, and Borel measurability of the SAA
minimizer mapping, under standard Lean axioms.

## Main declarations

- Parameter space & dynamics: `HarmonicParam`, `harmonicSupport`, `HarmonicXi`,
  `harmonicMeasure`, `harmonicNominalVec`, `harmonicNominalXi`, `harmonicF0`, `harmonicF1`,
  `harmonicX0`, `harmonicCost`, `harmonicAlpha`, `harmonicBoxRadius`, `harmonicBoxSet`,
  `harmonicPsi`.
- Joint assumption verification: `isBoundedControlRegularizer_harmonicPsi`,
  `isProperPotential_harmonicPsi`, `lowerSemicontinuous_harmonicPsi`,
  `isStronglyConvexPotential_harmonicPsi`, `harmonicTube`, `hasInvariantCompactTube_harmonic`,
  `hasDynamicalCostRegularity_harmonic`, `memLp_reducedCost_harmonic`.
- Affine linearity, unique minimizers & measurability: `stateTraj_harmonic_affine_comb`,
  `convexOn_reducedCost_harmonic`, `convexOn_expectedReducedCost_harmonic`,
  `convexOn_refReducedCost_harmonic`, `harmonicTrueMinimizer`, `harmonicSAAMinimizer`,
  `isMinOn_harmonicTrueMinimizer`, `isMinOn_harmonicSAAMinimizer`,
  `continuous_harmonicSAAMinimizer`, `stronglyMeasurable_harmonicSAAMinimizer`,
  `measurable_borel_harmonicSAAMinimizer`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8.1 (`\label{sec:harmonicoscillator}`, lines 1297–1383).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Harmonic Oscillator Parameter Space, Dynamics, Cost, and Regularizer -/

section HarmonicSetup

/-- Ambient Euclidean parameter space $\mathbb{R}^5$ for the harmonic oscillator. -/
abbrev HarmonicParam : Type := Fin 5 → ℝ

/-- Lower endpoints $[0, -5, -5, -1/2, -1/2]$ of the harmonic oscillator parameter intervals. -/
noncomputable def harmonicLo : Fin 5 → ℝ := ![0, -5, -5, -(1 / 2 : ℝ), -(1 / 2 : ℝ)]

/-- Upper endpoints $[2\pi, 5, 5, 1/2, 1/2]$ of the harmonic oscillator parameter intervals. -/
noncomputable def harmonicHi : Fin 5 → ℝ := ![2 * Real.pi, 5, 5, (1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Closed parameter hyperrectangle
$\Xi = [0, 2\pi] \times [-5, 5]^2 \times [-1/2, 1/2]^2 \subset \mathbb{R}^5$. -/
noncomputable abbrev harmonicSupport : Set HarmonicParam :=
  hyperrectSupport harmonicLo harmonicHi

theorem harmonicSupport_def :
    harmonicSupport = hyperrectSupport harmonicLo harmonicHi := by rfl

@[grind =]
theorem mem_harmonicSupport_iff {x : HarmonicParam} :
    x ∈ harmonicSupport ↔ ∀ j, harmonicLo j ≤ x j ∧ x j ≤ harmonicHi j :=
  mem_hyperrectSupport_iff

/-- Parameter sample space $\Xi$ for the uncertain harmonic oscillator. -/
abbrev HarmonicXi : Type := ↥harmonicSupport

theorem harmonicLo_lt_harmonicHi (j : Fin 5) : harmonicLo j < harmonicHi j := by
  fin_cases j
  · simp only [harmonicLo, harmonicHi, Fin.zero_eta, Matrix.cons_val_zero]
    exact mul_pos two_pos Real.pi_pos
  all_goals simp [harmonicLo, harmonicHi]

/-- Product uniform probability measure on `HarmonicXi`. -/
noncomputable def harmonicMeasure : Measure HarmonicXi :=
  hyperrectMeasure harmonicLo harmonicHi

theorem harmonicMeasure_def : harmonicMeasure = hyperrectMeasure harmonicLo harmonicHi := by rfl

/-- `harmonicMeasure` is a probability measure on `HarmonicXi`. -/
theorem isProbabilityMeasure_harmonicMeasure : IsProbabilityMeasure harmonicMeasure :=
  isProbabilityMeasure_hyperrectMeasure harmonicLo_lt_harmonicHi

/-- The five uncertainty coordinates of `HarmonicXi` are mutually independent under
`harmonicMeasure`. -/
theorem iIndepFun_harmonicMeasure :
    ProbabilityTheory.iIndepFun (fun i (ξ : HarmonicXi) ↦ (ξ : HarmonicParam) i)
      harmonicMeasure :=
  iIndepFun_hyperrectMeasure harmonicLo_lt_harmonicHi

/-- Coordinate marginals under `harmonicMeasure` are uniform interval measures. -/
theorem map_coord_harmonicMeasure (i : Fin 5) :
    Measure.map (fun ξ : HarmonicXi ↦ (ξ : HarmonicParam) i) harmonicMeasure =
      uniformIntervalMeasure (harmonicLo i) (harmonicHi i) :=
  map_coord_hyperrectMeasure harmonicLo_lt_harmonicHi i

/-- Polish space structure on `HarmonicXi`. -/
theorem polishSpace_harmonicXi : PolishSpace HarmonicXi :=
  polishSpace_hyperrectSupport harmonicLo harmonicHi

/-- Compactness of `HarmonicXi`. -/
theorem compactSpace_harmonicXi : CompactSpace HarmonicXi :=
  compactSpace_hyperrectSupport harmonicLo harmonicHi

/-- Nominal parameter vector $\bar\xi = \mathbb{E}[\xi] = (\pi, 0, 0, 0, 0)$ in $\mathbb{R}^5$. -/
noncomputable def harmonicNominalVec : HarmonicParam := ![Real.pi, 0, 0, 0, 0]

theorem harmonicNominalVec_def : harmonicNominalVec = ![Real.pi, 0, 0, 0, 0] := by rfl

/-- Nominal parameter point inside `HarmonicXi`. -/
noncomputable def harmonicNominalXi : HarmonicXi :=
  ⟨harmonicNominalVec, mem_harmonicSupport_iff.mpr fun j ↦ by
    fin_cases j
    · simp only [harmonicLo, harmonicHi, harmonicNominalVec, Fin.zero_eta, Matrix.cons_val_zero]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    all_goals simp [harmonicLo, harmonicHi, harmonicNominalVec]⟩

instance : Nonempty HarmonicXi := ⟨harmonicNominalXi⟩

@[simp, grind =]
theorem harmonicNominalXi_coe :
    (harmonicNominalXi : HarmonicParam) = harmonicNominalVec := by rfl

/-- Exact Bochner expectation $\mathbb{E}[\xi] = (\pi, 0, 0, 0, 0)$ under `harmonicMeasure`. -/
theorem integral_val_harmonicMeasure :
    ∫ ξ : HarmonicXi, (ξ : HarmonicParam) ∂harmonicMeasure = harmonicNominalVec := by
  rw [harmonicMeasure_def, integral_val_hyperrectMeasure harmonicLo_lt_harmonicHi]
  ext j
  fin_cases j <;> simp [harmonicLo, harmonicHi, harmonicNominalVec]

theorem harmonic_param_bounds (ξ : HarmonicXi) (j : Fin 5) :
    harmonicLo j ≤ ξ.1 j ∧ ξ.1 j ≤ harmonicHi j :=
  mem_harmonicSupport_iff.mp ξ.2 j

private noncomputable def p2 (j : Fin 2) : StateSpace 2 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma p2_apply (j : Fin 2) (x : StateSpace 2) : p2 j x = x j := by rfl

private noncomputable def e2 (j : Fin 2) : StateSpace 2 :=
  WithLp.toLp 2 (Pi.single j (1 : ℝ))

private noncomputable def rot90CLM : StateSpace 2 →L[ℝ] StateSpace 2 :=
  (p2 0).smulRight (e2 1) - (p2 1).smulRight (e2 0)

private lemma rot90CLM_apply (x : StateSpace 2) :
    rot90CLM x = WithLp.toLp 2 ![-x 1, x 0] := by
  ext i
  fin_cases i <;> simp [rot90CLM, e2, p2_apply]

private lemma norm_rot90CLM_apply (x : StateSpace 2) : ‖rot90CLM x‖ = ‖x‖ := by
  rw [rot90CLM_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private lemma norm_rot90CLM_le : ‖rot90CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_rot90CLM_apply]

private noncomputable def harmonicMat (ξ : HarmonicXi) : StateSpace 2 →L[ℝ] StateSpace 2 :=
  (ξ.1 0) • rot90CLM

private noncomputable def harmonicShift (ξ : HarmonicXi) : StateSpace 2 :=
  WithLp.toLp 2 ![ξ.1 1, ξ.1 2]

/-- Affine drift $f_0(x, \xi) = (-\xi_1 x_2 + \xi_2, \xi_1 x_1 + \xi_3)^\top$ of the uncertain
harmonic oscillator. -/
noncomputable def harmonicF0 (x : StateSpace 2) (ξ : HarmonicXi) : StateSpace 2 :=
  harmonicMat ξ x + harmonicShift ξ

theorem harmonicF0_def :
    harmonicF0 = fun (x : StateSpace 2) (ξ : HarmonicXi) ↦
      WithLp.toLp 2 ![-(ξ.1 0) * x 1 + ξ.1 1, (ξ.1 0) * x 0 + ξ.1 2] := by
  ext x ξ i
  fin_cases i <;>
    simp [harmonicF0, harmonicMat, harmonicShift, rot90CLM_apply, smul_apply]

@[simp, grind =]
theorem harmonicF0_apply (x : StateSpace 2) (ξ : HarmonicXi) :
    harmonicF0 x ξ = WithLp.toLp 2 ![-(ξ.1 0) * x 1 + ξ.1 1, (ξ.1 0) * x 0 + ξ.1 2] := by
  rw [harmonicF0_def]

/-- Identity control matrix $f_1(x, \xi) = I_2 \in \mathbb{R}^{2 \times 2}$. -/
noncomputable def harmonicF1 (_ : StateSpace 2) (_ : HarmonicXi) : ControlMatrix 2 2 :=
  ContinuousLinearMap.id ℝ (StateSpace 2)

theorem harmonicF1_def :
    harmonicF1 = fun (_ : StateSpace 2) (_ : HarmonicXi) ↦
      ContinuousLinearMap.id ℝ (StateSpace 2) := by rfl

@[simp, grind =]
theorem harmonicF1_apply (x : StateSpace 2) (ξ : HarmonicXi) :
    harmonicF1 x ξ = ContinuousLinearMap.id ℝ (StateSpace 2) := by rfl

/-- Initial state $x_0(\xi) = (1 + \xi_4, \xi_5)^\top$. -/
noncomputable def harmonicX0 (ξ : HarmonicXi) : StateSpace 2 :=
  WithLp.toLp 2 ![1 + ξ.1 3, ξ.1 4]

theorem harmonicX0_def : harmonicX0 = fun ξ : HarmonicXi ↦ WithLp.toLp 2 ![1 + ξ.1 3, ξ.1 4] :=
  by rfl

@[simp, grind =]
theorem harmonicX0_apply (ξ : HarmonicXi) :
    harmonicX0 ξ = WithLp.toLp 2 ![1 + ξ.1 3, ξ.1 4] := by rfl

/-- Terminal energy cost $F(x, \xi) = \frac{1}{2} \|x\|_2^2 = \frac{1}{2}(x_1^2 + x_2^2)$. -/
noncomputable def harmonicCost (x : StateSpace 2) (_ : HarmonicXi) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem harmonicCost_def :
    harmonicCost = fun (x : StateSpace 2) (_ : HarmonicXi) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem harmonicCost_apply (x : StateSpace 2) (ξ : HarmonicXi) :
    harmonicCost x ξ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

theorem harmonicCost_eq_coord_sq (x : StateSpace 2) (ξ : HarmonicXi) :
    harmonicCost x ξ = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [harmonicCost_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Regularization parameter $\alpha = 10^{-3}$. -/
def harmonicAlpha : ℝ := 1e-3

theorem harmonicAlpha_def : harmonicAlpha = 1e-3 := by rfl

theorem harmonicAlpha_pos : 0 < harmonicAlpha := by rw [harmonicAlpha_def]; norm_num

/-- Tight Euclidean $L^\infty$ control radius $r_\psi = 3\sqrt{2}$ for box constraints
$\|u_i\|_{L^\infty} \le 3$ ($i = 1, 2$). -/
noncomputable def harmonicBoxRadius : ℝ := 3 * Real.sqrt 2

theorem harmonicBoxRadius_def : harmonicBoxRadius = 3 * Real.sqrt 2 := by rfl

theorem harmonicBoxRadius_pos : 0 < harmonicBoxRadius := by
  rw [harmonicBoxRadius_def]; positivity

/-- Admissible box control set $\{u \in L^2(0, 1; \mathbb{R}^2) \mid \|u_i\|_{L^\infty} \le 3,\,
i = 1, 2\}$. -/
def harmonicBoxSet : Set (ControlSpace 2) :=
  {u | ∀ i : Fin 2, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), |u t i| ≤ 3}

theorem harmonicBoxSet_def :
    harmonicBoxSet = {u : ControlSpace 2 |
      ∀ i : Fin 2, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), |u t i| ≤ 3} := by
  rfl

@[simp, grind =]
theorem mem_harmonicBoxSet_iff {u : ControlSpace 2} :
    u ∈ harmonicBoxSet ↔
      ∀ i : Fin 2, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), |u t i| ≤ 3 :=
  Iff.rfl

/-- Exact equivalence between `harmonicBoxSet` and coordinatewise `eLpNorm · ⊤ ≤ 3`. -/
theorem mem_harmonicBoxSet_iff_eLpNorm_coord_le {u : ControlSpace 2} :
    u ∈ harmonicBoxSet ↔ ∀ i : Fin 2,
      MeasureTheory.eLpNorm (fun t ↦ u t i) ⊤
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal 3 := by
  refine forall_congr' fun i ↦ ?_
  have hasm : AEStronglyMeasurable (fun t ↦ u t i)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  rw [eLpNorm_exponent_top hasm]
  constructor
  · intro h
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [h] with t ht
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ht
  · intro h
    filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ u t i)
      (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht
    have hle : ‖u t i‖ₑ ≤ ENNReal.ofReal 3 := ht.trans h
    rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle

/-- Control regularizer
$\psi(u) = \frac{\alpha}{2} \|u\|_{L^2(0, 1; \mathbb{R}^2)}^2 + \iota_{\mathrm{box}}(u)$. -/
noncomputable def harmonicPsi (u : ControlSpace 2) : EReal :=
  ((harmonicAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + VariationalAnalysis.charIndicator harmonicBoxSet u

theorem harmonicPsi_def (u : ControlSpace 2) :
    harmonicPsi u =
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u := by rfl

@[simp, grind =]
theorem harmonicPsi_apply (u : ControlSpace 2) :
    harmonicPsi u =
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u := by rfl

@[simp, grind =]
theorem effectiveDomain_harmonicPsi :
    VariationalAnalysis.effectiveDomain harmonicPsi = harmonicBoxSet := by
  have heq : harmonicPsi = fun u ↦
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u :=
    funext fun u ↦ by rw [harmonicPsi_def, add_zero]
  rw [heq]
  exact VariationalAnalysis.effectiveDomain_quad_add_indicator harmonicBoxSet 0 harmonicAlpha

end HarmonicSetup

/-! ### 2. Verification of Standing Regularity, Tube, and Integrability Assumptions -/

section AssumptionVerification

/-- Closedness of `harmonicBoxSet` in `ControlSpace 2`. -/
theorem isClosed_harmonicBoxSet : IsClosed harmonicBoxSet := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq u hmem htend
  rw [mem_harmonicBoxSet_iff]
  intro i
  obtain ⟨sub, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun k ↦
    mem_harmonicBoxSet_iff.mp (hmem (sub k)) i] with t ht htk
  have hi : Tendsto (fun k ↦ seq (sub k) t i) atTop (𝓝 (u t i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).tendsto _).comp ht
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hi) (Eventually.of_forall htk)

/-- Convexity of `harmonicBoxSet` in `ControlSpace 2`. -/
theorem convex_harmonicBoxSet : Convex ℝ harmonicBoxSet := by
  intro u hu v hv a b ha hb hab
  rw [mem_harmonicBoxSet_iff] at hu hv ⊢
  intro i
  have hae : (a • u + b • v : ControlSpace 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      a • ⇑u + b • ⇑v :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
  filter_upwards [hae, hu i, hv i] with t hτ h1 h2
  have hval : (a • u + b • v : ControlSpace 2) t i = a * u t i + b * v t i := by rw [hτ]; rfl
  rw [hval]
  calc |a * u t i + b * v t i|
    _ ≤ |a * u t i| + |b * v t i| := abs_add_le _ _
    _ = a * |u t i| + b * |v t i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 3 + b * 3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 hb)
    _ = 3 := by linear_combination 3 * hab

theorem zero_mem_harmonicBoxSet : (0 : ControlSpace 2) ∈ harmonicBoxSet := by
  rw [mem_harmonicBoxSet_iff]
  intro i
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
    (volume.restrict (Ioo (0 : ℝ) 1))] with t ht
  rw [ht]
  norm_num

/-- `harmonicPsi` satisfies `IsBoundedControlRegularizer` with tight Euclidean radius
$r_\psi = 3\sqrt{2}$. -/
theorem isBoundedControlRegularizer_harmonicPsi :
    IsBoundedControlRegularizer harmonicPsi harmonicBoxRadius := by
  refine ⟨harmonicBoxRadius_pos, fun u hu ↦ ?_⟩
  have hmem : u ∈ harmonicBoxSet := by
    by_contra hnot
    apply hu
    rw [harmonicPsi_def, VariationalAnalysis.charIndicator_of_notMem hnot, EReal.coe_add_top]
  rw [mem_lInftyClosedBall_iff]
  refine ⟨harmonicBoxRadius_pos.le, ?_⟩
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [mem_harmonicBoxSet_iff.mp hmem 0,
    mem_harmonicBoxSet_iff.mp hmem 1] with t ht0 ht1
  have hnorm : ‖u t‖ ≤ harmonicBoxRadius := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, harmonicBoxRadius_def]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : u t 0 ^ 2 + u t 1 ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
      have h0 : u t 0 ^ 2 ≤ 3 ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg] using ht0)
      have h1 : u t 1 ^ 2 ≤ 3 ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg] using ht1)
      nlinarith [Real.sq_sqrt zero_le_two]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Properness of `harmonicPsi` on `ControlSpace 2`. -/
theorem isProperPotential_harmonicPsi :
    VariationalAnalysis.IsProperPotential harmonicPsi := by
  have heq : harmonicPsi = fun u ↦
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u :=
    funext fun u ↦ by rw [harmonicPsi_def, add_zero]
  rw [heq, VariationalAnalysis.isProperPotential_quad_add_indicator_iff]
  exact ⟨0, zero_mem_harmonicBoxSet⟩

/-- Lower semicontinuity of `harmonicPsi` on `ControlSpace 2`. -/
theorem lowerSemicontinuous_harmonicPsi : LowerSemicontinuous harmonicPsi := by
  have heq : harmonicPsi = fun u ↦
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 + (0 : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u :=
    funext fun u ↦ by rw [harmonicPsi_def, add_zero]
  rw [heq]
  exact VariationalAnalysis.lowerSemicontinuous_quad_add_indicator harmonicAlpha
    isClosed_harmonicBoxSet continuous_zero.continuousOn

/-- $\alpha$-strong convexity ($\alpha = 10^{-3}$) of `harmonicPsi` on `ControlSpace 2`. -/
theorem isStronglyConvexPotential_harmonicPsi :
    VariationalAnalysis.IsStronglyConvexPotential harmonicPsi harmonicAlpha := by
  have heq : harmonicPsi = fun u ↦
      ((harmonicAlpha / 2 * ‖u‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator harmonicBoxSet u :=
    funext harmonicPsi_def
  rw [heq]
  exact VariationalAnalysis.isStronglyConvexPotential_quad_add_charIndicator
    harmonicAlpha_pos convex_harmonicBoxSet

/-- Global Lipschitz bound `Lf = 8` dominating $\max(2\pi, 5\sqrt{2}, 1)$. -/
def harmonicLf : ℝ := 8

theorem harmonicLf_def : harmonicLf = 8 := by rfl

/-- Exact Euclidean bound $V_0 = \sqrt{5/2}$ on initial states `harmonicX0 ξ`. -/
noncomputable def harmonicV0 : ℝ := Real.sqrt (5 / 2)

theorem harmonicV0_def : harmonicV0 = Real.sqrt (5 / 2) := by rfl

/-- Grönwall tube radius $R_{\mathrm{tube}} = (1 + 2 r_\psi + V_0) e^{L_f'}$ for the harmonic
oscillator. -/
noncomputable def harmonicTubeRadius : ℝ :=
  (1 + 2 * harmonicBoxRadius + harmonicV0) *
    Real.exp (rhsLipschitzConst harmonicLf harmonicBoxRadius)

theorem harmonicTubeRadius_def :
    harmonicTubeRadius =
      (1 + 2 * harmonicBoxRadius + harmonicV0) *
        Real.exp (rhsLipschitzConst harmonicLf harmonicBoxRadius) := by rfl

/-- Compact convex invariant state tube `harmonicTube := closedBall 0 harmonicTubeRadius`. -/
noncomputable def harmonicTube : Set (StateSpace 2) := Metric.closedBall 0 harmonicTubeRadius

theorem harmonicTube_def : harmonicTube = Metric.closedBall 0 harmonicTubeRadius := by rfl

/-- Cost Lipschitz constant `LF' = harmonicTubeRadius + 1`. -/
noncomputable def harmonicLF' : ℝ := harmonicTubeRadius + 1

theorem harmonicLF'_def : harmonicLF' = harmonicTubeRadius + 1 := by rfl

theorem norm_harmonicX0_le (ξ : HarmonicXi) : ‖harmonicX0 ξ‖ ≤ harmonicV0 := by
  rw [harmonicX0_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, harmonicV0_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 := harmonic_param_bounds ξ 3
  have h4 := harmonic_param_bounds ξ 4
  simp [harmonicLo, harmonicHi] at h3 h4
  have h0_le : |1 + ξ.1 3| ≤ (3 / 2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_le : |ξ.1 4| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (1 + ξ.1 3) ^ 2 + (ξ.1 4) ^ 2 ≤ 5 / 2 := by
    have ha : (1 + ξ.1 3) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0_le 2
    have hb : (ξ.1 4) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1_le 2
    linarith
  exact Real.sqrt_le_sqrt hsq

theorem measurable_harmonicX0 : Measurable harmonicX0 := by
  have hc : Continuous harmonicX0 := by
    rw [harmonicX0_def]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact continuous_const.add ((continuous_apply 3).comp continuous_subtype_val)
    · exact (continuous_apply 4).comp continuous_subtype_val
  exact hc.measurable

private lemma norm_harmonicMat_le (ξ : HarmonicXi) : ‖harmonicMat ξ‖ ≤ harmonicLf := by
  have h0 := harmonic_param_bounds ξ 0
  simp only [harmonicLo, harmonicHi, Matrix.cons_val_zero] at h0
  have habs : |ξ.1 0| ≤ harmonicLf := by
    rw [abs_of_nonneg h0.1, harmonicLf_def]; linarith [Real.pi_lt_four]
  refine (norm_smul_le (ξ.1 0) rot90CLM).trans ?_
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right norm_rot90CLM_le (abs_nonneg _)).trans_eq'
    (mul_comm _ _) |>.trans (by linarith [norm_rot90CLM_le, mul_one |ξ.1 0|])

private lemma norm_harmonicShift_le (ξ : HarmonicXi) : ‖harmonicShift ξ‖ ≤ harmonicLf := by
  rw [harmonicShift, EuclideanSpace.norm_eq, Fin.sum_univ_two, harmonicLf_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h1 := harmonic_param_bounds ξ 1
  have h2 := harmonic_param_bounds ξ 2
  simp only [harmonicLo, harmonicHi, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero] at h1 h2
  have ha : (ξ.1 1) ^ 2 ≤ 25 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr h1) 2).trans_eq (by norm_num)
  have hb : (ξ.1 2) ^ 2 ≤ 25 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr h2) 2).trans_eq (by norm_num)
  have hsq : (ξ.1 1) ^ 2 + (ξ.1 2) ^ 2 ≤ 8 ^ 2 := by linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

/-- `HasInvariantCompactTube` verification for the uncertain harmonic oscillator on `harmonicTube`.
-/
theorem hasInvariantCompactTube_harmonic :
    HasInvariantCompactTube harmonicF0 harmonicF1 harmonicX0 harmonicBoxRadius harmonicTube := by
  have hLf : 0 < harmonicLf := by rw [harmonicLf_def]; norm_num
  have hV₀ : 0 ≤ harmonicV0 := by rw [harmonicV0_def]; exact Real.sqrt_nonneg _
  rw [harmonicTube_def, harmonicTubeRadius_def]
  refine hasInvariantCompactTube_of_global_lipschitz hLf harmonicBoxRadius_pos hV₀ ?_ ?_ ?_ ?_
    norm_harmonicX0_le
  · intro ξ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLf.le]
    have hsub : harmonicF0 x ξ - harmonicF0 y ξ = harmonicMat ξ (x - y) := by
      simp only [harmonicF0, add_sub_add_right_eq_sub, map_sub]
    rw [hsub]
    exact ((harmonicMat ξ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_harmonicMat_le ξ) (norm_nonneg _))
  · intro ξ
    exact (LipschitzWith.const (ContinuousLinearMap.id ℝ (StateSpace 2))).weaken
      (zero_le (a := Real.toNNReal harmonicLf))
  · intro ξ
    simpa [harmonicF0, map_zero, zero_add] using norm_harmonicShift_le ξ
  · intro _ _
    exact ContinuousLinearMap.norm_id_le.trans (by rw [harmonicLf_def]; norm_num)

private lemma harmonicTubeRadius_ge_one : 1 ≤ harmonicTubeRadius := by
  have hrψ := harmonicBoxRadius_pos
  have hV₀ : 0 ≤ harmonicV0 := by rw [harmonicV0_def]; exact Real.sqrt_nonneg _
  have hLf : 0 ≤ harmonicLf := by rw [harmonicLf_def]; norm_num
  have hLf' : 0 ≤ rhsLipschitzConst harmonicLf harmonicBoxRadius :=
    (rhsLipschitzConst_pos (by rw [harmonicLf_def]; norm_num) harmonicBoxRadius).le
  rw [harmonicTubeRadius_def]
  have hexp : 1 ≤ Real.exp (rhsLipschitzConst harmonicLf harmonicBoxRadius) :=
    Real.one_le_exp hLf'
  nlinarith

/-- `HasDynamicalCostRegularity` verification for the uncertain harmonic oscillator on
`harmonicTube` with explicit constants `(harmonicLf, harmonicLF')`. -/
theorem hasDynamicalCostRegularity_harmonic :
    HasDynamicalCostRegularity harmonicF0 harmonicF1 harmonicCost harmonicTube
      harmonicLf harmonicLF' := by
  have hLf : 0 < harmonicLf := by rw [harmonicLf_def]; norm_num
  have hR1 := harmonicTubeRadius_ge_one
  have hLF' : 0 < harmonicLF' := by rw [harmonicLF'_def]; linarith
  have hdf₀ : ∀ ξ x, fderiv ℝ (fun y ↦ harmonicF0 y ξ) x = harmonicMat ξ := fun ξ x ↦ by
    change fderiv ℝ (⇑(harmonicMat ξ) + fun _ ↦ harmonicShift ξ) x = _
    have hd := (harmonicMat ξ).hasFDerivAt.add (hasFDerivAt_const (harmonicShift ξ) x)
    simpa only [add_zero] using hd.fderiv
  have hdf₁ : ∀ ξ x, fderiv ℝ (fun y ↦ harmonicF1 y ξ) x = 0 := fun ξ x ↦ by
    change fderiv ℝ (fun _ : StateSpace 2 ↦ ContinuousLinearMap.id ℝ (StateSpace 2)) x = 0
    simp only [fderiv_const_apply]
  have hdfF : ∀ (ξ : HarmonicXi) (x : StateSpace 2),
      fderiv ℝ (fun y ↦ harmonicCost y ξ) x = innerSL ℝ x := fun ξ x ↦ by
    have heq : (fun y ↦ harmonicCost y ξ) = fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := rfl
    rw [heq]
    have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
    have hEq : (1 / 2 : ℝ) • (2 • innerSL ℝ x) = innerSL ℝ x := by
      ext v; simp
    rw [hEq] at hd
    exact hd.fderiv
  rw [hasDynamicalCostRegularity_iff]
  refine ⟨⟨hLf, hLF'⟩, fun ξ ↦ ⟨?_, contDiff_const⟩, fun x _ ↦ ⟨?_, measurable_const, ?_,
      by simp_rw [hdf₁]; exact measurable_const⟩,
    ⟨fun ξ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_, ?_, ?_⟩, fun ξ ↦ ?_,
      fun _ _ ξ ↦ ?_⟩,
    ⟨fun x _ ↦ by rw [harmonicCost_apply]; positivity, fun _ ↦ ?_,
      fun _ _ ↦ ⟨measurable_const, by simp_rw [hdfF]; exact measurable_const⟩⟩,
    fun ξ ↦ ⟨Metric.ball 0 harmonicLF', Metric.isOpen_ball, ?_, ?_, ?_⟩⟩
  · change ContDiff ℝ 1 (fun y ↦ harmonicMat ξ y + harmonicShift ξ)
    exact (harmonicMat ξ).contDiff.add contDiff_const
  · have hc : Continuous (fun ξ : HarmonicXi ↦ harmonicF0 x ξ) := by
      simp_rw [harmonicF0_apply]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      fin_cases j <;> dsimp
      · exact ((((continuous_apply (A := fun _ : Fin 5 ↦ ℝ) 0).comp
          continuous_subtype_val).neg).mul continuous_const).add
          ((continuous_apply (A := fun _ : Fin 5 ↦ ℝ) 1).comp continuous_subtype_val)
      · exact (((continuous_apply (A := fun _ : Fin 5 ↦ ℝ) 0).comp
          continuous_subtype_val).mul continuous_const).add
          ((continuous_apply (A := fun _ : Fin 5 ↦ ℝ) 2).comp continuous_subtype_val)
    exact hc.measurable
  · simp_rw [hdf₀]
    have hc : Continuous (fun ξ : HarmonicXi ↦ harmonicMat ξ) :=
      ((continuous_apply 0).comp continuous_subtype_val).smul continuous_const
    exact hc.measurable
  · rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLf.le]
    have hsub : harmonicF0 x ξ - harmonicF0 y ξ = harmonicMat ξ (x - y) := by
      simp only [harmonicF0, add_sub_add_right_eq_sub, map_sub]
    rw [hsub]
    exact ((harmonicMat ξ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_harmonicMat_le ξ) (norm_nonneg _))
  · rw [lipschitzOnWith_univ]
    exact (LipschitzWith.const (ContinuousLinearMap.id ℝ (StateSpace 2))).weaken
      (zero_le (a := Real.toNNReal harmonicLf))
  · simp_rw [hdf₀]; rw [lipschitzOnWith_univ]
    exact (LipschitzWith.const (harmonicMat ξ)).weaken
      (zero_le (a := Real.toNNReal harmonicLf))
  · simp_rw [hdf₁]; rw [lipschitzOnWith_univ]
    exact (LipschitzWith.const (0 : StateSpace 2 →L[ℝ] ControlMatrix 2 2)).weaken
      (zero_le (a := Real.toNNReal harmonicLf))
  · simpa [harmonicF0, map_zero, zero_add] using norm_harmonicShift_le ξ
  · refine ⟨ContinuousLinearMap.norm_id_le.trans (by rw [harmonicLf_def]; norm_num), ?_⟩
    rw [hdf₁, ContinuousLinearMap.opNorm_zero]
    exact hLf.le
  · change ContDiff ℝ 1 (fun y : StateSpace 2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
    exact contDiff_const.mul (contDiff_norm_sq ℝ)
  · rw [harmonicTube_def, harmonicLF'_def]
    exact Metric.closedBall_subset_ball (lt_add_one harmonicTubeRadius)
  · refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (((contDiff_const.mul (contDiff_norm_sq ℝ) :
        ContDiff ℝ 1 (fun y : StateSpace 2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)).differentiable
          one_ne_zero x)))
      (fun x hx ↦ ?_) (convex_ball 0 harmonicLF')
    rw [hdfF ξ x, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hLF'.le,
      innerSL_apply_norm ℝ x]
    have h := Metric.mem_ball.mp hx
    rw [dist_zero_right] at h
    exact h.le
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [hdfF ξ x, hdfF ξ y, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLF'.le]
    have hsub : (innerSL ℝ x : StateSpace 2 →L[ℝ] ℝ) - innerSL ℝ y = innerSL ℝ (x - y) := by
      ext v; simp
    rw [hsub, innerSL_apply_norm ℝ (x - y)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by rw [harmonicLF'_def]; linarith)

/-- Uniform $L^2(\mathrm{harmonicMeasure})$ integrability (`MemLp 2`) of
$\xi \mapsto T(u, \xi)$ for every $u \in \mathbb{B}_{L^\infty}(0; 2 r_\psi)$. -/
theorem memLp_reducedCost_harmonic {u : ControlSpace 2}
    (hu : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius)) :
    MeasureTheory.MemLp
      (fun ξ : HarmonicXi ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ)
      2 harmonicMeasure := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  have hm := measurable_reducedCost hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic measurable_harmonicX0 hu
  refine MemLp.of_bound hm.aestronglyMeasurable ((1 / 2 : ℝ) * harmonicTubeRadius ^ 2)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hmem := stateTraj_mem_tube_all hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu ξ 1
  rw [harmonicTube_def, Metric.mem_closedBall, dist_zero_right] at hmem
  rw [reducedCost_apply, harmonicCost_apply, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (stateTraj harmonicF0 harmonicF1 harmonicX0 u ξ 1)]

/-- `Integrable` convenience consequence of `memLp_reducedCost_harmonic`. -/
theorem integrable_reducedCost_harmonic {u : ControlSpace 2}
    (hu : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius)) :
    Integrable
      (fun ξ : HarmonicXi ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ)
      harmonicMeasure := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  exact (memLp_reducedCost_harmonic hu).integrable one_le_two

end AssumptionVerification

/-! ### 3. Affine Trajectory Linearity, Unique Minimizers, and Continuous Measurability -/

section MinimizersAndMeasurability

private lemma convexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  dsimp only [smul_eq_mul]
  nlinarith

private lemma strictConvexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (α : ℝ) (hα : 0 < α) {S : Set H} (hS : Convex ℝ S) :
    StrictConvexOn ℝ S (fun u : H ↦ (α / 2) * ‖u‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have hnorm : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
      ring
    have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    linear_combination hnorm + a * b * hsub + (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab
  have hpos : 0 < (α / 2) * (a * b * ‖x - y‖ ^ 2) :=
    mul_pos (half_pos hα)
      (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))))
  dsimp only [smul_eq_mul]
  rw [hid]
  linarith

private lemma midpoint_strong_convex_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α : ℝ) (u v : H) :
    (α / 2) * ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 =
      (1 / 2 : ℝ) * ((α / 2) * ‖u‖ ^ 2) + (1 / 2 : ℝ) * ((α / 2) * ‖v‖ ^ 2) -
        (α / 8) * ‖u - v‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ u v
  have hsmul : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  rw [hsmul]
  linear_combination (α / 8) * hpar

/-- **Affine-in-control linearity of `stateTraj` for the harmonic oscillator**: for any
`u₁, u₂ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius)` and convex weights `a, b ≥ 0`, `a + b = 1`,
the trajectory at `a • u₁ + b • u₂` equals `a • x₁ + b • x₂` everywhere on `[0, 1]`. -/
theorem stateTraj_harmonic_affine_comb {u₁ u₂ : ControlSpace 2}
    (hu₁ : u₁ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius))
    (hu₂ : u₂ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ξ : HarmonicXi) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      stateTraj harmonicF0 harmonicF1 harmonicX0 (a • u₁ + b • u₂) ξ t =
        a • stateTraj harmonicF0 harmonicF1 harmonicX0 u₁ ξ t +
          b • stateTraj harmonicF0 harmonicF1 harmonicX0 u₂ ξ t := by
  have hu_op : a • u₁ + b • u₂ ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    convex_lInftyOpenBall 2 (2 * harmonicBoxRadius) hu₁ hu₂ ha hb hab
  let x₁ := stateTraj harmonicF0 harmonicF1 harmonicX0 u₁ ξ
  let x₂ := stateTraj harmonicF0 harmonicF1 harmonicX0 u₂ ξ
  let y : ℝ → StateSpace 2 := fun t ↦ a • x₁ t + b • x₂ t
  have hx₁_sol := isStateSolution_stateTraj hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu₁ ξ
  have hx₂_sol := isStateSolution_stateTraj hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu₂ ξ
  have hy_cont : ContinuousOn y (Set.Icc 0 1) :=
    (hx₁_sol.continuousOn.const_smul a).add (hx₂_sol.continuousOn.const_smul b)
  have hy_sol : IsStateSolution harmonicF0 harmonicF1 harmonicX0 (a • u₁ + b • u₂) ξ y := by
    refine ⟨hy_cont, fun t ht ↦ ?_⟩
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
        hx₁_sol.continuousOn u₁ ξ).mono_set (Icc_subset_Icc_right ht.2))
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
        hx₂_sol.continuousOn u₂ ξ).mono_set (Icc_subset_Icc_right ht.2))
    have hi_u := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
        hy_cont (a • u₁ + b • u₂) ξ).mono_set (Icc_subset_Icc_right ht.2))
    have hae_Ioc : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t →
        (a • u₁ + b • u₂ : ControlSpace 2) s = a • u₁ s + b • u₂ s := by
      have hae : (a • u₁ + b • u₂ : ControlSpace 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          fun s ↦ a • u₁ s + b • u₂ s := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact (Lp.coeFn_add _ _).trans
          (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hst
      rw [uIoc_of_le ht.1] at hst
      exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
    have hint_eq : (∫ s in (0 : ℝ)..t,
          affineControlRHS harmonicF0 harmonicF1 (y s) ((a • u₁ + b • u₂) s) ξ) =
        a • (∫ s in (0 : ℝ)..t, affineControlRHS harmonicF0 harmonicF1 (x₁ s) (u₁ s) ξ) +
          b • (∫ s in (0 : ℝ)..t, affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u₂ s) ξ) := by
      have hadd := intervalIntegral.integral_add (hi₁.smul a) (hi₂.smul b)
      dsimp only [Pi.add_apply, Pi.smul_apply] at hadd
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
      dsimp only [x₁, x₂]
      rw [← hadd]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_Ioc] with s hs hst
      rw [hs hst]
      simp only [affineControlRHS_apply, harmonicF0, harmonicF1_apply,
        ContinuousLinearMap.id_apply, y, x₁, x₂]
      rw [map_add, map_smul, map_smul]
      have hshift : harmonicShift ξ = a • harmonicShift ξ + b • harmonicShift ξ := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hshift]
      module
    have hx₁_t := hx₁_sol.2 t ht
    have hx₂_t := hx₂_sol.2 t ht
    dsimp only [y, x₁, x₂]
    rw [hx₁_t, hx₂_t]
    dsimp only [x₁, x₂] at hint_eq
    rw [hint_eq]
    have hx0 : harmonicX0 ξ = a • harmonicX0 ξ + b • harmonicX0 ξ := by
      rw [← add_smul, hab, one_smul]
    conv_rhs => rw [hx0]
    module
  intro t ht
  exact (eqOn_stateTraj_of_isStateSolution hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu_op hy_sol ht).symm

/-- Convexity of $u \mapsto T(u, \xi)$ on `harmonicBoxSet` for each $\xi \in \Xi$. -/
theorem convexOn_reducedCost_harmonic (ξ : HarmonicXi) :
    ConvexOn ℝ harmonicBoxSet
      (fun u ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ) := by
  refine ⟨convex_harmonicBoxSet, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hu_op : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (by rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
            exact hu))
  have hv_op : v ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (by rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
            exact hv))
  dsimp only [smul_eq_mul]
  rw [reducedCost_apply, reducedCost_apply, reducedCost_apply,
    stateTraj_harmonic_affine_comb hu_op hv_op ha hb hab ξ 1 (right_mem_Icc.mpr zero_le_one)]
  exact convexOn_half_norm_sq.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Convexity of the expected reduced cost on `harmonicBoxSet`. -/
theorem convexOn_expectedReducedCost_harmonic :
    ConvexOn ℝ harmonicBoxSet
      (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id) := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  refine ⟨convex_harmonicBoxSet, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hmem_op : ∀ w ∈ harmonicBoxSet, w ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) := fun w hw ↦
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (by rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
            exact hw))
  have hi_u := integrable_reducedCost_harmonic (hmem_op u hu)
  have hi_v := integrable_reducedCost_harmonic (hmem_op v hv)
  have hi_uv := integrable_reducedCost_harmonic (hmem_op _ (convex_harmonicBoxSet hu hv ha hb hab))
  simp only [expectedReducedCost_apply, id_eq, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi_u.const_mul a) (hi_v.const_mul b)]
  refine integral_mono hi_uv ((hi_u.const_mul a).add (hi_v.const_mul b)) fun ξ ↦ ?_
  exact (convexOn_reducedCost_harmonic ξ).2 hu hv ha hb hab

/-- Convexity of the reference SAA reduced cost on `harmonicBoxSet` for any sample vector `ζ`. -/
theorem convexOn_refReducedCost_harmonic (N : ℕ) (ζ : Fin N → HarmonicXi) :
    ConvexOn ℝ harmonicBoxSet
      (refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ) := by
  refine ⟨convex_harmonicBoxSet, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [refReducedCost_apply, smul_eq_mul]
  have hsum : ∑ i : Fin N, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0
        (a • u + b • v) (ζ i) ≤
      a * (∑ i : Fin N, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i)) +
        b * (∑ i : Fin N, reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 v (ζ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (convexOn_reducedCost_harmonic (ζ i)).2 hu hv ha hb hab
  calc (N : ℝ)⁻¹ * ∑ i : Fin N,
        reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 (a • u + b • v) (ζ i)
    _ ≤ (N : ℝ)⁻¹ * (a * ∑ i : Fin N,
          reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i) +
        b * ∑ i : Fin N,
          reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 v (ζ i)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = a * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i)) +
        b * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 v (ζ i)) := by ring

private lemma isMinOn_compositeObj_harmonicPsi_iff {G : ControlSpace 2 → ℝ} {u : ControlSpace 2}
    (hu : u ∈ harmonicBoxSet) :
    IsMinOn (VariationalAnalysis.compositeObj G harmonicPsi)
        (VariationalAnalysis.effectiveDomain harmonicPsi) u ↔
      IsMinOn (fun v ↦ G v + (harmonicAlpha / 2) * ‖v‖ ^ 2) harmonicBoxSet u := by
  rw [effectiveDomain_harmonicPsi, isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hle := hmin v hv
    rw [VariationalAnalysis.compositeObj_apply, VariationalAnalysis.compositeObj_apply,
      harmonicPsi_apply, harmonicPsi_apply, VariationalAnalysis.charIndicator_of_mem hu,
      VariationalAnalysis.charIndicator_of_mem hv, add_zero, add_zero,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  · have hle := hmin v hv
    rw [VariationalAnalysis.compositeObj_apply, VariationalAnalysis.compositeObj_apply,
      harmonicPsi_apply, harmonicPsi_apply, VariationalAnalysis.charIndicator_of_mem hu,
      VariationalAnalysis.charIndicator_of_mem hv, add_zero, add_zero,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle

private lemma isBounded_harmonicBoxSet : Bornology.IsBounded harmonicBoxSet := by
  rw [Metric.isBounded_iff]
  refine ⟨2 * harmonicBoxRadius, fun u hu v hv ↦ ?_⟩
  have hu_norm := norm_le_of_mem_lInftyClosedBall
    (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
      (by
        rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
        exact hu))
  have hv_norm := norm_le_of_mem_lInftyClosedBall
    (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
      (by
        rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
        exact hv))
  rw [dist_eq_norm]
  exact (norm_sub_le u v).trans (by linarith)

/-- Unique existence of the global population minimizer for the uncertain harmonic oscillator. -/
theorem existsUnique_harmonicTrueMinimizer :
    ∃! u : ControlSpace 2, u ∈ harmonicBoxSet ∧
      IsMinOn
        (VariationalAnalysis.compositeObj
          (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
          harmonicPsi)
        (VariationalAnalysis.effectiveDomain harmonicPsi) u := by
  have : IsProbabilityMeasure harmonicMeasure := isProbabilityMeasure_harmonicMeasure
  let G := expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id
  let f : ControlSpace 2 → ℝ := fun u ↦ G u + (harmonicAlpha / 2) * ‖u‖ ^ 2
  have hrefl := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (H := ControlSpace 2)
  have hG_cont : ContinuousOn G harmonicBoxSet := by
    refine ContinuousOn.mono ?_ (fun u hu ↦
      isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (by rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
            exact hu))
    refine LipschitzOnWith.continuousOn (K := Real.toNNReal
      (reducedCostLipschitzConst harmonicLf harmonicLF' harmonicBoxRadius)) ?_
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have hu_op : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
      lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos]) hu
    have hv_op : v ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
      lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos]) hv
    have hi_u := integrable_reducedCost_harmonic hu_op
    have hi_v := integrable_reducedCost_harmonic hv_op
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _
      (reducedCostLipschitzConst_pos (by rw [harmonicLf_def]; norm_num)
        (by rw [harmonicLF'_def]; linarith [harmonicTubeRadius_ge_one]) _).le]
    dsimp only [G]
    simp only [expectedReducedCost_apply, id_eq]
    rw [← integral_sub hi_u hi_v, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono := integral_mono (hi_u.sub hi_v).norm
      (integrable_const (reducedCostLipschitzConst harmonicLf harmonicLF' harmonicBoxRadius *
        ‖u - v‖))
      (fun ξ ↦ abs_reducedCost_sub_le hasInvariantCompactTube_harmonic
        hasDynamicalCostRegularity_harmonic hu_op hv_op ξ)
    exact hmono.trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hf_strict : StrictConvexOn ℝ harmonicBoxSet f :=
    convexOn_expectedReducedCost_harmonic.add_strictConvexOn
      (strictConvexOn_half_norm_sq harmonicAlpha harmonicAlpha_pos convex_harmonicBoxSet)
  have hf_lsc : LowerSemicontinuousOn f harmonicBoxSet :=
    (hG_cont.add
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)).lowerSemicontinuousOn
  obtain ⟨u₀, hu₀, huniq⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl
    ⟨0, zero_mem_harmonicBoxSet⟩ isClosed_harmonicBoxSet hf_strict hf_lsc
    (Or.inl isBounded_harmonicBoxSet)
  refine ⟨u₀, ⟨hu₀.1, (isMinOn_compositeObj_harmonicPsi_iff hu₀.1).mpr hu₀.2⟩,
    fun y ⟨hy, hymin⟩ ↦ huniq y ⟨hy, (isMinOn_compositeObj_harmonicPsi_iff hy).mp hymin⟩⟩

/-- Unique global minimizer $u^*$ of the risk-neutral harmonic oscillator problem. -/
noncomputable def harmonicTrueMinimizer : ControlSpace 2 :=
  Classical.choose existsUnique_harmonicTrueMinimizer

theorem harmonicTrueMinimizer_mem_boxSet : harmonicTrueMinimizer ∈ harmonicBoxSet :=
  (Classical.choose_spec existsUnique_harmonicTrueMinimizer).1.1

theorem isMinOn_harmonicTrueMinimizer :
    IsMinOn
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi) harmonicTrueMinimizer :=
  (Classical.choose_spec existsUnique_harmonicTrueMinimizer).1.2

theorem unique_isMinOn_harmonicTrueMinimizer {u : ControlSpace 2}
    (hu : u ∈ VariationalAnalysis.effectiveDomain harmonicPsi)
    (hmin : IsMinOn
      (VariationalAnalysis.compositeObj
        (expectedReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicMeasure id)
        harmonicPsi)
      (VariationalAnalysis.effectiveDomain harmonicPsi) u) :
    u = harmonicTrueMinimizer :=
  (Classical.choose_spec existsUnique_harmonicTrueMinimizer).2 u
    ⟨effectiveDomain_harmonicPsi ▸ hu, hmin⟩

/-- Unique existence of the global SAA minimizer for any sample vector
`ζ : Fin N → HarmonicXi`. -/
theorem existsUnique_harmonicSAAMinimizer (N : ℕ) (ζ : Fin N → HarmonicXi) :
    ∃! u : ControlSpace 2, u ∈ harmonicBoxSet ∧
      IsMinOn (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ)
        (VariationalAnalysis.effectiveDomain harmonicPsi) u := by
  let G := refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ
  let f : ControlSpace 2 → ℝ := fun u ↦ G u + (harmonicAlpha / 2) * ‖u‖ ^ 2
  have hrefl := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (H := ControlSpace 2)
  have hG_cont : ContinuousOn G harmonicBoxSet := by
    have hsum : ContinuousOn (fun u ↦ ∑ i : Fin N,
        reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i)) harmonicBoxSet :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (continuousOn_reducedCost_effectiveDomain isBoundedControlRegularizer_harmonicPsi
          hasInvariantCompactTube_harmonic hasDynamicalCostRegularity_harmonic (ζ i)).mono
          (by rw [effectiveDomain_harmonicPsi])
    dsimp only [G]
    simp only [refReducedCost_def, smul_eq_mul]
    exact continuousOn_const.mul hsum
  have hf_strict : StrictConvexOn ℝ harmonicBoxSet f :=
    (convexOn_refReducedCost_harmonic N ζ).add_strictConvexOn
      (strictConvexOn_half_norm_sq harmonicAlpha harmonicAlpha_pos convex_harmonicBoxSet)
  have hf_lsc : LowerSemicontinuousOn f harmonicBoxSet :=
    (hG_cont.add
      ((continuous_const.mul (continuous_norm.pow 2)).continuousOn)).lowerSemicontinuousOn
  obtain ⟨u₀, hu₀, huniq⟩ := TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl
    ⟨0, zero_mem_harmonicBoxSet⟩ isClosed_harmonicBoxSet hf_strict hf_lsc
    (Or.inl isBounded_harmonicBoxSet)
  refine ⟨u₀, ⟨hu₀.1, ?_⟩, fun y ⟨hy, hymin⟩ ↦ huniq y ⟨hy, ?_⟩⟩
  · rw [refCompositeObj_def]
    exact (isMinOn_compositeObj_harmonicPsi_iff hu₀.1).mpr hu₀.2
  · rw [refCompositeObj_def] at hymin
    exact (isMinOn_compositeObj_harmonicPsi_iff hy).mp hymin

/-- Unique SAA minimizer mapping $\zeta \mapsto \widehat{u}_N^*(\zeta)$ for the harmonic
oscillator. -/
noncomputable def harmonicSAAMinimizer (N : ℕ) (ζ : Fin N → HarmonicXi) : ControlSpace 2 :=
  Classical.choose (existsUnique_harmonicSAAMinimizer N ζ)

theorem harmonicSAAMinimizer_mem_boxSet (N : ℕ) (ζ : Fin N → HarmonicXi) :
    harmonicSAAMinimizer N ζ ∈ harmonicBoxSet :=
  (Classical.choose_spec (existsUnique_harmonicSAAMinimizer N ζ)).1.1

theorem isMinOn_harmonicSAAMinimizer (N : ℕ) (ζ : Fin N → HarmonicXi) :
    IsMinOn (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ)
      (VariationalAnalysis.effectiveDomain harmonicPsi) (harmonicSAAMinimizer N ζ) :=
  (Classical.choose_spec (existsUnique_harmonicSAAMinimizer N ζ)).1.2

theorem unique_isMinOn_harmonicSAAMinimizer (N : ℕ) (ζ : Fin N → HarmonicXi) {u : ControlSpace 2}
    (hu : u ∈ VariationalAnalysis.effectiveDomain harmonicPsi)
    (hmin : IsMinOn (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ)
      (VariationalAnalysis.effectiveDomain harmonicPsi) u) :
    u = harmonicSAAMinimizer N ζ :=
  (Classical.choose_spec (existsUnique_harmonicSAAMinimizer N ζ)).2 u
    ⟨effectiveDomain_harmonicPsi ▸ hu, hmin⟩

/-- Uniform Lipschitz constant in $\xi \in \Xi$ of $T(u, \xi)$ across all controls
$u \in \mathrm{harmonicBoxSet}$. -/
noncomputable def harmonicXiCostLip : ℝ :=
  harmonicTubeRadius * ((2 * Real.sqrt 2 + harmonicTubeRadius) * Real.exp harmonicLf)

theorem harmonicXiCostLip_nonneg : 0 ≤ harmonicXiCostLip := by
  rw [harmonicXiCostLip]
  have := harmonicTubeRadius_ge_one
  positivity

private lemma caratheodory_harmonic_constLip (u : ControlSpace 2) (ξ : HarmonicXi) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ affineControlRHS harmonicF0 harmonicF1 x (u t) ξ) 0 1 (fun _ ↦ harmonicLf) := by
  have hLf : 0 < harmonicLf := by rw [harmonicLf_def]; norm_num
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Lp.aestronglyMeasurable u
  refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hLf.le, fun x ↦
      aestronglyMeasurable_const.add
        ((harmonicF1 x ξ).continuous.comp_aestronglyMeasurable hu_asm),
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((harmonicF1 0 ξ).integrable_comp (integrableOn_Icc_of_control u).1),
    Eventually.of_forall fun t x y ↦ ?_⟩
  have hsub : affineControlRHS harmonicF0 harmonicF1 x (u t) ξ -
      affineControlRHS harmonicF0 harmonicF1 y (u t) ξ = harmonicMat ξ (x - y) := by
    simp only [affineControlRHS_apply, harmonicF0, harmonicF1_apply, ContinuousLinearMap.id_apply]
    rw [map_sub]
    abel
  rw [hsub]
  exact ((harmonicMat ξ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_harmonicMat_le ξ) (norm_nonneg _))

/-- Uniform Lipschitz dependence of
`ξ ↦ reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ` across `harmonicBoxSet`. -/
theorem abs_reducedCost_harmonic_sub_param_le {u : ControlSpace 2} (hu : u ∈ harmonicBoxSet)
    (ξ ξ' : HarmonicXi) :
    |reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ -
        reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u ξ'| ≤
      harmonicXiCostLip * dist ξ ξ' := by
  have hu_op : u ∈ lInftyOpenBall 2 (2 * harmonicBoxRadius) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith [harmonicBoxRadius_pos])
      (isBoundedControlRegularizer_harmonicPsi.mem_lInftyClosedBall
        (by rw [← VariationalAnalysis.mem_effectiveDomain_iff_ne_top, effectiveDomain_harmonicPsi]
            exact hu))
  have hx0_diff : ‖harmonicX0 ξ - harmonicX0 ξ'‖ ≤ Real.sqrt 2 * dist ξ ξ' := by
    rw [harmonicX0_apply, harmonicX0_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    have h3 : |ξ.1 3 - ξ'.1 3| ≤ dist ξ ξ' := by
      have h := dist_le_pi_dist ξ.1 ξ'.1 3
      rwa [Real.dist_eq] at h
    have h4 : |ξ.1 4 - ξ'.1 4| ≤ dist ξ ξ' := by
      have h := dist_le_pi_dist ξ.1 ξ'.1 4
      rwa [Real.dist_eq] at h
    have hsq : (1 + ξ.1 3 - (1 + ξ'.1 3)) ^ 2 + (ξ.1 4 - ξ'.1 4) ^ 2 ≤ 2 * dist ξ ξ' ^ 2 := by
      have ha : (1 + ξ.1 3 - (1 + ξ'.1 3)) ^ 2 ≤ dist ξ ξ' ^ 2 := by
        rw [show 1 + ξ.1 3 - (1 + ξ'.1 3) = ξ.1 3 - ξ'.1 3 by ring, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hb : (ξ.1 4 - ξ'.1 4) ^ 2 ≤ dist ξ ξ' ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
      linarith
    calc Real.sqrt ((1 + ξ.1 3 - (1 + ξ'.1 3)) ^ 2 + (ξ.1 4 - ξ'.1 4) ^ 2)
      _ ≤ Real.sqrt (2 * dist ξ ξ' ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * dist ξ ξ' := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq dist_nonneg]
  let x₁ := stateTraj harmonicF0 harmonicF1 harmonicX0 u ξ
  let x₂ := stateTraj harmonicF0 harmonicF1 harmonicX0 u ξ'
  have hx₁_sol := isStateSolution_stateTraj hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu_op ξ
  have hx₂_sol := isStateSolution_stateTraj hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu_op ξ'
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun t x ↦ affineControlRHS harmonicF0 harmonicF1 x (u t) ξ')
    (caratheodory_harmonic_constLip u ξ) hx₁_sol.continuousOn hx₂_sol.continuousOn
    (integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
      hx₂_sol.continuousOn u ξ')
    (fun r hr ↦ by rw [hx₁_sol.initial]; exact hx₁_sol.2 r hr)
    (fun r hr ↦ by rw [hx₂_sol.initial]; exact hx₂_sol.2 r hr)
    1 (right_mem_Icc.mpr zero_le_one)
  rw [hx₁_sol.initial, hx₂_sol.initial, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul] at hbnd
  have hint_le : (∫ s in (0 : ℝ)..1,
      ‖affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ -
        affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ'‖) ≤
      (harmonicTubeRadius + Real.sqrt 2) * dist ξ ξ' := by
    have hi_lhs : IntervalIntegrable (fun s ↦
        ‖affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ -
          affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ'‖) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
          hx₂_sol.continuousOn u ξ).sub
          (integrableOn_rhs_of_continuousOn hasDynamicalCostRegularity_harmonic
            hx₂_sol.continuousOn u ξ')).norm
    refine (intervalIntegral.integral_mono_on zero_le_one hi_lhs
      intervalIntegrable_const fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])
    have hx₂_mem := stateTraj_mem_tube hasInvariantCompactTube_harmonic
      hasDynamicalCostRegularity_harmonic hu_op ξ' s hs
    rw [harmonicTube_def, Metric.mem_closedBall, dist_zero_right] at hx₂_mem
    have hdec : affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ -
        affineControlRHS harmonicF0 harmonicF1 (x₂ s) (u s) ξ' =
        ((ξ.1 0 - ξ'.1 0) • rot90CLM (x₂ s)) + (harmonicShift ξ - harmonicShift ξ') := by
      simp only [affineControlRHS_apply, harmonicF0, harmonicF1_apply, ContinuousLinearMap.id_apply,
        harmonicMat, smul_apply]
      module
    have h0 : |ξ.1 0 - ξ'.1 0| ≤ dist ξ ξ' := by
      have h := dist_le_pi_dist ξ.1 ξ'.1 0
      rwa [Real.dist_eq] at h
    have hsh : ‖harmonicShift ξ - harmonicShift ξ'‖ ≤ Real.sqrt 2 * dist ξ ξ' := by
      rw [harmonicShift, harmonicShift, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      have h1 : |ξ.1 1 - ξ'.1 1| ≤ dist ξ ξ' := by
        have h := dist_le_pi_dist ξ.1 ξ'.1 1
        rwa [Real.dist_eq] at h
      have h2 : |ξ.1 2 - ξ'.1 2| ≤ dist ξ ξ' := by
        have h := dist_le_pi_dist ξ.1 ξ'.1 2
        rwa [Real.dist_eq] at h
      have hsq : (ξ.1 1 - ξ'.1 1) ^ 2 + (ξ.1 2 - ξ'.1 2) ^ 2 ≤ 2 * dist ξ ξ' ^ 2 := by
        have ha : (ξ.1 1 - ξ'.1 1) ^ 2 ≤ dist ξ ξ' ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hb : (ξ.1 2 - ξ'.1 2) ^ 2 ≤ dist ξ ξ' ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      calc Real.sqrt ((ξ.1 1 - ξ'.1 1) ^ 2 + (ξ.1 2 - ξ'.1 2) ^ 2)
        _ ≤ Real.sqrt (2 * dist ξ ξ' ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * dist ξ ξ' := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq dist_nonneg]
    rw [hdec, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hsh)
    rw [norm_smul, Real.norm_eq_abs, norm_rot90CLM_apply, mul_comm]
    exact mul_le_mul hx₂_mem h0 (abs_nonneg _) (by linarith [harmonicTubeRadius_ge_one])
  dsimp only [x₂] at hint_le
  have hsum_le : ‖harmonicX0 ξ - harmonicX0 ξ'‖ +
      (∫ s in (0 : ℝ)..1,
        ‖affineControlRHS harmonicF0 harmonicF1 (stateTraj harmonicF0 harmonicF1 harmonicX0 u ξ' s)
            (u s) ξ -
          affineControlRHS harmonicF0 harmonicF1 (stateTraj harmonicF0 harmonicF1 harmonicX0 u ξ' s)
            (u s) ξ'‖) ≤
      (2 * Real.sqrt 2 + harmonicTubeRadius) * dist ξ ξ' := by
    linarith
  have hx_end : ‖x₁ 1 - x₂ 1‖ ≤ (2 * Real.sqrt 2 + harmonicTubeRadius) * Real.exp harmonicLf *
      dist ξ ξ' :=
    hbnd.trans ((mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)).trans_eq (by ring))
  have hx1_bd := stateTraj_mem_tube_all hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu_op ξ 1
  have hx2_bd := stateTraj_mem_tube_all hasInvariantCompactTube_harmonic
    hasDynamicalCostRegularity_harmonic hu_op ξ' 1
  rw [harmonicTube_def, Metric.mem_closedBall, dist_zero_right] at hx1_bd hx2_bd
  rw [reducedCost_apply, reducedCost_apply, harmonicCost_apply, harmonicCost_apply]
  have hsq_diff : |((1 / 2 : ℝ) * ‖x₁ 1‖ ^ 2 - (1 / 2 : ℝ) * ‖x₂ 1‖ ^ 2)| =
      ((1 / 2 : ℝ) * (‖x₁ 1‖ + ‖x₂ 1‖)) * |‖x₁ 1‖ - ‖x₂ 1‖| := by
    rw [show (1 / 2 : ℝ) * ‖x₁ 1‖ ^ 2 - (1 / 2 : ℝ) * ‖x₂ 1‖ ^ 2 =
        ((1 / 2 : ℝ) * (‖x₁ 1‖ + ‖x₂ 1‖)) * (‖x₁ 1‖ - ‖x₂ 1‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
  rw [hsq_diff]
  have hle_rad : (1 / 2 : ℝ) * (‖x₁ 1‖ + ‖x₂ 1‖) ≤ harmonicTubeRadius := by linarith
  have hle_sub : |‖x₁ 1‖ - ‖x₂ 1‖| ≤ ‖x₁ 1 - x₂ 1‖ := abs_norm_sub_norm_le _ _
  calc ((1 / 2 : ℝ) * (‖x₁ 1‖ + ‖x₂ 1‖)) * |‖x₁ 1‖ - ‖x₂ 1‖|
    _ ≤ harmonicTubeRadius * ‖x₁ 1 - x₂ 1‖ :=
        mul_le_mul hle_rad hle_sub (abs_nonneg _) (by linarith [harmonicTubeRadius_ge_one])
    _ ≤ harmonicTubeRadius * ((2 * Real.sqrt 2 + harmonicTubeRadius) * Real.exp harmonicLf *
          dist ξ ξ') :=
        mul_le_mul_of_nonneg_left hx_end (by linarith [harmonicTubeRadius_ge_one])
    _ = harmonicXiCostLip * dist ξ ξ' := by rw [harmonicXiCostLip]; ring

/-- Uniform $\xi$-Lipschitz bound on `refReducedCost` across all `u ∈ harmonicBoxSet`. -/
theorem abs_refReducedCost_harmonic_sub_le {N : ℕ} {u : ControlSpace 2} (hu : u ∈ harmonicBoxSet)
    (ζ ζ' : Fin N → HarmonicXi) :
    |refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ u -
        refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ' u| ≤
      harmonicXiCostLip * dist ζ ζ' := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [refReducedCost_apply, dist_nonneg, mul_nonneg harmonicXiCostLip_nonneg]
  · simp only [refReducedCost_apply, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum : |∑ i : Fin N, (reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i) -
          reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ' i))| ≤
        (N : ℝ) * (harmonicXiCostLip * dist ζ ζ') := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin N, |reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ i) -
            reducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 u (ζ' i)|
        _ ≤ ∑ _i : Fin N, harmonicXiCostLip * dist ζ ζ' := Finset.sum_le_sum fun i _ ↦
            (abs_reducedCost_harmonic_sub_param_le hu (ζ i) (ζ' i)).trans
              (mul_le_mul_of_nonneg_left (dist_le_pi_dist ζ ζ' i) harmonicXiCostLip_nonneg)
        _ = (N : ℝ) * (harmonicXiCostLip * dist ζ ζ') := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, _|
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (harmonicXiCostLip * dist ζ ζ')) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = harmonicXiCostLip * dist ζ ζ' := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _

/-- Quantitative quadratic-growth stability bound for `harmonicSAAMinimizer`:
$\frac{\alpha}{4} \|\widehat{u}_N^*(\zeta') - \widehat{u}_N^*(\zeta)\|_{L^2}^2 \le
2 L_\xi \mathrm{dist}(\zeta, \zeta')$. -/
theorem sq_norm_harmonicSAAMinimizer_sub_le (N : ℕ) (ζ ζ' : Fin N → HarmonicXi) :
    (harmonicAlpha / 4) * ‖harmonicSAAMinimizer N ζ' - harmonicSAAMinimizer N ζ‖ ^ 2 ≤
      2 * harmonicXiCostLip * dist ζ ζ' := by
  let u := harmonicSAAMinimizer N ζ
  let u' := harmonicSAAMinimizer N ζ'
  have hu := harmonicSAAMinimizer_mem_boxSet N ζ
  have hu' := harmonicSAAMinimizer_mem_boxSet N ζ'
  let fζ : ControlSpace 2 → ℝ := fun w ↦
    refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ w +
      (harmonicAlpha / 2) * ‖w‖ ^ 2
  let fζ' : ControlSpace 2 → ℝ := fun w ↦
    refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ζ' w +
      (harmonicAlpha / 2) * ‖w‖ ^ 2
  have hmin_ζ := isMinOn_harmonicSAAMinimizer N ζ
  rw [refCompositeObj_def] at hmin_ζ
  have hfζ_min : IsMinOn fζ harmonicBoxSet u :=
    (isMinOn_compositeObj_harmonicPsi_iff hu).mp hmin_ζ
  have hmin_ζ' := isMinOn_harmonicSAAMinimizer N ζ'
  rw [refCompositeObj_def] at hmin_ζ'
  have hfζ'_min : IsMinOn fζ' harmonicBoxSet u' :=
    (isMinOn_compositeObj_harmonicPsi_iff hu').mp hmin_ζ'
  have hstrong : ∀ x ∈ harmonicBoxSet, ∀ y ∈ harmonicBoxSet,
      fζ ((1 / 2 : ℝ) • (x + y)) ≤ (1 / 2 : ℝ) * fζ x + (1 / 2 : ℝ) * fζ y -
        (harmonicAlpha / 8) * ‖x - y‖ ^ 2 := by
    intro x hx y hy
    have hmid : (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := smul_add _ _ _
    have hc := (convexOn_refReducedCost_harmonic N ζ).2 hx hy
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hq := midpoint_strong_convex_quad harmonicAlpha x y
    dsimp only [fζ, smul_eq_mul] at hc ⊢
    rw [hmid] at hq ⊢
    linarith
  have hquad := TauCeti.quadratic_growth_of_midpoint_strong_convex convex_harmonicBoxSet hstrong
    hu hfζ_min u' hu'
  have hmin' : fζ' u' ≤ fζ' u := isMinOn_iff.mp hfζ'_min u hu
  have hd1 := abs_le.mp (abs_refReducedCost_harmonic_sub_le hu' ζ ζ')
  have hd2 := abs_le.mp (abs_refReducedCost_harmonic_sub_le hu ζ' ζ)
  have hdiff_le : fζ u' - fζ u ≤ (fζ u' - fζ' u') + (fζ' u - fζ u) := by linarith
  have h1 : fζ u' - fζ' u' ≤ harmonicXiCostLip * dist ζ ζ' := by
    dsimp only [fζ, fζ']; linarith [hd1.2]
  have h2 : fζ' u - fζ u ≤ harmonicXiCostLip * dist ζ ζ' := by
    dsimp only [fζ, fζ']
    rw [dist_comm] at hd2
    linarith [hd2.2]
  exact hquad.trans (hdiff_le.trans (by linarith))

/-- Continuity (in fact $1/2$-Hölder continuity) of $\zeta \mapsto \widehat{u}_N^*(\zeta)$ on
`Fin N → HarmonicXi`. -/
theorem continuous_harmonicSAAMinimizer (N : ℕ) : Continuous (harmonicSAAMinimizer N) := by
  rw [Metric.continuous_iff]
  intro ζ ε hε
  let C : ℝ := 8 * harmonicXiCostLip / harmonicAlpha
  have hC_nn : 0 ≤ C := div_nonneg (by linarith [harmonicXiCostLip_nonneg]) harmonicAlpha_pos.le
  refine ⟨ε ^ 2 / (C + 1), div_pos (sq_pos_of_pos hε) (by positivity), fun ζ' hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq := sq_norm_harmonicSAAMinimizer_sub_le N ζ ζ'
  have hnorm_sq : ‖harmonicSAAMinimizer N ζ' - harmonicSAAMinimizer N ζ‖ ^ 2 ≤ C * dist ζ ζ' := by
    rw [show C * dist ζ ζ' = (4 / harmonicAlpha) * (2 * harmonicXiCostLip * dist ζ ζ') by
      dsimp only [C]; ring]
    have h4 : 0 < 4 / harmonicAlpha := div_pos (by norm_num) harmonicAlpha_pos
    calc ‖harmonicSAAMinimizer N ζ' - harmonicSAAMinimizer N ζ‖ ^ 2
      _ = (4 / harmonicAlpha) * ((harmonicAlpha / 4) *
            ‖harmonicSAAMinimizer N ζ' - harmonicSAAMinimizer N ζ‖ ^ 2) := by
          have ha : harmonicAlpha ≠ 0 := harmonicAlpha_pos.ne'
          field_simp [ha]
      _ ≤ (4 / harmonicAlpha) * (2 * harmonicXiCostLip * dist ζ ζ') :=
          mul_le_mul_of_nonneg_left hsq h4.le
  have hlt : ‖harmonicSAAMinimizer N ζ' - harmonicSAAMinimizer N ζ‖ ^ 2 < ε ^ 2 := by
    have hc_lt : C * dist ζ ζ' < ε ^ 2 := by
      have h1 : dist ζ' ζ < ε ^ 2 / (C + 1) := hdist
      rw [dist_comm] at h1
      calc C * dist ζ ζ'
        _ ≤ C * (ε ^ 2 / (C + 1)) := mul_le_mul_of_nonneg_left h1.le hC_nn
        _ = (C / (C + 1)) * ε ^ 2 := by ring
        _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith))
            (sq_pos_of_pos hε)
        _ = ε ^ 2 := one_mul _
    exact hnorm_sq.trans_lt hc_lt
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Strong Bochner measurability of $\zeta \mapsto \widehat{u}_N^*(\zeta)$ into
`ControlSpace 2`. -/
theorem stronglyMeasurable_harmonicSAAMinimizer (N : ℕ) :
    StronglyMeasurable (harmonicSAAMinimizer N) := by
  let _mC : MeasurableSpace (ControlSpace 2) := borel (ControlSpace 2)
  have _hBC : BorelSpace (ControlSpace 2) := ⟨rfl⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (ControlSpace 2) := Lp.SecondCountableTopology
  exact (continuous_harmonicSAAMinimizer N).measurable.stronglyMeasurable

/-- Borel measurability of $\zeta \mapsto \widehat{u}_N^*(\zeta)$ when `ControlSpace 2` is
equipped with a Borel-compatible measurable space. -/
theorem measurable_borel_harmonicSAAMinimizer (N : ℕ)
    {mC : MeasurableSpace (ControlSpace 2)} (hBC : @BorelSpace (ControlSpace 2) _ mC) :
    @Measurable (Fin N → HarmonicXi) (ControlSpace 2) _ mC (harmonicSAAMinimizer N) := by
  let _m : MeasurableSpace (ControlSpace 2) := mC
  have _h : BorelSpace (ControlSpace 2) := hBC
  exact (continuous_harmonicSAAMinimizer N).measurable

/-- Lipschitz continuity of the optimal SAA value $\zeta \mapsto \widehat{v}_N^*(\zeta)$ on
`Fin N → HarmonicXi`. -/
theorem continuous_harmonicSAAMinimizer_val (N : ℕ) :
    Continuous (fun ζ : Fin N → HarmonicXi ↦
      (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ
        (harmonicSAAMinimizer N ζ)).toReal) := by
  let v : (Fin N → HarmonicXi) → ℝ := fun ζ ↦
    (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ζ
      (harmonicSAAMinimizer N ζ)).toReal
  have hv_lip : LipschitzWith (Real.toNNReal harmonicXiCostLip) v := by
    refine LipschitzWith.of_dist_le_mul fun ζ ζ' ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ harmonicXiCostLip_nonneg]
    let u := harmonicSAAMinimizer N ζ
    let u' := harmonicSAAMinimizer N ζ'
    have hu := harmonicSAAMinimizer_mem_boxSet N ζ
    have hu' := harmonicSAAMinimizer_mem_boxSet N ζ'
    have hmin_ζ0 := isMinOn_harmonicSAAMinimizer N ζ
    rw [refCompositeObj_def] at hmin_ζ0
    have hmin_ζ := (isMinOn_compositeObj_harmonicPsi_iff hu).mp hmin_ζ0
    have hmin_ζ'0 := isMinOn_harmonicSAAMinimizer N ζ'
    rw [refCompositeObj_def] at hmin_ζ'0
    have hmin_ζ' := (isMinOn_compositeObj_harmonicPsi_iff hu').mp hmin_ζ'0
    have hv_eq : ∀ (ξs : Fin N → HarmonicXi) (w : ControlSpace 2), w ∈ harmonicBoxSet →
        (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi ξs w).toReal =
          refReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξs w +
            (harmonicAlpha / 2) * ‖w‖ ^ 2 := fun ξs w hw ↦ by
      rw [refCompositeObj_apply, harmonicPsi_apply, VariationalAnalysis.charIndicator_of_mem hw,
        add_zero, ← EReal.coe_add, EReal.toReal_coe]
    have h1 : v ζ - v ζ' ≤ harmonicXiCostLip * dist ζ ζ' := by
      have hle := isMinOn_iff.mp hmin_ζ u' hu'
      dsimp only [v]
      rw [hv_eq ζ u hu, hv_eq ζ' u' hu']
      have hd := (abs_le.mp (abs_refReducedCost_harmonic_sub_le hu' ζ ζ')).2
      linarith
    have h2 : v ζ' - v ζ ≤ harmonicXiCostLip * dist ζ ζ' := by
      have hle := isMinOn_iff.mp hmin_ζ' u hu
      dsimp only [v]
      rw [hv_eq ζ u hu, hv_eq ζ' u' hu', dist_comm]
      have hd := (abs_le.mp (abs_refReducedCost_harmonic_sub_le hu ζ' ζ)).2
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  exact hv_lip.continuous

/-- Strong Bochner measurability of $\omega \mapsto \widehat{u}_N^*(\xi(\omega))$ for any
measurable sample map `ξ : Fin N → Ω → HarmonicXi`. -/
theorem stronglyMeasurable_harmonicSAAMinimizer_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Fin N → Ω → HarmonicXi} (hξ : ∀ i, Measurable (ξ i)) :
    StronglyMeasurable (fun ω ↦ harmonicSAAMinimizer N (fun i ↦ ξ i ω)) :=
  (stronglyMeasurable_harmonicSAAMinimizer N).comp_measurable (Measurable.of_eval hξ)

/-- Measurability of the optimal SAA value $\omega \mapsto \widehat{v}_N^*(\omega)$ for any
measurable sample map `ξ : Fin N → Ω → HarmonicXi`. -/
theorem measurable_harmonicSAAMinimizer_val_comp {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Fin N → Ω → HarmonicXi} (hξ : ∀ i, Measurable (ξ i)) :
    Measurable (fun ω ↦ (VariationalAnalysis.compositeObj
      (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
      harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal) := by
  have heq : (fun ω ↦ (VariationalAnalysis.compositeObj
        (saaReducedCost harmonicF0 harmonicF1 harmonicCost harmonicX0 ξ ω)
        harmonicPsi (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal) =
      fun ω ↦ (refCompositeObj harmonicF0 harmonicF1 harmonicCost harmonicX0 harmonicPsi
        (fun i ↦ ξ i ω) (harmonicSAAMinimizer N (fun i ↦ ξ i ω))).toReal := by
    ext ω
    simp only [VariationalAnalysis.compositeObj_apply, refCompositeObj_apply,
      saaReducedCost_apply, refReducedCost_apply]
  rw [heq]
  exact (continuous_harmonicSAAMinimizer_val N).measurable.comp (Measurable.of_eval hξ)

end MinimizersAndMeasurability

end Papers.arxiv_2407_18182
