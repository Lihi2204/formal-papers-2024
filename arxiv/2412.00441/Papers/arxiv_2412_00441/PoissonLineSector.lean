module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.ForwardTargetSector
public import Papers.arxiv_2412_00441.SectorChordCases
public import Papers.arxiv_2412_00441.BinomialTargetCount
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.PalmCalculus

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poisson Line Process Forward Sector Length and Target Count

Formalizes the Poisson Line Process (PLP) model, exact radial chord symmetries, expected PLP
line length in $\mathcal{N}_{(0, 0)}^+(R)$ via Campbell's theorem and the Palm kernel at the
ego street $L_0 = (0, 0)$, expected target count $n_{\mathrm{P}}(R) = \lambda_v (\lambda_{\rm L}
\pi \Omega R^2 + R)$, Remark 1 linearities, and the literal `th:theo1` discrepancies from
`arXiv:2412.00441v1` (Sections 2.1 and 3.1).

## Main declarations

- `plpDomain`, `plpLineIntensity`, `sigmaFinite_plpLineIntensity`, `IsPoissonLineProcess`:
  parameter strip $[0, \pi) \times \mathbb{R}$, intensity measure, and PLP predicate.
- `lineSegmentLengthInSector_zero_zero`, `lineSegmentLengthInSector_pi_add_neg`,
  `lineSegmentLengthInSector_eq_zero_of_lt_abs`, `lineSegmentLengthInSector_le_two_mul`,
  `measurable_lineSegmentLengthInSector`, `lineSegmentLengthInSector_const_theta_integral`:
  ego-street chord length $R$, symmetries, joint measurability, and radial integral $\Omega R^2$.
- `plpExpectedSectorLength`, `plp_campbell_expected_sector_length`,
  `plp_hausdorff_expected_sector_length`, `plpPalmExpectedSectorLength`,
  `plp_palm_expected_sector_length`, `isPalmKernel_plp`, `plp_palmKernel_expected_sector_length`,
  `plpExpectedTargetCount`, `plpExpectedTargetCount_eq`: Campbell/Palm expectations and Remark 1
  linearity and strict monotonicity lemmas.
- `paperPlpMeanChordLiteral`, `theo1_literal_omits_symm_branch`,
  `theo1_literal_reversed_limits_discrepancy`: witnesses for the omitted $[\pi - \alpha_{\rm n},
  \pi]$ branch and reversed `(r, θ)` limits in `th:theo1` (`main.tex:457-461`).

## Source correspondence & errata (`main.tex`, `arXiv:2412.00441v1`)

- Section 2.1 (`\subsubsection{\ac{PLCP}}`, `main.tex:254-259`), Section 3.1 (`\label{def:def_3}`,
  `eq:n_R`, `\label{th:theo1}`, `\label{rem:remark_1}`, `main.tex:376-468`).
- **Theorem 1 errata (`main.tex:457-461`)**: Term 1 omits the symmetric
  $[\pi - \alpha_{\rm n}, \pi]$ branch; Terms 4–5 place $\theta$-dependent limits on the outer
  ${\rm d}r$ integral; the limits and integrands use the $y$-intercept $u = r / \sin\theta$ from
  Lemma 1 rather than $r$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2412_00441

section PoissonLineProcess

/-- Parameter strip $\mathcal{D}_{\mathrm{P}} = [0, \pi) \times \mathbb{R}$ indexing PLP lines. -/
def plpDomain : Set (ℝ × ℝ) := Set.Ico 0 Real.pi ×ˢ Set.univ

/-- Defining formula for `plpDomain`. -/
lemma plpDomain_def : plpDomain = Set.Ico 0 Real.pi ×ˢ Set.univ := (rfl)

/-- Membership characterization for `plpDomain`. -/
@[simp, grind =]
theorem mem_plpDomain_iff {x : ℝ × ℝ} : x ∈ plpDomain ↔ 0 ≤ x.1 ∧ x.1 < Real.pi := by
  simp [plpDomain_def]

/-- `plpDomain` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_plpDomain : MeasurableSet plpDomain :=
  measurableSet_Ico.prod MeasurableSet.univ

/-- Planar PLP intensity measure $\Lambda(\mathrm{d}\theta, \mathrm{d}r) = \lambda_{\mathrm{L}}
\mathbf{1}_{\mathcal{D}_{\mathrm{P}}}(\theta, r) \, \mathrm{d}\theta \, \mathrm{d}r$. -/
def plpLineIntensity (lamL : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal lamL) • volume.restrict plpDomain

/-- Defining scaled-restriction formula for `plpLineIntensity`. -/
lemma plpLineIntensity_def (lamL : ℝ) :
    plpLineIntensity lamL = (ENNReal.ofReal lamL) • volume.restrict plpDomain := (rfl)

/-- `plpLineIntensity lamL` is $\sigma$-finite for every `lamL : ℝ`. -/
theorem sigmaFinite_plpLineIntensity (lamL : ℝ) : SigmaFinite (plpLineIntensity lamL) := by
  rw [plpLineIntensity_def]
  exact ⟨⟨{
    set := spanningSets (volume.restrict plpDomain)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_spanningSets_lt_top (volume.restrict plpDomain) n)
    spanning := iUnion_spanningSets (volume.restrict plpDomain) }⟩⟩

/-- Predicate asserting that `N : Ω₀ → Measure (ℝ × ℝ)` under `P` is a Poisson Line Process on
$\mathcal{D}_{\mathrm{P}}$ with line intensity `lamL`. -/
def IsPoissonLineProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (N : Ω₀ → Measure (ℝ × ℝ)) (lamL : ℝ) : Prop :=
  IsPoissonRandomMeasure P N (plpLineIntensity lamL)

/-- Defining formula for `IsPoissonLineProcess`. -/
lemma isPoissonLineProcess_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (N : Ω₀ → Measure (ℝ × ℝ)) (lamL : ℝ) :
    IsPoissonLineProcess P N lamL = IsPoissonRandomMeasure P N (plpLineIntensity lamL) := (rfl)

/-- Equivalence characterizing `IsPoissonLineProcess`. -/
@[simp, grind =]
theorem isPoissonLineProcess_iff {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : Ω₀ → Measure (ℝ × ℝ)} {lamL : ℝ} :
    IsPoissonLineProcess P N lamL ↔ IsPoissonRandomMeasure P N (plpLineIntensity lamL) :=
  Iff.rfl

end PoissonLineProcess

section SectorChordSymmetries

private lemma measurable_param_needleOrientedLine (θ r : ℝ) :
    Measurable (needleOrientedLine θ r).param := by
  have heq : (needleOrientedLine θ r).param = fun s : ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![r * Real.cos θ - s * Real.sin θ, r * Real.sin θ + s * Real.cos θ] := by
    ext s i; rw [param_needleOrientedLine_apply]; fin_cases i <;> rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)).measurable

private lemma measurableSet_sectorPreimage (θ r R Ω : ℝ) :
    MeasurableSet {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} :=
  (measurableSet_forwardTargetSector 0 R Ω).preimage (measurable_param_needleOrientedLine θ r)

private lemma measurable_param_needleOrientedLine_uncurry :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (needleOrientedLine p.1.1 p.1.2).param p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ (needleOrientedLine p.1.1 p.1.2).param p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![p.1.2 * Real.cos p.1.1 - p.2 * Real.sin p.1.1,
          p.1.2 * Real.sin p.1.1 + p.2 * Real.cos p.1.1] := by
    ext p i; rw [param_needleOrientedLine_apply]; fin_cases i <;> rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)).measurable

/-- The ego street $L_0 = (0, 0)$ intersects `forwardTargetSector 0 R Ω` along a segment of
exact length `R` when `0 < R` and `0 < Ω < π / 2`. -/
theorem lineSegmentLengthInSector_zero_zero {R Ω : ℝ} (hR : 0 < R)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    lineSegmentLengthInSector 0 0 R Ω = R := by
  have hcos_pos : 0 < Real.cos Ω := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hsin_pos : 0 < Real.sin Ω := Real.sin_pos_of_mem_Ioo ⟨hΩ0, by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos Ω < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq Ω, sq_pos_of_pos hsin_pos]
  have hset : {s : ℝ | (needleOrientedLine 0 0).param s ∈ forwardTargetSector 0 R Ω} =
      Set.Ioc 0 R := by
    ext s
    have hnorm : ‖(!₂[0, s] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = |s| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp only [mem_ofPred_eq, param_needleOrientedLine_apply, Real.cos_zero, Real.sin_zero,
      mul_zero, sub_zero, zero_add, mul_one, mem_forwardTargetSector_iff, hnorm,
      Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Ioc]
    refine ⟨fun ⟨_, hc, hle⟩ ↦ ?_, fun ⟨hs0, hsR⟩ ↦ ?_⟩
    · have hspos : 0 < s := lt_of_le_of_lt (mul_nonneg hcos_pos.le (abs_nonneg s)) hc
      exact ⟨hspos, (abs_of_pos hspos).symm ▸ hle⟩
    · have hne : (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 0] := fun h ↦
        hs0.ne' (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h)
      refine ⟨hne, ?_, (abs_of_pos hs0).symm ▸ hsR⟩
      rw [abs_of_pos hs0]; nlinarith
  rw [lineSegmentLengthInSector_def, hset, measureReal_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hR.le]

/-- Reversing both orientation by `π` and signed normal distance `r ↦ -r` preserves
`lineSegmentLengthInSector`. -/
theorem lineSegmentLengthInSector_pi_add_neg (θ r R Ω : ℝ) :
    lineSegmentLengthInSector (θ + Real.pi) (-r) R Ω = lineSegmentLengthInSector θ r R Ω := by
  rw [lineSegmentLengthInSector_def, lineSegmentLengthInSector_def]
  have heq : {s : ℝ | (needleOrientedLine (θ + Real.pi) (-r)).param s ∈ forwardTargetSector 0 R Ω} =
      Neg.neg ⁻¹' {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} := by
    ext s
    simp only [mem_ofPred_eq, mem_preimage, param_needleOrientedLine_apply, Real.cos_add_pi,
      Real.sin_add_pi]
    rw [show (!₂[-r * -Real.cos θ - s * -Real.sin θ,
        -r * -Real.sin θ + s * -Real.cos θ] : EuclideanSpace ℝ (Fin 2)) =
        !₂[r * Real.cos θ - (-s) * Real.sin θ, r * Real.sin θ + (-s) * Real.cos θ] from by
      ext i; fin_cases i <;> simp]
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurableSet_sectorPreimage θ r R Ω).nullMeasurableSet
  rw [heq, measureReal_def, hmp, ← measureReal_def]

private lemma norm_sub_zero_param_needleOrientedLine (θ r s : ℝ) :
    ‖(needleOrientedLine θ r).param s - !₂[0, 0]‖ = √(r ^ 2 + s ^ 2) := by
  rw [param_needleOrientedLine_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    Real.norm_eq_abs, sq_abs]
  rw [show (r * Real.cos θ - s * Real.sin θ) ^ 2 + (r * Real.sin θ + s * Real.cos θ) ^ 2 =
      r ^ 2 + s ^ 2 from by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq θ]

private lemma param_mem_forwardTargetSector_subset_Icc {θ r R Ω : ℝ} (hR : 0 ≤ R) :
    {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} ⊆ Set.Icc (-R) R := by
  intro s hs
  rw [mem_ofPred_eq, mem_forwardTargetSector_iff, norm_sub_zero_param_needleOrientedLine] at hs
  exact abs_le_of_sq_le_sq'
    (by have := (Real.sqrt_le_iff.mp hs.2.2).2; nlinarith [sq_nonneg r]) hR

/-- A line at signed distance `|r| > R` misses `forwardTargetSector 0 R Ω`, so its length is `0`. -/
theorem lineSegmentLengthInSector_eq_zero_of_lt_abs {θ r R Ω : ℝ} (hR : 0 ≤ R) (hr : R < |r|) :
    lineSegmentLengthInSector θ r R Ω = 0 := by
  rw [lineSegmentLengthInSector_def]
  have hemp : {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} = ∅ := by
    ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hs
    rw [mem_forwardTargetSector_iff, norm_sub_zero_param_needleOrientedLine] at hs
    have h1 : r ^ 2 + s ^ 2 ≤ R ^ 2 := (Real.sqrt_le_iff.mp hs.2.2).2
    have h2 : R ^ 2 < r ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg r]) hr
    nlinarith [sq_nonneg s]
  rw [hemp, measureReal_empty]

/-- For `0 ≤ R`, `lineSegmentLengthInSector θ r R Ω` is bounded above by `2 * R`. -/
theorem lineSegmentLengthInSector_le_two_mul {θ r R Ω : ℝ} (hR : 0 ≤ R) :
    lineSegmentLengthInSector θ r R Ω ≤ 2 * R := by
  rw [lineSegmentLengthInSector_def, measureReal_def]
  refine (ENNReal.toReal_mono measure_Icc_lt_top.ne
    (measure_mono (param_mem_forwardTargetSector_subset_Icc hR))).trans_eq ?_
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by linarith)]

/-- Joint measurability of `(θ, r) ↦ lineSegmentLengthInSector θ r R Ω` on `ℝ × ℝ`. -/
theorem measurable_lineSegmentLengthInSector (R Ω : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ lineSegmentLengthInSector x.1 x.2 R Ω) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | (needleOrientedLine p.1.1 p.1.2).param p.2 ∈ forwardTargetSector 0 R Ω}
  have hSm : MeasurableSet S :=
    (measurableSet_forwardTargetSector 0 R Ω).preimage measurable_param_needleOrientedLine_uncurry
  have heq : (fun x : ℝ × ℝ ↦ lineSegmentLengthInSector x.1 x.2 R Ω) =
      fun x : ℝ × ℝ ↦ (∫⁻ s : ℝ, S.indicator 1 (x, s)).toReal := by
    ext x; rw [lineSegmentLengthInSector_def, measureReal_def]; congr 1
    let Sx : Set ℝ := {s : ℝ | (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω}
    have hsec : (fun s : ℝ ↦ S.indicator 1 (x, s)) = Sx.indicator (1 : ℝ → ℝ≥0∞) := by
      ext s
      by_cases hs : (needleOrientedLine x.1 x.2).param s ∈ forwardTargetSector 0 R Ω
      · rw [Set.indicator_of_mem (show (x, s) ∈ S from hs),
          Set.indicator_of_mem (show s ∈ Sx from hs)]; rfl
      · rw [Set.indicator_of_notMem (show (x, s) ∉ S from hs),
          Set.indicator_of_notMem (show s ∉ Sx from hs)]
    rw [hsec, lintegral_indicator_one (measurableSet_sectorPreimage x.1 x.2 R Ω)]
  rw [heq]
  exact (measurable_one.indicator hSm).lintegral_prod_right'.ennreal_toReal

private def lineParamEquiv (θ : ℝ) : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv ∘ unitDirLinearIsometryEquiv θ ∘ Complex.measurableEquivRealProd.symm

private lemma lineParamEquiv_apply (θ r s : ℝ) :
    lineParamEquiv θ (r, s) = (needleOrientedLine θ r).param s := by
  change complexEuclideanEquiv
      (unitDirLinearIsometryEquiv θ (Complex.measurableEquivRealProd.symm (r, s))) =
    (needleOrientedLine θ r).param s
  have hsymm : Complex.measurableEquivRealProd.symm (r, s) = (r : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsymm, unitDirLinearIsometryEquiv_apply, param_needleOrientedLine_apply]
  ext i; fin_cases i <;> simp [complexEuclideanEquiv_apply] <;> ring

private lemma measurePreserving_lineParamEquiv (θ : ℝ) :
    MeasurePreserving (lineParamEquiv θ) (volume.prod volume) volume :=
  measurePreserving_complexEuclideanEquiv.comp
    ((unitDirLinearIsometryEquiv θ).measurePreserving.comp
      Complex.volume_preserving_equiv_real_prod.symm)

private lemma lintegral_lineSegmentLengthInSector_const_theta (θ : ℝ)
    {R Ω : ℝ} (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    ∫⁻ r : ℝ, ENNReal.ofReal (lineSegmentLengthInSector θ r R Ω) =
      ENNReal.ofReal (Ω * R ^ 2) := by
  let F : Set (EuclideanSpace ℝ (Fin 2)) := forwardTargetSector 0 R Ω
  have hFm : MeasurableSet F := measurableSet_forwardTargetSector 0 R Ω
  have hmp := measurePreserving_lineParamEquiv θ
  have hpre_m : MeasurableSet (lineParamEquiv θ ⁻¹' F) := hFm.preimage hmp.measurable
  have hind : (volume.prod volume) (lineParamEquiv θ ⁻¹' F) =
      ∫⁻ r : ℝ, ∫⁻ s : ℝ, (lineParamEquiv θ ⁻¹' F).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) := by
    rw [← lintegral_indicator_one hpre_m]
    exact MeasureTheory.lintegral_prod _ (measurable_one.indicator hpre_m).aemeasurable
  have hcongr : (∫⁻ r : ℝ,
      ∫⁻ s : ℝ, (lineParamEquiv θ ⁻¹' F).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s)) =
      ∫⁻ r : ℝ, ENNReal.ofReal (lineSegmentLengthInSector θ r R Ω) := by
    refine lintegral_congr fun r ↦ ?_
    let Sr : Set ℝ := {s : ℝ | (needleOrientedLine θ r).param s ∈ F}
    have hfun : (fun s : ℝ ↦ (lineParamEquiv θ ⁻¹' F).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s)) =
        Sr.indicator (1 : ℝ → ℝ≥0∞) := by
      ext s
      by_cases hs : (needleOrientedLine θ r).param s ∈ F
      · have hs' : (r, s) ∈ lineParamEquiv θ ⁻¹' F := by
          rw [Set.mem_preimage, lineParamEquiv_apply]; exact hs
        rw [Set.indicator_of_mem hs', Set.indicator_of_mem (show s ∈ Sr from hs)]; rfl
      · have hs' : (r, s) ∉ lineParamEquiv θ ⁻¹' F := by
          rw [Set.mem_preimage, lineParamEquiv_apply]; exact hs
        rw [Set.indicator_of_notMem hs', Set.indicator_of_notMem (show s ∉ Sr from hs)]
    have hSr_lt : volume Sr < ⊤ :=
      (measure_mono (param_mem_forwardTargetSector_subset_Icc hR)).trans_lt measure_Icc_lt_top
    rw [hfun, lintegral_indicator_one (measurableSet_sectorPreimage θ r R Ω),
      lineSegmentLengthInSector_def, measureReal_def, ENNReal.ofReal_toReal hSr_lt.ne]
  calc ∫⁻ r : ℝ, ENNReal.ofReal (lineSegmentLengthInSector θ r R Ω)
      = ∫⁻ r : ℝ, ∫⁻ s : ℝ,
          (lineParamEquiv θ ⁻¹' F).indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) := hcongr.symm
    _ = (volume.prod volume) (lineParamEquiv θ ⁻¹' F) := hind.symm
    _ = volume F := hmp.measure_preimage hFm.nullMeasurableSet
    _ = ENNReal.ofReal (Ω * R ^ 2) := volume_forwardTargetSector hΩ0 hΩ1 hR

/-- For every orientation `θ : ℝ`, `0 ≤ R`, and `0 < Ω < π / 2`, the radial integral of
`lineSegmentLengthInSector θ r R Ω` over `r ∈ ℝ` equals the sector area `Ω * R ^ 2`. -/
theorem lineSegmentLengthInSector_const_theta_integral (θ : ℝ)
    {R Ω : ℝ} (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    ∫ r : ℝ, lineSegmentLengthInSector θ r R Ω = Ω * R ^ 2 := by
  have hm : Measurable (fun r : ℝ ↦ lineSegmentLengthInSector θ r R Ω) :=
    (measurable_lineSegmentLengthInSector R Ω).comp (measurable_const.prodMk measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun r ↦ lineSegmentLengthInSector_nonneg θ r R Ω) hm.aestronglyMeasurable,
    lintegral_lineSegmentLengthInSector_const_theta θ hR hΩ0 hΩ1,
    ENNReal.toReal_ofReal (by positivity)]

end SectorChordSymmetries

section ExpectedSectorLengthAndTargetCount

private lemma lintegral_plpLineIntensity_sector (lamL : ℝ) {R Ω : ℝ}
    (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (lineSegmentLengthInSector x.1 x.2 R Ω)
        ∂(plpLineIntensity lamL) =
      ENNReal.ofReal lamL * (ENNReal.ofReal (Ω * R ^ 2) * ENNReal.ofReal Real.pi) := by
  rw [plpLineIntensity_def, lintegral_smul_measure, plpDomain_def, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ, MeasureTheory.lintegral_prod _
      (measurable_lineSegmentLengthInSector R Ω).ennreal_ofReal.aemeasurable]
  simp_rw [fun θ ↦ lintegral_lineSegmentLengthInSector_const_theta θ hR hΩ0 hΩ1,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ico, sub_zero, smul_eq_mul]

/-- Integrability of `x ↦ lineSegmentLengthInSector x.1 x.2 R Ω` for `plpLineIntensity lamL`. -/
theorem integrable_lineSegmentLengthInSector_plpLineIntensity
    (lamL : ℝ) {R Ω : ℝ} (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    Integrable (fun x : ℝ × ℝ ↦ lineSegmentLengthInSector x.1 x.2 R Ω)
      (plpLineIntensity lamL) := by
  refine ⟨(measurable_lineSegmentLengthInSector R Ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun x : ℝ × ℝ ↦ ‖lineSegmentLengthInSector x.1 x.2 R Ω‖ₑ) =
      fun x ↦ ENNReal.ofReal (lineSegmentLengthInSector x.1 x.2 R Ω) from funext fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (lineSegmentLengthInSector_nonneg x.1 x.2 R Ω)],
    lintegral_plpLineIntensity_sector lamL hR hΩ0 hΩ1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Expected total length of PLP streets intersecting $\mathcal{N}_{(0, 0)}^+(R)$, excluding the
ego street $L_0 = (0, 0)$. -/
def plpExpectedSectorLength (lamL R Ω : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, lineSegmentLengthInSector x.1 x.2 R Ω ∂(plpLineIntensity lamL)

/-- Defining integral formula for `plpExpectedSectorLength`. -/
lemma plpExpectedSectorLength_def (lamL R Ω : ℝ) :
    plpExpectedSectorLength lamL R Ω =
      ∫ x : ℝ × ℝ, lineSegmentLengthInSector x.1 x.2 R Ω ∂(plpLineIntensity lamL) := (rfl)

/-- Expected total PLP chord length inside $\mathcal{N}_{(0, 0)}^+(R)$ equals
$\lambda_{\mathrm{L}} \pi \Omega R^2$ for `0 ≤ lamL`, `0 ≤ R`, and `0 < Ω < π / 2`. -/
theorem plp_expected_sector_length {lamL R Ω : ℝ} (hlamL : 0 ≤ lamL) (hR : 0 ≤ R)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    plpExpectedSectorLength lamL R Ω = lamL * Real.pi * Ω * R ^ 2 := by
  rw [plpExpectedSectorLength_def, integral_eq_lintegral_of_nonneg_ae
      (f := fun x : ℝ × ℝ ↦ lineSegmentLengthInSector x.1 x.2 R Ω)
      (ae_of_all _ fun x ↦ lineSegmentLengthInSector_nonneg x.1 x.2 R Ω)
      (measurable_lineSegmentLengthInSector R Ω).aestronglyMeasurable,
    lintegral_plpLineIntensity_sector lamL hR hΩ0 hΩ1,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlamL,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Campbell's theorem for `IsPoissonLineProcess P N lamL`: expected sum of chord lengths inside
$\mathcal{N}_{(0, 0)}^+(R)$ equals $\lambda_{\mathrm{L}} \pi \Omega R^2$. -/
theorem plp_campbell_expected_sector_length {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {N : Ω₀ → Measure (ℝ × ℝ)} {lamL R Ω : ℝ}
    (hlamL : 0 ≤ lamL) (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hN : IsPoissonLineProcess P N lamL) :
    ∫ ω, (∫ x : ℝ × ℝ, lineSegmentLengthInSector x.1 x.2 R Ω ∂(N ω)) ∂P =
      lamL * Real.pi * Ω * R ^ 2 := by
  rw [hN.integral_integral_eq (measurable_lineSegmentLengthInSector R Ω)
      (integrable_lineSegmentLengthInSector_plpLineIntensity lamL hR hΩ0 hΩ1),
    ← plpExpectedSectorLength_def, plp_expected_sector_length hlamL hR hΩ0 hΩ1]

/-- Hausdorff-$1$-measure formulation of `plp_campbell_expected_sector_length`. -/
theorem plp_hausdorff_expected_sector_length {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {N : Ω₀ → Measure (ℝ × ℝ)} {lamL R Ω : ℝ}
    (hlamL : 0 ≤ lamL) (hR : 0 ≤ R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hN : IsPoissonLineProcess P N lamL) :
    ∫ ω, (∫ x : ℝ × ℝ, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
      ((needleOrientedLine x.1 x.2).carrier ∩ radarSector 0 R Ω) ∂(N ω)) ∂P =
      lamL * Real.pi * Ω * R ^ 2 := by
  simp_rw [radarSector_eq_forwardTargetSector, hausdorffMeasure_carrier_inter_forwardTargetSector]
  exact plp_campbell_expected_sector_length hlamL hR hΩ0 hΩ1 hN

/-- Palm expected total line length $l_{\mathrm{P}}(R)$ in $\mathcal{N}_{(0, 0)}^+(R)$ including
the ego street $L_0 = (0, 0)$. -/
def plpPalmExpectedSectorLength (lamL R Ω : ℝ) : ℝ :=
  plpExpectedSectorLength lamL R Ω + lineSegmentLengthInSector 0 0 R Ω

/-- Defining sum formula for `plpPalmExpectedSectorLength`. -/
lemma plpPalmExpectedSectorLength_def (lamL R Ω : ℝ) :
    plpPalmExpectedSectorLength lamL R Ω =
      plpExpectedSectorLength lamL R Ω + lineSegmentLengthInSector 0 0 R Ω := (rfl)

/-- Closed-form evaluation $l_{\mathrm{P}}(R) = \lambda_{\mathrm{L}} \pi \Omega R^2 + R$. -/
theorem plp_palm_expected_sector_length {lamL R Ω : ℝ} (hlamL : 0 ≤ lamL) (hR : 0 < R)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    plpPalmExpectedSectorLength lamL R Ω = lamL * Real.pi * Ω * R ^ 2 + R := by
  rw [plpPalmExpectedSectorLength_def, plp_expected_sector_length hlamL hR.le hΩ0 hΩ1,
    lineSegmentLengthInSector_zero_zero hR hΩ0 hΩ1]

/-- For a PLP `N` with intensity `plpLineIntensity lamL`,
`(Kernel.const (ℝ × ℝ) (P.map N)).addDirac` is a Palm kernel of `N`. -/
theorem isPalmKernel_plp {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : Ω₀ → Measure (ℝ × ℝ)} {lamL : ℝ} (hN : IsPoissonLineProcess P N lamL) :
    IsPalmKernel P N (plpLineIntensity lamL) (Kernel.const (ℝ × ℝ) (P.map N)).addDirac := by
  have hsf : SigmaFinite (plpLineIntensity lamL) := sigmaFinite_plpLineIntensity lamL
  exact hN.isPalmKernel_addDirac_const_map

/-- Palm-kernel characterization and evaluation at $L_0 = (0, 0)$ yielding
$\lambda_{\mathrm{L}} \pi \Omega R^2 + R$. -/
theorem plp_palmKernel_expected_sector_length {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {N : Ω₀ → Measure (ℝ × ℝ)} {lamL R Ω : ℝ}
    (hlamL : 0 ≤ lamL) (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hN : IsPoissonLineProcess P N lamL) :
    IsPalmKernel P N (plpLineIntensity lamL) (Kernel.const (ℝ × ℝ) (P.map N)).addDirac ∧
      ∫ μ, (∫ x : ℝ × ℝ, lineSegmentLengthInSector x.1 x.2 R Ω ∂μ)
        ∂((Kernel.const (ℝ × ℝ) (P.map N)).addDirac (0, 0)) =
        lamL * Real.pi * Ω * R ^ 2 + R := by
  have hprob : IsProbabilityMeasure P := hN.isProbabilityMeasure
  refine ⟨isPalmKernel_plp hN, ?_⟩
  let g : ℝ × ℝ → ℝ := fun x ↦ lineSegmentLengthInSector x.1 x.2 R Ω
  let F : Measure (ℝ × ℝ) → ℝ≥0∞ := fun μ ↦ ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (g x) ∂μ
  have hg_meas : Measurable g := measurable_lineSegmentLengthInSector R Ω
  have hF_meas : Measurable F := Measure.measurable_lintegral hg_meas.ennreal_ofReal
  have hlint_κ : ∫⁻ μ, F μ ∂((Kernel.const (ℝ × ℝ) (P.map N)).addDirac (0, 0)) =
      ENNReal.ofReal (lamL * Real.pi * Ω * R ^ 2 + R) := by
    rw [Kernel.lintegral_addDirac (Kernel.const (ℝ × ℝ) (P.map N)) (0, 0) hF_meas,
      Kernel.const_apply]
    have hF_add : ∀ ν : Measure (ℝ × ℝ),
        F (ν + Measure.dirac (0, 0)) = F ν + ENNReal.ofReal (g (0, 0)) := fun ν ↦ by
      dsimp only [F]; rw [lintegral_add_measure, lintegral_dirac' _ hg_meas.ennreal_ofReal]
    simp_rw [hF_add]
    rw [lintegral_map (f := fun ν : Measure (ℝ × ℝ) ↦ F ν + ENNReal.ofReal (g (0, 0)))
        (hF_meas.add measurable_const) hN.measurable,
      lintegral_add_right (fun ω ↦ F (N ω)) measurable_const,
      lintegral_const, measure_univ, mul_one]
    have hcamp : (∫⁻ ω, F (N ω) ∂P) = ENNReal.ofReal (lamL * Real.pi * Ω * R ^ 2) := by
      dsimp only [F]
      rw [hN.lintegral_lintegral_eq hg_meas.ennreal_ofReal,
        lintegral_plpLineIntensity_sector lamL hR.le hΩ0 hΩ1,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hlamL]
      congr 1; ring
    rw [hcamp, show g (0, 0) = R from lineSegmentLengthInSector_zero_zero hR hΩ0 hΩ1,
      ENNReal.ofReal_add (by positivity) hR.le]
  have hpt : (fun μ : Measure (ℝ × ℝ) ↦ ∫ x, g x ∂μ) = fun μ ↦ (F μ).toReal := funext fun μ ↦
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ lineSegmentLengthInSector_nonneg x.1 x.2 R Ω)
      hg_meas.aestronglyMeasurable
  rw [hpt, integral_toReal hF_meas.aemeasurable
      (ae_lt_top hF_meas (hlint_κ ▸ ENNReal.ofReal_lt_top).ne),
    hlint_κ, ENNReal.toReal_ofReal (by positivity)]

/-- Expected number of potential vehicular targets $n_{\mathrm{P}}(R) = \lambda_v \,
l_{\mathrm{P}}(R)$ inside $\mathcal{N}_{(0, 0)}^+(R)$. -/
def plpExpectedTargetCount (lamV lamL R Ω : ℝ) : ℝ :=
  lamV * plpPalmExpectedSectorLength lamL R Ω

/-- Defining formula for `plpExpectedTargetCount`. -/
lemma plpExpectedTargetCount_def (lamV lamL R Ω : ℝ) :
    plpExpectedTargetCount lamV lamL R Ω = lamV * plpPalmExpectedSectorLength lamL R Ω := (rfl)

/-- Closed-form target count identity $n_{\mathrm{P}}(R) = \lambda_v (\lambda_{\mathrm{L}}
\pi \Omega R^2 + R)$. -/
theorem plpExpectedTargetCount_eq (lamV : ℝ) {lamL R Ω : ℝ} (hlamL : 0 ≤ lamL)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    plpExpectedTargetCount lamV lamL R Ω = lamV * (lamL * Real.pi * Ω * R ^ 2 + R) := by
  rw [plpExpectedTargetCount_def, plp_palm_expected_sector_length hlamL hR hΩ0 hΩ1]

/-- Exact set identification of `radarSector 0 R Ω` with `forwardTargetSector 0 R Ω`. -/
theorem radarSector_zero_eq_forwardTargetSector (R Ω : ℝ) :
    radarSector 0 R Ω = forwardTargetSector 0 R Ω :=
  radarSector_eq_forwardTargetSector 0 R Ω

/-- Homogeneity of `plpExpectedTargetCount` in the 1D vehicular intensity `lamV`. -/
theorem plpExpectedTargetCount_smul_lamV (c lamV lamL R Ω : ℝ) :
    plpExpectedTargetCount (c * lamV) lamL R Ω = c * plpExpectedTargetCount lamV lamL R Ω := by
  simp only [plpExpectedTargetCount_def, mul_assoc]

/-- Additivity of `plpExpectedSectorLength` in nonnegative street intensities `lamL₁, lamL₂`. -/
theorem plpExpectedSectorLength_add_lamL {lamL₁ lamL₂ : ℝ} (h1 : 0 ≤ lamL₁) (h2 : 0 ≤ lamL₂)
    (R Ω : ℝ) :
    plpExpectedSectorLength (lamL₁ + lamL₂) R Ω =
      plpExpectedSectorLength lamL₁ R Ω + plpExpectedSectorLength lamL₂ R Ω := by
  simp only [plpExpectedSectorLength_def, plpLineIntensity_def, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal (add_nonneg h1 h2)]
  ring

/-- Positive homogeneity of `plpExpectedSectorLength` in the street intensity `lamL`. -/
theorem plpExpectedSectorLength_smul_lamL {c : ℝ} (hc : 0 ≤ c) (lamL R Ω : ℝ) :
    plpExpectedSectorLength (c * lamL) R Ω = c * plpExpectedSectorLength lamL R Ω := by
  simp only [plpExpectedSectorLength_def, plpLineIntensity_def, integral_smul_measure, smul_eq_mul]
  rw [ENNReal.ofReal_mul hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_assoc]

/-- Scaling of `plpExpectedSectorLength` in the half-beamwidth `Ω` within `(0, π / 2)`. -/
theorem plpExpectedSectorLength_smul_omega {c lamL R Ω : ℝ} (hlamL : 0 ≤ lamL) (hR : 0 ≤ R)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hc : 0 < c) (hcΩ1 : c * Ω < Real.pi / 2) :
    plpExpectedSectorLength lamL R (c * Ω) = c * plpExpectedSectorLength lamL R Ω := by
  rw [plp_expected_sector_length hlamL hR (mul_pos hc hΩ0) hcΩ1,
    plp_expected_sector_length hlamL hR hΩ0 hΩ1]
  ring

/-- `plpExpectedTargetCount` is strictly increasing in `lamV`. -/
theorem plpExpectedTargetCount_strictMono_lamV {lamL R Ω : ℝ} (hlamL : 0 ≤ lamL)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    StrictMono (fun lamV ↦ plpExpectedTargetCount lamV lamL R Ω) := by
  intro v₁ v₂ hv
  dsimp only
  rw [plpExpectedTargetCount_eq v₁ hlamL hR hΩ0 hΩ1,
    plpExpectedTargetCount_eq v₂ hlamL hR hΩ0 hΩ1]
  exact mul_lt_mul_of_pos_right hv (by positivity)

/-- `plpExpectedTargetCount` is strictly increasing in `lamL ≥ 0`. -/
theorem plpExpectedTargetCount_strictMono_lamL {lamV R Ω : ℝ} (hlamV : 0 < lamV)
    (hR : 0 < R) (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) :
    StrictMonoOn (fun lamL ↦ plpExpectedTargetCount lamV lamL R Ω) (Set.Ici 0) := by
  intro l₁ hl₁ l₂ hl₂ hl
  dsimp only
  rw [plpExpectedTargetCount_eq lamV hl₁ hR hΩ0 hΩ1,
    plpExpectedTargetCount_eq lamV hl₂ hR hΩ0 hΩ1]
  have hmul : l₁ * (Real.pi * Ω * R ^ 2) < l₂ * (Real.pi * Ω * R ^ 2) :=
    mul_lt_mul_of_pos_right hl (by positivity)
  exact mul_lt_mul_of_pos_left (by linarith [show l₁ * Real.pi * Ω * R ^ 2 =
    l₁ * (Real.pi * Ω * R ^ 2) from by ring,
    show l₂ * Real.pi * Ω * R ^ 2 = l₂ * (Real.pi * Ω * R ^ 2) from by ring]) hlamV

/-- `plpExpectedTargetCount` is strictly increasing in `Ω ∈ (0, π / 2)`. -/
theorem plpExpectedTargetCount_strictMono_omega {lamV lamL R : ℝ}
    (hlamV : 0 < lamV) (hlamL : 0 < lamL) (hR : 0 < R) :
    StrictMonoOn (fun Ω ↦ plpExpectedTargetCount lamV lamL R Ω) (Set.Ioo 0 (Real.pi / 2)) := by
  intro ω₁ hω₁ ω₂ hω₂ hω
  dsimp only
  rw [plpExpectedTargetCount_eq lamV hlamL.le hR hω₁.1 hω₁.2,
    plpExpectedTargetCount_eq lamV hlamL.le hR hω₂.1 hω₂.2]
  have hmul : ω₁ * (lamL * Real.pi * R ^ 2) < ω₂ * (lamL * Real.pi * R ^ 2) :=
    mul_lt_mul_of_pos_right hω (by positivity)
  exact mul_lt_mul_of_pos_left (by linarith [show lamL * Real.pi * ω₁ * R ^ 2 =
    ω₁ * (lamL * Real.pi * R ^ 2) from by ring,
    show lamL * Real.pi * ω₂ * R ^ 2 = ω₂ * (lamL * Real.pi * R ^ 2) from by ring]) hlamV

end ExpectedSectorLengthAndTargetCount

section LiteralTheorem1Discrepancies

/-- Case 1 chord integrand $p_1$ from Lemma 1 and Theorem 1. -/
def paperChordP1 (θ u R Ω : ℝ) : ℝ :=
  u * Real.tan Ω / (|Real.sin θ| + |Real.cos θ| * Real.tan Ω) +
    √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2) - u * |Real.cos θ|

lemma paperChordP1_def (θ u R Ω : ℝ) :
    paperChordP1 θ u R Ω = u * Real.tan Ω / (|Real.sin θ| + |Real.cos θ| * Real.tan Ω) +
      √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2) - u * |Real.cos θ| := (rfl)

/-- Case 2 chord integrand $p_2$ from Lemma 1 and Theorem 1. -/
def paperChordP2 (θ u Ω : ℝ) : ℝ :=
  2 * u * Real.sin θ * Real.tan Ω / (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2)

lemma paperChordP2_def (θ u Ω : ℝ) :
    paperChordP2 θ u Ω =
      2 * u * Real.sin θ * Real.tan Ω / (Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.tan Ω ^ 2) :=
  (rfl)

/-- Case 3 chord integrand $p_3$ from Lemma 1 and Theorem 1. -/
def paperChordP3 (θ u R : ℝ) : ℝ := 2 * √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2)

lemma paperChordP3_def (θ u R : ℝ) :
    paperChordP3 θ u R = 2 * √(R ^ 2 - u ^ 2 * Real.sin θ ^ 2) := (rfl)

/-- Case 4 chord integrand $p_4$ from Lemma 1 and Theorem 1. -/
def paperChordP4 (θ u R Ω : ℝ) : ℝ :=
  (R * paperCosAlphaM θ u R - u * |Real.tan θ| / (|Real.tan θ| + Real.tan Ω)) * |1 / Real.cos θ|

lemma paperChordP4_def (θ u R Ω : ℝ) :
    paperChordP4 θ u R Ω =
      (R * paperCosAlphaM θ u R - u * |Real.tan θ| / (|Real.tan θ| + Real.tan Ω)) *
        |1 / Real.cos θ| := (rfl)

/-- Case 5 chord integrand $p_5$ from Lemma 1 and Theorem 1. -/
def paperChordP5 (θ u R Ω : ℝ) : ℝ :=
  (R * paperCosAlphaM θ u R - u * |Real.tan θ| / (|Real.tan θ| - Real.tan Ω)) * |1 / Real.cos θ|

lemma paperChordP5_def (θ u R Ω : ℝ) :
    paperChordP5 θ u R Ω =
      (R * paperCosAlphaM θ u R - u * |Real.tan θ| / (|Real.tan θ| - Real.tan Ω)) *
        |1 / Real.cos θ| := (rfl)

/-- Upper limit $R(\cos\Omega + |\cot\theta|\sin\Omega)$ on Term 4's outer $\mathrm{d}r$
integral. -/
def paperTerm4UpperLimit (θ R Ω : ℝ) : ℝ := R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω)

lemma paperTerm4UpperLimit_def (θ R Ω : ℝ) :
    paperTerm4UpperLimit θ R Ω = R * (Real.cos Ω + |1 / Real.tan θ| * Real.sin Ω) := (rfl)

/-- Lower limit $R(\cos\Omega - |\cot\theta|\sin\Omega)$ on Term 5's outer $\mathrm{d}r$
integral. -/
def paperTerm5LowerLimit (θ R Ω : ℝ) : ℝ := R * (Real.cos Ω - |1 / Real.tan θ| * Real.sin Ω)

lemma paperTerm5LowerLimit_def (θ R Ω : ℝ) :
    paperTerm5LowerLimit θ R Ω = R * (Real.cos Ω - |1 / Real.tan θ| * Real.sin Ω) := (rfl)

/-- Literal 5-term expression for $\bar{l}$ from Theorem 1 (`main.tex:457-461`), with Terms 1–3
integrating `θ` inside `r` (Term 1 omitting $[\pi - \alpha_{\rm n}, \pi]$) and Terms 4–5 written
with the swapped `r`-inside-`θ` order required to make `θ` in `paperTerm4UpperLimit` and
`paperTerm5LowerLimit` well-scoped. -/
def paperPlpMeanChordLiteral (R Ω : ℝ) : ℝ :=
  let t1 := ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..paperAlphaN r R Ω, paperChordP1 θ r R Ω
  let t2 := ∫ r in (0 : ℝ)..(R * Real.cos Ω),
    ∫ θ in (paperAlphaN r R Ω)..(Real.pi - paperAlphaN r R Ω), paperChordP2 θ r Ω
  let t3 := ∫ r in (R * Real.cos Ω)..R,
    ∫ θ in (paperAlphaN r R Ω)..(Real.pi - paperAlphaN r R Ω), paperChordP3 θ r R
  let t4 := ∫ θ in (0 : ℝ)..Real.pi,
    ∫ r in R..paperTerm4UpperLimit θ R Ω, paperChordP4 θ r R Ω
  let t5 := ∫ θ in Real.pi..(2 * Real.pi),
    ∫ r in paperTerm5LowerLimit θ R Ω..0, paperChordP5 θ r R Ω
  (1 / (2 * Real.pi * R)) * (t1 + t2 + t3 + t4 + t5)

lemma paperPlpMeanChordLiteral_def (R Ω : ℝ) :
    paperPlpMeanChordLiteral R Ω =
      let t1 := ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..paperAlphaN r R Ω, paperChordP1 θ r R Ω
      let t2 := ∫ r in (0 : ℝ)..(R * Real.cos Ω),
        ∫ θ in (paperAlphaN r R Ω)..(Real.pi - paperAlphaN r R Ω), paperChordP2 θ r Ω
      let t3 := ∫ r in (R * Real.cos Ω)..R,
        ∫ θ in (paperAlphaN r R Ω)..(Real.pi - paperAlphaN r R Ω), paperChordP3 θ r R
      let t4 := ∫ θ in (0 : ℝ)..Real.pi,
        ∫ r in R..paperTerm4UpperLimit θ R Ω, paperChordP4 θ r R Ω
      let t5 := ∫ θ in Real.pi..(2 * Real.pi),
        ∫ r in paperTerm5LowerLimit θ R Ω..0, paperChordP5 θ r R Ω
      (1 / (2 * Real.pi * R)) * (t1 + t2 + t3 + t4 + t5) := (rfl)

/-- Witness that Term 1 of Theorem 1 omits the symmetric branch $[\pi - \alpha_{\rm n}, \pi]$:
at `r = 1 / 2`, `R = 1`, `Ω = π / 6`, `θ = 5 * π / 6`, we have
`θ ∈ (π - α_n, π)` with `paperAlphaN r R Ω < θ` and `paperAlphaN (r / sin θ) R Ω < θ`, while both
`paperChordP1 θ r R Ω` and `paperChordP1 θ (r / sin θ) R Ω` (as well as the exact chord length
`lineSegmentLengthInSector θ r R Ω`) are strictly positive. -/
theorem theo1_literal_omits_symm_branch :
    let r : ℝ := 1 / 2
    let R : ℝ := 1
    let Ω : ℝ := Real.pi / 6
    let θ : ℝ := 5 * Real.pi / 6
    paperAlphaN r R Ω < θ ∧ Real.pi - paperAlphaN r R Ω < θ ∧ θ < Real.pi ∧
      paperAlphaN (r / Real.sin θ) R Ω < θ ∧
      Real.pi - paperAlphaN (r / Real.sin θ) R Ω < θ ∧
      0 < paperChordP1 θ r R Ω ∧
      0 < paperChordP1 θ (r / Real.sin θ) R Ω ∧
      0 < lineSegmentLengthInSector θ r R Ω := by
  intro r R Ω θ
  have hsinθ : Real.sin θ = 1 / 2 := by
    rw [show θ = Real.pi - Real.pi / 6 by dsimp [θ]; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcosθ : Real.cos θ = -(√3 / 2) := by
    rw [show θ = Real.pi - Real.pi / 6 by dsimp [θ]; ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsinΩ : Real.sin Ω = 1 / 2 := Real.sin_pi_div_six
  have hcosΩ : Real.cos Ω = √3 / 2 := Real.cos_pi_div_six
  have htanΩ : Real.tan Ω = 1 / √3 := by
    dsimp [Ω]; rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]; ring
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (1 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_lt : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_pos : 0 < √3 := by linarith
  have hαr_gt : Real.pi / 4 < paperAlphaN r R Ω := by
    rw [paperAlphaN_def]; dsimp [r, R]
    rw [hsinΩ, hcosΩ, abs_of_pos (by linarith), ← Real.arctan_one]
    exact Real.arctan_strictMono (by rw [one_lt_div (by linarith)]; linarith)
  have hαr_lt : paperAlphaN r R Ω < Real.pi / 2 := by
    rw [paperAlphaN_def]; exact Real.arctan_lt_pi_div_two _
  have hu_eq : r / Real.sin θ = 1 := by dsimp [r]; rw [hsinθ]; norm_num
  have hαu_gt : Real.pi / 4 < paperAlphaN (r / Real.sin θ) R Ω := by
    rw [hu_eq, paperAlphaN_def]; dsimp [R]
    rw [hsinΩ, hcosΩ, abs_of_neg (by linarith), neg_sub, ← Real.arctan_one]
    exact Real.arctan_strictMono (by rw [one_lt_div (by linarith)]; linarith)
  have hαu_lt : paperAlphaN (r / Real.sin θ) R Ω < Real.pi / 2 := by
    rw [paperAlphaN_def]; exact Real.arctan_lt_pi_div_two _
  have hp1_r : 0 < paperChordP1 θ r R Ω := by
    rw [paperChordP1_def, hsinθ, hcosθ, htanΩ, abs_of_pos (by norm_num),
      abs_of_neg (neg_neg_of_pos (by positivity)), neg_neg]
    dsimp [r, R]
    have hterm1 : 0 < (1 / 2 : ℝ) * (1 / √3) / (1 / 2 + √3 / 2 * (1 / √3)) := by positivity
    have hsq_rad : √((1 : ℝ) ^ 2 - (1 / 2) ^ 2 * (1 / 2) ^ 2) ^ 2 =
        1 ^ 2 - (1 / 2) ^ 2 * (1 / 2) ^ 2 := Real.sq_sqrt (by norm_num)
    have hsq_lt : ((1 / 2 : ℝ) * (√3 / 2)) ^ 2 <
        √((1 : ℝ) ^ 2 - (1 / 2) ^ 2 * (1 / 2) ^ 2) ^ 2 := by rw [hsq_rad]; nlinarith
    have hpos : 0 < √((1 : ℝ) ^ 2 - (1 / 2) ^ 2 * (1 / 2) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith [(abs_lt_of_sq_lt_sq' hsq_lt hpos.le).2]
  have hp1_u : 0 < paperChordP1 θ (r / Real.sin θ) R Ω := by
    rw [hu_eq, paperChordP1_def, hsinθ, hcosθ, htanΩ, abs_of_pos (by norm_num),
      abs_of_neg (neg_neg_of_pos (by positivity)), neg_neg]
    dsimp [R]
    have hden : (1 / 2 : ℝ) + √3 / 2 * (1 / √3) = 1 := by field_simp; ring
    have hsq_eq : √((1 : ℝ) ^ 2 - 1 ^ 2 * (1 / 2) ^ 2) = √3 / 2 := by
      rw [show (1 : ℝ) ^ 2 - 1 ^ 2 * (1 / 2) ^ 2 = (√3 / 2) ^ 2 by nlinarith,
        Real.sqrt_sq (by positivity)]
    rw [hden, hsq_eq]
    nlinarith [one_div_pos.mpr hsqrt3_pos]
  have htrue_pos : 0 < lineSegmentLengthInSector θ r R Ω := by
    have hΩ0 : 0 < Ω := by dsimp [Ω]; positivity
    have hΩ1 : Ω < Real.pi / 2 := by dsimp [Ω]; linarith [Real.pi_pos]
    have hsp : Real.sin (θ + Ω) = 0 := by
      rw [show θ + Ω = Real.pi by dsimp [θ, Ω]; ring, Real.sin_pi]
    have hsm : Real.sin (θ - Ω) = √3 / 2 := by
      rw [show θ - Ω = Real.pi - Real.pi / 3 by dsimp [θ, Ω]; ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hcsm : Real.cos (θ - Ω) = -(1 / 2) := by
      rw [show θ - Ω = Real.pi - Real.pi / 3 by dsimp [θ, Ω]; ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [lineSegmentLengthInSector_eq_exact hΩ0 hΩ1 (by dsimp [R]; positivity)
      (by dsimp [r]; positivity), exactSectorChordLength_def,
      ite_eq_right_iff.mpr (by dsimp [R, r]; intro h; norm_num at h),
      ite_eq_right_iff.mpr (by rw [hsm]; intro h; linarith),
      ite_eq_right_iff.mpr (by dsimp [r]; intro h; norm_num at h)]
    split_ifs with hsp_pos _ hsm_neg
    · rw [hsp] at hsp_pos; exact absurd hsp_pos (lt_irrefl 0)
    · rw [hsp] at hsp_pos; exact absurd hsp_pos (lt_irrefl 0)
    · dsimp only [r, R]
      rw [show (1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = (√3 / 2) ^ 2 by nlinarith,
        Real.sqrt_sq (by positivity), hcsm, hsm]
      have hneg_div : (1 / 2 : ℝ) * -(1 / 2) / (√3 / 2) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have hmin_eq : min (√3 / 2) ((1 / 2 : ℝ) * -(1 / 2) / (√3 / 2)) =
          (1 / 2 : ℝ) * -(1 / 2) / (√3 / 2) := min_eq_right (by linarith)
      have hval : (1 / 2 : ℝ) * -(1 / 2) / (√3 / 2) + √3 / 2 = 1 / √3 := by field_simp; nlinarith
      rw [hmin_eq, sub_neg_eq_add, hval, max_eq_left (one_div_pos.mpr hsqrt3_pos).le]
      exact one_div_pos.mpr hsqrt3_pos
    · rw [hsm] at hsm_neg; exact absurd (by positivity) hsm_neg
  exact ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith,
    by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos],
    by dsimp [θ]; linarith, hp1_r, hp1_u, htrue_pos⟩

private lemma sqrt3_recip_ne_one {Ω : ℝ} (hsinΩ : 0 < Real.sin Ω) :
    (1 : ℝ) * (Real.cos Ω + |1 / (1 : ℝ)| * Real.sin Ω) ≠
      1 * (Real.cos Ω + |1 / √3| * Real.sin Ω) := by
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (1 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [show |1 / (1 : ℝ)| = 1 by norm_num,
    abs_of_pos (one_div_pos.mpr (by linarith : (0 : ℝ) < √3))]
  intro heq
  have hmul : 1 / √(3 : ℝ) = 1 := by nlinarith
  have := congrArg (· * √3) hmul
  field_simp at this; linarith

/-- Witness that the outer `dr` limits printed in Terms 4 and 5 of Theorem 1
(`main.tex:459-460`) vary non-trivially with the inner variable `θ` on `[0, π]` and `[π, 2π]`,
rendering the printed `dr`-outside-`dθ` order ill-formed without swapping the limits. -/
theorem theo1_literal_reversed_limits_discrepancy :
    let R : ℝ := 1
    let Ω : ℝ := Real.pi / 6
    let θ₁ : ℝ := Real.pi / 4
    let θ₂ : ℝ := Real.pi / 3
    let θ₃ : ℝ := 5 * Real.pi / 4
    let θ₄ : ℝ := 4 * Real.pi / 3
    θ₁ ∈ Set.Icc 0 Real.pi ∧ θ₂ ∈ Set.Icc 0 Real.pi ∧
      paperTerm4UpperLimit θ₁ R Ω ≠ paperTerm4UpperLimit θ₂ R Ω ∧
      θ₃ ∈ Set.Icc Real.pi (2 * Real.pi) ∧ θ₄ ∈ Set.Icc Real.pi (2 * Real.pi) ∧
      paperTerm5LowerLimit θ₃ R Ω ≠ paperTerm5LowerLimit θ₄ R Ω := by
  intro R Ω θ₁ θ₂ θ₃ θ₄
  have htan3 : Real.tan θ₃ = 1 := by
    rw [show θ₃ = Real.pi / 4 + Real.pi by dsimp [θ₃]; ring, Real.tan_add_pi, Real.tan_pi_div_four]
  have htan4 : Real.tan θ₄ = √3 := by
    rw [show θ₄ = Real.pi / 3 + Real.pi by dsimp [θ₄]; ring, Real.tan_add_pi,
      Real.tan_pi_div_three]
  have hsinΩ : 0 < Real.sin Ω := by dsimp [Ω]; rw [Real.sin_pi_div_six]; norm_num
  have hne12 : paperTerm4UpperLimit θ₁ R Ω ≠ paperTerm4UpperLimit θ₂ R Ω := by
    rw [paperTerm4UpperLimit_def, paperTerm4UpperLimit_def, Real.tan_pi_div_four,
      Real.tan_pi_div_three]
    exact sqrt3_recip_ne_one hsinΩ
  have hne34 : paperTerm5LowerLimit θ₃ R Ω ≠ paperTerm5LowerLimit θ₄ R Ω := by
    rw [paperTerm5LowerLimit_def, paperTerm5LowerLimit_def, htan3, htan4]
    dsimp [R]; exact fun heq ↦ sqrt3_recip_ne_one hsinΩ (by linarith)
  exact ⟨⟨by dsimp [θ₁]; positivity, by dsimp [θ₁]; linarith [Real.pi_pos]⟩,
    ⟨by dsimp [θ₂]; positivity, by dsimp [θ₂]; linarith [Real.pi_pos]⟩, hne12,
    ⟨by dsimp [θ₃]; linarith [Real.pi_pos], by dsimp [θ₃]; linarith [Real.pi_pos]⟩,
    ⟨by dsimp [θ₄]; linarith [Real.pi_pos], by dsimp [θ₄]; linarith [Real.pi_pos]⟩, hne34⟩

end LiteralTheorem1Discrepancies

end Papers.arxiv_2412_00441

end
