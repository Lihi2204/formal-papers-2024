module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MoranPressure
public import Papers.arxiv_2407_15027.ShiftEvaluation
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple

/-!
# Conditional Variational Principles for Multifractal Level Sets

This module assembles the chains from `Packing` (`[YCZ22, Proposition 3.4]`), `LevelSets`
(Proposition 3.1 / `\label{prop 3.1}`), `PackingLevelSet` (Proposition 3.2), `MisiurewiczLevelSet`
(Proposition 3.3), and `MoranPressure` (Proposition 3.5 / `\label{prop 3.5}`) to establish under
standard Lean axioms:

1. **Theorem 1.1 for arbitrary continuous transformations**: on a compact Borel
   metric space `(X, d)` with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and
   continuous observables `φ, ψ : X → ℝ`, the upper and lower Bowen, packing, `Λ_φ`, and Romagnoli
   variational metric mean dimensions with potential of `birkhoffLevelSet f φ α` coincide
   unconditionally for every `α : ℝ` (including when `birkhoffLevelSet f φ α = ∅`, all equal
   `⊥`).
2. **Theorem 1.1 for homeomorphisms**: when `e : X ≃ₜ X` is a homeomorphism
   satisfying `Dynamics.HasSpecification ⇑e`, all five upper (resp. lower) quantities—adding the
   small-diameter partition variational functional `hUpperMetricMeanDimPot` (resp.
   `hLowerMetricMeanDimPot`)—coincide.
3. **Finite-entropy collapse**: when `Dynamics.coverEntropy f Set.univ < ⊤` and
   `(birkhoffLevelSet f φ α).Nonempty`, all ten upper and lower quantities collapse to
   `⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)`.
4. **Joint non-vacuity and infinite-entropy evaluation**: on the Hilbert-cube shift
   `(UnitCubeShiftSpace, ⇑unitCubeShift)` (`Dynamics.upperMetricMeanDim = 1`), all standing
   hypotheses of Theorem 1.1 hold jointly for `φ(x) = x_0`, `α = 1 / 2`, and `ψ(x) = a * x_0 + c`,
   with all ten quantities equal to `((1 + a / 2 + c : ℝ) : EReal)`.

## Main declarations

- `Papers.arxiv_2407_15027.mainTheorem_continuous_upper`,
  `Papers.arxiv_2407_15027.mainTheorem_continuous_lower`,
  `Papers.arxiv_2407_15027.mainTheorem_continuous`.
- `Papers.arxiv_2407_15027.mainTheorem_homeomorph_upper`,
  `Papers.arxiv_2407_15027.mainTheorem_homeomorph_lower`.
- `Papers.arxiv_2407_15027.metricMeanDimPot_upper_eq_bot_of_empty`,
  `Papers.arxiv_2407_15027.metricMeanDimPot_lower_eq_bot_of_empty`.
- `Papers.arxiv_2407_15027.mainTheorem_finite_coverEntropy_upper`,
  `Papers.arxiv_2407_15027.mainTheorem_finite_coverEntropy_lower`.
- `Papers.arxiv_2407_15027.mainTheorem_unitCubeShift_upper`,
  `Papers.arxiv_2407_15027.mainTheorem_unitCubeShift_lower`,
  `Papers.arxiv_2407_15027.unitCubeShift_mainTheorem_hypotheses`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §1, Theorem 1.1 /
`\label{thm 2.3}` (`main.tex` lines 139–149) and §4 preamble (`main.tex` lines 394–400).

## Formalization Notes

- For general non-invertible continuous `f : X → X`, `H_φ` in `\label{thm 2.3}` uses Romagnoli's
  small-diameter open-cover entropy `hRomagnoliUpperMetricMeanDimPot` /
  `hRomagnoliLowerMetricMeanDimPot` (see `ScaleCounterexamples.lean` for `\label{lem 3.3}`), while
  for homeomorphisms `e : X ≃ₜ X` both the Romagnoli open-cover and small-diameter partition
  variational formulations agree.
- `mainTheorem_continuous` and `mainTheorem_homeomorph_*` do not require
  `(birkhoffLevelSet f φ α).Nonempty` (`α ∈ L_φ` in `\label{thm 2.3}`), as all quantities vanish to
  `⊥` on `∅` under `Dynamics.HasSpecification f`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Section 1: Main Conditional Variational Principles -/

section MainTheorem

/-- **Theorem 1.1, upper version for arbitrary continuous maps**: on a compact
Borel metric space `X` with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and
continuous observables `φ, ψ : X → ℝ`, the upper Bowen, packing, `Λ_φ`, and Romagnoli metric mean
dimensions with potential of `birkhoffLevelSet f φ α` coincide unconditionally. -/
theorem mainTheorem_continuous_upper
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ∧
      packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        lambdaUpperMetricMeanDimPot f φ α ψ ∧
      lambdaUpperMetricMeanDimPot f φ α ψ =
        hRomagnoliUpperMetricMeanDimPot f φ α ψ := by
  have h1 := bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot hf
    (birkhoffLevelSet f φ α) hψ
  have h2 := packingUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot hf hspec hφ α hψ
  have h3 := lambdaUpperMetricMeanDimPot_le_hRomagnoliUpperMetricMeanDimPot hf hφ α hψ
  have h4 := hRomagnoliUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot hf hspec hφ α hψ
  exact ⟨le_antisymm h1 (h2.trans (h3.trans h4)),
    le_antisymm h2 (h3.trans (h4.trans h1)),
    le_antisymm h3 (h4.trans (h1.trans h2))⟩

/-- **Theorem 1.1, lower version for arbitrary continuous maps**: on a compact
Borel metric space `X` with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and
continuous observables `φ, ψ : X → ℝ`, the lower Bowen, packing, `Λ_φ`, and Romagnoli metric mean
dimensions with potential of `birkhoffLevelSet f φ α` coincide unconditionally. -/
theorem mainTheorem_continuous_lower
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ∧
      packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        lambdaLowerMetricMeanDimPot f φ α ψ ∧
      lambdaLowerMetricMeanDimPot f φ α ψ =
        hRomagnoliLowerMetricMeanDimPot f φ α ψ := by
  have h1 := bowenLowerMetricMeanDimPot_le_packingLowerMetricMeanDimPot hf
    (birkhoffLevelSet f φ α) hψ
  have h2 := packingLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot hf hspec hφ α hψ
  have h3 := lambdaLowerMetricMeanDimPot_le_hRomagnoliLowerMetricMeanDimPot hf hφ α hψ
  have h4 := hRomagnoliLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot hf hspec hφ α hψ
  exact ⟨le_antisymm h1 (h2.trans (h3.trans h4)),
    le_antisymm h2 (h3.trans (h4.trans h1)),
    le_antisymm h3 (h4.trans (h1.trans h2))⟩

/-- **Theorem 1.1, full upper and lower version for arbitrary continuous maps**:
combines both the upper and lower 4-way conditional variational principles. -/
theorem mainTheorem_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    (bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ∧
      packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        lambdaUpperMetricMeanDimPot f φ α ψ ∧
      lambdaUpperMetricMeanDimPot f φ α ψ =
        hRomagnoliUpperMetricMeanDimPot f φ α ψ) ∧
    (bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ∧
      packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ =
        lambdaLowerMetricMeanDimPot f φ α ψ ∧
      lambdaLowerMetricMeanDimPot f φ α ψ =
        hRomagnoliLowerMetricMeanDimPot f φ α ψ) :=
  ⟨mainTheorem_continuous_upper hf hspec hφ α hψ,
    mainTheorem_continuous_lower hf hspec hφ α hψ⟩

/-- **Theorem 1.1, 5-way upper version for homeomorphisms**: when `e : X ≃ₜ X`
is a homeomorphism with `Dynamics.HasSpecification ⇑e`, both Romagnoli open-cover entropy and
small-diameter partition entropy coincide with Bowen, packing, and `Λ_φ` upper metric mean
dimensions with potential. -/
theorem mainTheorem_homeomorph_upper
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenUpperMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ =
        packingUpperMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ ∧
      packingUpperMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ =
        lambdaUpperMetricMeanDimPot (e : X → X) φ α ψ ∧
      lambdaUpperMetricMeanDimPot (e : X → X) φ α ψ =
        hRomagnoliUpperMetricMeanDimPot (e : X → X) φ α ψ ∧
      hRomagnoliUpperMetricMeanDimPot (e : X → X) φ α ψ =
        hUpperMetricMeanDimPot (e : X → X) φ α ψ := by
  have h1 := bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot e.continuous
    (birkhoffLevelSet (e : X → X) φ α) hψ
  have h2 := packingUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot e.continuous hspec hφ α hψ
  have h3 := lambdaUpperMetricMeanDimPot_le_hRomagnoliUpperMetricMeanDimPot e.continuous hφ α hψ
  have h4 := hRomagnoliUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot (e : X → X) φ α hψ
  have h5 := hUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot e hspec hφ α hψ
  exact ⟨le_antisymm h1 (h2.trans (h3.trans (h4.trans h5))),
    le_antisymm h2 (h3.trans (h4.trans (h5.trans h1))),
    le_antisymm h3 (h4.trans (h5.trans (h1.trans h2))),
    le_antisymm h4 (h5.trans (h1.trans (h2.trans h3)))⟩

/-- **Theorem 1.1, 5-way lower version for homeomorphisms**: when `e : X ≃ₜ X`
is a homeomorphism with `Dynamics.HasSpecification ⇑e`, both Romagnoli open-cover entropy and
small-diameter partition entropy coincide with Bowen, packing, and `Λ_φ` lower metric mean
dimensions with potential. -/
theorem mainTheorem_homeomorph_lower
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenLowerMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ =
        packingLowerMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ ∧
      packingLowerMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ =
        lambdaLowerMetricMeanDimPot (e : X → X) φ α ψ ∧
      lambdaLowerMetricMeanDimPot (e : X → X) φ α ψ =
        hRomagnoliLowerMetricMeanDimPot (e : X → X) φ α ψ ∧
      hRomagnoliLowerMetricMeanDimPot (e : X → X) φ α ψ =
        hLowerMetricMeanDimPot (e : X → X) φ α ψ := by
  have h1 := bowenLowerMetricMeanDimPot_le_packingLowerMetricMeanDimPot e.continuous
    (birkhoffLevelSet (e : X → X) φ α) hψ
  have h2 := packingLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot e.continuous hspec hφ α hψ
  have h3 := lambdaLowerMetricMeanDimPot_le_hRomagnoliLowerMetricMeanDimPot e.continuous hφ α hψ
  have h4 := hRomagnoliLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot (e : X → X) φ α hψ
  have h5 := hLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot e hspec hφ α hψ
  exact ⟨le_antisymm h1 (h2.trans (h3.trans (h4.trans h5))),
    le_antisymm h2 (h3.trans (h4.trans (h5.trans h1))),
    le_antisymm h3 (h4.trans (h5.trans (h1.trans h2))),
    le_antisymm h4 (h5.trans (h1.trans (h2.trans h3)))⟩

end MainTheorem

/-! ## Section 2: Empty-Level-Set Collapse to `⊥` -/

section EmptyLevelSet

private lemma invMeasureLevelSet_empty_of_birkhoffLevelSet_empty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hemp : birkhoffLevelSet f φ α = ∅) :
    invMeasureLevelSet f φ α = ∅ := by
  by_contra hne
  have hinv_ne : (invMeasureLevelSet f φ α).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hK_ne := (invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty hf hspec hφ α).mp hinv_ne
  rw [hemp] at hK_ne
  exact Set.not_nonempty_empty hK_ne

private lemma log_one_div_pos_main {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

/-- When `birkhoffLevelSet f φ α = ∅` and `f` satisfies `Dynamics.HasSpecification f`, all five
upper multifractal metric mean dimensions with potential equal `⊥`. -/
theorem metricMeanDimPot_upper_eq_bot_of_empty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hemp : birkhoffLevelSet f φ α = ∅)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ ∧
      packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ ∧
      lambdaUpperMetricMeanDimPot f φ α ψ = ⊥ ∧
      hRomagnoliUpperMetricMeanDimPot f φ α ψ = ⊥ ∧
      hUpperMetricMeanDimPot f φ α ψ = ⊥ := by
  have hinv_emp : invMeasureLevelSet f φ α = ∅ :=
    invMeasureLevelSet_empty_of_birkhoffLevelSet_empty hf hspec hφ hemp
  obtain ⟨h12, h23, h34⟩ := mainTheorem_continuous_upper hf hspec hφ α hψ
  have hbow : bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ := by
    rw [hemp, bowenUpperMetricMeanDimPot_empty]
  have hpack : packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ := by
    rw [hemp, packingUpperMetricMeanDimPot_empty]
  have hlam : lambdaUpperMetricMeanDimPot f φ α ψ = ⊥ := h23.symm.trans hpack
  have hrom : hRomagnoliUpperMetricMeanDimPot f φ α ψ = ⊥ := h34.symm.trans hlam
  have hpart : hUpperMetricMeanDimPot f φ α ψ = ⊥ := by
    have hev : (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hScalePot_def, hinv_emp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_main hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hUpperMetricMeanDimPot_def, limsup_congr hev, limsup_const]
  exact ⟨hbow, hpack, hlam, hrom, hpart⟩

/-- When `birkhoffLevelSet f φ α = ∅` and `f` satisfies `Dynamics.HasSpecification f`, all five
lower multifractal metric mean dimensions with potential equal `⊥`. -/
theorem metricMeanDimPot_lower_eq_bot_of_empty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hemp : birkhoffLevelSet f φ α = ∅)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ ∧
      packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ ∧
      lambdaLowerMetricMeanDimPot f φ α ψ = ⊥ ∧
      hRomagnoliLowerMetricMeanDimPot f φ α ψ = ⊥ ∧
      hLowerMetricMeanDimPot f φ α ψ = ⊥ := by
  have hinv_emp : invMeasureLevelSet f φ α = ∅ :=
    invMeasureLevelSet_empty_of_birkhoffLevelSet_empty hf hspec hφ hemp
  obtain ⟨_, h23, h34⟩ := mainTheorem_continuous_lower hf hspec hφ α hψ
  have hbow : bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ := by
    rw [hemp, bowenLowerMetricMeanDimPot_empty]
  have hpack : packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = ⊥ := by
    rw [hemp, packingLowerMetricMeanDimPot_empty]
  have hlam : lambdaLowerMetricMeanDimPot f φ α ψ = ⊥ := h23.symm.trans hpack
  have hrom : hRomagnoliLowerMetricMeanDimPot f φ α ψ = ⊥ := h34.symm.trans hlam
  have hpart : hLowerMetricMeanDimPot f φ α ψ = ⊥ := by
    have hev : (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hScalePot_def, hinv_emp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_main hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hLowerMetricMeanDimPot_def, liminf_congr hev, liminf_const]
  exact ⟨hbow, hpack, hlam, hrom, hpart⟩

end EmptyLevelSet

/-! ## Section 3: Finite-Topological-Entropy Collapse to Invariant-Measure Potential Supremum -/

section FiniteCoverEntropy

private lemma smallDiamPartitionEntropy_le_kolmogorovSinai_of_compact
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X) (μ : Measure X) {ε : ℝ} (hε : 0 < ε) :
    Dynamics.smallDiamPartitionEntropy f μ ε ≤ MeasureTheory.kolmogorovSinaiEntropy f μ := by
  obtain ⟨𝒰, hcov, hdiam, _⟩ :=
    Dynamics.exists_finset_openCover_univ_diam_le_lebesgue_ge (X := X)
      (show 0 < ε / 2 by positivity)
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun _ hU ↦ (hcov.isOpen hU).measurableSet
  obtain ⟨ξ, hξ_meas, hξ_ref, _⟩ :=
    MeasureTheory.exists_finpartition_refining_cover_card 𝒰.finite_toSet h𝒰_meas hcov.isSetCover
  have hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε := fun C hC ↦ by
    obtain ⟨U, hU, hCU⟩ := hξ_ref C (Finset.mem_coe.mpr hC)
    have hU' : U ∈ 𝒰 := Finset.mem_coe.mp hU
    exact (Metric.diam_mono hCU (hdiam U hU').1).trans_lt ((hdiam U hU').2.trans_lt (by linarith))
  exact Dynamics.smallDiamPartitionEntropy_le_kolmogorovSinaiEntropy f μ hξ_meas hξ_diam

private lemma ereal_add_mul_div_le (H : ℝ) {d : ℝ} (hd : 0 < d) (M : EReal) :
    ((H : EReal) + (d : EReal) * M) / (d : EReal) ≤ ((H / d : ℝ) : EReal) + M := by
  have hd_pos : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases M with
  | bot =>
    rw [EReal.mul_bot_of_pos hd_pos, EReal.add_bot, EReal.bot_div_of_pos_ne_top hd_pos hd_top,
      EReal.add_bot]
  | top =>
    rw [EReal.mul_top_of_pos hd_pos, EReal.coe_add_top,
      EReal.top_div_of_pos_ne_top hd_pos hd_top, EReal.coe_add_top]
  | coe m =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [add_div, mul_div_cancel_left₀ m hd.ne']

private lemma limsup_liminf_scalePot_eq_sup_integral_of_bounded
    {X : Type*} [MeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ)
    (ent : Measure X → ℝ → ℝ≥0∞) (S : ℝ → EReal)
    (hS_def : ∀ ε, S ε = ⨆ μ ∈ invMeasureLevelSet f φ α,
      ((ent (μ : Measure X) ε : EReal) +
        ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)))
    (H : ℝ)
    (hH_bd : ∀ μ ∈ invMeasureLevelSet f φ α, ∀ ε ∈ Ioo (0 : ℝ) 1,
      (ent (μ : Measure X) ε : EReal) ≤ (H : EReal)) :
    let M : EReal := ⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)
    limsup (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) = M ∧
      liminf (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) = M := by
  dsimp only
  set M : EReal := ⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)
  have hlog_top : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    refine (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun ε ↦ ?_
    simp [one_div]
  have hH_zero : Tendsto (fun ε : ℝ ↦ H / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hupper_lim : Tendsto (fun ε : ℝ ↦ ((H / Real.log (1 / ε) : ℝ) : EReal) + M)
      (𝓝[>] 0) (𝓝 M) := by
    have hcoe : Tendsto (fun ε : ℝ ↦ ((H / Real.log (1 / ε) : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) :=
      (continuous_coe_real_ereal.tendsto 0).comp hH_zero
    rcases eq_or_ne M ⊥ with hM | hM
    · simp only [hM, EReal.add_bot]; exact tendsto_const_nhds
    rcases eq_or_ne M ⊤ with hM' | hM'
    · simp only [hM', EReal.coe_add_top]; exact tendsto_const_nhds
    · obtain ⟨m, hm⟩ : ∃ m : ℝ, M = m := by
        cases hMeq : M with
        | bot => exact (hM hMeq).elim
        | top => exact (hM' hMeq).elim
        | coe m => exact ⟨m, rfl⟩
      simp only [hm]
      exact ((continuous_coe_real_ereal.tendsto m).comp
        (by simpa using hH_zero.add_const m)).congr fun ε ↦ by simp [← EReal.coe_add]
  have hev_lb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ S ε / (Real.log (1 / ε) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hd : 0 < Real.log (1 / ε) := log_one_div_pos_main hε.1 hε.2
    refine iSup₂_le fun μ hμ ↦ ?_
    have hle_S : ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal) ≤ S ε := by
      rw [hS_def ε]
      refine (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg (ent (μ : Measure X) ε))).trans ?_
      exact le_iSup₂ (f := fun (ν : ProbabilityMeasure X) (_ : ν ∈ invMeasureLevelSet f φ α) ↦
        ((ent (ν : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal))) μ hμ
    have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hle_S
    rw [← EReal.coe_div, mul_div_cancel_left₀ _ hd.ne'] at hdiv
    exact hdiv
  have hev_ub : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      S ε / (Real.log (1 / ε) : EReal) ≤ ((H / Real.log (1 / ε) : ℝ) : EReal) + M := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hd : 0 < Real.log (1 / ε) := log_one_div_pos_main hε.1 hε.2
    have hS_le : S ε ≤ (H : EReal) + (Real.log (1 / ε) : EReal) * M := by
      rw [hS_def ε]
      refine iSup₂_le fun μ hμ ↦ add_le_add (hH_bd μ hμ ε hε) ?_
      rw [EReal.coe_mul]
      have hle_M : ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal) ≤ M :=
        le_iSup₂ (f := fun (ν : ProbabilityMeasure X) (_ : ν ∈ invMeasureLevelSet f φ α) ↦
          ((∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal)) μ hμ
      rcases eq_or_ne M ⊥ with hM | hM
      · rw [hM] at hle_M
        exact False.elim ((not_le_of_gt (EReal.bot_lt_coe _)) hle_M)
      · exact mul_le_mul_of_nonneg_left hle_M (EReal.coe_nonneg.mpr hd.le)
    exact (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd.le) hS_le).trans
      (ereal_add_mul_div_le H hd M)
  have hlimsup_le : limsup (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤ M :=
    (limsup_le_limsup hev_ub).trans_eq hupper_lim.limsup_eq
  have hle_liminf : M ≤ liminf (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) :=
    (liminf_const (f := 𝓝[>] (0 : ℝ)) M).symm.trans_le (liminf_le_liminf hev_lb)
  have hinf_sup : liminf (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ S ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) :=
    Filter.liminf_le_limsup
  exact ⟨le_antisymm hlimsup_le (hle_liminf.trans hinf_sup),
    le_antisymm (hinf_sup.trans hlimsup_le) hle_liminf⟩

private lemma finite_coverEntropy_variational_limits
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    (htop : Dynamics.coverEntropy f Set.univ < ⊤)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty)
    (ψ : X → ℝ) :
    let M : EReal :=
      ⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)
    (hRomagnoliUpperMetricMeanDimPot f φ α ψ = M ∧
        hRomagnoliLowerMetricMeanDimPot f φ α ψ = M) ∧
      (hUpperMetricMeanDimPot f φ α ψ = M ∧
        hLowerMetricMeanDimPot f φ α ψ = M) := by
  have : Nonempty X := hK.nonempty
  have hcov_nn : 0 ≤ Dynamics.coverEntropy f Set.univ := by
    obtain ⟨μ₀, hμ₀⟩ :=
      (invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty hf hspec hφ α).mpr hK
    have : IsProbabilityMeasure (μ₀ : Measure X) := μ₀.prop
    exact (EReal.coe_ennreal_nonneg _).trans
      (Dynamics.kolmogorovSinaiEntropy_le_coverEntropy_metric hf (mem_invMeasureLevelSet.mp hμ₀).1)
  let H : ℝ := (Dynamics.coverEntropy f Set.univ).toReal
  have hcov_eq : Dynamics.coverEntropy f Set.univ = (H : EReal) :=
    (EReal.coe_toReal htop.ne ((EReal.bot_lt_coe 0).trans_le hcov_nn).ne').symm
  have hbd_part : ∀ μ ∈ invMeasureLevelSet f φ α, ∀ ε ∈ Ioo (0 : ℝ) 1,
      (Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) ≤ (H : EReal) :=
    fun μ hμ ε hε ↦ by
      have : IsProbabilityMeasure (μ : Measure X) := μ.prop
      refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (smallDiamPartitionEntropy_le_kolmogorovSinai_of_compact f (μ : Measure X) hε.1)).trans ?_
      exact (Dynamics.kolmogorovSinaiEntropy_le_coverEntropy_metric hf
        (mem_invMeasureLevelSet.mp hμ).1).trans_eq hcov_eq
  have hbd_rom : ∀ μ ∈ invMeasureLevelSet f φ α, ∀ ε ∈ Ioo (0 : ℝ) 1,
      (romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) ≤ (H : EReal) :=
    fun μ hμ ε hε ↦ by
      have : IsProbabilityMeasure (μ : Measure X) := μ.prop
      have hrom_part := romagnoliSmallDiamEntropy_five_mul_le_smallDiamPartitionEntropy f
        (μ : Measure X) (mem_invMeasureLevelSet.mp hμ).1 (ε := ε / 5)
        (div_pos hε.1 (by norm_num : (0 : ℝ) < 5))
      rw [show 5 * (ε / 5) = ε by ring] at hrom_part
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hrom_part.trans
        (smallDiamPartitionEntropy_le_kolmogorovSinai_of_compact f (μ : Measure X)
          (div_pos hε.1 (by norm_num : (0 : ℝ) < 5))))).trans
        ((Dynamics.kolmogorovSinaiEntropy_le_coverEntropy_metric hf
          (mem_invMeasureLevelSet.mp hμ).1).trans_eq hcov_eq)
  have hrom := limsup_liminf_scalePot_eq_sup_integral_of_bounded f φ α ψ
    (romagnoliSmallDiamEntropy f) (fun ε ↦ hRomagnoliScalePot f φ α ε ψ)
    (fun ε ↦ hRomagnoliScalePot_def f φ α ε ψ) H hbd_rom
  have hpart := limsup_liminf_scalePot_eq_sup_integral_of_bounded f φ α ψ
    (Dynamics.smallDiamPartitionEntropy f) (fun ε ↦ hScalePot f φ α ε ψ)
    (fun ε ↦ hScalePot_def f φ α ε ψ) H hbd_part
  rw [← hRomagnoliUpperMetricMeanDimPot_def, ← hRomagnoliLowerMetricMeanDimPot_def] at hrom
  rw [← hUpperMetricMeanDimPot_def, ← hLowerMetricMeanDimPot_def] at hpart
  exact ⟨hrom, hpart⟩

/-- **Finite topological entropy collapse (upper)**: if `f : X → X` is continuous with
`Dynamics.HasSpecification f` and finite topological entropy `Dynamics.coverEntropy f Set.univ < ⊤`
on a compact Borel metric space, and `(birkhoffLevelSet f φ α).Nonempty`, then all five upper
multifractal metric mean dimensions with potential collapse to
`⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)`. -/
theorem mainTheorem_finite_coverEntropy_upper
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    (htop : Dynamics.coverEntropy f Set.univ < ⊤)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    let M : EReal :=
      ⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)
    bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = M ∧
      packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = M ∧
      lambdaUpperMetricMeanDimPot f φ α ψ = M ∧
      hRomagnoliUpperMetricMeanDimPot f φ α ψ = M ∧
      hUpperMetricMeanDimPot f φ α ψ = M := by
  obtain ⟨⟨hrom, _⟩, ⟨hpart, _⟩⟩ := finite_coverEntropy_variational_limits hf hspec htop hφ hK ψ
  obtain ⟨h12, h23, h34⟩ := mainTheorem_continuous_upper hf hspec hφ α hψ
  exact ⟨h12.trans (h23.trans (h34.trans hrom)), h23.trans (h34.trans hrom),
    h34.trans hrom, hrom, hpart⟩

/-- **Finite topological entropy collapse (lower)**: if `f : X → X` is continuous with
`Dynamics.HasSpecification f` and finite topological entropy `Dynamics.coverEntropy f Set.univ < ⊤`
on a compact Borel metric space, and `(birkhoffLevelSet f φ α).Nonempty`, then all five lower
multifractal metric mean dimensions with potential collapse to
`⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)`. -/
theorem mainTheorem_finite_coverEntropy_lower
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    (htop : Dynamics.coverEntropy f Set.univ < ⊤)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    let M : EReal :=
      ⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)
    bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = M ∧
      packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ = M ∧
      lambdaLowerMetricMeanDimPot f φ α ψ = M ∧
      hRomagnoliLowerMetricMeanDimPot f φ α ψ = M ∧
      hLowerMetricMeanDimPot f φ α ψ = M := by
  obtain ⟨⟨_, hrom⟩, ⟨_, hpart⟩⟩ := finite_coverEntropy_variational_limits hf hspec htop hφ hK ψ
  obtain ⟨h12, h23, h34⟩ := mainTheorem_continuous_lower hf hspec hφ α hψ
  exact ⟨h12.trans (h23.trans (h34.trans hrom)), h23.trans (h34.trans hrom),
    h34.trans hrom, hrom, hpart⟩

end FiniteCoverEntropy

/-! ## Section 4: Joint Non-Vacuity & Exact Evaluation on `UnitCubeShiftSpace` -/

section NonVacuity

/-- Joint verification of all Theorem 1.1 hypotheses on the infinite-entropy Hilbert-cube shift
`UnitCubeShiftSpace` with proper nonempty Birkhoff level set `K_{1/2}` for `φ(x) = x_0`. -/
theorem unitCubeShift_mainTheorem_hypotheses (a c : ℝ) :
    Continuous (unitCubeShift : UnitCubeShiftSpace → UnitCubeShiftSpace) ∧
      Function.Bijective (unitCubeShift : UnitCubeShiftSpace → UnitCubeShiftSpace) ∧
      Dynamics.HasSpecification (unitCubeShift : UnitCubeShiftSpace → UnitCubeShiftSpace) ∧
      Continuous unitCubeCoord0 ∧
      Continuous (unitCubeLinearPot a c) ∧
      (birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2)).Nonempty ∧
      birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2) ≠ Set.univ ∧
      Dynamics.upperMetricMeanDim ⇑unitCubeShift Set.univ = 1 :=
  ⟨continuous_unitCubeShift, bijective_unitCubeShift, hasSpecification_unitCubeShift,
    continuous_unitCubeCoord0, continuous_unitCubeLinearPot a c,
    nonempty_birkhoffLevelSet_unitCubeCoord0_half,
    birkhoffLevelSet_unitCubeCoord0_half_ne_univ, upperMetricMeanDim_unitCubeShift⟩

/-- Exact evaluation of all five upper multifractal metric mean dimensions with potential on
`UnitCubeShiftSpace` for `φ(x) = x_0`, `α = 1 / 2`, and `ψ(x) = a * x_0 + c`. -/
theorem mainTheorem_unitCubeShift_upper (a c : ℝ) :
    let K := birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2)
    let ψ := unitCubeLinearPot a c
    let v : EReal := ((1 + a / 2 + c : ℝ) : EReal)
    bowenUpperMetricMeanDimPot ⇑unitCubeShift K ψ = v ∧
      packingUpperMetricMeanDimPot ⇑unitCubeShift K ψ = v ∧
      lambdaUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v ∧
      hRomagnoliUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v ∧
      hUpperMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v := by
  obtain ⟨h12, h23, h34, h45⟩ := mainTheorem_homeomorph_upper unitCubeShift
    hasSpecification_unitCubeShift continuous_unitCubeCoord0 (1 / 2)
    (continuous_unitCubeLinearPot a c)
  have h5 := hUpperMetricMeanDimPot_unitCubeLinearPot_eq a c
  have h4 := hRomagnoliUpperMetricMeanDimPot_unitCubeLinearPot_eq a c
  exact ⟨h12.trans (h23.trans (h34.trans h4)), h23.trans (h34.trans h4), h34.trans h4, h4, h5⟩

/-- Exact evaluation of all five lower multifractal metric mean dimensions with potential on
`UnitCubeShiftSpace` for `φ(x) = x_0`, `α = 1 / 2`, and `ψ(x) = a * x_0 + c`. -/
theorem mainTheorem_unitCubeShift_lower (a c : ℝ) :
    let K := birkhoffLevelSet ⇑unitCubeShift unitCubeCoord0 (1 / 2)
    let ψ := unitCubeLinearPot a c
    let v : EReal := ((1 + a / 2 + c : ℝ) : EReal)
    bowenLowerMetricMeanDimPot ⇑unitCubeShift K ψ = v ∧
      packingLowerMetricMeanDimPot ⇑unitCubeShift K ψ = v ∧
      lambdaLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v ∧
      hRomagnoliLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v ∧
      hLowerMetricMeanDimPot ⇑unitCubeShift unitCubeCoord0 (1 / 2) ψ = v := by
  obtain ⟨h12, h23, h34, h45⟩ := mainTheorem_homeomorph_lower unitCubeShift
    hasSpecification_unitCubeShift continuous_unitCubeCoord0 (1 / 2)
    (continuous_unitCubeLinearPot a c)
  have h5 := hLowerMetricMeanDimPot_unitCubeLinearPot_eq a c
  have h4 := hRomagnoliLowerMetricMeanDimPot_unitCubeLinearPot_eq a c
  exact ⟨h12.trans (h23.trans (h34.trans h4)), h23.trans (h34.trans h4), h34.trans h4, h4, h5⟩

end NonVacuity

end Papers.arxiv_2407_15027
