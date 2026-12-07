module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kim, Piotr Kokoszka, "Extremal
   correlation coefficient for functional data", arXiv:2405.17318,
   https://arxiv.org/abs/2405.17318. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17318.TailSecondMoments
public import PaperLib.Probability.BanachRegularVariation.PolarRepresentation
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Bivariate Regular Variation, Polar Representation, and Quadratic $M_0$-Limits

Formalizes Section 2, Section 3, Lemma `l:mu-conti`, and Lemma `l:cont_m0` of `arXiv:2405.17318`
(under standard Lean axioms):

1. Outer annulus sets `annulusSet` ($\mathcal{A}_r$) and `openAnnulusSet`, product max-norm
   `norm_prod_eq_max` (`‖(x, y)‖ = max ‖x‖ ‖y‖`), homogeneity scaling (`eq:mu-s`), continuity sets
   (`l:mu-conti`), unit-ball normalization (`eq:mu1`), polar characterizations (`d:RVinL2`,
   `l:pol-L2` via `polarRV_iff_banach` and `polarRV_iff_banach_normalized`, `d:RVinL2L2`,
   `l:BiRV` via `polarRV_iff_bivariate` and `polarRV_iff_bivariate_normalized`, `eq:Gg`), and
   marginal regular variation.
2. Continuous-index and tail-equivalent $M_0$-convergence bridge for `scaledTailMeasure`, including
   specialization to the empirical tail quantile `tailQuantile (P.map ‖Z‖) (n / k)`.
3. Second-moment integrability of homogeneous exponent measures for `α > 2`, general quadratic
   $M_0$-limit convergence, and Lemma `l:cont_m0` for `⟪x, y⟫_ℝ`, `‖x‖ ^ 2`, and `‖y‖ ^ 2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Topology

namespace Papers.arxiv_2405_17318

/-! ### 1. Annulus sets, scaling, Lemma `l:mu-conti`, polar and bivariate RV, marginals -/

section AnnulusAndBivariateRV

/-- Closed outer annulus set $\mathcal{A}_r = \{x \in E : \|x\| \ge r\}$ (`eq:A`). -/
def annulusSet (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Set E := {x : E | r ≤ ‖x‖}

/-- Definitional unfolding of `annulusSet`. -/
theorem annulusSet_def (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    annulusSet E r = {x : E | r ≤ ‖x‖} := by rfl

/-- Membership characterization for `annulusSet`. -/
@[simp, grind =]
theorem mem_annulusSet {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    x ∈ annulusSet E r ↔ r ≤ ‖x‖ := by rfl

/-- `annulusSet E r` is closed in `E`. -/
theorem closed_annulusSet (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    IsClosed (annulusSet E r) :=
  isClosed_le continuous_const continuous_norm

/-- `annulusSet E r` is measurable when opens are measurable. -/
theorem measurableSet_annulusSet (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) : MeasurableSet (annulusSet E r) :=
  (closed_annulusSet E r).measurableSet

/-- Open outer annulus set $\{x \in E : \|x\| > r\}$. -/
def openAnnulusSet (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Set E := {x : E | r < ‖x‖}

/-- Definitional unfolding of `openAnnulusSet`. -/
theorem openAnnulusSet_def (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    openAnnulusSet E r = {x : E | r < ‖x‖} := by rfl

/-- Membership characterization for `openAnnulusSet`. -/
@[simp, grind =]
theorem mem_openAnnulusSet {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    x ∈ openAnnulusSet E r ↔ r < ‖x‖ := by rfl

/-- `openAnnulusSet E r` is open in `E`. -/
theorem open_openAnnulusSet (E : Type*) [NormedAddCommGroup E] (r : ℝ) :
    IsOpen (openAnnulusSet E r) :=
  isOpen_lt continuous_const continuous_norm

/-- `openAnnulusSet E r` is measurable when opens are measurable. -/
theorem measurableSet_openAnnulusSet (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) : MeasurableSet (openAnnulusSet E r) :=
  (open_openAnnulusSet E r).measurableSet

/-- Product max-norm identity `‖(x, y)‖ = max ‖x‖ ‖y‖` on `E₁ × E₂`. -/
theorem norm_prod_eq_max {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x : E₁) (y : E₂) : ‖(x, y)‖ = max ‖x‖ ‖y‖ :=
  Prod.norm_mk x y

/-- Homogeneous scaling identity `μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A` (`eq:mu-s`). -/
theorem exponentMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α : ℝ} (hμ : IsHomogeneousAwayFromZero μ α)
    {t : ℝ} (ht : 0 < t) {A : Set E} (hA : MeasurableSet A) (h0 : (0 : E) ∉ A) :
    μ (t • A) = ENNReal.ofReal (t ^ (-α)) * μ A :=
  hμ.measure_smul_set ht hA h0

/-- **Lemma `l:mu-conti` (`ecc.tex:912-914`)**: for `r > 0`, `annulusSet E r` and
`openAnnulusSet E r` are `μ`-continuity sets and have equal `μ`-measure. -/
theorem lemma_mu_conti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {α : ℝ} (hfin : IsFiniteAwayFromZero μ)
    (hμ : IsHomogeneousAwayFromZero μ α) {r : ℝ} (hr : 0 < r) :
    μ (frontier (annulusSet E r)) = 0 ∧ μ (frontier (openAnnulusSet E r)) = 0 ∧
      μ (annulusSet E r) = μ (openAnnulusSet E r) :=
  ⟨hμ.measure_frontier_ge_eq_zero hfin hr, hμ.measure_frontier_gt_eq_zero hfin hr,
    hμ.measure_ge_eq_measure_gt hfin r⟩

/-- Unit-ball normalization equivalence `μ (annulusSet E 1) = 1 ↔ μ (openAnnulusSet E 1) = 1`
(`eq:mu1`). -/
theorem unitBallNorm_eq_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {α : ℝ}
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) :
    μ (annulusSet E 1) = 1 ↔ μ (openAnnulusSet E 1) = 1 := by
  rw [(lemma_mu_conti hfin hμ one_pos).2.2]

/-- Under unit-ball normalization `μ {p | 1 < ‖p‖} = 1`, `μ (annulusSet E 1) = 1` and
`(n : ℝ) * P.real {ω | b n < ‖Z ω‖} → 1` (`eq:mu1`). -/
theorem unitBallNorm_eq_one {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure Ω}
    {Z : Ω → E} {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z α b μ) (hμ1 : μ {x : E | 1 < ‖x‖} = 1) :
    μ (annulusSet E 1) = 1 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | b n < ‖Z ω‖}) atTop (𝓝 1) := by
  refine ⟨(unitBallNorm_eq_one_iff hAlong.isFiniteAwayFromZero_limit
    hAlong.isHomogeneousAwayFromZero_limit).mpr hμ1, ?_⟩
  have hlim := hAlong.tendsto_mul_measureReal_norm_gt one_pos
  have hμ1_real : μ.real {x : E | 1 < ‖x‖} = 1 := by
    rw [Measure.real, hμ1, ENNReal.toReal_one]
  simpa only [mul_one, Real.one_rpow, hμ1_real] using hlim

/-- **Lemma `l:pol-L2` (`ecc.tex:294-319`)**: polar characterization of regular variation on a
separable Borel normed space `E`. -/
theorem polarRV_iff_banach {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α : ℝ} :
    IsRegularlyVarying P X α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1)) (c : ℝ),
        0 < c ∧ Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
              (𝓝 (Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure)) :=
  IsRegularlyVarying.polar_iff

/-- Unit-ball normalized polar characterization of regular variation on a separable Borel normed
space `E`. -/
theorem polarRV_iff_banach_normalized {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {α : ℝ} :
    IsRegularlyVarying P X α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E) 1)),
        Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P X n (b n * z)) atTop
              (𝓝 (Real.toNNReal (z ^ (-α)) • Γ.toFiniteMeasure)) :=
  IsRegularlyVarying.polar_iff_normalized

/-- **Lemma `l:BiRV` (`ecc.tex:356-394`)**: bivariate polar characterization of joint regular
variation on `E₁ × E₂` equipped with the max-norm `‖(x, y)‖ = max ‖x‖ ‖y‖`. -/
theorem polarRV_iff_bivariate {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [SecondCountableTopology E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} :
    IsRegularlyVarying P (fun ω ↦ (X ω, Y ω)) α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E₁ × E₂) 1)) (c : ℝ),
        0 < c ∧ Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P (fun ω ↦ (X ω, Y ω)) n (b n * z)) atTop
              (𝓝 (Real.toNNReal (c * z ^ (-α)) • Γ.toFiniteMeasure)) :=
  IsRegularlyVarying.polar_iff

/-- Unit-ball normalized bivariate polar characterization of joint regular variation on `E₁ × E₂`.
-/
theorem polarRV_iff_bivariate_normalized {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [SecondCountableTopology E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} :
    IsRegularlyVarying P (fun ω ↦ (X ω, Y ω)) α ↔
      0 < α ∧ ∃ (b : ℕ → ℝ) (Γ : ProbabilityMeasure (Metric.sphere (0 : E₁ × E₂) 1)),
        Tendsto b atTop atTop ∧
          ∀ z : ℝ, 0 < z →
            Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P (fun ω ↦ (X ω, Y ω)) n (b n * z)) atTop
              (𝓝 (Real.toNNReal (z ^ (-α)) • Γ.toFiniteMeasure)) :=
  IsRegularlyVarying.polar_iff_normalized

/-- Joint angular measure representation `eq:Gg` (`ecc.tex:397-399`) under unit-ball
normalization `μ {p | 1 < ‖p‖} = 1`. -/
theorem bivariate_angularMeasure_eq {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : E₁ × E₂ | 1 < ‖p‖} = 1) {S : Set (Metric.sphere (0 : E₁ × E₂) 1)}
    (hS : MeasurableSet S) :
    (hAlong.angularProbabilityMeasure : Measure (Metric.sphere (0 : E₁ × E₂) 1)) S =
      μ {p : E₁ × E₂ | 1 < ‖p‖ ∧ ‖p‖⁻¹ • p ∈ (Subtype.val '' S)} := by
  rw [IsRegularlyVaryingAlong.toMeasure_angularProbabilityMeasure, angularMeasure_apply _ hS,
    hμ1, inv_one, one_mul]

/-- Normalized polar convergence (`c = 1`) and `eq:Gg` formula for a unit-ball normalized joint
regularly varying pair `(X, Y)`. -/
theorem bivariate_polar_normalized_of_along {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ} {b : ℕ → ℝ}
    {μ : Measure (E₁ × E₂)} (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : E₁ × E₂ | 1 < ‖p‖} = 1) :
    (∀ z : ℝ, 0 < z →
      Tendsto (fun n : ℕ ↦ polarTailFiniteMeasure P (fun ω ↦ (X ω, Y ω)) n (b n * z)) atTop
        (𝓝 (Real.toNNReal (z ^ (-α)) • hAlong.angularProbabilityMeasure.toFiniteMeasure))) ∧
      (∀ S : Set (Metric.sphere (0 : E₁ × E₂) 1), MeasurableSet S →
        (hAlong.angularProbabilityMeasure : Measure (Metric.sphere (0 : E₁ × E₂) 1)) S =
          μ {p : E₁ × E₂ | 1 < ‖p‖ ∧ ‖p‖⁻¹ • p ∈ (Subtype.val '' S)}) := by
  have hμ1_real : μ.real {p : E₁ × E₂ | 1 < ‖p‖} = 1 := by
    rw [Measure.real, hμ1, ENNReal.toReal_one]
  refine ⟨fun z hz ↦ ?_, fun _ hS ↦ bivariate_angularMeasure_eq hAlong hμ1 hS⟩
  simpa only [hμ1_real, one_mul] using hAlong.tendsto_polarTailFiniteMeasure hz

/-- Punctured first-coordinate marginal exponent measure `μ_X := (μ.map Prod.fst).restrict {0}ᶜ`
(`ecc.tex:419-421`). -/
def marginalFstMeasure {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [MeasurableSpace E₂] (μ : Measure (E₁ × E₂)) : Measure E₁ :=
  (μ.map Prod.fst).restrict ({0}ᶜ)

/-- Definitional unfolding of `marginalFstMeasure`. -/
theorem marginalFstMeasure_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [MeasurableSpace E₂] (μ : Measure (E₁ × E₂)) :
    marginalFstMeasure μ = (μ.map Prod.fst).restrict ({0}ᶜ) := by rfl

/-- Punctured second-coordinate marginal exponent measure `μ_Y := (μ.map Prod.snd).restrict {0}ᶜ`
(`ecc.tex:419-421`). -/
def marginalSndMeasure {E₁ E₂ : Type*} [MeasurableSpace E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₂] (μ : Measure (E₁ × E₂)) : Measure E₂ :=
  (μ.map Prod.snd).restrict ({0}ᶜ)

/-- Definitional unfolding of `marginalSndMeasure`. -/
theorem marginalSndMeasure_def {E₁ E₂ : Type*} [MeasurableSpace E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₂] (μ : Measure (E₁ × E₂)) :
    marginalSndMeasure μ = (μ.map Prod.snd).restrict ({0}ᶜ) := by rfl

/-- Non-degenerate first coordinate of a jointly regularly varying pair is regularly varying of the
same index `α` along `(b, marginalFstMeasure μ)`. -/
theorem marginal_fst_isRegularlyVarying {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [OpensMeasurableSpace E₁]
    [MeasurableConstSMul ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ}
    {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : marginalFstMeasure μ ≠ 0) :
    IsRegularlyVaryingAlong P X α b (marginalFstMeasure μ) ∧ IsRegularlyVarying P X α :=
  ⟨hAlong.fst hX hY h_ne, hAlong.fst_isRegularlyVarying hX hY h_ne⟩

/-- Non-degenerate second coordinate of a jointly regularly varying pair is regularly varying of the
same index `α` along `(b, marginalSndMeasure μ)`. -/
theorem marginal_snd_isRegularlyVarying {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [MeasurableConstSMul ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    [MeasurableConstSMul ℝ E₂] {P : Measure Ω} {X : Ω → E₁} {Y : Ω → E₂} {α : ℝ}
    {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (h_ne : marginalSndMeasure μ ≠ 0) :
    IsRegularlyVaryingAlong P Y α b (marginalSndMeasure μ) ∧ IsRegularlyVarying P Y α :=
  ⟨hAlong.snd hX hY h_ne, hAlong.snd_isRegularlyVarying hX hY h_ne⟩

end AnnulusAndBivariateRV

/-! ### 2. Continuous-index and tail-equivalent $M_0$-convergence bridge -/

section TailEquivM0Bridge

/-- **Tail-equivalent scale ratio limit**: if `S` is antitone and regularly varying of index `-α`
with `α > 0`, `c₂ → +∞`, and `S (c₁ m) / S (c₂ m) → 1`, then `c₁ m / c₂ m → 1`. -/
theorem tendsto_scale_ratio_one_of_equiv {S : ℝ → ℝ} (hS_anti : Antitone S)
    {α : ℝ} (hα : 0 < α) (hRV : Asymptotics.IsRegularlyVarying S (-α))
    {c₁ c₂ : ℕ → ℝ} (hc₂ : Tendsto c₂ atTop atTop)
    (h_ratio : Tendsto (fun m ↦ S (c₁ m) / S (c₂ m)) atTop (𝓝 1)) :
    Tendsto (fun m ↦ c₁ m / c₂ m) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_le_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have h1p_lt : (1 + δ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hα)
  have h1m_gt : 1 < (1 - δ) ^ (-α) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith) (neg_lt_zero.mpr hα)
  have h_top := (hRV.tendsto_div (by linarith : 0 < 1 + δ)).comp hc₂
  have h_bot := (hRV.tendsto_div (by linarith : 0 < 1 - δ)).comp hc₂
  let m₁ : ℝ := ((1 + δ) ^ (-α) + 1) / 2
  let m₂ : ℝ := (1 + (1 - δ) ^ (-α)) / 2
  have hm₁_gt : (1 + δ) ^ (-α) < m₁ := by dsimp only [m₁]; linarith
  have hm₁_lt : m₁ < 1 := by dsimp only [m₁]; linarith
  have hm₂_gt : 1 < m₂ := by dsimp only [m₂]; linarith
  have hm₂_lt : m₂ < (1 - δ) ^ (-α) := by dsimp only [m₂]; linarith
  filter_upwards [hc₂.eventually (eventually_gt_atTop (0 : ℝ)), hc₂.eventually hRV.1,
    h_top.eventually (Iio_mem_nhds hm₁_gt), h_bot.eventually (Ioi_mem_nhds hm₂_lt),
    h_ratio.eventually (Ioo_mem_nhds hm₁_lt hm₂_gt)]
    with m hc₂_pos hS_pos h_upper h_lower ⟨hr_lo, hr_hi⟩
  have hS_lt1 : S ((1 + δ) * c₂ m) < S (c₁ m) := by
    have hdiv : S ((1 + δ) * c₂ m) / S (c₂ m) < S (c₁ m) / S (c₂ m) :=
      (show S ((1 + δ) * c₂ m) / S (c₂ m) < m₁ from h_upper).trans hr_lo
    exact (div_lt_div_iff_of_pos_right hS_pos).mp hdiv
  have hS_lt2 : S (c₁ m) < S ((1 - δ) * c₂ m) := by
    have hdiv : S (c₁ m) / S (c₂ m) < S ((1 - δ) * c₂ m) / S (c₂ m) :=
      hr_hi.trans (show m₂ < S ((1 - δ) * c₂ m) / S (c₂ m) from h_lower)
    exact (div_lt_div_iff_of_pos_right hS_pos).mp hdiv
  have hc_lt1 : c₁ m < (1 + δ) * c₂ m := by
    by_contra hle; exact not_lt_of_ge (hS_anti (not_lt.mp hle)) hS_lt1
  have hc_lt2 : (1 - δ) * c₂ m < c₁ m := by
    by_contra hle; exact not_lt_of_ge (hS_anti (not_lt.mp hle)) hS_lt2
  have hr1 : c₁ m / c₂ m < 1 + δ := (div_lt_iff₀ hc₂_pos).mpr hc_lt1
  have hr2 : 1 - δ < c₁ m / c₂ m := (lt_div_iff₀ hc₂_pos).mpr hc_lt2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_floor_atTop {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun m ↦ Nat.floor (u m)) atTop atTop := by
  rw [tendsto_atTop]; intro N
  filter_upwards [hu.eventually (eventually_ge_atTop (N : ℝ))] with m hm
  exact Nat.le_floor hm

private lemma tendsto_div_floor_one {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun m ↦ u m / (Nat.floor (u m) : ℝ)) atTop (𝓝 1) := by
  have hfl := tendsto_floor_atTop hu
  have hinv : Tendsto (fun m ↦ (Nat.floor (u m) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hinv) ?_ ?_
  · filter_upwards [hu.eventually (eventually_ge_atTop (1 : ℝ))] with m hm
    have hfl_pos : (0 : ℝ) < Nat.floor (u m) := by exact_mod_cast Nat.floor_pos.mpr hm
    exact (one_le_div hfl_pos).mpr (Nat.floor_le (zero_le_one.trans hm))
  · filter_upwards [hu.eventually (eventually_ge_atTop (1 : ℝ))] with m hm
    have hfl_pos : (0 : ℝ) < Nat.floor (u m) := by exact_mod_cast Nat.floor_pos.mpr hm
    refine (div_le_iff₀ hfl_pos).mpr ?_
    have hlt : u m < (Nat.floor (u m) : ℝ) + 1 := Nat.lt_floor_add_one (u m)
    have heq : (1 + (Nat.floor (u m) : ℝ)⁻¹) * (Nat.floor (u m) : ℝ) =
        (Nat.floor (u m) : ℝ) + 1 := by field_simp [hfl_pos.ne']
    linarith

/-- **Continuous-index / tail-equivalent $M_0$-convergence bridge**: if `Z` is regularly varying
along `(b, μ)` with `μ {x | 1 < ‖x‖} = 1`, and `(u, c)` satisfies `u → +∞`, `c → +∞`, and
`u m * survivalFun (P.map ‖Z‖) (c m) → 1`, then
`scaledTailMeasure P Z (ofReal (u m)) (c m) →_{M₀} μ`. -/
theorem tendstoM0_scaledTailMeasure_of_equiv {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableConstSMul ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E} (hZ : AEMeasurable Z P) {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z α b μ) (hμ1 : μ {x : E | 1 < ‖x‖} = 1)
    {u c : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖Z ω‖) (c m)) atTop (𝓝 1)) :
    TendstoM0 (fun m ↦ scaledTailMeasure P Z (ENNReal.ofReal (u m)) (c m)) atTop μ := by
  let S : ℝ → ℝ := survivalFun (P.map fun ω ↦ ‖Z ω‖)
  let j : ℕ → ℕ := fun m ↦ Nat.floor (u m)
  have hj_top : Tendsto j atTop atTop := tendsto_floor_atTop hu
  have hu_div : Tendsto (fun m ↦ u m / (j m : ℝ)) atTop (𝓝 1) := tendsto_div_floor_one hu
  have hj_norm : Tendsto (fun m ↦ (j m : ℝ) * S (b (j m))) atTop (𝓝 1) := by
    have hunit := (unitBallNorm_eq_one hAlong hμ1).2.comp hj_top
    refine hunit.congr (fun m ↦ ?_)
    dsimp only [Function.comp_apply, S]; rw [survivalFun_map_eq hZ.norm]
  have hS_ratio : Tendsto (fun m ↦ S (c m) / S (b (j m))) atTop (𝓝 1) := by
    have hprod := (h_norm.div hj_norm one_ne_zero).mul (hu_div.inv₀ one_ne_zero)
    rw [div_one, inv_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)),
      hj_top.eventually (eventually_ge_atTop 1)] with m hum hj1
    have hj_pos : (0 : ℝ) < j m := by exact_mod_cast (zero_lt_one.trans_le hj1)
    have hSb_ne : S (b (j m)) ≠ 0 :=
      (hAlong.isRegularlyVarying.norm_survivalFun_pos hZ (b (j m))).ne'
    dsimp only [Pi.div_apply, S]
    field_simp [hum.ne', hj_pos.ne', hSb_ne]
  have hc_div : Tendsto (fun m ↦ c m / b (j m)) atTop (𝓝 1) :=
    tendsto_scale_ratio_one_of_equiv (antitone_survivalFun _) hAlong.alpha_pos
      (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ) (hAlong.tendsto_scale.comp hj_top)
      hS_ratio
  have hM0_slutsky := (hAlong.tendstoM0.comp_tendsto hj_top).smul_map_smul_of_tendsto
    hu_div (by simpa only [inv_one] using hc_div.inv₀ one_ne_zero) one_ne_zero
  have hlim_eq : ENNReal.ofReal 1 • μ.map (fun x : E ↦ (1 : ℝ) • x) = μ := by
    simp only [ENNReal.ofReal_one, one_smul, Measure.map_id']
  rw [hlim_eq] at hM0_slutsky
  refine hM0_slutsky.congr ?_
  filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ)),
    hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hj_top.eventually (eventually_ge_atTop 1),
    (hAlong.tendsto_scale.comp hj_top).eventually (eventually_gt_atTop (0 : ℝ)),
    hj_top.eventually hAlong.aemeasurable_inv_smul]
    with m hum hcm hj1 hbm hinv_meas
  have hj_pos : (0 : ℝ) < j m := by exact_mod_cast (zero_lt_one.trans_le hj1)
  have ha_ne : c m / b (j m) ≠ 0 := (div_pos hcm hbm).ne'
  have hcm_eq : c m = (c m / b (j m)) * b (j m) := (div_mul_cancel₀ (c m) hbm.ne').symm
  conv_rhs => rw [hcm_eq, scaledTailMeasure_eq_map_smul (ENNReal.ofReal (u m)) ha_ne hinv_meas]
  rw [scaledTailMeasure_def, scaledTailMeasure_def, Measure.map_smul, Measure.map_smul, smul_smul,
    ← ENNReal.ofReal_natCast (j m), ← ENNReal.ofReal_mul (div_pos hum hj_pos).le,
    div_mul_cancel₀ (u m) hj_pos.ne']
  all_goals exact (measurable_const_smul _).aemeasurable

/-- Specialization of `tendstoM0_scaledTailMeasure_of_equiv` to `u m = n m / k m` and the
empirical tail quantile `c m = tailQuantile (P.map ‖Z‖) (n m / k m)`. -/
theorem tendstoM0_scaledTailMeasure_tailQuantile {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] [MeasurableConstSMul ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E} (hZ : AEMeasurable Z P) {α : ℝ} {b : ℕ → ℝ} {μ : Measure E}
    (hAlong : IsRegularlyVaryingAlong P Z α b μ) (hμ1 : μ {x : E | 1 < ‖x‖} = 1)
    {n k : ℕ → ℕ} (hk1 : ∀ᶠ m in atTop, 1 ≤ k m) (hkn : ∀ᶠ m in atTop, k m ≤ n m)
    (hkn_zero : Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) atTop (𝓝 0)) :
    TendstoM0 (fun m ↦ scaledTailMeasure P Z (ENNReal.ofReal ((n m : ℝ) / (k m : ℝ)))
      (tailQuantile (P.map fun ω ↦ ‖Z ω‖) ((n m : ℝ) / (k m : ℝ)))) atTop μ := by
  have hnk := tendsto_div_atTop_of_tendsto_div_nhds_zero hk1 hkn hkn_zero
  obtain ⟨hc_top, hc_norm⟩ := tailQuantile_nk_spec hZ.norm
    (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ) hk1 hkn hkn_zero
  exact tendstoM0_scaledTailMeasure_of_equiv hZ hAlong hμ1 hnk hc_top hc_norm

end TailEquivM0Bridge

/-! ### 3. Second-moment integrability, quadratic $M_0$-limit, and Lemma `l:cont_m0` -/

section QuadraticM0AndContM0

/-- **Homogeneous second-moment integrability and exact norm-squared integral**: for `α > 2` and
`M > 0`, `‖x‖ ^ 2` is `μ`-integrable on `openAnnulusSet E M` and `annulusSet E M` with integral
`μ.real {x | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α)`. -/
theorem integrableOn_sq_norm_of_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {α : ℝ} (hα : 2 < α)
    (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (openAnnulusSet E M) μ ∧
      IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (annulusSet E M) μ ∧
      ∫ x in openAnnulusSet E M, ‖x‖ ^ 2 ∂μ =
        μ.real {x : E | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α) ∧
      ∫ x in annulusSet E M, ‖x‖ ^ 2 ∂μ =
        μ.real {x : E | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α) := by
  let ν := μ.restrict (openAnnulusSet E M)
  have hmeas_open : MeasurableSet (openAnnulusSet E M) := measurableSet_openAnnulusSet E M
  have hc1_ne : μ {x : E | 1 < ‖x‖} ≠ ∞ := hfin.measure_gt_one_lt_top.ne
  have hα2 : 0 < α - 2 := by linarith
  have h_layer : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂ν =
      ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ν {a : E | t < ‖a‖} * ENNReal.ofReal t := by
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul ν
      (ae_of_all ν fun _ ↦ norm_nonneg _) continuous_norm.measurable.aemeasurable two_pos
    simpa only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hlc
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) M) (Set.Ioi M) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
  have hsplit : ∫⁻ t in Set.Ioi (0 : ℝ), ν {a : E | t < ‖a‖} * ENNReal.ofReal t =
      (∫⁻ t in Set.Ioc (0 : ℝ) M, ν {a : E | t < ‖a‖} * ENNReal.ofReal t) +
      (∫⁻ t in Set.Ioi M, ν {a : E | t < ‖a‖} * ENNReal.ofReal t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM.le, lintegral_union measurableSet_Ioi hdisj]
  have h_part1 : ∫⁻ t in Set.Ioc (0 : ℝ) M, ν {a : E | t < ‖a‖} * ENNReal.ofReal t =
      μ {x : E | 1 < ‖x‖} * ENNReal.ofReal (M ^ (2 - α) / 2) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ ν {a : E | t < ‖a‖} * ENNReal.ofReal t)
        (fun t : ℝ ↦ μ (openAnnulusSet E M) * ENNReal.ofReal t) (Set.Ioc (0 : ℝ) M) := by
      intro t ht
      have hset : {a : E | t < ‖a‖} ∩ openAnnulusSet E M = openAnnulusSet E M := by
        ext a; exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨ht.2.trans_lt ((mem_openAnnulusSet M a).mp ha), ha⟩⟩
      dsimp only [ν]
      rw [Measure.restrict_apply (isOpen_lt continuous_const continuous_norm).measurableSet, hset]
    have hint_id : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioc (0 : ℝ) M) :=
      (continuousOn_id.integrableOn_Icc (a := (0 : ℝ)) (b := M)).mono_set
        Set.Ioc_subset_Icc_self
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
      lintegral_const_mul _ ENNReal.measurable_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_id
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ht.1.le),
      ← intervalIntegral.integral_of_le hM.le, integral_id, zero_pow two_ne_zero, sub_zero,
      openAnnulusSet_def, hμ.measure_gt_eq_rpow_mul hM, mul_comm (ENNReal.ofReal (M ^ (-α))) _,
      mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
      show M ^ (-α) * (M ^ 2 / 2) = M ^ (2 - α) / 2 by
        rw [← Real.rpow_two M, mul_div_assoc', ← Real.rpow_add hM]; ring_nf]
  have h_part2 : ∫⁻ t in Set.Ioi M, ν {a : E | t < ‖a‖} * ENNReal.ofReal t =
      μ {x : E | 1 < ‖x‖} * ENNReal.ofReal (M ^ (2 - α) / (α - 2)) := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ ν {a : E | t < ‖a‖} * ENNReal.ofReal t)
        (fun t : ℝ ↦ μ {x : E | 1 < ‖x‖} * ENNReal.ofReal (t ^ (1 - α))) (Set.Ioi M) := by
      intro t (ht : M < t)
      have ht_pos : 0 < t := hM.trans ht
      have hset : {a : E | t < ‖a‖} ∩ openAnnulusSet E M = {a : E | t < ‖a‖} := by
        ext a; exact ⟨fun ha ↦ ha.1, fun ha ↦ ⟨ha, (mem_openAnnulusSet M a).mpr (ht.trans ha)⟩⟩
      dsimp only [ν]
      rw [Measure.restrict_apply (isOpen_lt continuous_const continuous_norm).measurableSet, hset,
        hμ.measure_gt_eq_rpow_mul ht_pos, mul_comm (ENNReal.ofReal (t ^ (-α))) _, mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
        show t ^ (-α) * t = t ^ (1 - α) by rw [← Real.rpow_add_one ht_pos.ne']; ring_nf]
    have hint_rpow := integrableOn_Ioi_rpow_of_lt (a := 1 - α) (by linarith) hM
    have hval_rpow := integral_Ioi_rpow_of_lt (a := 1 - α) (by linarith) hM
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_const_mul _ ((measurable_id'.pow_const (1 - α)).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          Real.rpow_nonneg (hM.trans ht).le _),
      hval_rpow, show 1 - α + 1 = -(α - 2) by ring, neg_div_neg_eq, show -(α - 2) = 2 - α by ring]
  have h_lint : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂ν =
      μ {x : E | 1 < ‖x‖} * ENNReal.ofReal ((α / (α - 2)) * M ^ (2 - α)) := by
    rw [h_layer, hsplit, h_part1, h_part2, ← mul_add, mul_left_comm, ← ENNReal.ofReal_add
      (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; field_simp [hα2.ne']; ring
  have hint_open : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (openAnnulusSet E M) μ := by
    refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x : E ↦ ‖‖x‖ ^ 2‖ₑ) = fun x : E ↦ ENNReal.ofReal (‖x‖ ^ 2) := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    change ∫⁻ x : E, ‖‖x‖ ^ 2‖ₑ ∂ν < ⊤
    rw [heq, h_lint]
    exact ENNReal.mul_lt_top hc1_ne.lt_top ENNReal.ofReal_lt_top
  have hval_open : ∫ x in openAnnulusSet E M, ‖x‖ ^ 2 ∂μ =
      μ.real {x : E | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_open (ae_of_all _ fun _ ↦ sq_nonneg _)
    change ENNReal.ofReal (∫ x in openAnnulusSet E M, ‖x‖ ^ 2 ∂μ) =
      ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2) ∂ν at h1
    rw [h_lint, ← ENNReal.ofReal_toReal hc1_ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hmeas_open fun _ _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (by positivity))] at h2
    simpa only [Measure.real, mul_assoc] using h2
  have h_ae_set : (annulusSet E M : Set E) =ᵐ[μ] openAnnulusSet E M := by
    have hsph : μ (Metric.sphere (0 : E) M) = 0 := hμ.sphere_measure_eq_zero hfin hM
    refine ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ ?_) hsph,
      measure_mono_null (fun x hx ↦ False.elim ((mem_annulusSet M x).not.mp hx.2
        ((mem_openAnnulusSet M x).mp hx.1).le)) measure_empty⟩
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (not_lt.mp ((mem_openAnnulusSet M x).not.mp hx.2))
      ((mem_annulusSet M x).mp hx.1)
  have hrest_eq : μ.restrict (annulusSet E M) = μ.restrict (openAnnulusSet E M) :=
    Measure.restrict_congr_set h_ae_set
  refine ⟨hint_open, ?_, hval_open, ?_⟩
  · rwa [IntegrableOn, hrest_eq]
  · rwa [hrest_eq]

/-- Integrability and quadratic tail bound for any measurable function dominated by `C * ‖x‖ ^ 2`
against a homogeneous measure with `α > 2`. -/
theorem integrableOn_of_abs_le_sq_norm_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {α : ℝ}
    (hα : 2 < α) (hfin : IsFiniteAwayFromZero μ) (hμ : IsHomogeneousAwayFromZero μ α) {M : ℝ}
    (hM : 0 < M) {Φ : E → ℝ} (hΦ_meas : AEStronglyMeasurable Φ μ) {C : ℝ}
    (hΦ_bd : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    IntegrableOn Φ (openAnnulusSet E M) μ ∧ IntegrableOn Φ (annulusSet E M) μ ∧
      ∫ x in openAnnulusSet E M, |Φ x| ∂μ ≤
        C * (μ.real {x : E | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α)) := by
  obtain ⟨hint_open, hint_closed, hval_open, _⟩ :=
    integrableOn_sq_norm_of_homogeneous hα hfin hμ hM
  have hdom_open : IntegrableOn Φ (openAnnulusSet E M) μ :=
    (hint_open.const_mul C).mono' hΦ_meas.restrict (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hΦ_bd x)
  have hdom_closed : IntegrableOn Φ (annulusSet E M) μ :=
    (hint_closed.const_mul C).mono' hΦ_meas.restrict (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hΦ_bd x)
  refine ⟨hdom_open, hdom_closed, ?_⟩
  calc ∫ x in openAnnulusSet E M, |Φ x| ∂μ
      ≤ ∫ x in openAnnulusSet E M, C * ‖x‖ ^ 2 ∂μ :=
        setIntegral_mono_on hdom_open.norm (hint_open.const_mul C)
          (measurableSet_openAnnulusSet E M) fun x _ ↦ hΦ_bd x
    _ = C * (μ.real {x : E | 1 < ‖x‖} * (α / (α - 2)) * M ^ (2 - α)) := by
        rw [integral_const_mul, hval_open]

private lemma integral_scaledTailMeasure_norm_gt_of_pos {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c M : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hM : 0 < M) {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x) :
    ∫ x in openAnnulusSet E M, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | M * c < ‖Z ω‖}.indicator (fun ω ↦ Φ (Z ω) / c ^ 2) ω ∂P := by
  have hsub : openAnnulusSet E M ∩ ({0} : Set E)ᶜ = openAnnulusSet E M := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hx0 ↦ ?_⟩⟩
    have hx' : M < ‖x‖ := (mem_openAnnulusSet M x).mp hx
    rw [hx0, norm_zero] at hx'; exact hM.not_ge hx'.le
  rw [scaledTailMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_openAnnulusSet E M), hsub, integral_smul_measure,
    ENNReal.toReal_ofReal hu.le, smul_eq_mul,
    ← integral_indicator (measurableSet_openAnnulusSet E M),
    integral_map (show AEMeasurable (fun ω ↦ c⁻¹ • Z ω) P from hZ.const_smul c⁻¹)
      (hΦ_meas.indicator (measurableSet_openAnnulusSet E M)).aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  have hmem : c⁻¹ • Z ω ∈ openAnnulusSet E M ↔ M * c < ‖Z ω‖ := by
    rw [mem_openAnnulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, lt_div_iff₀ hc]
  dsimp only
  by_cases h : M * c < ‖Z ω‖
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h,
      hΦ_hom c⁻¹ (inv_pos.mpr hc) (Z ω), inv_pow, div_eq_inv_mul]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

private lemma integral_scaledTailMeasure_norm_ge_of_pos {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c M : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hM : 0 < M) {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x) :
    ∫ x in annulusSet E M, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | M * c ≤ ‖Z ω‖}.indicator (fun ω ↦ Φ (Z ω) / c ^ 2) ω ∂P := by
  have hsub : annulusSet E M ∩ ({0} : Set E)ᶜ = annulusSet E M := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hx0 ↦ ?_⟩⟩
    have hx' : M ≤ ‖x‖ := (mem_annulusSet M x).mp hx
    rw [hx0, norm_zero] at hx'; exact hM.not_ge hx'
  rw [scaledTailMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict (measurableSet_annulusSet E M), hsub, integral_smul_measure,
    ENNReal.toReal_ofReal hu.le, smul_eq_mul, ← integral_indicator (measurableSet_annulusSet E M),
    integral_map (show AEMeasurable (fun ω ↦ c⁻¹ • Z ω) P from hZ.const_smul c⁻¹)
      (hΦ_meas.indicator (measurableSet_annulusSet E M)).aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  have hmem : c⁻¹ • Z ω ∈ annulusSet E M ↔ M * c ≤ ‖Z ω‖ := by
    rw [mem_annulusSet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, le_div_iff₀ hc]
  dsimp only
  by_cases h : M * c ≤ ‖Z ω‖
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h,
      hΦ_hom c⁻¹ (inv_pos.mpr hc) (Z ω), inv_pow, div_eq_inv_mul]
  · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

/-- Rewrite of `∫ x in openAnnulusSet E 1, Φ x ∂scaledTailMeasure P Z (ofReal u) c` for
positively `2`-homogeneous measurable `Φ` (`0 < u`, `0 < c`). -/
theorem integral_scaledTailMeasure_norm_gt_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c) {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x) :
    ∫ x in openAnnulusSet E 1, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | c < ‖Z ω‖}.indicator (fun ω ↦ Φ (Z ω) / c ^ 2) ω ∂P := by
  simpa only [one_mul] using
    integral_scaledTailMeasure_norm_gt_of_pos hZ hu hc zero_lt_one hΦ_meas hΦ_hom

/-- Rewrite of `∫ x in annulusSet E 1, Φ x ∂scaledTailMeasure P Z (ofReal u) c` for
positively `2`-homogeneous measurable `Φ` (`0 < u`, `0 < c`). -/
theorem integral_scaledTailMeasure_norm_ge_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableConstSMul ℝ E] {P : Measure Ω} {Z : Ω → E} (hZ : AEMeasurable Z P) {u c : ℝ}
    (hu : 0 < u) (hc : 0 < c) {Φ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_hom : ∀ t : ℝ, 0 < t → ∀ x : E, Φ (t • x) = t ^ 2 * Φ x) :
    ∫ x in annulusSet E 1, Φ x ∂scaledTailMeasure P Z (ENNReal.ofReal u) c =
      u * ∫ ω, {ω | c ≤ ‖Z ω‖}.indicator (fun ω ↦ Φ (Z ω) / c ^ 2) ω ∂P := by
  simpa only [one_mul] using
    integral_scaledTailMeasure_norm_ge_of_pos hZ hu hc zero_lt_one hΦ_meas hΦ_hom

/-- **General quadratic $M_0$-limit**: for `α > 2`, unit-ball normalized `Z`, tail-equivalent
scaling `(u, c)`, and continuous `Φ : E → ℝ` with `|Φ x| ≤ C * ‖x‖ ^ 2`, integrals of `Φ` over
`openAnnulusSet E 1` and `annulusSet E 1` against `scaledTailMeasure P Z (ofReal (u m)) (c m)`
converge to the corresponding `μ`-integrals, which are equal. -/
theorem tendsto_integral_quadratic_of_scaledTailMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → E} (hZ : AEMeasurable Z P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure E} (hAlong : IsRegularlyVaryingAlong P Z α b μ)
    (hμ1 : μ {x : E | 1 < ‖x‖} = 1) {u c : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hc_top : Tendsto c atTop atTop)
    (h_norm : Tendsto (fun m ↦ u m * survivalFun (P.map fun ω ↦ ‖Z ω‖) (c m)) atTop (𝓝 1))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bd : ∃ C ≥ 0, ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2) :
    Tendsto (fun m ↦ ∫ x in openAnnulusSet E 1, Φ x
        ∂scaledTailMeasure P Z (ENNReal.ofReal (u m)) (c m))
        atTop (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) ∧
      Tendsto (fun m ↦ ∫ x in annulusSet E 1, Φ x
        ∂scaledTailMeasure P Z (ENNReal.ofReal (u m)) (c m))
        atTop (𝓝 (∫ x in annulusSet E 1, Φ x ∂μ)) ∧
      ∫ x in annulusSet E 1, Φ x ∂μ = ∫ x in openAnnulusSet E 1, Φ x ∂μ := by
  obtain ⟨C₀, _, hΦ_le⟩ := hΦ_bd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hΦ_bound : ∀ x : E, |Φ x| ≤ C * ‖x‖ ^ 2 := fun x ↦
    (hΦ_le x).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (sq_nonneg _))
  let ν : ℕ → Measure E := fun m ↦ scaledTailMeasure P Z (ENNReal.ofReal (u m)) (c m)
  have hM0 : TendstoM0 ν atTop μ :=
    tendstoM0_scaledTailMeasure_of_equiv hZ hAlong hμ1 hu hc_top h_norm
  have hfin := hAlong.isFiniteAwayFromZero_limit
  have hhom := hAlong.isHomogeneousAwayFromZero_limit
  have hμ1_real : μ.real {x : E | 1 < ‖x‖} = 1 := by
    rw [Measure.real, hμ1, ENNReal.toReal_one]
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := integrable_sq_of_regularlyVarying hZ.norm
    (fun _ ↦ norm_nonneg _) hα (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ)
  have hint_ν_sq (m : ℕ) (hcm : 0 < c m) : Integrable (fun x : E ↦ ‖x‖ ^ 2) (ν m) := by
    have hsmul : Integrable (fun ω ↦ ‖(c m)⁻¹ • Z ω‖ ^ 2) P := by
      have heq : (fun ω ↦ ‖(c m)⁻¹ • Z ω‖ ^ 2) = fun ω ↦ (c m)⁻¹ ^ 2 * ‖Z ω‖ ^ 2 := by
        ext ω; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcm.le), mul_pow]
      rw [heq]; exact hZ_sq.const_mul _
    have hmap : Integrable (fun x : E ↦ ‖x‖ ^ 2) (P.map fun ω ↦ (c m)⁻¹ • Z ω) :=
      (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
        (hZ.const_smul (c m)⁻¹)).mpr hsmul
    dsimp only [ν]; rw [scaledTailMeasure_def]
    exact hmap.restrict.smul_measure ENNReal.ofReal_ne_top
  have hint_ν_Φ (m : ℕ) (hcm : 0 < c m) : Integrable Φ (ν m) :=
    ((hint_ν_sq m hcm).const_mul C).mono' hΦ_cont.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hΦ_bound x)
  have hμ_lim_eq : ∫ x in annulusSet E 1, Φ x ∂μ = ∫ x in openAnnulusSet E 1, Φ x ∂μ := by
    have hsph : μ (Metric.sphere (0 : E) 1) = 0 := hhom.sphere_measure_eq_zero hfin one_pos
    have h_ae : (annulusSet E 1 : Set E) =ᵐ[μ] openAnnulusSet E 1 := ae_eq_set.mpr
      ⟨measure_mono_null (fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (not_lt.mp ((mem_openAnnulusSet 1 x).not.mp hx.2))
          ((mem_annulusSet 1 x).mp hx.1)) hsph,
        measure_mono_null (fun x hx ↦ False.elim ((mem_annulusSet 1 x).not.mp hx.2
          ((mem_openAnnulusSet 1 x).mp hx.1).le)) measure_empty⟩
    change ∫ x, Φ x ∂(μ.restrict (annulusSet E 1)) = _
    rw [Measure.restrict_congr_set h_ae]
  have hopen_tend : Tendsto (fun m ↦ ∫ x in openAnnulusSet E 1, Φ x ∂(ν m)) atTop
      (𝓝 (∫ x in openAnnulusSet E 1, Φ x ∂μ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpow : Tendsto (fun M : ℝ ↦ C * (α / (α - 2)) * M ^ (2 - α)) atTop (𝓝 0) := by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0 < α - 2)).const_mul
        (C * (α / (α - 2)))
    obtain ⟨M, hM_gt1, hM_err⟩ := ((eventually_gt_atTop (1 : ℝ)).and
      (hpow.eventually (Iio_mem_nhds (div_pos hε (by norm_num : (0 : ℝ) < 4))))).exists
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
    let S_M : Set E := {x : E | 1 < ‖x‖ ∧ ‖x‖ ≤ M}
    have hS_meas : MeasurableSet S_M :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    let f : E → ℝ := S_M.indicator Φ
    have hf_meas : Measurable f := hΦ_cont.measurable.indicator hS_meas
    have hf_bd : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C * M ^ 2, ?_⟩
      rintro _ ⟨x, rfl⟩; dsimp only [f]
      by_cases hx : x ∈ S_M
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        exact (hΦ_bound x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg x) hx.2 2) hC_pos.le)
      · rw [indicator_of_notMem hx, norm_zero]; positivity
    have hf_cont : ∀ᵐ x ∂μ, ContinuousAt f x := by
      have hsub : {x : E | ¬ ContinuousAt f x} ⊆
          Metric.sphere (0 : E) 1 ∪ Metric.sphere (0 : E) M := by
        intro x hx; by_contra hnot
        simp only [mem_union, mem_sphere_zero_iff_norm, not_or] at hnot
        rcases lt_or_gt_of_ne hnot.1 with hlt1 | hgt1
        · refine hx ((continuousAt_const (y := (0 : ℝ))).congr ?_)
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt1] with y hy
          exact (indicator_of_notMem (s := S_M) (fun h ↦ not_lt.mpr hy.le h.1) Φ).symm
        · rcases lt_or_gt_of_ne hnot.2 with hltM | hgtM
          · refine hx (hΦ_cont.continuousAt.congr ?_)
            filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hgt1, hltM⟩] with y hy
            exact (indicator_of_mem (show y ∈ S_M from ⟨hy.1, hy.2.le⟩) Φ).symm
          · refine hx ((continuousAt_const (y := (0 : ℝ))).congr ?_)
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgtM] with y hy
            exact (indicator_of_notMem (s := S_M) (fun h ↦ not_le.mpr hy h.2) Φ).symm
      exact measure_mono_null hsub (measure_union_null (hhom.sphere_measure_eq_zero hfin one_pos)
        (hhom.sphere_measure_eq_zero hfin hM_pos))
    have hf_tend := hM0.tendsto_integral_of_ae_continuousAt_away hf_meas hf_bd one_pos
      (fun x hx ↦ indicator_of_notMem (s := S_M) (fun h ↦ not_lt.mpr hx.le h.1) Φ) hf_cont
    simp_rw [f, integral_indicator hS_meas] at hf_tend
    have hsplit_set : openAnnulusSet E 1 = S_M ∪ openAnnulusSet E M := by
      ext x; simp only [mem_openAnnulusSet, mem_union, S_M, mem_ofPred_eq]
      exact ⟨fun h1 ↦ (le_or_gt ‖x‖ M).imp (fun hle ↦ ⟨h1, hle⟩) id,
        fun h ↦ h.elim And.left fun hM ↦ hM_gt1.trans hM⟩
    have hdisj_set : Disjoint S_M (openAnnulusSet E M) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 ((mem_openAnnulusSet M _).mp hx2)
    obtain ⟨hμ_Φ1, _, _⟩ := integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hhom
      one_pos hΦ_cont.measurable.aestronglyMeasurable hΦ_bound
    obtain ⟨hμ_ΦM, _, hμ_tail_leM⟩ := integrableOn_of_abs_le_sq_norm_of_homogeneous hα hfin hhom
      hM_pos hΦ_cont.measurable.aestronglyMeasurable hΦ_bound
    have hμ_diff : |∫ x in openAnnulusSet E 1, Φ x ∂μ - ∫ x in S_M, Φ x ∂μ| < ε / 4 := by
      have heq : ∫ x in openAnnulusSet E 1, Φ x ∂μ =
          ∫ x in S_M, Φ x ∂μ + ∫ x in openAnnulusSet E M, Φ x ∂μ := by
        rw [hsplit_set, setIntegral_union hdisj_set (measurableSet_openAnnulusSet E M)
          (hμ_Φ1.mono_set (by rw [hsplit_set]; exact subset_union_left)) hμ_ΦM]
      rw [heq, add_sub_cancel_left, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      simp only [Real.norm_eq_abs]
      refine hμ_tail_leM.trans_lt ?_
      rwa [hμ1_real, one_mul, ← mul_assoc]
    let j : ℕ → ℕ := fun m ↦ Nat.floor (u m)
    have hu_div := tendsto_div_floor_one hu
    have hj_norm : Tendsto (fun m ↦ ((j m : ℝ) / ((fun _ ↦ (1 : ℕ)) m : ℝ)) *
        survivalFun (P.map fun ω ↦ ‖Z ω‖) (c m)) atTop (𝓝 1) := by
      have hprod := (hu_div.inv₀ one_ne_zero).mul h_norm
      rw [inv_one, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℝ))] with m hum
      simp only [Nat.cast_one, div_one]; field_simp [hum.ne']; ring
    have htail_seq := hu_div.mul (tendsto_seq_mul_integral_sq_Ici_of_seq hZ.norm
      (fun _ ↦ norm_nonneg _) hα (hAlong.isRegularlyVarying.norm_isRegularlyVarying hZ)
      (Eventually.of_forall fun _ ↦ le_rfl) hc_top hj_norm hM_pos)
    rw [one_mul] at htail_seq
    have htail_C := htail_seq.const_mul C
    filter_upwards [hu.eventually (eventually_ge_atTop (1 : ℝ)),
      hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hf_tend.eventually (Metric.ball_mem_nhds _ (div_pos hε (by norm_num : (0 : ℝ) < 4))),
      htail_C.eventually (Iio_mem_nhds (by rwa [← mul_assoc] :
        C * ((α / (α - 2)) * M ^ (2 - α)) < ε / 4))]
      with m hum1 hcm hf_close htail_close
    have hum : 0 < u m := zero_lt_one.trans_le hum1
    have hint_m : Integrable Φ (ν m) := hint_ν_Φ m hcm
    have heq_m : ∫ x in openAnnulusSet E 1, Φ x ∂(ν m) =
        ∫ x in S_M, Φ x ∂(ν m) + ∫ x in openAnnulusSet E M, Φ x ∂(ν m) := by
      rw [hsplit_set, setIntegral_union hdisj_set (measurableSet_openAnnulusSet E M)
        hint_m.integrableOn hint_m.integrableOn]
    have hsq_m : ∫ x in openAnnulusSet E M, ‖x‖ ^ 2 ∂(ν m) ≤
        ∫ x in annulusSet E M, ‖x‖ ^ 2 ∂(ν m) :=
      setIntegral_mono_set (hint_ν_sq m hcm).integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x hx ↦
          (mem_annulusSet M x).mpr ((mem_openAnnulusSet M x).mp hx).le)
    have hm_tail_eq : ∫ x in annulusSet E M, ‖x‖ ^ 2 ∂(ν m) =
        u m * ∫ ω, {ω | M * c m ≤ ‖Z ω‖}.indicator (fun ω ↦ (‖Z ω‖ / c m) ^ 2) ω ∂P := by
      simpa only [div_pow] using
        integral_scaledTailMeasure_norm_ge_of_pos hZ hum hcm hM_pos
          (by fun_prop : Measurable fun x : E ↦ ‖x‖ ^ 2)
          fun t ht x ↦ by rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    have hm_tail_bd : |∫ x in openAnnulusSet E M, Φ x ∂(ν m)| < ε / 4 := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans_lt ?_
      have h1 : ∫ x in openAnnulusSet E M, ‖Φ x‖ ∂(ν m) ≤
          C * ∫ x in openAnnulusSet E M, ‖x‖ ^ 2 ∂(ν m) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_m.integrableOn.norm
          ((hint_ν_sq m hcm).const_mul C).integrableOn
          (measurableSet_openAnnulusSet E M) fun x _ ↦ by
            rw [Real.norm_eq_abs]; exact hΦ_bound x
      refine h1.trans_lt ((mul_le_mul_of_nonneg_left hsq_m hC_pos.le).trans_lt ?_)
      have hj_pos : (0 : ℝ) < j m := by exact_mod_cast Nat.floor_pos.mpr hum1
      have hind : (fun ω ↦ {ω | M * c m ≤ ‖Z ω‖}.indicator (fun ω ↦ (‖Z ω‖ / c m) ^ 2) ω) =
          fun ω ↦ (Set.Ici (M * c m)).indicator (fun r : ℝ ↦ (r / c m) ^ 2) (‖Z ω‖) := by
        ext ω; by_cases h : M * c m ≤ ‖Z ω‖ <;> simp [h]
      have hrhs : C * (u m * ∫ ω, {ω | M * c m ≤ ‖Z ω‖}.indicator
          (fun ω ↦ (‖Z ω‖ / c m) ^ 2) ω ∂P) =
          C * ((u m / (j m : ℝ)) * (((j m : ℝ) / ((fun _ ↦ (1 : ℕ)) m : ℝ)) *
            ∫ ω, (Set.Ici (M * c m)).indicator (fun r : ℝ ↦ (r / c m) ^ 2) (‖Z ω‖) ∂P)) := by
        rw [hind, Nat.cast_one, div_one]; field_simp [hj_pos.ne']
      rw [hm_tail_eq, hrhs]; exact htail_close
    rw [Real.dist_eq, heq_m]
    have hf_abs : |∫ x in S_M, Φ x ∂(ν m) - ∫ x in S_M, Φ x ∂μ| < ε / 4 := by
      simpa only [Real.dist_eq] using hf_close
    have h_tri : |∫ x in S_M, Φ x ∂(ν m) + ∫ x in openAnnulusSet E M, Φ x ∂(ν m) -
        ∫ x in openAnnulusSet E 1, Φ x ∂μ| ≤
        |∫ x in openAnnulusSet E M, Φ x ∂(ν m)| +
        |∫ x in S_M, Φ x ∂(ν m) - ∫ x in S_M, Φ x ∂μ| +
        |∫ x in openAnnulusSet E 1, Φ x ∂μ - ∫ x in S_M, Φ x ∂μ| := by
      have h1 := abs_add_le (∫ x in openAnnulusSet E M, Φ x ∂(ν m))
        (∫ x in S_M, Φ x ∂(ν m) - ∫ x in openAnnulusSet E 1, Φ x ∂μ)
      have h2 := abs_sub_le (∫ x in S_M, Φ x ∂(ν m)) (∫ x in S_M, Φ x ∂μ)
        (∫ x in openAnnulusSet E 1, Φ x ∂μ)
      rw [abs_sub_comm (∫ x in S_M, Φ x ∂μ) (∫ x in openAnnulusSet E 1, Φ x ∂μ)] at h2
      have heq_id : ∫ x in S_M, Φ x ∂(ν m) + ∫ x in openAnnulusSet E M, Φ x ∂(ν m) -
          ∫ x in openAnnulusSet E 1, Φ x ∂μ =
          ∫ x in openAnnulusSet E M, Φ x ∂(ν m) +
            (∫ x in S_M, Φ x ∂(ν m) - ∫ x in openAnnulusSet E 1, Φ x ∂μ) := by ring
      rw [heq_id]; linarith
    linarith
  have hsph_tend : Tendsto (fun m ↦ ∫ x in Metric.sphere (0 : E) 1, Φ x ∂(ν m)) atTop (𝓝 0) := by
    have h_meas_sph : Tendsto (fun m ↦ (ν m).real (Metric.sphere (0 : E) 1)) atTop (𝓝 0) := by
      have h_away : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.sphere (0 : E) 1, r ≤ ‖x‖ :=
        ⟨1, one_pos, fun x hx ↦ by rw [mem_sphere_zero_iff_norm.mp hx]⟩
      have h_front : μ (frontier (Metric.sphere (0 : E) 1)) = 0 :=
        measure_mono_null Metric.isClosed_sphere.frontier_subset
          (hhom.sphere_measure_eq_zero hfin one_pos)
      have ht := hM0.tendsto_measureReal_of_null_frontier_of_away h_away h_front
      have hμ_sph : μ.real (Metric.sphere (0 : E) 1) = 0 := by
        rw [Measure.real, hhom.sphere_measure_eq_zero hfin one_pos, ENNReal.toReal_zero]
      rwa [hμ_sph] at ht
    have h_bd_tend : Tendsto (fun m ↦ (ν m).real (Metric.sphere (0 : E) 1) * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using h_meas_sph.mul_const C
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_bd_tend)
    filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ)),
      hM0.eventually_isFiniteAwayFromZero] with m hcm hνm
    have h_fin_sph : (ν m) (Metric.sphere (0 : E) 1) < ∞ :=
      hνm.measure_lt_top_of_away ⟨1, one_pos, fun x hx ↦ by rw [mem_sphere_zero_iff_norm.mp hx]⟩
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_mono : ∫ x in Metric.sphere (0 : E) 1, ‖Φ x‖ ∂(ν m) ≤
        ∫ _ in Metric.sphere (0 : E) 1, C ∂(ν m) := by
      refine setIntegral_mono_on (hint_ν_Φ m hcm).integrableOn.norm
        (integrableOn_const h_fin_sph.ne) Metric.isClosed_sphere.measurableSet fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      simpa [mem_sphere_zero_iff_norm.mp hx] using hΦ_bound x
    simpa only [setIntegral_const, smul_eq_mul] using h_mono
  have hclosed_tend : Tendsto (fun m ↦ ∫ x in annulusSet E 1, Φ x ∂(ν m)) atTop
      (𝓝 (∫ x in annulusSet E 1, Φ x ∂μ)) := by
    rw [hμ_lim_eq]
    have hsum := hopen_tend.add hsph_tend
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hc_top.eventually (eventually_gt_atTop (0 : ℝ))] with m hcm
    have hsplit_1 : annulusSet E 1 = openAnnulusSet E 1 ∪ Metric.sphere (0 : E) 1 := by
      ext x; simp only [mem_annulusSet, mem_openAnnulusSet, mem_union, mem_sphere_zero_iff_norm]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj_1 : Disjoint (openAnnulusSet E 1) (Metric.sphere (0 : E) 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        ((mem_openAnnulusSet 1 x).mp hx1).ne' (mem_sphere_zero_iff_norm.mp hx2)
    rw [hsplit_1, setIntegral_union hdisj_1 Metric.isClosed_sphere.measurableSet
      (hint_ν_Φ m hcm).integrableOn (hint_ν_Φ m hcm).integrableOn]
  exact ⟨hopen_tend, hclosed_tend, hμ_lim_eq⟩

/-- **Lemma `l:cont_m0` (`ecc.tex:994-999`)**: for `α > 2` and a unit-ball normalized jointly
regularly varying pair `(X, Y)` in `H × H` along `(b, μ)`,
`∫ p in annulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) n (b n)`
converges to `∫ p in annulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ`. -/
theorem lemma_cont_m0 {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : H × H | 1 < ‖p‖} = 1) :
    Tendsto (fun n : ℕ ↦
        ∫ p in annulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in annulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ)) := by
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (b n)) atTop (𝓝 1) := by
    refine (unitBallNorm_eq_one hAlong hμ1).2.congr fun n ↦ ?_
    rw [survivalFun_map_eq hXY.norm]
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |⟪p.1, p.2⟫_ℝ| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, sq]
    exact (abs_real_inner_le_norm p.1 p.2).trans
      (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))⟩
  have ht := (tendsto_integral_quadratic_of_scaledTailMeasure hXY hα hAlong hμ1
    tendsto_natCast_atTop_atTop hAlong.tendsto_scale hnorm
    (continuous_fst.inner continuous_snd) hbd).2.1
  simpa only [ENNReal.ofReal_natCast] using ht

/-- Open-annulus form of Lemma `l:cont_m0` (`ecc.tex:994-999`), together with equality of the
limit integrals over `annulusSet (H × H) 1` and `openAnnulusSet (H × H) 1`. -/
theorem lemma_cont_m0_open {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → H}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure (H × H)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : H × H | 1 < ‖p‖} = 1) :
    Tendsto (fun n : ℕ ↦
        ∫ p in openAnnulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in openAnnulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ)) ∧
      ∫ p in annulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ =
        ∫ p in openAnnulusSet (H × H) 1, ⟪p.1, p.2⟫_ℝ ∂μ := by
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (b n)) atTop (𝓝 1) := by
    refine (unitBallNorm_eq_one hAlong hμ1).2.congr fun n ↦ ?_
    rw [survivalFun_map_eq hXY.norm]
  have hbd : ∃ C ≥ 0, ∀ p : H × H, |⟪p.1, p.2⟫_ℝ| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, sq]
    exact (abs_real_inner_le_norm p.1 p.2).trans
      (mul_le_mul (norm_fst_le p) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))⟩
  have ht := tendsto_integral_quadratic_of_scaledTailMeasure hXY hα hAlong hμ1
    tendsto_natCast_atTop_atTop hAlong.tendsto_scale hnorm
    (continuous_fst.inner continuous_snd) hbd
  refine ⟨?_, ht.2.2⟩
  simpa only [ENNReal.ofReal_natCast] using ht.1

/-- First-coordinate squared-norm variant of Lemma `l:cont_m0` on `E₁ × E₂`. -/
theorem lemma_cont_m0_fst_sq {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E₁} {Y : Ω → E₂}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : E₁ × E₂ | 1 < ‖p‖} = 1) :
    Tendsto (fun n : ℕ ↦
        ∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2 ∂μ)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ p in annulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in annulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2 ∂μ)) ∧
      ∫ p in annulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2 ∂μ =
        ∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.1‖ ^ 2 ∂μ := by
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (b n)) atTop (𝓝 1) := by
    refine (unitBallNorm_eq_one hAlong hμ1).2.congr fun n ↦ ?_
    rw [survivalFun_map_eq hXY.norm]
  have hbd : ∃ C ≥ 0, ∀ p : E₁ × E₂, |‖p.1‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2⟩
  have ht := tendsto_integral_quadratic_of_scaledTailMeasure hXY hα hAlong hμ1
    tendsto_natCast_atTop_atTop hAlong.tendsto_scale hnorm
    (by fun_prop : Continuous fun p : E₁ × E₂ ↦ ‖p.1‖ ^ 2) hbd
  simpa only [ENNReal.ofReal_natCast] using ht

/-- Second-coordinate squared-norm variant of Lemma `l:cont_m0` on `E₁ × E₂`. -/
theorem lemma_cont_m0_snd_sq {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [SecondCountableTopologyEither E₁ E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E₁} {Y : Ω → E₂}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P) {α : ℝ} (hα : 2 < α)
    {b : ℕ → ℝ} {μ : Measure (E₁ × E₂)}
    (hAlong : IsRegularlyVaryingAlong P (fun ω ↦ (X ω, Y ω)) α b μ)
    (hμ1 : μ {p : E₁ × E₂ | 1 < ‖p‖} = 1) :
    Tendsto (fun n : ℕ ↦
        ∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2 ∂μ)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ p in annulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2
          ∂scaledTailMeasure P (fun ω ↦ (X ω, Y ω)) (n : ℝ≥0∞) (b n))
      atTop (𝓝 (∫ p in annulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2 ∂μ)) ∧
      ∫ p in annulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2 ∂μ =
        ∫ p in openAnnulusSet (E₁ × E₂) 1, ‖p.2‖ ^ 2 ∂μ := by
  have hnorm : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      survivalFun (P.map fun ω ↦ ‖(X ω, Y ω)‖) (b n)) atTop (𝓝 1) := by
    refine (unitBallNorm_eq_one hAlong hμ1).2.congr fun n ↦ ?_
    rw [survivalFun_map_eq hXY.norm]
  have hbd : ∃ C ≥ 0, ∀ p : E₁ × E₂, |‖p.2‖ ^ 2| ≤ C * ‖p‖ ^ 2 := ⟨1, zero_le_one, fun p ↦ by
    rw [one_mul, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2⟩
  have ht := tendsto_integral_quadratic_of_scaledTailMeasure hXY hα hAlong hμ1
    tendsto_natCast_atTop_atTop hAlong.tendsto_scale hnorm
    (by fun_prop : Continuous fun p : E₁ × E₂ ↦ ‖p.2‖ ^ 2) hbd
  simpa only [ENNReal.ofReal_natCast] using ht

end QuadraticM0AndContM0

end Papers.arxiv_2405_17318

end
end
