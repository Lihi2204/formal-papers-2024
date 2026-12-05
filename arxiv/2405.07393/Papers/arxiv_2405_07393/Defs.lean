module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Intrinsic
   Fairness-Accuracy Tradeoffs under Equalized Odds", arXiv:2405.07393 (v1),
   https://arxiv.org/abs/2405.07393v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Variational
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# Classification Setup, Distributional Parameters, and Equalized Odds (Section II)

Formalizes Section II (*Preliminaries and Problem Statement*, Definitions 1 and 2) of
Meiyu Zhong and Ravi Tandon, *Intrinsic Fairness-Accuracy Tradeoffs under Equalized Odds*,
`arXiv:2405.07393v1`:

1. **Binary classification and sensitive-attribute setup** (lines 96–110):
   - Binary sensitive-attribute carrier `SensitiveGroup` ($\mathcal{Z} = \{a, b\}$) and binary
     label carrier `Fin 2` ($\mathcal{Y} = \{0, 1\}$) over an arbitrary measurable feature space
     $(\mathcal{X}, \Sigma_{\mathcal{X}})$ and probability space $(\Omega, \mathcal{F}, \mu)$.
   - Label prevalence $\alpha = \mathbb{P}(Y = 1)$ (`labelProbOne`), sensitive-group proportion
     $\beta = \mathbb{P}(Z = a)$ (`groupProbA`), conditional group proportions
     $\eta = \mathbb{P}(Z = a \mid Y = 1)$ (`condGroupProbOne`) and
     $\gamma = \mathbb{P}(Z = a \mid Y = 0)$ (`condGroupProbZero`), and the law of total
     probability $\beta = \alpha \eta + (1 - \alpha) \gamma$ (`groupProbA_eq_labelProbOne_mul_add`).
   - Marginal feature measure $P = X_* \mu$ (`featureDist`), class-conditional feature measures
     $P_y = X_* (\mu[\cdot \mid Y = y])$ (`classCondDist`), and subgroup-class conditional feature
     measures $P_y^z = X_* (\mu[\cdot \mid Y = y, Z = z])$ (`groupClassCondDist`).
2. **Approximate and Perfect Equalized Odds** (Definition 1, lines 114–121):
   - Equalized-odds disparity $\Delta_{\mathrm{EO}}(f)$ (`eoDisparity`) and
     $\epsilon_{\mathrm{EO}}$-Equalized Odds predicate (`SatisfiesEqualizedOdds`).
   - Equivalence of perfect Equalized Odds ($\epsilon_{\mathrm{EO}} = 0$) with conditional
     independence $f(X) \perp Z \mid Y$ (`satisfiesEqualizedOdds_zero_iff_indepFun`).
3. **Total Variation Distance** (Definition 2, lines 137–142):
   - Uses canonical `ProbabilityTheory.probTvDist` together with its event-supremum
     characterization (`ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub`) and Scheffé's
     $L^1$ density identity (`InformationTheory.probTvDist_withDensity_eq_half_integral`).

## Main declarations

- `Papers.arxiv_2405_07393.SensitiveGroup`: binary sensitive-attribute type $\{a, b\}$.
- `Papers.arxiv_2405_07393.labelProbOne`, `Papers.arxiv_2405_07393.groupProbA`,
  `Papers.arxiv_2405_07393.condGroupProbOne`, `Papers.arxiv_2405_07393.condGroupProbZero`:
  distributional parameters $\alpha, \beta, \eta, \gamma$.
- `Papers.arxiv_2405_07393.featureDist`, `Papers.arxiv_2405_07393.classCondDist`,
  `Papers.arxiv_2405_07393.groupClassCondDist`: pushforward feature measures $P, P_y, P_y^z$.
- `Papers.arxiv_2405_07393.eoDisparity`, `Papers.arxiv_2405_07393.SatisfiesEqualizedOdds`,
  `Papers.arxiv_2405_07393.satisfiesEqualizedOdds_zero_iff_indepFun`: Equalized Odds disparity,
  $\epsilon_{\mathrm{EO}}$-EO constraint, and conditional-independence equivalence at
  $\epsilon_{\mathrm{EO}} = 0$.

## Source correspondence

From `template_isit24.tex` (`arXiv:2405.07393v1`):
- Section II (lines 96–110): `SensitiveGroup`, `labelProbOne`, `groupProbA`, `condGroupProbOne`,
  `condGroupProbZero`, `featureDist`, `classCondDist`, `groupClassCondDist`.
- `\label{def:eq_odds}` (Definition 1, lines 114–121): `eoDisparity`, `SatisfiesEqualizedOdds`,
  `satisfiesEqualizedOdds_iff`, `satisfiesEqualizedOdds_zero_iff`,
  `satisfiesEqualizedOdds_zero_iff_indepFun`.
- Definition 2 (lines 137–142): `ProbabilityTheory.probTvDist`,
  `ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub`,
  `InformationTheory.probTvDist_withDensity_eq_half_integral`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_07393

/-! ### Binary sensitive attribute carrier and preimage complement lemmas -/

/-- Binary sensitive-attribute space $\mathcal{Z} = \{a, b\}$. -/
inductive SensitiveGroup : Type
  | /-- Sensitive subgroup $a$. -/
    a : SensitiveGroup
  | /-- Sensitive subgroup $b$. -/
    b : SensitiveGroup
  deriving DecidableEq, Repr

/-- Default inhabitant of `SensitiveGroup` (subgroup $a$). -/
instance instInhabitedSensitiveGroup : Inhabited SensitiveGroup := ⟨.a⟩

/-- Finite enumeration of `SensitiveGroup` ($\{a, b\}$). -/
instance instFintypeSensitiveGroup : Fintype SensitiveGroup where
  elems := {.a, .b}
  complete z := by cases z <;> simp

/-- Discrete measurable space structure on `SensitiveGroup`. -/
instance instMeasurableSpaceSensitiveGroup : MeasurableSpace SensitiveGroup := ⊤

/-- Every subset of `SensitiveGroup` is measurable. -/
instance instDiscreteMeasurableSpaceSensitiveGroup : DiscreteMeasurableSpace SensitiveGroup :=
  ⟨fun _ ↦ trivial⟩

/-- Involution swapping the two sensitive subgroups $a$ and $b$. -/
def SensitiveGroup.other : SensitiveGroup → SensitiveGroup
  | .a => .b
  | .b => .a

@[simp, grind =]
theorem SensitiveGroup.other_a : SensitiveGroup.other .a = .b := by rfl

@[simp, grind =]
theorem SensitiveGroup.other_b : SensitiveGroup.other .b = .a := by rfl

@[simp, grind =]
theorem SensitiveGroup.other_other (z : SensitiveGroup) : z.other.other = z := by
  cases z <;> rfl

@[simp]
theorem SensitiveGroup.other_ne_self (z : SensitiveGroup) : z.other ≠ z := by
  cases z <;> simp [SensitiveGroup.other]

theorem SensitiveGroup.ne_a_iff {z : SensitiveGroup} : z ≠ .a ↔ z = .b := by
  cases z <;> decide

theorem SensitiveGroup.ne_b_iff {z : SensitiveGroup} : z ≠ .b ↔ z = .a := by
  cases z <;> decide

/-- The complement of the preimage $Z^{-1}(\{a\})$ is $Z^{-1}(\{b\})$. -/
theorem SensitiveGroup.preimage_a_compl {Ω : Type*} (Z : Ω → SensitiveGroup) :
    (Z ⁻¹' {.a})ᶜ = Z ⁻¹' {.b} := by
  ext ω
  simp [SensitiveGroup.ne_a_iff]

/-- The complement of the preimage $Z^{-1}(\{b\})$ is $Z^{-1}(\{a\})$. -/
theorem SensitiveGroup.preimage_b_compl {Ω : Type*} (Z : Ω → SensitiveGroup) :
    (Z ⁻¹' {.b})ᶜ = Z ⁻¹' {.a} := by
  ext ω
  simp [SensitiveGroup.ne_b_iff]

/-- The preimage of the opposite sensitive subgroup $z.\mathrm{other}$ is the complement of
$Z^{-1}(\{z\})$. -/
theorem SensitiveGroup.preimage_other_eq_compl {Ω : Type*} (Z : Ω → SensitiveGroup)
    (z : SensitiveGroup) : Z ⁻¹' {z.other} = (Z ⁻¹' {z})ᶜ := by
  cases z
  · exact (SensitiveGroup.preimage_a_compl Z).symm
  · exact (SensitiveGroup.preimage_b_compl Z).symm

theorem fin2_ne_one_iff {y : Fin 2} : y ≠ 1 ↔ y = 0 := by
  fin_cases y <;> decide

theorem fin2_ne_zero_iff {y : Fin 2} : y ≠ 0 ↔ y = 1 := by
  fin_cases y <;> decide

/-- The complement of the preimage $Y^{-1}(\{1\})$ is $Y^{-1}(\{0\})$. -/
theorem preimage_one_compl {Ω : Type*} (Y : Ω → Fin 2) :
    (Y ⁻¹' {(1 : Fin 2)})ᶜ = Y ⁻¹' {(0 : Fin 2)} := by
  ext ω
  simp [fin2_ne_one_iff]

/-- The complement of the preimage $Y^{-1}(\{0\})$ is $Y^{-1}(\{1\})$. -/
theorem preimage_zero_compl {Ω : Type*} (Y : Ω → Fin 2) :
    (Y ⁻¹' {(0 : Fin 2)})ᶜ = Y ⁻¹' {(1 : Fin 2)} := by
  ext ω
  simp [fin2_ne_zero_iff]

/-! ### Distributional parameters and conditional feature distributions (Section II) -/

section DistributionalQuantities

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma probReal_le_one' (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) :
    μ.real s ≤ 1 := by
  calc
    μ.real s ≤ μ.real univ := measureReal_mono (subset_univ s)
    _ = 1 := probReal_univ

private lemma probReal_compl' (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, probReal_univ]

/-- Prior probability $\alpha = \mathbb{P}(Y = 1)$ of the positive class label. -/
noncomputable def labelProbOne (μ : Measure Ω) (Y : Ω → Fin 2) : ℝ :=
  μ.real (Y ⁻¹' {1})

theorem labelProbOne_def (μ : Measure Ω) (Y : Ω → Fin 2) :
    labelProbOne μ Y = μ.real (Y ⁻¹' {1}) := by rfl

@[simp]
theorem labelProbOne_nonneg (μ : Measure Ω) (Y : Ω → Fin 2) : 0 ≤ labelProbOne μ Y :=
  measureReal_nonneg

/-- Under a probability measure $\mu$, $\alpha = \mathbb{P}(Y = 1) \le 1$. -/
theorem labelProbOne_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Fin 2) :
    labelProbOne μ Y ≤ 1 :=
  probReal_le_one' μ _

/-- Under a probability measure $\mu$, $\alpha = \mathbb{P}(Y = 1) \in [0, 1]$. -/
theorem labelProbOne_mem_Icc (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Fin 2) :
    labelProbOne μ Y ∈ Icc (0 : ℝ) 1 :=
  ⟨labelProbOne_nonneg μ Y, labelProbOne_le_one μ Y⟩

/-- For a measurable binary label $Y : \Omega \to \mathrm{Fin}\,2$,
$\mathbb{P}(Y = 0) = 1 - \alpha$. -/
theorem measureReal_preimage_zero_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Fin 2} (hY : Measurable Y) :
    μ.real (Y ⁻¹' {0}) = 1 - labelProbOne μ Y := by
  rw [← preimage_one_compl Y,
    probReal_compl' μ (hY (MeasurableSingletonClass.measurableSet_singleton 1)),
    labelProbOne_def]

/-- Probability $\beta = \mathbb{P}(Z = a)$ of sensitive subgroup $a$. -/
noncomputable def groupProbA (μ : Measure Ω) (Z : Ω → SensitiveGroup) : ℝ :=
  μ.real (Z ⁻¹' {.a})

theorem groupProbA_def (μ : Measure Ω) (Z : Ω → SensitiveGroup) :
    groupProbA μ Z = μ.real (Z ⁻¹' {.a}) := by rfl

@[simp]
theorem groupProbA_nonneg (μ : Measure Ω) (Z : Ω → SensitiveGroup) : 0 ≤ groupProbA μ Z :=
  measureReal_nonneg

/-- Under a probability measure $\mu$, $\beta = \mathbb{P}(Z = a) \le 1$. -/
theorem groupProbA_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → SensitiveGroup) :
    groupProbA μ Z ≤ 1 :=
  probReal_le_one' μ _

/-- Under a probability measure $\mu$, $\beta = \mathbb{P}(Z = a) \in [0, 1]$. -/
theorem groupProbA_mem_Icc (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → SensitiveGroup) :
    groupProbA μ Z ∈ Icc (0 : ℝ) 1 :=
  ⟨groupProbA_nonneg μ Z, groupProbA_le_one μ Z⟩

/-- For a measurable sensitive attribute $Z : \Omega \to \mathrm{SensitiveGroup}$,
$\mathbb{P}(Z = b) = 1 - \beta$. -/
theorem measureReal_preimage_b_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) :
    μ.real (Z ⁻¹' {.b}) = 1 - groupProbA μ Z := by
  rw [← SensitiveGroup.preimage_a_compl Z,
    probReal_compl' μ (hZ (MeasurableSingletonClass.measurableSet_singleton .a)),
    groupProbA_def]

/-- Conditional subgroup probability $\eta = \mathbb{P}(Z = a \mid Y = 1)$. -/
noncomputable def condGroupProbOne (μ : Measure Ω) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) : ℝ :=
  (μ[|Y ⁻¹' {1}]).real (Z ⁻¹' {.a})

theorem condGroupProbOne_def (μ : Measure Ω) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    condGroupProbOne μ Y Z = (μ[|Y ⁻¹' {1}]).real (Z ⁻¹' {.a}) := by rfl

@[simp]
theorem condGroupProbOne_nonneg (μ : Measure Ω) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    0 ≤ condGroupProbOne μ Y Z :=
  measureReal_nonneg

/-- Under a finite measure $\mu$, $\eta = \mathbb{P}(Z = a \mid Y = 1) \le 1$. -/
theorem condGroupProbOne_le_one (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    condGroupProbOne μ Y Z ≤ 1 := by
  by_cases h1 : μ (Y ⁻¹' {1}) = 0
  · simp [condGroupProbOne_def, cond_eq_zero_of_meas_eq_zero h1]
  · have : IsProbabilityMeasure (μ[|Y ⁻¹' {1}]) := cond_isProbabilityMeasure h1
    exact probReal_le_one' _ _

/-- When $\mathbb{P}(Y = 1) > 0$, $\mathbb{P}(Z = b \mid Y = 1) = 1 - \eta$. -/
theorem cond_preimage_b_given_one_eq_one_sub (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → Fin 2} {Z : Ω → SensitiveGroup} (hZ : Measurable Z) (h1 : μ (Y ⁻¹' {1}) ≠ 0) :
    (μ[|Y ⁻¹' {1}]).real (Z ⁻¹' {.b}) = 1 - condGroupProbOne μ Y Z := by
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {1}]) := cond_isProbabilityMeasure h1
  rw [← SensitiveGroup.preimage_a_compl Z,
    probReal_compl' _ (hZ (MeasurableSingletonClass.measurableSet_singleton .a)),
    condGroupProbOne_def]

/-- Conditional subgroup probability $\gamma = \mathbb{P}(Z = a \mid Y = 0)$. -/
noncomputable def condGroupProbZero (μ : Measure Ω) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) : ℝ :=
  (μ[|Y ⁻¹' {0}]).real (Z ⁻¹' {.a})

theorem condGroupProbZero_def (μ : Measure Ω) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    condGroupProbZero μ Y Z = (μ[|Y ⁻¹' {0}]).real (Z ⁻¹' {.a}) := by rfl

@[simp]
theorem condGroupProbZero_nonneg (μ : Measure Ω) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    0 ≤ condGroupProbZero μ Y Z :=
  measureReal_nonneg

/-- Under a finite measure $\mu$, $\gamma = \mathbb{P}(Z = a \mid Y = 0) \le 1$. -/
theorem condGroupProbZero_le_one (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) :
    condGroupProbZero μ Y Z ≤ 1 := by
  by_cases h0 : μ (Y ⁻¹' {0}) = 0
  · simp [condGroupProbZero_def, cond_eq_zero_of_meas_eq_zero h0]
  · have : IsProbabilityMeasure (μ[|Y ⁻¹' {0}]) := cond_isProbabilityMeasure h0
    exact probReal_le_one' _ _

/-- When $\mathbb{P}(Y = 0) > 0$, $\mathbb{P}(Z = b \mid Y = 0) = 1 - \gamma$. -/
theorem cond_preimage_b_given_zero_eq_one_sub (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → Fin 2} {Z : Ω → SensitiveGroup} (hZ : Measurable Z) (h0 : μ (Y ⁻¹' {0}) ≠ 0) :
    (μ[|Y ⁻¹' {0}]).real (Z ⁻¹' {.b}) = 1 - condGroupProbZero μ Y Z := by
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {0}]) := cond_isProbabilityMeasure h0
  rw [← SensitiveGroup.preimage_a_compl Z,
    probReal_compl' _ (hZ (MeasurableSingletonClass.measurableSet_singleton .a)),
    condGroupProbZero_def]

/-- Real-valued conditional probability product identity
$\mu(s) \, \mu[t \mid s] = \mu(s \cap t)$. -/
theorem measureReal_mul_cond_real (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    μ.real s * (μ[|s]).real t = μ.real (s ∩ t) := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, mul_comm,
    cond_mul_eq_inter hs t μ, measureReal_def]

/-- Law of total probability for a binary label $Y : \Omega \to \mathrm{Fin}\,2$:
$\mathbb{P}(t) = \alpha \, \mathbb{P}(t \mid Y = 1) + (1 - \alpha) \, \mathbb{P}(t \mid Y = 0)$. -/
theorem measureReal_eq_labelProbOne_mul_cond_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Fin 2} (hY : Measurable Y) (t : Set Ω) :
    μ.real t =
      labelProbOne μ Y * (μ[|Y ⁻¹' {1}]).real t +
        (1 - labelProbOne μ Y) * (μ[|Y ⁻¹' {0}]).real t := by
  have hs : MeasurableSet (Y ⁻¹' {(1 : Fin 2)}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton 1)
  have htot := cond_add_cond_compl_eq (t := t) hs μ
  rw [preimage_one_compl Y] at htot
  have hreal := congrArg ENNReal.toReal htot
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, measureReal_preimage_zero_eq_one_sub μ hY, ← labelProbOne_def] at hreal
  linarith

/-- Subgroup total probability identity $\beta = \alpha \eta + (1 - \alpha) \gamma$. -/
theorem groupProbA_eq_labelProbOne_mul_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Fin 2} (hY : Measurable Y) (Z : Ω → SensitiveGroup) :
    groupProbA μ Z =
      labelProbOne μ Y * condGroupProbOne μ Y Z +
        (1 - labelProbOne μ Y) * condGroupProbZero μ Y Z := by
  simpa [groupProbA_def, condGroupProbOne_def, condGroupProbZero_def] using
    measureReal_eq_labelProbOne_mul_cond_add μ hY (Z ⁻¹' {.a})

/-- Unconditional feature distribution $P = X_* \mu$. -/
noncomputable def featureDist (μ : Measure Ω) (X : Ω → 𝒳) : Measure 𝒳 :=
  Measure.map X μ

theorem featureDist_def (μ : Measure Ω) (X : Ω → 𝒳) :
    featureDist μ X = Measure.map X μ := by rfl

/-- The unconditional feature distribution $P = X_* \mu$ is a probability measure. -/
theorem isProbabilityMeasure_featureDist (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) :
    IsProbabilityMeasure (featureDist μ X) :=
  ⟨by rw [featureDist_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Class-conditional feature distribution $P_y = X_* (\mu[\cdot \mid Y = y])$. -/
noncomputable def classCondDist (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (y : Fin 2) : Measure 𝒳 :=
  Measure.map X (μ[|Y ⁻¹' {y}])

theorem classCondDist_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2) (y : Fin 2) :
    classCondDist μ X Y y = Measure.map X (μ[|Y ⁻¹' {y}]) := by rfl

/-- When $\mu(Y = y) \neq 0$, the class-conditional feature distribution $P_y$ is a probability
measure. -/
theorem isProbabilityMeasure_classCondDist (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} {y : Fin 2}
    (hy : μ (Y ⁻¹' {y}) ≠ 0) :
    IsProbabilityMeasure (classCondDist μ X Y y) := by
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {y}]) := cond_isProbabilityMeasure hy
  exact ⟨by
    rw [classCondDist_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩

@[simp, grind =]
theorem classCondDist_real_preimage (μ : Measure Ω) {X : Ω → 𝒳} (hX : Measurable X)
    (Y : Ω → Fin 2) (y : Fin 2) {f : 𝒳 → Fin 2} (hf : Measurable f) (y' : Fin 2) :
    (classCondDist μ X Y y).real (f ⁻¹' {y'}) =
      (μ[|Y ⁻¹' {y}]).real {ω | f (X ω) = y'} := by
  have hS : MeasurableSet (f ⁻¹' {y'}) :=
    hf (MeasurableSingletonClass.measurableSet_singleton y')
  rw [classCondDist_def, measureReal_def, Measure.map_apply hX hS]
  rfl

/-- Subgroup-and-class conditional feature distribution
$P_y^z = X_* (\mu[\cdot \mid Y = y, Z = z])$. -/
noncomputable def groupClassCondDist (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (y : Fin 2) (z : SensitiveGroup) : Measure 𝒳 :=
  Measure.map X (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {z}])

theorem groupClassCondDist_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (y : Fin 2) (z : SensitiveGroup) :
    groupClassCondDist μ X Y Z y z = Measure.map X (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {z}]) := by rfl

/-- When $\mu(Y = y, Z = z) \neq 0$, the subgroup-class conditional feature distribution $P_y^z$
is a probability measure. -/
theorem isProbabilityMeasure_groupClassCondDist (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} {Z : Ω → SensitiveGroup}
    {y : Fin 2} {z : SensitiveGroup} (hyz : μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0) :
    IsProbabilityMeasure (groupClassCondDist μ X Y Z y z) := by
  have : IsProbabilityMeasure (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {z}]) := cond_isProbabilityMeasure hyz
  exact ⟨by
    rw [groupClassCondDist_def, Measure.map_apply hX MeasurableSet.univ, preimage_univ,
      measure_univ]⟩

@[simp, grind =]
theorem groupClassCondDist_real_preimage (μ : Measure Ω) {X : Ω → 𝒳} (hX : Measurable X)
    (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup) (y : Fin 2) (z : SensitiveGroup)
    {f : 𝒳 → Fin 2} (hf : Measurable f) (y' : Fin 2) :
    (groupClassCondDist μ X Y Z y z).real (f ⁻¹' {y'}) =
      (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {z}]).real {ω | f (X ω) = y'} := by
  have hS : MeasurableSet (f ⁻¹' {y'}) :=
    hf (MeasurableSingletonClass.measurableSet_singleton y')
  rw [groupClassCondDist_def, measureReal_def, Measure.map_apply hX hS]
  rfl

end DistributionalQuantities

/-! ### Approximate and Perfect Equalized Odds (Definition 1) -/

section EqualizedOdds

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- Equalized-odds disparity $\Delta_{\mathrm{EO}}(f) = \max_{y \in \{0, 1\}}
|\mathbb{P}(f(X) = 1 \mid Z = a, Y = y) - \mathbb{P}(f(X) = 1 \mid Z = b, Y = y)|$
(Definition 1). -/
noncomputable def eoDisparity (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (f : 𝒳 → Fin 2) : ℝ :=
  max
    |(μ[|Z ⁻¹' {.a} ∩ Y ⁻¹' {0}]).real {ω | f (X ω) = 1} -
      (μ[|Z ⁻¹' {.b} ∩ Y ⁻¹' {0}]).real {ω | f (X ω) = 1}|
    |(μ[|Z ⁻¹' {.a} ∩ Y ⁻¹' {1}]).real {ω | f (X ω) = 1} -
      (μ[|Z ⁻¹' {.b} ∩ Y ⁻¹' {1}]).real {ω | f (X ω) = 1}|

theorem eoDisparity_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (f : 𝒳 → Fin 2) :
    eoDisparity μ X Y Z f =
      max
        |(μ[|Z ⁻¹' {.a} ∩ Y ⁻¹' {0}]).real {ω | f (X ω) = 1} -
          (μ[|Z ⁻¹' {.b} ∩ Y ⁻¹' {0}]).real {ω | f (X ω) = 1}|
        |(μ[|Z ⁻¹' {.a} ∩ Y ⁻¹' {1}]).real {ω | f (X ω) = 1} -
          (μ[|Z ⁻¹' {.b} ∩ Y ⁻¹' {1}]).real {ω | f (X ω) = 1}| := by rfl

@[simp]
theorem eoDisparity_nonneg (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (f : 𝒳 → Fin 2) :
    0 ≤ eoDisparity μ X Y Z f :=
  le_max_of_le_left (abs_nonneg _)

/-- Representation of $\Delta_{\mathrm{EO}}(f)$ via the subgroup-class conditional distributions
$P_y^a$ and $P_y^b$. -/
theorem eoDisparity_eq_max_groupClassCondDist [MeasurableSpace 𝒳] (μ : Measure Ω)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → Fin 2) (Z : Ω → SensitiveGroup)
    {f : 𝒳 → Fin 2} (hf : Measurable f) :
    eoDisparity μ X Y Z f =
      max
        |(groupClassCondDist μ X Y Z 0 .a).real (f ⁻¹' {1}) -
          (groupClassCondDist μ X Y Z 0 .b).real (f ⁻¹' {1})|
        |(groupClassCondDist μ X Y Z 1 .a).real (f ⁻¹' {1}) -
          (groupClassCondDist μ X Y Z 1 .b).real (f ⁻¹' {1})| := by
  simp only [eoDisparity_def, groupClassCondDist_real_preimage μ hX Y Z _ _ hf,
    Set.inter_comm (Z ⁻¹' _)]

/-- A binary classifier $f$ satisfies $\epsilon_{\mathrm{EO}}$-Equalized Odds if
$\Delta_{\mathrm{EO}}(f) \le \epsilon_{\mathrm{EO}}$ (Definition 1). -/
def SatisfiesEqualizedOdds (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (f : 𝒳 → Fin 2) (εEO : ℝ) : Prop :=
  eoDisparity μ X Y Z f ≤ εEO

theorem satisfiesEqualizedOdds_def (μ : Measure Ω) (X : Ω → 𝒳) (Y : Ω → Fin 2)
    (Z : Ω → SensitiveGroup) (f : 𝒳 → Fin 2) (εEO : ℝ) :
    SatisfiesEqualizedOdds μ X Y Z f εEO = (eoDisparity μ X Y Z f ≤ εEO) := by rfl

@[simp, grind =]
theorem satisfiesEqualizedOdds_iff {μ : Measure Ω} {X : Ω → 𝒳} {Y : Ω → Fin 2}
    {Z : Ω → SensitiveGroup} {f : 𝒳 → Fin 2} {εEO : ℝ} :
    SatisfiesEqualizedOdds μ X Y Z f εEO ↔
      ∀ y : Fin 2,
        |(μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} -
          (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1}| ≤ εEO := by
  rw [satisfiesEqualizedOdds_def, eoDisparity_def, max_le_iff, Fin.forall_fin_two]
  simp only [Set.inter_comm (Z ⁻¹' _)]

/-- Monotonicity of $\epsilon_{\mathrm{EO}}$-Equalized Odds in the fairness budget
$\epsilon_{\mathrm{EO}}$. -/
theorem SatisfiesEqualizedOdds.mono {μ : Measure Ω} {X : Ω → 𝒳} {Y : Ω → Fin 2}
    {Z : Ω → SensitiveGroup} {f : 𝒳 → Fin 2} {ε₁ ε₂ : ℝ}
    (h : SatisfiesEqualizedOdds μ X Y Z f ε₁) (hε : ε₁ ≤ ε₂) :
    SatisfiesEqualizedOdds μ X Y Z f ε₂ :=
  le_trans h hε

/-- Any feasible equalized-odds budget $\epsilon_{\mathrm{EO}}$ is nonnegative. -/
theorem SatisfiesEqualizedOdds.nonneg {μ : Measure Ω} {X : Ω → 𝒳} {Y : Ω → Fin 2}
    {Z : Ω → SensitiveGroup} {f : 𝒳 → Fin 2} {εEO : ℝ}
    (h : SatisfiesEqualizedOdds μ X Y Z f εEO) :
    0 ≤ εEO :=
  (eoDisparity_nonneg μ X Y Z f).trans h

/-- Under $\epsilon_{\mathrm{EO}}$-Equalized Odds, for each $y \in \{0, 1\}$,
$|\mathbb{P}(f(X) = 1 \mid Y = y, Z = a) - \mathbb{P}(f(X) = 1 \mid Y = y, Z = b)| \le
\epsilon_{\mathrm{EO}}$. -/
theorem SatisfiesEqualizedOdds.abs_sub_le {μ : Measure Ω} {X : Ω → 𝒳} {Y : Ω → Fin 2}
    {Z : Ω → SensitiveGroup} {f : 𝒳 → Fin 2} {εEO : ℝ}
    (h : SatisfiesEqualizedOdds μ X Y Z f εEO) (y : Fin 2) :
    |(μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} -
      (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1}| ≤ εEO :=
  satisfiesEqualizedOdds_iff.mp h y

/-- Perfect equalized odds ($\epsilon_{\mathrm{EO}} = 0$) holds if and only if
$\mathbb{P}(f(X) = 1 \mid Y = y, Z = a) = \mathbb{P}(f(X) = 1 \mid Y = y, Z = b)$ for each
$y \in \{0, 1\}$. -/
theorem satisfiesEqualizedOdds_zero_iff {μ : Measure Ω} {X : Ω → 𝒳} {Y : Ω → Fin 2}
    {Z : Ω → SensitiveGroup} {f : 𝒳 → Fin 2} :
    SatisfiesEqualizedOdds μ X Y Z f 0 ↔
      ∀ y : Fin 2,
        (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} =
          (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} := by
  rw [satisfiesEqualizedOdds_iff]
  refine forall_congr' fun y ↦ ?_
  rw [abs_nonpos_iff, sub_eq_zero]

/-- **Perfect Equalized Odds as Conditional Independence** (Section II, line 120):
when all four subgroup-class cells $(Y = y, Z = z)$ have positive probability,
$\epsilon_{\mathrm{EO}} = 0$ holds if and only if $f(X)$ and $Z$ are conditionally independent
given $Y = y$ for each $y \in \{0, 1\}$ (the Markov chain $f(X) \to Y \to Z$). -/
theorem satisfiesEqualizedOdds_zero_iff_indepFun [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2} (hY : Measurable Y)
    {Z : Ω → SensitiveGroup} (hZ : Measurable Z) {f : 𝒳 → Fin 2} (hf : Measurable f)
    (hpos : ∀ (y : Fin 2) (z : SensitiveGroup), μ (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) ≠ 0) :
    SatisfiesEqualizedOdds μ X Y Z f 0 ↔
      ∀ y : Fin 2, IndepFun (f ∘ X) Z (μ[|Y ⁻¹' {y}]) := by
  rw [satisfiesEqualizedOdds_zero_iff]
  refine forall_congr' fun y ↦ ?_
  have hYy : MeasurableSet (Y ⁻¹' {y}) :=
    hY (MeasurableSingletonClass.measurableSet_singleton y)
  have hZa : MeasurableSet (Z ⁻¹' {SensitiveGroup.a}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.a)
  have hZb : MeasurableSet (Z ⁻¹' {SensitiveGroup.b}) :=
    hZ (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.b)
  have hy_ne : μ (Y ⁻¹' {y}) ≠ 0 :=
    fun h ↦ hpos y .a (measure_mono_null Set.inter_subset_left h)
  set ν := μ[|Y ⁻¹' {y}]
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hy_ne
  have hν_Za : ν (Z ⁻¹' {.a}) ≠ 0 := by
    intro h0
    have hmul := cond_mul_eq_inter hYy (Z ⁻¹' {.a}) μ
    rw [show μ[|Y ⁻¹' {y}] = ν from rfl, h0, zero_mul] at hmul
    exact hpos y .a hmul.symm
  have hν_Zb : ν (Z ⁻¹' {.b}) ≠ 0 := by
    intro h0
    have hmul := cond_mul_eq_inter hYy (Z ⁻¹' {.b}) μ
    rw [show μ[|Y ⁻¹' {y}] = ν from rfl, h0, zero_mul] at hmul
    exact hpos y .b hmul.symm
  have hν_cond_a : ν[|Z ⁻¹' {.a}] = μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}] :=
    cond_cond_eq_cond_inter hYy hZa μ
  have hν_cond_b : ν[|Z ⁻¹' {.b}] = μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}] :=
    cond_cond_eq_cond_inter hYy hZb μ
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro heq s t _ _
    have h1_real :
        ν.real ((f ∘ X) ⁻¹' {1} ∩ Z ⁻¹' {.a}) =
          ν.real ((f ∘ X) ⁻¹' {1}) * ν.real (Z ⁻¹' {.a}) := by
      have htot := cond_add_cond_compl_eq (t := (f ∘ X) ⁻¹' {(1 : Fin 2)}) hZa ν
      rw [SensitiveGroup.preimage_a_compl Z, hν_cond_a, hν_cond_b] at htot
      have hreal := congrArg ENNReal.toReal htot
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
      have hb_compl : ν.real (Z ⁻¹' {.b}) = 1 - ν.real (Z ⁻¹' {.a}) := by
        rw [← SensitiveGroup.preimage_a_compl Z, measureReal_compl hZa, probReal_univ]
      have hpa : ν.real (Z ⁻¹' {.a}) * (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}]).real ((f ∘ X) ⁻¹' {1}) =
          ν.real (Z ⁻¹' {.a} ∩ (f ∘ X) ⁻¹' {1}) := by
        rw [← hν_cond_a, measureReal_mul_cond_real ν hZa]
      have hset : ((f ∘ X) ⁻¹' {(1 : Fin 2)} : Set Ω) = {ω | f (X ω) = 1} := rfl
      rw [← measureReal_def, ← measureReal_def, ← measureReal_def, ← measureReal_def,
        ← measureReal_def, hb_compl, hset, heq] at hreal
      have hp : (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} =
          ν.real {ω | f (X ω) = 1} := by linarith
      rw [Set.inter_comm, ← hpa, hset, heq, hp, mul_comm]
    have hpt_real (y' : Fin 2) (z : SensitiveGroup) :
        ν.real ((f ∘ X) ⁻¹' {y'} ∩ Z ⁻¹' {z}) =
          ν.real ((f ∘ X) ⁻¹' {y'}) * ν.real (Z ⁻¹' {z}) := by
      have hF1 : MeasurableSet ((f ∘ X) ⁻¹' {(1 : Fin 2)}) :=
        (hf.comp hX) (MeasurableSingletonClass.measurableSet_singleton 1)
      have hcomplF : ν.real ((f ∘ X) ⁻¹' {0}) = 1 - ν.real ((f ∘ X) ⁻¹' {1}) := by
        rw [← preimage_one_compl (f ∘ X), measureReal_compl hF1, probReal_univ]
      have hcomplZ : ν.real (Z ⁻¹' {.b}) = 1 - ν.real (Z ⁻¹' {.a}) := by
        rw [← SensitiveGroup.preimage_a_compl Z, measureReal_compl hZa, probReal_univ]
      have hsplitZ (A : Set Ω) :
          ν.real (A ∩ Z ⁻¹' {.a}) + ν.real (A ∩ Z ⁻¹' {.b}) = ν.real A := by
        rw [← SensitiveGroup.preimage_a_compl Z, ← Set.sdiff_eq,
          measureReal_inter_add_sdiff hZa]
      have hsplitF (B : Set Ω) :
          ν.real ((f ∘ X) ⁻¹' {1} ∩ B) + ν.real ((f ∘ X) ⁻¹' {0} ∩ B) = ν.real B := by
        rw [Set.inter_comm ((f ∘ X) ⁻¹' {1}), Set.inter_comm ((f ∘ X) ⁻¹' {0}),
          ← preimage_one_compl (f ∘ X), ← Set.sdiff_eq, measureReal_inter_add_sdiff hF1]
      have hy' : y' = 0 ∨ y' = 1 := by fin_cases y' <;> simp
      rcases hy' with rfl | rfl <;> cases z
      · have h1 := hsplitF (Z ⁻¹' {.a}); rw [hcomplF]; linarith [h1, h1_real]
      · have h1 := hsplitZ ((f ∘ X) ⁻¹' {1})
        have h2 := hsplitF (Z ⁻¹' {.b})
        rw [hcomplF, hcomplZ]
        linarith [h1, h2, h1_real,
          show (1 - ν.real ((f ∘ X) ⁻¹' {1})) * (1 - ν.real (Z ⁻¹' {.a})) =
            1 - ν.real ((f ∘ X) ⁻¹' {1}) - ν.real (Z ⁻¹' {.a}) +
              ν.real ((f ∘ X) ⁻¹' {1}) * ν.real (Z ⁻¹' {.a}) by ring]
      · exact h1_real
      · have h1 := hsplitZ ((f ∘ X) ⁻¹' {1})
        rw [hcomplZ]
        linarith [h1, h1_real,
          show ν.real ((f ∘ X) ⁻¹' {1}) * (1 - ν.real (Z ⁻¹' {.a})) =
            ν.real ((f ∘ X) ⁻¹' {1}) - ν.real ((f ∘ X) ⁻¹' {1}) * ν.real (Z ⁻¹' {.a}) by ring]
    have hpt (y' : Fin 2) (z : SensitiveGroup) :
        ν ((f ∘ X) ⁻¹' {y'} ∩ Z ⁻¹' {z}) = ν ((f ∘ X) ⁻¹' {y'}) * ν (Z ⁻¹' {z}) := by
      have h := congrArg ENNReal.ofReal (hpt_real y' z)
      rwa [ofReal_measureReal, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal] at h
    have hs_cases : s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Set.univ := by
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    have ht_cases : t = ∅ ∨ t = {.a} ∨ t = {.b} ∨ t = Set.univ := by
      by_cases ha : SensitiveGroup.a ∈ t <;> by_cases hb : SensitiveGroup.b ∈ t
      · right; right; right; ext x; cases x <;> simp [ha, hb]
      · right; left; ext x; cases x <;> simp [ha, hb]
      · right; right; left; ext x; cases x <;> simp [ha, hb]
      · left; ext x; cases x <;> simp [ha, hb]
    rcases hs_cases with rfl | rfl | rfl | rfl <;>
      rcases ht_cases with rfl | rfl | rfl | rfl <;>
      simp [hpt]
  · intro hind
    have ha := hind {1} {.a} (MeasurableSingletonClass.measurableSet_singleton 1)
      (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.a)
    have hb := hind {1} {.b} (MeasurableSingletonClass.measurableSet_singleton 1)
      (MeasurableSingletonClass.measurableSet_singleton SensitiveGroup.b)
    have hca : (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.a}]).real {ω | f (X ω) = 1} =
        ν.real ((f ∘ X) ⁻¹' {1}) := by
      have hmul := measureReal_mul_cond_real ν hZa ((f ∘ X) ⁻¹' {1})
      rw [hν_cond_a] at hmul
      have ha_r := congrArg ENNReal.toReal ha
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
        Set.inter_comm] at ha_r
      have hza_pos : ν.real (Z ⁻¹' {.a}) ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨hν_Za, measure_ne_top _ _⟩
      have hset : ((f ∘ X) ⁻¹' {(1 : Fin 2)} : Set Ω) = {ω | f (X ω) = 1} := rfl
      rw [hset] at hmul ha_r ⊢
      exact mul_left_cancel₀ hza_pos (by linarith)
    have hcb : (μ[|Y ⁻¹' {y} ∩ Z ⁻¹' {.b}]).real {ω | f (X ω) = 1} =
        ν.real ((f ∘ X) ⁻¹' {1}) := by
      have hmul := measureReal_mul_cond_real ν hZb ((f ∘ X) ⁻¹' {1})
      rw [hν_cond_b] at hmul
      have hb_r := congrArg ENNReal.toReal hb
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
        Set.inter_comm] at hb_r
      have hzb_pos : ν.real (Z ⁻¹' {.b}) ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨hν_Zb, measure_ne_top _ _⟩
      have hset : ((f ∘ X) ⁻¹' {(1 : Fin 2)} : Set Ω) = {ω | f (X ω) = 1} := rfl
      rw [hset] at hmul hb_r ⊢
      exact mul_left_cancel₀ hzb_pos (by linarith)
    exact hca.trans hcb.symm

end EqualizedOdds

end Papers.arxiv_2405_07393
