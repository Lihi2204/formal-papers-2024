module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Foundational Distributions, Classifiers, and Fairness Metrics

Formalizes the notation, joint and subgroup probability distributions, classification metrics,
statistical parity gap, prediction-change utility metrics, and high-probability relation $\le_\eta$
from Section II and Definition 2 of Hrad Ghoukasian and Shahab Asoodeh, *Differentially Private
Fair Binary Classifications* (`arXiv:2402.15603v2`, `second_version_arXiv_new_template.tex`).

## Main declarations

- `Papers.arxiv_2402_15603.subgroupEvent`, `Papers.arxiv_2402_15603.marginalY`,
  `Papers.arxiv_2402_15603.marginalX`, `Papers.arxiv_2402_15603.condSubgroup`,
  `Papers.arxiv_2402_15603.condFeatureMarginal`,
  `Papers.arxiv_2402_15603.marginalX_eq_add_condFeatureMarginal`: joint-to-subgroup distributional
  projections and total-probability decomposition.
- `Papers.arxiv_2402_15603.restrictGroup`, `Papers.arxiv_2402_15603.combineDecoupled`,
  `Papers.arxiv_2402_15603.ofDetClassifierOf`, `Papers.arxiv_2402_15603.ofDetClassifier`,
  `Papers.arxiv_2402_15603.ProbLe`: group restrictions, decoupled combinations, and probabilistic
  ordering $\le_\eta$.
- `Papers.arxiv_2402_15603.subPosProb`, `Papers.arxiv_2402_15603.groupPosProb`,
  `Papers.arxiv_2402_15603.statParityGap`, `Papers.arxiv_2402_15603.IsStatParity`,
  `Papers.arxiv_2402_15603.randGroupPosProbOf`, `Papers.arxiv_2402_15603.randStatParityGapOf`,
  `Papers.arxiv_2402_15603.IsRandStatParityOf`, `Papers.arxiv_2402_15603.randGroupPosProb`,
  `Papers.arxiv_2402_15603.randStatParityGap`, `Papers.arxiv_2402_15603.IsRandStatParity`:
  deterministic, general-probability-space, and $U(0, 1)$-randomized statistical parity gaps, with
  conditioning bridges (`cond_posPred_eq_groupPosProb`,
  `cond_rand_posPred_eq_randGroupPosProbOf`).
- `Papers.arxiv_2402_15603.subDisagreeProb`, `Papers.arxiv_2402_15603.totalDisagreeProb`,
  `Papers.arxiv_2402_15603.randSubDisagreeProbOf`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProbOf`,
  `Papers.arxiv_2402_15603.randSubDisagreeProb`,
  `Papers.arxiv_2402_15603.randTotalDisagreeProb`: subgroup and total prediction-change metrics.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section II (`\label{notation_definition}`, lines 236–256): `subgroupEvent`, `marginalY`,
    `marginalX`, `condSubgroup`, `condFeatureMarginal`, `restrictGroup`, `ProbLe` (line 238),
    `statParityGap`, `IsStatParity`, `randStatParityGapOf`, `IsRandStatParityOf`,
    `randStatParityGap`, `IsRandStatParity` (Definition 2,
    lines 247–256).
  - Appendix A (`\label{proofs}`, line 953): `combineDecoupled`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2402_15603

/-! ### Joint and conditional subgroup distributions (Section II) -/

section JointDistribution

variable {X : Type*}

/-- The demographic subgroup event $\{A = a\} \subseteq \mathcal{X} \times \mathrm{Bool} \times
\mathrm{Bool}$ for $a \in \{0, 1\}$. -/
def subgroupEvent (a : Bool) : Set (X × Bool × Bool) :=
  {t | t.2.1 = a}

/-- Unfolding formula for `subgroupEvent`. -/
lemma subgroupEvent_def (a : Bool) :
    subgroupEvent (X := X) a = {t | t.2.1 = a} := by
  rfl

/-- Membership characterization for `subgroupEvent`. -/
@[simp, grind =]
lemma mem_subgroupEvent_iff {t : X × Bool × Bool} {a : Bool} :
    t ∈ subgroupEvent (X := X) a ↔ t.2.1 = a := by
  exact Iff.rfl

/-- The two subgroup events $\{A = 0\}$ and $\{A = 1\}$ partition $\mathcal{X} \times \mathrm{Bool}
\times \mathrm{Bool}$ and are complements. -/
lemma subgroupEvent_true_eq_compl :
    (subgroupEvent (X := X) true) = (subgroupEvent (X := X) false)ᶜ := by
  ext t
  simp

variable [MeasurableSpace X]

/-- Marginal distribution $\mu(Y)$ of the binary target label $Y \in \{0, 1\}$ from a joint
distribution $\mu$ over $T = (X, A, Y) \in \mathcal{X} \times \mathrm{Bool} \times
\mathrm{Bool}$. -/
noncomputable def marginalY (μ : Measure (X × Bool × Bool)) : Measure Bool :=
  μ.map (fun t ↦ t.2.2)

/-- Unfolding formula for `marginalY`. -/
lemma marginalY_def (μ : Measure (X × Bool × Bool)) :
    marginalY μ = μ.map (fun t ↦ t.2.2) := by
  rfl

/-- Marginal distribution $\mu^X$ of the non-sensitive feature vector $X \in \mathcal{X}$ from a
joint distribution $\mu$ over $T = (X, A, Y)$. -/
noncomputable def marginalX (μ : Measure (X × Bool × Bool)) : Measure X :=
  μ.map Prod.fst

/-- Unfolding formula for `marginalX`. -/
lemma marginalX_def (μ : Measure (X × Bool × Bool)) :
    marginalX μ = μ.map Prod.fst := by
  rfl

/-- The subgroup event $\{A = a\}$ is measurable. -/
lemma measurableSet_subgroupEvent (a : Bool) :
    MeasurableSet (subgroupEvent (X := X) a) :=
  (measurable_fst.comp measurable_snd) (MeasurableSet.singleton a)

/-- Conditional distribution $\mu_a$ of $(X, Y)$ given $A = a$ from a joint distribution $\mu$ over
$T = (X, A, Y)$. -/
noncomputable def condSubgroup (μ : Measure (X × Bool × Bool)) (a : Bool) : Measure (X × Bool) :=
  (ProbabilityTheory.cond μ (subgroupEvent (X := X) a)).map (fun t ↦ (t.1, t.2.2))

/-- Unfolding formula for `condSubgroup`. -/
lemma condSubgroup_def (μ : Measure (X × Bool × Bool)) (a : Bool) :
    condSubgroup μ a =
      (ProbabilityTheory.cond μ (subgroupEvent (X := X) a)).map (fun t ↦ (t.1, t.2.2)) := by
  rfl

/-- Conditional marginal distribution $\mu^X_a$ of the feature vector $X$ given $A = a$. -/
noncomputable def condFeatureMarginal (μ : Measure (X × Bool × Bool)) (a : Bool) : Measure X :=
  (condSubgroup μ a).map Prod.fst

/-- Unfolding formula for `condFeatureMarginal`. -/
lemma condFeatureMarginal_def (μ : Measure (X × Bool × Bool)) (a : Bool) :
    condFeatureMarginal μ a = (condSubgroup μ a).map Prod.fst := by
  rfl

/-- Direct pushforward characterization of $\mu^X_a$ from the conditioned joint distribution. -/
lemma condFeatureMarginal_eq_map (μ : Measure (X × Bool × Bool)) (a : Bool) :
    condFeatureMarginal μ a =
      (ProbabilityTheory.cond μ (subgroupEvent (X := X) a)).map Prod.fst := by
  rw [condFeatureMarginal_def, condSubgroup_def]
  exact Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- If $\mu$ is a probability measure and $\mu(A = a) \neq 0$, then $\mu_a$ is a probability
measure on $\mathcal{X} \times \mathrm{Bool}$. -/
theorem isProbabilityMeasure_condSubgroup (μ : Measure (X × Bool × Bool)) [IsProbabilityMeasure μ]
    {a : Bool} (ha : μ (subgroupEvent (X := X) a) ≠ 0) :
    IsProbabilityMeasure (condSubgroup μ a) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (subgroupEvent (X := X) a)) :=
    cond_isProbabilityMeasure ha
  rw [condSubgroup_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable).mpr inferInstance

/-- If $\mu$ is a probability measure and $\mu(A = a) \neq 0$, then $\mu^X_a$ is a probability
measure on $\mathcal{X}$. -/
theorem isProbabilityMeasure_condFeatureMarginal (μ : Measure (X × Bool × Bool))
    [IsProbabilityMeasure μ] {a : Bool} (ha : μ (subgroupEvent (X := X) a) ≠ 0) :
    IsProbabilityMeasure (condFeatureMarginal μ a) := by
  have _ : IsProbabilityMeasure (condSubgroup μ a) := isProbabilityMeasure_condSubgroup μ ha
  rw [condFeatureMarginal_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance

/-- Law of total probability decomposing $\mu^X$ into subgroup feature marginals:
$\mu^X = \mu(A = 0) \cdot \mu^X_0 + \mu(A = 1) \cdot \mu^X_1$. -/
theorem marginalX_eq_add_condFeatureMarginal (μ : Measure (X × Bool × Bool)) [IsFiniteMeasure μ] :
    marginalX μ =
      μ (subgroupEvent (X := X) false) • condFeatureMarginal μ false +
        μ (subgroupEvent (X := X) true) • condFeatureMarginal μ true := by
  have hsum :
      μ (subgroupEvent (X := X) false) •
          ProbabilityTheory.cond μ (subgroupEvent (X := X) false) +
        μ (subgroupEvent (X := X) true) •
          ProbabilityTheory.cond μ (subgroupEvent (X := X) true) = μ := by
    have hA := ProbabilityTheory.sum_meas_smul_cond_fiber (μ := μ)
      (X := fun t : X × Bool × Bool ↦ t.2.1) (measurable_fst.comp measurable_snd)
    rw [Fintype.sum_bool, add_comm] at hA
    exact hA
  rw [marginalX_def, condFeatureMarginal_eq_map, condFeatureMarginal_eq_map,
    ← Measure.map_smul (μ (subgroupEvent (X := X) false)) measurable_fst.aemeasurable,
    ← Measure.map_smul (μ (subgroupEvent (X := X) true)) measurable_fst.aemeasurable,
    ← Measure.map_add _ _ measurable_fst, hsum]

end JointDistribution

/-! ### Group-aware classifiers, decoupled combinations, and probabilistic inequalities -/

section ClassifiersAndProbLe

variable {X : Type*}

/-- Restriction $h_a(\cdot) := h(\cdot, a)$ of a group-aware binary classifier
$h : \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ to demographic subgroup $A = a$. -/
def restrictGroup (h : X × Bool → Bool) (a : Bool) : X → Bool :=
  fun x ↦ h (x, a)

/-- Unfolding formula for `restrictGroup`. -/
lemma restrictGroup_def (h : X × Bool → Bool) (a : Bool) :
    restrictGroup h a = fun x ↦ h (x, a) := by
  rfl

/-- Pointwise evaluation of `restrictGroup`. -/
@[simp, grind =]
lemma restrictGroup_apply (h : X × Bool → Bool) (a : Bool) (x : X) :
    restrictGroup h a x = h (x, a) := by
  rfl

/-- Group-aware classifier $h^* : \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ formed by
combining two decoupled subgroup classifiers $h_0^*, h_1^* : \mathcal{X} \to \mathrm{Bool}$ via
$h^*(x, 0) = h_0^*(x)$ and $h^*(x, 1) = h_1^*(x)$ (Appendix A, proof of Proposition 1). -/
def combineDecoupled (h₀ h₁ : X → Bool) : X × Bool → Bool :=
  fun xa ↦ if xa.2 then h₁ xa.1 else h₀ xa.1

/-- Unfolding formula for `combineDecoupled`. -/
lemma combineDecoupled_def (h₀ h₁ : X → Bool) :
    combineDecoupled h₀ h₁ = fun xa ↦ if xa.2 then h₁ xa.1 else h₀ xa.1 := by
  rfl

/-- Pointwise evaluation of `combineDecoupled`. -/
@[simp, grind =]
lemma combineDecoupled_apply (h₀ h₁ : X → Bool) (x : X) (a : Bool) :
    combineDecoupled h₀ h₁ (x, a) = if a then h₁ x else h₀ x := by
  rfl

/-- Restricting `combineDecoupled h₀ h₁` to $A = 0$ (`false`) recovers $h_0$. -/
@[simp]
lemma restrictGroup_combineDecoupled_false (h₀ h₁ : X → Bool) :
    restrictGroup (combineDecoupled h₀ h₁) false = h₀ := by
  rfl

/-- Restricting `combineDecoupled h₀ h₁` to $A = 1$ (`true`) recovers $h_1$. -/
@[simp]
lemma restrictGroup_combineDecoupled_true (h₀ h₁ : X → Bool) :
    restrictGroup (combineDecoupled h₀ h₁) true = h₁ := by
  rfl

/-- Combining the $A = 0$ and $A = 1$ restrictions of $h$ recovers $h$. -/
@[simp]
lemma combineDecoupled_restrictGroup (h : X × Bool → Bool) :
    combineDecoupled (restrictGroup h false) (restrictGroup h true) = h := by
  ext ⟨x, a⟩
  cases a <;> simp

/-- Embedding of a deterministic group-aware classifier $h : \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ as a seed-independent randomized classifier $\Omega \to \mathcal{X} \times
\mathrm{Bool} \to \mathrm{Bool}$. -/
def ofDetClassifierOf {Ω : Type*} (h : X × Bool → Bool) : Ω → X × Bool → Bool :=
  fun _ xa ↦ h xa

/-- Unfolding formula for `ofDetClassifierOf`. -/
lemma ofDetClassifierOf_def {Ω : Type*} (h : X × Bool → Bool) :
    ofDetClassifierOf (Ω := Ω) h = fun _ xa ↦ h xa := by
  rfl

/-- Pointwise evaluation of `ofDetClassifierOf`. -/
@[simp, grind =]
lemma ofDetClassifierOf_apply {Ω : Type*} (h : X × Bool → Bool) (ω : Ω) (xa : X × Bool) :
    ofDetClassifierOf h ω xa = h xa := by
  rfl

/-- Embedding of a deterministic group-aware classifier $h : \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ as a seed-independent randomized classifier $\mathbb{R} \to \mathcal{X} \times
\mathrm{Bool} \to \mathrm{Bool}$. -/
def ofDetClassifier (h : X × Bool → Bool) : ℝ → X × Bool → Bool :=
  ofDetClassifierOf h

/-- Unfolding formula for `ofDetClassifier`. -/
lemma ofDetClassifier_def (h : X × Bool → Bool) :
    ofDetClassifier h = fun _ xa ↦ h xa := by
  rfl

/-- Pointwise evaluation of `ofDetClassifier`. -/
@[simp, grind =]
lemma ofDetClassifier_apply (h : X × Bool → Bool) (s : ℝ) (xa : X × Bool) :
    ofDetClassifier h s xa = h xa := by
  rfl

/-- The probabilistic inequality $X \le_\eta Y$ on a probability space $(\Omega, \mathbb{P})$,
denoting the statement $\mathbb{P}(X > Y) \le \eta$ (Section II, line 238). -/
def ProbLe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : ℝ) (X Y : Ω → ℝ) : Prop :=
  P.real {ω | Y ω < X ω} ≤ η

/-- Unfolding formula for `ProbLe`. -/
lemma probLe_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : ℝ) (X Y : Ω → ℝ) :
    ProbLe P η X Y = (P.real {ω | Y ω < X ω} ≤ η) := by
  rfl

/-- Characterization of `ProbLe`. -/
@[simp, grind =]
lemma probLe_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : ℝ) (X Y : Ω → ℝ) :
    ProbLe P η X Y ↔ P.real {ω | Y ω < X ω} ≤ η := by
  exact Iff.rfl

/-- If $X(\omega) \le X'(\omega)$ and $Y'(\omega) \le Y(\omega)$ pointwise and $X' \le_\eta Y'$,
then $X \le_\eta Y$. -/
lemma ProbLe.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {η η' : ℝ} {X X' Y Y' : Ω → ℝ} (h : ProbLe P η X' Y')
    (hX : ∀ ω, X ω ≤ X' ω) (hY : ∀ ω, Y' ω ≤ Y ω) (hη : η ≤ η') :
    ProbLe P η' X Y := by
  rw [probLe_iff] at h ⊢
  refine (measureReal_mono fun ω hω ↦ ?_).trans (h.trans hη)
  exact lt_of_le_of_lt (hY ω) (lt_of_lt_of_le hω (hX ω))

/-- A deterministic pointwise inequality $X(\omega) \le Y(\omega)$ implies $X \le_\eta Y$ for
every $\eta \ge 0$. -/
lemma probLe_of_forall_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {η : ℝ} (hη : 0 ≤ η) {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    ProbLe P η X Y := by
  rw [probLe_iff]
  have hemp : {ω | Y ω < X ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ not_le.mpr hω (hXY ω)
  rw [hemp, measureReal_empty]
  exact hη

end ClassifiersAndProbLe

/-! ### Statistical parity gap and subgroup prediction-change metrics (Definition 2) -/

section StatisticalParityAndUtility

variable {X : Type*} [MeasurableSpace X]

/-- Positive-prediction probability $\mathbb{P}_{\mu^X_a}(h_a(X) = 1)$ of a subgroup classifier
$h_a : \mathcal{X} \to \mathrm{Bool}$ under subgroup feature distribution $\mu^X_a$. -/
noncomputable def subPosProb (μa : Measure X) (ha : X → Bool) : ℝ :=
  μa.real {x : X | ha x = true}

/-- Unfolding formula for `subPosProb`. -/
lemma subPosProb_def (μa : Measure X) (ha : X → Bool) :
    subPosProb μa ha = μa.real {x : X | ha x = true} := by
  rfl

/-- Positive-prediction probability $\mu_a(\hat{Y} = 1) = \mathbb{P}_{\mu^X_a}(\hat{h}(X, a) = 1)$
of a group-aware classifier $\hat{h} : \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ on
subgroup $A = a$. -/
noncomputable def groupPosProb (μa : Measure X) (h : X × Bool → Bool) (a : Bool) : ℝ :=
  subPosProb μa (restrictGroup h a)

/-- Unfolding formula for `groupPosProb`. -/
lemma groupPosProb_def (μa : Measure X) (h : X × Bool → Bool) (a : Bool) :
    groupPosProb μa h a = subPosProb μa (restrictGroup h a) := by
  rfl

/-- Statistical parity gap $\Delta_{SP}(\hat{h}) := |\mu_0(\hat{Y} = 1) - \mu_1(\hat{Y} = 1)|$ of a
deterministic group-aware binary classifier $\hat{h} : \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ (Definition 2). -/
noncomputable def statParityGap (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) : ℝ :=
  |groupPosProb μ₀ h false - groupPosProb μ₁ h true|

/-- Unfolding formula for `statParityGap`. -/
lemma statParityGap_def (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) :
    statParityGap μ₀ μ₁ h = |groupPosProb μ₀ h false - groupPosProb μ₁ h true| := by
  rfl

/-- The statistical parity gap $\Delta_{SP}(\hat{h})$ is always nonnegative. -/
lemma statParityGap_nonneg (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) :
    0 ≤ statParityGap μ₀ μ₁ h := abs_nonneg _

/-- A deterministic group-aware binary classifier $\hat{h}$ satisfies $\gamma$-statistical parity
if $\Delta_{SP}(\hat{h}) \le \gamma$ (Definition 2). -/
def IsStatParity (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) (γ : ℝ) : Prop :=
  statParityGap μ₀ μ₁ h ≤ γ

/-- Unfolding formula for `IsStatParity`. -/
lemma isStatParity_def (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) (γ : ℝ) :
    IsStatParity μ₀ μ₁ h γ = (statParityGap μ₀ μ₁ h ≤ γ) := by
  rfl

/-- Characterization of `IsStatParity`. -/
@[simp, grind =]
lemma isStatParity_iff (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) (γ : ℝ) :
    IsStatParity μ₀ μ₁ h γ ↔ statParityGap μ₀ μ₁ h ≤ γ := by
  exact Iff.rfl

/-- Subgroup prediction-change (disagreement) probability $\mathbb{P}_{\mu^X_a}(\hat{h}_a(X) \neq
h_a^*(X))$ between two subgroup classifiers $\hat{h}_a, h_a^* : \mathcal{X} \to \mathrm{Bool}$. -/
noncomputable def subDisagreeProb (μa : Measure X) (ha hStar : X → Bool) : ℝ :=
  μa.real {x : X | ha x ≠ hStar x}

/-- Unfolding formula for `subDisagreeProb`. -/
lemma subDisagreeProb_def (μa : Measure X) (ha hStar : X → Bool) :
    subDisagreeProb μa ha hStar = μa.real {x : X | ha x ≠ hStar x} := by
  rfl

/-- Total prediction-change utility metric $\mathbb{P}_{\mu^X_0}(\hat{h}_0(X) \neq h_0^*(X)) +
\mathbb{P}_{\mu^X_1}(\hat{h}_1(X) \neq h_1^*(X))$ across both demographic subgroups. -/
noncomputable def totalDisagreeProb (μ₀ μ₁ : Measure X) (h : X × Bool → Bool)
    (h₀ h₁ : X → Bool) : ℝ :=
  subDisagreeProb μ₀ (restrictGroup h false) h₀ + subDisagreeProb μ₁ (restrictGroup h true) h₁

/-- Unfolding formula for `totalDisagreeProb`. -/
lemma totalDisagreeProb_def (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) (h₀ h₁ : X → Bool) :
    totalDisagreeProb μ₀ μ₁ h h₀ h₁ =
      subDisagreeProb μ₀ (restrictGroup h false) h₀ +
        subDisagreeProb μ₁ (restrictGroup h true) h₁ := by
  rfl

/-- Positive-prediction probability $\mathbb{P}_{(X, \omega) \sim \mu^X_a \otimes
\nu}(\hat{h}(\omega, X, a) = 1)$ of a randomized binary classifier
$\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to \mathrm{Bool}$ over an arbitrary
randomness law $\nu$. -/
noncomputable def randGroupPosProbOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μa : Measure X) (h : Ω → X × Bool → Bool) (a : Bool) : ℝ :=
  (μa.prod ν).real {p : X × Ω | h p.2 (p.1, a) = true}

/-- Unfolding formula for `randGroupPosProbOf`. -/
lemma randGroupPosProbOf_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μa : Measure X) (h : Ω → X × Bool → Bool) (a : Bool) :
    randGroupPosProbOf ν μa h a = (μa.prod ν).real {p : X × Ω | h p.2 (p.1, a) = true} := by
  rfl

/-- Statistical parity gap $\Delta_{SP}(\hat{h}) := |\mu_0(\hat{Y} = 1) - \mu_1(\hat{Y} = 1)|$ of a
randomized binary classifier $\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ over an arbitrary randomness law $\nu$. -/
noncomputable def randStatParityGapOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) : ℝ :=
  |randGroupPosProbOf ν μ₀ h false - randGroupPosProbOf ν μ₁ h true|

/-- Unfolding formula for `randStatParityGapOf`. -/
lemma randStatParityGapOf_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) :
    randStatParityGapOf ν μ₀ μ₁ h =
      |randGroupPosProbOf ν μ₀ h false - randGroupPosProbOf ν μ₁ h true| := by
  rfl

/-- `randStatParityGapOf` is always nonnegative. -/
lemma randStatParityGapOf_nonneg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) :
    0 ≤ randStatParityGapOf ν μ₀ μ₁ h := abs_nonneg _

/-- A randomized classifier $\hat{h} : \Omega \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ over $(\Omega, \nu)$ satisfies $\gamma$-statistical parity if
$\Delta_{SP}(\hat{h}) \le \gamma$. -/
def IsRandStatParityOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) (γ : ℝ) : Prop :=
  randStatParityGapOf ν μ₀ μ₁ h ≤ γ

/-- Unfolding formula for `IsRandStatParityOf`. -/
lemma isRandStatParityOf_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) (γ : ℝ) :
    IsRandStatParityOf ν μ₀ μ₁ h γ = (randStatParityGapOf ν μ₀ μ₁ h ≤ γ) := by
  rfl

/-- Characterization of `IsRandStatParityOf`. -/
@[simp, grind =]
lemma isRandStatParityOf_iff {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) (γ : ℝ) :
    IsRandStatParityOf ν μ₀ μ₁ h γ ↔ randStatParityGapOf ν μ₀ μ₁ h ≤ γ := by
  exact Iff.rfl

/-- Subgroup prediction-change probability $\mathbb{P}_{(X, \omega) \sim \mu^X_a \otimes
\nu}(\hat{h}_a(\omega, X) \neq h_a^*(X))$ for a randomized classifier $\hat{h}$ over
$(\Omega, \nu)$. -/
noncomputable def randSubDisagreeProbOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μa : Measure X) (h : Ω → X × Bool → Bool) (hStar : X → Bool) (a : Bool) : ℝ :=
  (μa.prod ν).real {p : X × Ω | h p.2 (p.1, a) ≠ hStar p.1}

/-- Unfolding formula for `randSubDisagreeProbOf`. -/
lemma randSubDisagreeProbOf_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μa : Measure X) (h : Ω → X × Bool → Bool) (hStar : X → Bool) (a : Bool) :
    randSubDisagreeProbOf ν μa h hStar a =
      (μa.prod ν).real {p : X × Ω | h p.2 (p.1, a) ≠ hStar p.1} := by
  rfl

/-- Total prediction-change utility metric across subgroups for a randomized classifier $\hat{h}$
over $(\Omega, \nu)$. -/
noncomputable def randTotalDisagreeProbOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) (h₀ h₁ : X → Bool) : ℝ :=
  randSubDisagreeProbOf ν μ₀ h h₀ false + randSubDisagreeProbOf ν μ₁ h h₁ true

/-- Unfolding formula for `randTotalDisagreeProbOf`. -/
lemma randTotalDisagreeProbOf_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (μ₀ μ₁ : Measure X) (h : Ω → X × Bool → Bool) (h₀ h₁ : X → Bool) :
    randTotalDisagreeProbOf ν μ₀ μ₁ h h₀ h₁ =
      randSubDisagreeProbOf ν μ₀ h h₀ false + randSubDisagreeProbOf ν μ₁ h h₁ true := by
  rfl

/-- Positive-prediction probability $\mathbb{P}_{(X, S) \sim \mu^X_a \otimes U(0, 1)}(\hat{h}(S, X,
a) = 1)$ of a uniform-seed randomized binary classifier $\hat{h} : \mathbb{R} \to \mathcal{X}
\times \mathrm{Bool} \to \mathrm{Bool}$ on subgroup $A = a$. -/
noncomputable def randGroupPosProb (μa : Measure X) (h : ℝ → X × Bool → Bool) (a : Bool) : ℝ :=
  randGroupPosProbOf (TauCeti.Probability.uniformMeasure 0 1) μa h a

/-- Unfolding formula for `randGroupPosProb`. -/
lemma randGroupPosProb_def (μa : Measure X) (h : ℝ → X × Bool → Bool) (a : Bool) :
    randGroupPosProb μa h a =
      (μa.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | h p.2 (p.1, a) = true} := by
  rw [randGroupPosProb, randGroupPosProbOf_def]

/-- Bridge equating `randGroupPosProb` with `randGroupPosProbOf (uniformMeasure 0 1)`. -/
lemma randGroupPosProb_eq_of (μa : Measure X) (h : ℝ → X × Bool → Bool) (a : Bool) :
    randGroupPosProb μa h a =
      randGroupPosProbOf (TauCeti.Probability.uniformMeasure 0 1) μa h a := by
  rfl

/-- Statistical parity gap $\Delta_{SP}(\hat{h}) := |\mu_0(\hat{Y} = 1) - \mu_1(\hat{Y} = 1)|$ of a
randomized binary classifier $\hat{h} : \mathbb{R} \to \mathcal{X} \times \mathrm{Bool} \to
\mathrm{Bool}$ evaluated under independent uniform randomness $S \sim U(0, 1)$ (Definition 2). -/
noncomputable def randStatParityGap (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) : ℝ :=
  |randGroupPosProb μ₀ h false - randGroupPosProb μ₁ h true|

/-- Unfolding formula for `randStatParityGap`. -/
lemma randStatParityGap_def (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) :
    randStatParityGap μ₀ μ₁ h = |randGroupPosProb μ₀ h false - randGroupPosProb μ₁ h true| := by
  rfl

/-- Bridge equating `randStatParityGap` with `randStatParityGapOf (uniformMeasure 0 1)`. -/
lemma randStatParityGap_eq_of (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) :
    randStatParityGap μ₀ μ₁ h =
      randStatParityGapOf (TauCeti.Probability.uniformMeasure 0 1) μ₀ μ₁ h := by
  rw [randStatParityGap_def, randStatParityGapOf_def, randGroupPosProb_eq_of,
    randGroupPosProb_eq_of]

/-- The randomized statistical parity gap is always nonnegative. -/
lemma randStatParityGap_nonneg (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) :
    0 ≤ randStatParityGap μ₀ μ₁ h := abs_nonneg _

/-- A randomized group-aware binary classifier $\hat{h}$ satisfies $\gamma$-statistical parity if
$\Delta_{SP}(\hat{h}) \le \gamma$ (Definition 2). -/
def IsRandStatParity (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) (γ : ℝ) : Prop :=
  randStatParityGap μ₀ μ₁ h ≤ γ

/-- Unfolding formula for `IsRandStatParity`. -/
lemma isRandStatParity_def (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) (γ : ℝ) :
    IsRandStatParity μ₀ μ₁ h γ = (randStatParityGap μ₀ μ₁ h ≤ γ) := by
  rfl

/-- Characterization of `IsRandStatParity`. -/
@[simp, grind =]
lemma isRandStatParity_iff (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool) (γ : ℝ) :
    IsRandStatParity μ₀ μ₁ h γ ↔ randStatParityGap μ₀ μ₁ h ≤ γ := by
  exact Iff.rfl

/-- Subgroup prediction-change probability $\mathbb{P}_{(X, S) \sim \mu^X_a \otimes U(0,
1)}(\hat{h}_a(S, X) \neq h_a^*(X))$ for a randomized classifier $\hat{h}$ relative to a subgroup
classifier $h_a^* : \mathcal{X} \to \mathrm{Bool}$. -/
noncomputable def randSubDisagreeProb (μa : Measure X) (h : ℝ → X × Bool → Bool)
    (hStar : X → Bool) (a : Bool) : ℝ :=
  randSubDisagreeProbOf (TauCeti.Probability.uniformMeasure 0 1) μa h hStar a

/-- Unfolding formula for `randSubDisagreeProb`. -/
lemma randSubDisagreeProb_def (μa : Measure X) (h : ℝ → X × Bool → Bool)
    (hStar : X → Bool) (a : Bool) :
    randSubDisagreeProb μa h hStar a =
      (μa.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : X × ℝ | h p.2 (p.1, a) ≠ hStar p.1} := by
  rw [randSubDisagreeProb, randSubDisagreeProbOf_def]

/-- Total prediction-change utility metric $\mathbb{P}_{\mu^X_0}(\hat{h}_0(X) \neq h_0^*(X)) +
\mathbb{P}_{\mu^X_1}(\hat{h}_1(X) \neq h_1^*(X))$ of a randomized classifier $\hat{h}$ across both
demographic subgroups. -/
noncomputable def randTotalDisagreeProb (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool)
    (h₀ h₁ : X → Bool) : ℝ :=
  randSubDisagreeProb μ₀ h h₀ false + randSubDisagreeProb μ₁ h h₁ true

/-- Unfolding formula for `randTotalDisagreeProb`. -/
lemma randTotalDisagreeProb_def (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool)
    (h₀ h₁ : X → Bool) :
    randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ =
      randSubDisagreeProb μ₀ h h₀ false + randSubDisagreeProb μ₁ h h₁ true := by
  rfl

/-- Bridge equating `randTotalDisagreeProb` with `randTotalDisagreeProbOf (uniformMeasure 0 1)`. -/
lemma randTotalDisagreeProb_eq_of (μ₀ μ₁ : Measure X) (h : ℝ → X × Bool → Bool)
    (h₀ h₁ : X → Bool) :
    randTotalDisagreeProb μ₀ μ₁ h h₀ h₁ =
      randTotalDisagreeProbOf (TauCeti.Probability.uniformMeasure 0 1) μ₀ μ₁ h h₀ h₁ := by
  rw [randTotalDisagreeProb_def, randTotalDisagreeProbOf_def, randSubDisagreeProb,
    randSubDisagreeProb]

/-- Joint-distribution bridge for Definition 2: conditioning the joint law $\mu$ on $\{A = a\}$ and
evaluating the positive-prediction probability $\mu_a(\hat{Y} = 1)$ equals
`groupPosProb (condFeatureMarginal μ a) h a`. -/
theorem cond_posPred_eq_groupPosProb (μ : Measure (X × Bool × Bool))
    (h : X × Bool → Bool) (a : Bool) (hh : Measurable (restrictGroup h a)) :
    (ProbabilityTheory.cond μ (subgroupEvent (X := X) a)).real
        {t : X × Bool × Bool | h (t.1, t.2.1) = true} =
      groupPosProb (condFeatureMarginal μ a) h a := by
  rw [groupPosProb_def, subPosProb_def, condFeatureMarginal_eq_map]
  have hmeas_a : MeasurableSet {x : X | restrictGroup h a x = true} :=
    hh (MeasurableSet.singleton true)
  rw [map_measureReal_apply measurable_fst hmeas_a,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  congr 1
  rw [ProbabilityTheory.cond_apply (measurableSet_subgroupEvent a),
    ProbabilityTheory.cond_apply (measurableSet_subgroupEvent a)]
  congr 2
  ext ⟨x, a', y⟩
  simp only [Set.mem_inter_iff, mem_subgroupEvent_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    restrictGroup_apply]
  exact ⟨fun ⟨ha, hx⟩ ↦ ⟨ha, ha ▸ hx⟩, fun ⟨ha, hx⟩ ↦ ⟨ha, ha.symm ▸ hx⟩⟩

/-- Joint-distribution bridge for Definition 2 (randomized classifiers): conditioning the joint law
$\mu$ on $\{A = a\}$ and pairing with randomness law $\nu$ equates $\mu_a(\hat{Y} = 1)$ with
`randGroupPosProbOf ν (condFeatureMarginal μ a) h a`. -/
theorem cond_rand_posPred_eq_randGroupPosProbOf {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (μ : Measure (X × Bool × Bool))
    (h : Ω → X × Bool → Bool) (a : Bool)
    (hh : Measurable (fun p : X × Ω ↦ h p.2 (p.1, a))) :
    ((ProbabilityTheory.cond μ (subgroupEvent (X := X) a)).prod ν).real
        {p : (X × Bool × Bool) × Ω | h p.2 (p.1.1, p.1.2.1) = true} =
      randGroupPosProbOf ν (condFeatureMarginal μ a) h a := by
  let μa := ProbabilityTheory.cond μ (subgroupEvent (X := X) a)
  let S : Set (X × Ω) := {p : X × Ω | h p.2 (p.1, a) = true}
  have hS : MeasurableSet S := hh (MeasurableSet.singleton true)
  have hprod : (condFeatureMarginal μ a).prod ν =
      (μa.prod ν).map (Prod.map Prod.fst id) := by
    rw [condFeatureMarginal_eq_map, ← Measure.map_prod_map μa ν measurable_fst measurable_id,
      Measure.map_id]
  rw [randGroupPosProbOf_def, hprod,
    map_measureReal_apply (measurable_fst.prodMap measurable_id) hS]
  have hzero : (μa.prod ν) ((subgroupEvent (X := X) a)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    have hμa_compl : μa (subgroupEvent (X := X) a)ᶜ = 0 := by
      dsimp [μa]
      rw [ProbabilityTheory.cond_apply (measurableSet_subgroupEvent a), Set.inter_compl_self,
        measure_empty, mul_zero]
    rw [Measure.prod_prod, hμa_compl, zero_mul]
  let A : Set ((X × Bool × Bool) × Ω) := {p | h p.2 (p.1.1, p.1.2.1) = true}
  let B : Set ((X × Bool × Bool) × Ω) := Prod.map Prod.fst id ⁻¹' S
  let N : Set ((X × Bool × Bool) × Ω) := (subgroupEvent (X := X) a)ᶜ ×ˢ (Set.univ : Set Ω)
  have hAB : A ⊆ B ∪ N := by
    intro ⟨⟨x, a', y⟩, ω⟩ hp
    by_cases ha : a' = a
    · subst ha; exact Or.inl hp
    · exact Or.inr ⟨ha, trivial⟩
  have hBA : B ⊆ A ∪ N := by
    intro ⟨⟨x, a', y⟩, ω⟩ hp
    by_cases ha : a' = a
    · subst ha; exact Or.inl hp
    · exact Or.inr ⟨ha, trivial⟩
  have hle₁ : (μa.prod ν) A ≤ (μa.prod ν) B := by
    calc
      (μa.prod ν) A ≤ (μa.prod ν) (B ∪ N) := measure_mono hAB
      _ ≤ (μa.prod ν) B + (μa.prod ν) N := measure_union_le B N
      _ = (μa.prod ν) B := by rw [hzero, add_zero]
  have hle₂ : (μa.prod ν) B ≤ (μa.prod ν) A := by
    calc
      (μa.prod ν) B ≤ (μa.prod ν) (A ∪ N) := measure_mono hBA
      _ ≤ (μa.prod ν) A + (μa.prod ν) N := measure_union_le A N
      _ = (μa.prod ν) A := by rw [hzero, add_zero]
  change (μa.prod ν).real A = (μa.prod ν).real B
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, le_antisymm hle₁ hle₂]

/-- For a deterministic classifier $h$, `randGroupPosProbOf` over any probability space agrees with
`groupPosProb`. -/
@[simp]
lemma randGroupPosProbOf_ofDetClassifierOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μa : Measure X) (h : X × Bool → Bool) (a : Bool) :
    randGroupPosProbOf ν μa (ofDetClassifierOf h) a = groupPosProb μa h a := by
  rw [randGroupPosProbOf_def, groupPosProb_def, subPosProb_def]
  have hset : {p : X × Ω | ofDetClassifierOf h p.2 (p.1, a) = true} =
      {x : X | restrictGroup h a x = true} ×ˢ (Set.univ : Set Ω) := by
    ext ⟨x, ω⟩; simp
  rw [hset, MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def, probReal_univ, mul_one]

/-- For a deterministic classifier $h$, `randGroupPosProb` agrees with `groupPosProb`. -/
@[simp]
lemma randGroupPosProb_ofDetClassifier (μa : Measure X) (h : X × Bool → Bool) (a : Bool) :
    randGroupPosProb μa (ofDetClassifier h) a = groupPosProb μa h a :=
  randGroupPosProbOf_ofDetClassifierOf (TauCeti.Probability.uniformMeasure 0 1) μa h a

/-- For a deterministic classifier $h$, `randStatParityGap` agrees with `statParityGap`. -/
@[simp]
lemma randStatParityGap_ofDetClassifier (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) :
    randStatParityGap μ₀ μ₁ (ofDetClassifier h) = statParityGap μ₀ μ₁ h := by
  simp [randStatParityGap_def, statParityGap_def]

/-- For a deterministic classifier $h$, `IsRandStatParity` agrees with `IsStatParity`. -/
lemma isRandStatParity_ofDetClassifier_iff (μ₀ μ₁ : Measure X) (h : X × Bool → Bool) (γ : ℝ) :
    IsRandStatParity μ₀ μ₁ (ofDetClassifier h) γ ↔ IsStatParity μ₀ μ₁ h γ := by
  simp [isRandStatParity_iff, isStatParity_iff]

/-- For a deterministic classifier $h$, `randSubDisagreeProbOf` over any probability space agrees
with `subDisagreeProb`. -/
@[simp]
lemma randSubDisagreeProbOf_ofDetClassifierOf {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (μa : Measure X) (h : X × Bool → Bool)
    (hStar : X → Bool) (a : Bool) :
    randSubDisagreeProbOf ν μa (ofDetClassifierOf h) hStar a =
      subDisagreeProb μa (restrictGroup h a) hStar := by
  rw [randSubDisagreeProbOf_def, subDisagreeProb_def]
  have hset : {p : X × Ω | ofDetClassifierOf h p.2 (p.1, a) ≠ hStar p.1} =
      {x : X | restrictGroup h a x ≠ hStar x} ×ˢ (Set.univ : Set Ω) := by
    ext ⟨x, ω⟩; simp
  rw [hset, MeasureTheory.measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def, probReal_univ, mul_one]

/-- For a deterministic classifier $h$, `randSubDisagreeProb` agrees with `subDisagreeProb`. -/
@[simp]
lemma randSubDisagreeProb_ofDetClassifier (μa : Measure X) (h : X × Bool → Bool)
    (hStar : X → Bool) (a : Bool) :
    randSubDisagreeProb μa (ofDetClassifier h) hStar a =
      subDisagreeProb μa (restrictGroup h a) hStar :=
  randSubDisagreeProbOf_ofDetClassifierOf (TauCeti.Probability.uniformMeasure 0 1) μa h hStar a

/-- For a deterministic classifier $h$, `randTotalDisagreeProb` agrees with `totalDisagreeProb`. -/
@[simp]
lemma randTotalDisagreeProb_ofDetClassifier (μ₀ μ₁ : Measure X) (h : X × Bool → Bool)
    (h₀ h₁ : X → Bool) :
    randTotalDisagreeProb μ₀ μ₁ (ofDetClassifier h) h₀ h₁ =
      totalDisagreeProb μ₀ μ₁ h h₀ h₁ := by
  simp [randTotalDisagreeProb_def, totalDisagreeProb_def]

end StatisticalParityAndUtility

end Papers.arxiv_2402_15603
