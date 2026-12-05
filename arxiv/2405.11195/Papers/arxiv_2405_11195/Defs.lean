module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Trustworthy Actionable Perturbations", arXiv:2405.11195 (v1),
   https://arxiv.org/abs/2405.11195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Finite
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Core Definitions for Trustworthy Actionable Perturbations

Core mathematical carriers, target sets, statistical target-set distances, trustworthy actionable
perturbations, probability-simplex partitions, closed-form divergence expressions, and verifier
discrepancy functionals from Section 2 and Appendix A.1 of `arXiv:2405.11195v1`.

## Main declarations

- `Papers.arxiv_2405_11195.simplexToPMF`, `Papers.arxiv_2405_11195.pmfToSimplex`,
  `Papers.arxiv_2405_11195.simplexEquivPMF`: equivalence between the canonical probability
  simplex `Convexity.StdSimplex ℝ ι` and `PMF ι`.
- `Papers.arxiv_2405_11195.classMass`, `Papers.arxiv_2405_11195.neutralClasses`,
  `Papers.arxiv_2405_11195.neutralMass`: desirable, undesirable, and neutral class probability
  sums $\mathcal{S}_{\mathcal{W}}$, $\mathcal{S}_{\mathcal{U}}$, and $\mathcal{S}_{\mathcal{N}}$.
- `Papers.arxiv_2405_11195.targetSet`, `Papers.arxiv_2405_11195.desirableClassTarget`,
  `Papers.arxiv_2405_11195.undesirableClassTarget`: target probability sets on
  `Convexity.StdSimplex ℝ ι`.
- `Papers.arxiv_2405_11195.targetDistance`, `Papers.arxiv_2405_11195.realTargetDistance`:
  statistical distance $d_{\mathcal{Y}}(y, T) = \inf_{z \in T} D_f(y \parallel z)$ defined via
  canonical Csiszár $f$-divergence `InformationTheory.pmfFDiv`.
- `Papers.arxiv_2405_11195.IsTrustworthyActionablePerturbation`:
  $(\epsilon, \delta)$-trustworthy actionable perturbations.
- `Papers.arxiv_2405_11195.regionA`, `Papers.arxiv_2405_11195.regionB`,
  `Papers.arxiv_2405_11195.regionC`, `Papers.arxiv_2405_11195.regionD`,
  `Papers.arxiv_2405_11195.closedForm2D`, `Papers.arxiv_2405_11195.closedFormDist`:
  four-region partition and piecewise closed-form expression for $d_{\mathcal{Y}}(y, T)$.
- `Papers.arxiv_2405_11195.sameClassProbEst`,
  `Papers.arxiv_2405_11195.verifierDiscrepancy`, `Papers.arxiv_2405_11195.IsVerified`:
  pair-wise verifier discrepancy $\Delta(x, \tilde{x})$ and threshold acceptance criterion.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11195v1`):
- Section 2, Equation `\label{gen_target_fam}`: `targetSet`,
  `desirableClassTarget`, `undesirableClassTarget`.
- Section 2, Equation `\label{gen_distance_measure}`: `targetDistance`, `realTargetDistance`.
- Section 2, Definition `\label{def:ap}`: `IsTrustworthyActionablePerturbation`.
- Section 2, Figure `\label{img:probability_partitions}`, Equation `\label{closed_form}`, and
  Appendix `\label{APP:stat_dist}`: `regionA`, `regionB`, `regionC`, `regionD`, `closedForm2D`,
  `closedFormDist`.
- Section 2, Equation `\label{eqn:discrepancy}`: `sameClassProbEst`, `verifierDiscrepancy`,
  `IsVerified`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A.2 PAC risk notes).
-/

public section

noncomputable section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_11195

/-! ### 1. Probability Simplex (`Convexity.StdSimplex ℝ ι`) and `PMF` Bridge -/

section SimplexBridge

variable {ι : Type*} [Fintype ι]

/-- Construct an element of `Convexity.StdSimplex ℝ ι` from a vector satisfying `IsProbDist`. -/
def probDistToSimplex {p : ι → ℝ} (hp : IsProbDist p) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg i := by simp [hp.nonneg i]
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hp.sum_eq_one

/-- Definitional weight evaluation of `probDistToSimplex`. -/
@[simp]
theorem weights_probDistToSimplex {p : ι → ℝ} (hp : IsProbDist p) (i : ι) :
    (probDistToSimplex hp).weights i = p i := by
  simp [probDistToSimplex]

@[simp]
theorem coe_weights_probDistToSimplex {p : ι → ℝ} (hp : IsProbDist p) :
    ((probDistToSimplex hp).weights : ι → ℝ) = p := by
  ext i
  exact weights_probDistToSimplex hp i

/-- Canonical conversion from `Convexity.StdSimplex ℝ ι` to `PMF ι`. -/
def simplexToPMF (y : StdSimplex ℝ ι) : PMF ι :=
  (isProbDist_weights y).toPMF

/-- Definitional expansion of `simplexToPMF`. -/
theorem simplexToPMF_def (y : StdSimplex ℝ ι) :
    simplexToPMF y = (isProbDist_weights y).toPMF := by rfl

@[simp]
theorem simplexToPMF_apply (y : StdSimplex ℝ ι) (i : ι) :
    simplexToPMF y i = ENNReal.ofReal (y.weights i) := by
  rw [simplexToPMF_def]
  exact (isProbDist_weights y).toPMF_apply i

theorem toReal_simplexToPMF_apply (y : StdSimplex ℝ ι) (i : ι) :
    (simplexToPMF y i).toReal = y.weights i := by
  rw [simplexToPMF_def]
  exact (isProbDist_weights y).toReal_toPMF_apply i

theorem mem_support_simplexToPMF_iff (y : StdSimplex ℝ ι) (i : ι) :
    i ∈ (simplexToPMF y).support ↔ 0 < y.weights i := by
  rw [PMF.mem_support_iff, simplexToPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Canonical inverse map from `PMF ι` to `Convexity.StdSimplex ℝ ι`. -/
def pmfToSimplex (P : PMF ι) : StdSimplex ℝ ι :=
  probDistToSimplex P.isProbDist_toProbDist

/-- Definitional expansion of `pmfToSimplex`. -/
theorem pmfToSimplex_def (P : PMF ι) :
    pmfToSimplex P = probDistToSimplex P.isProbDist_toProbDist := by rfl

@[simp]
theorem weights_pmfToSimplex (P : PMF ι) (i : ι) :
    (pmfToSimplex P).weights i = (P i).toReal := by
  rw [pmfToSimplex_def, weights_probDistToSimplex, P.toProbDist_apply]

@[simp]
theorem pmfToSimplex_simplexToPMF (y : StdSimplex ℝ ι) :
    pmfToSimplex (simplexToPMF y) = y := by
  rw [← StdSimplex.weights_inj]
  ext i
  simp

@[simp]
theorem simplexToPMF_pmfToSimplex (P : PMF ι) :
    simplexToPMF (pmfToSimplex P) = P := by
  ext i
  rw [simplexToPMF_apply, weights_pmfToSimplex, ENNReal.ofReal_toReal (P.apply_ne_top i)]

end SimplexBridge

/-- Canonical equivalence between `Convexity.StdSimplex ℝ ι` and `PMF ι`. -/
def simplexEquivPMF (ι : Type*) [Fintype ι] : StdSimplex ℝ ι ≃ PMF ι where
  toFun := simplexToPMF
  invFun := pmfToSimplex
  left_inv := pmfToSimplex_simplexToPMF
  right_inv := simplexToPMF_pmfToSimplex

/-- Definitional expansion of `simplexEquivPMF`. -/
theorem simplexEquivPMF_def (ι : Type*) [Fintype ι] :
    (simplexEquivPMF ι : StdSimplex ℝ ι → PMF ι) = simplexToPMF := by rfl

section SimplexEquivLemmas

variable {ι : Type*} [Fintype ι]

@[simp]
theorem simplexEquivPMF_apply (y : StdSimplex ℝ ι) :
    simplexEquivPMF ι y = simplexToPMF y := by rfl

@[simp]
theorem simplexEquivPMF_symm_apply (P : PMF ι) :
    (simplexEquivPMF ι).symm P = pmfToSimplex P := by rfl

theorem simplexToPMF_injective : Function.Injective (simplexToPMF (ι := ι)) :=
  (simplexEquivPMF ι).injective

@[simp]
theorem simplexToPMF_eq_iff {y z : StdSimplex ℝ ι} :
    simplexToPMF y = simplexToPMF z ↔ y = z :=
  simplexToPMF_injective.eq_iff

end SimplexEquivLemmas

/-! ### 2. Class Probability Masses and Neutral Classes -/

section ClassMasses

/-- Total weight $\mathcal{S}_S(y) = \sum_{i \in S} y_i$ assigned to a finite class subset `S`. -/
def classMass {ι : Type*} (S : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i ∈ S, y i

/-- Definitional expansion of `classMass`. -/
theorem classMass_def {ι : Type*} (S : Finset ι) (y : ι → ℝ) :
    classMass S y = ∑ i ∈ S, y i := by rfl

@[simp]
theorem classMass_empty {ι : Type*} (y : ι → ℝ) :
    classMass (∅ : Finset ι) y = 0 := by
  simp [classMass_def]

@[simp]
theorem classMass_singleton {ι : Type*} (i : ι) (y : ι → ℝ) :
    classMass {i} y = y i := by
  simp [classMass_def]

theorem classMass_add {ι : Type*} (S : Finset ι) (y z : ι → ℝ) :
    classMass S (y + z) = classMass S y + classMass S z := by
  simp [classMass_def, Finset.sum_add_distrib]

theorem classMass_smul {ι : Type*} (S : Finset ι) (c : ℝ) (y : ι → ℝ) :
    classMass S (c • y) = c * classMass S y := by
  simp [classMass_def, Finset.mul_sum]

theorem classMass_union_disjoint {ι : Type*} [DecidableEq ι] {W U : Finset ι}
    (hWU : Disjoint W U) (y : ι → ℝ) :
    classMass (W ∪ U) y = classMass W y + classMass U y := by
  simp [classMass_def, Finset.sum_union hWU]

/-- Continuous linear map $y \mapsto \sum_{i \in S} y_i$ on `ι → ℝ`. -/
def classMassCLM {ι : Type*} (S : Finset ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ S, ContinuousLinearMap.proj i

/-- Definitional expansion of `classMassCLM`. -/
theorem classMassCLM_def {ι : Type*} (S : Finset ι) :
    classMassCLM S = ∑ i ∈ S, ContinuousLinearMap.proj i := by rfl

@[simp]
theorem classMassCLM_apply {ι : Type*} (S : Finset ι) (y : ι → ℝ) :
    classMassCLM S y = classMass S y := by
  simp [classMassCLM_def, classMass_def]

/-- The neutral class set $\mathcal{N} = \{i \in \iota \mid i \notin \mathcal{W} \land i \notin
\mathcal{U}\}$. -/
def neutralClasses {ι : Type*} [Fintype ι] (W U : Finset ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ i ∉ W ∧ i ∉ U

@[simp]
theorem mem_neutralClasses_iff {ι : Type*} [Fintype ι] {W U : Finset ι} {i : ι} :
    i ∈ neutralClasses W U ↔ i ∉ W ∧ i ∉ U := by
  unfold neutralClasses
  classical
  simp

/-- Characterization of `neutralClasses W U` as the complement `(W ∪ U)ᶜ`. -/
theorem neutralClasses_eq_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (W U : Finset ι) :
    neutralClasses W U = (W ∪ U)ᶜ := by
  ext i
  simp [mem_neutralClasses_iff]

/-- Total probability mass $\mathcal{S}_{\mathcal{N}}(y)$ on neutral classes. -/
def neutralMass {ι : Type*} [Fintype ι] (W U : Finset ι) (y : ι → ℝ) : ℝ :=
  classMass (neutralClasses W U) y

/-- Definitional expansion of `neutralMass`. -/
theorem neutralMass_def {ι : Type*} [Fintype ι] (W U : Finset ι) (y : ι → ℝ) :
    neutralMass W U y = classMass (neutralClasses W U) y := by rfl

/-- Partition identity $\sum_i y_i = \mathcal{S}_{\mathcal{W}}(y) + \mathcal{S}_{\mathcal{U}}(y)
+ \mathcal{S}_{\mathcal{N}}(y)$ for disjoint desirable and undesirable class sets. -/
theorem classMass_add_undesirable_add_neutral {ι : Type*} [Fintype ι] {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (y : ι → ℝ) :
    classMass W y + classMass U y + neutralMass W U y = ∑ i : ι, y i := by
  classical
  have hdisj : Disjoint W U := Finset.disjoint_left.mpr hWU
  have hN : neutralClasses W U = (W ∪ U)ᶜ := by
    ext i
    simp [mem_neutralClasses_iff]
  rw [neutralMass_def, hN, ← classMass_union_disjoint hdisj, classMass_def, classMass_def,
    Finset.sum_add_sum_compl]

/-- On `Convexity.StdSimplex ℝ ι`, $\mathcal{S}_{\mathcal{W}}(y) + \mathcal{S}_{\mathcal{U}}(y)
+ \mathcal{S}_{\mathcal{N}}(y) = 1$ whenever `W` and `U` are disjoint. -/
theorem simplex_mass_partition {ι : Type*} [Fintype ι] {W U : Finset ι}
    (hWU : ∀ i, i ∈ W → i ∈ U → False) (y : StdSimplex ℝ ι) :
    classMass W y.weights + classMass U y.weights + neutralMass W U y.weights = 1 :=
  (classMass_add_undesirable_add_neutral hWU y.weights).trans y.total_of_fintype

theorem classMass_nonneg_of_simplex {ι : Type*} (S : Finset ι) (y : StdSimplex ℝ ι) :
    0 ≤ classMass S y.weights :=
  Finset.sum_nonneg fun i _ ↦ y.weights_nonneg i

theorem classMass_le_one_of_simplex {ι : Type*} [Finite ι] (S : Finset ι) (y : StdSimplex ℝ ι) :
    classMass S y.weights ≤ 1 := by
  cases nonempty_fintype ι
  exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ y.weights_nonneg i).trans_eq y.total_of_fintype

end ClassMasses

/-! ### 3. Target Sets and Statistical Distance $d_{\mathcal{Y}}(y, T)$ -/

section TargetSetAndDistance

/-- Target set $T = \{z \in \mathcal{Y} \mid \sum_{i \in \mathcal{W}} z_i \ge p,\;
\sum_{i \in \mathcal{U}} z_i \le q\}$ from Equation `\eqref{gen_target_fam}`. -/
def targetSet {ι : Type*} (W U : Finset ι) (p q : ℝ) : Set (StdSimplex ℝ ι) :=
  {z : StdSimplex ℝ ι | p ≤ classMass W z.weights ∧ classMass U z.weights ≤ q}

/-- Definitional expansion of `targetSet`. -/
theorem targetSet_def {ι : Type*} (W U : Finset ι) (p q : ℝ) :
    targetSet W U p q =
      {z : StdSimplex ℝ ι | p ≤ classMass W z.weights ∧ classMass U z.weights ≤ q} := by rfl

@[simp]
theorem mem_targetSet_iff {ι : Type*} {W U : Finset ι} {p q : ℝ} {z : StdSimplex ℝ ι} :
    z ∈ targetSet W U p q ↔ p ≤ classMass W z.weights ∧ classMass U z.weights ≤ q := by
  rw [targetSet_def]
  rfl

/-- Single desirable-class target set $\{z \in \mathcal{Y} \mid z_w \ge p\}$. -/
def desirableClassTarget {ι : Type*} (w : ι) (p : ℝ) : Set (StdSimplex ℝ ι) :=
  {z : StdSimplex ℝ ι | p ≤ z.weights w}

/-- Definitional expansion of `desirableClassTarget`. -/
theorem desirableClassTarget_def {ι : Type*} (w : ι) (p : ℝ) :
    desirableClassTarget w p = {z : StdSimplex ℝ ι | p ≤ z.weights w} := by rfl

@[simp]
theorem mem_desirableClassTarget_iff {ι : Type*} {w : ι} {p : ℝ} {z : StdSimplex ℝ ι} :
    z ∈ desirableClassTarget w p ↔ p ≤ z.weights w := by
  rw [desirableClassTarget_def]
  rfl

theorem desirableClassTarget_eq_targetSet {ι : Type*} (w : ι) (p : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    desirableClassTarget w p = targetSet {w} ∅ p q := by
  ext z
  simp [hq]

/-- Single undesirable-class target set $\{z \in \mathcal{Y} \mid z_u \le q\}$. -/
def undesirableClassTarget {ι : Type*} (u : ι) (q : ℝ) : Set (StdSimplex ℝ ι) :=
  {z : StdSimplex ℝ ι | z.weights u ≤ q}

/-- Definitional expansion of `undesirableClassTarget`. -/
theorem undesirableClassTarget_def {ι : Type*} (u : ι) (q : ℝ) :
    undesirableClassTarget u q = {z : StdSimplex ℝ ι | z.weights u ≤ q} := by rfl

@[simp]
theorem mem_undesirableClassTarget_iff {ι : Type*} {u : ι} {q : ℝ} {z : StdSimplex ℝ ι} :
    z ∈ undesirableClassTarget u q ↔ z.weights u ≤ q := by
  rw [undesirableClassTarget_def]
  rfl

theorem undesirableClassTarget_eq_targetSet {ι : Type*} (u : ι) {p : ℝ} (hp : p ≤ 0) (q : ℝ) :
    undesirableClassTarget u q = targetSet ∅ {u} p q := by
  ext z
  simp [hp]

/-- Nonemptiness of `targetSet W U p q` whenever `W` contains a class disjoint from `U`,
`p ≤ 1`, and `0 ≤ q`. -/
theorem targetSet_nonempty_of_mem {ι : Type*} {W U : Finset ι} {i₀ : ι}
    (hiW : i₀ ∈ W) (hiU : i₀ ∉ U) {p q : ℝ} (hp1 : p ≤ 1) (hq0 : 0 ≤ q) :
    (targetSet W U p q).Nonempty := by
  classical
  refine ⟨StdSimplex.single i₀, ?_⟩
  rw [mem_targetSet_iff, classMass_def, classMass_def]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_eq_single i₀
      (fun j _ hj ↦ by simp [StdSimplex.single, Ne.symm hj])
      (fun h ↦ False.elim (h hiW))]
    simpa [StdSimplex.single] using hp1
  · have h0 : ∑ i ∈ U, (StdSimplex.single (R := ℝ) i₀).weights i = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : i₀ ≠ j := fun h ↦ hiU (h ▸ hj)
        simp [StdSimplex.single, hne]
    linarith

variable {ι : Type*} [Fintype ι]

/-- Statistical distance $d_{\mathcal{Y}}(y, T) = \inf_{z \in T} D_f(y \parallel z)$ valued in
`ℝ≥0∞` (Equation `\eqref{gen_distance_measure}`), using canonical `InformationTheory.pmfFDiv`. -/
def targetDistance (f : ℝ → ℝ) (y : StdSimplex ℝ ι) (T : Set (StdSimplex ℝ ι)) : ℝ≥0∞ :=
  sInf ((fun z : StdSimplex ℝ ι ↦ pmfFDiv f (simplexToPMF y) (simplexToPMF z)) '' T)

/-- Definitional expansion of `targetDistance`. -/
theorem targetDistance_def (f : ℝ → ℝ) (y : StdSimplex ℝ ι) (T : Set (StdSimplex ℝ ι)) :
    targetDistance f y T =
      sInf ((fun z : StdSimplex ℝ ι ↦ pmfFDiv f (simplexToPMF y) (simplexToPMF z)) '' T) := by rfl

/-- Real-valued projection of `targetDistance`. -/
def realTargetDistance (f : ℝ → ℝ) (y : StdSimplex ℝ ι) (T : Set (StdSimplex ℝ ι)) : ℝ :=
  (targetDistance f y T).toReal

/-- Definitional expansion of `realTargetDistance`. -/
theorem realTargetDistance_def (f : ℝ → ℝ) (y : StdSimplex ℝ ι) (T : Set (StdSimplex ℝ ι)) :
    realTargetDistance f y T = (targetDistance f y T).toReal := by rfl

@[simp]
theorem targetDistance_empty (f : ℝ → ℝ) (y : StdSimplex ℝ ι) :
    targetDistance f y ∅ = ⊤ := by
  simp [targetDistance_def]

theorem targetDistance_le_of_mem (f : ℝ → ℝ) (y : StdSimplex ℝ ι) {T : Set (StdSimplex ℝ ι)}
    {z : StdSimplex ℝ ι} (hz : z ∈ T) :
    targetDistance f y T ≤ pmfFDiv f (simplexToPMF y) (simplexToPMF z) := by
  rw [targetDistance_def]
  exact sInf_le ⟨z, hz, rfl⟩

theorem le_targetDistance_iff {f : ℝ → ℝ} {y : StdSimplex ℝ ι} {T : Set (StdSimplex ℝ ι)}
    {b : ℝ≥0∞} :
    b ≤ targetDistance f y T ↔
      ∀ z ∈ T, b ≤ pmfFDiv f (simplexToPMF y) (simplexToPMF z) := by
  rw [targetDistance_def, le_sInf_iff]
  constructor
  · exact fun h z hz ↦ h _ ⟨z, hz, rfl⟩
  · rintro h _ ⟨z, hz, rfl⟩
    exact h z hz

/-- When $y \in T$ and $f(1) = 0$, the target distance $d_{\mathcal{Y}}(y, T)$ vanishes. -/
theorem targetDistance_eq_zero_of_mem {f : ℝ → ℝ} (hf1 : f 1 = 0) {y : StdSimplex ℝ ι}
    {T : Set (StdSimplex ℝ ι)} (hy : y ∈ T) :
    targetDistance f y T = 0 :=
  le_antisymm ((targetDistance_le_of_mem f y hy).trans_eq (pmfFDiv_self hf1 _)) zero_le

theorem targetDistance_antitone_set (f : ℝ → ℝ) (y : StdSimplex ℝ ι)
    {T₁ T₂ : Set (StdSimplex ℝ ι)} (hT : T₁ ⊆ T₂) :
    targetDistance f y T₂ ≤ targetDistance f y T₁ := by
  rw [targetDistance_def, targetDistance_def]
  exact sInf_le_sInf (image_mono hT)

end TargetSetAndDistance

/-! ### 4. Definition 2.1: $(\epsilon, \delta)$-Trustworthy Actionable Perturbation -/

section TrustworthyActionablePerturbation

/-- **Definition 2.1**: $\tilde{x}$ is an $(\epsilon, \delta)$-trustworthy
actionable perturbation for $x$ and target set $T \subseteq \mathcal{Y}$ with respect to input
cost $d_{\mathcal{X}}$, actionable set map $\mathcal{A}$, true class-probability map $y$, and
$f$-divergence generator $f$ if:
1. $d_{\mathcal{X}}(x, \tilde{x}) \le \epsilon$,
2. $0 \le \delta$ and $d_{\mathcal{Y}}(y(\tilde{x}), T) \le \delta$ (guarded in `ℝ≥0∞` so both
   $\delta < 0$ and infinite divergence $d_{\mathcal{Y}} = \infty$ are rejected), and
3. $\tilde{x} \in \mathcal{A}(x)$. -/
def IsTrustworthyActionablePerturbation {𝒳 ι : Type*} [Fintype ι]
    (dX : 𝒳 → 𝒳 → ℝ) (A : 𝒳 → Set 𝒳) (y : 𝒳 → StdSimplex ℝ ι) (f : ℝ → ℝ)
    (T : Set (StdSimplex ℝ ι)) (ε δ : ℝ) (x x' : 𝒳) : Prop :=
  dX x x' ≤ ε ∧ (0 ≤ δ ∧ targetDistance f (y x') T ≤ ENNReal.ofReal δ) ∧ x' ∈ A x

/-- Definitional expansion of `IsTrustworthyActionablePerturbation`. -/
theorem isTrustworthyActionablePerturbation_def {𝒳 ι : Type*} [Fintype ι]
    (dX : 𝒳 → 𝒳 → ℝ) (A : 𝒳 → Set 𝒳) (y : 𝒳 → StdSimplex ℝ ι) (f : ℝ → ℝ)
    (T : Set (StdSimplex ℝ ι)) (ε δ : ℝ) (x x' : 𝒳) :
    IsTrustworthyActionablePerturbation dX A y f T ε δ x x' =
      (dX x x' ≤ ε ∧ (0 ≤ δ ∧ targetDistance f (y x') T ≤ ENNReal.ofReal δ) ∧ x' ∈ A x) := by rfl

@[simp]
theorem isTrustworthyActionablePerturbation_iff {𝒳 ι : Type*} [Fintype ι]
    {dX : 𝒳 → 𝒳 → ℝ} {A : 𝒳 → Set 𝒳} {y : 𝒳 → StdSimplex ℝ ι} {f : ℝ → ℝ}
    {T : Set (StdSimplex ℝ ι)} {ε δ : ℝ} {x x' : 𝒳} :
    IsTrustworthyActionablePerturbation dX A y f T ε δ x x' ↔
      dX x x' ≤ ε ∧ (0 ≤ δ ∧ targetDistance f (y x') T ≤ ENNReal.ofReal δ) ∧ x' ∈ A x := by
  rw [isTrustworthyActionablePerturbation_def]

theorem IsTrustworthyActionablePerturbation.mono_budget_tol {𝒳 ι : Type*} [Fintype ι]
    {dX : 𝒳 → 𝒳 → ℝ} {A : 𝒳 → Set 𝒳} {y : 𝒳 → StdSimplex ℝ ι} {f : ℝ → ℝ}
    {T : Set (StdSimplex ℝ ι)} {ε₁ ε₂ δ₁ δ₂ : ℝ} {x x' : 𝒳}
    (h : IsTrustworthyActionablePerturbation dX A y f T ε₁ δ₁ x x')
    (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    IsTrustworthyActionablePerturbation dX A y f T ε₂ δ₂ x x' := by
  rw [isTrustworthyActionablePerturbation_iff] at h ⊢
  exact ⟨h.1.trans hε, ⟨h.2.1.1.trans hδ, h.2.1.2.trans (ENNReal.ofReal_le_ofReal hδ)⟩, h.2.2⟩

end TrustworthyActionablePerturbation

/-! ### 5. Four-Region Partition and Closed-Form Expression `\eqref{closed_form}` -/

section PartitionAndClosedForm

variable {ι : Type*}

/-- Region $A$: $\mathcal{S}_{\mathcal{W}}(y) \ge p$ and $\mathcal{S}_{\mathcal{U}}(y) \le q$
(Figure 2 and Appendix A.1). -/
def regionA (W U : Finset ι) (p q : ℝ) : Set (ι → ℝ) :=
  {y | p ≤ classMass W y ∧ classMass U y ≤ q}

/-- Definitional expansion of `regionA`. -/
theorem regionA_def (W U : Finset ι) (p q : ℝ) :
    regionA W U p q = {y | p ≤ classMass W y ∧ classMass U y ≤ q} := by rfl

/-- Region $B$: $\mathcal{S}_{\mathcal{W}}(y) < p$ and
$\mathcal{S}_{\mathcal{U}}(y) \le (1 - \mathcal{S}_{\mathcal{W}}(y)) \frac{q}{1 - p}$. -/
def regionB (W U : Finset ι) (p q : ℝ) : Set (ι → ℝ) :=
  {y | classMass W y < p ∧ classMass U y ≤ (1 - classMass W y) * (q / (1 - p))}

/-- Definitional expansion of `regionB`. -/
theorem regionB_def (W U : Finset ι) (p q : ℝ) :
    regionB W U p q =
      {y | classMass W y < p ∧ classMass U y ≤ (1 - classMass W y) * (q / (1 - p))} := by rfl

/-- Region $C$: $\mathcal{S}_{\mathcal{U}}(y) > q$ and
$\mathcal{S}_{\mathcal{W}}(y) \ge (1 - \mathcal{S}_{\mathcal{U}}(y)) \frac{p}{1 - q}$. -/
def regionC (W U : Finset ι) (p q : ℝ) : Set (ι → ℝ) :=
  {y | q < classMass U y ∧ (1 - classMass U y) * (p / (1 - q)) ≤ classMass W y}

/-- Definitional expansion of `regionC`. -/
theorem regionC_def (W U : Finset ι) (p q : ℝ) :
    regionC W U p q =
      {y | q < classMass U y ∧ (1 - classMass U y) * (p / (1 - q)) ≤ classMass W y} := by rfl

/-- Region $D$: $\mathcal{S}_{\mathcal{U}}(y) > (1 - \mathcal{S}_{\mathcal{W}}(y)) \frac{q}{1 - p}$
and $\mathcal{S}_{\mathcal{W}}(y) < (1 - \mathcal{S}_{\mathcal{U}}(y)) \frac{p}{1 - q}$. -/
def regionD (W U : Finset ι) (p q : ℝ) : Set (ι → ℝ) :=
  {y | (1 - classMass W y) * (q / (1 - p)) < classMass U y ∧
    classMass W y < (1 - classMass U y) * (p / (1 - q))}

/-- Definitional expansion of `regionD`. -/
theorem regionD_def (W U : Finset ι) (p q : ℝ) :
    regionD W U p q =
      {y | (1 - classMass W y) * (q / (1 - p)) < classMass U y ∧
        classMass W y < (1 - classMass U y) * (p / (1 - q))} := by rfl

@[simp]
theorem mem_regionA_iff {W U : Finset ι} {p q : ℝ} {y : ι → ℝ} :
    y ∈ regionA W U p q ↔ p ≤ classMass W y ∧ classMass U y ≤ q := by
  rw [regionA_def]
  rfl

@[simp]
theorem mem_regionB_iff {W U : Finset ι} {p q : ℝ} {y : ι → ℝ} :
    y ∈ regionB W U p q ↔
      classMass W y < p ∧ classMass U y ≤ (1 - classMass W y) * (q / (1 - p)) := by
  rw [regionB_def]
  rfl

@[simp]
theorem mem_regionC_iff {W U : Finset ι} {p q : ℝ} {y : ι → ℝ} :
    y ∈ regionC W U p q ↔
      q < classMass U y ∧ (1 - classMass U y) * (p / (1 - q)) ≤ classMass W y := by
  rw [regionC_def]
  rfl

@[simp]
theorem mem_regionD_iff {W U : Finset ι} {p q : ℝ} {y : ι → ℝ} :
    y ∈ regionD W U p q ↔
      (1 - classMass W y) * (q / (1 - p)) < classMass U y ∧
        classMass W y < (1 - classMass U y) * (p / (1 - q)) := by
  rw [regionD_def]
  rfl

theorem weights_mem_regionA_iff_mem_targetSet {W U : Finset ι} {p q : ℝ}
    {y : StdSimplex ℝ ι} :
    (y.weights : ι → ℝ) ∈ regionA W U p q ↔ y ∈ targetSet W U p q := by
  simp

/-- Piecewise closed-form distance formula from Equation `\eqref{closed_form}` as a function of
the two mass coordinates $(s_w, s_u) = (\mathcal{S}_{\mathcal{W}}, \mathcal{S}_{\mathcal{U}})$. -/
def closedForm2D (f : ℝ → ℝ) (p q sw su : ℝ) : ℝ :=
  if p ≤ sw ∧ su ≤ q then 0
  else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then
    p * f (sw / p) + (1 - p) * f ((1 - sw) / (1 - p))
  else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then
    q * f (su / q) + (1 - q) * f ((1 - su) / (1 - q))
  else
    p * f (sw / p) + q * f (su / q) + (1 - p - q) * f ((1 - sw - su) / (1 - p - q))

/-- Definitional expansion of `closedForm2D`. -/
theorem closedForm2D_def (f : ℝ → ℝ) (p q sw su : ℝ) :
    closedForm2D f p q sw su =
      if p ≤ sw ∧ su ≤ q then 0
      else if sw < p ∧ su ≤ (1 - sw) * (q / (1 - p)) then
        p * f (sw / p) + (1 - p) * f ((1 - sw) / (1 - p))
      else if q < su ∧ (1 - su) * (p / (1 - q)) ≤ sw then
        q * f (su / q) + (1 - q) * f ((1 - su) / (1 - q))
      else
        p * f (sw / p) + q * f (su / q) +
          (1 - p - q) * f ((1 - sw - su) / (1 - p - q)) := by rfl

/-- Closed-form target distance formula from Equation `\eqref{closed_form}` on `ι → ℝ`. -/
def closedFormDist (f : ℝ → ℝ) (W U : Finset ι) (p q : ℝ) (y : ι → ℝ) : ℝ :=
  closedForm2D f p q (classMass W y) (classMass U y)

/-- Definitional expansion of `closedFormDist`. -/
theorem closedFormDist_def (f : ℝ → ℝ) (W U : Finset ι) (p q : ℝ) (y : ι → ℝ) :
    closedFormDist f W U p q y = closedForm2D f p q (classMass W y) (classMass U y) := by rfl

theorem closedFormDist_of_mem_regionA (f : ℝ → ℝ) {W U : Finset ι} {p q : ℝ} {y : ι → ℝ}
    (hy : y ∈ regionA W U p q) :
    closedFormDist f W U p q y = 0 := by
  rw [mem_regionA_iff] at hy
  rw [closedFormDist_def, closedForm2D_def]
  split_ifs
  rfl

theorem closedFormDist_of_mem_regionB (f : ℝ → ℝ) {W U : Finset ι} {p q : ℝ} {y : ι → ℝ}
    (hy : y ∈ regionB W U p q) :
    closedFormDist f W U p q y =
      p * f (classMass W y / p) + (1 - p) * f ((1 - classMass W y) / (1 - p)) := by
  rw [mem_regionB_iff] at hy
  have hnotA : ¬ (p ≤ classMass W y ∧ classMass U y ≤ q) := fun hA ↦ not_le_of_gt hy.1 hA.1
  rw [closedFormDist_def, closedForm2D_def]
  split_ifs
  rfl

end PartitionAndClosedForm

/-! ### 6. Verifier Same-Class Probability Estimate and Discrepancy `\eqref{eqn:discrepancy}` -/

section VerifierDiscrepancy

variable {𝒳 ι : Type*} [Fintype ι]

/-- Classifier-induced inner-product estimate $\sum_{i=1}^k M_i(x) M_i(\tilde{x})$ of the
probability that $x$ and $\tilde{x}$ belong to the same class. -/
def sameClassProbEst (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) : ℝ :=
  ∑ i : ι, (M x).weights i * (M x').weights i

/-- Definitional expansion of `sameClassProbEst`. -/
theorem sameClassProbEst_def (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    sameClassProbEst M x x' = ∑ i : ι, (M x).weights i * (M x').weights i := by rfl

theorem sameClassProbEst_comm (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    sameClassProbEst M x x' = sameClassProbEst M x' x := by
  simp_rw [sameClassProbEst_def, mul_comm]

theorem sameClassProbEst_mem_Icc (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    sameClassProbEst M x x' ∈ Icc (0 : ℝ) 1 := by
  rw [sameClassProbEst_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((M x).weights_nonneg i) ((M x').weights_nonneg i), ?_⟩
  calc ∑ i : ι, (M x).weights i * (M x').weights i
      ≤ ∑ i : ι, (M x).weights i * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((M x').weights_apply_le_one i) ((M x).weights_nonneg i)
    _ = 1 := by simp [(M x).total_of_fintype]

/-- Under conditional independence of two class draws $C \sim P$, $\tilde{C} \sim Q$ on `ι`,
the probability of $C = \tilde{C}$ equals $\sum_i P(i) Q(i)$ (`sameClassProbEst`). -/
theorem prod_same_class_prob_eq_sameClassProbEst (y : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    (∑ i : ι, ((simplexToPMF (y x) i).toReal * (simplexToPMF (y x') i).toReal)) =
      sameClassProbEst y x x' := by
  simp [sameClassProbEst_def]

/-- Verifier discrepancy $\Delta(x, \tilde{x}) = |V(x, \tilde{x}) - \sum_i M_i(x) M_i(\tilde{x})|$
from Equation `\eqref{eqn:discrepancy}`. -/
def verifierDiscrepancy (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) : ℝ :=
  |V x x' - sameClassProbEst M x x'|

/-- Definitional expansion of `verifierDiscrepancy`. -/
theorem verifierDiscrepancy_def (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    verifierDiscrepancy V M x x' = |V x x' - sameClassProbEst M x x'| := by rfl

theorem verifierDiscrepancy_nonneg (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (x x' : 𝒳) :
    0 ≤ verifierDiscrepancy V M x x' := by
  rw [verifierDiscrepancy_def]
  exact abs_nonneg _

/-- Strict threshold verification acceptance criterion $\Delta(x, \tilde{x}) < \gamma$
(Section 2, line 291, and Algorithm 1, line 395). -/
def IsVerified (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (γ : ℝ) (x x' : 𝒳) : Prop :=
  verifierDiscrepancy V M x x' < γ

/-- Definitional expansion of `IsVerified`. -/
theorem isVerified_def (V : 𝒳 → 𝒳 → ℝ) (M : 𝒳 → StdSimplex ℝ ι) (γ : ℝ) (x x' : 𝒳) :
    IsVerified V M γ x x' = (verifierDiscrepancy V M x x' < γ) := by rfl

@[simp]
theorem isVerified_iff {V : 𝒳 → 𝒳 → ℝ} {M : 𝒳 → StdSimplex ℝ ι} {γ : ℝ} {x x' : 𝒳} :
    IsVerified V M γ x x' ↔ verifierDiscrepancy V M x x' < γ := by
  rw [isVerified_def]

end VerifierDiscrepancy

end Papers.arxiv_2405_11195
