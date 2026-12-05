module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, "Impossibility results for
   equating the Youden Index with average scoring rules and Tjur $R^2$-like metrics",
   arXiv:2411.05391 (v1), https://arxiv.org/abs/2411.05391v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Scoring Rules, Tjur's $R^2$, and the Standard 1-Simplex

Formalizes the foundational setting and evaluation metrics for binary probabilistic predictions
under standard Lean axioms:
1. The standard $1$-simplex $\Delta_1 = \{(p_0, p_1) \in \mathbb{R}_{\ge 0}^2 \mid p_0 + p_1 = 1\}$,
   its homeomorphisms with `Convexity.StdSimplex ℝ (Fin 2)` and `unitInterval`, and the
   infinite-dimensionality of $C([0, 1], \mathbb{R})$ via $\mathbb{R}[X]$.
2. Real-valued binary scoring rules $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$, continuity via
   $S(\cdot, 0)$ and $S(\cdot, 1)$, correspondence with pairs in $C([0, 1], \mathbb{R})$, and
   concrete continuous instances (`tjurIdentityScoringRule` and `brierScoringRule`).
3. Binary outcome index partitions $\mathcal{X}_1$ and $\mathcal{X}_0$ on $[n]$, Tjur's
   coefficient of discrimination $R^2_{\mathrm{Tjur}}$, average scoring rules $Av_S$, generalized
   Tjur-type scoring evaluations $Ev_S$, and the specialization $Ev_S = R^2_{\mathrm{Tjur}}$.

## Main declarations

- Standard $1$-simplex and $C([0, 1], \mathbb{R})$: `simplexSet2`, `simplexHomeomorphCoords`,
  `simplexHomeomorphUnitIcc`, `simplexCoordsHomeomorphUnitIcc`,
  `injective_toContinuousMapOnAlgHom_unitInterval`,
  `not_finiteDimensional_continuousMap_unitInterval`, `unitIntervalId`.
- Binary scoring rules: `IsContinuousScoringRule`, `scoringRuleOfContinuousMaps`,
  `isContinuousScoringRule_scoringRuleOfContinuousMaps`,
  `exists_continuousMaps_of_isContinuousScoringRule`, `tjurIdentityScoringRule`,
  `brierScoringRule`, `isContinuousScoringRule_tjurIdentityScoringRule`,
  `isContinuousScoringRule_brierScoringRule`.
- Sample outcome sets and evaluation metrics: `posOutcomeSet`, `negOutcomeSet`,
  `tjurRSquared`, `tjurRSquared_mem_Icc`, `tjurRSquared_eq_one_iff`, `avgScoringRule`,
  `evalScoringRule`, `evalScoringRule_eq_tjurRSquared_of_eq`,
  `evalScoringRule_tjurIdentityScoringRule`, `scoringMetrics_benchmark_fin_two`.

## Source correspondence

From `arxiv_v14_Impossibility_Tjur_Youden.tex` (`arXiv:2411.05391v1`,
Section 1 and Section 2):

- `\label{n}` and $\mathcal{X}_1, \mathcal{X}_0$: `posOutcomeSet`, `negOutcomeSet`,
  `disjoint_posOutcomeSet_negOutcomeSet`, `posOutcomeSet_union_negOutcomeSet`,
  `card_posOutcomeSet_add_card_negOutcomeSet`.
- `\label{Tjur}` ($R^2_{\mathrm{Tjur}}$): `tjurRSquared`, `tjurRSquared_mem_Icc`,
  `tjurRSquared_eq_one_iff`.
- Standard $1$-simplex $\Delta_1$ and `\label{score}`: `simplexSet2`, `simplexHomeomorphCoords`,
  `simplexHomeomorphUnitIcc`, `simplexCoordsHomeomorphUnitIcc`, `IsContinuousScoringRule`,
  `scoringRuleOfContinuousMaps`, `exists_continuousMaps_of_isContinuousScoringRule`,
  `tjurIdentityScoringRule`, `brierScoringRule`.
- `\label{gen_scoring}` ($Av_S$): `avgScoringRule`.
- `\label{gen_Tjur}` ($Ev_S$) and specialization to $R^2_{\mathrm{Tjur}}$: `evalScoringRule`,
  `evalScoringRule_eq_tjurRSquared_of_eq`, `evalScoringRule_tjurIdentityScoringRule`.
- `\label{eq_cont}`: `injective_toContinuousMapOnAlgHom_unitInterval`,
  `not_finiteDimensional_continuousMap_unitInterval`, `unitIntervalId`,
  `unitIntervalId_eq_toContinuousMapOn_X`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_05391

open scoped Polynomial

/-! ### Standard 1-Simplex and Continuous Functions on `[0, 1]` -/

/-- The coordinate realization of the standard $1$-simplex
$\Delta_1 = \{(p_0, p_1) \in \mathbb{R}_{\ge 0}^2 \mid p_0 + p_1 = 1\}$. -/
def simplexSet2 : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1}

lemma simplexSet2_def : simplexSet2 = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1} := rfl

@[simp, grind =]
lemma mem_simplexSet2_iff (p : ℝ × ℝ) : p ∈ simplexSet2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1 :=
  Iff.rfl

/-- Canonical homeomorphism between `Convexity.StdSimplex ℝ (Fin 2)` and the coordinate
$1$-simplex `simplexSet2` in $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def simplexHomeomorphCoords : Convexity.StdSimplex ℝ (Fin 2) ≃ₜ simplexSet2 where
  toFun s :=
    ⟨(s.weights 0, s.weights 1),
      ⟨s.weights_nonneg 0, s.weights_nonneg 1, s.total_fin_two⟩⟩
  invFun p := Convexity.StdSimplex.duple 0 1 p.2.1 p.2.2.1 p.2.2.2
  left_inv s := by ext i; fin_cases i <;> simp
  right_inv p := Subtype.ext (Prod.ext (by simp) (by simp))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ 0).prodMk
      (Convexity.StdSimplex.continuous_weights_apply ℝ 1)
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa [Function.comp_def] using continuous_fst.comp continuous_subtype_val
    · simpa [Function.comp_def] using continuous_snd.comp continuous_subtype_val

@[simp, grind =]
lemma simplexHomeomorphCoords_apply_coe (s : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphCoords s : ℝ × ℝ) = (s.weights 0, s.weights 1) := rfl

@[simp, grind =]
lemma simplexHomeomorphCoords_symm_apply (p : simplexSet2) :
    simplexHomeomorphCoords.symm p = Convexity.StdSimplex.duple 0 1 p.2.1 p.2.2.1 p.2.2.2 := rfl

/-- Canonical homeomorphism between `Convexity.StdSimplex ℝ (Fin 2)` and `unitInterval`,
identifying a distribution $p = (p_0, p_1) \in \Delta_1$ with $p_1 \in [0, 1]$. -/
noncomputable def simplexHomeomorphUnitIcc : Convexity.StdSimplex ℝ (Fin 2) ≃ₜ unitInterval :=
  Convexity.StdSimplex.homeomorphI

lemma simplexHomeomorphUnitIcc_def :
    simplexHomeomorphUnitIcc = Convexity.StdSimplex.homeomorphI := rfl

@[simp, grind =]
lemma simplexHomeomorphUnitIcc_apply_coe (s : Convexity.StdSimplex ℝ (Fin 2)) :
    (simplexHomeomorphUnitIcc s : ℝ) = s.weights 1 :=
  Convexity.StdSimplex.homeomorphI_apply_coe s

@[simp, grind =]
lemma simplexHomeomorphUnitIcc_symm_apply_one :
    simplexHomeomorphUnitIcc.symm 1 = Convexity.StdSimplex.single 1 :=
  Convexity.StdSimplex.homeomorphI_symm_one

@[simp, grind =]
lemma simplexHomeomorphUnitIcc_symm_apply_zero :
    simplexHomeomorphUnitIcc.symm 0 = Convexity.StdSimplex.single 0 :=
  Convexity.StdSimplex.homeomorphI_symm_zero

/-- Homeomorphism between the coordinate $1$-simplex `simplexSet2` and `unitInterval`. -/
noncomputable def simplexCoordsHomeomorphUnitIcc : simplexSet2 ≃ₜ unitInterval :=
  simplexHomeomorphCoords.symm.trans simplexHomeomorphUnitIcc

lemma simplexCoordsHomeomorphUnitIcc_def :
    simplexCoordsHomeomorphUnitIcc = simplexHomeomorphCoords.symm.trans simplexHomeomorphUnitIcc :=
  rfl

@[simp, grind =]
lemma simplexCoordsHomeomorphUnitIcc_apply_coe (p : simplexSet2) :
    (simplexCoordsHomeomorphUnitIcc p : ℝ) = p.1.2 := by simp [simplexCoordsHomeomorphUnitIcc_def]

@[simp, grind =]
lemma simplexCoordsHomeomorphUnitIcc_symm_apply_coe (t : unitInterval) :
    (simplexCoordsHomeomorphUnitIcc.symm t : ℝ × ℝ) = (1 - (t : ℝ), (t : ℝ)) := by
  have h1 : (simplexHomeomorphUnitIcc.symm t).weights 1 = (t : ℝ) := by
    rw [← simplexHomeomorphUnitIcc_apply_coe, simplexHomeomorphUnitIcc.apply_symm_apply]
  have h0 : (simplexHomeomorphUnitIcc.symm t).weights 0 = 1 - (t : ℝ) := by
    linarith [(simplexHomeomorphUnitIcc.symm t).total_fin_two]
  change ((simplexHomeomorphUnitIcc.symm t).weights 0,
    (simplexHomeomorphUnitIcc.symm t).weights 1) = (1 - (t : ℝ), (t : ℝ))
  rw [h0, h1]

/-- Restriction of univariate real polynomials to $[0, 1]$ is injective into $C([0, 1], \mathbb{R})$
because $[0, 1]$ is infinite and any nonzero polynomial has finitely many roots. -/
theorem injective_toContinuousMapOnAlgHom_unitInterval :
    Function.Injective (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)) := by
  intro p q hpq
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot (p - q) ((Set.Icc_infinite zero_lt_one).mono ?_)
  intro x hx
  simpa [Polynomial.IsRoot, sub_eq_zero] using DFunLike.congr_fun hpq ⟨x, hx⟩

/-- The real vector space $C([0, 1], \mathbb{R})$ of continuous functions on the unit interval is
infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_continuousMap_unitInterval :
    ¬ FiniteDimensional ℝ C(unitInterval, ℝ) := fun _ ↦
  Polynomial.not_finite <| Module.Finite.of_injective
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)).toLinearMap
    injective_toContinuousMapOnAlgHom_unitInterval

/-- The coordinate identity function $t \mapsto t$ as an element of $C([0, 1], \mathbb{R})$. -/
def unitIntervalId : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

lemma unitIntervalId_def : unitIntervalId = ⟨Subtype.val, continuous_subtype_val⟩ := rfl

@[simp, grind =]
lemma unitIntervalId_apply (t : unitInterval) : unitIntervalId t = (t : ℝ) := rfl

/-- `unitIntervalId` coincides with the restriction of the polynomial $X$ to $[0, 1]$. -/
lemma unitIntervalId_eq_toContinuousMapOn_X :
    unitIntervalId = Polynomial.X.toContinuousMapOn (Set.Icc (0 : ℝ) 1) := by ext t; simp

/-! ### Binary Scoring Rules -/

/-- A binary real-valued scoring rule $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ is continuous
when both component functions $p \mapsto S(p, 0)$ and $p \mapsto S(p, 1)$ are continuous on
$\Delta_1$. -/
def IsContinuousScoringRule (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) : Prop :=
  Continuous (fun p ↦ S p 0) ∧ Continuous (fun p ↦ S p 1)

lemma isContinuousScoringRule_def (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) :
    IsContinuousScoringRule S ↔ Continuous (fun p ↦ S p 0) ∧ Continuous (fun p ↦ S p 1) := Iff.rfl

@[simp, grind =]
lemma isContinuousScoringRule_iff (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) :
    IsContinuousScoringRule S ↔ Continuous (fun p ↦ S p 0) ∧ Continuous (fun p ↦ S p 1) := Iff.rfl

/-- Construct a binary scoring rule on $\Delta_1 \times \{0, 1\}$ from a pair of continuous
functions $f_0, f_1 \in C([0, 1], \mathbb{R})$ via the identification $\Delta_1 \simeq [0, 1]$. -/
noncomputable def scoringRuleOfContinuousMaps (f₀ f₁ : C(unitInterval, ℝ))
    (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) : ℝ :=
  if y = 0 then f₀ (simplexHomeomorphUnitIcc p) else f₁ (simplexHomeomorphUnitIcc p)

lemma scoringRuleOfContinuousMaps_def (f₀ f₁ : C(unitInterval, ℝ))
    (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) :
    scoringRuleOfContinuousMaps f₀ f₁ p y =
      if y = 0 then f₀ (simplexHomeomorphUnitIcc p) else f₁ (simplexHomeomorphUnitIcc p) := rfl

@[simp, grind =]
lemma scoringRuleOfContinuousMaps_zero (f₀ f₁ : C(unitInterval, ℝ))
    (p : Convexity.StdSimplex ℝ (Fin 2)) :
    scoringRuleOfContinuousMaps f₀ f₁ p 0 = f₀ (simplexHomeomorphUnitIcc p) := rfl

@[simp, grind =]
lemma scoringRuleOfContinuousMaps_one (f₀ f₁ : C(unitInterval, ℝ))
    (p : Convexity.StdSimplex ℝ (Fin 2)) :
    scoringRuleOfContinuousMaps f₀ f₁ p 1 = f₁ (simplexHomeomorphUnitIcc p) := rfl

/-- Any binary scoring rule induced by two continuous functions on $[0, 1]$ is continuous. -/
theorem isContinuousScoringRule_scoringRuleOfContinuousMaps (f₀ f₁ : C(unitInterval, ℝ)) :
    IsContinuousScoringRule (scoringRuleOfContinuousMaps f₀ f₁) :=
  ⟨f₀.continuous.comp simplexHomeomorphUnitIcc.continuous,
    f₁.continuous.comp simplexHomeomorphUnitIcc.continuous⟩

/-- Every continuous binary scoring rule on $\Delta_1 \times \{0, 1\}$ arises from a pair of
continuous functions in $C([0, 1], \mathbb{R})$ via `simplexHomeomorphUnitIcc`. -/
theorem exists_continuousMaps_of_isContinuousScoringRule
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} (hS : IsContinuousScoringRule S) :
    ∃ f₀ f₁ : C(unitInterval, ℝ), scoringRuleOfContinuousMaps f₀ f₁ = S := by
  refine ⟨⟨fun t ↦ S (simplexHomeomorphUnitIcc.symm t) 0,
      hS.1.comp simplexHomeomorphUnitIcc.symm.continuous⟩,
    ⟨fun t ↦ S (simplexHomeomorphUnitIcc.symm t) 1,
      hS.2.comp simplexHomeomorphUnitIcc.symm.continuous⟩, ?_⟩
  funext p y; fin_cases y <;> simp

/-- The Tjur identity scoring rule $S(p, y) = p_1$, sending a probability distribution
$p = (p_0, p_1) \in \Delta_1$ and any binary outcome $y \in \{0, 1\}$ to $p_1 \in [0, 1]$. -/
noncomputable def tjurIdentityScoringRule
    (p : Convexity.StdSimplex ℝ (Fin 2)) (_y : Fin 2) : ℝ :=
  (simplexHomeomorphUnitIcc p : ℝ)

lemma tjurIdentityScoringRule_def (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) :
    tjurIdentityScoringRule p y = (simplexHomeomorphUnitIcc p : ℝ) := rfl

@[simp, grind =]
lemma tjurIdentityScoringRule_apply (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) :
    tjurIdentityScoringRule p y = p.weights 1 :=
  simplexHomeomorphUnitIcc_apply_coe p

/-- `tjurIdentityScoringRule` equals `scoringRuleOfContinuousMaps unitIntervalId unitIntervalId`. -/
lemma tjurIdentityScoringRule_eq_scoringRuleOfContinuousMaps :
    tjurIdentityScoringRule = scoringRuleOfContinuousMaps unitIntervalId unitIntervalId := by
  funext p y; fin_cases y <;> rfl

/-- The Tjur identity scoring rule is continuous. -/
theorem isContinuousScoringRule_tjurIdentityScoringRule :
    IsContinuousScoringRule tjurIdentityScoringRule := by
  rw [tjurIdentityScoringRule_eq_scoringRuleOfContinuousMaps]
  exact isContinuousScoringRule_scoringRuleOfContinuousMaps unitIntervalId unitIntervalId

/-- The binary Brier scoring rule $S(p, y) = (1 - p_y)^2$ on $\Delta_1 \times \{0, 1\}$. -/
noncomputable def brierScoringRule (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) : ℝ :=
  (1 - p.weights y) ^ 2

lemma brierScoringRule_def (p : Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2) :
    brierScoringRule p y = (1 - p.weights y) ^ 2 := rfl

/-- The binary Brier scoring rule is continuous. -/
theorem isContinuousScoringRule_brierScoringRule :
    IsContinuousScoringRule brierScoringRule :=
  ⟨(continuous_const.sub (Convexity.StdSimplex.continuous_weights_apply ℝ 0)).pow 2,
    (continuous_const.sub (Convexity.StdSimplex.continuous_weights_apply ℝ 1)).pow 2⟩

/-! ### Sample Outcome Sets, Tjur's $R^2$, $Av_S$, and $Ev_S$ -/

/-- The index set $\mathcal{X}_1 = \{i \in [n] \mid y_i = 1\}$ of positive binary outcomes. -/
def posOutcomeSet {n : ℕ} (y : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ y i = 1)

lemma posOutcomeSet_def {n : ℕ} (y : Fin n → Fin 2) :
    posOutcomeSet y = Finset.univ.filter (fun i ↦ y i = 1) := rfl

/-- The index set $\mathcal{X}_0 = \{i \in [n] \mid y_i = 0\}$ of negative binary outcomes. -/
def negOutcomeSet {n : ℕ} (y : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ y i = 0)

lemma negOutcomeSet_def {n : ℕ} (y : Fin n → Fin 2) :
    negOutcomeSet y = Finset.univ.filter (fun i ↦ y i = 0) := rfl

@[simp, grind =]
lemma mem_posOutcomeSet_iff {n : ℕ} (y : Fin n → Fin 2) (i : Fin n) :
    i ∈ posOutcomeSet y ↔ y i = 1 := by simp [posOutcomeSet_def]

@[simp, grind =]
lemma mem_negOutcomeSet_iff {n : ℕ} (y : Fin n → Fin 2) (i : Fin n) :
    i ∈ negOutcomeSet y ↔ y i = 0 := by simp [negOutcomeSet_def]

/-- `posOutcomeSet y` and `negOutcomeSet y` are disjoint. -/
lemma disjoint_posOutcomeSet_negOutcomeSet {n : ℕ} (y : Fin n → Fin 2) :
    Disjoint (posOutcomeSet y) (negOutcomeSet y) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi0
  rw [mem_posOutcomeSet_iff, mem_negOutcomeSet_iff] at *
  rw [hi1] at hi0
  exact absurd hi0 (by decide)

@[simp, grind =]
lemma posOutcomeSet_union_negOutcomeSet {n : ℕ} (y : Fin n → Fin 2) :
    posOutcomeSet y ∪ negOutcomeSet y = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_posOutcomeSet_iff, mem_negOutcomeSet_iff,
    Finset.mem_univ, iff_true]
  rcases y i with ⟨_ | _ | k, hk⟩
  · simp
  · simp
  · linarith

/-- The cardinalities of $\mathcal{X}_1$ and $\mathcal{X}_0$ sum to the sample size $n$. -/
lemma card_posOutcomeSet_add_card_negOutcomeSet {n : ℕ} (y : Fin n → Fin 2) :
    (posOutcomeSet y).card + (negOutcomeSet y).card = n := by
  rw [← Finset.card_union_of_disjoint (disjoint_posOutcomeSet_negOutcomeSet y),
    posOutcomeSet_union_negOutcomeSet, Finset.card_univ, Fintype.card_fin]

/-- Any sum over `Fin n` splits over `posOutcomeSet y` and `negOutcomeSet y`. -/
lemma sum_pos_add_sum_neg {n : ℕ} (y : Fin n → Fin 2) (f : Fin n → ℝ) :
    (∑ i ∈ posOutcomeSet y, f i) + (∑ i ∈ negOutcomeSet y, f i) = ∑ i : Fin n, f i := by
  rw [← Finset.sum_union (disjoint_posOutcomeSet_negOutcomeSet y),
    posOutcomeSet_union_negOutcomeSet]

/-- Tjur's $R^2$ (coefficient of discrimination) for predicted probabilities $\hat{p}_i$ and
binary outcomes $y_i \in \{0, 1\}$, defined as the mean of $\hat{p}_i$ over $\mathcal{X}_1$
minus its mean over $\mathcal{X}_0$ (`0` on an empty class by totalized division). -/
noncomputable def tjurRSquared {n : ℕ} (p : Fin n → ℝ) (y : Fin n → Fin 2) : ℝ :=
  (∑ i ∈ posOutcomeSet y, p i) / (posOutcomeSet y).card -
    (∑ i ∈ negOutcomeSet y, p i) / (negOutcomeSet y).card

lemma tjurRSquared_def {n : ℕ} (p : Fin n → ℝ) (y : Fin n → Fin 2) :
    tjurRSquared p y =
      (∑ i ∈ posOutcomeSet y, p i) / (posOutcomeSet y).card -
        (∑ i ∈ negOutcomeSet y, p i) / (negOutcomeSet y).card := rfl

private lemma avg_finset_nonneg {n : ℕ} {s : Finset (Fin n)} {p : Fin n → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) : 0 ≤ (∑ i ∈ s, p i) / (s.card : ℝ) :=
  div_nonneg (Finset.sum_nonneg hp) (Nat.cast_nonneg _)

private lemma avg_finset_le_one {n : ℕ} {s : Finset (Fin n)} {p : Fin n → ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) : (∑ i ∈ s, p i) / (s.card : ℝ) ≤ 1 := by
  by_cases hs : s.card = 0
  · simp [hs]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))]
    calc ∑ i ∈ s, p i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hp
      _ = (s.card : ℝ) := by simp

private lemma avg_finset_eq_one_iff {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {p : Fin n → ℝ} (hp : ∀ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, p i) / (s.card : ℝ) = 1 ↔ ∀ i ∈ s, p i = 1 := by
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hs.card_ne_zero)]
  have hsum : (∑ i ∈ s, p i = (s.card : ℝ)) ↔ ∑ i ∈ s, (1 - p i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_eq_zero, eq_comm]
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun i hi ↦ sub_nonneg.mpr (hp i hi))]
  exact ⟨fun h i hi ↦ by linarith [h i hi], fun h i hi ↦ by rw [h i hi, sub_self]⟩

private lemma avg_finset_eq_zero_iff {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {p : Fin n → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i) / (s.card : ℝ) = 0 ↔ ∀ i ∈ s, p i = 0 := by
  rw [div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hs.card_ne_zero),
    Finset.sum_eq_zero_iff_of_nonneg hp]

/-- Whenever all predicted probabilities lie in $[0, 1]$, `tjurRSquared p y` lies in $[-1, 1]$. -/
theorem tjurRSquared_mem_Icc {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (y : Fin n → Fin 2) :
    tjurRSquared p y ∈ Set.Icc (-1) 1 := by
  have hpos0 := avg_finset_nonneg (s := posOutcomeSet y) (fun i _ ↦ (hp i).1)
  have hpos1 := avg_finset_le_one (s := posOutcomeSet y) (fun i _ ↦ (hp i).2)
  have hneg0 := avg_finset_nonneg (s := negOutcomeSet y) (fun i _ ↦ (hp i).1)
  have hneg1 := avg_finset_le_one (s := negOutcomeSet y) (fun i _ ↦ (hp i).2)
  rw [tjurRSquared_def, Set.mem_Icc]
  constructor <;> linarith

/-- When all predicted probabilities lie in $[0, 1]$ and `posOutcomeSet y` is nonempty,
`tjurRSquared p y = 1` holds if and only if $p_i = 1$ for every $i \in \mathcal{X}_1$ and
$p_i = 0$ for every $i \in \mathcal{X}_0$. -/
theorem tjurRSquared_eq_one_iff {n : ℕ} {p : Fin n → ℝ} {y : Fin n → Fin 2}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hpos : (posOutcomeSet y).Nonempty) :
    tjurRSquared p y = 1 ↔
      (∀ i ∈ posOutcomeSet y, p i = 1) ∧ (∀ i ∈ negOutcomeSet y, p i = 0) := by
  have hpos1 := avg_finset_le_one (s := posOutcomeSet y) (fun i _ ↦ (hp i).2)
  have hneg0 := avg_finset_nonneg (s := negOutcomeSet y) (fun i _ ↦ (hp i).1)
  have hsplit : tjurRSquared p y = 1 ↔
      (∑ i ∈ posOutcomeSet y, p i) / (posOutcomeSet y).card = 1 ∧
        (∑ i ∈ negOutcomeSet y, p i) / (negOutcomeSet y).card = 0 := by
    rw [tjurRSquared_def]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h0⟩ ↦ by linarith⟩
  rw [hsplit, avg_finset_eq_one_iff hpos (fun i _ ↦ (hp i).2)]
  refine and_congr_right fun _ ↦ ?_
  by_cases hneg : (negOutcomeSet y).Nonempty
  · exact avg_finset_eq_zero_iff hneg (fun i _ ↦ (hp i).1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hneg]

/-- Sample average $Av_S((\hat{p}_i, y_i)_{i \in [n]}) = n^{-1} \sum_{i \in [n]} S(\hat{p}_i, y_i)$
of a binary scoring rule $S$ over $n$ observations (`0` when $n = 0$ by totalized division). -/
noncomputable def avgScoringRule {n : ℕ} (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) : ℝ :=
  (∑ i : Fin n, S (p i) (y i)) / (n : ℝ)

lemma avgScoringRule_def {n : ℕ} (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) :
    avgScoringRule S p y = (∑ i : Fin n, S (p i) (y i)) / (n : ℝ) := rfl

@[simp, grind =]
lemma avgScoringRule_zero (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin 0 → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 0 → Fin 2) :
    avgScoringRule S p y = 0 := by simp [avgScoringRule_def]

/-- Partitioning `avgScoringRule` over `posOutcomeSet y` and `negOutcomeSet y`. -/
lemma avgScoringRule_eq_sum_pos_add_sum_neg {n : ℕ}
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) :
    avgScoringRule S p y =
      ((∑ i ∈ posOutcomeSet y, S (p i) 1) + (∑ i ∈ negOutcomeSet y, S (p i) 0)) / (n : ℝ) := by
  rw [avgScoringRule_def, ← sum_pos_add_sum_neg y]
  congr 2
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(mem_posOutcomeSet_iff y i).mp hi]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [(mem_negOutcomeSet_iff y i).mp hi]

/-- Generalized Tjur-type evaluation $Ev_S((\hat{p}_i, y_i)_{i \in [n]})$, defined as the mean
of $S(\hat{p}_i, 1)$ over $\mathcal{X}_1$ minus the mean of $S(\hat{p}_i, 0)$ over
$\mathcal{X}_0$ (`0` on an empty class by totalized division). -/
noncomputable def evalScoringRule {n : ℕ} (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) : ℝ :=
  (∑ i ∈ posOutcomeSet y, S (p i) 1) / (posOutcomeSet y).card -
    (∑ i ∈ negOutcomeSet y, S (p i) 0) / (negOutcomeSet y).card

lemma evalScoringRule_def {n : ℕ} (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) :
    evalScoringRule S p y =
      (∑ i ∈ posOutcomeSet y, S (p i) 1) / (posOutcomeSet y).card -
        (∑ i ∈ negOutcomeSet y, S (p i) 0) / (negOutcomeSet y).card := rfl

/-- If $S(\hat{p}, 0) = S(\hat{p}, 1) = \hat{p}_1$ for all $\hat{p} \in \Delta_1$, then the
generalized scoring evaluation $Ev_S$ reduces to Tjur's $R^2$. -/
theorem evalScoringRule_eq_tjurRSquared_of_eq {n : ℕ}
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ}
    (hS₀ : ∀ q : Convexity.StdSimplex ℝ (Fin 2), S q 0 = (simplexHomeomorphUnitIcc q : ℝ))
    (hS₁ : ∀ q : Convexity.StdSimplex ℝ (Fin 2), S q 1 = (simplexHomeomorphUnitIcc q : ℝ))
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) :
    evalScoringRule S p y =
      tjurRSquared (fun i ↦ (simplexHomeomorphUnitIcc (p i) : ℝ)) y := by
  simp only [evalScoringRule_def, tjurRSquared_def, hS₀, hS₁]

/-- Specializing `evalScoringRule` to `tjurIdentityScoringRule` recovers `tjurRSquared`. -/
theorem evalScoringRule_tjurIdentityScoringRule {n : ℕ}
    (p : Fin n → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin n → Fin 2) :
    evalScoringRule tjurIdentityScoringRule p y =
      tjurRSquared (fun i ↦ (simplexHomeomorphUnitIcc (p i) : ℝ)) y :=
  evalScoringRule_eq_tjurRSquared_of_eq (fun _ ↦ rfl) (fun _ ↦ rfl) p y

/-- Non-degenerate benchmark evaluation on `Fin 2`: a balanced binary sample `![0, 1]` with
sharp predictions `(single 0, single 1)` achieves $R^2_{\mathrm{Tjur}} = 1$,
$Ev_{\mathrm{id}} = 1$, and Brier average $Av_{\mathrm{Brier}} = 0$. -/
theorem scoringMetrics_benchmark_fin_two :
    ∃ (p : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (y : Fin 2 → Fin 2),
      (posOutcomeSet y).Nonempty ∧ (negOutcomeSet y).Nonempty ∧
      tjurRSquared (fun i ↦ (simplexHomeomorphUnitIcc (p i) : ℝ)) y = 1 ∧
      evalScoringRule tjurIdentityScoringRule p y = 1 ∧
      avgScoringRule brierScoringRule p y = 0 := by
  let p₀ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) :=
    ![Convexity.StdSimplex.single 0, Convexity.StdSimplex.single 1]
  have htjur : tjurRSquared (fun i ↦ (simplexHomeomorphUnitIcc (p₀ i) : ℝ)) ![0, 1] = 1 :=
    (tjurRSquared_eq_one_iff (fun i ↦ (simplexHomeomorphUnitIcc _).2) ⟨1, by simp⟩).mpr
      ⟨fun i hi ↦ by fin_cases i <;> simp [p₀] at hi ⊢,
       fun i hi ↦ by fin_cases i <;> simp [p₀] at hi ⊢⟩
  refine ⟨p₀, ![0, 1], ⟨1, by simp⟩, ⟨0, by simp⟩, htjur,
    (evalScoringRule_tjurIdentityScoringRule p₀ ![0, 1]).trans htjur, ?_⟩
  rw [avgScoringRule_def, Fin.sum_univ_two]; simp [p₀, brierScoringRule_def]

end Papers.arxiv_2411_05391
