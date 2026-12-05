module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, "Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach", arXiv:2409.00493 (v1),
https://arxiv.org/abs/2409.00493. Original paper copyright (c) 2024 Amir Noori, Babak Tavassoli,
Alireza Fereidunian, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import Papers.arxiv_2409_00493.ProsumerModel

/-!
# Contextual Stochastic Optimization, Bi-level Prediction, and Collaborative kNN Weights

Formalization of Sections III-A, III-B, and III-C of Amir Noori, Babak Tavassoli, and Alireza
Fereidunian, *Evaluation of Prosumer Networks for Peak Load Management in Iran: A Distributed
Contextual Stochastic Optimization Approach* (`arXiv:2409.00493v1`):

* **Section III-A (Contextual Stochastic Optimization, Eq. `\eqref{CSO}`)**: real vector-space
  structure on `PriceScenario N T`, linearity of `energyTradingCost` and affine preservation of
  `prosumerTotalCost` in price scenarios, convexity, continuity, and Weierstrass attainment for
  the empirical weighted CSO objective `weightedCSOObjective`, concavity (Jensen bound) of the
  optimal cost functional in `PriceScenario`, and the value of contextual information under finite
  covariate partitions.
* **Section III-B (Bi-level Integrated Prediction and Optimization, Eq. `\eqref{CSOKNN}`)**:
  lower-level optimality `IsLowerLevelOptimal`, bi-level feasibility `IsBilevelFeasible`,
  upper-level prescriptive cost `bilevelUpperObjective`, existence of optimal lower-level response
  policies, and the hindsight oracle lower bound.
* **Section III-C (Distributed Collaborative kNN Weights)**: local and neighbor-mixed CKNN weight
  constructions `localKnnFixedWeights`, `localKnnWeights`, `distributedKnnFixedWeights`, and
  `distributedKnnWeights` built on `ProbabilityTheory.knnFixedWeight`, `knnWeight`, `mixWeights`,
  and `avgFamilyWeights`, with nonnegativity, simplex normalization, boundary reductions at
  `γ = 0, 1`, and a concrete non-degenerate benchmark witness on `tableOneCommunity`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2409_00493`:

* **Scenario algebra & Section III-A**: `PriceScenario.equivProd`, `energyTradingCost_sum_scenario`,
  `prosumerTotalCost_affine_scenario`, `weightedCSOObjective`,
  `weightedCSOObjective_eq_prosumerTotalCost_of_sum_eq_one`, `convexOn_weightedCSOObjective`,
  `continuous_weightedCSOObjective`, `exists_isMinOn_weightedCSOObjective`,
  `sInf_le_prosumerTotalCost_affine`, `sInf_prosumerTotalCost_affine_le`,
  `value_of_contextual_information_partition`.
* **Section III-B**: `IsLowerLevelOptimal`, `IsBilevelFeasible`, `bilevelUpperObjective`,
  `exists_lowerLevelOptimal_policy`, `hindsight_le_bilevelUpperObjective`,
  `bilevelUpperObjective_eq_hindsight_of_single_weights`.
* **Section III-C & CKNN witness**: `localKnnFixedWeights`, `localKnnWeights`,
  `distributedKnnFixedWeights`, `distributedKnnWeights`, `distributedKnnFixedWeights_nonneg`,
  `distributedKnnWeights_nonneg`, `sum_distributedKnnFixedWeights_le_one`,
  `sum_distributedKnnWeights_le_one`, `sum_distributedKnnWeights_eq_one`,
  `sum_distributedKnnFixedWeights_eq_one_of_injective_dist`, `distributedKnnWeights_one`,
  `distributedKnnWeights_zero`, `tableOneCknnAdvantage`.

## Source correspondence

Anchored to `MyManuscript25.tex` (`arXiv:2409.00493v1`):

* Section III-A: `PriceScenario` algebraic instances,
  `prosumerTotalCost_affine_scenario`, `weightedCSOObjective`,
  `exists_isMinOn_weightedCSOObjective`, `sInf_prosumerTotalCost_affine_le`,
  `value_of_contextual_information_partition`.
* Section III-B: `IsLowerLevelOptimal`, `IsBilevelFeasible`,
  `bilevelUpperObjective`, `exists_lowerLevelOptimal_policy`, `hindsight_le_bilevelUpperObjective`.
* Section III-C (lines 286–305): `localKnnFixedWeights`, `localKnnWeights`,
  `distributedKnnFixedWeights`, `distributedKnnWeights`, and normalization/boundary theorems.
-/

@[expose] public section

namespace Papers.arxiv_2409_00493

open ProbabilityTheory

namespace PriceScenario

/-- Equivalence between `PriceScenario N T` and the product of its three price profiles. -/
def equivProd (N : Type*) (T : ℕ) :
    PriceScenario N T ≃ (Fin T → ℝ) × (Fin T → ℝ) × (N → Fin T → ℝ) where
  toFun Y := (Y.dayAheadPrice, Y.realTimePrice, Y.p2pPrice)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv Y := by cases Y; rfl
  right_inv x := by rcases x with ⟨_, _, _⟩; rfl

section Algebra

variable {N : Type*} {T : ℕ}

/-- Zero price scenario with zero day-ahead, real-time, and P2P prices across all periods. -/
instance : Zero (PriceScenario N T) := ⟨⟨0, 0, 0⟩⟩

/-- Pointwise addition of price scenarios. -/
instance : Add (PriceScenario N T) :=
  ⟨fun Y₁ Y₂ ↦ ⟨Y₁.dayAheadPrice + Y₂.dayAheadPrice, Y₁.realTimePrice + Y₂.realTimePrice,
    Y₁.p2pPrice + Y₂.p2pPrice⟩⟩

/-- Pointwise negation of a price scenario. -/
instance : Neg (PriceScenario N T) :=
  ⟨fun Y ↦ ⟨-Y.dayAheadPrice, -Y.realTimePrice, -Y.p2pPrice⟩⟩

/-- Pointwise subtraction of a price scenario. -/
instance : Sub (PriceScenario N T) :=
  ⟨fun Y₁ Y₂ ↦ ⟨Y₁.dayAheadPrice - Y₂.dayAheadPrice, Y₁.realTimePrice - Y₂.realTimePrice,
    Y₁.p2pPrice - Y₂.p2pPrice⟩⟩

/-- Scalar multiplication of a price scenario by a scalar in `R`. -/
instance {R : Type*} [SMul R ℝ] : SMul R (PriceScenario N T) :=
  ⟨fun c Y ↦ ⟨c • Y.dayAheadPrice, c • Y.realTimePrice, c • Y.p2pPrice⟩⟩

@[simp, grind =] theorem zero_dayAheadPrice : (0 : PriceScenario N T).dayAheadPrice = 0 := rfl
@[simp, grind =] theorem zero_realTimePrice : (0 : PriceScenario N T).realTimePrice = 0 := rfl
@[simp, grind =] theorem zero_p2pPrice : (0 : PriceScenario N T).p2pPrice = 0 := rfl

@[simp, grind =] theorem add_dayAheadPrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ + Y₂).dayAheadPrice = Y₁.dayAheadPrice + Y₂.dayAheadPrice := rfl
@[simp, grind =] theorem add_realTimePrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ + Y₂).realTimePrice = Y₁.realTimePrice + Y₂.realTimePrice := rfl
@[simp, grind =] theorem add_p2pPrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ + Y₂).p2pPrice = Y₁.p2pPrice + Y₂.p2pPrice := rfl

@[simp, grind =] theorem neg_dayAheadPrice (Y : PriceScenario N T) :
    (-Y).dayAheadPrice = -Y.dayAheadPrice := rfl
@[simp, grind =] theorem neg_realTimePrice (Y : PriceScenario N T) :
    (-Y).realTimePrice = -Y.realTimePrice := rfl
@[simp, grind =] theorem neg_p2pPrice (Y : PriceScenario N T) :
    (-Y).p2pPrice = -Y.p2pPrice := rfl

@[simp, grind =] theorem sub_dayAheadPrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ - Y₂).dayAheadPrice = Y₁.dayAheadPrice - Y₂.dayAheadPrice := rfl
@[simp, grind =] theorem sub_realTimePrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ - Y₂).realTimePrice = Y₁.realTimePrice - Y₂.realTimePrice := rfl
@[simp, grind =] theorem sub_p2pPrice (Y₁ Y₂ : PriceScenario N T) :
    (Y₁ - Y₂).p2pPrice = Y₁.p2pPrice - Y₂.p2pPrice := rfl

@[simp, grind =] theorem smul_dayAheadPrice {R : Type*} [SMul R ℝ] (c : R)
    (Y : PriceScenario N T) : (c • Y).dayAheadPrice = c • Y.dayAheadPrice := rfl
@[simp, grind =] theorem smul_realTimePrice {R : Type*} [SMul R ℝ] (c : R)
    (Y : PriceScenario N T) : (c • Y).realTimePrice = c • Y.realTimePrice := rfl
@[simp, grind =] theorem smul_p2pPrice {R : Type*} [SMul R ℝ] (c : R)
    (Y : PriceScenario N T) : (c • Y).p2pPrice = c • Y.p2pPrice := rfl

@[simp, grind =] theorem equivProd_apply (Y : PriceScenario N T) :
    equivProd N T Y = (Y.dayAheadPrice, Y.realTimePrice, Y.p2pPrice) := rfl

/-- Additive commutative group structure on `PriceScenario N T`. -/
instance : AddCommGroup (PriceScenario N T) :=
  (equivProd N T).injective.addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `PriceScenario N T`. -/
instance : Module ℝ (PriceScenario N T) :=
  (equivProd N T).injective.module ℝ
    { toFun := equivProd N T, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

end Algebra

end PriceScenario

noncomputable section ContextualStochasticOpt

variable {N : Type*} {T : ℕ}

/-- `energyTradingCost` vanishes at the zero price scenario. -/
@[simp, grind =] theorem energyTradingCost_zero_scenario (neighbors : Finset N)
    (z : ProsumerSchedule N T) : energyTradingCost neighbors 0 z = 0 := by
  simp [energyTradingCost_def]

/-- Additivity of `energyTradingCost` in the price scenario argument. -/
@[simp, grind =] theorem energyTradingCost_add_scenario (neighbors : Finset N)
    (Y₁ Y₂ : PriceScenario N T) (z : ProsumerSchedule N T) :
    energyTradingCost neighbors (Y₁ + Y₂) z =
      energyTradingCost neighbors Y₁ z + energyTradingCost neighbors Y₂ z := by
  simp only [energyTradingCost_def, PriceScenario.add_dayAheadPrice,
    PriceScenario.add_realTimePrice, PriceScenario.add_p2pPrice, Pi.add_apply, add_dotProduct,
    Finset.sum_add_distrib]
  ring

/-- Homogeneity of `energyTradingCost` with respect to scalar multiplication of price scenarios. -/
@[simp, grind =] theorem energyTradingCost_smul_scenario (neighbors : Finset N) (c : ℝ)
    (Y : PriceScenario N T) (z : ProsumerSchedule N T) :
    energyTradingCost neighbors (c • Y) z = c * energyTradingCost neighbors Y z := by
  simp only [energyTradingCost_def, PriceScenario.smul_dayAheadPrice,
    PriceScenario.smul_realTimePrice, PriceScenario.smul_p2pPrice, Pi.smul_apply, smul_dotProduct,
    smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Finite linear combinations of price scenarios commute with `energyTradingCost`. -/
theorem energyTradingCost_sum_scenario {ι : Type*} (s : Finset ι) (neighbors : Finset N)
    (w : ι → ℝ) (Y : ι → PriceScenario N T) (z : ProsumerSchedule N T) :
    energyTradingCost neighbors (∑ i ∈ s, w i • Y i) z =
      ∑ i ∈ s, w i * energyTradingCost neighbors (Y i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.sum_insert ha, energyTradingCost_add_scenario,
      energyTradingCost_smul_scenario, ih]

/-- Affine preservation of `prosumerTotalCost` in `PriceScenario` under weights summing to `1`. -/
theorem prosumerTotalCost_affine_scenario {ι : Type*} (s : Finset ι)
    (P : ProsumerParams N T) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 1)
    (Y : ι → PriceScenario N T) (z : ProsumerSchedule N T) :
    prosumerTotalCost P (∑ i ∈ s, w i • Y i) z =
      ∑ i ∈ s, w i * prosumerTotalCost P (Y i) z := by
  simp only [prosumerTotalCost_def, energyTradingCost_sum_scenario, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

/-- Empirical weighted contextual stochastic optimization (CSO) objective
`∑ i, w i * prosumerTotalCost P (Y i) z` for Eq. `\eqref{CSO}` and Section III-B. -/
def weightedCSOObjective {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (w : κ → ℝ) (z : ProsumerSchedule N T) : ℝ :=
  ∑ i : κ, w i * prosumerTotalCost P (Y i) z

/-- Unfolding lemma for `weightedCSOObjective`. -/
theorem weightedCSOObjective_def {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (w : κ → ℝ) (z : ProsumerSchedule N T) :
    weightedCSOObjective P Y w z = ∑ i : κ, w i * prosumerTotalCost P (Y i) z := rfl

/-- When weights sum to `1`, `weightedCSOObjective P Y w z` equals the single-scenario cost at the
weighted average scenario `∑ i, w i • Y i`. -/
theorem weightedCSOObjective_eq_prosumerTotalCost_of_sum_eq_one {κ : Type*} [Fintype κ]
    (P : ProsumerParams N T) (Y : κ → PriceScenario N T) {w : κ → ℝ} (hw : ∑ i : κ, w i = 1)
    (z : ProsumerSchedule N T) :
    weightedCSOObjective P Y w z = prosumerTotalCost P (∑ i : κ, w i • Y i) z :=
  (prosumerTotalCost_affine_scenario Finset.univ P hw Y z).symm

/-- Convexity of `weightedCSOObjective P Y w` on `Set.univ` for nonnegative weights `w` and
nonnegative degradation/discomfort cost coefficients. -/
theorem convexOn_weightedCSOObjective {κ : Type*} [Fintype κ] {P : ProsumerParams N T}
    (hb_wt : 0 ≤ P.bessWeight) (hs_wt : 0 ≤ P.shiftWeight) (Y : κ → PriceScenario N T)
    {w : κ → ℝ} (hw : ∀ i : κ, 0 ≤ w i) :
    ConvexOn ℝ Set.univ (weightedCSOObjective P Y w) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [weightedCSOObjective_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc := (convexOn_prosumerTotalCost hb_wt hs_wt (Y i)).2
    trivial trivial ha hb hab (x := z₁) (y := z₂)
  simp only [smul_eq_mul] at hc
  calc w i * prosumerTotalCost P (Y i) (a • z₁ + b • z₂)
      ≤ w i * (a * prosumerTotalCost P (Y i) z₁ + b * prosumerTotalCost P (Y i) z₂) :=
        mul_le_mul_of_nonneg_left hc (hw i)
    _ = a * (w i * prosumerTotalCost P (Y i) z₁) + b * (w i * prosumerTotalCost P (Y i) z₂) := by
        ring

/-- Continuity of `weightedCSOObjective P Y w` on `ProsumerSchedule N T`. -/
@[fun_prop] theorem continuous_weightedCSOObjective {κ : Type*} [Fintype κ]
    (P : ProsumerParams N T) (Y : κ → PriceScenario N T) (w : κ → ℝ) :
    Continuous (weightedCSOObjective P Y w) := by
  change Continuous (fun z ↦ weightedCSOObjective P Y w z)
  simp only [weightedCSOObjective_def]
  exact continuous_finset_sum _ fun _ _ ↦ continuous_const.mul (by fun_prop)

/-- Weierstrass existence of a global minimizer of `weightedCSOObjective P Y w` over
`localFeasibleSet P` whenever the feasible set is nonempty. -/
theorem exists_isMinOn_weightedCSOObjective {κ : Type*} [Fintype κ]
    (P : ProsumerParams N T) (Y : κ → PriceScenario N T) (w : κ → ℝ)
    (hne : (localFeasibleSet P).Nonempty) :
    ∃ zStar ∈ localFeasibleSet P,
      IsMinOn (weightedCSOObjective P Y w) (localFeasibleSet P) zStar :=
  (isCompact_localFeasibleSet P).exists_isMinOn hne
    (continuous_weightedCSOObjective P Y w).continuousOn

private lemma bddBelow_image_prosumerTotalCost (P : ProsumerParams N T)
    (Y : PriceScenario N T) : BddBelow (prosumerTotalCost P Y '' localFeasibleSet P) :=
  ((isCompact_localFeasibleSet P).image (continuous_prosumerTotalCost P Y)).bddBelow

/-- Pointwise Jensen / value-of-information inequality: for convex weights `0 ≤ w i` summing to
`1`, the weighted sum of scenario-optimal costs never exceeds the cost of any feasible schedule
`zBar` evaluated at the mean scenario `∑ i ∈ s, w i • Y i`. -/
theorem sInf_le_prosumerTotalCost_affine {ι : Type*} (s : Finset ι)
    (P : ProsumerParams N T) {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (Y : ι → PriceScenario N T) {zBar : ProsumerSchedule N T}
    (hzBar : zBar ∈ localFeasibleSet P) :
    ∑ i ∈ s, w i * sInf (prosumerTotalCost P (Y i) '' localFeasibleSet P) ≤
      prosumerTotalCost P (∑ i ∈ s, w i • Y i) zBar := by
  rw [prosumerTotalCost_affine_scenario s P hw1 Y zBar]
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i hi)
  exact csInf_le (bddBelow_image_prosumerTotalCost P (Y i)) ⟨zBar, hzBar, rfl⟩

/-- Concavity of the optimal prosumer cost functional `Y ↦ sInf (prosumerTotalCost P Y '' Z)` in
`PriceScenario N T`. -/
theorem sInf_prosumerTotalCost_affine_le {ι : Type*} (s : Finset ι)
    (P : ProsumerParams N T) {w : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (Y : ι → PriceScenario N T) (hne : (localFeasibleSet P).Nonempty) :
    ∑ i ∈ s, w i * sInf (prosumerTotalCost P (Y i) '' localFeasibleSet P) ≤
      sInf (prosumerTotalCost P (∑ i ∈ s, w i • Y i) '' localFeasibleSet P) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨zBar, hzBar, rfl⟩
  exact sInf_le_prosumerTotalCost_affine s P hw0 hw1 Y hzBar

/-- Value of contextual information (Section III-A, Eq. `\eqref{CSO}`): for any finite probability
distribution `p` on `Ω` and finite covariate partition `c : Ω → C`, conditioning on covariate
cells `x : C` yields an expected conditional-optimal cost no larger than the unconditional
stochastic optimization optimum `min_{z ∈ Z} 𝔼[C(z; Y)]`. -/
theorem value_of_contextual_information_partition {Ω C : Type*} [Fintype Ω] [Fintype C]
    [DecidableEq C] (P : ProsumerParams N T) {p : Ω → ℝ} (hp0 : ∀ ω : Ω, 0 ≤ p ω)
    (hp1 : ∑ ω : Ω, p ω = 1) (Y : Ω → PriceScenario N T) (c : Ω → C)
    (hne : (localFeasibleSet P).Nonempty) :
    let pX : C → ℝ := fun x ↦ ∑ ω : Ω with c ω = x, p ω
    let Ycond : C → PriceScenario N T := fun x ↦ (pX x)⁻¹ • ∑ ω : Ω with c ω = x, p ω • Y ω
    ∑ x : C, pX x * sInf (prosumerTotalCost P (Ycond x) '' localFeasibleSet P) ≤
      sInf ((fun z ↦ ∑ ω : Ω, p ω * prosumerTotalCost P (Y ω) z) '' localFeasibleSet P) := by
  intro pX Ycond
  have hpX0 : ∀ x ∈ (Finset.univ : Finset C), 0 ≤ pX x := fun x _ ↦
    Finset.sum_nonneg fun ω _ ↦ hp0 ω
  have hpX1 : ∑ x : C, pX x = 1 := by
    simpa [pX] using (Finset.sum_fiberwise (s := Finset.univ) (g := c) (f := p)).trans hp1
  have hcell : ∀ x : C, pX x • Ycond x = ∑ ω : Ω with c ω = x, p ω • Y ω := by
    intro x
    dsimp only [Ycond]
    rcases eq_or_ne (pX x) 0 with h0 | hne0
    · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω : Ω ↦ c ω = x), p ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hp0 ω).mp h0
      rw [h0, zero_smul]
      symm
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      rw [hzero ω hω, zero_smul]
    · rw [smul_smul, mul_inv_cancel₀ hne0, one_smul]
  have hmean : ∑ x : C, pX x • Ycond x = ∑ ω : Ω, p ω • Y ω := by
    simp_rw [hcell]
    exact Finset.sum_fiberwise (s := Finset.univ) (g := c) (f := fun ω ↦ p ω • Y ω)
  have himg : (fun z ↦ ∑ ω : Ω, p ω * prosumerTotalCost P (Y ω) z) '' localFeasibleSet P =
      prosumerTotalCost P (∑ x : C, pX x • Ycond x) '' localFeasibleSet P := by
    ext r
    simp only [Set.mem_image]
    refine ⟨fun ⟨z, hz, hr⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, hr⟩ ↦ ⟨z, hz, ?_⟩⟩
    · rw [hmean, prosumerTotalCost_affine_scenario Finset.univ P hp1 Y z, hr]
    · rw [← hr, hmean, prosumerTotalCost_affine_scenario Finset.univ P hp1 Y z]
  rw [himg]
  exact sInf_prosumerTotalCost_affine_le Finset.univ P hpX0 hpX1 Ycond hne

end ContextualStochasticOpt

noncomputable section BilevelOptimization

variable {N : Type*} {T : ℕ}

/-- Lower-level optimality predicate for Eq. `\eqref{CSOKNN}`: `z` is locally feasible and
minimizes `weightedCSOObjective P Y w` on `localFeasibleSet P`. -/
def IsLowerLevelOptimal {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (w : κ → ℝ) (z : ProsumerSchedule N T) : Prop :=
  z ∈ localFeasibleSet P ∧ IsMinOn (weightedCSOObjective P Y w) (localFeasibleSet P) z

@[simp, grind =] theorem isLowerLevelOptimal_iff {κ : Type*} [Fintype κ]
    {P : ProsumerParams N T} {Y : κ → PriceScenario N T} {w : κ → ℝ}
    {z : ProsumerSchedule N T} :
    IsLowerLevelOptimal P Y w z ↔
      z ∈ localFeasibleSet P ∧ IsMinOn (weightedCSOObjective P Y w) (localFeasibleSet P) z :=
  Iff.rfl

/-- Bi-level feasibility predicate for Eq. `\eqref{CSOKNN}`: each in-sample decision `z i` is
lower-level optimal under weight vector `w i`. -/
def IsBilevelFeasible {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (w : κ → κ → ℝ) (z : κ → ProsumerSchedule N T) : Prop :=
  ∀ i : κ, IsLowerLevelOptimal P Y (w i) (z i)

@[simp, grind =] theorem isBilevelFeasible_iff {κ : Type*} [Fintype κ]
    {P : ProsumerParams N T} {Y : κ → PriceScenario N T} {w : κ → κ → ℝ}
    {z : κ → ProsumerSchedule N T} :
    IsBilevelFeasible P Y w z ↔ ∀ i : κ, IsLowerLevelOptimal P Y (w i) (z i) := Iff.rfl

/-- Upper-level in-sample prescriptive cost objective `∑ i, prosumerTotalCost P (Y i) (z i)` in
Eq. `\eqref{CSOKNN}`. -/
def bilevelUpperObjective {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (z : κ → ProsumerSchedule N T) : ℝ :=
  ∑ i : κ, prosumerTotalCost P (Y i) (z i)

/-- Unfolding lemma for `bilevelUpperObjective`. -/
theorem bilevelUpperObjective_def {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (z : κ → ProsumerSchedule N T) :
    bilevelUpperObjective P Y z = ∑ i : κ, prosumerTotalCost P (Y i) (z i) := rfl

/-- Existence of a bi-level feasible lower-level optimal response policy
`z : κ → ProsumerSchedule N T` for every weight policy `w : κ → κ → ℝ` whenever
`localFeasibleSet P` is nonempty. -/
theorem exists_lowerLevelOptimal_policy {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) (w : κ → κ → ℝ) (hne : (localFeasibleSet P).Nonempty) :
    ∃ z : κ → ProsumerSchedule N T, IsBilevelFeasible P Y w z := by
  classical
  have hex : ∀ i : κ, ∃ zStar, IsLowerLevelOptimal P Y (w i) zStar := fun i ↦ by
    obtain ⟨zStar, hzStar, hmin⟩ := exists_isMinOn_weightedCSOObjective P Y (w i) hne
    exact ⟨zStar, hzStar, hmin⟩
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩

/-- Hindsight oracle lower bound for Eq. `\eqref{CSOKNN}`: for every bi-level feasible pair
`(w, z)`, the upper-level prescriptive cost is at least the sum of scenario-by-scenario oracle
minima. -/
theorem hindsight_le_bilevelUpperObjective {κ : Type*} [Fintype κ] (P : ProsumerParams N T)
    (Y : κ → PriceScenario N T) {w : κ → κ → ℝ} {z : κ → ProsumerSchedule N T}
    (hb : IsBilevelFeasible P Y w z) :
    ∑ i : κ, sInf (prosumerTotalCost P (Y i) '' localFeasibleSet P) ≤
      bilevelUpperObjective P Y z := by
  rw [bilevelUpperObjective_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact csInf_le (bddBelow_image_prosumerTotalCost P (Y i)) ⟨z i, (hb i).1, rfl⟩

/-- Exact attainment of the hindsight oracle lower bound when `w i = Pi.single i 1` assigns unit
mass to each realized scenario `Y i`. -/
theorem bilevelUpperObjective_eq_hindsight_of_single_weights {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : ProsumerParams N T) (Y : κ → PriceScenario N T) {z : κ → ProsumerSchedule N T}
    (hb : IsBilevelFeasible P Y (fun i ↦ Pi.single i (1 : ℝ)) z) :
    bilevelUpperObjective P Y z =
      ∑ i : κ, sInf (prosumerTotalCost P (Y i) '' localFeasibleSet P) := by
  refine le_antisymm ?_ (hindsight_le_bilevelUpperObjective P Y hb)
  rw [bilevelUpperObjective_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine le_csInf ⟨prosumerTotalCost P (Y i) (z i), ⟨z i, (hb i).1, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hmin := (hb i).2 hu
  simp only [weightedCSOObjective_def, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmin
  exact hmin

end BilevelOptimization

noncomputable section DistributedCknn

/-- Fixed-denominator (`1 / k`) local $k$-nearest neighbor weight vector on covariates `X` at
query `x` (Section III-C). -/
def localKnnFixedWeights {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) : κ → ℝ :=
  knnFixedWeight k X x

/-- Unfolding lemma for `localKnnFixedWeights`. -/
theorem localKnnFixedWeights_def {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) :
    localKnnFixedWeights k X x = knnFixedWeight k X x := rfl

@[simp, grind =] theorem localKnnFixedWeights_apply {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    localKnnFixedWeights k X x i = knnFixedWeight k X x i := rfl

/-- Self-normalized (`1 / |N_k|`) local $k$-nearest neighbor weight vector on covariates `X` at
query `x` (tie-safe counterpart to `localKnnFixedWeights`). -/
def localKnnWeights {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) : κ → ℝ :=
  knnWeight k X x

/-- Unfolding lemma for `localKnnWeights`. -/
theorem localKnnWeights_def {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) :
    localKnnWeights k X x = knnWeight k X x := rfl

@[simp, grind =] theorem localKnnWeights_apply {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]
    (k : ℕ) (X : κ → α) (x : α) (i : κ) :
    localKnnWeights k X x i = knnWeight k X x i := rfl

/-- Fixed-denominator (`1 / k`) distributed collaborative $k$-nearest neighbor (CKNN) weight
vector mixing self-query weights (`γ`) and neighbor-averaged query weights (`1 - γ`). -/
def distributedKnnFixedWeights {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) : κ → ℝ :=
  mixWeights γ (localKnnFixedWeights k X xSelf)
    (avgFamilyWeights neighbors fun m ↦ localKnnFixedWeights k X (xNbr m))

/-- Unfolding lemma for `distributedKnnFixedWeights`. -/
theorem distributedKnnFixedWeights_def {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnFixedWeights neighbors γ k X xSelf xNbr =
      mixWeights γ (localKnnFixedWeights k X xSelf)
        (avgFamilyWeights neighbors fun m ↦ localKnnFixedWeights k X (xNbr m)) := rfl

@[simp, grind =] theorem distributedKnnFixedWeights_apply {α κ N : Type*} [PseudoMetricSpace α]
    [Fintype κ] (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α)
    (i : κ) :
    distributedKnnFixedWeights neighbors γ k X xSelf xNbr i =
      γ * knnFixedWeight k X xSelf i +
        (1 - γ) * ((neighbors.card : ℝ)⁻¹ * ∑ m ∈ neighbors, knnFixedWeight k X (xNbr m) i) := rfl

/-- Self-normalized (`1 / |N_k|`) distributed collaborative $k$-nearest neighbor (CKNN) weight
vector mixing self-query weights (`γ`) and neighbor-averaged query weights (`1 - γ`). -/
def distributedKnnWeights {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) : κ → ℝ :=
  mixWeights γ (localKnnWeights k X xSelf)
    (avgFamilyWeights neighbors fun m ↦ localKnnWeights k X (xNbr m))

/-- Unfolding lemma for `distributedKnnWeights`. -/
theorem distributedKnnWeights_def {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnWeights neighbors γ k X xSelf xNbr =
      mixWeights γ (localKnnWeights k X xSelf)
        (avgFamilyWeights neighbors fun m ↦ localKnnWeights k X (xNbr m)) := rfl

@[simp, grind =] theorem distributedKnnWeights_apply {α κ N : Type*} [PseudoMetricSpace α]
    [Fintype κ] (neighbors : Finset N) (γ : ℝ) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α)
    (i : κ) :
    distributedKnnWeights neighbors γ k X xSelf xNbr i =
      γ * knnWeight k X xSelf i +
        (1 - γ) * ((neighbors.card : ℝ)⁻¹ * ∑ m ∈ neighbors, knnWeight k X (xNbr m) i) := rfl

/-- Nonnegativity of `distributedKnnFixedWeights` for reliance parameter `0 ≤ γ ≤ 1`. -/
theorem distributedKnnFixedWeights_nonneg {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) (X : κ → α)
    (xSelf : α) (xNbr : N → α) (i : κ) :
    0 ≤ distributedKnnFixedWeights neighbors γ k X xSelf xNbr i :=
  mixWeights_nonneg hγ0 hγ1 (knnFixedWeight_nonneg k X xSelf)
    (avgFamilyWeights_nonneg fun m _ ↦ knnFixedWeight_nonneg k X (xNbr m)) i

/-- Nonnegativity of `distributedKnnWeights` for reliance parameter `0 ≤ γ ≤ 1`. -/
theorem distributedKnnWeights_nonneg {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) (X : κ → α)
    (xSelf : α) (xNbr : N → α) (i : κ) :
    0 ≤ distributedKnnWeights neighbors γ k X xSelf xNbr i :=
  mixWeights_nonneg hγ0 hγ1 (knnWeight_nonneg k X xSelf)
    (avgFamilyWeights_nonneg fun m _ ↦ knnWeight_nonneg k X (xNbr m)) i

/-- Simplex total mass bound `∑ i, distributedKnnFixedWeights ... i ≤ 1` for `0 ≤ γ ≤ 1`. -/
theorem sum_distributedKnnFixedWeights_le_one {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) (X : κ → α)
    (xSelf : α) (xNbr : N → α) :
    ∑ i : κ, distributedKnnFixedWeights neighbors γ k X xSelf xNbr i ≤ 1 := by
  rw [distributedKnnFixedWeights_def, sum_mixWeights, sum_avgFamilyWeights]
  have havg : (neighbors.card : ℝ)⁻¹ *
      ∑ m ∈ neighbors, ∑ i : κ, localKnnFixedWeights k X (xNbr m) i ≤ 1 := by
    rcases neighbors.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hpos : (0 : ℝ) < neighbors.card := Nat.cast_pos.mpr hne.card_pos
      calc (neighbors.card : ℝ)⁻¹ *
              ∑ m ∈ neighbors, ∑ i : κ, localKnnFixedWeights k X (xNbr m) i
          ≤ (neighbors.card : ℝ)⁻¹ * ∑ _m ∈ neighbors, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m _ ↦ sum_knnFixedWeight_le_one k X (xNbr m))
              (inv_nonneg.mpr hpos.le)
        _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']
  simp only [localKnnFixedWeights_def] at havg ⊢
  nlinarith [sum_knnFixedWeight_le_one k X xSelf, sub_nonneg.mpr hγ1]

/-- Simplex total mass bound `∑ i, distributedKnnWeights ... i ≤ 1` for `0 ≤ γ ≤ 1`. -/
theorem sum_distributedKnnWeights_le_one {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) (X : κ → α)
    (xSelf : α) (xNbr : N → α) :
    ∑ i : κ, distributedKnnWeights neighbors γ k X xSelf xNbr i ≤ 1 := by
  rw [distributedKnnWeights_def, sum_mixWeights, sum_avgFamilyWeights]
  have havg : (neighbors.card : ℝ)⁻¹ *
      ∑ m ∈ neighbors, ∑ i : κ, localKnnWeights k X (xNbr m) i ≤ 1 := by
    rcases neighbors.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hpos : (0 : ℝ) < neighbors.card := Nat.cast_pos.mpr hne.card_pos
      calc (neighbors.card : ℝ)⁻¹ * ∑ m ∈ neighbors, ∑ i : κ, localKnnWeights k X (xNbr m) i
          ≤ (neighbors.card : ℝ)⁻¹ * ∑ _m ∈ neighbors, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m _ ↦ sum_knnWeight_le_one k X (xNbr m))
              (inv_nonneg.mpr hpos.le)
        _ = 1 := by simp [inv_mul_cancel₀ hpos.ne']
  simp only [localKnnWeights_def] at havg ⊢
  nlinarith [sum_knnWeight_le_one k X xSelf, sub_nonneg.mpr hγ1]

/-- Exact simplex normalization `∑ i, distributedKnnWeights ... i = 1` whenever `0 ≤ γ ≤ 1`,
`neighbors` is nonempty, and both self and neighbor $k$-NN index sets are nonempty. -/
theorem sum_distributedKnnWeights_eq_one {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    {neighbors : Finset N} (hneNbr : neighbors.Nonempty) {γ : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    {k : ℕ} {X : κ → α} {xSelf : α} {xNbr : N → α}
    (hneSelf : (knnSet k X xSelf).Nonempty)
    (hneEach : ∀ m ∈ neighbors, (knnSet k X (xNbr m)).Nonempty) :
    ∑ i : κ, distributedKnnWeights neighbors γ k X xSelf xNbr i = 1 :=
  sum_mixWeights_eq_one γ (sum_knnWeight_eq_one hneSelf)
    (sum_avgFamilyWeights_eq_one hneNbr fun m hm ↦ sum_knnWeight_eq_one (hneEach m hm))

/-- Exact simplex normalization `∑ i, distributedKnnFixedWeights ... i = 1` under pairwise
distinct distances from `xSelf` and each `xNbr m` (`m ∈ neighbors`) when
`1 ≤ k ≤ Fintype.card κ`. -/
theorem sum_distributedKnnFixedWeights_eq_one_of_injective_dist {α κ N : Type*}
    [PseudoMetricSpace α] [Fintype κ] {neighbors : Finset N} (hneNbr : neighbors.Nonempty)
    (γ : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card κ) {X : κ → α} {xSelf : α}
    {xNbr : N → α} (hinjSelf : Function.Injective (fun i : κ ↦ dist xSelf (X i)))
    (hinjEach : ∀ m ∈ neighbors, Function.Injective (fun i : κ ↦ dist (xNbr m) (X i))) :
    ∑ i : κ, distributedKnnFixedWeights neighbors γ k X xSelf xNbr i = 1 :=
  sum_mixWeights_eq_one γ (sum_knnFixedWeight_eq_one_of_injective_dist hk1 hkn hinjSelf)
    (sum_avgFamilyWeights_eq_one hneNbr fun m hm ↦
      sum_knnFixedWeight_eq_one_of_injective_dist hk1 hkn (hinjEach m hm))

/-- At reliance weight `γ = 1`, `distributedKnnWeights` reduces to `localKnnWeights`. -/
@[simp] theorem distributedKnnWeights_one {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnWeights neighbors 1 k X xSelf xNbr = localKnnWeights k X xSelf := by
  ext i; simp

/-- At reliance weight `γ = 0`, `distributedKnnWeights` reduces to the uniform neighbor average of
`localKnnWeights`. -/
@[simp] theorem distributedKnnWeights_zero {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnWeights neighbors 0 k X xSelf xNbr =
      avgFamilyWeights neighbors fun m ↦ localKnnWeights k X (xNbr m) := by
  ext i; simp

/-- At reliance weight `γ = 1`, `distributedKnnFixedWeights` reduces to `localKnnFixedWeights`. -/
@[simp] theorem distributedKnnFixedWeights_one {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnFixedWeights neighbors 1 k X xSelf xNbr = localKnnFixedWeights k X xSelf := by
  ext i; simp

/-- At reliance weight `γ = 0`, `distributedKnnFixedWeights` reduces to the uniform neighbor average
of `localKnnFixedWeights`. -/
@[simp] theorem distributedKnnFixedWeights_zero {α κ N : Type*} [PseudoMetricSpace α] [Fintype κ]
    (neighbors : Finset N) (k : ℕ) (X : κ → α) (xSelf : α) (xNbr : N → α) :
    distributedKnnFixedWeights neighbors 0 k X xSelf xNbr =
      avgFamilyWeights neighbors fun m ↦ localKnnFixedWeights k X (xNbr m) := by
  ext i; simp

/-- Concrete non-degenerate witness on `tableOneCommunity` (`Fin 2`, `T = 2`, `S = 2`, `k = 1`,
`γ = 1 / 2`) demonstrating exact simplex normalization `∑ i, w i = 1` and strict out-of-sample
cost advantage of contextual CKNN (`wCKNN`) over unconditional SAA (`wSAA`). -/
theorem tableOneCknnAdvantage
    (hslack : (tableOneCommunity.params 0).minDayAheadGrid 1 ≤
        (tableOneSchedule 0).dayAheadGrid 1 - 10 ∧
      (tableOneSchedule 0).realTimeGrid 1 + 10 ≤
        (tableOneCommunity.params 0).maxRealTimeGrid 1) :
    let P := tableOneCommunity.params 0
    let neighbors : Finset (Fin 2) := {1}
    let X : Fin 2 → ℝ := ![0, 10]
    let Y : Fin 2 → PriceScenario (Fin 2) 2 := fun i ↦
      if i = 0 then
        { dayAheadPrice := ![1, 2], realTimePrice := ![2, 10], p2pPrice := fun _ ↦ ![6, 6] }
      else
        { dayAheadPrice := ![1, 20], realTimePrice := ![2, -20], p2pPrice := fun _ ↦ ![6, 6] }
    let wCKNN := distributedKnnWeights neighbors (1 / 2) 1 X 0 (fun _ ↦ 0)
    let wSAA : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let zCKNN := tableOneSchedule 0
    let zSAA : ProsumerSchedule (Fin 2) 2 :=
      { bessPower := zCKNN.bessPower
        shiftPower := zCKNN.shiftPower
        dayAheadGrid := ![zCKNN.dayAheadGrid 0, zCKNN.dayAheadGrid 1 - 10]
        realTimeGrid := ![zCKNN.realTimeGrid 0, zCKNN.realTimeGrid 1 + 10]
        p2pTrade := zCKNN.p2pTrade }
    (∀ i : Fin 2, 0 ≤ wCKNN i) ∧
      (∑ i : Fin 2, wCKNN i = 1) ∧
      zCKNN ∈ localFeasibleSet P ∧
      zSAA ∈ localFeasibleSet P ∧
      weightedCSOObjective P Y wSAA zSAA < weightedCSOObjective P Y wSAA zCKNN ∧
      weightedCSOObjective P Y wCKNN zCKNN < weightedCSOObjective P Y wCKNN zSAA := by
  intro P neighbors X Y wCKNN wSAA zCKNN zSAA
  have hinj : Function.Injective (fun i : Fin 2 ↦ dist (0 : ℝ) (X i)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [X, Real.dist_eq] at hab ⊢
  have hmem0 : (0 : Fin 2) ∈ knnSet 1 X 0 :=
    mem_knnSet_of_unique_min le_rfl fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · simp [X, Real.dist_eq]
  have hcard : (knnSet 1 X 0).card = 1 :=
    card_knnSet_eq_of_injective_dist (by decide) hinj
  have hnot1 : (1 : Fin 2) ∉ knnSet 1 X 0 := by
    intro h1
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ knnSet 1 X 0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_pair (by decide)] at hle
    omega
  have hwCKNN0 : wCKNN 0 = 1 := by
    simp [wCKNN, neighbors, knnWeight_of_mem hmem0, hcard]
  have hwCKNN1 : wCKNN 1 = 0 := by
    simp [wCKNN, neighbors, knnWeight_of_notMem hnot1]
  have hzCKNN_mem : zCKNN ∈ localFeasibleSet P :=
    tableOneSchedule_mem_coupledFeasibleSet.1.1 0
  have hzSAA_mem : zSAA ∈ localFeasibleSet P := by
    rw [mem_localFeasibleSet_iff, isProsumerFeasible_iff] at hzCKNN_mem ⊢
    rcases hzCKNN_mem with ⟨hbal, hbess, hshift, harb, hda, hrt, hnon⟩
    refine ⟨?_, hbess, hshift, harb, ?_, ?_, hnon⟩
    · rw [isPowerBalanced_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa [zSAA, totalP2PTrade_def] using hbal 0
      · have h1 := hbal 1
        simp only [zSAA, totalP2PTrade_def, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero] at h1 ⊢
        linarith
    · rw [Fin.forall_fin_two]
      refine ⟨by simpa [zSAA] using hda 0, ⟨hslack.1, ?_⟩⟩
      simp only [zSAA, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [(hda 1).2]
    · rw [Fin.forall_fin_two]
      refine ⟨by simpa [zSAA] using hrt 0, ⟨?_, hslack.2⟩⟩
      simp only [zSAA, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [(hrt 1).1]
  have hdiff0 : prosumerTotalCost P (Y 0) zSAA - prosumerTotalCost P (Y 0) zCKNN = 80 := by
    simp [prosumerTotalCost_def, energyTradingCost_eq_sum, Fin.sum_univ_two, Y, zSAA]
    ring
  have hdiff1 : prosumerTotalCost P (Y 1) zSAA - prosumerTotalCost P (Y 1) zCKNN = -400 := by
    simp [prosumerTotalCost_def, energyTradingCost_eq_sum, Fin.sum_univ_two, Y, zSAA]
    ring
  refine ⟨fun i ↦ by fin_cases i <;> simp [hwCKNN0, hwCKNN1], ?_,
    tableOneSchedule_mem_coupledFeasibleSet.1.1 0, hzSAA_mem, ?_, ?_⟩
  · simp [Fin.sum_univ_two, hwCKNN0, hwCKNN1]
  · simp only [weightedCSOObjective_def, Fin.sum_univ_two, Fin.isValue, wSAA]
    linarith
  · simp only [weightedCSOObjective_def, Fin.sum_univ_two, Fin.isValue, hwCKNN0, hwCKNN1]
    linarith

end DistributedCknn

end Papers.arxiv_2409_00493
