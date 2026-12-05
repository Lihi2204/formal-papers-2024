module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.MilpAndBoundedness
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Applications: Coordinate Intervals, Robust Minimax, and Hypothesis Testing

This module formalizes three downstream statistical and optimization applications of
residual-interval confidence regions: simultaneous and marginal coordinate confidence intervals
(both real-valued under boundedness and extended-real-valued unconditionally) together with their
Big-M MILP characterizations, Wald robust minimax optimization and its covering-orthotope
relaxation, and finite-sample hypothesis testing with non-rejection guarantees for linear
predictors, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15254.coordLowerBound`, `Papers.arxiv_2401_15254.coordUpperBound`,
  `Papers.arxiv_2401_15254.milpCoordLowerBound`,
  `Papers.arxiv_2401_15254.milpCoordUpperBound`,
  `Papers.arxiv_2401_15254.milpCoordLowerBound_eq_coordLowerBound`,
  `Papers.arxiv_2401_15254.milpCoordUpperBound_eq_coordUpperBound`,
  `Papers.arxiv_2401_15254.mem_coordInterval_of_mem`,
  `Papers.arxiv_2401_15254.simultaneous_coord_coverage`,
  `Papers.arxiv_2401_15254.marginal_coord_coverage`,
  `Papers.arxiv_2401_15254.coordLowerBoundEReal`,
  `Papers.arxiv_2401_15254.coordUpperBoundEReal`,
  `Papers.arxiv_2401_15254.mem_coordIntervalEReal_of_mem`,
  `Papers.arxiv_2401_15254.simultaneous_coord_coverage_ereal`: coordinate confidence intervals,
  exact Big-M MILP equivalence, and simultaneous and marginal finite-sample coverage guarantees.
* `Papers.arxiv_2401_15254.coveringOrthotope`,
  `Papers.arxiv_2401_15254.confidenceRegion_subset_coveringOrthotope`,
  `Papers.arxiv_2401_15254.worstCaseCost`,
  `Papers.arxiv_2401_15254.robustMinimaxValue`,
  `Papers.arxiv_2401_15254.worstCaseCost_le_of_subset`,
  `Papers.arxiv_2401_15254.robustMinimaxValue_le_orthotope`,
  `Papers.arxiv_2401_15254.cost_le_worstCaseCost_of_mem`,
  `Papers.arxiv_2401_15254.worstCaseCost_coverage`: covering orthotope relaxation, Wald
  robust minimax bounds, and worst-case cost coverage.
* `Papers.arxiv_2401_15254.typeI_error_empty_confidenceRegion`,
  `Papers.arxiv_2401_15254.mem_confidenceRegion_of_linear_predictor`,
  `Papers.arxiv_2401_15254.confidenceRegion_nonempty_of_linear_predictor`,
  `Papers.arxiv_2401_15254.riiConfidenceRegion_nonempty_of_linear_predictor`,
  `Papers.arxiv_2401_15254.not_exists_linear_predictor_of_empty_confidenceRegion`,
  `Papers.arxiv_2401_15254.not_exists_linear_predictor_of_empty_riiConfidenceRegion`: Type-I
  error bound for empty confidence regions, linear-predictor non-rejection, and nonlinearity
  certificates.

## Source correspondence

* `coordLowerBound`, `coordUpperBound`, `milpCoordLowerBound`, `milpCoordUpperBound`,
  `milpCoordLowerBound_eq_coordLowerBound`, `milpCoordUpperBound_eq_coordUpperBound`,
  `mem_coordInterval_of_mem`, `simultaneous_coord_coverage`, `marginal_coord_coverage`,
  `coordLowerBoundEReal`, `coordUpperBoundEReal`, `mem_coordIntervalEReal_of_mem`, and
  `simultaneous_coord_coverage_ereal` formalize Eq. (13) and the coordinate confidence interval
  guarantees of Guille-Escuret and Ndiaye (`arXiv:2401.15254v1`, Section 5.1).
* `coveringOrthotope`, `confidenceRegion_subset_coveringOrthotope`, `worstCaseCost`,
  `robustMinimaxValue`, `worstCaseCost_le_of_subset`, `robustMinimaxValue_le_orthotope`,
  `cost_le_worstCaseCost_of_mem`, and `worstCaseCost_coverage` formalize Wald's robust minimax
  problem in Eq. (14) and its covering-orthotope relaxation (Section 5.2).
* `typeI_error_empty_confidenceRegion`, `mem_confidenceRegion_of_linear_predictor`,
  `confidenceRegion_nonempty_of_linear_predictor`,
  `riiConfidenceRegion_nonempty_of_linear_predictor`, and
  `not_exists_linear_predictor_of_empty_confidenceRegion` formalize hypothesis testing via
  empty confidence regions and non-rejection of linear predictors (Section 5.3).
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

/-! ### Coordinate Confidence Intervals and Big-M Equivalence -/

/-- Real-valued lower coordinate bound `inf {θ j | θ ∈ Θ}` over a parameter set `Θ`. -/
noncomputable def coordLowerBound {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ)

/-- Definitional unfolding lemma for `coordLowerBound`. -/
theorem coordLowerBound_def {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    coordLowerBound j Θ = sInf ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ) :=
  rfl

/-- Real-valued upper coordinate bound `sup {θ j | θ ∈ Θ}` over a parameter set `Θ`. -/
noncomputable def coordUpperBound {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ)

/-- Definitional unfolding lemma for `coordUpperBound`. -/
theorem coordUpperBound_def {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    coordUpperBound j Θ = sSup ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ) :=
  rfl

/-- MILP lower coordinate bound obtained by minimizing `θ j` over Big-M feasible `(θ, a)`. -/
noncomputable def milpCoordLowerBound {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) : ℝ :=
  sInf {v : ℝ | ∃ θ a, bigMFeasible k M X Y Yhat θ a ∧ θ j = v}

/-- Definitional unfolding lemma for `milpCoordLowerBound`. -/
theorem milpCoordLowerBound_def {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) :
    milpCoordLowerBound k M X Y Yhat j =
      sInf {v : ℝ | ∃ θ a, bigMFeasible k M X Y Yhat θ a ∧ θ j = v} :=
  rfl

/-- MILP upper coordinate bound obtained by maximizing `θ j` over Big-M feasible `(θ, a)`. -/
noncomputable def milpCoordUpperBound {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) : ℝ :=
  sSup {v : ℝ | ∃ θ a, bigMFeasible k M X Y Yhat θ a ∧ θ j = v}

/-- Definitional unfolding lemma for `milpCoordUpperBound`. -/
theorem milpCoordUpperBound_def {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) :
    milpCoordUpperBound k M X Y Yhat j =
      sSup {v : ℝ | ∃ θ a, bigMFeasible k M X Y Yhat θ a ∧ θ j = v} :=
  rfl

private lemma milpCoordSet_eq_image {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) :
    {v : ℝ | ∃ θ a, bigMFeasible k M X Y Yhat θ a ∧ θ j = v} =
      (fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' milpShadowSet k M X Y Yhat := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_milpShadowSet_iff]
  constructor
  · rintro ⟨θ, a, hfeas, rfl⟩
    exact ⟨θ, ⟨a, hfeas⟩, rfl⟩
  · rintro ⟨θ, ⟨a, hfeas⟩, rfl⟩
    exact ⟨θ, a, hfeas, rfl⟩

/-- `milpCoordLowerBound` equals `coordLowerBound` of `milpShadowSet k M X Y Yhat`. -/
theorem milpCoordLowerBound_eq_coordLowerBound_milpShadowSet {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) :
    milpCoordLowerBound k M X Y Yhat j =
      coordLowerBound j (milpShadowSet k M X Y Yhat) := by
  rw [milpCoordLowerBound_def, coordLowerBound_def, milpCoordSet_eq_image]

/-- `milpCoordUpperBound` equals `coordUpperBound` of `milpShadowSet k M X Y Yhat`. -/
theorem milpCoordUpperBound_eq_coordUpperBound_milpShadowSet {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) (j : Fin d) :
    milpCoordUpperBound k M X Y Yhat j =
      coordUpperBound j (milpShadowSet k M X Y Yhat) := by
  rw [milpCoordUpperBound_def, coordUpperBound_def, milpCoordSet_eq_image]

/-- Whenever `milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat`, the MILP coordinate
lower bound equals `coordLowerBound j (confidenceRegion k X Y Yhat)`. -/
theorem milpCoordLowerBound_eq_coordLowerBound {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (heq : milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat) (j : Fin d) :
    milpCoordLowerBound k M X Y Yhat j =
      coordLowerBound j (confidenceRegion k X Y Yhat) := by
  rw [milpCoordLowerBound_eq_coordLowerBound_milpShadowSet, heq]

/-- Whenever `milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat`, the MILP coordinate
upper bound equals `coordUpperBound j (confidenceRegion k X Y Yhat)`. -/
theorem milpCoordUpperBound_eq_coordUpperBound {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (heq : milpShadowSet k M X Y Yhat = confidenceRegion k X Y Yhat) (j : Fin d) :
    milpCoordUpperBound k M X Y Yhat j =
      coordUpperBound j (confidenceRegion k X Y Yhat) := by
  rw [milpCoordUpperBound_eq_coordUpperBound_milpShadowSet, heq]

/-- When `confidenceRegion k X Y Yhat` lies in the closed ball of radius `R ≥ 0` and
`bigMThreshold X Y Yhat R ≤ M`, `milpCoordLowerBound` equals `coordLowerBound`. -/
theorem milpCoordLowerBound_eq_of_le {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ θ ∈ confidenceRegion k X Y Yhat, ‖θ‖ ≤ R)
    (hM : bigMThreshold X Y Yhat R ≤ M) (j : Fin d) :
    milpCoordLowerBound k M X Y Yhat j =
      coordLowerBound j (confidenceRegion k X Y Yhat) :=
  milpCoordLowerBound_eq_coordLowerBound k M X Y Yhat
    (confidenceRegion_eq_milpShadowSet_of_le k M X Y Yhat hR0 hR hM) j

/-- When `confidenceRegion k X Y Yhat` lies in the closed ball of radius `R ≥ 0` and
`bigMThreshold X Y Yhat R ≤ M`, `milpCoordUpperBound` equals `coordUpperBound`. -/
theorem milpCoordUpperBound_eq_of_le {m d : ℕ} (k : ℕ) (M : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ θ ∈ confidenceRegion k X Y Yhat, ‖θ‖ ≤ R)
    (hM : bigMThreshold X Y Yhat R ≤ M) (j : Fin d) :
    milpCoordUpperBound k M X Y Yhat j =
      coordUpperBound j (confidenceRegion k X Y Yhat) :=
  milpCoordUpperBound_eq_coordUpperBound k M X Y Yhat
    (confidenceRegion_eq_milpShadowSet_of_le k M X Y Yhat hR0 hR hM) j

/-- If `confidenceRegion k X Y Yhat` is bounded, then there exists `M₀` such that for all `M ≥ M₀`
and all coordinates `j`, `milpCoordLowerBound` and `milpCoordUpperBound` match `coordLowerBound`
and `coordUpperBound`. -/
theorem exists_bigMThreshold_coordBounds_of_isBounded {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (confidenceRegion k X Y Yhat)) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ j : Fin d,
      milpCoordLowerBound k M X Y Yhat j = coordLowerBound j (confidenceRegion k X Y Yhat) ∧
      milpCoordUpperBound k M X Y Yhat j = coordUpperBound j (confidenceRegion k X Y Yhat) := by
  obtain ⟨M₀, hM₀⟩ := exists_bigMThreshold_of_isBounded k X Y Yhat hbdd
  exact ⟨M₀, fun M hM j => ⟨milpCoordLowerBound_eq_coordLowerBound k M X Y Yhat (hM₀ M hM) j,
    milpCoordUpperBound_eq_coordUpperBound k M X Y Yhat (hM₀ M hM) j⟩⟩

/-- If `riiConfidenceRegion α b X Y Yhat` is bounded, then there exists `M₀` such that for all
`M ≥ M₀` and all coordinates `j`, the MILP coordinate bounds at `kThreshold m α b` match the
coordinate bounds of `riiConfidenceRegion α b X Y Yhat`. -/
theorem exists_bigMThreshold_rii_coordBounds_of_isBounded {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (riiConfidenceRegion α b X Y Yhat)) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ j : Fin d,
      milpCoordLowerBound (kThreshold m α b) M X Y Yhat j =
        coordLowerBound j (riiConfidenceRegion α b X Y Yhat) ∧
      milpCoordUpperBound (kThreshold m α b) M X Y Yhat j =
        coordUpperBound j (riiConfidenceRegion α b X Y Yhat) := by
  rw [riiConfidenceRegion_def] at hbdd ⊢
  exact exists_bigMThreshold_coordBounds_of_isBounded (kThreshold m α b) X Y Yhat hbdd

/-- If every `k`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then there exists
`M₀` such that for all `M ≥ M₀` and all coordinates `j`, `milpCoordLowerBound` and
`milpCoordUpperBound` coincide with `coordLowerBound` and `coordUpperBound`. -/
theorem exists_bigMThreshold_coordBounds_of_forall_span_eq_top {m d : ℕ} (k : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = k →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ j : Fin d,
      milpCoordLowerBound k M X Y Yhat j = coordLowerBound j (confidenceRegion k X Y Yhat) ∧
      milpCoordUpperBound k M X Y Yhat j = coordUpperBound j (confidenceRegion k X Y Yhat) :=
  exists_bigMThreshold_coordBounds_of_isBounded k X Y Yhat
    (isBounded_confidenceRegion_of_forall_span_eq_top k X Y Yhat hspan)

/-- If every `kThreshold m α b`-element subset of predictors spans `EuclideanSpace ℝ (Fin d)`, then
there exists `M₀` such that for all `M ≥ M₀` and all coordinates `j`, the MILP coordinate bounds
coincide with the coordinate bounds of `riiConfidenceRegion α b X Y Yhat`. -/
theorem exists_bigMThreshold_rii_coordBounds_of_forall_span_eq_top {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hspan : ∀ S : Finset (Fin m), S.card = kThreshold m α b →
      Submodule.span ℝ (S.image X : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ j : Fin d,
      milpCoordLowerBound (kThreshold m α b) M X Y Yhat j =
        coordLowerBound j (riiConfidenceRegion α b X Y Yhat) ∧
      milpCoordUpperBound (kThreshold m α b) M X Y Yhat j =
        coordUpperBound j (riiConfidenceRegion α b X Y Yhat) :=
  exists_bigMThreshold_rii_coordBounds_of_isBounded α b X Y Yhat
    (isBounded_riiConfidenceRegion_of_forall_span_eq_top α b X Y Yhat hspan)

/-- For any bounded set `Θ : Set (EuclideanSpace ℝ (Fin d))`, the `j`-th coordinate image of `Θ`
is bounded below in `ℝ`. -/
theorem bddBelow_coordImage_of_isBounded {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Θ) :
    BddBelow ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨-C, ?_⟩
  rintro y ⟨θ, hθ, rfl⟩
  have habs : |θ j| ≤ C :=
    (Real.norm_eq_abs (θ j)).symm.trans_le ((PiLp.norm_apply_le θ j).trans (hC θ hθ))
  exact (abs_le.mp habs).1

/-- For any bounded set `Θ : Set (EuclideanSpace ℝ (Fin d))`, the `j`-th coordinate image of `Θ`
is bounded above in `ℝ`. -/
theorem bddAbove_coordImage_of_isBounded {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Θ) :
    BddAbove ((fun θ : EuclideanSpace ℝ (Fin d) => θ j) '' Θ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨C, ?_⟩
  rintro y ⟨θ, hθ, rfl⟩
  have habs : |θ j| ≤ C :=
    (Real.norm_eq_abs (θ j)).symm.trans_le ((PiLp.norm_apply_le θ j).trans (hC θ hθ))
  exact (abs_le.mp habs).2

/-- If `Θ` is bounded and `θ ∈ Θ`, then `coordLowerBound j Θ ≤ θ j` for every `j`. -/
theorem coordLowerBound_le_of_mem {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    coordLowerBound j Θ ≤ θ j := by
  rw [coordLowerBound_def]
  exact csInf_le (bddBelow_coordImage_of_isBounded j hbdd) (Set.mem_image_of_mem _ hθ)

/-- If `Θ` is bounded and `θ ∈ Θ`, then `θ j ≤ coordUpperBound j Θ` for every `j`. -/
theorem le_coordUpperBound_of_mem {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Θ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    θ j ≤ coordUpperBound j Θ := by
  rw [coordUpperBound_def]
  exact le_csSup (bddAbove_coordImage_of_isBounded j hbdd) (Set.mem_image_of_mem _ hθ)

/-- If `Θ` is bounded and nonempty, then `coordLowerBound j Θ ≤ coordUpperBound j Θ`. -/
theorem coordLowerBound_le_coordUpperBound {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Θ) (hne : Θ.Nonempty) :
    coordLowerBound j Θ ≤ coordUpperBound j Θ := by
  obtain ⟨θ, hθ⟩ := hne
  exact (coordLowerBound_le_of_mem j hbdd hθ).trans (le_coordUpperBound_of_mem j hbdd hθ)

/-- If `Θ` is bounded and `θ ∈ Θ`, then every coordinate `θ j` lies in the closed interval
`[coordLowerBound j Θ, coordUpperBound j Θ]`. -/
theorem mem_coordInterval_of_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Θ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ∀ j : Fin d, θ j ∈ Set.Icc (coordLowerBound j Θ) (coordUpperBound j Θ) := fun j =>
  ⟨coordLowerBound_le_of_mem j hbdd hθ, le_coordUpperBound_of_mem j hbdd hθ⟩

/-- Simultaneous finite-sample coverage of all coordinate confidence intervals when the
residual-interval confidence region is bounded. -/
theorem simultaneous_coord_coverage {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (hBdd : ∀ ω, Bornology.IsBounded
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) :
    1 - α ≤ P.real {ω |
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)).Nonempty ∧
      ∀ j : Fin d, θStar j ∈ Set.Icc
        (coordLowerBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
        (coordUpperBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} := by
  refine (riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2).trans (measureReal_mono fun ω hω => ?_)
  exact ⟨⟨θStar, hω⟩, mem_coordInterval_of_mem (hBdd ω) hω⟩

/-- Simultaneous finite-sample coverage of all coordinate confidence intervals when every
`kThreshold m α b`-element subset of test predictors spans `EuclideanSpace ℝ (Fin d)`. -/
theorem simultaneous_coord_coverage_of_forall_span_eq_top {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (hspan : ∀ ω, ∀ S : Finset (Fin m), S.card = kThreshold m α b →
      Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    1 - α ≤ P.real {ω |
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)).Nonempty ∧
      ∀ j : Fin d, θStar j ∈ Set.Icc
        (coordLowerBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
        (coordUpperBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} :=
  simultaneous_coord_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred hα hb0 hb1 hA2
    fun ω => isBounded_riiConfidenceRegion_of_forall_span_eq_top α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) (hspan ω)

/-- Marginal finite-sample coverage for each coordinate `j : Fin d` when the residual-interval
confidence region is bounded. -/
theorem marginal_coord_coverage {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (hBdd : ∀ ω, Bornology.IsBounded
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
    (j : Fin d) :
    1 - α ≤ P.real {ω |
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)).Nonempty ∧
      θStar j ∈ Set.Icc
        (coordLowerBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
        (coordUpperBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} :=
  (simultaneous_coord_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2 hBdd).trans (measureReal_mono fun _ hω => ⟨hω.1, hω.2 j⟩)

/-- Marginal finite-sample coverage for each coordinate `j : Fin d` under the full-span
condition on `kThreshold m α b`-element predictor subsets. -/
theorem marginal_coord_coverage_of_forall_span_eq_top {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (hspan : ∀ ω, ∀ S : Finset (Fin m), S.card = kThreshold m α b →
      Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin d))) = ⊤)
    (j : Fin d) :
    1 - α ≤ P.real {ω |
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)).Nonempty ∧
      θStar j ∈ Set.Icc
        (coordLowerBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
        (coordUpperBound j (riiConfidenceRegion α b
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} :=
  (simultaneous_coord_coverage_of_forall_span_eq_top θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2 hspan).trans (measureReal_mono fun _ hω => ⟨hω.1, hω.2 j⟩)

/-- Extended-real lower coordinate bound `inf {θ j | θ ∈ Θ}` in `EReal`, requiring no
boundedness assumption on `Θ`. -/
noncomputable def coordLowerBoundEReal {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sInf ((fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) '' Θ)

/-- Definitional unfolding lemma for `coordLowerBoundEReal`. -/
theorem coordLowerBoundEReal_def {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    coordLowerBoundEReal j Θ =
      sInf ((fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) '' Θ) :=
  rfl

/-- Extended-real upper coordinate bound `sup {θ j | θ ∈ Θ}` in `EReal`, requiring no
boundedness assumption on `Θ`. -/
noncomputable def coordUpperBoundEReal {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : EReal :=
  sSup ((fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) '' Θ)

/-- Definitional unfolding lemma for `coordUpperBoundEReal`. -/
theorem coordUpperBoundEReal_def {d : ℕ} (j : Fin d)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    coordUpperBoundEReal j Θ =
      sSup ((fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) '' Θ) :=
  rfl

/-- Unconditional coordinate-interval containment in `EReal`: for any set `Θ` (possibly
unbounded) and any `θ ∈ Θ`, every coordinate `(θ j : EReal)` belongs to
`Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ)`. -/
theorem mem_coordIntervalEReal_of_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ∀ j : Fin d, (θ j : EReal) ∈ Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ) :=
  fun j =>
    ⟨sInf_le (Set.mem_image_of_mem (fun θ' : EuclideanSpace ℝ (Fin d) => (θ' j : EReal)) hθ),
      le_sSup (Set.mem_image_of_mem (fun θ' : EuclideanSpace ℝ (Fin d) => (θ' j : EReal)) hθ)⟩

/-- Unconditional simultaneous finite-sample coverage of the extended-real coordinate intervals in
`EReal`, requiring zero boundedness assumptions on the confidence region. -/
theorem simultaneous_coord_coverage_ereal {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    1 - α ≤ P.real {ω | ∀ j : Fin d, (θStar j : EReal) ∈ Set.Icc
      (coordLowerBoundEReal j (riiConfidenceRegion α b
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
      (coordUpperBoundEReal j (riiConfidenceRegion α b
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} := by
  refine (riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2).trans (measureReal_mono fun ω hω => ?_)
  exact mem_coordIntervalEReal_of_mem hω

/-- Unconditional marginal finite-sample coverage for each coordinate `j : Fin d` in `EReal`. -/
theorem marginal_coord_coverage_ereal {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (j : Fin d) :
    1 - α ≤ P.real {ω | (θStar j : EReal) ∈ Set.Icc
      (coordLowerBoundEReal j (riiConfidenceRegion α b
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))
      (coordUpperBoundEReal j (riiConfidenceRegion α b
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)))} :=
  (simultaneous_coord_coverage_ereal θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2).trans (measureReal_mono fun _ hω => hω j)

/-! ### Robust Optimization and Covering Orthotope -/

/-- Axis-aligned covering orthotope (hyperrectangle) induced by the extended-real coordinate
bounds of `Θ`. -/
noncomputable def coveringOrthotope {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ j : Fin d,
    (θ j : EReal) ∈ Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ)}

/-- Definitional unfolding lemma for `coveringOrthotope`. -/
theorem coveringOrthotope_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    coveringOrthotope Θ =
      {θ | ∀ j : Fin d,
        (θ j : EReal) ∈ Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ)} :=
  rfl

/-- Membership characterization for `coveringOrthotope`. -/
@[simp] theorem mem_coveringOrthotope_iff {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ coveringOrthotope Θ ↔
      ∀ j : Fin d,
        (θ j : EReal) ∈ Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ) :=
  Iff.rfl

private lemma coe_coordLowerBound_eq_ereal {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne : Θ.Nonempty) (hbdd : Bornology.IsBounded Θ) :
    (coordLowerBound j Θ : EReal) = coordLowerBoundEReal j Θ := by
  refine le_antisymm ?_ ?_
  · rw [coordLowerBoundEReal_def]
    refine le_sInf ?_
    rintro y ⟨θ, hθ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (coordLowerBound_le_of_mem j hbdd hθ)
  · obtain ⟨θ₀, hθ₀⟩ := hne
    obtain ⟨C, hC⟩ := bddBelow_coordImage_of_isBounded j hbdd
    have h_ne_top : coordLowerBoundEReal j Θ ≠ ⊤ := by
      have hle : coordLowerBoundEReal j Θ ≤ (θ₀ j : EReal) :=
        sInf_le (Set.mem_image_of_mem (fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) hθ₀)
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have h_ne_bot : coordLowerBoundEReal j Θ ≠ ⊥ := by
      have hge : (C : EReal) ≤ coordLowerBoundEReal j Θ := by
        rw [coordLowerBoundEReal_def]
        refine le_sInf ?_
        rintro y ⟨θ, hθ, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hC (Set.mem_image_of_mem _ hθ))
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
    rw [← EReal.coe_toReal h_ne_top h_ne_bot, EReal.coe_le_coe_iff, coordLowerBound_def]
    refine le_csInf ⟨θ₀ j, Set.mem_image_of_mem _ hθ₀⟩ ?_
    rintro y ⟨θ, hθ, rfl⟩
    have hle : coordLowerBoundEReal j Θ ≤ (θ j : EReal) :=
      sInf_le (Set.mem_image_of_mem (fun θ' : EuclideanSpace ℝ (Fin d) => (θ' j : EReal)) hθ)
    rw [← EReal.coe_toReal h_ne_top h_ne_bot, EReal.coe_le_coe_iff] at hle
    exact hle

private lemma coe_coordUpperBound_eq_ereal {d : ℕ} (j : Fin d)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne : Θ.Nonempty) (hbdd : Bornology.IsBounded Θ) :
    (coordUpperBound j Θ : EReal) = coordUpperBoundEReal j Θ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨θ₀, hθ₀⟩ := hne
    obtain ⟨C, hC⟩ := bddAbove_coordImage_of_isBounded j hbdd
    have h_ne_top : coordUpperBoundEReal j Θ ≠ ⊤ := by
      have hle : coordUpperBoundEReal j Θ ≤ (C : EReal) := by
        rw [coordUpperBoundEReal_def]
        refine sSup_le ?_
        rintro y ⟨θ, hθ, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hC (Set.mem_image_of_mem _ hθ))
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have h_ne_bot : coordUpperBoundEReal j Θ ≠ ⊥ := by
      have hge : (θ₀ j : EReal) ≤ coordUpperBoundEReal j Θ :=
        le_sSup (Set.mem_image_of_mem (fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) hθ₀)
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
    rw [← EReal.coe_toReal h_ne_top h_ne_bot, EReal.coe_le_coe_iff, coordUpperBound_def]
    refine csSup_le ⟨θ₀ j, Set.mem_image_of_mem _ hθ₀⟩ ?_
    rintro y ⟨θ, hθ, rfl⟩
    have hle : (θ j : EReal) ≤ coordUpperBoundEReal j Θ :=
      le_sSup (Set.mem_image_of_mem (fun θ' : EuclideanSpace ℝ (Fin d) => (θ' j : EReal)) hθ)
    rw [← EReal.coe_toReal h_ne_top h_ne_bot, EReal.coe_le_coe_iff] at hle
    exact hle
  · rw [coordUpperBoundEReal_def]
    refine sSup_le ?_
    rintro y ⟨θ, hθ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_coordUpperBound_of_mem j hbdd hθ)

/-- When `Θ` is nonempty and bounded, `coveringOrthotope Θ` coincides with the real-valued
coordinate hyperrectangle `[coordLowerBound j Θ, coordUpperBound j Θ]`. -/
theorem coveringOrthotope_eq_real_of_nonempty_of_isBounded {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne : Θ.Nonempty) (hbdd : Bornology.IsBounded Θ) :
    coveringOrthotope Θ =
      {θ | ∀ j : Fin d, θ j ∈ Set.Icc (coordLowerBound j Θ) (coordUpperBound j Θ)} := by
  ext θ
  simp only [mem_coveringOrthotope_iff, Set.mem_Icc, Set.mem_ofPred_eq,
    ← coe_coordLowerBound_eq_ereal _ hne hbdd, ← coe_coordUpperBound_eq_ereal _ hne hbdd,
    EReal.coe_le_coe_iff]

/-- Every parameter set `Θ` is contained in its covering orthotope `coveringOrthotope Θ`. -/
theorem confidenceRegion_subset_coveringOrthotope {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    Θ ⊆ coveringOrthotope Θ :=
  fun _ hθ => mem_coordIntervalEReal_of_mem hθ

/-- Every covering orthotope `coveringOrthotope Θ` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_coveringOrthotope {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (coveringOrthotope Θ) := by
  have heq : coveringOrthotope Θ = ⋂ j : Fin d,
      ((fun θ : EuclideanSpace ℝ (Fin d) => (θ j : EReal)) ⁻¹'
        Set.Icc (coordLowerBoundEReal j Θ) (coordUpperBoundEReal j Θ)) := by
    ext θ
    simp only [mem_coveringOrthotope_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun j =>
    isClosed_Icc.preimage (continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 _ j))

/-- For any bounded set `Θ`, `coveringOrthotope Θ` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_coveringOrthotope {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Θ) :
    Bornology.IsBounded (coveringOrthotope Θ) := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · cases d with
    | zero =>
      exact isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ => by simp [Subsingleton.elim x 0]⟩
    | succ n =>
      have hempty : coveringOrthotope (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro θ hθ
        have h0 := (mem_coveringOrthotope_iff _ θ).mp hθ 0
        simp [coordLowerBoundEReal_def, coordUpperBoundEReal_def] at h0
      rw [hempty]
      exact Bornology.isBounded_empty
  · rw [coveringOrthotope_eq_real_of_nonempty_of_isBounded hne hbdd]
    let B : ℝ := ∑ j : Fin d, max |coordLowerBound j Θ| |coordUpperBound j Θ|
    have hB : 0 ≤ B :=
      Finset.sum_nonneg fun j _ => le_max_of_le_left (abs_nonneg (coordLowerBound j Θ))
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(d : ℝ) * B + 1, fun θ hθ => ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hθ
    have hcoord : ∀ j : Fin d, ‖θ j‖ ≤ B := fun j => by
      have hj := hθ j
      have habs : |θ j| ≤ max |coordLowerBound j Θ| |coordUpperBound j Θ| :=
        abs_le.mpr
          ⟨(neg_le_neg (le_max_left |coordLowerBound j Θ| |coordUpperBound j Θ|)).trans
              ((neg_abs_le (coordLowerBound j Θ)).trans hj.1),
            hj.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hle : max |coordLowerBound j Θ| |coordUpperBound j Θ| ≤ B :=
        Finset.single_le_sum
          (f := fun i : Fin d => max |coordLowerBound i Θ| |coordUpperBound i Θ|)
          (fun i _ => le_max_of_le_left (abs_nonneg (coordLowerBound i Θ)))
          (Finset.mem_univ j)
      exact (Real.norm_eq_abs (θ j)).symm.trans_le (habs.trans hle)
    have hsq : ‖θ‖ ^ 2 ≤ ((d : ℝ) * B + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin d, ‖θ j‖ ^ 2 ≤ ∑ _ : Fin d, B ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          sq_le_sq' (by linarith [norm_nonneg (θ j), hcoord j]) (hcoord j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hd_le : (d : ℝ) * B ^ 2 ≤ (d : ℝ) ^ 2 * B ^ 2 := by
        cases d with
        | zero => simp
        | succ n =>
          have hd1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by norm_num)) (sq_nonneg B)
      nlinarith [mul_nonneg (Nat.cast_nonneg d) hB]
    exact le_of_sq_le_sq hsq (by positivity)

/-- For any bounded set `Θ`, `coveringOrthotope Θ` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_coveringOrthotope {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Θ) :
    IsCompact (coveringOrthotope Θ) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_coveringOrthotope Θ, isBounded_coveringOrthotope hbdd⟩

/-- Worst-case cost `sup_{θ ∈ Θ} f w θ` for decision variable `w` over uncertainty set `Θ`. -/
noncomputable def worstCaseCost {W : Type*} {d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (w : W) : ℝ :=
  sSup (f w '' Θ)

/-- Definitional unfolding lemma for `worstCaseCost`. -/
theorem worstCaseCost_def {W : Type*} {d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (w : W) :
    worstCaseCost f Θ w = sSup (f w '' Θ) :=
  rfl

/-- Wald robust minimax objective `inf_{w ∈ S_W} sup_{θ ∈ Θ} f w θ` over feasible decision set
`S_W` and uncertainty set `Θ`. -/
noncomputable def robustMinimaxValue {W : Type*} {d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_W : Set W) (Θ : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (worstCaseCost f Θ '' S_W)

/-- Definitional unfolding lemma for `robustMinimaxValue`. -/
theorem robustMinimaxValue_def {W : Type*} {d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_W : Set W) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    robustMinimaxValue f S_W Θ = sInf (worstCaseCost f Θ '' S_W) :=
  rfl

/-- Monotonicity of worst-case cost with respect to uncertainty-set inclusion: enlarging `Θ₁` to
`Θ₂` does not decrease `worstCaseCost f · w`. -/
theorem worstCaseCost_le_of_subset {W : Type*} {d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ)
    {Θ₁ Θ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Θ₁ ⊆ Θ₂) (hne : Θ₁.Nonempty) (w : W)
    (hbdd : BddAbove (f w '' Θ₂)) :
    worstCaseCost f Θ₁ w ≤ worstCaseCost f Θ₂ w := by
  rw [worstCaseCost_def, worstCaseCost_def]
  exact csSup_le_csSup hbdd (hne.image (f w)) (Set.image_mono hsub)

/-- Monotonicity of Wald's robust minimax value with respect to uncertainty-set inclusion. -/
theorem robustMinimaxValue_le_of_subset {W : Type*} {d : ℕ}
    (f : W → EuclideanSpace ℝ (Fin d) → ℝ) {S_W : Set W}
    {Θ₁ Θ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Θ₁ ⊆ Θ₂) (hne_Θ : Θ₁.Nonempty)
    (hne_W : S_W.Nonempty) (hbdd_top : ∀ w ∈ S_W, BddAbove (f w '' Θ₂))
    (hbdd_bot : BddBelow (worstCaseCost f Θ₁ '' S_W)) :
    robustMinimaxValue f S_W Θ₁ ≤ robustMinimaxValue f S_W Θ₂ := by
  rw [robustMinimaxValue_def, robustMinimaxValue_def]
  refine le_csInf (hne_W.image (worstCaseCost f Θ₂)) ?_
  rintro y ⟨w, hw, rfl⟩
  exact (csInf_le hbdd_bot (Set.mem_image_of_mem _ hw)).trans
    (worstCaseCost_le_of_subset f hsub hne_Θ w (hbdd_top w hw))

/-- Covering-orthotope relaxation bound for Wald's robust minimax problem: relaxing a nonempty
uncertainty set `Θ` to its covering orthotope `coveringOrthotope Θ` yields an upper bound on the
robust minimax value. -/
theorem robustMinimaxValue_le_orthotope {W : Type*} {d : ℕ}
    (f : W → EuclideanSpace ℝ (Fin d) → ℝ) {S_W : Set W}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne_Θ : Θ.Nonempty) (hne_W : S_W.Nonempty)
    (hbdd_top : ∀ w ∈ S_W, BddAbove (f w '' coveringOrthotope Θ))
    (hbdd_bot : BddBelow (worstCaseCost f Θ '' S_W)) :
    robustMinimaxValue f S_W Θ ≤ robustMinimaxValue f S_W (coveringOrthotope Θ) :=
  robustMinimaxValue_le_of_subset f (confidenceRegion_subset_coveringOrthotope Θ)
    hne_Θ hne_W hbdd_top hbdd_bot

/-- Covering-orthotope relaxation bound when `Θ` is bounded and `f w` is continuous for every
`w ∈ S_W`, obtaining boundedness above over `coveringOrthotope Θ` automatically from
compactness. -/
theorem robustMinimaxValue_le_orthotope_of_continuous {W : Type*} {d : ℕ}
    (f : W → EuclideanSpace ℝ (Fin d) → ℝ) {S_W : Set W}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hne_Θ : Θ.Nonempty) (hne_W : S_W.Nonempty)
    (hbdd_Θ : Bornology.IsBounded Θ) (hcont : ∀ w ∈ S_W, Continuous (f w))
    (hbdd_bot : BddBelow (worstCaseCost f Θ '' S_W)) :
    robustMinimaxValue f S_W Θ ≤ robustMinimaxValue f S_W (coveringOrthotope Θ) :=
  robustMinimaxValue_le_orthotope f hne_Θ hne_W
    (fun w hw => ((isCompact_coveringOrthotope hbdd_Θ).image (hcont w hw)).bddAbove) hbdd_bot

/-- Pointwise bound by worst-case cost: if `θ ∈ Θ` and `f w '' Θ` is bounded above, then
`f w θ ≤ worstCaseCost f Θ w`. -/
theorem cost_le_worstCaseCost_of_mem {W : Type*} {d : ℕ}
    (f : W → EuclideanSpace ℝ (Fin d) → ℝ) {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (w : W) (hbdd : BddAbove (f w '' Θ)) :
    f w θ ≤ worstCaseCost f Θ w := by
  rw [worstCaseCost_def]
  exact le_csSup hbdd (Set.mem_image_of_mem (f w) hθ)

/-- Finite-sample coverage of the worst-case cost over `riiConfidenceRegion`: with probability
at least `1 - α`, `riiConfidenceRegion` is nonempty and the true parameter cost `f w θStar` is at
most `worstCaseCost`. -/
theorem worstCaseCost_coverage {W Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (f : W → EuclideanSpace ℝ (Fin d) → ℝ) (w : W)
    (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x))
    (hbdd : ∀ ω, BddAbove (f w '' riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) :
    1 - α ≤ P.real {ω |
      (riiConfidenceRegion α b (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)).Nonempty ∧
      f w θStar ≤ worstCaseCost f (riiConfidenceRegion α b
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) w} := by
  refine (riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2).trans (measureReal_mono fun ω hω => ?_)
  exact ⟨⟨θStar, hω⟩, cost_le_worstCaseCost_of_mem f hω w (hbdd ω)⟩

/-! ### Hypothesis Testing and Linear Predictor Non-Rejection -/

private lemma measurableSet_mem_riiConfidenceRegion {Ω : Type*} [MeasurableSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) (α b : ℝ) :
    MeasurableSet {ω | θStar ∈ riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  have hY : ∀ i, Measurable (Y i) := fun i => by
    have hfun : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω :=
      funext fun ω => by rw [hY_eq i ω, linearResponse_def]
    rw [hfun]
    exact ((innerSL ℝ θStar).continuous.measurable.comp (hX i)).add (hε i)
  let A : Fin m → Set Ω := fun i =>
    {ω | ⟪θStar, X i ω⟫_ℝ ∈ residualInterval (Y i ω) (Yhat i ω)}
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    have hset : A i = {ω | min (Y i ω) (Yhat i ω) ≤ ⟪θStar, X i ω⟫_ℝ} ∩
        {ω | ⟪θStar, X i ω⟫_ℝ ≤ max (Y i ω) (Yhat i ω)} := by
      ext ω
      simp [A, mem_residualInterval_iff]
    rw [hset]
    have hinner : Measurable (fun ω => ⟪θStar, X i ω⟫_ℝ) :=
      (innerSL ℝ θStar).continuous.measurable.comp (hX i)
    exact (measurableSet_le ((hY i).min (hYhat i)) hinner).inter
      (measurableSet_le hinner ((hY i).max (hYhat i)))
  let N : Ω → ℕ := fun ω =>
    coverageCount (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) θStar
  have hN_eq : N = fun ω => ∑ i : Fin m, (A i).indicator (fun _ => (1 : ℕ)) ω := by
    ext ω
    simp only [N, coverageCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ω ∈ A i
    · have hi' : ⟪θStar, X i ω⟫_ℝ ∈ residualInterval (Y i ω) (Yhat i ω) := hi
      simp [hi, hi']
    · have hi' : ⟪θStar, X i ω⟫_ℝ ∉ residualInterval (Y i ω) (Yhat i ω) := hi
      simp [hi, hi']
  have hN : Measurable N := by
    rw [hN_eq]
    exact Finset.measurable_sum Finset.univ fun i _ => measurable_const.indicator (hA i)
  have hE_eq : {ω | θStar ∈ riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} =
      N ⁻¹' Set.Ici (kThreshold m α b) := by
    ext ω
    simp [N, mem_riiConfidenceRegion_iff]
  rw [hE_eq]
  exact measurableSet_Ici.preimage hN

/-- Type-I error bound for hypothesis testing: under the null hypothesis that the linear model
holds with parameter `θStar`, the probability that `riiConfidenceRegion α b ...` is empty is at
most `α`. -/
theorem typeI_error_empty_confidenceRegion {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {m d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) {ε : Fin m → Ω → ℝ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {Y Yhat : Fin m → Ω → ℝ}
    (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i))
    (hε : ∀ i, Measurable (ε i)) (hYhat : ∀ i, Measurable (Yhat i))
    (hY_eq : ∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω))
    {P : Measure Ω} [IsProbabilityMeasure P] (hNoise : CondIndepNoise ε X hX_vec hX P)
    (hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω))
    {α b : ℝ} (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA2 : (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, b ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∨
      (∀ i, ∀ᵐ x ∂(P.map (X i)), b ≤ noiseQuantileBalance (ε i) (X i) P x)) :
    P.real {ω | riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) = ∅} ≤ α := by
  let E : Set Ω := {ω | θStar ∈ riiConfidenceRegion α b
    (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)}
  have hE : MeasurableSet E :=
    measurableSet_mem_riiConfidenceRegion θStar hX hε hYhat hY_eq α b
  have hsub : {ω | riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) = ∅} ⊆ Eᶜ := by
    intro ω hω hmem
    change θStar ∈ riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) at hmem
    rw [hω] at hmem
    exact hmem
  have hmono : P.real {ω | riiConfidenceRegion α b
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) = ∅} ≤ P.real Eᶜ :=
    measureReal_mono hsub
  have hcompl : P.real Eᶜ = 1 - P.real E := by
    rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub hE,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hcov := riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat hY_eq hNoise hPred
    hα hb0 hb1 hA2
  linarith

/-- If `Yhat` is linear in `X` with coefficient vector `θHat` (`Yhat i = ⟪θHat, X i⟫_ℝ`) and
`k ≤ m`, then `θHat ∈ confidenceRegion k X Y Yhat`. -/
theorem mem_confidenceRegion_of_linear_predictor {m d : ℕ} {k : ℕ} (hk : k ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) (hlin : ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ) :
    θHat ∈ confidenceRegion k X Y Yhat := by
  rw [mem_confidenceRegion_iff, coverageCount_def]
  have hall : Finset.univ.filter
      (fun i : Fin m => ⟪θHat, X i⟫_ℝ ∈ residualInterval (Y i) (Yhat i)) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    rw [← hlin i]
    exact self_mem_residualInterval_right (Y i) (Yhat i)
  rw [hall, Finset.card_univ, Fintype.card_fin]
  exact hk

/-- If `Yhat` is a linear predictor in `X` and `k ≤ m`, then `confidenceRegion k X Y Yhat` is
nonempty. -/
theorem confidenceRegion_nonempty_of_linear_predictor {m d : ℕ} {k : ℕ} (hk : k ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hlin : ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ) :
    (confidenceRegion k X Y Yhat).Nonempty := by
  obtain ⟨θHat, hθ⟩ := hlin
  exact ⟨θHat, mem_confidenceRegion_of_linear_predictor hk X Y Yhat θHat hθ⟩

/-- If `Yhat` is linear in `X` with coefficient vector `θHat`, then `θHat` always belongs to
`riiConfidenceRegion α b X Y Yhat`. -/
theorem mem_riiConfidenceRegion_of_linear_predictor {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) (hlin : ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ) :
    θHat ∈ riiConfidenceRegion α b X Y Yhat := by
  rw [riiConfidenceRegion_def]
  exact mem_confidenceRegion_of_linear_predictor (kThreshold_le m α b) X Y Yhat θHat hlin

/-- If `Yhat` is a linear predictor in `X`, then `riiConfidenceRegion α b X Y Yhat` is always
nonempty (so the null hypothesis cannot be rejected). -/
theorem riiConfidenceRegion_nonempty_of_linear_predictor {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hlin : ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ) :
    (riiConfidenceRegion α b X Y Yhat).Nonempty := by
  obtain ⟨θHat, hθ⟩ := hlin
  exact ⟨θHat, mem_riiConfidenceRegion_of_linear_predictor α b X Y Yhat θHat hθ⟩

/-- If `Yhat` is a linear predictor in `X`, then `riiConfidenceRegion α b X Y Yhat ≠ ∅`. -/
theorem riiConfidenceRegion_ne_empty_of_linear_predictor {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hlin : ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ) :
    riiConfidenceRegion α b X Y Yhat ≠ ∅ :=
  (riiConfidenceRegion_nonempty_of_linear_predictor α b X Y Yhat hlin).ne_empty

/-- Nonlinearity certificate for level-`k` confidence regions: if `confidenceRegion k X Y Yhat = ∅`
with `k ≤ m`, then `Yhat` cannot be a linear function of `X`. -/
theorem not_exists_linear_predictor_of_empty_confidenceRegion {m d : ℕ} {k : ℕ} (hk : k ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hempty : confidenceRegion k X Y Yhat = ∅) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ := by
  intro hlin
  exact (confidenceRegion_nonempty_of_linear_predictor hk X Y Yhat hlin).ne_empty hempty

/-- Nonlinearity certificate for `riiConfidenceRegion`: if `riiConfidenceRegion α b X Y Yhat = ∅`,
then `Yhat` cannot be a linear function of `X`. -/
theorem not_exists_linear_predictor_of_empty_riiConfidenceRegion {m d : ℕ} (α b : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin d)) (Y Yhat : Fin m → ℝ)
    (hempty : riiConfidenceRegion α b X Y Yhat = ∅) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, Yhat i = ⟪θHat, X i⟫_ℝ := by
  intro hlin
  exact riiConfidenceRegion_ne_empty_of_linear_predictor α b X Y Yhat hlin hempty

/-! ### Non-Vacuity Benchmarks for Applications -/

/-- Concrete intended-domain benchmark for coordinate intervals and robust minimax optimization:
on two-dimensional general-position predictors `X = ![e_0, e_1, e_0 + e_1]` with
`Y = ![1, -1, 2]` and `Yhat = ![-1, 1, -2]` at level `k = 2`, the confidence region is nonempty
and bounded, its MILP coordinate bounds coincide with `coordLowerBound` / `coordUpperBound`
for all sufficiently large `M`, and for linear cost `f w θ = ⟪w, θ⟫_ℝ` over any nonempty
feasible set `S_W`, `robustMinimaxValue` is bounded above by the covering-orthotope relaxation. -/
theorem applications_2d_coord_minimax_benchmark :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀ + e₁]
    let Y : Fin 3 → ℝ := ![1, -1, 2]
    let Yhat : Fin 3 → ℝ := ![-1, 1, -2]
    let Θ := confidenceRegion 2 X Y Yhat
    (∃ M₀ : ℝ, ∀ M, M₀ ≤ M → ∀ j : Fin 2,
      milpCoordLowerBound 2 M X Y Yhat j = coordLowerBound j Θ ∧
      milpCoordUpperBound 2 M X Y Yhat j = coordUpperBound j Θ) ∧
    (∀ (S_W : Set (EuclideanSpace ℝ (Fin 2))), S_W.Nonempty →
      BddBelow (worstCaseCost (fun w θ => ⟪w, θ⟫_ℝ) Θ '' S_W) →
      robustMinimaxValue (fun w θ => ⟪w, θ⟫_ℝ) S_W Θ ≤
        robustMinimaxValue (fun w θ => ⟪w, θ⟫_ℝ) S_W (coveringOrthotope Θ)) := by
  intro e₀ e₁ X Y Yhat Θ
  obtain ⟨hne, hcomp, _⟩ := generalPosition_2d_compact_milp_benchmark
  have hbdd : Bornology.IsBounded Θ := hcomp.isBounded
  refine ⟨exists_bigMThreshold_coordBounds_of_isBounded 2 X Y Yhat hbdd, ?_⟩
  intro S_W hSW hbot
  exact robustMinimaxValue_le_orthotope_of_continuous (fun w θ => ⟪w, θ⟫_ℝ)
    hne hSW hbdd (fun w _ => (innerSL ℝ w).continuous) hbot

/-- Concrete intended-domain benchmark for hypothesis testing and nonlinearity certification:
on `m = 5` two-dimensional predictors in general position with `α = 1 / 2` and `b = 1 / 2`
(where `kThreshold 5 (1 / 2) (1 / 2) = 3`), the prediction vector `Yhat = ![0, 0, 1, 3, 5]` with
`Y = Yhat` produces an empty `riiConfidenceRegion`, certifying that `Yhat` cannot be realized by
any linear function of `X`. -/
theorem applications_2d_empty_nonlinearity_benchmark :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let X : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![e₀, e₁, e₀ + e₁, e₀ + (2 : ℝ) • e₁, (2 : ℝ) • e₀ + e₁]
    let Y : Fin 5 → ℝ := ![0, 0, 1, 3, 5]
    riiConfidenceRegion (1 / 2) (1 / 2) X Y Y = ∅ ∧
      ¬ ∃ θHat : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 5, Y i = ⟪θHat, X i⟫_ℝ := by
  intro e₀ e₁ X Y
  have hk3 : 3 ≤ kThreshold 5 (1 / 2) (1 / 2) := by
    rw [kThreshold_def]
    refine le_csSup ⟨5, fun _ hk => hk.1⟩ ⟨by omega, ?_⟩
    rw [binomTail_def, show Finset.Icc 3 5 = ({3, 4, 5} : Finset ℕ) from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [show Nat.choose 5 3 = 10 from by decide,
      show Nat.choose 5 4 = 5 from by decide,
      show Nat.choose 5 5 = 1 from by decide]
    norm_num
  have hempty : riiConfidenceRegion (1 / 2) (1 / 2) X Y Y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro θ hθ
    rw [mem_riiConfidenceRegion_iff, coverageCount_def] at hθ
    have hle : 3 ≤ #{i : Fin 5 | ⟪θ, X i⟫_ℝ ∈ residualInterval (Y i) (Y i)} :=
      hk3.trans hθ
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
    have hS_eq : ∀ i ∈ S, ⟪θ, X i⟫_ℝ = Y i := fun i hi => by
      have hi_mem := (Finset.mem_filter.mp (hS_sub hi)).2
      rw [mem_residualInterval_iff, min_self, max_self] at hi_mem
      exact le_antisymm hi_mem.2 hi_mem.1
    have h0 : (0 : Fin 5) ∈ S → θ 0 = 0 := fun h => by
      simpa [X, e₀, Y, EuclideanSpace.inner_single_right] using hS_eq 0 h
    have h1 : (1 : Fin 5) ∈ S → θ 1 = 0 := fun h => by
      simpa [X, e₁, Y, EuclideanSpace.inner_single_right] using hS_eq 1 h
    have h2 : (2 : Fin 5) ∈ S → θ 0 + θ 1 = 1 := fun h => by
      simpa [X, e₀, e₁, Y, inner_add_right, EuclideanSpace.inner_single_right] using hS_eq 2 h
    have h3 : (3 : Fin 5) ∈ S → θ 0 + 2 * θ 1 = 3 := fun h => by
      simpa [X, e₀, e₁, Y, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_right] using hS_eq 3 h
    have h4 : (4 : Fin 5) ∈ S → 2 * θ 0 + θ 1 = 5 := fun h => by
      simpa [X, e₀, e₁, Y, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_right] using hS_eq 4 h
    by_cases i0 : (0 : Fin 5) ∈ S
    · have e0 := h0 i0
      have hcard_erase : 1 < (S.erase 0).card := by
        rw [Finset.card_erase_of_mem i0, hS_card]
        decide
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard_erase
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    · by_cases i1 : (1 : Fin 5) ∈ S
      · have e1 := h1 i1
        have hcard_erase : 1 < (S.erase 1).card := by
          rw [Finset.card_erase_of_mem i1, hS_card]
          decide
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hcard_erase
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
        have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
        fin_cases j <;> fin_cases k <;> simp_all <;> linarith
      · have hsub234 : S ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun i hi => by
          fin_cases i
          · exact absurd hi i0
          · exact absurd hi i1
          · simp
          · simp
          · simp
        have hcard234 : ({2, 3, 4} : Finset (Fin 5)).card ≤ S.card := by
          rw [hS_card]
          decide
        have hS_eq234 : S = {2, 3, 4} := Finset.eq_of_subset_of_card_le hsub234 hcard234
        have e2 := h2 (hS_eq234 ▸ by decide)
        have e3 := h3 (hS_eq234 ▸ by decide)
        have e4 := h4 (hS_eq234 ▸ by decide)
        linarith
  exact ⟨hempty, not_exists_linear_predictor_of_empty_riiConfidenceRegion
    (1 / 2) (1 / 2) X Y Y hempty⟩

end Papers.arxiv_2401_15254
