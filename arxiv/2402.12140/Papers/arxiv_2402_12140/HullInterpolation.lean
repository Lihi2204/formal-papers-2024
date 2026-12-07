module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v4), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.PL.Interval
public import Papers.arxiv_2402_12140.StabilityPolynomial

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convex Monomial Formulation, Linear Timestep Scaling, and Hull Interpolation

Formalization of Sections 4.2, 4.3, and 4.6 (`\label{eq:OptProbConvex}`,
`\label{eq:TimestepLinearScaling}`, `\label{eq:PieceWiseLinearIntPol}`,
`\label{eq:PieceWiseLinearIntPolAlphaShapeImag}`, and `\label{eq:PieceWiseLinearIntPolAlphaShape}`)
of *Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations*
(`arXiv:2402.12140v4`, `manuscript.tex`), reusing
`TauCeti.polygonalInterp`.

## Main declarations

- `Papers.«arxiv-2402.12140».Polynomial`: `polyFromHighCoeffs`, `polyFromHighCoeffs_def`,
  `coeff_polyFromHighCoeffs_of_le`, `coeff_polyFromHighCoeffs_of_lt_le`,
  `coeff_polyFromHighCoeffs_of_gt`, `hasExpAccuracyOrder_polyFromHighCoeffs`,
  `natDegree_polyFromHighCoeffs_le`, `natDegree_polyFromHighCoeffs_eq_iff`,
  `mem_poly_le_and_hasExpAccuracyOrder_iff`, `polyFromHighCoeffs_convex_combo`.
- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - Monomial convex program (`\label{eq:OptProbConvex}`): `IsFeasibleMonomial`,
    `isFeasibleMonomial_def`, `isFeasibleMonomial_iff`, `convex_setOf_isFeasibleMonomial`,
    `isTimestepFeasiblePoly_of_isFeasibleMonomial`,
    `isTimestepFeasiblePoly_iff_exists_isFeasibleMonomial`.
  - Linear timestep scaling (`\label{eq:TimestepLinearScaling}`): `linearScaledTimestep`,
    `linearScaledTimestep_def`, `linearScaledTimestep_apply`, `linearScaledTimestep_self`,
    `linearScaledTimestep_zero_left`, `linearScaledTimestep_nonneg`, `linearScaledTimestep_mul`,
    `linearScaledTimestep_trans`, `diskStabilityOne`, `diskStabilityTwo`,
    `tendsto_sub_one_div_atTop`, `tendsto_diskSecondOrder_ratio_div_linearScaling`,
    `tendsto_diskSecondOrder_rate`, `tendsto_diskSecondOrder_vs_linearScaling_prod`.
  - Convex hull interpolant and alpha-shape enclosing curve (`\label{eq:PieceWiseLinearIntPol}`,
    `\label{eq:PieceWiseLinearIntPolAlphaShapeImag}`,
    `\label{eq:PieceWiseLinearIntPolAlphaShape}`): `hullInterpolant`, `hullInterpolant_def`,
    `hullInterpolant_node`, `hullInterpolant_eq_secantAffineMap`,
    `hullInterpolant_eq_of_mem_Ico`, `continuous_hullInterpolant`,
    `isPiecewiseAffineOn_hullInterpolant`, `hullInterpolant_eq_inf'_secantAffineMap`,
    `concaveOn_hullInterpolant`, `not_concaveOn_univ_hullInterpolant_tent`, `hullArcCurve`,
    `hullArcCurve_def`, `hullArcCurve_node`, `continuous_hullArcCurve`,
    `isPiecewiseAffineOn_hullArcCurve`, `hullArcCurve_eq_re_add_I_im`,
    `hullArcCurve_re_eq_of_mem_Ico`, `hullArcCurve_im_eq_of_mem_Ico`.

## Source correspondence & errata

- `\label{eq:OptProbConvex}`, `\label{eq:TimestepLinearScaling}`,
  `\label{eq:PieceWiseLinearIntPol}`, `\label{eq:PieceWiseLinearIntPolAlphaShapeImag}`,
  `\label{eq:PieceWiseLinearIntPolAlphaShape}`.
- Formal guard: `hullInterpolant` extends by constants outside `[x₀, x_{N+1}]` and is concave on
  `[xPts 0, xPts (Fin.last (N + 1))]` rather than on `ℝ`
  (`not_concaveOn_univ_hullInterpolant_tent`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open Papers.arxiv_2402_12140.Polynomial

namespace Polynomial

section MonomialParametrization

/-- Real polynomial of degree at most `S` with fixed Taylor prefix `∑ j ≤ p, (j!)⁻¹ X^j` and
free high-degree coefficients `α : Fin (S - p) → ℝ` (`\label{eq:OptProbConvex}`). -/
noncomputable def polyFromHighCoeffs (p S : ℕ) (α : Fin (S - p) → ℝ) : Polynomial ℝ :=
  (∑ j ∈ Finset.range (p + 1), Polynomial.C (((j.factorial : ℝ))⁻¹) * Polynomial.X ^ j) +
    ∑ k : Fin (S - p), Polynomial.C (α k) * Polynomial.X ^ (p + 1 + k.1)

/-- Definitional expansion of `polyFromHighCoeffs`. -/
lemma polyFromHighCoeffs_def (p S : ℕ) (α : Fin (S - p) → ℝ) :
    polyFromHighCoeffs p S α =
      (∑ j ∈ Finset.range (p + 1), Polynomial.C (((j.factorial : ℝ))⁻¹) * Polynomial.X ^ j) +
        ∑ k : Fin (S - p), Polynomial.C (α k) * Polynomial.X ^ (p + 1 + k.1) := rfl

private lemma coeff_polyFromHighCoeffs_split (p S : ℕ) (α : Fin (S - p) → ℝ) (j : ℕ) :
    (polyFromHighCoeffs p S α).coeff j =
      (if j ≤ p then ((j.factorial : ℝ))⁻¹ else 0) +
        if h : p < j ∧ j - (p + 1) < S - p then α ⟨j - (p + 1), h.2⟩ else 0 := by
  rw [polyFromHighCoeffs_def, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  congr 1
  · by_cases hj : j ≤ p
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hm
    · rw [ite_eq_right hj]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [show j ≠ i by omega]
  · by_cases h : p < j ∧ j - (p + 1) < S - p
    · rw [dite_eq_left h]
      let k₀ : Fin (S - p) := ⟨j - (p + 1), h.2⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, show p + 1 + (j - (p + 1)) = j by omega]
      · intro k _ hkne
        simp [show j ≠ p + 1 + k.1 from fun heq ↦ hkne (Fin.ext (by dsimp [k₀]; omega))]
      · intro hm; exact absurd (Finset.mem_univ k₀) hm
    · rw [dite_eq_right h]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [show j ≠ p + 1 + k.1 from fun heq ↦ h ⟨by omega, by rw [heq]; omega⟩]

/-- For `j ≤ p`, `(polyFromHighCoeffs p S α).coeff j = (j! : ℝ)⁻¹`. -/
theorem coeff_polyFromHighCoeffs_of_le (p S : ℕ) (α : Fin (S - p) → ℝ) {j : ℕ} (hj : j ≤ p) :
    (polyFromHighCoeffs p S α).coeff j = (j.factorial : ℝ)⁻¹ := by
  rw [coeff_polyFromHighCoeffs_split, ite_eq_left hj, dite_eq_right (by omega), add_zero]

/-- For `p < j ≤ S`, `(polyFromHighCoeffs p S α).coeff j = α ⟨j - (p + 1), _⟩`. -/
theorem coeff_polyFromHighCoeffs_of_lt_le {p S : ℕ} (α : Fin (S - p) → ℝ) {j : ℕ} (hpj : p < j)
    (hjS : j ≤ S) : (polyFromHighCoeffs p S α).coeff j = α ⟨j - (p + 1), by omega⟩ := by
  rw [coeff_polyFromHighCoeffs_split, ite_eq_right (by omega), dite_eq_left ⟨hpj, by omega⟩,
    zero_add]

/-- When `p ≤ S` and `S < j`, `(polyFromHighCoeffs p S α).coeff j = 0`. -/
theorem coeff_polyFromHighCoeffs_of_gt {p S : ℕ} (hpS : p ≤ S) (α : Fin (S - p) → ℝ) {j : ℕ}
    (hj : S < j) : (polyFromHighCoeffs p S α).coeff j = 0 := by
  rw [coeff_polyFromHighCoeffs_split, ite_eq_right (by omega), dite_eq_right (by omega), add_zero]

/-- Every `polyFromHighCoeffs p S α` has exponential accuracy order `p`. -/
theorem hasExpAccuracyOrder_polyFromHighCoeffs (p S : ℕ) (α : Fin (S - p) → ℝ) :
    HasExpAccuracyOrder (polyFromHighCoeffs p S α) p := fun j hj ↦ by
  rw [coeff_polyFromHighCoeffs_of_le p S α hj, one_div]

/-- For `p ≤ S`, `(polyFromHighCoeffs p S α).natDegree ≤ S`. -/
theorem natDegree_polyFromHighCoeffs_le {p S : ℕ} (hpS : p ≤ S) (α : Fin (S - p) → ℝ) :
    (polyFromHighCoeffs p S α).natDegree ≤ S :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_polyFromHighCoeffs_of_gt hpS α hj

/-- Exact `natDegree = S` criterion (`p ≤ S`): either `p = S`, or `α_{S-p-1} ≠ 0`. -/
theorem natDegree_polyFromHighCoeffs_eq_iff {p S : ℕ} (hpS : p ≤ S) (α : Fin (S - p) → ℝ) :
    (polyFromHighCoeffs p S α).natDegree = S ↔
      ∀ h : 0 < S - p, α ⟨S - p - 1, Nat.sub_lt h zero_lt_one⟩ ≠ 0 := by
  by_cases hlt : 0 < S - p
  · have hcoeff : (polyFromHighCoeffs p S α).coeff S =
        α ⟨S - p - 1, Nat.sub_lt hlt zero_lt_one⟩ := by
      simpa [show S - (p + 1) = S - p - 1 by omega] using
        coeff_polyFromHighCoeffs_of_lt_le α (by omega) le_rfl
    refine ⟨fun hdeg _ ↦ ?_, fun hlead ↦ le_antisymm (natDegree_polyFromHighCoeffs_le hpS α)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hlead hlt))⟩
    have hne := Polynomial.leadingCoeff_ne_zero.mpr
      (hasExpAccuracyOrder_polyFromHighCoeffs p S α).ne_zero
    change (polyFromHighCoeffs p S α).coeff (polyFromHighCoeffs p S α).natDegree ≠ 0 at hne
    rw [hdeg, hcoeff] at hne; exact hne
  · have hp_eq : p = S := by omega
    subst hp_eq
    exact ⟨fun _ h ↦ absurd h (by omega), fun _ ↦
      le_antisymm (natDegree_polyFromHighCoeffs_le le_rfl α)
        (hasExpAccuracyOrder_polyFromHighCoeffs p p α).le_natDegree⟩

/-- Characterization of real polynomials of degree `≤ S` and accuracy order `p` (`p ≤ S`) as the
exact image of `polyFromHighCoeffs p S`. -/
theorem mem_poly_le_and_hasExpAccuracyOrder_iff {p S : ℕ} (hpS : p ≤ S) {P : Polynomial ℝ} :
    (P.natDegree ≤ S ∧ HasExpAccuracyOrder P p) ↔
      ∃ α : Fin (S - p) → ℝ, P = polyFromHighCoeffs p S α := by
  constructor
  · rintro ⟨hdeg, hord⟩; refine ⟨fun k ↦ P.coeff (p + 1 + k.1), ?_⟩; ext j
    rcases le_or_gt j p with hjp | hjp
    · rw [coeff_polyFromHighCoeffs_of_le p S _ hjp, ← one_div, hord.coeff_eq hjp]
    · rcases le_or_gt j S with hjS | hjS
      · rw [coeff_polyFromHighCoeffs_of_lt_le _ hjp hjS]
        dsimp only; rw [show p + 1 + (j - (p + 1)) = j by omega]
      · rw [coeff_polyFromHighCoeffs_of_gt hpS _ hjS,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hjS)]
  · rintro ⟨α, rfl⟩
    exact ⟨natDegree_polyFromHighCoeffs_le hpS α, hasExpAccuracyOrder_polyFromHighCoeffs p S α⟩

/-- Convexity identity: for `a + b = 1`, `polyFromHighCoeffs p S` is affine in `α`. -/
theorem polyFromHighCoeffs_convex_combo (p S : ℕ) {a b : ℝ} (hab : a + b = 1)
    (α β : Fin (S - p) → ℝ) :
    polyFromHighCoeffs p S (a • α + b • β) =
      Polynomial.C a * polyFromHighCoeffs p S α + Polynomial.C b * polyFromHighCoeffs p S β := by
  let pfx : Polynomial ℝ :=
    ∑ j ∈ Finset.range (p + 1), Polynomial.C (((j.factorial : ℝ))⁻¹) * Polynomial.X ^ j
  have hpfx : Polynomial.C a * pfx + Polynomial.C b * pfx = pfx := by
    rw [← add_mul, ← map_add, hab, map_one, one_mul]
  have hsum :
      ∑ k : Fin (S - p), Polynomial.C (a * α k + b * β k) * Polynomial.X ^ (p + 1 + k.1) =
      Polynomial.C a * (∑ k : Fin (S - p), Polynomial.C (α k) * Polynomial.X ^ (p + 1 + k.1)) +
      Polynomial.C b * (∑ k : Fin (S - p), Polynomial.C (β k) * Polynomial.X ^ (p + 1 + k.1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [map_add, map_mul]; ring
  rw [polyFromHighCoeffs_def, polyFromHighCoeffs_def, polyFromHighCoeffs_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change pfx + _ = Polynomial.C a * (pfx + _) + Polynomial.C b * (pfx + _)
  conv_lhs => rw [← hpfx, hsum]
  ring

end MonomialParametrization

end Polynomial

namespace NumericalAnalysis

section MonomialConvexProgram

/-- Monomial feasibility predicate for `\label{eq:OptProbConvex}`: `0 ≤ Δt` and
`|\mathrm{P}_{S,p}(Δt * λ; α)| ≤ 1` for all `λ ∈ spec`. -/
def IsFeasibleMonomial (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) (α : Fin (S - p) → ℝ) : Prop :=
  0 ≤ Δt ∧ ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly (Polynomial.polyFromHighCoeffs p S α)

/-- Definitional expansion of `IsFeasibleMonomial`. -/
lemma isFeasibleMonomial_def (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) (α : Fin (S - p) → ℝ) :
    IsFeasibleMonomial spec S p Δt α = (0 ≤ Δt ∧ ∀ lam ∈ spec,
      (Δt : ℂ) * lam ∈ stabilityRegionPoly (Polynomial.polyFromHighCoeffs p S α)) := rfl

/-- Membership characterization for `IsFeasibleMonomial`. -/
@[simp, grind =] lemma isFeasibleMonomial_iff {spec : Set ℂ} {S p : ℕ} {Δt : ℝ}
    {α : Fin (S - p) → ℝ} : IsFeasibleMonomial spec S p Δt α ↔ 0 ≤ Δt ∧ ∀ lam ∈ spec,
      (Δt : ℂ) * lam ∈ stabilityRegionPoly (Polynomial.polyFromHighCoeffs p S α) := Iff.rfl

/-- **Convexity of `\label{eq:OptProbConvex}`**: for every spectrum `spec : Set ℂ` and fixed
timestep `Δt : ℝ`, the set of feasible monomial coefficients `α : Fin (S - p) → ℝ` is convex. -/
theorem convex_setOf_isFeasibleMonomial (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) :
    Convex ℝ {α : Fin (S - p) → ℝ | IsFeasibleMonomial spec S p Δt α} := by
  intro α hα β hβ a b ha hb hab; refine ⟨hα.1, fun lam hlam ↦ ?_⟩
  rw [mem_stabilityRegionPoly_iff, Polynomial.polyFromHighCoeffs_convex_combo p S hab α β,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, show Complex.ofRealHom a = (a : ℂ) from rfl,
    show Complex.ofRealHom b = (b : ℂ) from rfl]
  have hα_le := mem_stabilityRegionPoly_iff.mp (hα.2 lam hlam)
  have hβ_le := mem_stabilityRegionPoly_iff.mp (hβ.2 lam hlam)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

/-- Any feasible monomial parameter vector `α` with nonzero leading coefficient (when `0 < S - p`)
yields a feasible stability polynomial in `stabilityPolynomialFamily S p`. -/
theorem isTimestepFeasiblePoly_of_isFeasibleMonomial {spec : Set ℂ} {S p : ℕ} (hpS : p ≤ S)
    {Δt : ℝ} {α : Fin (S - p) → ℝ} (hfeas : IsFeasibleMonomial spec S p Δt α)
    (hlead : ∀ h : 0 < S - p, α ⟨S - p - 1, Nat.sub_lt h zero_lt_one⟩ ≠ 0) :
    IsTimestepFeasiblePoly spec S p Δt :=
  ⟨hfeas.1, Polynomial.polyFromHighCoeffs p S α,
    ⟨(Polynomial.natDegree_polyFromHighCoeffs_eq_iff hpS α).mpr hlead,
      Polynomial.hasExpAccuracyOrder_polyFromHighCoeffs p S α⟩, hfeas.2⟩

/-- Equivalence between `IsTimestepFeasiblePoly spec S p Δt` and `IsFeasibleMonomial` with a
nonzero leading high-order coefficient (`p ≤ S`). -/
theorem isTimestepFeasiblePoly_iff_exists_isFeasibleMonomial {spec : Set ℂ} {S p : ℕ}
    (hpS : p ≤ S) (Δt : ℝ) : IsTimestepFeasiblePoly spec S p Δt ↔
      ∃ α : Fin (S - p) → ℝ, IsFeasibleMonomial spec S p Δt α ∧
        ∀ h : 0 < S - p, α ⟨S - p - 1, Nat.sub_lt h zero_lt_one⟩ ≠ 0 := by
  constructor
  · rintro ⟨hΔt, P, ⟨hdeg, hord⟩, hstab⟩
    obtain ⟨α, rfl⟩ := (Polynomial.mem_poly_le_and_hasExpAccuracyOrder_iff hpS).mp ⟨hdeg.le, hord⟩
    exact ⟨α, ⟨hΔt, hstab⟩, (Polynomial.natDegree_polyFromHighCoeffs_eq_iff hpS α).mp hdeg⟩
  · rintro ⟨α, hfeas, hlead⟩; exact isTimestepFeasiblePoly_of_isFeasibleMonomial hpS hfeas hlead

end MonomialConvexProgram

section LinearTimestepScaling

/-- Linear timestep scaling `\label{eq:TimestepLinearScaling}`: `(S / S_ref) * dtRef`. -/
noncomputable def linearScaledTimestep (S S_ref : ℕ) (dtRef : ℝ) : ℝ :=
  (S : ℝ) / (S_ref : ℝ) * dtRef

/-- Definitional expansion of `linearScaledTimestep`. -/
lemma linearScaledTimestep_def (S S_ref : ℕ) (dtRef : ℝ) :
    linearScaledTimestep S S_ref dtRef = (S : ℝ) / (S_ref : ℝ) * dtRef := rfl

/-- Evaluation formula for `linearScaledTimestep`. -/
@[simp, grind =] lemma linearScaledTimestep_apply (S S_ref : ℕ) (dtRef : ℝ) :
    linearScaledTimestep S S_ref dtRef = (S : ℝ) / (S_ref : ℝ) * dtRef := rfl

/-- Scaling from `S` back to `S` (`0 < S`) is the identity. -/
theorem linearScaledTimestep_self {S : ℕ} (hS : 0 < S) (dtRef : ℝ) :
    linearScaledTimestep S S dtRef = dtRef := by
  rw [linearScaledTimestep_def, div_self (Nat.cast_ne_zero.mpr hS.ne'), one_mul]

/-- Scaling to `S = 0` gives `0`. -/
theorem linearScaledTimestep_zero_left (S_ref : ℕ) (dtRef : ℝ) :
    linearScaledTimestep 0 S_ref dtRef = 0 := by simp

/-- Linear scaling preserves nonnegativity of the reference timestep. -/
theorem linearScaledTimestep_nonneg {S S_ref : ℕ} {dtRef : ℝ} (hdt : 0 ≤ dtRef) :
    0 ≤ linearScaledTimestep S S_ref dtRef := by rw [linearScaledTimestep_def]; positivity

/-- Multiplicative scaling in the target stage count `k * S`. -/
theorem linearScaledTimestep_mul (k S S_ref : ℕ) (dtRef : ℝ) :
    linearScaledTimestep (k * S) S_ref dtRef = (k : ℝ) * linearScaledTimestep S S_ref dtRef := by
  rw [linearScaledTimestep_def, linearScaledTimestep_def, Nat.cast_mul]; ring

/-- Transitivity of linear timestep scaling along positive reference stage counts. -/
theorem linearScaledTimestep_trans {S₁ S₂ S₃ : ℕ} (h₂ : 0 < S₂) (h₃ : 0 < S₃) (dtRef : ℝ) :
    linearScaledTimestep S₁ S₂ (linearScaledTimestep S₂ S₃ dtRef) =
      linearScaledTimestep S₁ S₃ dtRef := by
  rw [linearScaledTimestep_def, linearScaledTimestep_def, linearScaledTimestep_def]
  field_simp [Nat.cast_ne_zero.mpr h₂.ne', Nat.cast_ne_zero.mpr h₃.ne']

/-- First-order disk stability polynomial `(1 + z / S)^S` stabilizes `|z + S| ≤ S`. -/
theorem diskStabilityOne {S : ℕ} (hS : 0 < S) {z : ℂ}
    (hz : z ∈ Metric.closedBall (-(S : ℂ)) S) : ‖(1 + z / (S : ℂ)) ^ S‖ ≤ 1 := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hSne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
  have hbase : ‖1 + z / (S : ℂ)‖ ≤ 1 := by
    rw [show (1 : ℂ) + z / (S : ℂ) = (z + S) / S from by field_simp [hSne]; ring,
      norm_div, Complex.norm_natCast]
    exact (div_le_one hSpos).mpr hz
  simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hbase

/-- Second-order disk stability polynomial `((S - 1) / S) * (1 + z / (S - 1))^S + 1 / S` stabilizes
the disk `|z + (S - 1)| ≤ S - 1` (`1 < S`). -/
theorem diskStabilityTwo {S : ℕ} (hS : 1 < S) {z : ℂ}
    (hz : z ∈ Metric.closedBall (-((S : ℂ) - 1)) ((S : ℝ) - 1)) :
    ‖(((S : ℂ) - 1) / S) * (1 + z / ((S : ℂ) - 1)) ^ S + 1 / (S : ℂ)‖ ≤ 1 := by
  have h1S : (1 : ℝ) < S := by exact_mod_cast hS
  have hS1pos : 0 < (S : ℝ) - 1 := by linarith
  have hSpos : (0 : ℝ) < S := by linarith
  have hcast : ((S : ℂ) - 1) = (((S : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
  have hbase : ‖1 + z / ((S : ℂ) - 1)‖ ≤ 1 := by
    have hne : ((S : ℂ) - 1) ≠ 0 := by rw [hcast]; exact Complex.ofReal_ne_zero.mpr hS1pos.ne'
    rw [show (1 : ℂ) + z / ((S : ℂ) - 1) = (z + ((S : ℂ) - 1)) / ((S : ℂ) - 1) from by
      field_simp [hne]; ring, norm_div, hcast, Complex.norm_real, Real.norm_of_nonneg hS1pos.le]
    rw [hcast] at hz; exact (div_le_one hS1pos).mpr hz
  have hpow : ‖(1 + z / ((S : ℂ) - 1)) ^ S‖ ≤ 1 := by
    simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hbase
  have hc1 : ‖((S : ℂ) - 1) / S‖ = ((S : ℝ) - 1) / S := by
    rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hS1pos.le hSpos.le)]
  have hc2 : ‖1 / (S : ℂ)‖ = 1 / (S : ℝ) := by
    rw [show (1 / (S : ℂ)) = (S : ℂ)⁻¹ from one_div _, norm_inv, Complex.norm_natCast, ← one_div]
  calc ‖(((S : ℂ) - 1) / S) * (1 + z / ((S : ℂ) - 1)) ^ S + 1 / (S : ℂ)‖
      ≤ ‖(((S : ℂ) - 1) / S) * (1 + z / ((S : ℂ) - 1)) ^ S‖ + ‖1 / (S : ℂ)‖ := norm_add_le _ _
    _ = (((S : ℝ) - 1) / S) * ‖(1 + z / ((S : ℂ) - 1)) ^ S‖ + 1 / (S : ℝ) := by
        rw [norm_mul, hc1, hc2]
    _ ≤ (((S : ℝ) - 1) / S) * 1 + 1 / (S : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow (div_nonneg hS1pos.le hSpos.le)) le_rfl
    _ = 1 := by field_simp [hSpos.ne']; ring

/-- Ratio `(S - 1) / S` of second-order to first-order disk stability radii tends to `1`. -/
theorem tendsto_sub_one_div_atTop :
    Filter.Tendsto (fun S : ℕ ↦ ((S : ℝ) - 1) / (S : ℝ)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun S : ℕ ↦ (1 : ℝ) - 1 / (S : ℝ))
      Filter.atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  field_simp [Nat.cast_ne_zero.mpr (by omega : S ≠ 0)]

/-- For fixed `S_ref > 1`, `((S - 1) / (S_ref - 1)) / (S / S_ref)` converges to
`S_ref / (S_ref - 1)`. -/
theorem tendsto_diskSecondOrder_ratio_div_linearScaling {S_ref : ℕ} (hSref : 1 < S_ref) :
    Filter.Tendsto (fun S : ℕ ↦ (((S : ℝ) - 1) / ((S_ref : ℝ) - 1)) / ((S : ℝ) / (S_ref : ℝ)))
      Filter.atTop (nhds ((S_ref : ℝ) / ((S_ref : ℝ) - 1))) := by
  have h1 : (1 : ℝ) < S_ref := by exact_mod_cast hSref
  have hden : (S_ref : ℝ) - 1 ≠ 0 := by linarith
  have hSref0 : (S_ref : ℝ) ≠ 0 := by linarith
  have hlim := tendsto_sub_one_div_atTop.mul_const ((S_ref : ℝ) / ((S_ref : ℝ) - 1))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  field_simp [Nat.cast_ne_zero.mpr (by omega : S ≠ 0), hden, hSref0]

/-- Linear growth rate of `((S - 1) / (S_ref - 1)) / S` as `S → ∞`. -/
theorem tendsto_diskSecondOrder_rate {S_ref : ℕ} (hSref : 1 < S_ref) :
    Filter.Tendsto (fun S : ℕ ↦ (((S : ℝ) - 1) / ((S_ref : ℝ) - 1)) / (S : ℝ))
      Filter.atTop (nhds (1 / ((S_ref : ℝ) - 1))) := by
  have h1 : (1 : ℝ) < S_ref := by exact_mod_cast hSref
  have hden : (S_ref : ℝ) - 1 ≠ 0 := by linarith
  refine (tendsto_sub_one_div_atTop.div_const ((S_ref : ℝ) - 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  field_simp [Nat.cast_ne_zero.mpr (by omega : S ≠ 0), hden]

/-- Joint asymptotic agreement: as `(S, S_ref) → (∞, ∞)`, `((S - 1)/(S_ref - 1)) / (S / S_ref)`
converges to `1`. -/
theorem tendsto_diskSecondOrder_vs_linearScaling_prod :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (((p.1 : ℝ) - 1) / ((p.2 : ℝ) - 1)) / ((p.1 : ℝ) / (p.2 : ℝ)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds 1) := by
  have hdiv := (tendsto_sub_one_div_atTop.comp Filter.tendsto_fst).div
    (tendsto_sub_one_div_atTop.comp Filter.tendsto_snd) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 2)] with p hp
  have hp1 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : (2 : ℝ) ≤ p.2 := by exact_mod_cast hp.2
  have hp2m : (p.2 : ℝ) - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, Function.comp_apply]; field_simp [hp1, hp2, hp2m]

end LinearTimestepScaling

section ConvexHullInterpolant

/-- Piecewise-linear convex hull interpolant `I(x; σ^{Hull})` (`\label{eq:PieceWiseLinearIntPol}`),
reusing `TauCeti.polygonalInterp`. -/
noncomputable def hullInterpolant {N : ℕ} (xPts yPts : Fin (N + 2) → ℝ) : ℝ → ℝ :=
  TauCeti.polygonalInterp xPts yPts

/-- Definitional expansion of `hullInterpolant`. -/
lemma hullInterpolant_def {N : ℕ} (xPts yPts : Fin (N + 2) → ℝ) :
    hullInterpolant xPts yPts = TauCeti.polygonalInterp xPts yPts := rfl

/-- Nodal interpolation for `hullInterpolant` along strictly increasing real parts `xPts`. -/
theorem hullInterpolant_node {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) (j : Fin (N + 2)) :
    hullInterpolant xPts yPts (xPts j) = yPts j := TauCeti.polygonalInterp_node hx yPts j

/-- On `[xPts j.castSucc, xPts j.succ]`, `hullInterpolant` equals the `j`-th secant affine map. -/
theorem hullInterpolant_eq_secantAffineMap {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) (j : Fin (N + 1)) {x : ℝ}
    (hmem : x ∈ Set.Icc (xPts j.castSucc) (xPts j.succ)) :
    hullInterpolant xPts yPts x = TauCeti.secantAffineMap xPts yPts j x :=
  TauCeti.polygonalInterp_eq_secantAffineMap hx yPts j hmem

/-- Explicit formula `\label{eq:PieceWiseLinearIntPol}` on `[xPts j.castSucc, xPts j.succ)`. -/
theorem hullInterpolant_eq_of_mem_Ico {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) (j : Fin (N + 1)) {x : ℝ}
    (hxj : x ∈ Set.Ico (xPts j.castSucc) (xPts j.succ)) :
    hullInterpolant xPts yPts x = yPts j.castSucc +
      ((yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc)) *
        (x - xPts j.castSucc) := by
  rw [hullInterpolant_eq_secantAffineMap hx yPts j ⟨hxj.1, hxj.2.le⟩,
    TauCeti.secantAffineMap_apply, smul_eq_mul]; ring

/-- Global continuity of `hullInterpolant` under `StrictMono xPts`. -/
theorem continuous_hullInterpolant {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) : Continuous (hullInterpolant xPts yPts) :=
  TauCeti.continuous_polygonalInterp hx yPts

/-- Global piecewise affineness of `hullInterpolant` on `ℝ` under `StrictMono xPts`. -/
theorem isPiecewiseAffineOn_hullInterpolant {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) : TauCeti.IsPiecewiseAffineOn (hullInterpolant xPts yPts) Set.univ :=
  TauCeti.isPiecewiseAffineOn_polygonalInterp hx yPts

private lemma secantAffineMap_step_diff {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    (yPts : Fin (N + 2) → ℝ) {i i' : Fin (N + 1)} (hi : i.1 + 1 = i'.1) (x : ℝ) :
    TauCeti.secantAffineMap xPts yPts i' x - TauCeti.secantAffineMap xPts yPts i x =
      ((yPts i'.succ - yPts i'.castSucc) / (xPts i'.succ - xPts i'.castSucc) -
        (yPts i.succ - yPts i.castSucc) / (xPts i.succ - xPts i.castSucc)) *
          (x - xPts i.succ) := by
  have hmid : i'.castSucc = i.succ := Fin.ext (by simp [hi])
  have hne1 : xPts i.succ - xPts i.castSucc ≠ 0 := sub_ne_zero.mpr (hx i.castSucc_lt_succ).ne'
  have hne2 : xPts i'.succ - xPts i'.castSucc ≠ 0 := sub_ne_zero.mpr (hx i'.castSucc_lt_succ).ne'
  rw [TauCeti.secantAffineMap_apply, TauCeti.secantAffineMap_apply, smul_eq_mul, smul_eq_mul, hmid]
  field_simp [hne1, hne2]; ring

private lemma secantAffineMap_le_of_le {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    {yPts : Fin (N + 2) → ℝ}
    (hslopes : Antitone fun j : Fin (N + 1) ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc)) :
    ∀ (d : ℕ) (j k : Fin (N + 1)), k.1 = j.1 + d → ∀ x ≤ xPts j.succ,
      TauCeti.secantAffineMap xPts yPts j x ≤ TauCeti.secantAffineMap xPts yPts k x := by
  intro d
  induction d with
  | zero => intro j k hk x _; have hjk : j = k := Fin.ext (by omega); subst hjk; exact le_rfl
  | succ d ih =>
    intro j k hk x hxle
    let i : Fin (N + 1) := ⟨j.1 + d, by omega⟩
    have hx_i : x ≤ xPts i.succ := hxle.trans (hx.monotone (Fin.le_def.mpr (by simp [i])))
    have hstep := secantAffineMap_step_diff hx yPts (i := i) (i' := k) (by simp [i]; omega) x
    have hslope_le : (yPts k.succ - yPts k.castSucc) / (xPts k.succ - xPts k.castSucc) -
        (yPts i.succ - yPts i.castSucc) / (xPts i.succ - xPts i.castSucc) ≤ 0 :=
      sub_nonpos.mpr (hslopes (Fin.le_def.mpr (by simp [i]; omega)))
    have hdiff : 0 ≤ TauCeti.secantAffineMap xPts yPts k x -
        TauCeti.secantAffineMap xPts yPts i x := by
      rw [hstep]; exact mul_nonneg_of_nonpos_of_nonpos hslope_le (sub_nonpos.mpr hx_i)
    exact (ih j i rfl x hxle).trans (sub_nonneg.mp hdiff)

private lemma secantAffineMap_le_of_ge {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    {yPts : Fin (N + 2) → ℝ}
    (hslopes : Antitone fun j : Fin (N + 1) ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc)) :
    ∀ (d : ℕ) (j k : Fin (N + 1)), j.1 = k.1 + d → ∀ x, xPts j.castSucc ≤ x →
      TauCeti.secantAffineMap xPts yPts j x ≤ TauCeti.secantAffineMap xPts yPts k x := by
  intro d
  induction d with
  | zero => intro j k hk x _; have hjk : j = k := Fin.ext (by omega); subst hjk; exact le_rfl
  | succ d ih =>
    intro j k hk x hxge
    let i : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
    have hmid : k.succ = i.castSucc := Fin.ext (by simp [i])
    have hx_k : xPts k.succ ≤ x :=
      (hx.monotone (hmid ▸ Fin.le_def.mpr (by simp [i]; omega))).trans hxge
    have hstep := secantAffineMap_step_diff hx yPts (i := k) (i' := i) (by simp [i]) x
    have hslope_le : (yPts i.succ - yPts i.castSucc) / (xPts i.succ - xPts i.castSucc) -
        (yPts k.succ - yPts k.castSucc) / (xPts k.succ - xPts k.castSucc) ≤ 0 :=
      sub_nonpos.mpr (hslopes (Fin.le_def.mpr (by simp [i])))
    have hdiff : TauCeti.secantAffineMap xPts yPts i x -
        TauCeti.secantAffineMap xPts yPts k x ≤ 0 := by
      rw [hstep]; exact mul_nonpos_of_nonpos_of_nonneg hslope_le (sub_nonneg.mpr hx_k)
    exact (ih j i (by simp [i]; omega) x hxge).trans (sub_nonpos.mp hdiff)

/-- On `[xPts 0, xPts (Fin.last (N + 1))]`, a hull interpolant with antitone secant slopes equals
the pointwise `Finset.inf'` of all secant affine maps. -/
theorem hullInterpolant_eq_inf'_secantAffineMap {N : ℕ} {xPts : Fin (N + 2) → ℝ}
    (hx : StrictMono xPts) {yPts : Fin (N + 2) → ℝ}
    (hslopes : Antitone fun j : Fin (N + 1) ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc))
    {x : ℝ} (hxIcc : x ∈ Set.Icc (xPts 0) (xPts (Fin.last (N + 1)))) :
    hullInterpolant xPts yPts x =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin (N + 1) ↦
        TauCeti.secantAffineMap xPts yPts k x := by
  have hsub : Order.IsIntervalSubdivision xPts (xPts 0) (xPts (Fin.last (N + 1))) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hx.monotone, rfl, rfl⟩
  rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N)] at hxIcc
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxIcc
  rw [hullInterpolant_eq_secantAffineMap hx yPts j hj]
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
    (Finset.inf'_le _ (Finset.mem_univ j))
  rcases le_or_gt j.1 k.1 with hjk | hkj
  · exact secantAffineMap_le_of_le hx hslopes (k.1 - j.1) j k (by omega) x hj.2
  · exact secantAffineMap_le_of_ge hx hslopes (j.1 - k.1) j k (by omega) x hj.1

/-- **Concavity on the spectrum interval**: when `xPts` is strictly increasing and the secant
slopes are antitone, `hullInterpolant xPts yPts` is `ConcaveOn ℝ` on
`[xPts 0, xPts (Fin.last (N + 1))]`. -/
theorem concaveOn_hullInterpolant {N : ℕ} {xPts : Fin (N + 2) → ℝ} (hx : StrictMono xPts)
    {yPts : Fin (N + 2) → ℝ}
    (hslopes : Antitone fun j : Fin (N + 1) ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc)) :
    ConcaveOn ℝ (Set.Icc (xPts 0) (xPts (Fin.last (N + 1)))) (hullInterpolant xPts yPts) := by
  let S : Set ℝ := Set.Icc (xPts 0) (xPts (Fin.last (N + 1)))
  have hinf : ConcaveOn ℝ S fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun k : Fin (N + 1) ↦
      TauCeti.secantAffineMap xPts yPts k x := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ Finset.le_inf' Finset.univ_nonempty _
      fun k _ ↦ ?_⟩
    have hk_aff : (TauCeti.secantAffineMap xPts yPts k) (a • x + b • y) =
        a • (TauCeti.secantAffineMap xPts yPts k x) +
          b • (TauCeti.secantAffineMap xPts yPts k y) := by
      simp only [TauCeti.secantAffineMap_apply, smul_eq_mul]
      have h1 : yPts k.castSucc = a * yPts k.castSucc + b * yPts k.castSucc := by
        rw [← add_mul, hab, one_mul]
      have h2 : a * x + b * y - xPts k.castSucc =
          a * (x - xPts k.castSucc) + b * (y - xPts k.castSucc) := by
        calc a * x + b * y - xPts k.castSucc =
              a * x + b * y - (a + b) * xPts k.castSucc := by rw [hab, one_mul]
          _ = a * (x - xPts k.castSucc) + b * (y - xPts k.castSucc) := by ring
      rw [h2]; linarith
    rw [hk_aff]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) ha)
      (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) hb)
  exact hinf.congr fun x hxS ↦ (hullInterpolant_eq_inf'_secantAffineMap hx hslopes hxS).symm

/-- Necessity of restricting concavity to `[xPts 0, xPts (Fin.last (N + 1))]`: the tent interpolant
on `![0, 1, 2]` with values `![0, 1, 0]` has antitone slopes (`1, -1`), is concave on `[0, 2]`,
and fails global concavity on `ℝ` due to its constant left tail. -/
theorem not_concaveOn_univ_hullInterpolant_tent :
    let xPts : Fin 3 → ℝ := ![0, 1, 2]
    let yPts : Fin 3 → ℝ := ![0, 1, 0]
    StrictMono xPts ∧
      Antitone (fun j : Fin 2 ↦ (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc)) ∧
      ConcaveOn ℝ (Set.Icc (xPts 0) (xPts (Fin.last 2))) (hullInterpolant xPts yPts) ∧
      ¬ ConcaveOn ℝ Set.univ (hullInterpolant xPts yPts) := by
  intro xPts yPts
  have hx : StrictMono xPts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [xPts] at hij ⊢
  have hslopes : Antitone fun j : Fin 2 ↦
      (yPts j.succ - yPts j.castSucc) / (xPts j.succ - xPts j.castSucc) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [xPts, yPts]
  refine ⟨hx, hslopes, concaveOn_hullInterpolant hx hslopes, fun hconc ↦ ?_⟩
  have hmid := hconc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hneg1 : hullInterpolant xPts yPts (-1) = 0 :=
    TauCeti.polygonalInterp_of_le_first yPts (show (-1 : ℝ) ≤ xPts 0 from by norm_num [xPts])
  have h0 : hullInterpolant xPts yPts 0 = 0 := by
    simpa [xPts, yPts] using hullInterpolant_node hx yPts 0
  have h1 : hullInterpolant xPts yPts 1 = 1 := by
    simpa [xPts, yPts] using hullInterpolant_node hx yPts 1
  rw [show (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 by norm_num, h0, hneg1, h1] at hmid
  norm_num at hmid

/-- Arc-length-parametrized piecewise-linear complex curve `γ(τ)`
(`\label{eq:PieceWiseLinearIntPolAlphaShapeImag}`, `\label{eq:PieceWiseLinearIntPolAlphaShape}`),
reusing `TauCeti.polygonalInterp`. -/
noncomputable def hullArcCurve {N : ℕ} (τPts : Fin (N + 2) → ℝ) (zPts : Fin (N + 2) → ℂ) :
    ℝ → ℂ := TauCeti.polygonalInterp τPts zPts

/-- Definitional expansion of `hullArcCurve`. -/
lemma hullArcCurve_def {N : ℕ} (τPts : Fin (N + 2) → ℝ) (zPts : Fin (N + 2) → ℂ) :
    hullArcCurve τPts zPts = TauCeti.polygonalInterp τPts zPts := rfl

/-- Nodal interpolation for `hullArcCurve` under `StrictMono τPts`. -/
theorem hullArcCurve_node {N : ℕ} {τPts : Fin (N + 2) → ℝ} (hτ : StrictMono τPts)
    (zPts : Fin (N + 2) → ℂ) (j : Fin (N + 2)) :
    hullArcCurve τPts zPts (τPts j) = zPts j := TauCeti.polygonalInterp_node hτ zPts j

/-- Continuity of `hullArcCurve` under `StrictMono τPts`. -/
theorem continuous_hullArcCurve {N : ℕ} {τPts : Fin (N + 2) → ℝ} (hτ : StrictMono τPts)
    (zPts : Fin (N + 2) → ℂ) : Continuous (hullArcCurve τPts zPts) :=
  TauCeti.continuous_polygonalInterp hτ zPts

/-- Global piecewise affineness of `hullArcCurve` on `ℝ` under `StrictMono τPts`. -/
theorem isPiecewiseAffineOn_hullArcCurve {N : ℕ} {τPts : Fin (N + 2) → ℝ} (hτ : StrictMono τPts)
    (zPts : Fin (N + 2) → ℂ) : TauCeti.IsPiecewiseAffineOn (hullArcCurve τPts zPts) Set.univ :=
  TauCeti.isPiecewiseAffineOn_polygonalInterp hτ zPts

/-- Componentwise decomposition of `hullArcCurve` into real and imaginary scalar interpolants
(`\label{eq:PieceWiseLinearIntPolAlphaShapeImag}`, `\label{eq:PieceWiseLinearIntPolAlphaShape}`). -/
theorem hullArcCurve_eq_re_add_I_im {N : ℕ} (τPts : Fin (N + 2) → ℝ) (zPts : Fin (N + 2) → ℂ)
    (τ : ℝ) :
    hullArcCurve τPts zPts τ =
      ((TauCeti.polygonalInterp τPts (Complex.re ∘ zPts) τ : ℝ) : ℂ) +
        Complex.I * ((TauCeti.polygonalInterp τPts (Complex.im ∘ zPts) τ : ℝ) : ℂ) := by
  classical
  have hc := TauCeti.polygonalInterp_def τPts zPts τ
  have hre := TauCeti.polygonalInterp_def τPts (Complex.re ∘ zPts) τ
  have him := TauCeti.polygonalInterp_def τPts (Complex.im ∘ zPts) τ
  rw [hullArcCurve_def, hc, hre, him]
  split_ifs with h0 hex
  · apply Complex.ext <;> simp
  · simp only [TauCeti.secantAffineMap_apply, Function.comp_apply, Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- Real part formula `\label{eq:PieceWiseLinearIntPolAlphaShape}` of `hullArcCurve` on
`[τPts j.castSucc, τPts j.succ)`. -/
theorem hullArcCurve_re_eq_of_mem_Ico {N : ℕ} {τPts : Fin (N + 2) → ℝ} (hτ : StrictMono τPts)
    (zPts : Fin (N + 2) → ℂ) (j : Fin (N + 1)) {τ : ℝ}
    (hτj : τ ∈ Set.Ico (τPts j.castSucc) (τPts j.succ)) :
    (hullArcCurve τPts zPts τ).re = (zPts j.castSucc).re +
      (((zPts j.succ).re - (zPts j.castSucc).re) / (τPts j.succ - τPts j.castSucc)) *
        (τ - τPts j.castSucc) := by
  rw [hullArcCurve_eq_re_add_I_im τPts zPts τ]
  simpa [hullInterpolant_def] using hullInterpolant_eq_of_mem_Ico hτ (Complex.re ∘ zPts) j hτj

/-- Imaginary part formula `\label{eq:PieceWiseLinearIntPolAlphaShapeImag}` of `hullArcCurve` on
`[τPts j.castSucc, τPts j.succ)`. -/
theorem hullArcCurve_im_eq_of_mem_Ico {N : ℕ} {τPts : Fin (N + 2) → ℝ} (hτ : StrictMono τPts)
    (zPts : Fin (N + 2) → ℂ) (j : Fin (N + 1)) {τ : ℝ}
    (hτj : τ ∈ Set.Ico (τPts j.castSucc) (τPts j.succ)) :
    (hullArcCurve τPts zPts τ).im = (zPts j.castSucc).im +
      (((zPts j.succ).im - (zPts j.castSucc).im) / (τPts j.succ - τPts j.castSucc)) *
        (τ - τPts j.castSucc) := by
  rw [hullArcCurve_eq_re_add_I_im τPts zPts τ]
  simpa [hullInterpolant_def] using hullInterpolant_eq_of_mem_Ico hτ (Complex.im ∘ zPts) j hτj

end ConvexHullInterpolant

end NumericalAnalysis

end Papers.arxiv_2402_12140
