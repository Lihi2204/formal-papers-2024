module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Topology.Algebra.Polynomial

/-!
# Stability Polynomial Optimization and Shifted Arnoldi Outer-Spectrum Estimation

Formalizes Sections 4, 4.1, and 4.2 of Daniel Doehring, Michael Schlottke-Lakemper,
Gregor J. Gassner, and Manuel Torrilhon, *Multirate Time-Integration based on Dynamic ODE
Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics*
(`arXiv:2403.05144v1`, DOI `10.1016/j.jcp.2024.113223`) in Lean with standard axioms:

1. **Monomial stability polynomials and timestep optimization** (Section 4):
   `perkMonomialStabPoly`, `perkMonomialStabPolyComplex`, coefficient/origin/degree formulas,
   agreement with `Dahlquist.expTaylorPolynomial`, `IsSpectrumStable`, second/third-quadrant
   conjugate-symmetry reductions, closedness/boundedness/attainment of `maxAdmissibleTimestep`,
   and convective/dyadic refinement scaling with `dyadicRefinedStageDegree`.
2. **Shifted Arnoldi outer-spectrum estimation** (Section 4.1): `hullAvgSpacing`,
   `segmentSubdivision`, `scaledHullShift`, shift invariance of `Module.End.krylovSubspace` and
   `Matrix.IsArnoldiDecomp`, Ritz eigenvalue translation, shift-and-invert Ritz residuals and
   invariant-breakdown eigenvectors, resolvent proximity ordering, and finite-union deduplication.

## Main declarations

- Monomial stability polynomials & optimal timesteps: `perkMonomialStabPoly`,
  `perkMonomialStabPolyComplex`, `coeff_perkMonomialStabPoly`, `coeff_perkMonomialStabPoly_of_le`,
  `coeff_perkMonomialStabPoly_of_gt_le`, `coeff_perkMonomialStabPoly_of_gt`,
  `eval_zero_perkMonomialStabPoly`, `eval_zero_perkMonomialStabPolyComplex`,
  `perkMonomialStabPolyComplex_of_le`, `coeff_perkMonomialStabPolyComplex_eq_expTaylorPolynomial`,
  `le_natDegree_perkMonomialStabPoly`, `natDegree_perkMonomialStabPoly_eq_of_lt`,
  `natDegree_perkMonomialStabPoly_eq_of_le`, `natDegree_perkMonomialStabPolyComplex_eq_of_lt`,
  `natDegree_perkMonomialStabPolyComplex_eq_of_le`, `IsSpectrumStable`, `isSpectrumStable_zero`,
  `IsSpectrumStable.mono_left`, `isSpectrumStable_map_real_iff_secondQuadrant`,
  `isSpectrumStable_map_real_iff_thirdQuadrant`, `admissibleTimestepSet`, `maxAdmissibleTimestep`,
  `isClosed_admissibleTimestepSet`, `bddAbove_admissibleTimestepSet`,
  `isGreatest_maxAdmissibleTimestep`, `maxAdmissibleTimestep_nonneg`,
  `isSpectrumStable_maxAdmissibleTimestep`, `le_maxAdmissibleTimestep`,
  `isSpectrumStable_image_mul_iff`, `maxAdmissibleTimestep_image_mul`,
  `maxAdmissibleTimestep_dyadicRefinement`, `dyadicRefinedStageDegree`,
  `maxAdmissibleTimestep_dyadicRefinedStageDegree`.
- Shifted Arnoldi spectrum estimation: `hullAvgSpacing`, `hullAvgSpacing_nonneg`,
  `hullAvgSpacing_eq_zero_iff`, `segmentSubdivision`, `exists_segmentSubdivision_norm_sub_lt`,
  `scaledHullShift`, `scaledHullShift_comp`, `norm_inv_sub_le_iff`, `card_biUnion_le_sum_card`,
  `card_biUnion_lt_sum_card_iff`, `krylovSubspace_add_algebraMap`, `krylovSubspace_sub_algebraMap`,
  `arnoldiResidualMatrix`, `isArnoldiDecomp_sub_smul_one_iff`, `mulVec_add_smul_one_eq_smul_iff`,
  `arnoldi_shift_invert_ritz_residual`, `arnoldi_shift_invert_ritz_eigenvector_of_eq_zero`.

## Source correspondence

- `\label{eq:AStab}`, `\label{eq:OptimizationProblem}`:
  `perkMonomialStabPoly`, `perkMonomialStabPolyComplex`, `IsSpectrumStable`,
  `maxAdmissibleTimestep`, `isGreatest_maxAdmissibleTimestep`, `maxAdmissibleTimestep_image_mul`,
  `maxAdmissibleTimestep_dyadicRefinement`, `dyadicRefinedStageDegree`.
- `\label{sec:SpectraGeneration}`: `isSpectrumStable_map_real_iff_secondQuadrant`,
  `isSpectrumStable_map_real_iff_thirdQuadrant`, `hullAvgSpacing`,
  `exists_segmentSubdivision_norm_sub_lt`, `scaledHullShift`,
  `krylovSubspace_sub_algebraMap`, `isArnoldiDecomp_sub_smul_one_iff`,
  `mulVec_add_smul_one_eq_smul_iff`, `arnoldi_shift_invert_ritz_residual`,
  `norm_inv_sub_le_iff`, `card_biUnion_le_sum_card`, `card_biUnion_lt_sum_card_iff`.

## Formalization notes

None.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2403_05144

/-! ### 1. Monomial Stability Polynomials and Optimal Timestep Scaling -/

section MonomialStabilityPolynomial
/-- Order-$p$, degree-$E$ P-ERK monomial stability polynomial
$\sum_{i=0}^p \frac{z^i}{i!} + \sum_{i=p+1}^E \alpha_i z^i$ over $\mathbb{R}$. -/
noncomputable def perkMonomialStabPoly (p E : ℕ) (α : ℕ → ℝ) : Polynomial ℝ :=
  (∑ i ∈ Finset.range (p + 1), Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) +
    ∑ i ∈ Finset.Ico (p + 1) (E + 1), Polynomial.monomial i (α i)
theorem perkMonomialStabPoly_def (p E : ℕ) (α : ℕ → ℝ) : perkMonomialStabPoly p E α =
    (∑ i ∈ Finset.range (p + 1), Polynomial.monomial i ((i.factorial : ℝ)⁻¹)) +
      ∑ i ∈ Finset.Ico (p + 1) (E + 1), Polynomial.monomial i (α i) := by rfl
/-- Complexification of `perkMonomialStabPoly` obtained via `algebraMap ℝ ℂ`. -/
noncomputable def perkMonomialStabPolyComplex (p E : ℕ) (α : ℕ → ℝ) : Polynomial ℂ :=
  (perkMonomialStabPoly p E α).map (algebraMap ℝ ℂ)
theorem perkMonomialStabPolyComplex_def (p E : ℕ) (α : ℕ → ℝ) :
    perkMonomialStabPolyComplex p E α = (perkMonomialStabPoly p E α).map (algebraMap ℝ ℂ) := by rfl
/-- Full piecewise coefficient formula for `perkMonomialStabPoly p E α`. -/
theorem coeff_perkMonomialStabPoly (p E : ℕ) (α : ℕ → ℝ) (j : ℕ) :
    (perkMonomialStabPoly p E α).coeff j =
      if j ≤ p then (j.factorial : ℝ)⁻¹ else if j ≤ E then α j else 0 := by
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℝ),
      (∑ i ∈ s, g i).coeff j = ∑ i ∈ s, (g i).coeff j :=
    fun s g ↦ map_sum (Polynomial.lcoeff ℝ j) g s
  rw [perkMonomialStabPoly_def, Polynomial.coeff_add, hsum, hsum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hjp : j ≤ p
  · have hnot : j ∉ Finset.Ico (p + 1) (E + 1) := by simp [Finset.mem_Ico]; omega
    simp [hjp, Finset.mem_range.mpr (by omega : j < p + 1), hnot]
  · have hnot1 : j ∉ Finset.range (p + 1) := by simp [Finset.mem_range]; omega
    by_cases hjE : j ≤ E
    · have hmem2 : j ∈ Finset.Ico (p + 1) (E + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simp [hjp, hjE, hnot1, hmem2]
    · have hnot2 : j ∉ Finset.Ico (p + 1) (E + 1) := by simp [Finset.mem_Ico]; omega
      simp [hjp, hjE, hnot1, hnot2]
/-- Order-consistency coefficients: for `j ≤ p`, `(perkMonomialStabPoly p E α).coeff j = (j!)⁻¹`. -/
@[simp, grind =] theorem coeff_perkMonomialStabPoly_of_le {p E j : ℕ} (α : ℕ → ℝ) (hj : j ≤ p) :
    (perkMonomialStabPoly p E α).coeff j = (j.factorial : ℝ)⁻¹ := by
  rw [coeff_perkMonomialStabPoly, ite_eq_left hj]
/-- Free coefficients: for `p < j ≤ E`, `(perkMonomialStabPoly p E α).coeff j = α j`. -/
theorem coeff_perkMonomialStabPoly_of_gt_le {p E j : ℕ} (α : ℕ → ℝ) (hpj : p < j) (hjE : j ≤ E) :
    (perkMonomialStabPoly p E α).coeff j = α j := by
  rw [coeff_perkMonomialStabPoly, ite_eq_right (by omega), ite_eq_left hjE]
/-- High-degree vanishing: for `p < j` and `E < j`, `(perkMonomialStabPoly p E α).coeff j = 0`. -/
theorem coeff_perkMonomialStabPoly_of_gt {p E j : ℕ} (α : ℕ → ℝ) (hpj : p < j) (hEj : E < j) :
    (perkMonomialStabPoly p E α).coeff j = 0 := by
  rw [coeff_perkMonomialStabPoly, ite_eq_right (by omega), ite_eq_right (by omega)]
@[simp, grind =] theorem coeff_perkMonomialStabPolyComplex (p E : ℕ) (α : ℕ → ℝ) (j : ℕ) :
    (perkMonomialStabPolyComplex p E α).coeff j = ((perkMonomialStabPoly p E α).coeff j : ℂ) := by
  rw [perkMonomialStabPolyComplex_def, Polynomial.coeff_map, Complex.coe_algebraMap]
/-- Every `perkMonomialStabPoly` evaluates to `1` at `0`. -/
@[simp, grind =] theorem eval_zero_perkMonomialStabPoly (p E : ℕ) (α : ℕ → ℝ) :
    (perkMonomialStabPoly p E α).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_perkMonomialStabPoly_of_le α (Nat.zero_le p)]
  simp
/-- Every `perkMonomialStabPolyComplex` evaluates to `1` at `0`. -/
@[simp, grind =] theorem eval_zero_perkMonomialStabPolyComplex (p E : ℕ) (α : ℕ → ℝ) :
    (perkMonomialStabPolyComplex p E α).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_perkMonomialStabPolyComplex,
    coeff_perkMonomialStabPoly_of_le α (Nat.zero_le p)]; simp
/-- `perkMonomialStabPoly p E α` is never the zero polynomial. -/
theorem perkMonomialStabPoly_ne_zero (p E : ℕ) (α : ℕ → ℝ) : perkMonomialStabPoly p E α ≠ 0 :=
  fun h ↦ zero_ne_one ((Polynomial.eval_zero (x := (0 : ℝ))).symm.trans
    (h ▸ eval_zero_perkMonomialStabPoly p E α))
/-- `perkMonomialStabPolyComplex p E α` is never the zero polynomial. -/
theorem perkMonomialStabPolyComplex_ne_zero (p E : ℕ) (α : ℕ → ℝ) :
    perkMonomialStabPolyComplex p E α ≠ 0 :=
  fun h ↦ zero_ne_one ((Polynomial.eval_zero (x := (0 : ℂ))).symm.trans
    (h ▸ eval_zero_perkMonomialStabPolyComplex p E α))
/-- For `j ≤ p`, `(perkMonomialStabPolyComplex p E α).coeff j` matches `expTaylorPolynomial p`. -/
theorem coeff_perkMonomialStabPolyComplex_eq_expTaylorPolynomial {p E j : ℕ} (α : ℕ → ℝ)
    (hj : j ≤ p) :
    (perkMonomialStabPolyComplex p E α).coeff j = (Dahlquist.expTaylorPolynomial p).coeff j := by
  rw [coeff_perkMonomialStabPolyComplex, coeff_perkMonomialStabPoly_of_le α hj,
    Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hj]; push_cast; rfl
/-- When `E ≤ p`, `perkMonomialStabPolyComplex p E α = Dahlquist.expTaylorPolynomial p`. -/
theorem perkMonomialStabPolyComplex_of_le {p E : ℕ} (α : ℕ → ℝ) (hEp : E ≤ p) :
    perkMonomialStabPolyComplex p E α = Dahlquist.expTaylorPolynomial p := by
  ext j; by_cases hjp : j ≤ p
  · exact coeff_perkMonomialStabPolyComplex_eq_expTaylorPolynomial α hjp
  · rw [coeff_perkMonomialStabPolyComplex, coeff_perkMonomialStabPoly_of_gt α (by omega) (by omega),
      Dahlquist.coeff_expTaylorPolynomial, ite_eq_right hjp, Complex.ofReal_zero]
@[simp, grind =] theorem perkMonomialStabPolyComplex_self (p : ℕ) (α : ℕ → ℝ) :
    perkMonomialStabPolyComplex p p α = Dahlquist.expTaylorPolynomial p :=
  perkMonomialStabPolyComplex_of_le α le_rfl
/-- The natural degree of `perkMonomialStabPoly p E α` is always at least `p`. -/
theorem le_natDegree_perkMonomialStabPoly (p E : ℕ) (α : ℕ → ℝ) :
    p ≤ (perkMonomialStabPoly p E α).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero ?_; rw [coeff_perkMonomialStabPoly_of_le α le_rfl]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
/-- When `p < E` and `α E ≠ 0`, `perkMonomialStabPoly p E α` has natural degree `E`. -/
theorem natDegree_perkMonomialStabPoly_eq_of_lt {p E : ℕ} {α : ℕ → ℝ} (hpE : p < E)
    (hα : α E ≠ 0) : (perkMonomialStabPoly p E α).natDegree = E := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
      coeff_perkMonomialStabPoly_of_gt α (by omega) hj) ?_
  rwa [coeff_perkMonomialStabPoly_of_gt_le α hpE le_rfl]
/-- When `E ≤ p`, `perkMonomialStabPoly p E α` has natural degree `p`. -/
theorem natDegree_perkMonomialStabPoly_eq_of_le {p E : ℕ} (α : ℕ → ℝ) (hEp : E ≤ p) :
    (perkMonomialStabPoly p E α).natDegree = p := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
      coeff_perkMonomialStabPoly_of_gt α hj (by omega)) ?_
  rw [coeff_perkMonomialStabPoly_of_le α le_rfl]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
@[simp, grind =] theorem natDegree_perkMonomialStabPolyComplex (p E : ℕ) (α : ℕ → ℝ) :
    (perkMonomialStabPolyComplex p E α).natDegree = (perkMonomialStabPoly p E α).natDegree :=
  Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) _
/-- When `p < E` and `α E ≠ 0`, `perkMonomialStabPolyComplex p E α` has natural degree `E`. -/
theorem natDegree_perkMonomialStabPolyComplex_eq_of_lt {p E : ℕ} {α : ℕ → ℝ} (hpE : p < E)
    (hα : α E ≠ 0) : (perkMonomialStabPolyComplex p E α).natDegree = E := by
  rw [natDegree_perkMonomialStabPolyComplex, natDegree_perkMonomialStabPoly_eq_of_lt hpE hα]
/-- When `E ≤ p`, `perkMonomialStabPolyComplex p E α` has natural degree `p`. -/
theorem natDegree_perkMonomialStabPolyComplex_eq_of_le {p E : ℕ} (α : ℕ → ℝ) (hEp : E ≤ p) :
    (perkMonomialStabPolyComplex p E α).natDegree = p := by
  rw [natDegree_perkMonomialStabPolyComplex, natDegree_perkMonomialStabPoly_eq_of_le α hEp]
end MonomialStabilityPolynomial

section SpectrumStabilityAndOptimization
/-- Absolute stability of `P : Polynomial ℂ` on spectrum `σ ⊆ ℂ` at timestep `Δt : ℝ`. -/
def IsSpectrumStable (P : Polynomial ℂ) (σ : Set ℂ) (Δt : ℝ) : Prop :=
  ∀ z ∈ σ, ‖P.eval ((Δt : ℂ) * z)‖ ≤ 1
theorem isSpectrumStable_def (P : Polynomial ℂ) (σ : Set ℂ) (Δt : ℝ) :
    IsSpectrumStable P σ Δt = ∀ z ∈ σ, ‖P.eval ((Δt : ℂ) * z)‖ ≤ 1 := by rfl
@[grind =] theorem isSpectrumStable_iff {P : Polynomial ℂ} {σ : Set ℂ} {Δt : ℝ} :
    IsSpectrumStable P σ Δt ↔ ∀ z ∈ σ, ‖P.eval ((Δt : ℂ) * z)‖ ≤ 1 := Iff.rfl
/-- `IsSpectrumStable P σ Δt` holds iff `(Δt : ℂ) * ·` maps `σ` into `stabilityRegion P.eval`. -/
theorem isSpectrumStable_iff_mapsTo_stabilityRegion {P : Polynomial ℂ} {σ : Set ℂ} {Δt : ℝ} :
    IsSpectrumStable P σ Δt ↔
      Set.MapsTo (fun z : ℂ ↦ (Δt : ℂ) * z) σ (Dahlquist.stabilityRegion P.eval) := Iff.rfl
/-- At `Δt = 0`, `IsSpectrumStable P σ 0` holds whenever `‖P.eval 0‖ ≤ 1`. -/
theorem isSpectrumStable_zero {P : Polynomial ℂ} (h0 : ‖P.eval 0‖ ≤ 1) (σ : Set ℂ) :
    IsSpectrumStable P σ 0 := fun _ _ ↦ by simpa using h0
/-- Every `perkMonomialStabPolyComplex p E α` is spectrum-stable at `Δt = 0`. -/
theorem isSpectrumStable_perkMonomialStabPolyComplex_zero (p E : ℕ) (α : ℕ → ℝ) (σ : Set ℂ) :
    IsSpectrumStable (perkMonomialStabPolyComplex p E α) σ 0 := isSpectrumStable_zero (by simp) σ
/-- Subset anti-monotonicity: restricting `σ` to a subset preserves `IsSpectrumStable`. -/
theorem IsSpectrumStable.mono_left {P : Polynomial ℂ} {σ₁ σ₂ : Set ℂ} {Δt : ℝ}
    (hsub : σ₁ ⊆ σ₂) (h : IsSpectrumStable P σ₂ Δt) : IsSpectrumStable P σ₁ Δt :=
  fun z hz ↦ h z (hsub hz)
/-- Every polynomial is vacuously spectrum-stable on the empty spectrum `∅`. -/
theorem isSpectrumStable_empty (P : Polynomial ℂ) (Δt : ℝ) :
    IsSpectrumStable P ∅ Δt := fun _ hz ↦ False.elim hz
/-- Spectrum stability on `σ₁ ∪ σ₂` holds iff it holds on both `σ₁` and `σ₂`. -/
@[grind =] theorem isSpectrumStable_union_iff {P : Polynomial ℂ} {σ₁ σ₂ : Set ℂ} {Δt : ℝ} :
    IsSpectrumStable P (σ₁ ∪ σ₂) Δt ↔ IsSpectrumStable P σ₁ Δt ∧ IsSpectrumStable P σ₂ Δt :=
  ⟨fun h ↦ ⟨h.mono_left Set.subset_union_left, h.mono_left Set.subset_union_right⟩,
    fun ⟨h₁, h₂⟩ _ hz ↦ hz.elim (h₁ _) (h₂ _)⟩
private lemma norm_eval_map_real_conj (P : Polynomial ℝ) (Δt : ℝ) (z : ℂ) :
    ‖(P.map (algebraMap ℝ ℂ)).eval ((Δt : ℂ) * (starRingEnd ℂ z))‖ =
      ‖(P.map (algebraMap ℝ ℂ)).eval ((Δt : ℂ) * z)‖ := by
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext r; simp
  have heval : (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ ((Δt : ℂ) * z)) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval ((Δt : ℂ) * z)) := by
    rw [Polynomial.eval_map, Polynomial.eval_map,
      Polynomial.hom_eval₂ P (algebraMap ℝ ℂ) (starRingEnd ℂ) ((Δt : ℂ) * z), hcomp]
  rw [show (Δt : ℂ) * starRingEnd ℂ z = starRingEnd ℂ ((Δt : ℂ) * z) by simp, heval,
    RingHomIsometric.norm_map]
/-- For real `P` and conjugate-symmetric `σ`, stability on `σ` holds iff it holds on `0 ≤ z.im`. -/
theorem isSpectrumStable_map_real_iff_im_nonneg {P : Polynomial ℝ} {σ : Set ℂ}
    (hconj : ∀ z ∈ σ, starRingEnd ℂ z ∈ σ) (Δt : ℝ) :
    IsSpectrumStable (P.map (algebraMap ℝ ℂ)) σ Δt ↔
      IsSpectrumStable (P.map (algebraMap ℝ ℂ)) {z ∈ σ | 0 ≤ z.im} Δt := by
  refine ⟨fun h ↦ h.mono_left fun _ hz ↦ hz.1, fun h z hz ↦ ?_⟩
  rcases le_total 0 z.im with him | him
  · exact h z ⟨hz, him⟩
  · rw [← norm_eval_map_real_conj P Δt z]; exact h _ ⟨hconj z hz, by simpa using him⟩
/-- For real `P` and conjugate-symmetric `σ`, stability on `σ` holds iff it holds on `z.im ≤ 0`. -/
theorem isSpectrumStable_map_real_iff_im_nonpos {P : Polynomial ℝ} {σ : Set ℂ}
    (hconj : ∀ z ∈ σ, starRingEnd ℂ z ∈ σ) (Δt : ℝ) :
    IsSpectrumStable (P.map (algebraMap ℝ ℂ)) σ Δt ↔
      IsSpectrumStable (P.map (algebraMap ℝ ℂ)) {z ∈ σ | z.im ≤ 0} Δt := by
  refine ⟨fun h ↦ h.mono_left fun _ hz ↦ hz.1, fun h z hz ↦ ?_⟩
  rcases le_total z.im 0 with him | him
  · exact h z ⟨hz, him⟩
  · rw [← norm_eval_map_real_conj P Δt z]; exact h _ ⟨hconj z hz, by simpa using him⟩
/-- Second-quadrant reduction for real `P` on conjugate-symmetric `σ ⊆ {z : ℂ | z.re ≤ 0}`. -/
theorem isSpectrumStable_map_real_iff_secondQuadrant {P : Polynomial ℝ} {σ : Set ℂ}
    (hre : σ ⊆ {z : ℂ | z.re ≤ 0}) (hconj : ∀ z ∈ σ, starRingEnd ℂ z ∈ σ) (Δt : ℝ) :
    IsSpectrumStable (P.map (algebraMap ℝ ℂ)) σ Δt ↔
      IsSpectrumStable (P.map (algebraMap ℝ ℂ)) {z ∈ σ | z.re ≤ 0 ∧ 0 ≤ z.im} Δt := by
  rw [isSpectrumStable_map_real_iff_im_nonneg hconj Δt, show {z ∈ σ | 0 ≤ z.im} =
    {z ∈ σ | z.re ≤ 0 ∧ 0 ≤ z.im} from Set.ext fun z ↦
      ⟨fun ⟨hz, him⟩ ↦ ⟨hz, hre hz, him⟩, fun ⟨hz, _, him⟩ ↦ ⟨hz, him⟩⟩]
/-- Third-quadrant reduction for real `P` on conjugate-symmetric `σ ⊆ {z : ℂ | z.re ≤ 0}`. -/
theorem isSpectrumStable_map_real_iff_thirdQuadrant {P : Polynomial ℝ} {σ : Set ℂ}
    (hre : σ ⊆ {z : ℂ | z.re ≤ 0}) (hconj : ∀ z ∈ σ, starRingEnd ℂ z ∈ σ) (Δt : ℝ) :
    IsSpectrumStable (P.map (algebraMap ℝ ℂ)) σ Δt ↔
      IsSpectrumStable (P.map (algebraMap ℝ ℂ)) {z ∈ σ | z.re ≤ 0 ∧ z.im ≤ 0} Δt := by
  rw [isSpectrumStable_map_real_iff_im_nonpos hconj Δt, show {z ∈ σ | z.im ≤ 0} =
    {z ∈ σ | z.re ≤ 0 ∧ z.im ≤ 0} from Set.ext fun z ↦
      ⟨fun ⟨hz, him⟩ ↦ ⟨hz, hre hz, him⟩, fun ⟨hz, _, him⟩ ↦ ⟨hz, him⟩⟩]

/-- Set of non-negative admissible timesteps `{Δt : ℝ | 0 ≤ Δt ∧ IsSpectrumStable P σ Δt}`. -/
def admissibleTimestepSet (P : Polynomial ℂ) (σ : Set ℂ) : Set ℝ :=
  {Δt : ℝ | 0 ≤ Δt ∧ IsSpectrumStable P σ Δt}
theorem admissibleTimestepSet_def (P : Polynomial ℂ) (σ : Set ℂ) :
    admissibleTimestepSet P σ = {Δt : ℝ | 0 ≤ Δt ∧ IsSpectrumStable P σ Δt} := by rfl
@[grind =] theorem mem_admissibleTimestepSet_iff {P : Polynomial ℂ} {σ : Set ℂ} {Δt : ℝ} :
    Δt ∈ admissibleTimestepSet P σ ↔ 0 ≤ Δt ∧ IsSpectrumStable P σ Δt := Iff.rfl
/-- Maximal admissible timestep `sSup {Δt : ℝ | 0 ≤ Δt ∧ IsSpectrumStable P σ Δt}`. -/
noncomputable def maxAdmissibleTimestep (P : Polynomial ℂ) (σ : Set ℂ) : ℝ :=
  sSup (admissibleTimestepSet P σ)
theorem maxAdmissibleTimestep_def (P : Polynomial ℂ) (σ : Set ℂ) :
    maxAdmissibleTimestep P σ = sSup {Δt : ℝ | 0 ≤ Δt ∧ IsSpectrumStable P σ Δt} := by rfl
/-- When `‖P.eval 0‖ ≤ 1`, `admissibleTimestepSet P σ` contains `0` and is nonempty. -/
theorem nonempty_admissibleTimestepSet {P : Polynomial ℂ} (h0 : ‖P.eval 0‖ ≤ 1) (σ : Set ℂ) :
    (admissibleTimestepSet P σ).Nonempty := ⟨0, le_rfl, isSpectrumStable_zero h0 σ⟩
/-- For any complex polynomial `P` and `σ ⊆ ℂ`, `admissibleTimestepSet P σ` is closed in `ℝ`. -/
theorem isClosed_admissibleTimestepSet (P : Polynomial ℂ) (σ : Set ℂ) :
    IsClosed (admissibleTimestepSet P σ) := by
  rw [show admissibleTimestepSet P σ =
      Set.Ici (0 : ℝ) ∩ ⋂ z ∈ σ, {Δt : ℝ | ‖P.eval ((Δt : ℂ) * z)‖ ≤ 1} by
    ext Δt; simp [admissibleTimestepSet_def, IsSpectrumStable]]
  exact isClosed_Ici.inter (isClosed_biInter fun z _ ↦ isClosed_Iic.preimage
    ((P.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).norm))
/-- For `1 ≤ P.natDegree` and `∃ z ∈ σ, z ≠ 0`, `admissibleTimestepSet P σ` is bounded above. -/
theorem bddAbove_admissibleTimestepSet {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree) {σ : Set ℂ}
    (hσ : ∃ z ∈ σ, z ≠ 0) : BddAbove (admissibleTimestepSet P σ) := by
  obtain ⟨z₀, hz₀, hne⟩ := hσ
  obtain ⟨R, hR⟩ := (Dahlquist.isBounded_stabilityRegion_poly hp).subset_closedBall (0 : ℂ)
  refine ⟨R / ‖z₀‖, fun Δt hΔt ↦ ?_⟩
  have hnorm : ‖(Δt : ℂ) * z₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (hΔt.2 z₀ hz₀)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔt.1] at hnorm
  exact (le_div_iff₀ (norm_pos_iff.mpr hne)).mpr hnorm
/-- Attainment: when `1 ≤ P.natDegree`, `‖P.eval 0‖ ≤ 1`, and `∃ z ∈ σ, z ≠ 0`,
`maxAdmissibleTimestep P σ` is the greatest element of `admissibleTimestepSet P σ`. -/
theorem isGreatest_maxAdmissibleTimestep {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) :
    IsGreatest (admissibleTimestepSet P σ) (maxAdmissibleTimestep P σ) := by
  have hb := bddAbove_admissibleTimestepSet hp hσ
  exact ⟨(isClosed_admissibleTimestepSet P σ).csSup_mem (nonempty_admissibleTimestepSet h0 σ) hb,
    fun _ hΔt ↦ le_csSup hb hΔt⟩
/-- Non-negativity of `maxAdmissibleTimestep P σ`. -/
theorem maxAdmissibleTimestep_nonneg {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) :
    0 ≤ maxAdmissibleTimestep P σ := (isGreatest_maxAdmissibleTimestep hp h0 hσ).1.1
/-- Attainment of absolute stability at `maxAdmissibleTimestep P σ`. -/
theorem isSpectrumStable_maxAdmissibleTimestep {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) :
    IsSpectrumStable P σ (maxAdmissibleTimestep P σ) :=
  (isGreatest_maxAdmissibleTimestep hp h0 hσ).1.2
/-- Maximality of `maxAdmissibleTimestep P σ` over all non-negative spectrum-stable timesteps. -/
theorem le_maxAdmissibleTimestep {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hstab : IsSpectrumStable P σ Δt) : Δt ≤ maxAdmissibleTimestep P σ :=
  (isGreatest_maxAdmissibleTimestep hp h0 hσ).2 ⟨hΔt, hstab⟩
/-- Attainment of `maxAdmissibleTimestep` for `perkMonomialStabPolyComplex p E α` (`1 ≤ p`). -/
theorem isGreatest_maxAdmissibleTimestep_perkMonomialStabPolyComplex {p : ℕ} (hp : 1 ≤ p)
    (E : ℕ) (α : ℕ → ℝ) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) :
    IsGreatest (admissibleTimestepSet (perkMonomialStabPolyComplex p E α) σ)
      (maxAdmissibleTimestep (perkMonomialStabPolyComplex p E α) σ) :=
  isGreatest_maxAdmissibleTimestep ((natDegree_perkMonomialStabPolyComplex p E α).symm ▸
    hp.trans (le_natDegree_perkMonomialStabPoly p E α)) (by simp) hσ
/-- Scaling `σ` by `κ : ℝ` transforms `IsSpectrumStable` at `Δt` into stability at `κ * Δt`. -/
theorem isSpectrumStable_image_mul_iff (P : Polynomial ℂ) (σ : Set ℂ) (κ Δt : ℝ) :
    IsSpectrumStable P ((fun z : ℂ ↦ (κ : ℂ) * z) '' σ) Δt ↔ IsSpectrumStable P σ (κ * Δt) := by
  simp only [IsSpectrumStable, Set.forall_mem_image]
  exact forall₂_congr fun z _ ↦ by
    rw [show (Δt : ℂ) * ((κ : ℂ) * z) = ((κ * Δt : ℝ) : ℂ) * z by push_cast; ring]
/-- Convective mesh-refinement scaling: for `κ > 0`, scaling `σ` by `κ` divides
`maxAdmissibleTimestep` by `κ`. -/
theorem maxAdmissibleTimestep_image_mul {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    maxAdmissibleTimestep P ((fun z : ℂ ↦ (κ : ℂ) * z) '' σ) = maxAdmissibleTimestep P σ / κ := by
  have hG := isGreatest_maxAdmissibleTimestep hp h0 hσ
  refine IsGreatest.csSup_eq ⟨⟨div_nonneg hG.1.1 hκ.le, ?_⟩, fun Δt hΔt ↦ ?_⟩
  · rw [isSpectrumStable_image_mul_iff, mul_div_cancel₀ _ hκ.ne']; exact hG.1.2
  · rw [le_div_iff₀' hκ]
    exact hG.2 ⟨mul_nonneg hκ.le hΔt.1, (isSpectrumStable_image_mul_iff P σ κ Δt).mp hΔt.2⟩
/-- Dyadic refinement scaling: `r` halvings scale `σ` by `2 ^ r` and divide `maxAdmissibleTimestep`
by `2 ^ r`. -/
theorem maxAdmissibleTimestep_dyadicRefinement {P : Polynomial ℂ} (hp : 1 ≤ P.natDegree)
    (h0 : ‖P.eval 0‖ ≤ 1) {σ : Set ℂ} (hσ : ∃ z ∈ σ, z ≠ 0) (r : ℕ) :
    maxAdmissibleTimestep P ((fun z : ℂ ↦ (((2 : ℝ) ^ r : ℝ) : ℂ) * z) '' σ) =
      maxAdmissibleTimestep P σ / (2 : ℝ) ^ r :=
  maxAdmissibleTimestep_image_mul hp h0 hσ (by positivity)
/-- Exponential stage-degree law $S^{(r+1)} = S^{(1)} \cdot 2^r$ across `r` dyadic refinements. -/
def dyadicRefinedStageDegree (S₁ r : ℕ) : ℕ := S₁ * 2 ^ r
theorem dyadicRefinedStageDegree_def (S₁ r : ℕ) : dyadicRefinedStageDegree S₁ r = S₁ * 2 ^ r :=
  by rfl
@[simp, grind =] theorem dyadicRefinedStageDegree_zero (S₁ : ℕ) :
    dyadicRefinedStageDegree S₁ 0 = S₁ := by simp [dyadicRefinedStageDegree]
@[simp, grind =] theorem dyadicRefinedStageDegree_succ (S₁ r : ℕ) :
    dyadicRefinedStageDegree S₁ (r + 1) = 2 * dyadicRefinedStageDegree S₁ r := by
  simp [dyadicRefinedStageDegree]; ring
/-- Under linear stage-degree timestep scaling `maxAdmissibleTimestep (P E) σ = c * E`, degree
`dyadicRefinedStageDegree S₁ r` preserves the coarse timestep across `r` dyadic refinements. -/
theorem maxAdmissibleTimestep_dyadicRefinedStageDegree {P : ℕ → Polynomial ℂ} {σ : Set ℂ} {c : ℝ}
    (S₁ r : ℕ) (hp : 1 ≤ (P (dyadicRefinedStageDegree S₁ r)).natDegree)
    (h0 : ‖(P (dyadicRefinedStageDegree S₁ r)).eval 0‖ ≤ 1) (hσ : ∃ z ∈ σ, z ≠ 0)
    (hlin_ref : maxAdmissibleTimestep (P (dyadicRefinedStageDegree S₁ r)) σ =
      c * (dyadicRefinedStageDegree S₁ r : ℝ))
    (hlin_base : maxAdmissibleTimestep (P S₁) σ = c * (S₁ : ℝ)) :
    maxAdmissibleTimestep (P (dyadicRefinedStageDegree S₁ r))
        ((fun z : ℂ ↦ (((2 : ℝ) ^ r : ℝ) : ℂ) * z) '' σ) = maxAdmissibleTimestep (P S₁) σ := by
  rw [maxAdmissibleTimestep_dyadicRefinement hp h0 hσ r, hlin_ref, hlin_base,
    dyadicRefinedStageDegree_def]
  push_cast; rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity : ((2 : ℝ) ^ r) ≠ 0)]
end SpectrumStabilityAndOptimization

/-! ### 2. Shifted Arnoldi Outer-Spectrum Estimation -/

section HullSpacingAndScaling
/-- Average consecutive spacing $\delta = \frac{1}{K+1} \sum_{k=0}^K \|\mu_{k+1} - \mu_k\|_2$
along `K + 2` hull vertices in `ℂ`. -/
noncomputable def hullAvgSpacing {K : ℕ} (μ : Fin (K + 2) → ℂ) : ℝ :=
  (∑ k : Fin (K + 1), ‖μ k.succ - μ k.castSucc‖) / (K + 1 : ℝ)
theorem hullAvgSpacing_def {K : ℕ} (μ : Fin (K + 2) → ℂ) :
    hullAvgSpacing μ = (∑ k : Fin (K + 1), ‖μ k.succ - μ k.castSucc‖) / (K + 1 : ℝ) := by rfl
/-- `hullAvgSpacing μ` is always non-negative. -/
theorem hullAvgSpacing_nonneg {K : ℕ} (μ : Fin (K + 2) → ℂ) : 0 ≤ hullAvgSpacing μ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
/-- `hullAvgSpacing μ = 0` iff all hull vertices coincide with `μ 0`. -/
theorem hullAvgSpacing_eq_zero_iff {K : ℕ} {μ : Fin (K + 2) → ℂ} :
    hullAvgSpacing μ = 0 ↔ ∀ k : Fin (K + 2), μ k = μ 0 := by
  rw [hullAvgSpacing_def, div_eq_zero_iff]
  simp only [show (K + 1 : ℝ) ≠ 0 by positivity, or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _), Finset.mem_univ, norm_eq_zero,
    sub_eq_zero, true_implies]
  refine ⟨fun h k ↦ ?_, fun h k ↦ by rw [h k.succ, h k.castSucc]⟩
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih => exact (h j).trans ih
/-- Uniform `M`-step subdivision along the segment from `z₀` to `z₁` in `ℂ`. -/
noncomputable def segmentSubdivision (z₀ z₁ : ℂ) (M : ℕ) (j : Fin (M + 1)) : ℂ :=
  z₀ + (((j.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * (z₁ - z₀)
theorem segmentSubdivision_def (z₀ z₁ : ℂ) (M : ℕ) (j : Fin (M + 1)) :
    segmentSubdivision z₀ z₁ M j = z₀ + (((j.1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * (z₁ - z₀) := by rfl
@[simp, grind =] theorem segmentSubdivision_zero (z₀ z₁ : ℂ) (M : ℕ) :
    segmentSubdivision z₀ z₁ M 0 = z₀ := by simp [segmentSubdivision]
theorem segmentSubdivision_last (z₀ z₁ : ℂ) {M : ℕ} (hM : 0 < M) :
    segmentSubdivision z₀ z₁ M (Fin.last M) = z₁ := by
  simp [segmentSubdivision, Fin.last, div_self (Nat.cast_ne_zero.mpr hM.ne' : (M : ℝ) ≠ 0)]
/-- Every point of `segmentSubdivision z₀ z₁ M` (`M > 0`) lies on `segment ℝ z₀ z₁`. -/
theorem segmentSubdivision_mem_segment (z₀ z₁ : ℂ) {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    segmentSubdivision z₀ z₁ M j ∈ segment ℝ z₀ z₁ := by
  let t : ℝ := (j.1 : ℝ) / (M : ℝ)
  have ht1 : t ≤ 1 :=
    (div_le_one (by exact_mod_cast hM)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    sub_add_cancel 1 t, ?_⟩
  change (1 - t) • z₀ + t • z₁ = z₀ + (t : ℂ) * (z₁ - z₀)
  rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
/-- Consecutive subdivision points are spaced by `‖z₁ - z₀‖ / M` when `0 < M`. -/
theorem norm_segmentSubdivision_succ_sub_castSucc (z₀ z₁ : ℂ) {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ‖segmentSubdivision z₀ z₁ M j.succ - segmentSubdivision z₀ z₁ M j.castSucc‖ =
      ‖z₁ - z₀‖ / (M : ℝ) := by
  rw [show segmentSubdivision z₀ z₁ M j.succ - segmentSubdivision z₀ z₁ M j.castSucc =
      (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * (z₁ - z₀) by
    simp only [segmentSubdivision_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    push_cast; ring]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
/-- Every segment `[z₀, z₁]` admits a uniform subdivision on `segment ℝ z₀ z₁` with step `< δ`
("below the average distance δ", `\label{sec:SpectraGeneration}` step 2). -/
theorem exists_segmentSubdivision_norm_sub_lt (z₀ z₁ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ segmentSubdivision z₀ z₁ M 0 = z₀ ∧
      segmentSubdivision z₀ z₁ M (Fin.last M) = z₁ ∧
      (∀ j : Fin (M + 1), segmentSubdivision z₀ z₁ M j ∈ segment ℝ z₀ z₁) ∧
      ∀ j : Fin M,
        ‖segmentSubdivision z₀ z₁ M j.succ - segmentSubdivision z₀ z₁ M j.castSucc‖ < δ := by
  let M : ℕ := ⌈‖z₁ - z₀‖ / δ⌉₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  refine ⟨M, hM, segmentSubdivision_zero z₀ z₁ M, segmentSubdivision_last z₀ z₁ hM,
    segmentSubdivision_mem_segment z₀ z₁ hM, fun j ↦ ?_⟩
  rw [norm_segmentSubdivision_succ_sub_castSucc z₀ z₁ hM j, div_lt_iff₀ (by exact_mod_cast hM)]
  have hceil : ‖z₁ - z₀‖ ≤ δ * (⌈‖z₁ - z₀‖ / δ⌉₊ : ℝ) :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _) |>.trans_eq (mul_comm _ _)
  have hM_gt : (⌈‖z₁ - z₀‖ / δ⌉₊ : ℝ) < (M : ℝ) := by
    simp only [M, Nat.cast_add, Nat.cast_one, lt_add_iff_pos_right, zero_lt_one]
  exact hceil.trans_lt (mul_lt_mul_of_pos_left hM_gt hδ)
/-- Scaled convex-hull Arnoldi shift $\mu_k = \frac{\widetilde{h}}{h} \widetilde{\mu}_k$. -/
noncomputable def scaledHullShift (hTilde h : ℝ) (μTilde : ℂ) : ℂ :=
  ((hTilde / h : ℝ) : ℂ) * μTilde
theorem scaledHullShift_def (hTilde h : ℝ) (μTilde : ℂ) :
    scaledHullShift hTilde h μTilde = ((hTilde / h : ℝ) : ℂ) * μTilde := by rfl
@[simp, grind =] theorem scaledHullShift_apply (hTilde h : ℝ) (μTilde : ℂ) :
    scaledHullShift hTilde h μTilde = ((hTilde / h : ℝ) : ℂ) * μTilde := by rfl
/-- At equal coarse and target grid widths `h ≠ 0`, `scaledHullShift h h` is the identity. -/
@[grind =] theorem scaledHullShift_self {h : ℝ} (hh : h ≠ 0) (μTilde : ℂ) :
    scaledHullShift h h μTilde = μTilde := by simp [scaledHullShift, div_self hh]
/-- Two-stage grid-refinement shift scaling composes transitively across `hMid ≠ 0`. -/
theorem scaledHullShift_comp (h₁ h₂ : ℝ) {hMid : ℝ} (hhMid : hMid ≠ 0) (μTilde : ℂ) :
    scaledHullShift hMid h₂ (scaledHullShift h₁ hMid μTilde) = scaledHullShift h₁ h₂ μTilde := by
  simp only [scaledHullShift_apply, ← mul_assoc]; congr 1; norm_cast; field_simp [hhMid]
/-- Resolvent proximity ordering: `‖(z₂ - μ)⁻¹‖ ≤ ‖(z₁ - μ)⁻¹‖ ↔ ‖z₁ - μ‖ ≤ ‖z₂ - μ‖`. -/
theorem norm_inv_sub_le_iff {𝕜 : Type*} [NormedDivisionRing 𝕜] {z₁ z₂ μ : 𝕜}
    (h₁ : 0 < ‖z₁ - μ‖) (h₂ : 0 < ‖z₂ - μ‖) :
    ‖(z₂ - μ)⁻¹‖ ≤ ‖(z₁ - μ)⁻¹‖ ↔ ‖z₁ - μ‖ ≤ ‖z₂ - μ‖ := by
  rw [norm_inv, norm_inv, inv_le_inv₀ h₂ h₁]
/-- Deduplicated finite-union cardinality bound `|(⋃ k, Λ k)| ≤ ∑ k, |Λ k|`. -/
theorem card_biUnion_le_sum_card {α : Type*} [DecidableEq α] {K : ℕ} (Λ : Fin K → Finset α) :
    (Finset.univ.biUnion Λ).card ≤ ∑ k : Fin K, (Λ k).card := Finset.card_biUnion_le
/-- Strict deduplication drop `|(⋃ k, Λ k)| < ∑ k, |Λ k|` occurs iff two distinct shifts `k₁ ≠ k₂`
recover a common eigenvalue `z ∈ Λ k₁ ∩ Λ k₂`. -/
theorem card_biUnion_lt_sum_card_iff {α : Type*} [DecidableEq α] {K : ℕ} (Λ : Fin K → Finset α) :
    (Finset.univ.biUnion Λ).card < ∑ k : Fin K, (Λ k).card ↔
      ∃ k₁ k₂ : Fin K, k₁ ≠ k₂ ∧ ∃ z : α, z ∈ Λ k₁ ∧ z ∈ Λ k₂ := by
  have hsum : (∑ k : Fin K, (Λ k).card) =
      ∑ z ∈ Finset.univ.biUnion Λ, (Finset.univ.filter fun k : Fin K ↦ z ∈ Λ k).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun hz ↦ ⟨⟨k, hz⟩, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
  have hle : ∀ z ∈ Finset.univ.biUnion Λ,
      1 ≤ (Finset.univ.filter fun k : Fin K ↦ z ∈ Λ k).card := fun z hz ↦ by
    obtain ⟨k, -, hzk⟩ := Finset.mem_biUnion.mp hz
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzk⟩⟩
  rw [hsum, Finset.card_eq_sum_ones]
  refine ⟨fun hlt ↦ ?_, fun ⟨k₁, k₂, hne, z, hz₁, hz₂⟩ ↦ ?_⟩
  · obtain ⟨z, -, hzlt⟩ := Finset.exists_lt_of_sum_lt hlt
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hzlt
    exact ⟨k₁, k₂, hne, z, (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
  · refine Finset.sum_lt_sum hle ⟨z, Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_univ k₁, hz₁⟩, ?_⟩
    exact Finset.one_lt_card.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hz₁⟩,
      k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hz₂⟩, hne⟩
end HullSpacingAndScaling

/-! ### 3. Krylov and Arnoldi Shift Invariance and Shift-and-Invert Ritz Residuals -/

section KrylovShiftInvariance
private lemma krylovSubspace_add_algebraMap_le {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (μ : R) (v : M) (m : ℕ) :
    (f + algebraMap R (Module.End R M) μ).krylovSubspace v m ≤ f.krylovSubspace v m := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; dsimp only
  rw [(Algebra.commute_algebraMap_right μ f).add_pow j, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hij : i < m := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hi) hj
  have happly : ((f ^ i * (algebraMap R (Module.End R M) μ) ^ (j - i) *
        (j.choose i : Module.End R M)) v) = (j.choose i : R) • (μ ^ (j - i)) • ((f ^ i) v) := by
    rw [← map_natCast (algebraMap R (Module.End R M)) (j.choose i), ← map_pow,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul]
  rw [happly]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace v hij))
/-- Shift invariance of finite Krylov subspaces under `+ algebraMap R (Module.End R M) μ`. -/
theorem krylovSubspace_add_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (μ : R) (v : M) (m : ℕ) :
    (f + algebraMap R (Module.End R M) μ).krylovSubspace v m = f.krylovSubspace v m := by
  refine le_antisymm (krylovSubspace_add_algebraMap_le f μ v m) ?_
  simpa [map_neg, add_neg_cancel_right] using
    krylovSubspace_add_algebraMap_le (f + algebraMap R (Module.End R M) μ) (-μ) v m
/-- Shift invariance $\mathcal{K}_m(f - \mu I, v) = \mathcal{K}_m(f, v)$ over any `CommRing R`. -/
theorem krylovSubspace_sub_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (f : Module.End R M) (μ : R) (v : M) (m : ℕ) :
    (f - algebraMap R (Module.End R M) μ).krylovSubspace v m = f.krylovSubspace v m := by
  rw [sub_eq_add_neg, ← map_neg, krylovSubspace_add_algebraMap]
end KrylovShiftInvariance

section ArnoldiShiftAndInvert
/-- Rank-one Arnoldi residual matrix $R = h_{\mathrm{sub}} q_{\mathrm{next}} e_{k-1}^*$ in
`Matrix.IsArnoldiDecomp`. -/
def arnoldiResidualMatrix {I 𝕜 : Type*} [Mul 𝕜] [Zero 𝕜] (k : ℕ) (h_sub : 𝕜)
    (q_next : EuclideanSpace 𝕜 I) : Matrix I (Fin k) 𝕜 :=
  Matrix.of fun i (j : Fin k) ↦ if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0
theorem arnoldiResidualMatrix_def {I 𝕜 : Type*} [Mul 𝕜] [Zero 𝕜] (k : ℕ) (h_sub : 𝕜)
    (q_next : EuclideanSpace 𝕜 I) : arnoldiResidualMatrix k h_sub q_next =
      Matrix.of fun i (j : Fin k) ↦ if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0 := by rfl
@[simp, grind =] theorem arnoldiResidualMatrix_apply {I 𝕜 : Type*} [Mul 𝕜] [Zero 𝕜] (k : ℕ)
    (h_sub : 𝕜) (q_next : EuclideanSpace 𝕜 I) (i : I) (j : Fin k) :
    arnoldiResidualMatrix k h_sub q_next i j =
      if (j : ℕ) + 1 = k then h_sub * q_next.ofLp i else 0 := by rfl
@[simp, grind =] theorem arnoldiResidualMatrix_zero {I 𝕜 : Type*} [MulZeroClass 𝕜] (k : ℕ)
    (q_next : EuclideanSpace 𝕜 I) : arnoldiResidualMatrix k (0 : 𝕜) q_next = 0 := by ext; simp
/-- Ritz eigenvalue translation: `(H + μ • 1) *ᵥ y = z • y` holds iff `H *ᵥ y = (z - μ) • y`. -/
theorem mulVec_add_smul_one_eq_smul_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (H : Matrix n n R) (μ z : R) (y : n → R) :
    (H + μ • (1 : Matrix n n R)) *ᵥ y = z • y ↔ H *ᵥ y = (z - μ) • y := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul, ← eq_sub_iff_add_eq]

section RCLike
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
private lemma isUpperHessenberg_add_smul_one_iff {k : ℕ} (H : Matrix (Fin k) (Fin k) 𝕜) (μ : 𝕜) :
    (H + μ • (1 : Matrix (Fin k) (Fin k) 𝕜)).IsUpperHessenberg ↔ H.IsUpperHessenberg := by
  simp only [Matrix.isUpperHessenberg_fin_iff, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  exact forall₂_congr fun i j ↦ forall_congr' fun hij ↦ by
    simp [show i ≠ j from fun h ↦ by subst h; omega]
/-- Arnoldi shift invariance between `(A - μ • 1, H)` and `(A, H + μ • 1)`. -/
theorem isArnoldiDecomp_sub_smul_one_iff (A : Matrix I I 𝕜) (μ : 𝕜) {k : ℕ}
    (Q : Matrix I (Fin k) 𝕜) (H : Matrix (Fin k) (Fin k) 𝕜) (h_sub : 𝕜)
    (q_next : EuclideanSpace 𝕜 I) :
    (A - μ • (1 : Matrix I I 𝕜)).IsArnoldiDecomp Q H h_sub q_next ↔
      A.IsArnoldiDecomp Q (H + μ • (1 : Matrix (Fin k) (Fin k) 𝕜)) h_sub q_next := by
  simp only [Matrix.isArnoldiDecomp_iff, isUpperHessenberg_add_smul_one_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, sub_eq_iff_eq_add]
  constructor <;> intro h <;> rw [h] <;> abel
/-- Shift-and-invert Arnoldi Ritz residual identity: for `IsUnit (A - μ • 1).det`,
`((A - μ • 1)⁻¹).IsArnoldiDecomp Q H h_sub q_next`, `H *ᵥ y = θ • y`, and `θ ≠ 0`,
`(A - (μ + θ⁻¹) • 1) *ᵥ (Q *ᵥ y) = -θ⁻¹ • ((A - μ • 1) *ᵥ (R *ᵥ y))`. -/
theorem arnoldi_shift_invert_ritz_residual {A : Matrix I I 𝕜} {μ : 𝕜}
    (hdet : IsUnit (A - μ • (1 : Matrix I I 𝕜)).det) {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜} {q_next : EuclideanSpace 𝕜 I}
    (hArn : (A - μ • (1 : Matrix I I 𝕜))⁻¹.IsArnoldiDecomp Q H h_sub q_next)
    {y : Fin k → 𝕜} {θ : 𝕜} (hy : H *ᵥ y = θ • y) (hθ : θ ≠ 0) :
    (A - (μ + θ⁻¹) • (1 : Matrix I I 𝕜)) *ᵥ (Q *ᵥ y) =
      -θ⁻¹ • ((A - μ • (1 : Matrix I I 𝕜)) *ᵥ (arnoldiResidualMatrix k h_sub q_next *ᵥ y)) := by
  let M : Matrix I I 𝕜 := A - μ • (1 : Matrix I I 𝕜)
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨-, -, -, -, hAQ⟩
  have hAQ' : M⁻¹ * Q = Q * H + arnoldiResidualMatrix k h_sub q_next := hAQ
  have hvec : M⁻¹ *ᵥ (Q *ᵥ y) = θ • (Q *ᵥ y) + arnoldiResidualMatrix k h_sub q_next *ᵥ y := by
    rw [Matrix.mulVec_mulVec, hAQ', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_smul]
  have hmulM :
      Q *ᵥ y = θ • (M *ᵥ (Q *ᵥ y)) + M *ᵥ (arnoldiResidualMatrix k h_sub q_next *ᵥ y) := by
    have h := congrArg (M *ᵥ ·) hvec
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul] at h
  rw [show A - (μ + θ⁻¹) • (1 : Matrix I I 𝕜) = M - θ⁻¹ • 1 by dsimp [M]; rw [add_smul, sub_sub],
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsolve : M *ᵥ (Q *ᵥ y) =
      θ⁻¹ • (Q *ᵥ y) - θ⁻¹ • (M *ᵥ (arnoldiResidualMatrix k h_sub q_next *ᵥ y)) := by
    have hscale := congrArg (θ⁻¹ • ·) hmulM
    rw [smul_add, smul_smul, inv_mul_cancel₀ hθ, one_smul] at hscale
    exact eq_sub_of_add_eq hscale.symm
  rw [hsolve, sub_right_comm, sub_self, zero_sub, neg_smul]
/-- At invariant breakdown `h_sub = 0`, every nonzero Ritz vector `y` of `H` with `θ ≠ 0` gives a
nonzero exact eigenvector `Q *ᵥ y` of `A` with eigenvalue `μ + θ⁻¹`. -/
theorem arnoldi_shift_invert_ritz_eigenvector_of_eq_zero {A : Matrix I I 𝕜} {μ : 𝕜}
    (hdet : IsUnit (A - μ • (1 : Matrix I I 𝕜)).det) {k : ℕ} {Q : Matrix I (Fin k) 𝕜}
    {H : Matrix (Fin k) (Fin k) 𝕜} {h_sub : 𝕜} {q_next : EuclideanSpace 𝕜 I}
    (hArn : (A - μ • (1 : Matrix I I 𝕜))⁻¹.IsArnoldiDecomp Q H h_sub q_next)
    (hh : h_sub = 0) {y : Fin k → 𝕜} {θ : 𝕜} (hy_ne : y ≠ 0) (hy : H *ᵥ y = θ • y)
    (hθ : θ ≠ 0) : Q *ᵥ y ≠ 0 ∧ A *ᵥ (Q *ᵥ y) = (μ + θ⁻¹) • (Q *ᵥ y) := by
  have hQ : Qᴴ * Q = 1 := (Matrix.isArnoldiDecomp_iff.mp hArn).1
  refine ⟨fun hQy ↦ hy_ne ?_, ?_⟩
  · rw [← Matrix.one_mulVec y, ← hQ, ← Matrix.mulVec_mulVec, hQy, Matrix.mulVec_zero]
  · have hres := arnoldi_shift_invert_ritz_residual hdet hArn hy hθ
    rw [hh, arnoldiResidualMatrix_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, smul_zero] at hres
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hres
end RCLike
end ArnoldiShiftAndInvert

end Papers.arxiv_2403_05144
