module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v1), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import TauCeti.RingTheory.Polynomial.Vieta

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Stability Polynomials, Lower-Degree Pseudo-Extrema Factorization, and Order Constraints

Formalization of Sections 2 and 4 (`\label{sec:preliminaries}`, `\label{sec:motivation}`, and
`\label{sec:Formulation}`) of *Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic
Partial Differential Equations* (`arXiv:2402.12140v1`,
`manuscript.tex`),
reusing `Dahlquist.expTaylorPolynomial`, `Dahlquist.stabilityRegion`, and
`Dahlquist.isBounded_stabilityRegion_poly`.

## Main declarations

- `Papers.«arxiv-2402.12140».Polynomial`: `HasExpAccuracyOrder`,
  `HasComplexExpAccuracyOrder`,
  `hasComplexExpAccuracyOrder_map_ofReal_iff`, `hasComplexExpAccuracyOrder_expTaylorPolynomial`,
  `hasComplexExpAccuracyOrder_iff_eq_expTaylorPolynomial_of_le`, `aeval_smul_matrix_eq_sum_range`,
  `lowerDegreePoly`, `factorizedStabilityPoly`, `realPartPoly`, `realFactorizedStabilityPoly`,
  `mem_roots_lowerDegreePoly_iff`, `natDegree_lowerDegreePoly`,
  `natDegree_factorizedStabilityPoly`,
  `exists_factorizedStabilityPoly_of_coeff_one`, `exists_real_factorizedStabilityPoly_iff`,
  `coeff_lowerDegreePoly`, `coeff_factorizedStabilityPoly`,
  `hasExpAccuracyOrder_realFactorized_iff_esymm`, `hasExpAccuracyOrder_two_realFactorized_iff`,
  `hasExpAccuracyOrder_realFactorized_fin_iff`.
- `Papers.«arxiv-2402.12140».NumericalAnalysis`: `stabilityPolynomialFamily`,
  `expTaylorPolynomialReal`, `stabilityRegionPoly`, `stabilityBoundaryPoly`,
  `stabilityBoundaryComplex`, `isBounded_stabilityRegionPoly`, `linearODESolution`,
  `hasDerivAt_linearODESolution`, `aeval_smul_mulVec_eq_sum`,
  `norm_linearODESolution_sub_aeval_mulVec_le`, `hasExpAccuracyOrder_of_exp_sub_eval_le`,
  `IsTimestepFeasiblePoly`, `optTimestepPoly`, `IsAdmissiblePseudoExtrema`, `IsTimestepFeasiblePE`,
  `optTimestepPE`, `isTimestepFeasiblePoly_iff_isTimestepFeasiblePE`,
  `optTimestepPoly_eq_optTimestepPE`, `bddAbove_isTimestepFeasiblePoly`,
  `forall_im_nonneg_mem_stabilityRegionPoly_iff`, `witnessTwoTwo_optTimestep`,
  `witnessThreeThree_feasible`, `erratum_generalFormOrderConstraint_counterexample`.

## Source correspondence & errata

- `\label{eq:LinearConstantCoeffODEFuncIV}`–`\label{eq:ConsistencyRequirement}`,
  `\label{eq:PolynomialMonCoeffs}`, `\label{eq:OptProb}`, `\label{eq:OptProbPE}`,
  `\label{eq:DefinitionLowerDegree}`, `\label{eq:PseudoExtremaSubsetStabBnd}`, Sec. 4.1–4.2,
  `\label{eq:SecOrdConsConstr}`, `\label{eq:GeneralFormOrderConstraint}`.
- Erratum (Sec. 4.4, `\label{eq:GeneralFormOrderConstraint}`, lines 664–667): writes `1 = j_1`
  instead of `1 \le j_1` and `j_1 \neq \cdots \neq j_{k-1}` without `1 \le j_1 < \dots < j_{k-1}`,
  overcounting by `(k - 1)!` for `k ≥ 3` (`erratum_generalFormOrderConstraint_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open scoped Matrix

private lemma coeff_range_sum_C_mul_X_pow {R : Type*} [CommSemiring R] (N : ℕ) (f : ℕ → R)
    (j : ℕ) : (∑ k ∈ Finset.range (N + 1), Polynomial.C (f k) * Polynomial.X ^ k).coeff j =
      if j ≤ N then f j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ N
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hm
  · rw [ite_eq_right hj]; exact Finset.sum_eq_zero fun k hk ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); simp [show j ≠ k by omega]

namespace Polynomial

section AccuracyOrder

/-- Real polynomial `P` has exponential accuracy order `p` if `P.coeff j = 1 / j!` for `j ≤ p`. -/
def HasExpAccuracyOrder (P : Polynomial ℝ) (p : ℕ) : Prop :=
  ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℝ)
/-- Definitional equality for `HasExpAccuracyOrder`. -/
lemma hasExpAccuracyOrder_def (P : Polynomial ℝ) (p : ℕ) :
    HasExpAccuracyOrder P p = ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℝ) := rfl
/-- Characterization of `HasExpAccuracyOrder`. -/
@[simp, grind =] lemma hasExpAccuracyOrder_iff (P : Polynomial ℝ) (p : ℕ) :
    HasExpAccuracyOrder P p ↔ ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℝ) := Iff.rfl
/-- Downward monotonicity of `HasExpAccuracyOrder`. -/
theorem HasExpAccuracyOrder.mono {P : Polynomial ℝ} {p q : ℕ} (hq : q ≤ p)
    (h : HasExpAccuracyOrder P p) : HasExpAccuracyOrder P q := fun j hj ↦ h j (hj.trans hq)
/-- Exact coefficient identity for `HasExpAccuracyOrder`. -/
theorem HasExpAccuracyOrder.coeff_eq {P : Polynomial ℝ} {p j : ℕ} (h : HasExpAccuracyOrder P p)
    (hj : j ≤ p) : P.coeff j = 1 / (j.factorial : ℝ) := h j hj
/-- A polynomial satisfying `HasExpAccuracyOrder P p` is nonzero. -/
theorem HasExpAccuracyOrder.ne_zero {P : Polynomial ℝ} {p : ℕ} (h : HasExpAccuracyOrder P p) :
    P ≠ 0 := fun h0 ↦ by have hc := h 0 (Nat.zero_le p); simp [h0] at hc
/-- Any real polynomial of exponential accuracy order `p` has `natDegree ≥ p`. -/
theorem HasExpAccuracyOrder.le_natDegree {P : Polynomial ℝ} {p : ℕ}
    (h : HasExpAccuracyOrder P p) : p ≤ P.natDegree :=
  Polynomial.le_natDegree_of_ne_zero (by
    rw [h.coeff_eq le_rfl, one_div]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))

/-- Complex counterpart of `HasExpAccuracyOrder`: `P.coeff j = 1 / j!` for `j ≤ p`. -/
def HasComplexExpAccuracyOrder (P : Polynomial ℂ) (p : ℕ) : Prop :=
  ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℂ)
/-- Definitional equality for `HasComplexExpAccuracyOrder`. -/
lemma hasComplexExpAccuracyOrder_def (P : Polynomial ℂ) (p : ℕ) :
    HasComplexExpAccuracyOrder P p = ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℂ) := rfl
/-- Characterization of `HasComplexExpAccuracyOrder`. -/
@[simp, grind =] lemma hasComplexExpAccuracyOrder_iff (P : Polynomial ℂ) (p : ℕ) :
    HasComplexExpAccuracyOrder P p ↔ ∀ j ≤ p, P.coeff j = 1 / (j.factorial : ℂ) := Iff.rfl
/-- Exact coefficient identity for `HasComplexExpAccuracyOrder`. -/
theorem HasComplexExpAccuracyOrder.coeff_eq {P : Polynomial ℂ} {p j : ℕ}
    (h : HasComplexExpAccuracyOrder P p) (hj : j ≤ p) : P.coeff j = 1 / (j.factorial : ℂ) :=
  h j hj
/-- Complexification preserves exponential accuracy order. -/
@[grind =] theorem hasComplexExpAccuracyOrder_map_ofReal_iff (P : Polynomial ℝ) (p : ℕ) :
    (HasComplexExpAccuracyOrder (P.map Complex.ofRealHom)) p ↔ HasExpAccuracyOrder P p := by
  simp only [hasComplexExpAccuracyOrder_iff, hasExpAccuracyOrder_iff, Polynomial.coeff_map]
  exact ⟨fun h j hj ↦ Complex.ofReal_injective (by simpa using h j hj),
    fun h j hj ↦ by simp [h j hj]⟩
/-- `Dahlquist.expTaylorPolynomial p` has complex exponential accuracy order `p`. -/
theorem hasComplexExpAccuracyOrder_expTaylorPolynomial (p : ℕ) :
    (HasComplexExpAccuracyOrder (Dahlquist.expTaylorPolynomial p)) p := fun j hj ↦ by
  rw [Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hj, one_div]
/-- First `p + 1` coefficient match with `Dahlquist.expTaylorPolynomial p`. -/
theorem hasComplexExpAccuracyOrder_iff_coeff_expTaylorPolynomial (P : Polynomial ℂ) (p : ℕ) :
    HasComplexExpAccuracyOrder P p ↔
      ∀ j ≤ p, P.coeff j = (Dahlquist.expTaylorPolynomial p).coeff j := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [h.coeff_eq hj, Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hj, one_div]
  · rw [h j hj, Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hj, one_div]
/-- A complex polynomial of degree `≤ p` has accuracy order `p` iff it equals
`Dahlquist.expTaylorPolynomial p`. -/
theorem hasComplexExpAccuracyOrder_iff_eq_expTaylorPolynomial_of_le {P : Polynomial ℂ} {p : ℕ}
    (hdeg : P.natDegree ≤ p) :
    HasComplexExpAccuracyOrder P p ↔ P = Dahlquist.expTaylorPolynomial p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hasComplexExpAccuracyOrder_expTaylorPolynomial p⟩
  ext j; by_cases hj : j ≤ p
  · rw [h.coeff_eq hj, Dahlquist.coeff_expTaylorPolynomial, ite_eq_left hj, one_div]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_le hj)),
      Dahlquist.coeff_expTaylorPolynomial, ite_eq_right hj]
/-- Monomial matrix evaluation `Polynomial.aeval (Δt • A) P` for `P.natDegree ≤ S`. -/
theorem aeval_smul_matrix_eq_sum_range {n S : ℕ} {P : Polynomial ℝ} (hS : P.natDegree ≤ S)
    (Δt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Polynomial.aeval (Δt • A) P = ∑ j ∈ Finset.range (S + 1), P.coeff j • (Δt • A) ^ j :=
  Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hS) (Δt • A)

end AccuracyOrder

section LowerDegreeFactorization

/-- Lower-degree polynomial `∏_{w ∈ r} (1 - z / w)` (requires `∀ w ∈ r, w ≠ 0` for `r` to list
all roots, since `0⁻¹ = 0` in Lean). -/
noncomputable def lowerDegreePoly (r : Multiset ℂ) : Polynomial ℂ :=
  (r.map fun w ↦ 1 - Polynomial.C w⁻¹ * Polynomial.X).prod
/-- Definitional equality for `lowerDegreePoly`. -/
lemma lowerDegreePoly_def (r : Multiset ℂ) :
    lowerDegreePoly r = (r.map fun w ↦ 1 - Polynomial.C w⁻¹ * Polynomial.X).prod := rfl
/-- `lowerDegreePoly 0 = 1`. -/
@[simp, grind =] lemma lowerDegreePoly_zero : lowerDegreePoly 0 = 1 := by simp [lowerDegreePoly]
/-- Cons formula for `lowerDegreePoly`. -/
@[simp, grind =] lemma lowerDegreePoly_cons (w : ℂ) (r : Multiset ℂ) :
    lowerDegreePoly (w ::ₘ r) = (1 - Polynomial.C w⁻¹ * Polynomial.X) * lowerDegreePoly r := by
  simp [lowerDegreePoly]
/-- `(lowerDegreePoly r).eval 0 = 1`. -/
@[simp, grind =] lemma lowerDegreePoly_eval_zero (r : Multiset ℂ) :
    (lowerDegreePoly r).eval 0 = 1 := by
  rw [lowerDegreePoly_def, Polynomial.eval_multiset_prod]; simp
/-- `(lowerDegreePoly r).coeff 0 = 1`. -/
@[simp, grind =] lemma lowerDegreePoly_coeff_zero (r : Multiset ℂ) :
    (lowerDegreePoly r).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, lowerDegreePoly_eval_zero]
/-- `lowerDegreePoly r` is unconditionally nonzero since `(lowerDegreePoly r).eval 0 = 1`. -/
theorem lowerDegreePoly_ne_zero (r : Multiset ℂ) : lowerDegreePoly r ≠ 0 := fun h ↦ by
  have hz := lowerDegreePoly_eval_zero r; simp [h] at hz
/-- Evaluation formula `∏_{w ∈ r} (1 - z / w)` for `lowerDegreePoly`. -/
theorem eval_lowerDegreePoly (r : Multiset ℂ) (z : ℂ) :
    (lowerDegreePoly r).eval z = (r.map fun w ↦ 1 - w⁻¹ * z).prod := by
  rw [lowerDegreePoly_def, Polynomial.eval_multiset_prod, Multiset.map_map]; simp
/-- Under `∀ w ∈ r, w ≠ 0`, `lowerDegreePoly r` factors as a nonzero multiple of
`∏_{w ∈ r} (X - C w)`. -/
theorem lowerDegreePoly_eq_C_mul_prod_X_sub_C {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) :
    lowerDegreePoly r = Polynomial.C (r.map fun w ↦ -w⁻¹).prod *
      (r.map fun w ↦ Polynomial.X - Polynomial.C w).prod := by
  induction r using Multiset.induction with
  | empty => simp
  | cons w r ih =>
    have hw0 := hr w (Multiset.mem_cons_self w r)
    rw [lowerDegreePoly_cons, ih fun u hu ↦ hr u (Multiset.mem_cons_of_mem hu),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, map_mul]
    have hlin : 1 - Polynomial.C w⁻¹ * Polynomial.X =
        Polynomial.C (-w⁻¹) * (Polynomial.X - Polynomial.C w) := by
      rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hw0]; simp only [map_neg, map_one]; ring
    rw [hlin]; ring

private lemma prod_neg_inv_ne_zero {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) :
    (r.map fun w ↦ -w⁻¹).prod ≠ 0 :=
  Multiset.prod_ne_zero fun h ↦ by
    obtain ⟨w, hw, hneg⟩ := Multiset.mem_map.mp h
    exact hr w hw (inv_eq_zero.mp (neg_eq_zero.mp hneg))
/-- Under `∀ w ∈ r, w ≠ 0`, `(lowerDegreePoly r).roots = r`. -/
theorem roots_lowerDegreePoly {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) :
    (lowerDegreePoly r).roots = r := by
  have hmonic : (r.map fun w ↦ Polynomial.X - Polynomial.C w).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  rw [lowerDegreePoly_eq_C_mul_prod_X_sub_C hr, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr (prod_neg_inv_ne_zero hr)) hmonic.ne_zero),
    Polynomial.roots_C, zero_add, Polynomial.roots_multiset_prod_X_sub_C]
/-- Guarded root membership: under `∀ w ∈ r, w ≠ 0`, `z ∈ (lowerDegreePoly r).roots ↔ z ∈ r`. -/
theorem mem_roots_lowerDegreePoly_iff {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) (z : ℂ) :
    z ∈ (lowerDegreePoly r).roots ↔ z ∈ r := by rw [roots_lowerDegreePoly hr]
/-- Guarded vanishing criterion: under `∀ w ∈ r, w ≠ 0`,
`(lowerDegreePoly r).eval z = 0 ↔ z ∈ r`. -/
theorem eval_lowerDegreePoly_eq_zero_iff {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) (z : ℂ) :
    (lowerDegreePoly r).eval z = 0 ↔ z ∈ r := by
  rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots (lowerDegreePoly_ne_zero r),
    roots_lowerDegreePoly hr]
/-- Guarded degree: under `∀ w ∈ r, w ≠ 0`, `(lowerDegreePoly r).natDegree = r.card`. -/
theorem natDegree_lowerDegreePoly {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) :
    (lowerDegreePoly r).natDegree = r.card := by
  rw [lowerDegreePoly_eq_C_mul_prod_X_sub_C hr,
    Polynomial.natDegree_C_mul (prod_neg_inv_ne_zero hr),
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
/-- Junk-value witness showing why `w ≠ 0` is essential: `lowerDegreePoly {0} = 1`. -/
theorem lowerDegreePoly_singleton_zero :
    lowerDegreePoly ({0} : Multiset ℂ) = 1 ∧ (lowerDegreePoly ({0} : Multiset ℂ)).eval 0 = 1 ∧
      (lowerDegreePoly ({0} : Multiset ℂ)).natDegree = 0 := by simp [lowerDegreePoly]

/-- Factorized stability polynomial `1 + X * lowerDegreePoly r`. -/
noncomputable def factorizedStabilityPoly (r : Multiset ℂ) : Polynomial ℂ :=
  1 + Polynomial.X * lowerDegreePoly r
/-- Definitional equality for `factorizedStabilityPoly`. -/
lemma factorizedStabilityPoly_def (r : Multiset ℂ) :
    factorizedStabilityPoly r = 1 + Polynomial.X * lowerDegreePoly r := rfl
/-- `factorizedStabilityPoly 0 = 1 + X`. -/
@[simp, grind =] lemma factorizedStabilityPoly_zero :
    factorizedStabilityPoly 0 = 1 + Polynomial.X := by simp [factorizedStabilityPoly]
/-- `(factorizedStabilityPoly r).eval 0 = 1`. -/
@[simp, grind =] lemma factorizedStabilityPoly_eval_zero (r : Multiset ℂ) :
    (factorizedStabilityPoly r).eval 0 = 1 := by simp [factorizedStabilityPoly]
/-- `(factorizedStabilityPoly r).coeff 0 = 1`. -/
@[simp, grind =] lemma factorizedStabilityPoly_coeff_zero (r : Multiset ℂ) :
    (factorizedStabilityPoly r).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, factorizedStabilityPoly_eval_zero]
/-- `(factorizedStabilityPoly r).coeff 1 = 1`. -/
@[simp, grind =] lemma factorizedStabilityPoly_coeff_one (r : Multiset ℂ) :
    (factorizedStabilityPoly r).coeff 1 = 1 := by
  rw [factorizedStabilityPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right Nat.one_ne_zero, zero_add, Polynomial.coeff_X_mul, lowerDegreePoly_coeff_zero]
/-- `factorizedStabilityPoly r` is nonzero for every `r : Multiset ℂ`. -/
theorem factorizedStabilityPoly_ne_zero (r : Multiset ℂ) :
    factorizedStabilityPoly r ≠ 0 := fun h ↦ by
  have hc := factorizedStabilityPoly_coeff_zero r; simp [h] at hc
/-- Guarded degree: under `∀ w ∈ r, w ≠ 0`,
`(factorizedStabilityPoly r).natDegree = r.card + 1`. -/
theorem natDegree_factorizedStabilityPoly {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0) :
    (factorizedStabilityPoly r).natDegree = r.card + 1 := by
  have hdeg_mul : (Polynomial.X * lowerDegreePoly r).natDegree = r.card + 1 := by
    rw [Polynomial.natDegree_X_mul (lowerDegreePoly_ne_zero r), natDegree_lowerDegreePoly hr]
  rw [factorizedStabilityPoly_def, Polynomial.natDegree_add_eq_right_of_natDegree_lt
    (by rw [Polynomial.natDegree_one, hdeg_mul]; exact Nat.succ_pos _), hdeg_mul]
/-- Every nonzero pseudo-extremum `w ∈ r` satisfies `(factorizedStabilityPoly r).eval w = 1`. -/
theorem factorizedStabilityPoly_eval_eq_one_of_mem {r : Multiset ℂ} {w : ℂ} (hw : w ∈ r)
    (hw0 : w ≠ 0) : (factorizedStabilityPoly r).eval w = 1 := by
  have hr : (lowerDegreePoly r).eval w = 0 := by
    rw [eval_lowerDegreePoly, Multiset.prod_eq_zero]
    exact Multiset.mem_map.mpr ⟨w, hw, by simp [inv_mul_cancel₀ hw0]⟩
  rw [factorizedStabilityPoly_def]; simp [hr]

private lemma prod_neg_inv_eq_inv_prod_neg {s : Multiset ℂ} (hs : ∀ w ∈ s, w ≠ 0) :
    ((s.map fun w ↦ -w).prod)⁻¹ = (s.map fun w ↦ -w⁻¹).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons w s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv_rev, inv_neg]
    rw [ih fun u hu ↦ hs u (Multiset.mem_cons_of_mem hu), mul_comm]
/-- **Converse factorization theorem**: every complex polynomial `P` with `P.coeff 0 = 1` and
`P.coeff 1 = 1` factors as `factorizedStabilityPoly r` for `P.natDegree - 1` nonzero
pseudo-extrema `r`. -/
theorem exists_factorizedStabilityPoly_of_coeff_one {P : Polynomial ℂ}
    (h0 : P.coeff 0 = 1) (h1 : P.coeff 1 = 1) :
    ∃ r : Multiset ℂ,
      r.card = P.natDegree - 1 ∧ (∀ w ∈ r, w ≠ 0) ∧ P = factorizedStabilityPoly r := by
  let Q : Polynomial ℂ := P.divX
  have hP_eq : P = 1 + Polynomial.X * Q := by
    have h := P.X_mul_divX_add; rw [h0, map_one, add_comm] at h; exact h.symm
  have hQ_eval0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, zero_add, h1]
  have hQ_ne0 : Q ≠ 0 := fun hQ0 ↦ by simp [hQ0] at hQ_eval0
  have hQ_deg : Q.natDegree = P.natDegree - 1 := by
    have hdeg_eq : P.natDegree = (Polynomial.X * Q).natDegree := by
      conv_lhs => rw [hP_eq]
      exact Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_mul hQ_ne0]; exact Nat.succ_pos _)
    rw [hdeg_eq, Polynomial.natDegree_X_mul hQ_ne0]; omega
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hroots_nz : ∀ w ∈ Q.roots, w ≠ 0 := fun w hw hw0 ↦ by
    subst hw0; have := (Polynomial.mem_roots hQ_ne0).mp hw; simp [hQ_eval0] at this
  have hfact := hsplits.eq_prod_roots
  have heval0 : 1 = Q.leadingCoeff * (Q.roots.map fun w ↦ -w).prod := by
    simpa [hQ_eval0, Polynomial.eval_multiset_prod] using congrArg (Polynomial.eval 0) hfact
  have hQ_eq : Q = lowerDegreePoly Q.roots := by
    rw [lowerDegreePoly_eq_C_mul_prod_X_sub_C hroots_nz, ← prod_neg_inv_eq_inv_prod_neg hroots_nz,
      ← eq_inv_of_mul_eq_one_left heval0.symm]; exact hfact
  exact ⟨Q.roots, by rw [← hsplits.natDegree_eq_card_roots, hQ_deg], hroots_nz,
    by rw [factorizedStabilityPoly_def, ← hQ_eq, ← hP_eq]⟩
/-- Uniqueness of nonzero pseudo-extrema representing `factorizedStabilityPoly`. -/
theorem eq_of_factorizedStabilityPoly_eq {r₁ r₂ : Multiset ℂ} (hr₁ : ∀ w ∈ r₁, w ≠ 0)
    (hr₂ : ∀ w ∈ r₂, w ≠ 0) (h : factorizedStabilityPoly r₁ = factorizedStabilityPoly r₂) :
    r₁ = r₂ := by
  have hmul : Polynomial.X * lowerDegreePoly r₁ = Polynomial.X * lowerDegreePoly r₂ := by
    simpa [factorizedStabilityPoly_def] using congrArg (fun P : Polynomial ℂ ↦ P - 1) h
  rw [← roots_lowerDegreePoly hr₁, ← roots_lowerDegreePoly hr₂,
    mul_left_cancel₀ Polynomial.X_ne_zero hmul]

end LowerDegreeFactorization

section RealConjugateCharacterization
/-- Coefficient conjugation commutes with `lowerDegreePoly`. -/
theorem map_conj_lowerDegreePoly (r : Multiset ℂ) :
    (lowerDegreePoly r).map (starRingEnd ℂ) = lowerDegreePoly (r.map star) := by
  rw [lowerDegreePoly_def, lowerDegreePoly_def, Polynomial.map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun w _ ↦ by simp)
/-- Coefficient conjugation commutes with `factorizedStabilityPoly`. -/
theorem map_conj_factorizedStabilityPoly (r : Multiset ℂ) :
    (factorizedStabilityPoly r).map (starRingEnd ℂ) = factorizedStabilityPoly (r.map star) := by
  rw [factorizedStabilityPoly_def, factorizedStabilityPoly_def, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X, map_conj_lowerDegreePoly]

/-- Entrywise real part of `P : Polynomial ℂ`. -/
noncomputable def realPartPoly (P : Polynomial ℂ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j).re * Polynomial.X ^ j
/-- Definitional equality for `realPartPoly`. -/
lemma realPartPoly_def (P : Polynomial ℂ) : realPartPoly P =
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff j).re * Polynomial.X ^ j := rfl
/-- Coefficient of `realPartPoly P`. -/
@[simp, grind =] lemma coeff_realPartPoly (P : Polynomial ℂ) (j : ℕ) :
    (realPartPoly P).coeff j = (P.coeff j).re := by
  rw [realPartPoly_def, coeff_range_sum_C_mul_X_pow]; split_ifs with hj
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hj), Complex.zero_re]
/-- If `P.map (starRingEnd ℂ) = P`, then `(realPartPoly P).map Complex.ofRealHom = P`. -/
theorem map_ofReal_realPartPoly_of_map_conj {P : Polynomial ℂ} (hP : P.map (starRingEnd ℂ) = P) :
    (realPartPoly P).map Complex.ofRealHom = P := by
  ext j; rw [Polynomial.coeff_map, coeff_realPartPoly]
  have hj : (starRingEnd ℂ) (P.coeff j) = P.coeff j := by
    simpa [Polynomial.coeff_map] using congrArg (fun Q : Polynomial ℂ ↦ Q.coeff j) hP
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hj])

/-- Explicit real stability polynomial obtained from `factorizedStabilityPoly r`. -/
noncomputable def realFactorizedStabilityPoly (r : Multiset ℂ) : Polynomial ℝ :=
  realPartPoly (factorizedStabilityPoly r)
/-- Definitional equality for `realFactorizedStabilityPoly`. -/
lemma realFactorizedStabilityPoly_def (r : Multiset ℂ) :
    realFactorizedStabilityPoly r = realPartPoly (factorizedStabilityPoly r) := rfl
/-- Coefficient of `realFactorizedStabilityPoly r`. -/
@[simp, grind =] lemma coeff_realFactorizedStabilityPoly (r : Multiset ℂ) (j : ℕ) :
    (realFactorizedStabilityPoly r).coeff j = ((factorizedStabilityPoly r).coeff j).re := by
  rw [realFactorizedStabilityPoly_def, coeff_realPartPoly]
/-- When `r.map star = r`, `(realFactorizedStabilityPoly r).map Complex.ofRealHom` equals
`factorizedStabilityPoly r`. -/
theorem map_ofReal_realFactorizedStabilityPoly {r : Multiset ℂ} (hr : r.map star = r) :
    (realFactorizedStabilityPoly r).map Complex.ofRealHom = factorizedStabilityPoly r :=
  map_ofReal_realPartPoly_of_map_conj (by rw [map_conj_factorizedStabilityPoly, hr])

private lemma lowerDegreePoly_filter_ne_zero (s : Multiset ℂ) :
    lowerDegreePoly (s.filter (· ≠ 0)) = lowerDegreePoly s := by
  classical
  induction s using Multiset.induction with
  | empty => simp
  | cons w s ih => by_cases hw : w = 0 <;> simp [hw, ih]
/-- `factorizedStabilityPoly r` has real coefficients iff `r.map star = r`. -/
theorem exists_real_factorizedStabilityPoly_iff (r : Multiset ℂ) :
    (∃ Q : Polynomial ℝ, factorizedStabilityPoly r = Q.map Complex.ofRealHom) ↔
      r.map star = r := by
  classical
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hr ↦ ⟨realFactorizedStabilityPoly r,
    (map_ofReal_realFactorizedStabilityPoly hr).symm⟩⟩
  have hconj : factorizedStabilityPoly (r.map star) = factorizedStabilityPoly r := by
    rw [← map_conj_factorizedStabilityPoly, hQ, Polynomial.map_map,
      show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom from by ext x; simp]
  let r₀ : Multiset ℂ := r.filter (· ≠ 0)
  have h1 : (r.map star).filter (· ≠ 0) = r₀.map star := by
    rw [Multiset.filter_map]; exact congrArg (Multiset.map star)
      (Multiset.filter_congr fun w _ ↦ by simp)
  have hfact_eq : factorizedStabilityPoly (r₀.map star) = factorizedStabilityPoly r₀ := by
    rw [← h1]
    change 1 + Polynomial.X * lowerDegreePoly ((r.map star).filter (· ≠ 0)) =
      1 + Polynomial.X * lowerDegreePoly (r.filter (· ≠ 0))
    rw [lowerDegreePoly_filter_ne_zero, lowerDegreePoly_filter_ne_zero]; exact hconj
  have hr₀_eq : r₀.map star = r₀ := eq_of_factorizedStabilityPoly_eq
    (fun w hw ↦ by obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hw; simpa using
      (Multiset.mem_filter.mp hu).2)
    (fun w hw ↦ (Multiset.mem_filter.mp hw).2) hfact_eq
  have hzero_conj : (r.filter (· = 0)).map star = r.filter (· = 0) := by
    have h : (r.filter (· = 0)).map star = (r.filter (· = 0)).map id :=
      Multiset.map_congr rfl fun w hw ↦ by simp [(Multiset.mem_filter.mp hw).2]
    simpa using h
  have hsplit : r = r.filter (· = 0) + r₀ := (Multiset.filter_add_not (· = 0) r).symm
  conv_lhs => rw [hsplit, Multiset.map_add, hzero_conj, hr₀_eq]
  exact hsplit.symm
/-- Degree of `realFactorizedStabilityPoly r` for nonzero conjugate-closed pseudo-extrema. -/
theorem natDegree_realFactorizedStabilityPoly {r : Multiset ℂ} (hr : ∀ w ∈ r, w ≠ 0)
    (hconj : r.map star = r) : (realFactorizedStabilityPoly r).natDegree = r.card + 1 := by
  rw [← Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
    map_ofReal_realFactorizedStabilityPoly hconj, natDegree_factorizedStabilityPoly hr]

end RealConjugateCharacterization

section VietaConstraints

private lemma esymm_cons {R : Type*} [CommSemiring R] (w : R) (s : Multiset R) (n : ℕ) :
    (w ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + w * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, ← Multiset.sum_map_mul_left]
/-- Vieta's formula for `lowerDegreePoly r`: `(lowerDegreePoly r).coeff m = (-1)^m * e_m(r⁻¹)`. -/
theorem coeff_lowerDegreePoly (r : Multiset ℂ) (m : ℕ) :
    (lowerDegreePoly r).coeff m = (-1) ^ m * (r.map Inv.inv).esymm m := by
  induction r using Multiset.induction generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      have hcard : (Multiset.map Inv.inv (0 : Multiset ℂ)).card < k + 1 := by simp
      rw [Multiset.esymm_of_card_lt hcard]; simp [Polynomial.coeff_one]
  | cons w r ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [lowerDegreePoly_cons, sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih (n + 1), ih n, Multiset.map_cons,
        esymm_cons, show ((-1 : ℂ) ^ n) = -((-1 : ℂ) ^ (n + 1)) from by rw [pow_succ]; ring]
      ring
/-- Degree `k ≥ 1` coefficient of `factorizedStabilityPoly r` in terms of `esymm`. -/
theorem coeff_factorizedStabilityPoly (r : Multiset ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (factorizedStabilityPoly r).coeff k = (-1) ^ (k - 1) * (r.map Inv.inv).esymm (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [factorizedStabilityPoly_def, Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right (Nat.succ_ne_zero m), zero_add, Polynomial.coeff_X_mul, Nat.succ_sub_one]
  exact coeff_lowerDegreePoly r m
/-- Higher-order exponential accuracy characterization (`eq:GeneralFormOrderConstraint`) for
`realFactorizedStabilityPoly r`. -/
theorem hasExpAccuracyOrder_realFactorized_iff_esymm {r : Multiset ℂ} (hconj : r.map star = r)
    (p : ℕ) :
    (HasExpAccuracyOrder (realFactorizedStabilityPoly r)) p ↔
      ∀ k ∈ Finset.Icc 2 p,
        (-1 : ℂ) ^ (k - 1) * (r.map Inv.inv).esymm (k - 1) = 1 / (k.factorial : ℂ) := by
  rw [← hasComplexExpAccuracyOrder_map_ofReal_iff, map_ofReal_realFactorizedStabilityPoly hconj,
    hasComplexExpAccuracyOrder_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [← coeff_factorizedStabilityPoly r (by have := (Finset.mem_Icc.mp hk).1; omega)]
    exact h k (Finset.mem_Icc.mp hk).2
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp
    · rw [coeff_factorizedStabilityPoly r (by omega)]; exact h k (Finset.mem_Icc.mpr ⟨hk2, hk⟩)
/-- Second-order consistency constraint (`eq:SecOrdConsConstr`): `-∑ w ∈ r, w⁻¹ = 1 / 2`. -/
theorem hasExpAccuracyOrder_two_realFactorized_iff {r : Multiset ℂ} (hconj : r.map star = r) :
    (HasExpAccuracyOrder (realFactorizedStabilityPoly r)) 2 ↔ -(r.map Inv.inv).sum = 1 / 2 := by
  rw [hasExpAccuracyOrder_realFactorized_iff_esymm hconj 2,
    show Finset.Icc 2 2 = ({2} : Finset ℕ) by decide]
  simp [Multiset.esymm, Multiset.powersetCard_one]
/-- Repaired higher-order consistency constraint (`eq:GeneralFormOrderConstraint`) for indexed
vectors `r : Fin n → ℂ` using `Finset.powersetCard (k - 1) Finset.univ`. -/
theorem hasExpAccuracyOrder_realFactorized_fin_iff {n : ℕ} {r : Fin n → ℂ}
    (hconj : (Finset.univ.val.map r).map star = Finset.univ.val.map r) (p : ℕ) :
    HasExpAccuracyOrder (realFactorizedStabilityPoly (Finset.univ.val.map r)) p ↔
      ∀ k ∈ Finset.Icc 2 p,
        (-1 : ℂ) ^ (k - 1) * ∑ s ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin n)),
          ∏ j ∈ s, (r j)⁻¹ = 1 / (k.factorial : ℂ) := by
  rw [hasExpAccuracyOrder_realFactorized_iff_esymm hconj p]
  exact forall₂_congr fun k _ ↦ by rw [Multiset.map_map, Function.comp_def, Finset.esymm_map_val]

end VietaConstraints

end Polynomial

namespace NumericalAnalysis

open Papers.arxiv_2402_12140.Polynomial

section StabilityRegions

/-- Family `\mathcal{P}_{S,p}` of real stability polynomials of degree `S` and accuracy `p`. -/
def stabilityPolynomialFamily (S p : ℕ) : Set (Polynomial ℝ) :=
  {P | P.natDegree = S ∧ HasExpAccuracyOrder P p}
/-- Definitional equality for `stabilityPolynomialFamily`. -/
lemma stabilityPolynomialFamily_def (S p : ℕ) :
    stabilityPolynomialFamily S p = {P | P.natDegree = S ∧ HasExpAccuracyOrder P p} := rfl
/-- Membership characterization for `stabilityPolynomialFamily`. -/
@[simp, grind =] lemma mem_stabilityPolynomialFamily_iff {S p : ℕ} {P : Polynomial ℝ} :
    P ∈ stabilityPolynomialFamily S p ↔ P.natDegree = S ∧ HasExpAccuracyOrder P p := Iff.rfl
/-- Every polynomial in `stabilityPolynomialFamily S p` satisfies `p ≤ S`. -/
theorem le_of_mem_stabilityPolynomialFamily {S p : ℕ} {P : Polynomial ℝ}
    (hP : P ∈ stabilityPolynomialFamily S p) : p ≤ S := hP.1 ▸ hP.2.le_natDegree

/-- Truncated real exponential Taylor polynomial `∑_{j=0}^S z^j / j!` of degree `S`. -/
noncomputable def expTaylorPolynomialReal (S : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (S + 1), Polynomial.C (((j.factorial : ℝ))⁻¹) * Polynomial.X ^ j
/-- Definitional equality for `expTaylorPolynomialReal`. -/
lemma expTaylorPolynomialReal_def (S : ℕ) : expTaylorPolynomialReal S =
    ∑ j ∈ Finset.range (S + 1), Polynomial.C (((j.factorial : ℝ))⁻¹) * Polynomial.X ^ j := rfl
/-- Coefficient formula for `expTaylorPolynomialReal S`. -/
theorem coeff_expTaylorPolynomialReal (S j : ℕ) :
    (expTaylorPolynomialReal S).coeff j = if j ≤ S then ((j.factorial : ℝ))⁻¹ else 0 := by
  rw [expTaylorPolynomialReal_def, coeff_range_sum_C_mul_X_pow]
/-- Complexifying `expTaylorPolynomialReal S` recovers `Dahlquist.expTaylorPolynomial S`. -/
theorem map_ofReal_expTaylorPolynomialReal (S : ℕ) :
    (expTaylorPolynomialReal S).map Complex.ofRealHom = Dahlquist.expTaylorPolynomial S := by
  ext j
  rw [Polynomial.coeff_map, coeff_expTaylorPolynomialReal, Dahlquist.coeff_expTaylorPolynomial]
  split_ifs <;> simp
/-- For `p ≤ S`, `expTaylorPolynomialReal S ∈ stabilityPolynomialFamily S p`. -/
theorem mem_stabilityPolynomialFamily_expTaylor {S p : ℕ} (hpS : p ≤ S) :
    expTaylorPolynomialReal S ∈ stabilityPolynomialFamily S p := by
  have hdeg : (expTaylorPolynomialReal S).natDegree = S := by
    rw [← Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
      map_ofReal_expTaylorPolynomialReal, Dahlquist.natDegree_expTaylorPolynomial]
  exact ⟨hdeg, fun j hj ↦ by
    rw [coeff_expTaylorPolynomialReal, ite_eq_left (hj.trans hpS), one_div]⟩

/-- Stability region of `P : Polynomial ℝ`, via `Dahlquist.stabilityRegion`. -/
noncomputable def stabilityRegionPoly (P : Polynomial ℝ) : Set ℂ :=
  Dahlquist.stabilityRegion (P.map Complex.ofRealHom).eval
/-- Definitional equality for `stabilityRegionPoly`. -/
lemma stabilityRegionPoly_def (P : Polynomial ℝ) :
    stabilityRegionPoly P = Dahlquist.stabilityRegion (P.map Complex.ofRealHom).eval := rfl
/-- Membership characterization for `stabilityRegionPoly`. -/
@[simp, grind =] lemma mem_stabilityRegionPoly_iff {P : Polynomial ℝ} {z : ℂ} :
    z ∈ stabilityRegionPoly P ↔ ‖(P.map Complex.ofRealHom).eval z‖ ≤ 1 := by
  rw [stabilityRegionPoly_def, Dahlquist.mem_stabilityRegion_iff]

/-- Boundary `{z : ℂ | ‖(P.map Complex.ofRealHom).eval z‖ = 1}` of `stabilityRegionPoly P`. -/
noncomputable def stabilityBoundaryPoly (P : Polynomial ℝ) : Set ℂ :=
  {z : ℂ | ‖(P.map Complex.ofRealHom).eval z‖ = 1}
/-- Definitional equality for `stabilityBoundaryPoly`. -/
lemma stabilityBoundaryPoly_def (P : Polynomial ℝ) :
    stabilityBoundaryPoly P = {z : ℂ | ‖(P.map Complex.ofRealHom).eval z‖ = 1} := rfl
/-- Membership characterization for `stabilityBoundaryPoly`. -/
@[simp, grind =] lemma mem_stabilityBoundaryPoly_iff {P : Polynomial ℝ} {z : ℂ} :
    z ∈ stabilityBoundaryPoly P ↔ ‖(P.map Complex.ofRealHom).eval z‖ = 1 := Iff.rfl

/-- Boundary `{z : ℂ | ‖P.eval z‖ = 1}` of the stability region of `P : Polynomial ℂ`. -/
def stabilityBoundaryComplex (P : Polynomial ℂ) : Set ℂ := {z : ℂ | ‖P.eval z‖ = 1}
/-- Definitional equality for `stabilityBoundaryComplex`. -/
lemma stabilityBoundaryComplex_def (P : Polynomial ℂ) :
    stabilityBoundaryComplex P = {z : ℂ | ‖P.eval z‖ = 1} := rfl
/-- Membership characterization for `stabilityBoundaryComplex`. -/
@[simp, grind =] lemma mem_stabilityBoundaryComplex_iff {P : Polynomial ℂ} {z : ℂ} :
    z ∈ stabilityBoundaryComplex P ↔ ‖P.eval z‖ = 1 := Iff.rfl
/-- Inclusion `stabilityBoundaryPoly P ⊆ stabilityRegionPoly P`. -/
theorem stabilityBoundaryPoly_subset_stabilityRegionPoly (P : Polynomial ℝ) :
    stabilityBoundaryPoly P ⊆ stabilityRegionPoly P := fun _ hz ↦ le_of_eq hz
/-- Every nonconstant real polynomial has a bounded stability region. -/
theorem isBounded_stabilityRegionPoly {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    Bornology.IsBounded (stabilityRegionPoly P) := by
  have hdegC : 1 ≤ (P.map Complex.ofRealHom).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
  rw [stabilityRegionPoly_def]; exact Dahlquist.isBounded_stabilityRegion_poly hdegC
/-- Every nonconstant real polynomial has a bounded stability boundary. -/
theorem isBounded_stabilityBoundaryPoly {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    Bornology.IsBounded (stabilityBoundaryPoly P) :=
  (isBounded_stabilityRegionPoly hdeg).subset (stabilityBoundaryPoly_subset_stabilityRegionPoly P)
/-- Every nonzero pseudo-extremum `w ∈ r` lies on
`stabilityBoundaryComplex (factorizedStabilityPoly r)`. -/
theorem pseudoExtremum_mem_stabilityBoundary {r : Multiset ℂ} {w : ℂ} (hw : w ∈ r)
    (hw0 : w ≠ 0) : w ∈ stabilityBoundaryComplex (Polynomial.factorizedStabilityPoly r) := by
  rw [mem_stabilityBoundaryComplex_iff,
    Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem hw hw0, norm_one]
/-- When `r.map star = r`, every nonzero `w ∈ r` lies on
`stabilityBoundaryPoly (realFactorizedStabilityPoly r)`. -/
theorem pseudoExtremum_mem_stabilityBoundaryPoly {r : Multiset ℂ} {w : ℂ}
    (hconj : r.map star = r) (hw : w ∈ r) (hw0 : w ≠ 0) :
    w ∈ stabilityBoundaryPoly (Polynomial.realFactorizedStabilityPoly r) := by
  rw [mem_stabilityBoundaryPoly_iff, Polynomial.map_ofReal_realFactorizedStabilityPoly hconj,
    Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem hw hw0, norm_one]

end StabilityRegions

section LinearODEAmplification

/-- Exact solution `t ↦ NormedSpace.exp (t • A) *ᵥ u₀` of `u(0) = u₀`, `u'(t) = A *ᵥ u(t)`. -/
noncomputable def linearODESolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ)
    (t : ℝ) : Fin n → ℝ := NormedSpace.exp (t • A) *ᵥ u₀
/-- Definitional equality for `linearODESolution`. -/
lemma linearODESolution_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ) (t : ℝ) :
    linearODESolution A u₀ t = NormedSpace.exp (t • A) *ᵥ u₀ := rfl
/-- Initial value `linearODESolution A u₀ 0 = u₀`. -/
@[simp, grind =] lemma linearODESolution_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : Fin n → ℝ) : linearODESolution A u₀ 0 = u₀ := by simp [linearODESolution]
/-- Semigroup property `u(t + Δt) = exp (Δt • A) *ᵥ u(t)` for `linearODESolution`. -/
theorem linearODESolution_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ)
    (t Δt : ℝ) :
    linearODESolution A u₀ (t + Δt) = NormedSpace.exp (Δt • A) *ᵥ linearODESolution A u₀ t := by
  rw [linearODESolution_def, linearODESolution_def, add_comm t Δt, add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left Δt).smul_right t),
    Matrix.mulVec_mulVec]
/-- Differentiation theorem: `linearODESolution A u₀` solves `u'(t) = A *ᵥ u(t)`. -/
theorem hasDerivAt_linearODESolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ)
    (t : ℝ) : HasDerivAt (linearODESolution A u₀) (A *ᵥ linearODESolution A u₀ t) t := by
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.mk
    { toFun := fun M ↦ M *ᵥ u₀, map_add' := fun M N ↦ Matrix.add_mulVec M N u₀,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M u₀ }
    (LinearMap.continuous_of_finiteDimensional _)
  rw [linearODESolution_def, Matrix.mulVec_mulVec, ← (((Commute.refl A).smul_left t).exp_left)]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)
/-- Uniqueness for `v(0) = u₀`, `v'(t) = A *ᵥ v(t)`. -/
theorem eq_linearODESolution_of_hasDerivAt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u₀ : Fin n → ℝ} {v : ℝ → (Fin n → ℝ)} (hv0 : v 0 = u₀)
    (hderiv : ∀ t : ℝ, HasDerivAt v (A *ᵥ v t) t) (t : ℝ) : v t = linearODESolution A u₀ t := by
  open scoped Matrix.Norms.Operator in
  let B : (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.mk
      { toFun := fun M ↦ ContinuousLinearMap.mk (Matrix.mulVecLin M)
          (LinearMap.continuous_of_finiteDimensional _)
        map_add' := fun M N ↦ by ext x i; simp, map_smul' := fun c M ↦ by ext x i; simp }
      (LinearMap.continuous_of_finiteDimensional _)
  let w : ℝ → (Fin n → ℝ) := fun s ↦ NormedSpace.exp (s • (-A)) *ᵥ v s
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := fun s ↦ by
    have hzero : (B (NormedSpace.exp (s • (-A)) * (-A))) (v s) +
        (B (NormedSpace.exp (s • (-A)))) (A *ᵥ v s) = 0 := by
      change (NormedSpace.exp (s • (-A)) * (-A)) *ᵥ v s +
        NormedSpace.exp (s • (-A)) *ᵥ (A *ᵥ v s) = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.mul_add, neg_add_cancel,
        mul_zero, Matrix.zero_mulVec]
    exact ((B.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s)).clm_apply (hderiv s)).congr_deriv hzero
  have hwt : NormedSpace.exp (t • (-A)) *ᵥ v t = u₀ :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0).trans (by simp [w, hv0])
  calc v t = (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A))) *ᵥ v t := by
          rw [Matrix.exp_mul_exp_neg, Matrix.one_mulVec]
    _ = linearODESolution A u₀ t := by
          rw [← smul_neg, ← Matrix.mulVec_mulVec, hwt, linearODESolution_def]
/-- Matrix polynomial evaluation applied to `u₀` expands up to `S ≥ P.natDegree`. -/
theorem aeval_smul_mulVec_eq_sum {n S : ℕ} {P : Polynomial ℝ} (hS : P.natDegree ≤ S)
    (Δt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ) :
    Polynomial.aeval (Δt • A) P *ᵥ u₀ =
      ∑ j ∈ Finset.range (S + 1), P.coeff j • ((Δt • A) ^ j *ᵥ u₀) := by
  rw [Polynomial.aeval_smul_matrix_eq_sum_range hS]; simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
/-- Exact residual decomposition of `exp (Δt • A) - Polynomial.aeval (Δt • A) P` under
`HasExpAccuracyOrder P p`. -/
theorem exp_smul_sub_aeval_eq_of_hasExpAccuracyOrder {n : ℕ} {P : Polynomial ℝ} {p : ℕ}
    (hp : HasExpAccuracyOrder P p) (Δt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (Δt • A) - Polynomial.aeval (Δt • A) P =
      (∑' k : ℕ, (((p + 1 + k).factorial : ℝ)⁻¹) • (Δt • A) ^ (p + 1 + k)) -
        ∑ j ∈ Finset.Icc (p + 1) P.natDegree, P.coeff j • (Δt • A) ^ j := by
  open scoped Matrix.Norms.Operator in
  have hexp : NormedSpace.exp (Δt • A) =
      (∑ j ∈ Finset.range (p + 1), ((j.factorial : ℝ)⁻¹) • (Δt • A) ^ j) +
        ∑' k : ℕ, (((p + 1 + k).factorial : ℝ)⁻¹) • (Δt • A) ^ (p + 1 + k) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable' (𝕂 := ℝ) (Δt • A)).sum_add_tsum_nat_add
      (p + 1)).symm.trans (congrArg₂ (· + ·) rfl (tsum_congr fun k ↦ by rw [Nat.add_comm k]))
  have haeval : Polynomial.aeval (Δt • A) P =
      (∑ j ∈ Finset.range (p + 1), ((j.factorial : ℝ)⁻¹) • (Δt • A) ^ j) +
        ∑ j ∈ Finset.Icc (p + 1) P.natDegree, P.coeff j • (Δt • A) ^ j := by
    rw [Polynomial.aeval_smul_matrix_eq_sum_range le_rfl]
    have hsplit : Finset.range (P.natDegree + 1) =
        Finset.range (p + 1) ∪ Finset.Icc (p + 1) P.natDegree := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      have := hp.le_natDegree; omega
    have hdisj : Disjoint (Finset.range (p + 1)) (Finset.Icc (p + 1) P.natDegree) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ by
      rw [hp.coeff_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), one_div]) rfl
  rw [hexp, haeval]; abel
/-- Local consistency bound: if `HasExpAccuracyOrder P p`, then
`‖u(Δt) - P(Δt A) u₀‖ ≤ C * |Δt| ^ (p + 1) * ‖u₀‖` uniformly on `|Δt| ≤ h₀`. -/
theorem norm_linearODESolution_sub_aeval_mulVec_le {n : ℕ} {P : Polynomial ℝ} {p : ℕ}
    (hp : HasExpAccuracyOrder P p) (A : Matrix (Fin n) (Fin n) ℝ) (u₀ : Fin n → ℝ) {h₀ : ℝ}
    (hh₀ : 0 ≤ h₀) : ∃ C ≥ 0, ∀ Δt : ℝ, |Δt| ≤ h₀ →
      ‖linearODESolution A u₀ Δt - Polynomial.aeval (Δt • A) P *ᵥ u₀‖ ≤
        C * |Δt| ^ (p + 1) * ‖u₀‖ := by
  open scoped Matrix.Norms.Operator in
  let C : ℝ := ‖A‖ ^ (p + 1) * Real.exp (h₀ * ‖A‖) +
    ∑ j ∈ Finset.Icc (p + 1) P.natDegree, |P.coeff j| * h₀ ^ (j - (p + 1)) * ‖A‖ ^ j
  refine ⟨C, by positivity, fun Δt hΔt ↦ ?_⟩
  have htail_summ : Summable fun k : ℕ ↦
      ‖(((p + 1 + k).factorial : ℝ)⁻¹) • (Δt • A) ^ (p + 1 + k)‖ :=
    ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (Δt • A)).comp_injective
      (add_left_injective (p + 1))).congr fun k ↦ by simp [Nat.add_comm]
  have htail_le : ‖∑' k : ℕ, (((p + 1 + k).factorial : ℝ)⁻¹) • (Δt • A) ^ (p + 1 + k)‖ ≤
      |Δt| ^ (p + 1) * ‖A‖ ^ (p + 1) * Real.exp (h₀ * ‖A‖) := by
    refine (norm_tsum_le_tsum_norm htail_summ).trans ((htail_summ.tsum_le_tsum (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (h₀ * ‖A‖)).mul_left
        (|Δt| ^ (p + 1) * ‖A‖ ^ (p + 1)))).trans_eq ?_)
    · have hinv : (((p + 1 + k).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
      have hpow : ‖(Δt • A) ^ (p + 1 + k)‖ ≤ (|Δt| * ‖A‖) ^ (p + 1 + k) :=
        (norm_pow_le' (Δt • A) (by omega)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      calc ‖(((p + 1 + k).factorial : ℝ)⁻¹) • (Δt • A) ^ (p + 1 + k)‖
            = (((p + 1 + k).factorial : ℝ)⁻¹) * ‖(Δt • A) ^ (p + 1 + k)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ (k.factorial : ℝ)⁻¹ * (|Δt| * ‖A‖) ^ (p + 1 + k) :=
            mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
        _ = |Δt| ^ (p + 1) * ‖A‖ ^ (p + 1) * ((|Δt| * ‖A‖) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow, pow_add, pow_add]; ring
        _ ≤ |Δt| ^ (p + 1) * ‖A‖ ^ (p + 1) * ((h₀ * ‖A‖) ^ k / (k.factorial : ℝ)) := by gcongr
    · rw [tsum_mul_left, Real.exp_eq_exp_ℝ, congr_fun (NormedSpace.exp_eq_tsum ℝ) (h₀ * ‖A‖)]
      simp [div_eq_inv_mul]
  have hpoly_le : ‖∑ j ∈ Finset.Icc (p + 1) P.natDegree, P.coeff j • (Δt • A) ^ j‖ ≤
      |Δt| ^ (p + 1) *
        ∑ j ∈ Finset.Icc (p + 1) P.natDegree, |P.coeff j| * h₀ ^ (j - (p + 1)) * ‖A‖ ^ j := by
    rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    have hpow : ‖(Δt • A) ^ j‖ ≤ (|Δt| * ‖A‖) ^ j :=
      (norm_pow_le' (Δt • A) (by omega)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    have hsplit : |Δt| ^ j = |Δt| ^ (p + 1) * |Δt| ^ (j - (p + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hj_mem.1]
    calc ‖P.coeff j • (Δt • A) ^ j‖ = |P.coeff j| * ‖(Δt • A) ^ j‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |P.coeff j| * (|Δt| * ‖A‖) ^ j := by gcongr
      _ = |Δt| ^ (p + 1) * (|P.coeff j| * |Δt| ^ (j - (p + 1)) * ‖A‖ ^ j) := by
          rw [mul_pow, hsplit]; ring
      _ ≤ |Δt| ^ (p + 1) * (|P.coeff j| * h₀ ^ (j - (p + 1)) * ‖A‖ ^ j) := by gcongr
  have hmat_diff :
      ‖NormedSpace.exp (Δt • A) - Polynomial.aeval (Δt • A) P‖ ≤ C * |Δt| ^ (p + 1) := by
    rw [exp_smul_sub_aeval_eq_of_hasExpAccuracyOrder hp Δt A]
    exact (norm_sub_le _ _).trans ((add_le_add htail_le hpoly_le).trans_eq (by dsimp [C]; ring))
  calc ‖linearODESolution A u₀ Δt - Polynomial.aeval (Δt • A) P *ᵥ u₀‖
        = ‖(NormedSpace.exp (Δt • A) - Polynomial.aeval (Δt • A) P) *ᵥ u₀‖ := by
          rw [linearODESolution_def, Matrix.sub_mulVec]
    _ ≤ ‖NormedSpace.exp (Δt • A) - Polynomial.aeval (Δt • A) P‖ * ‖u₀‖ :=
          Matrix.linfty_opNorm_mulVec _ _
    _ ≤ C * |Δt| ^ (p + 1) * ‖u₀‖ := by gcongr
/-- Converse necessity of `eq:ConsistencyRequirement`:
`|exp Δt - P.eval Δt| ≤ C * |Δt| ^ (p + 1)` near `0` implies `HasExpAccuracyOrder P p`. -/
theorem hasExpAccuracyOrder_of_exp_sub_eval_le {P : Polynomial ℝ} {p : ℕ} {C h₀ : ℝ}
    (hh₀ : 0 < h₀)
    (hbound : ∀ Δt : ℝ, |Δt| ≤ h₀ → |Real.exp Δt - P.eval Δt| ≤ C * |Δt| ^ (p + 1)) :
    HasExpAccuracyOrder P p := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hprev : ∀ i < j, P.coeff i = 1 / (i.factorial : ℝ) := fun i hi ↦ ih i hi (hi.le.trans hj)
    let N : ℕ := max (P.natDegree + 1) (j + 1)
    let diff : ℝ → ℝ := fun t ↦
      ((Real.exp t - ∑ i ∈ Finset.range (j + 1), t ^ i / (i.factorial : ℝ)) -
        (Real.exp t - P.eval t)) - ∑ i ∈ Finset.Ico (j + 1) N, P.coeff i * t ^ i
    have hdiff_eq : ∀ t : ℝ, diff t = (P.coeff j - (j.factorial : ℝ)⁻¹) * t ^ j := fun t ↦ by
      have hlt : P.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have hsplit : Finset.range N = Finset.range (j + 1) ∪ Finset.Ico (j + 1) N := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        have : j + 1 ≤ N := le_max_right _ _; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) N) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hP : P.eval t = (∑ i ∈ Finset.range j, (i.factorial : ℝ)⁻¹ * t ^ i) +
          P.coeff j * t ^ j + ∑ i ∈ Finset.Ico (j + 1) N, P.coeff i * t ^ i := by
        rw [Polynomial.eval_eq_sum_range' hlt, hsplit, Finset.sum_union hdisj,
          Finset.sum_range_succ]
        congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hprev i (Finset.mem_range.mp hi), one_div]
      dsimp [diff]; rw [hP, Finset.sum_range_succ]; simp_rw [div_eq_inv_mul]; ring
    by_contra hne
    have hcoeff_ne : P.coeff j - (j.factorial : ℝ)⁻¹ ≠ 0 :=
      fun h ↦ hne (by rw [sub_eq_zero.mp h, one_div])
    let ε : ℝ := |P.coeff j - (j.factorial : ℝ)⁻¹| / 2
    let K : ℝ := ((j + 1 : ℕ).succ : ℝ) / (((j + 1).factorial : ℝ) * (j + 1 : ℕ))
    let M_tail : ℝ := K + ∑ i ∈ Finset.Ico (j + 1) N, |P.coeff i|
    let t₀ : ℝ := min h₀ (min 1 (ε / (|C| + M_tail + 1)))
    have ht₀_pos : 0 < t₀ := by positivity
    have ht₀_one : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : |Real.exp t₀ - ∑ i ∈ Finset.range (j + 1), t₀ ^ i / (i.factorial : ℝ)| ≤
        K * t₀ ^ (j + 1) := by
      simpa [K, mul_comm, abs_of_pos ht₀_pos] using
        Real.exp_bound (x := t₀) (by rw [abs_of_pos ht₀_pos]; exact ht₀_one) (Nat.succ_pos j)
    have h2 : |Real.exp t₀ - P.eval t₀| ≤ |C| * t₀ ^ (j + 1) := by
      have hb := hbound t₀ ((abs_of_pos ht₀_pos).symm ▸ min_le_left _ _)
      rw [abs_of_pos ht₀_pos] at hb
      exact hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀_pos.le ht₀_one (by omega))
          (abs_nonneg C)))
    have h3 : |∑ i ∈ Finset.Ico (j + 1) N, P.coeff i * t₀ ^ i| ≤
        (∑ i ∈ Finset.Ico (j + 1) N, |P.coeff i|) * t₀ ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hpow := pow_le_pow_of_le_one ht₀_pos.le ht₀_one (Finset.mem_Ico.mp hi).1
      rw [abs_mul, abs_pow, abs_of_pos ht₀_pos]; gcongr
    have hdiff_le : |diff t₀| ≤ (|C| + M_tail) * t₀ ^ (j + 1) :=
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [M_tail]; ring))
    rw [hdiff_eq t₀, abs_mul, abs_pow, abs_of_pos ht₀_pos, pow_succ] at hdiff_le
    have hdiv : |P.coeff j - (j.factorial : ℝ)⁻¹| ≤ (|C| + M_tail) * t₀ := by
      have htj : 0 < t₀ ^ j := pow_pos ht₀_pos j; nlinarith
    have hden : 0 < |C| + M_tail + 1 := by positivity
    have hlt : (|C| + M_tail) * t₀ < |P.coeff j - (j.factorial : ℝ)⁻¹| := calc
      (|C| + M_tail) * t₀ ≤ (|C| + M_tail) * (ε / (|C| + M_tail + 1)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ < (|C| + M_tail + 1) * (ε / (|C| + M_tail + 1)) := by
          nlinarith [div_pos (by positivity : 0 < ε) hden]
      _ = ε := mul_div_cancel₀ _ hden.ne'
      _ < |P.coeff j - (j.factorial : ℝ)⁻¹| := by dsimp [ε]; linarith [abs_pos.mpr hcoeff_ne]
    linarith

end LinearODEAmplification

section OptimizationEquivalence

/-- Feasibility predicate for `eq:OptProb`: `0 ≤ Δt` and `∃ P ∈ stabilityPolynomialFamily S p`
stabilizing `Δt • spec`. -/
def IsTimestepFeasiblePoly (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) : Prop :=
  0 ≤ Δt ∧ ∃ P ∈ stabilityPolynomialFamily S p,
    ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly P
/-- Definitional equality for `IsTimestepFeasiblePoly`. -/
lemma isTimestepFeasiblePoly_def (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) :
    IsTimestepFeasiblePoly spec S p Δt = (0 ≤ Δt ∧ ∃ P ∈ stabilityPolynomialFamily S p,
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly P) := rfl
/-- Characterization of `IsTimestepFeasiblePoly`. -/
@[simp, grind =] lemma isTimestepFeasiblePoly_iff {spec : Set ℂ} {S p : ℕ} {Δt : ℝ} :
    IsTimestepFeasiblePoly spec S p Δt ↔ 0 ≤ Δt ∧ ∃ P ∈ stabilityPolynomialFamily S p,
      ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly P := Iff.rfl

/-- Optimal timestep `\Delta t^\star_{S,p}` for `eq:OptProb`. -/
noncomputable def optTimestepPoly (spec : Set ℂ) (S p : ℕ) : ℝ :=
  sSup {Δt : ℝ | IsTimestepFeasiblePoly spec S p Δt}
/-- Definitional equality for `optTimestepPoly`. -/
lemma optTimestepPoly_def (spec : Set ℂ) (S p : ℕ) :
    optTimestepPoly spec S p = sSup {Δt : ℝ | IsTimestepFeasiblePoly spec S p Δt} := rfl
/-- `optTimestepPoly` is unconditionally nonnegative. -/
theorem optTimestepPoly_nonneg (spec : Set ℂ) (S p : ℕ) : 0 ≤ optTimestepPoly spec S p :=
  Real.sSup_nonneg fun _ h ↦ h.1

/-- Admissibility of pseudo-extrema `r : Multiset ℂ` for degree `S` and accuracy order `p ≥ 1`. -/
def IsAdmissiblePseudoExtrema (S p : ℕ) (r : Multiset ℂ) : Prop :=
  1 ≤ p ∧ r.card = S - 1 ∧ (∀ w ∈ r, w ≠ 0) ∧ r.map star = r ∧
    ∀ k ∈ Finset.Icc 2 p, (-1 : ℂ) ^ (k - 1) * (r.map Inv.inv).esymm (k - 1) = 1 / (k.factorial : ℂ)
/-- Definitional equality for `IsAdmissiblePseudoExtrema`. -/
lemma isAdmissiblePseudoExtrema_def (S p : ℕ) (r : Multiset ℂ) :
    IsAdmissiblePseudoExtrema S p r = (1 ≤ p ∧ r.card = S - 1 ∧ (∀ w ∈ r, w ≠ 0) ∧ r.map star = r ∧
      ∀ k ∈ Finset.Icc 2 p,
        (-1 : ℂ) ^ (k - 1) * (r.map Inv.inv).esymm (k - 1) = 1 / (k.factorial : ℂ)) := rfl
/-- Characterization of `IsAdmissiblePseudoExtrema`. -/
@[simp, grind =] lemma isAdmissiblePseudoExtrema_iff {S p : ℕ} {r : Multiset ℂ} :
    IsAdmissiblePseudoExtrema S p r ↔ 1 ≤ p ∧ r.card = S - 1 ∧ (∀ w ∈ r, w ≠ 0) ∧ r.map star = r ∧
      ∀ k ∈ Finset.Icc 2 p,
        (-1 : ℂ) ^ (k - 1) * (r.map Inv.inv).esymm (k - 1) = 1 / (k.factorial : ℂ) := Iff.rfl
/-- Characterization of `IsAdmissiblePseudoExtrema` via `Polynomial.realFactorizedStabilityPoly`. -/
theorem isAdmissiblePseudoExtrema_iff_realFactorized {S p : ℕ} (hS : 1 ≤ S) (hp : 1 ≤ p)
    {r : Multiset ℂ} :
    IsAdmissiblePseudoExtrema S p r ↔ r.card = S - 1 ∧ (∀ w ∈ r, w ≠ 0) ∧ r.map star = r ∧
      Polynomial.realFactorizedStabilityPoly r ∈ stabilityPolynomialFamily S p := by
  refine ⟨fun ⟨_, hcard, hnz, hconj, hvieta⟩ ↦ ⟨hcard, hnz, hconj, ?_,
      (Polynomial.hasExpAccuracyOrder_realFactorized_iff_esymm hconj p).mpr hvieta⟩,
    fun ⟨hcard, hnz, hconj, _, hord⟩ ↦ ⟨hp, hcard, hnz, hconj,
      (Polynomial.hasExpAccuracyOrder_realFactorized_iff_esymm hconj p).mp hord⟩⟩
  rw [Polynomial.natDegree_realFactorizedStabilityPoly hnz hconj, hcard]; omega

/-- Feasibility predicate for `eq:OptProbPE`. -/
def IsTimestepFeasiblePE (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) : Prop :=
  0 ≤ Δt ∧ ∃ r : Multiset ℂ, IsAdmissiblePseudoExtrema S p r ∧
    ∀ lam ∈ spec,
      (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion (Polynomial.factorizedStabilityPoly r).eval
/-- Definitional equality for `IsTimestepFeasiblePE`. -/
lemma isTimestepFeasiblePE_def (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) :
    IsTimestepFeasiblePE spec S p Δt = (0 ≤ Δt ∧ ∃ r : Multiset ℂ, IsAdmissiblePseudoExtrema S p r ∧
      ∀ lam ∈ spec,
        (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion (Polynomial.factorizedStabilityPoly r).eval) :=
  rfl
/-- Characterization of `IsTimestepFeasiblePE`. -/
@[simp, grind =] lemma isTimestepFeasiblePE_iff {spec : Set ℂ} {S p : ℕ} {Δt : ℝ} :
    IsTimestepFeasiblePE spec S p Δt ↔ 0 ≤ Δt ∧ ∃ r : Multiset ℂ, IsAdmissiblePseudoExtrema S p r ∧
      ∀ lam ∈ spec,
        (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion (Polynomial.factorizedStabilityPoly r).eval :=
  Iff.rfl

/-- Optimal timestep for `eq:OptProbPE`. -/
noncomputable def optTimestepPE (spec : Set ℂ) (S p : ℕ) : ℝ :=
  sSup {Δt : ℝ | IsTimestepFeasiblePE spec S p Δt}
/-- Definitional equality for `optTimestepPE`. -/
lemma optTimestepPE_def (spec : Set ℂ) (S p : ℕ) :
    optTimestepPE spec S p = sSup {Δt : ℝ | IsTimestepFeasiblePE spec S p Δt} := rfl
/-- `optTimestepPE` is unconditionally nonnegative. -/
theorem optTimestepPE_nonneg (spec : Set ℂ) (S p : ℕ) : 0 ≤ optTimestepPE spec S p :=
  Real.sSup_nonneg fun _ h ↦ h.1
/-- Equivalence of feasible timesteps between `eq:OptProb` and `eq:OptProbPE` for
`1 ≤ S`, `1 ≤ p`. -/
theorem isTimestepFeasiblePoly_iff_isTimestepFeasiblePE {spec : Set ℂ} {S p : ℕ} (hS : 1 ≤ S)
    (hp : 1 ≤ p) (Δt : ℝ) :
    IsTimestepFeasiblePoly spec S p Δt ↔ IsTimestepFeasiblePE spec S p Δt := by
  constructor
  · rintro ⟨hΔt, Q, ⟨hdeg, hord⟩, hstab⟩
    let P := Q.map Complex.ofRealHom
    have hPord : HasComplexExpAccuracyOrder P p :=
      (Polynomial.hasComplexExpAccuracyOrder_map_ofReal_iff Q p).mpr hord
    obtain ⟨r, hcard, hnz, hP_eq⟩ := Polynomial.exists_factorizedStabilityPoly_of_coeff_one
      (by simpa using hPord.coeff_eq (Nat.zero_le p)) (by simpa using hPord.coeff_eq hp)
    have hconj : r.map star = r :=
      (Polynomial.exists_real_factorizedStabilityPoly_iff r).mp ⟨Q, hP_eq.symm⟩
    have hQ_eq : Q = Polynomial.realFactorizedStabilityPoly r := by
      apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
      rw [Polynomial.map_ofReal_realFactorizedStabilityPoly hconj, ← hP_eq]
    have hadm := (isAdmissiblePseudoExtrema_iff_realFactorized hS hp).mpr
      ⟨by rw [hcard, Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, hdeg],
        hnz, hconj, hQ_eq ▸ ⟨hdeg, hord⟩⟩
    exact ⟨hΔt, r, hadm, fun lam hlam ↦ by
      have hm : (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion P.eval := by
        simpa [stabilityRegionPoly_def, P] using hstab lam hlam
      exact hP_eq ▸ hm⟩
  · rintro ⟨hΔt, r, hadm, hstab⟩
    obtain ⟨_, _, hconj, hQ_mem⟩ := (isAdmissiblePseudoExtrema_iff_realFactorized hS hp).mp hadm
    exact ⟨hΔt, Polynomial.realFactorizedStabilityPoly r, hQ_mem, fun lam hlam ↦ by
      simpa [stabilityRegionPoly_def, Polynomial.map_ofReal_realFactorizedStabilityPoly hconj]
        using hstab lam hlam⟩
/-- Exact equality `optTimestepPoly spec S p = optTimestepPE spec S p` for `1 ≤ S`, `1 ≤ p`. -/
theorem optTimestepPoly_eq_optTimestepPE (spec : Set ℂ) {S p : ℕ} (hS : 1 ≤ S) (hp : 1 ≤ p) :
    optTimestepPoly spec S p = optTimestepPE spec S p := by
  rw [optTimestepPoly_def, optTimestepPE_def]; congr 1; ext Δt
  exact isTimestepFeasiblePoly_iff_isTimestepFeasiblePE hS hp Δt
/-- Indexed-vector (`Fin (S - 1) → ℂ`) bridge for `IsTimestepFeasiblePE`. -/
theorem isTimestepFeasiblePE_iff_exists_fin (spec : Set ℂ) (S p : ℕ) (Δt : ℝ) :
    IsTimestepFeasiblePE spec S p Δt ↔
      0 ≤ Δt ∧ ∃ r : Fin (S - 1) → ℂ, 1 ≤ p ∧ (∀ j : Fin (S - 1), r j ≠ 0) ∧
        (Finset.univ.val.map r).map star = Finset.univ.val.map r ∧
        (∀ k ∈ Finset.Icc 2 p,
          (-1 : ℂ) ^ (k - 1) * ∑ s ∈ Finset.powersetCard (k - 1)
            (Finset.univ : Finset (Fin (S - 1))), ∏ j ∈ s, (r j)⁻¹ = 1 / (k.factorial : ℂ)) ∧
        ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ Dahlquist.stabilityRegion
          (Polynomial.factorizedStabilityPoly (Finset.univ.val.map r)).eval := by
  constructor
  · rintro ⟨hΔt, m, ⟨hp, hcard, hnz, hconj, hvieta⟩, hstab⟩
    have hm_len : m.toList.length = S - 1 := by rw [Multiset.length_toList, hcard]
    let r : Fin (S - 1) → ℂ := fun j ↦ m.toList.get ⟨j.1, hm_len.symm ▸ j.2⟩
    have hr_map : Finset.univ.val.map r = m := by
      have hlist : List.ofFn r = m.toList := List.ext_get (by simp [hm_len]) fun i _ _ ↦ by simp [r]
      calc Finset.univ.val.map r = ((List.finRange (S - 1)).map r : Multiset ℂ) := rfl
        _ = ((List.ofFn r : List ℂ) : Multiset ℂ) := by rw [List.ofFn_eq_map]
        _ = (m.toList : Multiset ℂ) := congrArg ((↑) : List ℂ → Multiset ℂ) hlist
        _ = m := Multiset.coe_toList m
    refine ⟨hΔt, r, hp, fun j ↦ hnz (r j) (hr_map ▸ Multiset.mem_map.mpr
      ⟨j, Finset.mem_univ j, rfl⟩), hr_map ▸ hconj, fun k hk ↦ ?_, by simpa [hr_map] using hstab⟩
    rw [← Finset.esymm_map_val, ← Function.comp_def Inv.inv r, ← Multiset.map_map, hr_map]
    exact hvieta k hk
  · rintro ⟨hΔt, r, hp, hnz, hconj, hvieta, hstab⟩
    refine ⟨hΔt, Finset.univ.val.map r, ⟨hp, by simp, fun w hw ↦ ?_, hconj, fun k hk ↦ ?_⟩, hstab⟩
    · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hw; exact hnz j
    · rw [Multiset.map_map, Function.comp_def, Finset.esymm_map_val]; exact hvieta k hk

private lemma zero_mem_stabilityRegion_expTaylor (S : ℕ) :
    (0 : ℂ) ∈ stabilityRegionPoly (expTaylorPolynomialReal S) := by
  rw [mem_stabilityRegionPoly_iff, map_ofReal_expTaylorPolynomialReal,
    ← Dahlquist.expTaylorPoly_eq_eval]
  have h0 : Dahlquist.expTaylorPoly S 0 = 1 := by
    rw [Dahlquist.expTaylorPoly_def]; dsimp only
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  simp [h0]
/-- Zero timestep `Δt = 0` is always feasible when `p ≤ S`. -/
theorem isTimestepFeasiblePoly_zero (spec : Set ℂ) {S p : ℕ} (hpS : p ≤ S) :
    IsTimestepFeasiblePoly spec S p 0 :=
  ⟨le_rfl, expTaylorPolynomialReal S, mem_stabilityPolynomialFamily_expTaylor hpS, fun _ _ ↦ by
    simpa using zero_mem_stabilityRegion_expTaylor S⟩
/-- If `spec` contains only `0` (including `spec = ∅`), every `Δt ≥ 0` is feasible when
`p ≤ S`. -/
theorem isTimestepFeasiblePoly_of_forall_eq_zero {spec : Set ℂ}
    (hspec : ∀ lam ∈ spec, lam = 0) {S p : ℕ} (hpS : p ≤ S) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsTimestepFeasiblePoly spec S p Δt :=
  ⟨hΔt, expTaylorPolynomialReal S, mem_stabilityPolynomialFamily_expTaylor hpS, fun lam hlam ↦ by
    rw [hspec lam hlam, mul_zero]; exact zero_mem_stabilityRegion_expTaylor S⟩
/-- When `S < p`, no timestep is feasible. -/
theorem not_isTimestepFeasiblePoly_of_lt {spec : Set ℂ} {S p : ℕ} (h : S < p) (Δt : ℝ) :
    ¬ IsTimestepFeasiblePoly spec S p Δt := fun ⟨_, _, hP, _⟩ ↦
  absurd (le_of_mem_stabilityPolynomialFamily hP) (not_le_of_gt h)
/-- Fixed nonconstant `P` on a spectrum with a nonzero element has bounded feasible timesteps. -/
theorem bddAbove_fixed_poly_feasible {spec : Set ℂ} (hspec : ∃ lam ∈ spec, lam ≠ 0)
    {P : Polynomial ℝ} (hdeg : 1 ≤ P.natDegree) :
    BddAbove {Δt : ℝ | 0 ≤ Δt ∧ ∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly P} := by
  obtain ⟨lam, hlam_mem, hlam_nz⟩ := hspec
  obtain ⟨R, hR⟩ := (isBounded_stabilityRegionPoly hdeg).subset_closedBall (0 : ℂ)
  refine ⟨R / ‖lam‖, fun Δt hΔt ↦ ?_⟩
  have hmem := hR (hΔt.2 lam hlam_mem)
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hΔt.1] at hmem
  exact (le_div_iff₀ (norm_pos_iff.mpr hlam_nz)).mpr hmem

private lemma exists_annihilating_weights {m S p : ℕ} (hp : 1 ≤ p) (hpS : p ≤ S)
    (hm : m = S - p + 1) (lam : Fin m → ℂ) (hlam_nz : ∀ i, lam i ≠ 0)
    (hlam_inj : Function.Injective lam) :
    ∃ w : Fin m → ℂ, (∀ k ∈ Finset.Icc (p + 1) S, ∑ i : Fin m, w i * (lam i) ^ k = 0) ∧
      ∃ k ∈ Finset.Icc 1 p, ∑ i : Fin m, w i * (lam i) ^ k ≠ 0 := by
  let T : (Fin m → ℂ) →ₗ[ℂ] (Fin (S - p) → ℂ) :=
    { toFun := fun w j ↦ ∑ i : Fin m, w i * (lam i) ^ (p + 1 + j.1)
      map_add' := fun u v ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hker ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    simp only [Module.finrank_fin_fun] at hle; omega
  obtain ⟨w, hw_ker, hw_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hw_ann : ∀ k ∈ Finset.Icc (p + 1) S, ∑ i : Fin m, w i * (lam i) ^ k = 0 := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    simpa [T, show p + 1 + (k - (p + 1)) = k by omega] using
      congrFun (LinearMap.mem_ker.mp hw_ker) ⟨k - (p + 1), by omega⟩
  refine ⟨w, hw_ann, ?_⟩; by_contra! hzero
  have hall : ∀ k ∈ Finset.Icc 1 m, ∑ i : Fin m, w i * (lam i) ^ k = 0 := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk
    rcases le_or_gt k p with hkp | hkp
    · exact hzero k (Finset.mem_Icc.mpr ⟨hkm.1, hkp⟩)
    · exact hw_ann k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpoly_zero : ∀ g : Polynomial ℂ, g.natDegree < m →
      ∑ i : Fin m, (w i * lam i) * g.eval (lam i) = 0 := fun g hg ↦ by
    simp_rw [Polynomial.eval_eq_sum_range' hg, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hcalc : ∑ i : Fin m, w i * lam i * (g.coeff k * lam i ^ k) =
        g.coeff k * ∑ i : Fin m, w i * lam i ^ (k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hcalc, hall (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), mul_zero]
  have hw_eq0 : w = 0 := by
    ext i₀
    let g : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (lam j))
    have hg_deg : g.natDegree < m := by
      have hle : g.natDegree ≤ m - 1 :=
        (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)
      omega
    have hsum := hpoly_zero g hg_deg
    rw [Finset.sum_eq_single i₀] at hsum
    · have hg_eval : g.eval (lam i₀) ≠ 0 := by
        simp only [g, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr fun heq ↦ Finset.ne_of_mem_erase hj (hlam_inj heq.symm)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hg_eval)).resolve_right
        (hlam_nz i₀)
    · intro j _ hj_ne; simp [g, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  exact hw_ne0 hw_eq0
/-- **Boundedness of `optTimestepPoly` on any spectrum with at least `S - p + 1` distinct nonzero
points** (`1 ≤ p ≤ S`). -/
theorem bddAbove_isTimestepFeasiblePoly {spec : Set ℂ} {S p : ℕ} (hp : 1 ≤ p) (hpS : p ≤ S)
    (hspec : ∃ t : Finset ℂ,
      t.card = S - p + 1 ∧ (t : Set ℂ) ⊆ spec ∧ ∀ lam ∈ t, lam ≠ 0) :
    BddAbove {Δt : ℝ | IsTimestepFeasiblePoly spec S p Δt} := by
  obtain ⟨t, ht_card, ht_sub, ht_nz⟩ := hspec
  let m : ℕ := S - p + 1
  have hm_len : t.toList.length = m := by rw [Finset.length_toList, ht_card]
  let lam : Fin m → ℂ := fun i ↦ t.toList.get ⟨i.1, hm_len.symm ▸ i.2⟩
  have hlam_mem : ∀ i, lam i ∈ spec := fun i ↦ ht_sub (Finset.mem_toList.mp (List.get_mem _ _))
  have hlam_nz : ∀ i, lam i ≠ 0 := fun i ↦ ht_nz (lam i) (Finset.mem_toList.mp (List.get_mem _ _))
  have hlam_inj : Function.Injective lam := fun i j hij ↦
    Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp t.nodup_toList) hij))
  obtain ⟨w, hw_ann, k₀, hk₀_mem, hk₀_ne⟩ :=
    exists_annihilating_weights hp hpS rfl lam hlam_nz hlam_inj
  let R : Polynomial ℂ := ∑ k ∈ Finset.range (p + 1),
    Polynomial.C (((k.factorial : ℂ)⁻¹) * ∑ i : Fin m, w i * (lam i) ^ k) * Polynomial.X ^ k
  have hk₀_Icc := Finset.mem_Icc.mp hk₀_mem
  have hR_coeff_k₀ : R.coeff k₀ ≠ 0 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
    · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
      exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k₀))) hk₀_ne
    · intro k _ hkne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hkne.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_Icc.2)) hmem
  have hR_deg : 1 ≤ R.natDegree := hk₀_Icc.1.trans (Polynomial.le_natDegree_of_ne_zero hR_coeff_k₀)
  let B : ℝ := ∑ i : Fin m, ‖w i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R' : Polynomial ℂ := Polynomial.C (((B + 1 : ℝ) : ℂ)⁻¹) * R
  have hR'_deg : 1 ≤ R'.natDegree := by
    rwa [Polynomial.natDegree_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)))]
  obtain ⟨M, hM⟩ := (Dahlquist.isBounded_stabilityRegion_poly hR'_deg).subset_closedBall (0 : ℂ)
  refine ⟨M, fun Δt ⟨hΔt0, P, ⟨hPdeg, hPord⟩, hstab⟩ ↦ ?_⟩
  have hR_eval : R.eval (Δt : ℂ) =
      ∑ i : Fin m, w i * (P.map Complex.ofRealHom).eval ((Δt : ℂ) * lam i) := by
    have hP_eval : ∀ i : Fin m, (P.map Complex.ofRealHom).eval ((Δt : ℂ) * lam i) =
        ∑ k ∈ Finset.range (S + 1), (P.map Complex.ofRealHom).coeff k * ((Δt : ℂ) * lam i) ^ k :=
      fun i ↦ Polynomial.eval_eq_sum_range' (by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, hPdeg]; omega) _
    simp_rw [hP_eval, Finset.mul_sum]; rw [Finset.sum_comm]
    have hsplit : Finset.range (S + 1) = Finset.range (p + 1) ∪ Finset.Icc (p + 1) S := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (p + 1)) (Finset.Icc (p + 1) S) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhigh : ∑ k ∈ Finset.Icc (p + 1) S,
        ∑ i : Fin m, w i * ((P.map Complex.ofRealHom).coeff k * ((Δt : ℂ) * lam i) ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hf : ∀ i : Fin m, w i * ((P.map Complex.ofRealHom).coeff k * ((Δt : ℂ) * lam i) ^ k) =
            ((P.map Complex.ofRealHom).coeff k * (Δt : ℂ) ^ k) * (w i * (lam i) ^ k) :=
          fun i ↦ by rw [mul_pow]; ring
        simp_rw [hf]; rw [← Finset.mul_sum, hw_ann k hk, mul_zero]
    rw [hhigh, add_zero, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hPc : (P.map Complex.ofRealHom).coeff k = (k.factorial : ℂ)⁻¹ := by
      rw [Polynomial.coeff_map, hPord.coeff_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        one_div]; simp
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hPc]
    have hf : ∀ i : Fin m, w i * ((k.factorial : ℂ)⁻¹ * ((Δt : ℂ) * lam i) ^ k) =
        (k.factorial : ℂ)⁻¹ * (w i * (lam i) ^ k) * (Δt : ℂ) ^ k :=
      fun i ↦ by rw [mul_pow]; ring
    simp_rw [hf]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hnorm_R : ‖R.eval (Δt : ℂ)‖ ≤ B := by
    rw [hR_eval]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
      (mem_stabilityRegionPoly_iff.mp (hstab (lam i) (hlam_mem i)))
  have hmem_R' : (Δt : ℂ) ∈ Dahlquist.stabilityRegion R'.eval := by
    rw [Dahlquist.mem_stabilityRegion_iff]; dsimp [R']
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact (mul_le_mul_of_nonneg_left hnorm_R (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by linarith)))
  have hball := hM hmem_R'
  rwa [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hΔt0] at hball
/-- When `p = S ≥ 1`, any single nonzero eigenvalue suffices for `BddAbove`. -/
theorem bddAbove_isTimestepFeasiblePoly_of_eq {spec : Set ℂ} (hspec : ∃ lam ∈ spec, lam ≠ 0)
    {S : ℕ} (hS : 1 ≤ S) : BddAbove {Δt : ℝ | IsTimestepFeasiblePoly spec S S Δt} := by
  obtain ⟨lam, hlam, hnz⟩ := hspec
  exact bddAbove_isTimestepFeasiblePoly hS le_rfl ⟨{lam}, by simp, by simpa using hlam,
    by simpa using hnz⟩
/-- Sharpness witness: for `S = 2, p = 1` on `{(-1 : ℂ)}`, arbitrarily large timesteps are
feasible, so `{Δt | IsTimestepFeasiblePoly {-1} 2 1 Δt}` is NOT `BddAbove`. -/
theorem not_bddAbove_isTimestepFeasiblePoly_two_one_singleton :
    ¬ BddAbove {Δt : ℝ | IsTimestepFeasiblePoly {(-1 : ℂ)} 2 1 Δt} := by
  rintro ⟨M, hM⟩
  let Δt : ℝ := max M 0 + 1
  have hΔt_pos : 0 < Δt := by positivity
  let P : Polynomial ℝ := 1 + Polynomial.X + Polynomial.C (1 / Δt) * Polynomial.X ^ 2
  have hP_deg : P.natDegree = 2 := by
    have h1 : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 := Polynomial.natDegree_C_mul_X_pow 2 (1 / Δt) (by positivity)
    rw [show P = (1 + Polynomial.X) + Polynomial.C (1 / Δt) * Polynomial.X ^ 2 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), h2]
  have hP_ord : HasExpAccuracyOrder P 1 := fun j hj ↦ by
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · simp [P, Polynomial.coeff_X]
    · simp [P, Polynomial.coeff_one, Polynomial.coeff_X]
  have hfeas : IsTimestepFeasiblePoly {(-1 : ℂ)} 2 1 Δt := by
    refine ⟨hΔt_pos.le, P, ⟨hP_deg, hP_ord⟩, fun lam hlam ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hlam; subst hlam; rw [mem_stabilityRegionPoly_iff]
    have heval : (P.map Complex.ofRealHom).eval ((Δt : ℂ) * (-1 : ℂ)) = 1 := by
      simp only [P, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, one_div]
      change 1 + (Δt : ℂ) * (-1) + ((Δt⁻¹ : ℝ) : ℂ) * ((Δt : ℂ) * (-1)) ^ 2 = 1
      have hΔtc : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt_pos.ne'
      push_cast; field_simp [hΔtc]; ring
    rw [heval, norm_one]
  linarith [hM hfeas, le_max_left M 0]
/-- Real-coefficient polynomials have conjugation-invariant stability regions. -/
@[grind =] theorem conj_mem_stabilityRegionPoly_iff (Q : Polynomial ℝ) (z : ℂ) :
    star z ∈ stabilityRegionPoly Q ↔ z ∈ stabilityRegionPoly Q := by
  rw [mem_stabilityRegionPoly_iff, mem_stabilityRegionPoly_iff]
  have heval : (Q.map Complex.ofRealHom).eval (star z) =
      star ((Q.map Complex.ofRealHom).eval z) := by
    have h := (Polynomial.hom_eval₂ Q Complex.ofRealHom (starRingEnd ℂ) z).symm
    have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
      ext r; simp
    rw [hcomp] at h; simpa [Polynomial.eval_map, RCLike.star_def] using h
  rw [heval, norm_star]
/-- **Second-quadrant reduction** (Section 4.2): on a conjugation-closed spectrum `spec`, stability
of a real-coefficient polynomial `Q` on `Δt • spec` reduces to `0 ≤ lam.im`. -/
theorem forall_im_nonneg_mem_stabilityRegionPoly_iff {spec : Set ℂ}
    (hconj : ∀ lam ∈ spec, star lam ∈ spec) (Q : Polynomial ℝ) (Δt : ℝ) :
    (∀ lam ∈ spec, 0 ≤ lam.im → (Δt : ℂ) * lam ∈ stabilityRegionPoly Q) ↔
      (∀ lam ∈ spec, (Δt : ℂ) * lam ∈ stabilityRegionPoly Q) := by
  refine ⟨fun h lam hlam ↦ ?_, fun h lam hlam _ ↦ h lam hlam⟩
  rcases le_or_gt 0 lam.im with him | him
  · exact h lam hlam him
  · have hmem := h (star lam) (hconj lam hlam)
      (by simp only [Complex.star_def, Complex.conj_im]; linarith)
    have hmul : (Δt : ℂ) * star lam = star ((Δt : ℂ) * lam) := by simp [RCLike.star_def]
    rwa [hmul, conj_mem_stabilityRegionPoly_iff] at hmem

end OptimizationEquivalence

section ConcreteWitnesses

/-- Explicit `S = 2, p = 2` stability polynomial `1 + z + z^2 / 2`. -/
noncomputable def witnessTwoTwoPoly : Polynomial ℝ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2

/-- Explicit pseudo-extremum multiset `{(-2 : ℂ)}` for `witnessTwoTwoPoly`. -/
noncomputable def witnessTwoTwoRoots : Multiset ℂ := {(-2 : ℂ)}

private lemma eval_map_witnessTwoTwoPoly (z : ℂ) :
    (witnessTwoTwoPoly.map Complex.ofRealHom).eval z = 1 + z + z ^ 2 / 2 := by
  simp only [witnessTwoTwoPoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, show (Complex.ofRealHom (1 / 2 : ℝ)) = (1 / 2 : ℂ) from by norm_num]
  ring

private lemma witnessTwoTwoRoots_conj : witnessTwoTwoRoots.map star = witnessTwoTwoRoots := by
  rw [witnessTwoTwoRoots, Multiset.map_singleton,
    show star (-2 : ℂ) = (-2 : ℂ) from by apply Complex.ext <;> simp]

private lemma witnessTwoTwo_eq_realFactorized :
    Polynomial.realFactorizedStabilityPoly witnessTwoTwoRoots = witnessTwoTwoPoly := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [Polynomial.map_ofReal_realFactorizedStabilityPoly witnessTwoTwoRoots_conj]
  simp only [witnessTwoTwoRoots, Polynomial.factorizedStabilityPoly_def,
    Polynomial.lowerDegreePoly_def, Multiset.map_singleton, Multiset.prod_singleton,
    witnessTwoTwoPoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    show (Complex.ofRealHom (1 / 2 : ℝ)) = (1 / 2 : ℂ) from by norm_num,
    show (-2 : ℂ)⁻¹ = -(1 / 2 : ℂ) from by norm_num, map_neg]
  ring
/-- Joint intended-domain witness for `S = 2, p = 2` on `{(-1 : ℂ), (-2 : ℂ)}`. -/
theorem witnessTwoTwo_optTimestep :
    witnessTwoTwoPoly ∈ stabilityPolynomialFamily 2 2 ∧
      HasExpAccuracyOrder witnessTwoTwoPoly 2 ∧
      ((-2 : ℂ) ∈ stabilityBoundaryPoly witnessTwoTwoPoly) ∧
      Bornology.IsBounded (stabilityRegionPoly witnessTwoTwoPoly) ∧
      optTimestepPoly {(-1 : ℂ), (-2 : ℂ)} 2 2 = 1 ∧
      optTimestepPE {(-1 : ℂ), (-2 : ℂ)} 2 2 = 1 := by
  have hmem : witnessTwoTwoPoly ∈ stabilityPolynomialFamily 2 2 := by
    have h1 : (1 + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 := Polynomial.natDegree_C_mul_X_pow 2 (1 / 2 : ℝ) (by norm_num)
    refine ⟨by rw [witnessTwoTwoPoly, Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (by omega), h2], fun j hj ↦ ?_⟩
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;>
      norm_num [witnessTwoTwoPoly, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul_X_pow, Nat.factorial]
  have hbd : (-2 : ℂ) ∈ stabilityBoundaryPoly witnessTwoTwoPoly := by
    rw [← witnessTwoTwo_eq_realFactorized]
    exact pseudoExtremum_mem_stabilityBoundaryPoly witnessTwoTwoRoots_conj
      (by simp [witnessTwoTwoRoots]) (by norm_num)
  have hopt_poly : optTimestepPoly {(-1 : ℂ), (-2 : ℂ)} 2 2 = 1 := by
    have hset : {Δt : ℝ | IsTimestepFeasiblePoly {(-1 : ℂ), (-2 : ℂ)} 2 2 Δt} = Set.Icc 0 1 := by
      ext Δt; constructor
      · rintro ⟨hΔt0, P, hP, hstab⟩
        have hP_eq : P = witnessTwoTwoPoly := by
          apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
          have hP_deg : (P.map Complex.ofRealHom).natDegree ≤ 2 := by
            rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, hP.1]
          have hW_deg : (witnessTwoTwoPoly.map Complex.ofRealHom).natDegree ≤ 2 := by
            rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, hmem.1]
          rw [(Polynomial.hasComplexExpAccuracyOrder_iff_eq_expTaylorPolynomial_of_le hP_deg).mp
              ((Polynomial.hasComplexExpAccuracyOrder_map_ofReal_iff P 2).mpr hP.2),
            (Polynomial.hasComplexExpAccuracyOrder_iff_eq_expTaylorPolynomial_of_le hW_deg).mp
              ((Polynomial.hasComplexExpAccuracyOrder_map_ofReal_iff
                witnessTwoTwoPoly 2).mpr hmem.2)]
        subst hP_eq
        have h2 := mem_stabilityRegionPoly_iff.mp (hstab (-2) (by simp))
        rw [eval_map_witnessTwoTwoPoly] at h2
        have hre : (1 : ℂ) + (Δt : ℂ) * (-2) + ((Δt : ℂ) * (-2)) ^ 2 / 2 =
            ((1 - 2 * Δt + 2 * Δt ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2; exact ⟨hΔt0, by nlinarith⟩
      · rintro ⟨hΔt0, hΔt1⟩; refine ⟨hΔt0, witnessTwoTwoPoly, hmem, fun lam hlam ↦ ?_⟩
        rw [mem_stabilityRegionPoly_iff, eval_map_witnessTwoTwoPoly]
        have hbox : ∀ c : ℝ, (c = 1 ∨ c = 2) →
            ‖(1 : ℂ) + (Δt : ℂ) * ((-c : ℝ) : ℂ) + ((Δt : ℂ) * ((-c : ℝ) : ℂ)) ^ 2 / 2‖ ≤ 1 := by
          intro c hc
          have hre : (1 : ℂ) + (Δt : ℂ) * ((-c : ℝ) : ℂ) +
              ((Δt : ℂ) * ((-c : ℝ) : ℂ)) ^ 2 / 2 =
              ((1 - c * Δt + c ^ 2 * Δt ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_le]
          rcases hc with rfl | rfl <;> constructor <;> nlinarith
        rcases hlam with rfl | rfl
        · simpa using hbox 1 (Or.inl rfl)
        · simpa using hbox 2 (Or.inr rfl)
    rw [optTimestepPoly_def, hset, csSup_Icc (by norm_num)]
  exact ⟨hmem, hmem.2, hbd, isBounded_stabilityRegionPoly (by rw [hmem.1]; decide), hopt_poly,
    (optTimestepPoly_eq_optTimestepPE _ (by decide) (by decide)).symm.trans hopt_poly⟩

/-- Explicit `S = 3, p = 3` stability polynomial `1 + z + z^2 / 2 + z^3 / 6`. -/
noncomputable def witnessThreeThreePoly : Polynomial ℝ :=
  1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
    Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3
/-- Upper half-plane pseudo-extremum `-3/2 + i √15 / 2` of `witnessThreeThreePoly`. -/
noncomputable def witnessThreeThreeRootPos : ℂ := ⟨-3 / 2, Real.sqrt 15 / 2⟩
/-- Lower half-plane pseudo-extremum `-3/2 - i √15 / 2` of `witnessThreeThreePoly`. -/
noncomputable def witnessThreeThreeRootNeg : ℂ := ⟨-3 / 2, -(Real.sqrt 15 / 2)⟩
/-- Conjugate pair of non-real pseudo-extrema for `witnessThreeThreePoly`. -/
noncomputable def witnessThreeThreeRoots : Multiset ℂ :=
  {witnessThreeThreeRootPos, witnessThreeThreeRootNeg}

private lemma witnessThreeThreeRootPos_ne_zero : witnessThreeThreeRootPos ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; norm_num [witnessThreeThreeRootPos] at this
private lemma witnessThreeThreeRootNeg_ne_zero : witnessThreeThreeRootNeg ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; norm_num [witnessThreeThreeRootNeg] at this
private lemma witnessThreeThreeRootPos_mul_neg :
    witnessThreeThreeRootPos * witnessThreeThreeRootNeg = 6 := by
  have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [witnessThreeThreeRootPos, witnessThreeThreeRootNeg, Complex.mul_re,
      Complex.re_ofNat]; nlinarith
  · simp only [witnessThreeThreeRootPos, witnessThreeThreeRootNeg, Complex.mul_im,
      Complex.im_ofNat]; ring
private lemma witnessThreeThreeRoots_conj :
    witnessThreeThreeRoots.map star = witnessThreeThreeRoots := by
  have hs1 : star witnessThreeThreeRootPos = witnessThreeThreeRootNeg := by
    apply Complex.ext <;> simp [witnessThreeThreeRootPos, witnessThreeThreeRootNeg]
  have hs2 : star witnessThreeThreeRootNeg = witnessThreeThreeRootPos := by
    apply Complex.ext <;> simp [witnessThreeThreeRootPos, witnessThreeThreeRootNeg]
  rw [witnessThreeThreeRoots, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, hs1, hs2, ← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons,
    Multiset.pair_comm]
private lemma witnessThreeThree_eq_realFactorized :
    Polynomial.realFactorizedStabilityPoly witnessThreeThreeRoots = witnessThreeThreePoly := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [Polynomial.map_ofReal_realFactorizedStabilityPoly witnessThreeThreeRoots_conj]
  have hadd : witnessThreeThreeRootPos + witnessThreeThreeRootNeg = -3 := by
    apply Complex.ext <;> simp [witnessThreeThreeRootPos, witnessThreeThreeRootNeg]
  have hinv_sum : witnessThreeThreeRootPos⁻¹ + witnessThreeThreeRootNeg⁻¹ = -1 / 2 := by
    field_simp [witnessThreeThreeRootPos_ne_zero, witnessThreeThreeRootNeg_ne_zero]
    rw [add_comm witnessThreeThreeRootNeg, hadd, witnessThreeThreeRootPos_mul_neg]; norm_num
  have hinv_mul : witnessThreeThreeRootPos⁻¹ * witnessThreeThreeRootNeg⁻¹ = 1 / 6 := by
    rw [← mul_inv, witnessThreeThreeRootPos_mul_neg]; norm_num
  have hlow : Polynomial.lowerDegreePoly witnessThreeThreeRoots =
      1 + Polynomial.C (1 / 2 : ℂ) * Polynomial.X +
        Polynomial.C (1 / 6 : ℂ) * Polynomial.X ^ 2 := by
    rw [witnessThreeThreeRoots, Multiset.insert_eq_cons, Polynomial.lowerDegreePoly_cons,
      Polynomial.lowerDegreePoly_def, Multiset.map_singleton, Multiset.prod_singleton]
    have hexp : (1 - Polynomial.C witnessThreeThreeRootPos⁻¹ * Polynomial.X) *
        (1 - Polynomial.C witnessThreeThreeRootNeg⁻¹ * Polynomial.X) =
        1 - Polynomial.C (witnessThreeThreeRootPos⁻¹ + witnessThreeThreeRootNeg⁻¹) * Polynomial.X +
          Polynomial.C (witnessThreeThreeRootPos⁻¹ * witnessThreeThreeRootNeg⁻¹) *
            Polynomial.X ^ 2 := by simp only [map_add, map_mul]; ring
    rw [hexp, hinv_sum, hinv_mul, show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) from by norm_num, map_neg]; ring
  rw [Polynomial.factorizedStabilityPoly_def, hlow]
  simp only [witnessThreeThreePoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    show (Complex.ofRealHom (1 / 2 : ℝ)) = (1 / 2 : ℂ) from by norm_num,
    show (Complex.ofRealHom (1 / 6 : ℝ)) = (1 / 6 : ℂ) from by norm_num]; ring
/-- Joint intended-domain witness for `S = 3, p = 3` with genuine non-real complex-conjugate
pseudo-extrema, quadrant reduction on `{-1, w₊, w₋}`, boundedness, and
`1 ≤ optTimestepPoly = optTimestepPE`. -/
theorem witnessThreeThree_feasible :
    witnessThreeThreePoly ∈ stabilityPolynomialFamily 3 3 ∧
      IsAdmissiblePseudoExtrema 3 3 witnessThreeThreeRoots ∧ witnessThreeThreeRootPos.im ≠ 0 ∧
      witnessThreeThreeRootNeg = star witnessThreeThreeRootPos ∧
      witnessThreeThreeRootPos ∈ stabilityBoundaryPoly witnessThreeThreePoly ∧
      witnessThreeThreeRootNeg ∈ stabilityBoundaryPoly witnessThreeThreePoly ∧
      IsTimestepFeasiblePoly {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 1 ∧
      IsTimestepFeasiblePE {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 1 ∧
      BddAbove {Δt : ℝ | IsTimestepFeasiblePoly
        {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 Δt} ∧
      1 ≤ optTimestepPoly {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 ∧
      optTimestepPoly {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 =
        optTimestepPE {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg} 3 3 := by
  have hmem : witnessThreeThreePoly ∈ stabilityPolynomialFamily 3 3 := by
    have h12 : (1 + Polynomial.X + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (by simp))
        (Polynomial.natDegree_C_mul_X_pow_le (1 / 2 : ℝ) 2))
    have h3 := Polynomial.natDegree_C_mul_X_pow 3 (1 / 6 : ℝ) (by norm_num)
    refine ⟨by rw [witnessThreeThreePoly, Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (by omega), h3], fun j hj ↦ ?_⟩
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl | rfl <;>
      norm_num [witnessThreeThreePoly, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul_X_pow, Nat.factorial]
  have hnz : ∀ w ∈ witnessThreeThreeRoots, w ≠ 0 := fun w hw ↦ by
    rcases (by simpa [witnessThreeThreeRoots] using hw :
        w = witnessThreeThreeRootPos ∨ w = witnessThreeThreeRootNeg) with rfl | rfl
    · exact witnessThreeThreeRootPos_ne_zero
    · exact witnessThreeThreeRootNeg_ne_zero
  have hadm : IsAdmissiblePseudoExtrema 3 3 witnessThreeThreeRoots :=
    (isAdmissiblePseudoExtrema_iff_realFactorized (by decide) (by decide)).mpr
      ⟨by simp [witnessThreeThreeRoots], hnz, witnessThreeThreeRoots_conj,
        witnessThreeThree_eq_realFactorized ▸ hmem⟩
  have hneg_star : witnessThreeThreeRootNeg = star witnessThreeThreeRootPos := by
    apply Complex.ext <;> simp [witnessThreeThreeRootPos, witnessThreeThreeRootNeg]
  have hbd_pos : witnessThreeThreeRootPos ∈ stabilityBoundaryPoly witnessThreeThreePoly := by
    rw [← witnessThreeThree_eq_realFactorized]
    exact pseudoExtremum_mem_stabilityBoundaryPoly witnessThreeThreeRoots_conj
      (by simp [witnessThreeThreeRoots]) witnessThreeThreeRootPos_ne_zero
  have hbd_neg : witnessThreeThreeRootNeg ∈ stabilityBoundaryPoly witnessThreeThreePoly := by
    rw [← witnessThreeThree_eq_realFactorized]
    exact pseudoExtremum_mem_stabilityBoundaryPoly witnessThreeThreeRoots_conj
      (by simp [witnessThreeThreeRoots]) witnessThreeThreeRootNeg_ne_zero
  let spec : Set ℂ := {(-1 : ℂ), witnessThreeThreeRootPos, witnessThreeThreeRootNeg}
  have hspec_conj : ∀ lam ∈ spec, star lam ∈ spec := fun lam hlam ↦ by
    rcases hlam with rfl | rfl | rfl <;> simp [spec, hneg_star]
  have hquad : ∀ lam ∈ spec, 0 ≤ lam.im →
      ((1 : ℝ) : ℂ) * lam ∈ stabilityRegionPoly witnessThreeThreePoly := fun lam hlam _ ↦ by
    simp only [Complex.ofReal_one, one_mul]
    rcases hlam with rfl | rfl | rfl
    · rw [mem_stabilityRegionPoly_iff]
      simp only [witnessThreeThreePoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, show (Complex.ofRealHom (1 / 2 : ℝ)) = (1 / 2 : ℂ) from by norm_num,
        show (Complex.ofRealHom (1 / 6 : ℝ)) = (1 / 6 : ℂ) from by norm_num]
      norm_num
    · exact stabilityBoundaryPoly_subset_stabilityRegionPoly _ hbd_pos
    · exact stabilityBoundaryPoly_subset_stabilityRegionPoly _ hbd_neg
  have hfeas_poly : IsTimestepFeasiblePoly spec 3 3 1 :=
    ⟨by norm_num, witnessThreeThreePoly, hmem,
      (forall_im_nonneg_mem_stabilityRegionPoly_iff hspec_conj witnessThreeThreePoly 1).mp hquad⟩
  have hbdd : BddAbove {Δt : ℝ | IsTimestepFeasiblePoly spec 3 3 Δt} :=
    bddAbove_isTimestepFeasiblePoly_of_eq ⟨-1, by simp [spec], by norm_num⟩ (by decide)
  exact ⟨hmem, hadm, by simp only [witnessThreeThreeRootPos, ne_eq, div_eq_zero_iff,
    Real.sqrt_eq_zero']; norm_num, hneg_star, hbd_pos, hbd_neg, hfeas_poly,
    (isTimestepFeasiblePoly_iff_isTimestepFeasiblePE (by decide) (by decide) 1).mp hfeas_poly,
    hbdd, le_csSup hbdd hfeas_poly, optTimestepPoly_eq_optTimestepPE spec (by decide) (by decide)⟩
/-- **Source erratum counterexample** (`\label{eq:GeneralFormOrderConstraint}`, lines 664–667):
for `S = 3, p = 3`, the repaired `Finset.powersetCard 2 univ` sum gives `1 / (3! : ℂ) = 1 / 6`,
whereas the literal distinct-index ordered-pair sum gives `1 / 3 ≠ 1 / (3! : ℂ)`. -/
theorem erratum_generalFormOrderConstraint_counterexample :
    let r : Fin 2 → ℂ := ![witnessThreeThreeRootPos, witnessThreeThreeRootNeg]
    ((-1 : ℂ) ^ (3 - 1) *
        ∑ s ∈ Finset.powersetCard (3 - 1) (Finset.univ : Finset (Fin 2)), ∏ j ∈ s, (r j)⁻¹ =
      1 / ((3).factorial : ℂ)) ∧
    ((-1 : ℂ) ^ (3 - 1) *
        ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2),
          (r p.1 * r p.2)⁻¹ = 1 / 3) ∧
    ((-1 : ℂ) ^ (3 - 1) *
        ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2),
          (r p.1 * r p.2)⁻¹ ≠ 1 / ((3).factorial : ℂ)) := by
  intro r
  have hinv_mul : (witnessThreeThreeRootPos * witnessThreeThreeRootNeg)⁻¹ = (1 / 6 : ℂ) := by
    rw [witnessThreeThreeRootPos_mul_neg]; norm_num
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  have hflt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2) =
      {(0, 1), (1, 0)} := by decide
  have hrep : (-1 : ℂ) ^ (3 - 1) *
      ∑ s ∈ Finset.powersetCard (3 - 1) (Finset.univ : Finset (Fin 2)), ∏ j ∈ s, (r j)⁻¹ =
      1 / ((3).factorial : ℂ) := by
    rw [show 3 - 1 = 2 from rfl, hpow, Finset.sum_singleton, Fin.prod_univ_two]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_inv, hinv_mul]; norm_num [Nat.factorial]
  have hlit : (-1 : ℂ) ^ (3 - 1) *
      ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 ≠ p.2),
        (r p.1 * r p.2)⁻¹ = 1 / 3 := by
    rw [show 3 - 1 = 2 from rfl, hflt, Finset.sum_pair (by simp)]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm witnessThreeThreeRootNeg]
    rw [hinv_mul]; norm_num
  exact ⟨hrep, hlit, by rw [hlit]; norm_num [Nat.factorial]⟩

end ConcreteWitnesses

end NumericalAnalysis

end Papers.arxiv_2402_12140
