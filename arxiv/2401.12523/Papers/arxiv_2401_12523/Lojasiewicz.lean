module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. C. Huarcaya, Joe Palacios, "On
   polynomial automorphisms of Nagata type", arXiv:2401.12523, https://arxiv.org/abs/2401.12523.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12523.NagataMap
public import Papers.arxiv_2401_12523.WeightedAndWild
public import PaperLib.Analysis.Analytic.GlobalLojasiewicz.Exponent

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Global Łojasiewicz Exponent at Infinity and Polynomial Deformations

This module formalizes the global Łojasiewicz exponent at infinity for Nagata polynomial
automorphisms, polynomial deformations of multivariate polynomials, explicit counterexamples to the
unconditional global deformation inequality claimed in the source paper, and the sharp repaired
theorems under weighted-degree non-drop and locally near `s = 0`.

All results in this module are proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2401_12523`)

- `lojasiewiczInfExponent_nagataMap`,
  `lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree`,
  `lojasiewiczInfExponent_nagataMap_X_zero`,
  `lojasiewiczInfExponent_classicalNagataMap`,
  `lojasiewiczInfExponent_nagataMap_X_zero_pow`,
  `lojasiewiczInfExponent_bassNagataMap_of_ne_zero`,
  `lojasiewiczInfExponent_bassNagataMap_zero`: exact formula
  `L_∞(nagataMap φ) = (2 * deg φ + 1)⁻¹ = (2 * d_{(2,1)}(p) + 1)⁻¹` and specializations to
  classical, power, and Bass-type Nagata automorphisms.
- `polyDeformEval`, `polyDeformEval_def`, `IsPolyDeformation`, `isPolyDeformation_iff`:
  evaluation of polynomial deformations `H(t, s)` and the deformation predicate `H(t, 0) = p(t)`.
- `cor2CounterexampleH`, `cor2CounterexampleP`, `isPolyDeformation_cor2Counterexample`,
  `cor2_counterexample_at_one`, `not_forall_polyDeformation_lojasiewiczInfExponent_le`,
  `cor2CounterexampleAltH`, `cor2CounterexampleAltP`, `isPolyDeformation_cor2CounterexampleAlt`,
  `cor2_counterexampleAlt_at_one`: counterexamples showing that an arbitrary polynomial deformation
  need not preserve `supp(p) ⊆ supp(p_s)` or satisfy `L_∞(f_s, g_s, h_s) ≤ L_∞(f, g, h)` globally
  across all parameters `s`, even when `φ₁ ≠ 0`.
- `lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le`,
  `lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_support_subset`,
  `exists_isOpen_zero_mem_lojasiewiczInfExponent_le`,
  `eventually_lojasiewiczInfExponent_nagataMap_polyDeformEval_le`:
  sharp repaired forms of Corollary 2 under weighted-degree non-drop, support inclusion, and on an
  open neighborhood of `s = 0`.

## Source correspondence

- `article.tex` (Section 2, lines 329–359):
  - Equation `\eqref{Loj}` (lines 329–340): `lojasiewiczInfExponent_nagataMap`,
    `lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree`,
    `lojasiewiczInfExponent_nagataMap_X_zero`, `lojasiewiczInfExponent_classicalNagataMap`.
  - Polynomial deformations (lines 341–343): `polyDeformEval`, `IsPolyDeformation`.
  - Corollary 2 (lines 345–359): counterexamples `cor2CounterexampleH`, `cor2CounterexampleP`,
    `cor2_counterexample_at_one`, `cor2CounterexampleAltH`, `cor2CounterexampleAltP`,
    `cor2_counterexampleAlt_at_one`, and sharp repairs
    `lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le`,
    `lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_support_subset`,
    `exists_isOpen_zero_mem_lojasiewiczInfExponent_le`,
    `eventually_lojasiewiczInfExponent_nagataMap_polyDeformEval_le`.

## Formalization Notes

- In `article.tex` (`arXiv:2401.12523`, Corollary 2, lines
  345–359), the paper asserts unconditionally for every polynomial deformation `p_s(t_1, t_2)` of
  `p(t_1, t_2)` that `supp(p) ⊆ supp(p_s)`, `d_v(p) ≤ d_v(p_s)`, and hence
  `L_∞(f_s, g_s, h_s) ≤ L_∞(f, g, h)` for all parameters `s`. This global assertion fails when a
  top `(2, 1)`-weighted coefficient polynomial vanishes at some `s ≠ 0`: for
  `H(t₁, t₂, s) = (1 - s) * t₁` (`cor2CounterexampleH`) deforming `p = t₁`, evaluation at `s = 1`
  yields `p₁ = 0` and `L_∞(f, g, h) = 1/5 < 1 = L_∞(f₁, g₁, h₁)` (`cor2_counterexample_at_one`);
  for `H(t₁, t₂, s) = (1 - s) * t₁^2 + t₂` (`cor2CounterexampleAltH`) deforming `p = t₁^2 + t₂`,
  evaluation at `s = 1` yields `p₁ = t₂` with `φ₁ = z ≠ 0` and
  `L_∞(f, g, h) = 1/9 < 1/3 = L_∞(f₁, g₁, h₁)` (`cor2_counterexampleAlt_at_one`). The inequality
  holds globally under the sharp weighted-degree non-drop condition
  `p.weightedTotalDegree ![2, 1] ≤ p_s.weightedTotalDegree ![2, 1]`
  (`lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le`), and locally on
  an open neighborhood of `s = 0` (`exists_isOpen_zero_mem_lojasiewiczInfExponent_le`).
-/

public section

namespace Papers.arxiv_2401_12523

open MvPolynomial PaperLib
open scoped Topology

section LojasiewiczNagata

private lemma weightedTotalDegree_X {R σ : Type*} [CommSemiring R] [Nontrivial R]
    (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R).weightedTotalDegree w = w i := by
  have hhom : (X i : MvPolynomial σ R).IsWeightedHomogeneous w (w i) :=
    MvPolynomial.isWeightedHomogeneous_X R w i
  have hne : (X i : MvPolynomial σ R) ≠ 0 := MvPolynomial.X_ne_zero i
  exact WithBot.coe_injective
    ((MvPolynomial.weightedTotalDegree_coe w (X i) hne).symm.trans
      (hhom.weighted_total_degree hne))

private lemma weightedTotalDegree_C_mul_X {R σ : Type*} [CommSemiring R]
    (w : σ → ℕ) {c : R} (hc : c ≠ 0) (i : σ) :
    (MvPolynomial.C c * X i : MvPolynomial σ R).weightedTotalDegree w = w i := by
  classical
  have hhom : (MvPolynomial.C c * X i : MvPolynomial σ R).IsWeightedHomogeneous w (w i) := by
    simpa using (MvPolynomial.isWeightedHomogeneous_C w c).mul
      (MvPolynomial.isWeightedHomogeneous_X R w i)
  have hne : (MvPolynomial.C c * X i : MvPolynomial σ R) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i 1)) h0
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact hc hcoeff
  exact WithBot.coe_injective
    ((MvPolynomial.weightedTotalDegree_coe w _ hne).symm.trans (hhom.weighted_total_degree hne))

/-- Exact global Łojasiewicz exponent at infinity for any Nagata polynomial automorphism
associated to `φ = p(X 0 * X 2 + X 1 ^ 2, X 2)` over a nontrivially normed field `K`:
`L_∞(nagataMap φ) = (2 * φ.totalDegree + 1)⁻¹`. -/
theorem lojasiewiczInfExponent_nagataMap {K : Type*} [NontriviallyNormedField K]
    (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap
          (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) =
      ((2 * (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p).totalDegree + 1 :
          ℕ) : ℝ)⁻¹ := by
  rw [MvPolynomial.lojasiewiczInfExponent_eq_inv_polyMapDeg_of_isPolyInverse
    (isPolyInverse_nagataMap_of_eq_aeval p), polyMapDeg_nagataInvMap]

/-- Weighted-degree formula for the global Łojasiewicz exponent at infinity of a Nagata polynomial
automorphism associated to `φ = p(X 0 * X 2 + X 1 ^ 2, X 2)`:
`L_∞(nagataMap φ) = (2 * p.weightedTotalDegree ![2, 1] + 1)⁻¹`. -/
theorem lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree {K : Type*}
    [NontriviallyNormedField K] (p : MvPolynomial (Fin 2) K) :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap
          (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) =
      ((2 * p.weightedTotalDegree ![2, 1] + 1 : ℕ) : ℝ)⁻¹ := by
  rw [lojasiewiczInfExponent_nagataMap, totalDegree_aeval_nagataCoords]

/-- Specialization to `p = X 0`: the Nagata automorphism induced by `X 0 * X 2 + X 1 ^ 2` has
global Łojasiewicz exponent at infinity equal to `1 / 5`. -/
theorem lojasiewiczInfExponent_nagataMap_X_zero {K : Type*} [NontriviallyNormedField K] :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap
          (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (X 0 : MvPolynomial (Fin 2) K))) =
      (5 : ℝ)⁻¹ := by
  rw [lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree, weightedTotalDegree_X]
  norm_num

/-- The classical Nagata automorphism `classicalNagataMap` over any nontrivially normed field `K`
has global Łojasiewicz exponent at infinity equal to `1 / 5`. -/
theorem lojasiewiczInfExponent_classicalNagataMap {K : Type*} [NontriviallyNormedField K] :
    MvPolynomial.lojasiewiczInfExponent (classicalNagataMap : Fin 3 → MvPolynomial (Fin 3) K) =
      (5 : ℝ)⁻¹ := by
  rw [classicalNagataMap_def, classicalNagataPhi_eq_aeval, lojasiewiczInfExponent_nagataMap_X_zero]

/-- For every `n : ℕ`, the power-family Nagata automorphism associated to
`(X 0 * X 2 + X 1 ^ 2) ^ n` has global Łojasiewicz exponent at infinity equal to
`(4 * n + 1)⁻¹`. -/
theorem lojasiewiczInfExponent_nagataMap_X_zero_pow {K : Type*} [NontriviallyNormedField K]
    (n : ℕ) :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap
          (MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            ((X 0 : MvPolynomial (Fin 2) K) ^ n))) =
      ((4 * n + 1 : ℕ) : ℝ)⁻¹ := by
  have hhom : ((X 0 : MvPolynomial (Fin 2) K) ^ n).IsWeightedHomogeneous ![2, 1] (2 * n) := by
    convert (MvPolynomial.isWeightedHomogeneous_X K ![2, 1] 0).pow n using 1
    simp [smul_eq_mul, mul_comm]
  have hne : (X 0 : MvPolynomial (Fin 2) K) ^ n ≠ 0 :=
    pow_ne_zero n (MvPolynomial.X_ne_zero 0)
  have hdeg : ((X 0 : MvPolynomial (Fin 2) K) ^ n).weightedTotalDegree ![2, 1] = 2 * n :=
    WithBot.coe_injective
      ((MvPolynomial.weightedTotalDegree_coe ![2, 1] _ hne).symm.trans
        (hhom.weighted_total_degree hne))
  rw [lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree, hdeg]
  congr 1
  norm_num
  ring

/-- For nonzero `r : K`, the Bass-type Nagata automorphism `nagataMap (bassNagataPhi r)` has
global Łojasiewicz exponent at infinity equal to `1 / 5`. -/
theorem lojasiewiczInfExponent_bassNagataMap_of_ne_zero {K : Type*} [NontriviallyNormedField K]
    {r : K} (hr : r ≠ 0) :
    MvPolynomial.lojasiewiczInfExponent (nagataMap (bassNagataPhi r)) = (5 : ℝ)⁻¹ := by
  rw [bassNagataPhi_eq_aeval, lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree,
    weightedTotalDegree_C_mul_X ![2, 1] hr 0]
  norm_num

/-- At `r = 0`, `nagataMap (bassNagataPhi 0)` is the identity map and has global Łojasiewicz
exponent at infinity equal to `1`. -/
theorem lojasiewiczInfExponent_bassNagataMap_zero {K : Type*} [NontriviallyNormedField K] :
    MvPolynomial.lojasiewiczInfExponent (nagataMap (bassNagataPhi (0 : K))) = 1 := by
  rw [bassNagataPhi_zero, nagataMap_zero_eq_X, MvPolynomial.lojasiewiczInfExponent_X]

end LojasiewiczNagata

section PolynomialDeformation

/-- Evaluation of a polynomial deformation `H : MvPolynomial (Fin (m + n)) K` at parameter vector
`s : Fin n → K`, yielding the deformed polynomial `p_s(t) = H(t, s)` in `MvPolynomial (Fin m) K`.
-/
@[expose]
noncomputable def polyDeformEval {K : Type*} [CommSemiring K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) : MvPolynomial (Fin m) K :=
  MvPolynomial.aeval
    (Fin.append (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
      (fun j ↦ MvPolynomial.C (s j)))
    H

/-- Definitional expansion of `polyDeformEval`. -/
theorem polyDeformEval_def {K : Type*} [CommSemiring K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval H s =
      MvPolynomial.aeval
        (Fin.append (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
          (fun j ↦ MvPolynomial.C (s j)))
        H := rfl

/-- Evaluating a constant polynomial under `polyDeformEval` preserves the constant. -/
@[simp]
theorem polyDeformEval_C {K : Type*} [CommSemiring K] {m n : ℕ} (a : K) (s : Fin n → K) :
    polyDeformEval (MvPolynomial.C a : MvPolynomial (Fin (m + n)) K) s = MvPolynomial.C a := by
  simp [polyDeformEval_def]

/-- Evaluating a spatial variable `X (Fin.castAdd n i)` under `polyDeformEval` returns `X i`. -/
@[simp]
theorem polyDeformEval_X_castAdd {K : Type*} [CommSemiring K] {m n : ℕ}
    (i : Fin m) (s : Fin n → K) :
    polyDeformEval (X (Fin.castAdd n i) : MvPolynomial (Fin (m + n)) K) s = X i := by
  simp [polyDeformEval_def]

/-- Evaluating a deformation parameter variable `X (Fin.natAdd m j)` under `polyDeformEval`
returns `C (s j)`. -/
@[simp]
theorem polyDeformEval_X_natAdd {K : Type*} [CommSemiring K] {m n : ℕ}
    (j : Fin n) (s : Fin n → K) :
    polyDeformEval (X (Fin.natAdd m j) : MvPolynomial (Fin (m + n)) K) s =
      MvPolynomial.C (s j) := by
  simp [polyDeformEval_def]

/-- Evaluating an arbitrary variable `X l` under `polyDeformEval`. -/
theorem polyDeformEval_X {K : Type*} [CommSemiring K] {m n : ℕ}
    (l : Fin (m + n)) (s : Fin n → K) :
    polyDeformEval (X l : MvPolynomial (Fin (m + n)) K) s =
      Fin.append (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
        (fun j ↦ MvPolynomial.C (s j)) l := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` maps `0` to `0`. -/
@[simp]
theorem polyDeformEval_zero {K : Type*} [CommSemiring K] {m n : ℕ} (s : Fin n → K) :
    polyDeformEval (0 : MvPolynomial (Fin (m + n)) K) s = 0 := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` maps `1` to `1`. -/
@[simp]
theorem polyDeformEval_one {K : Type*} [CommSemiring K] {m n : ℕ} (s : Fin n → K) :
    polyDeformEval (1 : MvPolynomial (Fin (m + n)) K) s = 1 := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` distributes over addition. -/
@[simp]
theorem polyDeformEval_add {K : Type*} [CommSemiring K] {m n : ℕ}
    (H₁ H₂ : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval (H₁ + H₂) s = polyDeformEval H₁ s + polyDeformEval H₂ s := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` distributes over multiplication. -/
@[simp]
theorem polyDeformEval_mul {K : Type*} [CommSemiring K] {m n : ℕ}
    (H₁ H₂ : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval (H₁ * H₂) s = polyDeformEval H₁ s * polyDeformEval H₂ s := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` commutes with natural-number powers. -/
@[simp]
theorem polyDeformEval_pow {K : Type*} [CommSemiring K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (k : ℕ) (s : Fin n → K) :
    polyDeformEval (H ^ k) s = polyDeformEval H s ^ k := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` commutes with negation over a commutative ring. -/
@[simp]
theorem polyDeformEval_neg {K : Type*} [CommRing K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval (-H) s = -polyDeformEval H s := by
  simp [polyDeformEval_def]

/-- `polyDeformEval` distributes over subtraction over a commutative ring. -/
@[simp]
theorem polyDeformEval_sub {K : Type*} [CommRing K] {m n : ℕ}
    (H₁ H₂ : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval (H₁ - H₂) s = polyDeformEval H₁ s - polyDeformEval H₂ s := by
  simp [polyDeformEval_def]

/-- A polynomial `H : MvPolynomial (Fin (m + n)) K` is a polynomial deformation of
`p : MvPolynomial (Fin m) K` if `polyDeformEval H 0 = p`. -/
def IsPolyDeformation {K : Type*} [CommSemiring K] {m n : ℕ}
    (p : MvPolynomial (Fin m) K) (H : MvPolynomial (Fin (m + n)) K) : Prop :=
  polyDeformEval H 0 = p

/-- Characterization of `IsPolyDeformation` as `polyDeformEval H 0 = p`. -/
theorem isPolyDeformation_iff {K : Type*} [CommSemiring K] {m n : ℕ}
    (p : MvPolynomial (Fin m) K) (H : MvPolynomial (Fin (m + n)) K) :
    IsPolyDeformation p H ↔ polyDeformEval H 0 = p := Iff.rfl

end PolynomialDeformation

section CorollaryTwoCounterexamples

/-- Counterexample polynomial deformation `(1 - X 2) * X 0` in `MvPolynomial (Fin (2 + 1)) K`. -/
@[expose]
noncomputable def cor2CounterexampleH {K : Type*} [CommRing K] : MvPolynomial (Fin (2 + 1)) K :=
  (1 - X 2) * X 0

/-- Definitional expansion of `cor2CounterexampleH`. -/
theorem cor2CounterexampleH_def {K : Type*} [CommRing K] :
    (cor2CounterexampleH : MvPolynomial (Fin (2 + 1)) K) = (1 - X 2) * X 0 := rfl

/-- Base polynomial `X 0` in `MvPolynomial (Fin 2) K` for `cor2CounterexampleH`. -/
@[expose]
noncomputable def cor2CounterexampleP {K : Type*} [CommRing K] : MvPolynomial (Fin 2) K :=
  X 0

/-- Definitional expansion of `cor2CounterexampleP`. -/
theorem cor2CounterexampleP_def {K : Type*} [CommRing K] :
    (cor2CounterexampleP : MvPolynomial (Fin 2) K) = X 0 := rfl

/-- `cor2CounterexampleH` is a polynomial deformation of `cor2CounterexampleP`. -/
theorem isPolyDeformation_cor2Counterexample {K : Type*} [CommRing K] :
    IsPolyDeformation (cor2CounterexampleP : MvPolynomial (Fin 2) K) cor2CounterexampleH := by
  rw [isPolyDeformation_iff, cor2CounterexampleH_def, cor2CounterexampleP_def]
  have hx0 : (X (0 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 0) := rfl
  have hx2 : (X (2 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.natAdd 2 0) := rfl
  rw [hx0, hx2]
  simp only [polyDeformEval_mul, polyDeformEval_sub, polyDeformEval_one, polyDeformEval_X_castAdd,
    polyDeformEval_X_natAdd, Pi.zero_apply, map_zero, sub_zero, one_mul]

/-- Evaluating `cor2CounterexampleH` at parameter `s = ![1]` gives `0`. -/
@[simp]
theorem polyDeformEval_cor2CounterexampleH_one {K : Type*} [CommRing K] :
    polyDeformEval (cor2CounterexampleH : MvPolynomial (Fin (2 + 1)) K) ![1] = 0 := by
  rw [cor2CounterexampleH_def]
  have hx0 : (X (0 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 0) := rfl
  have hx2 : (X (2 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.natAdd 2 0) := rfl
  rw [hx0, hx2]
  simp only [polyDeformEval_mul, polyDeformEval_sub, polyDeformEval_one, polyDeformEval_X_castAdd,
    polyDeformEval_X_natAdd, Matrix.cons_val_fin_one, map_one, sub_self, zero_mul]

/-- At `s = ![1]`, the deformation `cor2CounterexampleH` of `cor2CounterexampleP` exhibits a strict
increase of the global Łojasiewicz exponent at infinity from `1 / 5` to `1`. -/
theorem cor2_counterexample_at_one {K : Type*} [NontriviallyNormedField K] :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (cor2CounterexampleP : MvPolynomial (Fin 2) K))) = (5 : ℝ)⁻¹ ∧
      MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (polyDeformEval (cor2CounterexampleH : MvPolynomial (Fin (2 + 1)) K) ![1]))) = 1 ∧
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (cor2CounterexampleP : MvPolynomial (Fin 2) K))) <
        MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval (cor2CounterexampleH : MvPolynomial (Fin (2 + 1)) K) ![1]))) := by
  have h0 :
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (cor2CounterexampleP : MvPolynomial (Fin 2) K))) = (5 : ℝ)⁻¹ := by
    rw [cor2CounterexampleP_def, lojasiewiczInfExponent_nagataMap_X_zero]
  have h1 :
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval (cor2CounterexampleH : MvPolynomial (Fin (2 + 1)) K) ![1]))) = 1 := by
    rw [polyDeformEval_cor2CounterexampleH_one, map_zero, nagataMap_zero_eq_X,
      MvPolynomial.lojasiewiczInfExponent_X]
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  norm_num

/-- The global upper semicontinuity inequality `L_∞(f_s, g_s, h_s) ≤ L_∞(f, g, h)` does not hold
for arbitrary polynomial deformations and arbitrary parameters `s` over a nontrivially normed
field `K`. -/
theorem not_forall_polyDeformation_lojasiewiczInfExponent_le {K : Type*}
    [NontriviallyNormedField K] :
    ¬ ∀ (p : MvPolynomial (Fin 2) K) (H : MvPolynomial (Fin (2 + 1)) K) (s : Fin 1 → K),
      IsPolyDeformation p H →
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval H s))) ≤
        MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) := by
  intro hall
  have hle := hall cor2CounterexampleP cor2CounterexampleH ![1]
    isPolyDeformation_cor2Counterexample
  exact cor2_counterexample_at_one.2.2.not_ge hle

/-- Alternative counterexample deformation `(1 - X 2) * X 0 ^ 2 + X 1` whose specialization at
`s = ![1]` remains nonzero. -/
@[expose]
noncomputable def cor2CounterexampleAltH {K : Type*} [CommRing K] : MvPolynomial (Fin (2 + 1)) K :=
  (1 - X 2) * X 0 ^ 2 + X 1

/-- Definitional expansion of `cor2CounterexampleAltH`. -/
theorem cor2CounterexampleAltH_def {K : Type*} [CommRing K] :
    (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) = (1 - X 2) * X 0 ^ 2 + X 1 := rfl

/-- Base polynomial `X 0 ^ 2 + X 1` in `MvPolynomial (Fin 2) K` for `cor2CounterexampleAltH`. -/
@[expose]
noncomputable def cor2CounterexampleAltP {K : Type*} [CommRing K] : MvPolynomial (Fin 2) K :=
  X 0 ^ 2 + X 1

/-- Definitional expansion of `cor2CounterexampleAltP`. -/
theorem cor2CounterexampleAltP_def {K : Type*} [CommRing K] :
    (cor2CounterexampleAltP : MvPolynomial (Fin 2) K) = X 0 ^ 2 + X 1 := rfl

/-- `cor2CounterexampleAltH` is a polynomial deformation of `cor2CounterexampleAltP`. -/
theorem isPolyDeformation_cor2CounterexampleAlt {K : Type*} [CommRing K] :
    IsPolyDeformation (cor2CounterexampleAltP : MvPolynomial (Fin 2) K)
      cor2CounterexampleAltH := by
  rw [isPolyDeformation_iff, cor2CounterexampleAltH_def, cor2CounterexampleAltP_def]
  have hx0 : (X (0 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 0) := rfl
  have hx1 : (X (1 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 1) := rfl
  have hx2 : (X (2 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.natAdd 2 0) := rfl
  rw [hx0, hx1, hx2]
  simp only [polyDeformEval_add, polyDeformEval_mul, polyDeformEval_sub, polyDeformEval_one,
    polyDeformEval_pow, polyDeformEval_X_castAdd, polyDeformEval_X_natAdd, Pi.zero_apply, map_zero,
    sub_zero, one_mul]

/-- Evaluating `cor2CounterexampleAltH` at parameter `s = ![1]` yields `X 1`. -/
@[simp]
theorem polyDeformEval_cor2CounterexampleAltH_one {K : Type*} [CommRing K] :
    polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1] = X 1 := by
  rw [cor2CounterexampleAltH_def]
  have hx0 : (X (0 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 0) := rfl
  have hx1 : (X (1 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.castAdd 1 1) := rfl
  have hx2 : (X (2 : Fin (2 + 1)) : MvPolynomial (Fin (2 + 1)) K) = X (Fin.natAdd 2 0) := rfl
  rw [hx0, hx1, hx2]
  simp only [polyDeformEval_add, polyDeformEval_mul, polyDeformEval_sub, polyDeformEval_one,
    polyDeformEval_pow, polyDeformEval_X_castAdd, polyDeformEval_X_natAdd, Matrix.cons_val_fin_one,
    map_one, sub_self, zero_mul, zero_add]

/-- Even when the deformed parameter polynomial `φ₁` is nonzero (`φ₁ = X 2 ≠ 0`),
`cor2CounterexampleAltH` at `s = ![1]` satisfies `L_∞(nagataMap φ) = 1 / 9 < 1 / 3 =
L_∞(nagataMap φ₁)`. -/
theorem cor2_counterexampleAlt_at_one {K : Type*} [NontriviallyNormedField K] :
    MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
        (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]) = X 2 ∧
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
        (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]) ≠ 0 ∧
      MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (cor2CounterexampleAltP : MvPolynomial (Fin 2) K))) = (9 : ℝ)⁻¹ ∧
      MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]))) =
        (3 : ℝ)⁻¹ ∧
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (cor2CounterexampleAltP : MvPolynomial (Fin 2) K))) <
        MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]))) := by
  have hφ1 :
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
        (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]) = X 2 := by
    rw [polyDeformEval_cor2CounterexampleAltH_one]
    simp
  have hφ1_ne :
      MvPolynomial.aeval (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
        (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]) ≠ 0 := by
    rw [hφ1]
    exact MvPolynomial.X_ne_zero 2
  have hdeg0 :
      (cor2CounterexampleAltP : MvPolynomial (Fin 2) K).weightedTotalDegree ![2, 1] = 4 := by
    have hx0sq : (X 0 ^ 2 : MvPolynomial (Fin 2) K).IsWeightedHomogeneous ![2, 1] 4 := by
      convert (MvPolynomial.isWeightedHomogeneous_X K ![2, 1] 0).pow 2
      decide
    have hx0sq_ne : (X 0 ^ 2 : MvPolynomial (Fin 2) K) ≠ 0 :=
      pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
    have hd0 : (X 0 ^ 2 : MvPolynomial (Fin 2) K).weightedTotalDegree ![2, 1] = 4 :=
      WithBot.coe_injective
        ((MvPolynomial.weightedTotalDegree_coe ![2, 1] _ hx0sq_ne).symm.trans
          (hx0sq.weighted_total_degree hx0sq_ne))
    have hd1 : (X 1 : MvPolynomial (Fin 2) K).weightedTotalDegree ![2, 1] = 1 := by
      simpa using weightedTotalDegree_X (R := K) ![2, 1] 1
    have hlt : (X 1 : MvPolynomial (Fin 2) K).weightedTotalDegree ![2, 1] <
        (X 0 ^ 2 : MvPolynomial (Fin 2) K).weightedTotalDegree ![2, 1] := by
      rw [hd0, hd1]
      omega
    rw [cor2CounterexampleAltP_def, ← MvPolynomial.weightedTotalDegree_weightInitialForm ![2, 1],
      MvPolynomial.weightInitialForm_add_of_gt ![2, 1] hlt, hx0sq.weightInitialForm, hd0]
  have hL0 :
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (cor2CounterexampleAltP : MvPolynomial (Fin 2) K))) = (9 : ℝ)⁻¹ := by
    rw [lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree, hdeg0]
    norm_num
  have hL1 :
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval (cor2CounterexampleAltH : MvPolynomial (Fin (2 + 1)) K) ![1]))) =
        (3 : ℝ)⁻¹ := by
    rw [polyDeformEval_cor2CounterexampleAltH_one,
      lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree, weightedTotalDegree_X]
    norm_num
  refine ⟨hφ1, hφ1_ne, hL0, hL1, ?_⟩
  rw [hL0, hL1]
  norm_num

end CorollaryTwoCounterexamples

section CorollaryTwoRepaired

private lemma weightedTotalDegree_le_of_weightedTotalDegree_le_support_coeff {K : Type*}
    [CommSemiring K] {n : ℕ} {p : MvPolynomial (Fin 2) K}
    {H : MvPolynomial (Fin (2 + n)) K} {s : Fin n → K}
    (hk : ∃ k : Fin 2 →₀ ℕ,
      Finsupp.weight ![2, 1] k = p.weightedTotalDegree ![2, 1] ∧
        (polyDeformEval H s).coeff k ≠ 0) :
    p.weightedTotalDegree ![2, 1] ≤ (polyDeformEval H s).weightedTotalDegree ![2, 1] := by
  obtain ⟨k, hwk, hcoeff⟩ := hk
  rw [← hwk]
  exact MvPolynomial.le_weightedTotalDegree ![2, 1] (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- Repaired global deformation inequality under weighted-degree non-drop: if
`p.weightedTotalDegree ![2, 1] ≤ (polyDeformEval H s).weightedTotalDegree ![2, 1]`, then the
global Łojasiewicz exponent at infinity of the deformed Nagata automorphism does not exceed that
of the undeformed Nagata automorphism. -/
theorem lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le
    {K : Type*} [NontriviallyNormedField K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} {H : MvPolynomial (Fin (2 + n)) K} {s : Fin n → K}
    (hdeg : p.weightedTotalDegree ![2, 1] ≤ (polyDeformEval H s).weightedTotalDegree ![2, 1]) :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (polyDeformEval H s))) ≤
      MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) := by
  rw [lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree,
    lojasiewiczInfExponent_nagataMap_eq_weightedTotalDegree]
  have hpos : (0 : ℝ) < (2 * p.weightedTotalDegree ![2, 1] + 1 : ℕ) := by positivity
  have hle : ((2 * p.weightedTotalDegree ![2, 1] + 1 : ℕ) : ℝ) ≤
      (2 * (polyDeformEval H s).weightedTotalDegree ![2, 1] + 1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdeg) 1
  exact inv_anti₀ hpos hle

/-- Repaired deformation inequality under support inclusion
`p.support ⊆ (polyDeformEval H s).support`. -/
theorem lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_support_subset
    {K : Type*} [NontriviallyNormedField K] {n : ℕ}
    {p : MvPolynomial (Fin 2) K} {H : MvPolynomial (Fin (2 + n)) K} {s : Fin n → K}
    (hsupp : p.support ⊆ (polyDeformEval H s).support) :
    MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
          (polyDeformEval H s))) ≤
      MvPolynomial.lojasiewiczInfExponent
        (nagataMap (MvPolynomial.aeval
          (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) := by
  refine lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le ?_
  by_cases hp : p = 0
  · simp [hp, MvPolynomial.weightedTotalDegree_zero]
  have hne : MvPolynomial.weightInitialForm ![2, 1] p ≠ 0 :=
    (MvPolynomial.weightInitialForm_eq_zero_iff ![2, 1] p).not.mpr hp
  obtain ⟨k, hk⟩ := MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.support_weightInitialForm, Finset.mem_filter] at hk
  exact weightedTotalDegree_le_of_weightedTotalDegree_le_support_coeff
    ⟨k, hk.2, MvPolynomial.mem_support_iff.mp (hsupp hk.1)⟩

private lemma polyDeformEval_eq_map_sumAlgEquiv {K : Type*} [CommSemiring K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (s : Fin n → K) :
    polyDeformEval H s =
      MvPolynomial.map (MvPolynomial.eval s)
        (MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)
          (MvPolynomial.rename finSumFinEquiv.symm H)) := by
  let lhs : MvPolynomial (Fin (m + n)) K →+* MvPolynomial (Fin m) K :=
    (MvPolynomial.aeval
      (Fin.append (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
        (fun j ↦ MvPolynomial.C (s j)))).toRingHom
  let rhs : MvPolynomial (Fin (m + n)) K →+* MvPolynomial (Fin m) K :=
    ((MvPolynomial.map (MvPolynomial.eval s)).comp
      (MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)).toAlgHom.toRingHom).comp
      (MvPolynomial.rename (R := K) finSumFinEquiv.symm).toRingHom
  change lhs H = rhs H
  refine RingHom.congr_fun ?_ H
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun l ↦ ?_)
  · simp [lhs, rhs, MvPolynomial.algebraMap_eq]
  · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective l
    rcases y with i | j
    · simp [lhs, rhs, finSumFinEquiv_apply_left]
    · simp [lhs, rhs, finSumFinEquiv_apply_right]

private lemma continuous_coeff_polyDeformEval {K : Type*} [TopologicalSpace K]
    [CommSemiring K] [IsTopologicalSemiring K] {m n : ℕ}
    (H : MvPolynomial (Fin (m + n)) K) (k : Fin m →₀ ℕ) :
    Continuous (fun s : Fin n → K ↦ (polyDeformEval H s).coeff k) := by
  let Q : MvPolynomial (Fin m) (MvPolynomial (Fin n) K) :=
    MvPolynomial.sumAlgEquiv K (Fin m) (Fin n) (MvPolynomial.rename finSumFinEquiv.symm H)
  have heq : (fun s : Fin n → K ↦ (polyDeformEval H s).coeff k) =
      fun s : Fin n → K ↦ MvPolynomial.eval s (Q.coeff k) := by
    ext s
    rw [polyDeformEval_eq_map_sumAlgEquiv, MvPolynomial.coeff_map]
  rw [heq]
  exact MvPolynomial.continuous_eval (Q.coeff k)

/-- Local upper semicontinuity near `s = 0`: if `H` is a polynomial deformation of `p`, then
there exists an open neighborhood `U` of `0 : Fin n → K` such that for every `s ∈ U`, the global
Łojasiewicz exponent at infinity of the deformed Nagata automorphism is at most that of the
undeformed Nagata automorphism. -/
theorem exists_isOpen_zero_mem_lojasiewiczInfExponent_le {K : Type*} [NontriviallyNormedField K]
    {n : ℕ} {p : MvPolynomial (Fin 2) K} {H : MvPolynomial (Fin (2 + n)) K}
    (hdef : IsPolyDeformation p H) :
    ∃ U : Set (Fin n → K), IsOpen U ∧ (0 : Fin n → K) ∈ U ∧
      ∀ s ∈ U,
        MvPolynomial.lojasiewiczInfExponent
            (nagataMap (MvPolynomial.aeval
              (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
              (polyDeformEval H s))) ≤
          MvPolynomial.lojasiewiczInfExponent
            (nagataMap (MvPolynomial.aeval
              (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) := by
  by_cases hp : p = 0
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun s _ ↦ ?_⟩
    refine lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le ?_
    simp [hp, MvPolynomial.weightedTotalDegree_zero]
  have hne : MvPolynomial.weightInitialForm ![2, 1] p ≠ 0 :=
    (MvPolynomial.weightInitialForm_eq_zero_iff ![2, 1] p).not.mpr hp
  obtain ⟨k, hk⟩ := MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.support_weightInitialForm, Finset.mem_filter] at hk
  let U : Set (Fin n → K) := {s | (polyDeformEval H s).coeff k ≠ 0}
  refine ⟨U, ?_, ?_, fun s hs ↦ ?_⟩
  · exact (isClosed_singleton (x := (0 : K))).isOpen_compl.preimage
      (continuous_coeff_polyDeformEval H k)
  · have hp0 : (polyDeformEval H 0).coeff k = p.coeff k := by
      rw [(isPolyDeformation_iff p H).mp hdef]
    simpa [U, hp0] using MvPolynomial.mem_support_iff.mp hk.1
  · exact lojasiewiczInfExponent_nagataMap_polyDeformEval_le_of_weightedTotalDegree_le
      (weightedTotalDegree_le_of_weightedTotalDegree_le_support_coeff ⟨k, hk.2, hs⟩)

/-- Filter-neighborhood formulation of local upper semicontinuity near `s = 0`: for any polynomial
deformation `H` of `p`, the global Łojasiewicz exponent inequality holds eventually along `𝓝 0`. -/
theorem eventually_lojasiewiczInfExponent_nagataMap_polyDeformEval_le {K : Type*}
    [NontriviallyNormedField K] {n : ℕ} {p : MvPolynomial (Fin 2) K}
    {H : MvPolynomial (Fin (2 + n)) K} (hdef : IsPolyDeformation p H) :
    ∀ᶠ s in 𝓝 (0 : Fin n → K),
      MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K)
            (polyDeformEval H s))) ≤
        MvPolynomial.lojasiewiczInfExponent
          (nagataMap (MvPolynomial.aeval
            (![X 0 * X 2 + X 1 ^ 2, X 2] : Fin 2 → MvPolynomial (Fin 3) K) p)) := by
  obtain ⟨U, hUopen, hU0, hUle⟩ := exists_isOpen_zero_mem_lojasiewiczInfExponent_le hdef
  exact Filter.eventually_of_mem (hUopen.mem_nhds hU0) hUle

end CorollaryTwoRepaired

end Papers.arxiv_2401_12523
