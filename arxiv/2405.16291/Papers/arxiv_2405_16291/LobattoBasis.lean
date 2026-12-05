module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Lobatto-Galerkin Basis, Reference Mappings, and 1D Spectral Matrices

Formalizes the 1D Legendre-Lobatto spectral-Galerkin foundations for `arXiv:2405.16291v1`,
Section 3, under standard Lean axioms:

1. **Affine reference-to-physical coordinate maps**: `refJacobian`, `refCenter`, `refBeta`,
   `refToPhys`, `physToRef`, endpoint identities, derivatives, and bijectivity.
2. **Real Legendre and Lobatto basis polynomials**: `legendreReal`, `lobattoCoeff`, `lobattoPoly`,
   exact endpoint evaluations at $\pm 1$, derivative identities, linear independence of
   $\{\phi_0, \dots, \phi_N\}$, and `lobattoSpace N = Polynomial.degreeLE ℝ N` for $N \ge 1$.
3. **Genuine $L^2(-1, 1)$ Lobatto mass and stiffness matrices**: `lobattoMassMatrix` and
   `lobattoStiffnessMatrix`, unified closed-form rewrite theorems (`lobattoStiffnessMatrix_eq`,
   `lobattoMassMatrix_boundary_eq`, `lobattoMassMatrix_of_two_le`), symmetry, and explicit $N=4$
   counterexamples to the omitted off-diagonal mass denominator factors.
4. **Complex matrix lifts, boundary projectors, and rank-1 decompositions**:
   `lobattoMassMatrixC`, `lobattoStiffnessMatrixC`, `lobattoBoundaryProj`, `lobattoBoundaryProjC`,
   symmetry, Hermitian symmetry, positive semidefiniteness, idempotency, row/column masking, and
   rank-1 `Matrix.vecMulVec` boundary outer-product decompositions.

## Source correspondence

- `fse2d_sq_lb_v1.tex`, Section 3 (`\label{sec:variational-prelim}`,
  lines 833--970) and Remarks 1, 3, and 4 (lines 1217--1238, 1658--1677, 2414--2426): reference
  domain mappings, Lobatto polynomial basis and $\mathsf{P}_N$, 1D stiffness and mass matrices,
  boundary projector $\Lambda_p$, and rank-1 outer-product boundary evaluations.

## Formalization Notes

- In `arXiv:2405.16291v1`, Section 3, Display `\eqref{eq:sys-mat-1d}` (lines 875--881), the
  off-diagonal Lobatto mass matrix entries $\mathfrak{m}_{jk} = (\phi_j, \phi_k)_{\mathbb{I}}$ for
  $j, k \ge 2$ omit the Legendre $L^2$-norm denominator factors $2k - 3$ (for $j = k - 2$) and
  $2k + 1$ (for $j = k + 2$), proved in `lobattoMassMatrix_sub_two_of_two_le`,
  `lobattoMassMatrix_add_two_of_two_le`, and `lobattoMassMatrix_of_two_le`, with explicit $N = 4$
  counterexamples `lobattoMassMatrix_two_four_ne_unscaled` and
  `lobattoMassMatrix_four_two_ne_unscaled`.
- In the display immediately following `\eqref{eq:sys-mat-1d}` (lines 884--889), the summary of
  remaining matrix entries omits the nonzero boundary-interior mass entries
  $\mathfrak{m}_{02} = \mathfrak{m}_{20} = \mathfrak{m}_{12} = \mathfrak{m}_{21} = -1/\sqrt{6}$,
  $\mathfrak{m}_{03} = \mathfrak{m}_{30} = 1/(3\sqrt{10})$, and
  $\mathfrak{m}_{13} = \mathfrak{m}_{31} = -1/(3\sqrt{10})$.
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib PaperLib.Polynomial Polynomial Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2405_16291

/-! ### 1. Affine Reference-to-Physical Coordinate Mapping -/

/-- Half-length Jacobian $J = \frac{1}{2}(x_{\max} - x_{\min})$ of the affine map from $(-1, 1)$
to $(x_{\min}, x_{\max})$. -/
def refJacobian (xMin xMax : ℝ) : ℝ :=
  (1 / 2) * (xMax - xMin)

/-- Definitional unfolding of `refJacobian`. -/
theorem refJacobian_def (xMin xMax : ℝ) :
    refJacobian xMin xMax = (1 / 2) * (xMax - xMin) := rfl

/-- Midpoint $\bar{x} = \frac{1}{2}(x_{\min} + x_{\max})$ of the physical interval
$(x_{\min}, x_{\max})$. -/
def refCenter (xMin xMax : ℝ) : ℝ :=
  (1 / 2) * (xMin + xMax)

/-- Definitional unfolding of `refCenter`. -/
theorem refCenter_def (xMin xMax : ℝ) :
    refCenter xMin xMax = (1 / 2) * (xMin + xMax) := rfl

/-- Inverse-square Jacobian metric coefficient $\beta = J^{-2}$ associated with
$(x_{\min}, x_{\max})$. -/
def refBeta (xMin xMax : ℝ) : ℝ :=
  (refJacobian xMin xMax) ^ (-2 : ℤ)

/-- Definitional unfolding of `refBeta`. -/
theorem refBeta_def (xMin xMax : ℝ) :
    refBeta xMin xMax = (refJacobian xMin xMax) ^ (-2 : ℤ) := rfl

/-- Equivalence of `refBeta` with `(refJacobian xMin xMax)⁻¹ ^ 2`. -/
theorem refBeta_eq_inv_sq (xMin xMax : ℝ) :
    refBeta xMin xMax = (refJacobian xMin xMax)⁻¹ ^ 2 := by
  rw [refBeta_def, zpow_neg, zpow_two, inv_pow, sq]

/-- Affine reference-to-physical coordinate map
$y \mapsto \frac{1}{2}(x_{\max} - x_{\min}) y + \frac{1}{2}(x_{\min} + x_{\max})$. -/
def refToPhys (xMin xMax y : ℝ) : ℝ :=
  (1 / 2) * (xMax - xMin) * y + (1 / 2) * (xMin + xMax)

/-- Definitional unfolding of `refToPhys`. -/
theorem refToPhys_def (xMin xMax y : ℝ) :
    refToPhys xMin xMax y = (1 / 2) * (xMax - xMin) * y + (1 / 2) * (xMin + xMax) := rfl

/-- Decomposition of `refToPhys` in terms of `refJacobian` and `refCenter`. -/
theorem refToPhys_eq_jacobian_mul_add_center (xMin xMax y : ℝ) :
    refToPhys xMin xMax y = refJacobian xMin xMax * y + refCenter xMin xMax := rfl

/-- Inverse physical-to-reference coordinate map $x \mapsto J^{-1}(x - \bar{x})$. -/
def physToRef (xMin xMax x : ℝ) : ℝ :=
  (refJacobian xMin xMax)⁻¹ * (x - refCenter xMin xMax)

/-- Definitional unfolding of `physToRef`. -/
theorem physToRef_def (xMin xMax x : ℝ) :
    physToRef xMin xMax x = (refJacobian xMin xMax)⁻¹ * (x - refCenter xMin xMax) := rfl

@[simp, grind =]
theorem refToPhys_neg_one (xMin xMax : ℝ) : refToPhys xMin xMax (-1) = xMin := by
  rw [refToPhys_def]; ring

@[simp, grind =]
theorem refToPhys_one (xMin xMax : ℝ) : refToPhys xMin xMax 1 = xMax := by
  rw [refToPhys_def]; ring

@[simp, grind =]
theorem refToPhys_zero (xMin xMax : ℝ) : refToPhys xMin xMax 0 = refCenter xMin xMax := by
  rw [refToPhys_def, refCenter_def]; ring

/-- When $x_{\min} < x_{\max}$, the Jacobian `refJacobian xMin xMax` is strictly positive. -/
theorem refJacobian_pos {xMin xMax : ℝ} (h : xMin < xMax) : 0 < refJacobian xMin xMax := by
  rw [refJacobian_def]; linarith

/-- When $x_{\min} < x_{\max}$, the Jacobian `refJacobian xMin xMax` is nonzero. -/
theorem refJacobian_ne_zero {xMin xMax : ℝ} (h : xMin < xMax) : refJacobian xMin xMax ≠ 0 :=
  (refJacobian_pos h).ne'

/-- When $x_{\min} < x_{\max}$, the metric factor `refBeta xMin xMax` is strictly positive. -/
theorem refBeta_pos {xMin xMax : ℝ} (h : xMin < xMax) : 0 < refBeta xMin xMax := by
  rw [refBeta_eq_inv_sq]; have hJ := refJacobian_pos h; positivity

/-- When $x_{\min} < x_{\max}$, $\sqrt{\beta} = J^{-1}$. -/
theorem sqrt_refBeta {xMin xMax : ℝ} (h : xMin < xMax) :
    Real.sqrt (refBeta xMin xMax) = (refJacobian xMin xMax)⁻¹ := by
  rw [refBeta_eq_inv_sq, Real.sqrt_sq (inv_nonneg.mpr (refJacobian_pos h).le)]

/-- Product identity $\sqrt{\beta_1 \beta_2} = (J_1 J_2)^{-1}$ for positive-length intervals. -/
theorem sqrt_refBeta_mul {xMin1 xMax1 xMin2 xMax2 : ℝ}
    (h1 : xMin1 < xMax1) (h2 : xMin2 < xMax2) :
    Real.sqrt (refBeta xMin1 xMax1 * refBeta xMin2 xMax2) =
      (refJacobian xMin1 xMax1 * refJacobian xMin2 xMax2)⁻¹ := by
  rw [Real.sqrt_mul (refBeta_pos h1).le, sqrt_refBeta h1, sqrt_refBeta h2, mul_inv_rev, mul_comm]

/-- Left-inverse property `physToRef (refToPhys y) = y` when $x_{\min} < x_{\max}$. -/
theorem physToRef_refToPhys {xMin xMax : ℝ} (h : xMin < xMax) (y : ℝ) :
    physToRef xMin xMax (refToPhys xMin xMax y) = y := by
  rw [physToRef_def, refToPhys_eq_jacobian_mul_add_center, add_sub_cancel_right, ← mul_assoc,
    inv_mul_cancel₀ (refJacobian_ne_zero h), one_mul]

/-- Right-inverse property `refToPhys (physToRef x) = x` when $x_{\min} < x_{\max}$. -/
theorem refToPhys_physToRef {xMin xMax : ℝ} (h : xMin < xMax) (x : ℝ) :
    refToPhys xMin xMax (physToRef xMin xMax x) = x := by
  rw [refToPhys_eq_jacobian_mul_add_center, physToRef_def, ← mul_assoc,
    mul_inv_cancel₀ (refJacobian_ne_zero h), one_mul, sub_add_cancel]

/-- Derivative of `refToPhys xMin xMax` at any point $y \in \mathbb{R}$ equals `refJacobian`. -/
theorem hasDerivAt_refToPhys (xMin xMax y : ℝ) :
    HasDerivAt (refToPhys xMin xMax) (refJacobian xMin xMax) y := by
  have heq : refToPhys xMin xMax = fun s ↦ refJacobian xMin xMax * s + refCenter xMin xMax := by
    ext s; exact refToPhys_eq_jacobian_mul_add_center xMin xMax s
  rw [heq]
  simpa using ((hasDerivAt_id y).const_mul (refJacobian xMin xMax)).add_const (refCenter xMin xMax)

/-- For $x_{\min} < x_{\max}$, `refToPhys xMin xMax` maps $(-1, 1)$ bijectively onto
$(x_{\min}, x_{\max})$. -/
theorem bijOn_refToPhys_Ioo {xMin xMax : ℝ} (h : xMin < xMax) :
    Set.BijOn (refToPhys xMin xMax) (Set.Ioo (-1 : ℝ) 1) (Set.Ioo xMin xMax) := by
  refine ⟨fun y hy ↦ ?_, fun y1 _ y2 _ heq ↦ ?_, fun x hx ↦ ⟨physToRef xMin xMax x, ?_, ?_⟩⟩
  · constructor <;> [nlinarith [hy.1, hy.2, refToPhys_def xMin xMax y];
      nlinarith [hy.1, hy.2, refToPhys_def xMin xMax y]]
  · have hsub := congrArg (physToRef xMin xMax) heq
    rwa [physToRef_refToPhys h, physToRef_refToPhys h] at hsub
  · rw [Set.mem_Ioo, physToRef_def, refCenter_def, refJacobian_def, inv_mul_eq_div]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith [hx.1]),
      (div_lt_iff₀ (by linarith)).mpr (by linarith [hx.2])⟩
  · exact refToPhys_physToRef h x

/-- For $x_{\min} < x_{\max}$, `refToPhys xMin xMax` maps $[-1, 1]$ bijectively onto
$[x_{\min}, x_{\max}]$. -/
theorem bijOn_refToPhys_Icc {xMin xMax : ℝ} (h : xMin < xMax) :
    Set.BijOn (refToPhys xMin xMax) (Set.Icc (-1 : ℝ) 1) (Set.Icc xMin xMax) := by
  refine ⟨fun y hy ↦ ?_, fun y1 _ y2 _ heq ↦ ?_, fun x hx ↦ ⟨physToRef xMin xMax x, ?_, ?_⟩⟩
  · constructor <;> [nlinarith [hy.1, hy.2, refToPhys_def xMin xMax y];
      nlinarith [hy.1, hy.2, refToPhys_def xMin xMax y]]
  · have hsub := congrArg (physToRef xMin xMax) heq
    rwa [physToRef_refToPhys h, physToRef_refToPhys h] at hsub
  · rw [Set.mem_Icc, physToRef_def, refCenter_def, refJacobian_def, inv_mul_eq_div]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith [hx.1]),
      (div_le_iff₀ (by linarith)).mpr (by linarith [hx.2])⟩
  · exact refToPhys_physToRef h x

/-! ### 2. Real Legendre and Lobatto Basis Polynomials and Spectral Space $\mathsf{P}_N$ -/

/-- Classical real Legendre polynomial $L_n \in \mathbb{R}[X]$ of degree $n$ on $[-1, 1]$. -/
def legendreReal (n : ℕ) : ℝ[X] :=
  (Polynomial.legendre n).map (algebraMap ℚ ℝ)

theorem legendreReal_def (n : ℕ) :
    legendreReal n = (Polynomial.legendre n).map (algebraMap ℚ ℝ) := rfl

@[simp, grind =]
theorem legendreReal_zero : legendreReal 0 = 1 := by
  rw [legendreReal_def, Polynomial.legendre_zero, Polynomial.map_one]

@[simp, grind =]
theorem legendreReal_one : legendreReal 1 = Polynomial.X := by
  rw [legendreReal_def, Polynomial.legendre_one, Polynomial.map_X]

/-- Explicit degree-$2$ real Legendre polynomial $L_2(X) = \frac{3}{2} X^2 - \frac{1}{2}$. -/
theorem legendreReal_two :
    legendreReal 2 = Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  rw [legendreReal_def, Polynomial.legendre_two]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_div₀, map_ofNat, map_one]

@[simp, grind =]
theorem legendreReal_eval_one (n : ℕ) : (legendreReal n).eval 1 = 1 := by
  rw [legendreReal_def, eval_map, ← aeval_def, aeval_one_legendre]

@[simp, grind =]
theorem legendreReal_eval_neg_one (n : ℕ) : (legendreReal n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [legendreReal_def, eval_map, ← aeval_def, aeval_neg_one_legendre]

@[simp]
theorem legendreReal_ne_zero (n : ℕ) : legendreReal n ≠ 0 := fun h ↦ by
  have h1 := legendreReal_eval_one n
  rw [h, eval_zero] at h1
  norm_num at h1

@[simp]
theorem natDegree_legendreReal (n : ℕ) : (legendreReal n).natDegree = n := by
  rw [legendreReal_def, Polynomial.natDegree_map_legendre]

@[simp]
theorem degree_legendreReal (n : ℕ) : (legendreReal n).degree = n := by
  rw [degree_eq_natDegree (legendreReal_ne_zero n), natDegree_legendreReal]

/-- Any polynomial of degree strictly less than $n$ is a linear combination of
`legendreReal 0, ..., legendreReal (n - 1)`. -/
theorem exists_eq_sum_legendreReal {p : ℝ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range n, Polynomial.C (c k) * legendreReal k := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by by_contra hne; rw [degree_eq_natDegree hne, Nat.cast_lt] at hp; omega
    exact ⟨fun _ ↦ 0, by simp [hp0]⟩
  | succ n ih =>
    by_cases hlt : p.degree < (n : WithBot ℕ)
    · obtain ⟨c, hc⟩ := ih hlt
      refine ⟨fun k ↦ if k < n then c k else 0, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      rw [hc]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = n := by
        rw [degree_eq_natDegree hp_ne] at hp hlt
        have h1 := Nat.cast_lt.mp hp
        have h2 : ¬ p.natDegree < n := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let α : ℝ := p.leadingCoeff / (legendreReal n).leadingCoeff
      let q : ℝ[X] := p - Polynomial.C α * legendreReal n
      have hq_deg : q.degree < (n : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hsub : q.natDegree ≤ n := (natDegree_sub_le _ _).trans
            (max_le hdeg.le ((natDegree_C_mul_le _ _).trans (natDegree_legendreReal n).le))
          have hne_deg : q.natDegree ≠ n := by
            intro hq_eq
            apply leadingCoeff_ne_zero.mpr hq0
            rw [leadingCoeff, hq_eq]
            simp only [q, coeff_sub, coeff_C_mul,
              show p.coeff n = p.leadingCoeff by rw [← hdeg, coeff_natDegree],
              show (legendreReal n).coeff n = (legendreReal n).leadingCoeff by
                rw [leadingCoeff, natDegree_legendreReal], α]
            have hlc : (legendreReal n).leadingCoeff ≠ 0 :=
              leadingCoeff_ne_zero.mpr (legendreReal_ne_zero n)
            field_simp [hlc]; ring
          rw [degree_eq_natDegree hq0, Nat.cast_lt]; omega
      obtain ⟨c, hc⟩ := ih hq_deg
      refine ⟨fun k ↦ if k < n then c k else α, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      have hsum : ∑ k ∈ Finset.range n, Polynomial.C (if k < n then c k else α) *
          legendreReal k = q := by
        rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      rw [hsum]; dsimp only [q]; abel

/-- $L^2(-1, 1)$ orthogonality and normalization of classical real Legendre polynomials. -/
theorem integral_legendreReal_mul (m k : ℕ) :
    ∫ y in (-1 : ℝ)..1, (legendreReal m).eval y * (legendreReal k).eval y =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  have hfun : (fun t : ℝ ↦ (legendreReal m).eval t * (legendreReal k).eval t) =
      fun t ↦ aeval t (Polynomial.legendre m) * aeval t (Polynomial.legendre k) := by
    ext t; simp only [legendreReal_def, eval_map, aeval_def]
  rw [hfun, Polynomial.integral_aeval_legendre_mul]
  split_ifs with hmk
  · subst hmk; rfl
  · rfl

/-- Telescoping derivative identity $L_{n+2}' - L_n' = (2n + 3) L_{n+1}$ in $\mathbb{R}[X]$. -/
theorem derivative_legendreReal_add_two_sub (n : ℕ) :
    (legendreReal (n + 2)).derivative - (legendreReal n).derivative =
      Polynomial.C (2 * (n : ℝ) + 3) * legendreReal (n + 1) := by
  have hq := congrArg (Polynomial.map (algebraMap ℚ ℝ))
    (Polynomial.derivative_legendre_add_two_sub_derivative_legendre n)
  simpa only [legendreReal_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_add, Polynomial.map_ofNat, Polynomial.map_natCast,
    Polynomial.derivative_map, map_add, map_mul, map_ofNat, map_natCast] using hq

/-- Normalization constant $c_k = \frac{1}{\sqrt{2(2k - 1)}}$ for interior Lobatto polynomials
($k \ge 2$). -/
def lobattoCoeff (k : ℕ) : ℝ :=
  1 / Real.sqrt (2 * (2 * (k : ℝ) - 1))

/-- Definitional unfolding of `lobattoCoeff`. -/
theorem lobattoCoeff_def (k : ℕ) :
    lobattoCoeff k = 1 / Real.sqrt (2 * (2 * (k : ℝ) - 1)) := rfl

/-- For $k \ge 1$, the Lobatto normalization constant $c_k$ is strictly positive. -/
theorem lobattoCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < lobattoCoeff k := by
  rw [lobattoCoeff_def]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have harg : 0 < 2 * (2 * (k : ℝ) - 1) := by linarith
  positivity

/-- For $k \ge 1$, `lobattoCoeff k` is nonzero. -/
theorem lobattoCoeff_ne_zero {k : ℕ} (hk : 1 ≤ k) : lobattoCoeff k ≠ 0 :=
  (lobattoCoeff_pos hk).ne'

/-- Lobatto basis polynomials $\phi_k \in \mathbb{R}[X]$:
$\phi_0 = \frac{1}{2}(L_0 - L_1)$, $\phi_1 = \frac{1}{2}(L_0 + L_1)$, and
$\phi_{n+2} = c_{n+2}(L_{n+2} - L_n)$. -/
def lobattoPoly : ℕ → ℝ[X]
  | 0 => (1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)
  | 1 => (1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)
  | n + 2 => lobattoCoeff (n + 2) • (legendreReal (n + 2) - legendreReal n)

/-- Definitional equation for `lobattoPoly 0`. -/
theorem lobattoPoly_zero_def :
    lobattoPoly 0 = (1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1) := rfl

/-- Definitional equation for `lobattoPoly 1`. -/
theorem lobattoPoly_one_def :
    lobattoPoly 1 = (1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1) := rfl

/-- Definitional equation for `lobattoPoly (n + 2)`. -/
theorem lobattoPoly_add_two (n : ℕ) :
    lobattoPoly (n + 2) = lobattoCoeff (n + 2) • (legendreReal (n + 2) - legendreReal n) := rfl

/-- Formula $\phi_k = c_k (L_k - L_{k-2})$ for all $k \ge 2$. -/
theorem lobattoPoly_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    lobattoPoly k = lobattoCoeff k • (legendreReal k - legendreReal (k - 2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Closed form $\phi_0(X) = \frac{1}{2}(1 - X)$. -/
theorem lobattoPoly_zero : lobattoPoly 0 = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := by
  rw [lobattoPoly_zero_def, legendreReal_zero, legendreReal_one, Algebra.smul_def,
    Polynomial.algebraMap_eq]

/-- Closed form $\phi_1(X) = \frac{1}{2}(1 + X)$. -/
theorem lobattoPoly_one : lobattoPoly 1 = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
  rw [lobattoPoly_one_def, legendreReal_zero, legendreReal_one, Algebra.smul_def,
    Polynomial.algebraMap_eq]

/-- Endpoint value $\phi_0(-1) = 1$. -/
theorem lobattoPoly_eval_neg_one_zero : (lobattoPoly 0).eval (-1) = 1 := by
  rw [lobattoPoly_zero]; simp; norm_num

/-- Endpoint value $\phi_0(1) = 0$. -/
theorem lobattoPoly_eval_one_zero : (lobattoPoly 0).eval 1 = 0 := by
  rw [lobattoPoly_zero]; simp

/-- Endpoint value $\phi_1(-1) = 0$. -/
theorem lobattoPoly_eval_neg_one_one : (lobattoPoly 1).eval (-1) = 0 := by
  rw [lobattoPoly_one]; simp

/-- Endpoint value $\phi_1(1) = 1$. -/
theorem lobattoPoly_eval_one_one : (lobattoPoly 1).eval 1 = 1 := by
  rw [lobattoPoly_one]; simp; norm_num

/-- Interior Lobatto basis functions vanish at $-1$: $\phi_k(-1) = 0$ for $k \ge 2$. -/
theorem lobattoPoly_eval_neg_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (lobattoPoly k).eval (-1) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [lobattoPoly_add_two, Polynomial.eval_smul, eval_sub, legendreReal_eval_neg_one,
    legendreReal_eval_neg_one, pow_add]
  norm_num

/-- Interior Lobatto basis functions vanish at $+1$: $\phi_k(1) = 0$ for $k \ge 2$. -/
theorem lobattoPoly_eval_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (lobattoPoly k).eval 1 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [lobattoPoly_add_two, Polynomial.eval_smul, eval_sub, legendreReal_eval_one,
    legendreReal_eval_one, sub_self, smul_zero]

@[simp, grind =]
theorem lobattoPoly_eval_neg_one (k : ℕ) :
    (lobattoPoly k).eval (-1) = if k = 0 then 1 else 0 := by
  rcases k with _ | _ | n
  · exact lobattoPoly_eval_neg_one_zero
  · exact lobattoPoly_eval_neg_one_one
  · exact lobattoPoly_eval_neg_one_of_two_le (by omega)

@[simp, grind =]
theorem lobattoPoly_eval_one (k : ℕ) :
    (lobattoPoly k).eval 1 = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | n
  · exact lobattoPoly_eval_one_zero
  · exact lobattoPoly_eval_one_one
  · exact lobattoPoly_eval_one_of_two_le (by omega)

/-- Derivative of $\phi_0$: $\phi_0'(X) = -\frac{1}{2}$. -/
theorem derivative_lobattoPoly_zero :
    (lobattoPoly 0).derivative = Polynomial.C (-1 / 2 : ℝ) := by
  rw [lobattoPoly_zero, derivative_C_mul, derivative_sub, derivative_one, derivative_X, zero_sub,
    mul_neg_one, ← C_neg]
  norm_num

/-- Derivative of $\phi_1$: $\phi_1'(X) = \frac{1}{2}$. -/
theorem derivative_lobattoPoly_one :
    (lobattoPoly 1).derivative = Polynomial.C (1 / 2 : ℝ) := by
  rw [lobattoPoly_one, derivative_C_mul, derivative_add, derivative_one, derivative_X, zero_add,
    mul_one]

/-- Derivative identity $\phi_{n+2}' = \sqrt{\frac{2n + 3}{2}}\, L_{n+1}$ for interior Lobatto
polynomials. -/
theorem derivative_lobattoPoly_add_two (n : ℕ) :
    (lobattoPoly (n + 2)).derivative =
      Polynomial.C (Real.sqrt ((2 * (n : ℝ) + 3) / 2)) * legendreReal (n + 1) := by
  rw [lobattoPoly_add_two, derivative_smul, derivative_sub, derivative_legendreReal_add_two_sub,
    Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← C_mul]
  congr 2
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  have harg : 2 * (2 * ((n + 2 : ℕ) : ℝ) - 1) = 2 * (2 * (n : ℝ) + 3) := by push_cast; ring
  rw [lobattoCoeff_def, harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hpos.le]
  have hsq : Real.sqrt (2 * (n : ℝ) + 3) * Real.sqrt (2 * (n : ℝ) + 3) = 2 * (n : ℝ) + 3 :=
    Real.mul_self_sqrt hpos.le
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsn : Real.sqrt (2 * (n : ℝ) + 3) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp [hs2, hsn]
  linarith [hsq]

/-- Derivative identity $\phi_k' = \sqrt{\frac{2k - 1}{2}}\, L_{k-1}$ for all $k \ge 2$. -/
theorem derivative_lobattoPoly_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (lobattoPoly k).derivative =
      Polynomial.C (Real.sqrt ((2 * (k : ℝ) - 1) / 2)) * legendreReal (k - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [derivative_lobattoPoly_add_two]
  congr 3; push_cast; ring

/-- Spectral polynomial subspace $\mathsf{P}_N = \mathrm{Span}_{\mathbb{R}}\{\phi_0, \dots, \phi_N\}
\subseteq \mathbb{R}[X]$. -/
def lobattoSpace (N : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range fun p : Fin (N + 1) ↦ lobattoPoly p.val)

/-- Definitional unfolding of `lobattoSpace`. -/
theorem lobattoSpace_def (N : ℕ) :
    lobattoSpace N = Submodule.span ℝ (Set.range fun p : Fin (N + 1) ↦ lobattoPoly p.val) := rfl

private lemma integral_derivative_lobattoPoly_mul_legendreReal (p m : ℕ) :
    ∫ y in (-1 : ℝ)..1,
        (lobattoPoly p).derivative.eval y * (legendreReal (m + 1)).eval y =
      if p = m + 2 then Real.sqrt (2 / (2 * (m : ℝ) + 3)) else 0 := by
  rcases p with _ | _ | n
  · rw [derivative_lobattoPoly_zero]
    have h0 := integral_legendreReal_mul 0 (m + 1)
    simp only [legendreReal_zero, eval_one, one_mul, Nat.reduceEqDiff, ↓reduceIte] at h0
    have heq : (fun y : ℝ ↦ (Polynomial.C (-1 / 2 : ℝ)).eval y * (legendreReal (m + 1)).eval y) =
        fun y ↦ (-1 / 2 : ℝ) * (legendreReal (m + 1)).eval y := by ext y; simp
    rw [heq, intervalIntegral.integral_const_mul, h0, mul_zero]; simp
  · rw [derivative_lobattoPoly_one]
    have h0 := integral_legendreReal_mul 0 (m + 1)
    simp only [legendreReal_zero, eval_one, one_mul, Nat.reduceEqDiff, ↓reduceIte] at h0
    have heq : (fun y : ℝ ↦ (Polynomial.C (1 / 2 : ℝ)).eval y * (legendreReal (m + 1)).eval y) =
        fun y ↦ (1 / 2 : ℝ) * (legendreReal (m + 1)).eval y := by ext y; simp
    rw [heq, intervalIntegral.integral_const_mul, h0, mul_zero]; simp
  · rw [derivative_lobattoPoly_add_two]
    have heq : (fun y : ℝ ↦
          (Polynomial.C (Real.sqrt ((2 * (n : ℝ) + 3) / 2)) * legendreReal (n + 1)).eval y *
            (legendreReal (m + 1)).eval y) =
        fun y ↦ Real.sqrt ((2 * (n : ℝ) + 3) / 2) *
          ((legendreReal (n + 1)).eval y * (legendreReal (m + 1)).eval y) := by
      ext y; simp [mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul, integral_legendreReal_mul]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      have hpos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
      have hcast : (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 3 := by push_cast; ring
      rw [hcast, Real.sqrt_div hpos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt (2 * (n : ℝ) + 3) * Real.sqrt (2 * (n : ℝ) + 3) = 2 * (n : ℝ) + 3 :=
        Real.mul_self_sqrt hpos.le
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsn : Real.sqrt (2 * (n : ℝ) + 3) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      field_simp [hs2, hsn, hpos.ne']
      nlinarith [hsq, hsq2]
    · have h1 : n + 1 ≠ m + 1 := by omega
      have h2 : n + 2 ≠ m + 2 := by omega
      rw [ite_eq_right fun h ↦ absurd h h1, ite_eq_right fun h ↦ absurd h h2, mul_zero]

/-- Linear independence over $\mathbb{R}$ of the Lobatto basis $\{\phi_0, \dots, \phi_N\}$ for every
$N \in \mathbb{N}$. -/
theorem linearIndependent_lobattoPoly (N : ℕ) :
    LinearIndependent ℝ (fun p : Fin (N + 1) ↦ lobattoPoly p.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  rcases hp : p.val with _ | _ | m
  · have hev := congrArg (eval (-1 : ℝ)) hg
    rw [eval_finsetSum, eval_zero] at hev
    simp only [Polynomial.eval_smul, lobattoPoly_eval_neg_one, smul_eq_mul] at hev
    rw [Finset.sum_eq_single p] at hev
    · simpa [hp] using hev
    · intro q _ hqp
      have hqv : q.val ≠ 0 := fun h0 ↦ hqp (Fin.ext (h0.trans hp.symm))
      simp [hqv]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  · have hev := congrArg (eval (1 : ℝ)) hg
    rw [eval_finsetSum, eval_zero] at hev
    simp only [Polynomial.eval_smul, lobattoPoly_eval_one, smul_eq_mul] at hev
    rw [Finset.sum_eq_single p] at hev
    · simpa [hp] using hev
    · intro q _ hqp
      have hqv : q.val ≠ 1 := fun h1 ↦ hqp (Fin.ext (h1.trans hp.symm))
      simp [hqv]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  · have hder := congrArg Polynomial.derivative hg
    rw [derivative_sum, derivative_zero] at hder
    have hint : ∫ y in (-1 : ℝ)..1,
        (∑ q : Fin (N + 1), g q • (lobattoPoly q.val).derivative).eval y *
          (legendreReal (m + 1)).eval y = 0 := by
      have heq0 : (∑ q : Fin (N + 1), g q • (lobattoPoly q.val).derivative) = 0 := by
        simpa only [derivative_smul] using hder
      rw [heq0]; simp only [eval_zero, zero_mul, intervalIntegral.integral_zero]
    have hsum : (fun y : ℝ ↦
          (∑ q : Fin (N + 1), g q • (lobattoPoly q.val).derivative).eval y *
            (legendreReal (m + 1)).eval y) =
        fun y ↦ ∑ q : Fin (N + 1),
          g q * ((lobattoPoly q.val).derivative.eval y * (legendreReal (m + 1)).eval y) := by
      ext y; rw [eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
    rw [hsum, intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun y : ℝ ↦ _).intervalIntegrable (-1) 1] at hint
    simp_rw [intervalIntegral.integral_const_mul,
      integral_derivative_lobattoPoly_mul_legendreReal] at hint
    rw [Finset.sum_eq_single p] at hint
    · simp only [hp, ↓reduceIte] at hint
      have hpos : (0 : ℝ) < Real.sqrt (2 / (2 * (m : ℝ) + 3)) :=
        Real.sqrt_pos.mpr (by positivity)
      exact (mul_eq_zero.mp hint).resolve_right hpos.ne'
    · intro q _ hqp
      have hqv : q.val ≠ m + 2 := fun hm ↦ hqp (Fin.ext (hm.trans hp.symm))
      simp [hqv]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'

private lemma legendreReal_mem_lobattoSpace {N : ℕ} (hN : 1 ≤ N) :
    ∀ k ≤ N, legendreReal k ∈ lobattoSpace N := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · have h0 : lobattoPoly 0 ∈ lobattoSpace N := Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      have h1 : lobattoPoly 1 ∈ lobattoSpace N := Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
      have hsum : lobattoPoly 0 + lobattoPoly 1 = legendreReal 0 := by
        rw [lobattoPoly_zero_def, lobattoPoly_one_def, ← smul_add]
        have hsub : legendreReal 0 - legendreReal 1 + (legendreReal 0 + legendreReal 1) =
            (2 : ℝ) • legendreReal 0 := by rw [two_smul]; abel
        rw [hsub, smul_smul]; norm_num
      rw [← hsum]; exact Submodule.add_mem _ h0 h1
    · have h0 : lobattoPoly 0 ∈ lobattoSpace N := Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      have h1 : lobattoPoly 1 ∈ lobattoSpace N := Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
      have hdiff : lobattoPoly 1 - lobattoPoly 0 = legendreReal 1 := by
        rw [lobattoPoly_zero_def, lobattoPoly_one_def, ← smul_sub]
        have hsub : legendreReal 0 + legendreReal 1 - (legendreReal 0 - legendreReal 1) =
            (2 : ℝ) • legendreReal 1 := by rw [two_smul]; abel
        rw [hsub, smul_smul]; norm_num
      rw [← hdiff]; exact Submodule.sub_mem _ h1 h0
    · have hn : legendreReal n ∈ lobattoSpace N := ih n (by omega) (by omega)
      have hphi : lobattoPoly (n + 2) ∈ lobattoSpace N :=
        Submodule.subset_span ⟨⟨n + 2, by omega⟩, rfl⟩
      have hrec : legendreReal (n + 2) =
          (lobattoCoeff (n + 2))⁻¹ • lobattoPoly (n + 2) + legendreReal n := by
        rw [lobattoPoly_add_two, smul_smul, inv_mul_cancel₀ (lobattoCoeff_ne_zero (by omega)),
          one_smul, sub_add_cancel]
      rw [hrec]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ hphi) hn

/-- For $N \ge 1$, the Lobatto spectral space `lobattoSpace N` coincides with the space
`Polynomial.degreeLE ℝ N` of real polynomials of degree at most $N$. -/
theorem lobattoSpace_eq_degreeLE {N : ℕ} (hN : 1 ≤ N) :
    lobattoSpace N = Polynomial.degreeLE ℝ N := by
  apply le_antisymm
  · rw [lobattoSpace_def, Submodule.span_le, Set.range_subset_iff]
    intro p
    rw [SetLike.mem_coe, Polynomial.mem_degreeLE]
    rcases hp : p.val with _ | _ | n
    · rw [lobattoPoly_zero_def]
      refine (degree_smul_le _ _).trans ((degree_sub_le _ _).trans (max_le ?_ ?_))
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr (by omega)
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr hN
    · rw [lobattoPoly_one_def]
      refine (degree_smul_le _ _).trans ((degree_add_le _ _).trans (max_le ?_ ?_))
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr (by omega)
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr hN
    · rw [lobattoPoly_add_two]
      have hnN : n + 2 ≤ N := by rw [← hp]; exact Nat.le_of_lt_succ p.isLt
      refine (degree_smul_le _ _).trans ((degree_sub_le _ _).trans (max_le ?_ ?_))
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr hnN
      · rw [degree_legendreReal]; exact WithBot.coe_le_coe.mpr (le_trans (Nat.le_add_right n 2) hnN)
  · intro P hP
    rw [Polynomial.mem_degreeLE] at hP
    have hlt : P.degree < ((N + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt hP (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
    obtain ⟨c, rfl⟩ := exists_eq_sum_legendreReal hlt
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ (c k) (legendreReal_mem_lobattoSpace hN k hkN)

/-! ### 3. 1D Lobatto Mass and Stiffness Matrices and Closed-Form Entries -/

/-- The 1D Lobatto stiffness matrix $S_N \in \mathbb{R}^{(N+1)\times(N+1)}$ with entries
$\mathfrak{s}_{jk} = \int_{-1}^1 \phi_j'(y) \phi_k'(y)\,dy$. -/
def lobattoStiffnessMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    ∫ y in (-1 : ℝ)..1,
      (lobattoPoly j.val).derivative.eval y * (lobattoPoly k.val).derivative.eval y

/-- Definitional unfolding of `lobattoStiffnessMatrix`. -/
theorem lobattoStiffnessMatrix_def (N : ℕ) :
    lobattoStiffnessMatrix N = Matrix.of fun j k ↦
      ∫ y in (-1 : ℝ)..1,
        (lobattoPoly j.val).derivative.eval y * (lobattoPoly k.val).derivative.eval y := rfl

@[simp, grind =]
theorem lobattoStiffnessMatrix_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoStiffnessMatrix N j k =
      ∫ y in (-1 : ℝ)..1,
        (lobattoPoly j.val).derivative.eval y * (lobattoPoly k.val).derivative.eval y := rfl

/-- The 1D Lobatto mass matrix $M_N \in \mathbb{R}^{(N+1)\times(N+1)}$ with entries
$\mathfrak{m}_{jk} = \int_{-1}^1 \phi_j(y) \phi_k(y)\,dy$. -/
def lobattoMassMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    ∫ y in (-1 : ℝ)..1, (lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y

/-- Definitional unfolding of `lobattoMassMatrix`. -/
theorem lobattoMassMatrix_def (N : ℕ) :
    lobattoMassMatrix N = Matrix.of fun j k ↦
      ∫ y in (-1 : ℝ)..1, (lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y := rfl

@[simp, grind =]
theorem lobattoMassMatrix_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoMassMatrix N j k =
      ∫ y in (-1 : ℝ)..1, (lobattoPoly j.val).eval y * (lobattoPoly k.val).eval y := rfl

/-- Symmetry of the Lobatto stiffness matrix: $S_N^\top = S_N$. -/
theorem lobattoStiffnessMatrix_isSymm (N : ℕ) : (lobattoStiffnessMatrix N).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, lobattoStiffnessMatrix_apply, mul_comm]

/-- Symmetry of the Lobatto mass matrix: $M_N^\top = M_N$. -/
theorem lobattoMassMatrix_isSymm (N : ℕ) : (lobattoMassMatrix N).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, lobattoMassMatrix_apply, mul_comm]

/-- Stiffness matrix entry $\mathfrak{s}_{00} = 1/2$. -/
theorem lobattoStiffnessMatrix_zero_zero (N : ℕ) :
    lobattoStiffnessMatrix N 0 0 = 1 / 2 := by
  rw [lobattoStiffnessMatrix_apply, Fin.val_zero, derivative_lobattoPoly_zero]
  simp only [eval_C, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  norm_num

/-- Stiffness matrix entry $\mathfrak{s}_{11} = 1/2$ for $N \ge 1$. -/
theorem lobattoStiffnessMatrix_one_one {N : ℕ} (hN : 1 ≤ N) :
    lobattoStiffnessMatrix N ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 / 2 := by
  rw [lobattoStiffnessMatrix_apply, derivative_lobattoPoly_one]
  simp only [eval_C, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  norm_num

/-- Stiffness matrix entry $\mathfrak{s}_{01} = -1/2$ for $N \ge 1$. -/
theorem lobattoStiffnessMatrix_zero_one {N : ℕ} (hN : 1 ≤ N) :
    lobattoStiffnessMatrix N 0 ⟨1, by omega⟩ = -1 / 2 := by
  rw [lobattoStiffnessMatrix_apply, Fin.val_zero, derivative_lobattoPoly_zero,
    derivative_lobattoPoly_one]
  simp only [eval_C, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  norm_num

/-- Stiffness matrix entry $\mathfrak{s}_{10} = -1/2$ for $N \ge 1$. -/
theorem lobattoStiffnessMatrix_one_zero {N : ℕ} (hN : 1 ≤ N) :
    lobattoStiffnessMatrix N ⟨1, by omega⟩ 0 = -1 / 2 := by
  rw [← (lobattoStiffnessMatrix_isSymm N).apply, lobattoStiffnessMatrix_zero_one hN]

/-- Boundary-interior orthogonality $\mathfrak{s}_{0k} = 0$ for $k \ge 2$. -/
theorem lobattoStiffnessMatrix_zero_of_two_le {N : ℕ} {k : Fin (N + 1)} (hk : 2 ≤ k.val) :
    lobattoStiffnessMatrix N 0 k = 0 := by
  rw [lobattoStiffnessMatrix_apply, Fin.val_zero, derivative_lobattoPoly_zero]
  have heq : (fun y : ℝ ↦
        (Polynomial.C (-1 / 2 : ℝ)).eval y * (lobattoPoly k.val).derivative.eval y) =
      fun y ↦ (-1 / 2 : ℝ) * (lobattoPoly k.val).derivative.eval y := by ext y; simp
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (lobattoPoly k.val).hasDerivAt y)
      ((by fun_prop : Continuous fun y ↦ _).intervalIntegrable (-1) 1),
    lobattoPoly_eval_one_of_two_le hk, lobattoPoly_eval_neg_one_of_two_le hk, sub_self, mul_zero]

/-- Symmetric boundary-interior orthogonality $\mathfrak{s}_{j0} = 0$ for $j \ge 2$. -/
theorem lobattoStiffnessMatrix_of_two_le_zero {N : ℕ} {j : Fin (N + 1)} (hj : 2 ≤ j.val) :
    lobattoStiffnessMatrix N j 0 = 0 := by
  rw [← (lobattoStiffnessMatrix_isSymm N).apply, lobattoStiffnessMatrix_zero_of_two_le hj]

/-- Boundary-interior orthogonality $\mathfrak{s}_{1k} = 0$ for $k \ge 2$. -/
theorem lobattoStiffnessMatrix_one_of_two_le {N : ℕ} (hN : 1 ≤ N) {k : Fin (N + 1)}
    (hk : 2 ≤ k.val) :
    lobattoStiffnessMatrix N ⟨1, by omega⟩ k = 0 := by
  rw [lobattoStiffnessMatrix_apply, derivative_lobattoPoly_one]
  have heq : (fun y : ℝ ↦
        (Polynomial.C (1 / 2 : ℝ)).eval y * (lobattoPoly k.val).derivative.eval y) =
      fun y ↦ (1 / 2 : ℝ) * (lobattoPoly k.val).derivative.eval y := by ext y; simp
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (lobattoPoly k.val).hasDerivAt y)
      ((by fun_prop : Continuous fun y ↦ _).intervalIntegrable (-1) 1),
    lobattoPoly_eval_one_of_two_le hk, lobattoPoly_eval_neg_one_of_two_le hk, sub_self, mul_zero]

/-- Symmetric boundary-interior orthogonality $\mathfrak{s}_{j1} = 0$ for $j \ge 2$. -/
theorem lobattoStiffnessMatrix_of_two_le_one {N : ℕ} (hN : 1 ≤ N) {j : Fin (N + 1)}
    (hj : 2 ≤ j.val) :
    lobattoStiffnessMatrix N j ⟨1, by omega⟩ = 0 := by
  rw [← (lobattoStiffnessMatrix_isSymm N).apply, lobattoStiffnessMatrix_one_of_two_le hN hj]

/-- Interior orthonormality $\mathfrak{s}_{jk} = \delta_{jk}$ of the Lobatto stiffness matrix for
$j, k \ge 2$. -/
theorem lobattoStiffnessMatrix_of_two_le {N : ℕ} {j k : Fin (N + 1)}
    (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    lobattoStiffnessMatrix N j k = if j = k then 1 else 0 := by
  rw [lobattoStiffnessMatrix_apply, derivative_lobattoPoly_of_two_le hj,
    derivative_lobattoPoly_of_two_le hk]
  have heq : (fun y : ℝ ↦
        (Polynomial.C (Real.sqrt ((2 * (j.val : ℝ) - 1) / 2)) * legendreReal (j.val - 1)).eval y *
          (Polynomial.C (Real.sqrt ((2 * (k.val : ℝ) - 1) / 2)) *
            legendreReal (k.val - 1)).eval y) =
      fun y ↦ (Real.sqrt ((2 * (j.val : ℝ) - 1) / 2) * Real.sqrt ((2 * (k.val : ℝ) - 1) / 2)) *
        ((legendreReal (j.val - 1)).eval y * (legendreReal (k.val - 1)).eval y) := by
    ext y; simp; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_legendreReal_mul]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hj2 : (2 : ℝ) ≤ (j.val : ℝ) := Nat.ofNat_le_cast.mpr hj
    have hpos : (0 : ℝ) < 2 * (j.val : ℝ) - 1 := by linarith
    have hcast : 2 * (((j.val - 1 : ℕ) : ℝ)) + 1 = 2 * (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast, Real.mul_self_sqrt (by positivity)]; field_simp [hpos.ne']
  · have hne : j.val - 1 ≠ k.val - 1 := fun hsub ↦ hjk (Fin.ext (by omega))
    simp [hjk, hne]

private lemma intervalIntegrable_legendreMul (a b : ℕ) :
    IntervalIntegrable (fun y : ℝ ↦ (legendreReal a).eval y * (legendreReal b).eval y)
      volume (-1) 1 :=
  ((Polynomial.continuous _).mul (Polynomial.continuous _)).intervalIntegrable (-1) 1

private lemma integral_legendreReal_pm_mul_diff (s : ℝ) (n : ℕ) :
    ∫ y in (-1 : ℝ)..1,
      ((1 / 2 : ℝ) * ((legendreReal 0).eval y + s * (legendreReal 1).eval y)) *
        (lobattoCoeff (n + 2) * ((legendreReal (n + 2)).eval y - (legendreReal n).eval y)) =
      (1 / 2 : ℝ) * lobattoCoeff (n + 2) *
        ((if 0 = n + 2 then 2 else 0) - (if 0 = n then 2 else 0) +
          s * ((if 1 = n + 2 then 2 / 3 else 0) - (if 1 = n then 2 / 3 else 0))) := by
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) * ((legendreReal 0).eval y + s * (legendreReal 1).eval y)) *
          (lobattoCoeff (n + 2) * ((legendreReal (n + 2)).eval y - (legendreReal n).eval y))) =
      fun y ↦ ((1 / 2 : ℝ) * lobattoCoeff (n + 2)) *
        (((legendreReal 0).eval y * (legendreReal (n + 2)).eval y -
            (legendreReal 0).eval y * (legendreReal n).eval y) +
          s * ((legendreReal 1).eval y * (legendreReal (n + 2)).eval y -
            (legendreReal 1).eval y * (legendreReal n).eval y)) := by
    ext y; ring
  have hA := (intervalIntegrable_legendreMul 0 (n + 2)).sub (intervalIntegrable_legendreMul 0 n)
  have hB := ((intervalIntegrable_legendreMul 1 (n + 2)).sub
    (intervalIntegrable_legendreMul 1 n)).const_mul s
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_sub (intervalIntegrable_legendreMul _ _)
      (intervalIntegrable_legendreMul _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_legendreMul _ _)
      (intervalIntegrable_legendreMul _ _),
    integral_legendreReal_mul, integral_legendreReal_mul,
    integral_legendreReal_mul, integral_legendreReal_mul]
  norm_num

/-- Mass matrix entry $\mathfrak{m}_{00} = 2/3$. -/
theorem lobattoMassMatrix_zero_zero (N : ℕ) :
    lobattoMassMatrix N 0 0 = 2 / 3 := by
  rw [lobattoMassMatrix_apply, Fin.val_zero, lobattoPoly_zero_def]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y *
          ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y) =
      fun y ↦ (1 / 4 : ℝ) *
        (((legendreReal 0).eval y * (legendreReal 0).eval y -
            (2 : ℝ) * ((legendreReal 0).eval y * (legendreReal 1).eval y)) +
          (legendreReal 1).eval y * (legendreReal 1).eval y) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, smul_eq_mul]; ring
  have hA := (intervalIntegrable_legendreMul 0 0).sub
    ((intervalIntegrable_legendreMul 0 1).const_mul 2)
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hA (intervalIntegrable_legendreMul 1 1),
    intervalIntegral.integral_sub (intervalIntegrable_legendreMul 0 0)
      ((intervalIntegrable_legendreMul 0 1).const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_legendreReal_mul, integral_legendreReal_mul, integral_legendreReal_mul]
  norm_num

/-- Mass matrix entry $\mathfrak{m}_{11} = 2/3$ for $N \ge 1$. -/
theorem lobattoMassMatrix_one_one {N : ℕ} (hN : 1 ≤ N) :
    lobattoMassMatrix N ⟨1, by omega⟩ ⟨1, by omega⟩ = 2 / 3 := by
  rw [lobattoMassMatrix_apply, lobattoPoly_one_def]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y *
          ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y) =
      fun y ↦ (1 / 4 : ℝ) *
        (((legendreReal 0).eval y * (legendreReal 0).eval y +
            (2 : ℝ) * ((legendreReal 0).eval y * (legendreReal 1).eval y)) +
          (legendreReal 1).eval y * (legendreReal 1).eval y) := by
    ext y; simp only [Polynomial.eval_smul, eval_add, smul_eq_mul]; ring
  have hA := (intervalIntegrable_legendreMul 0 0).add
    ((intervalIntegrable_legendreMul 0 1).const_mul 2)
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hA (intervalIntegrable_legendreMul 1 1),
    intervalIntegral.integral_add (intervalIntegrable_legendreMul 0 0)
      ((intervalIntegrable_legendreMul 0 1).const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_legendreReal_mul, integral_legendreReal_mul, integral_legendreReal_mul]
  norm_num

/-- Mass matrix entry $\mathfrak{m}_{01} = 1/3$ for $N \ge 1$. -/
theorem lobattoMassMatrix_zero_one {N : ℕ} (hN : 1 ≤ N) :
    lobattoMassMatrix N 0 ⟨1, by omega⟩ = 1 / 3 := by
  rw [lobattoMassMatrix_apply, Fin.val_zero, lobattoPoly_zero_def, lobattoPoly_one_def]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y *
          ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y) =
      fun y ↦ (1 / 4 : ℝ) *
        ((legendreReal 0).eval y * (legendreReal 0).eval y -
          (legendreReal 1).eval y * (legendreReal 1).eval y) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, eval_add, smul_eq_mul]; ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_legendreMul 0 0)
      (intervalIntegrable_legendreMul 1 1),
    integral_legendreReal_mul, integral_legendreReal_mul]
  norm_num

/-- Mass matrix entry $\mathfrak{m}_{10} = 1/3$ for $N \ge 1$. -/
theorem lobattoMassMatrix_one_zero {N : ℕ} (hN : 1 ≤ N) :
    lobattoMassMatrix N ⟨1, by omega⟩ 0 = 1 / 3 := by
  rw [← (lobattoMassMatrix_isSymm N).apply, lobattoMassMatrix_zero_one hN]

/-- Mixed boundary-interior mass matrix entry $\mathfrak{m}_{02} = -1/\sqrt{6}$ for $N \ge 2$. -/
theorem lobattoMassMatrix_zero_two {N : ℕ} (hN : 2 ≤ N) :
    lobattoMassMatrix N 0 ⟨2, by omega⟩ = -1 / Real.sqrt 6 := by
  rw [lobattoMassMatrix_apply, Fin.val_zero, lobattoPoly_zero_def, lobattoPoly_add_two 0]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y *
          (lobattoCoeff 2 • (legendreReal 2 - legendreReal 0)).eval y) =
      fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (-1 : ℝ) * (legendreReal 1).eval y)) *
        (lobattoCoeff 2 * ((legendreReal 2).eval y - (legendreReal 0).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff (-1) 0, lobattoCoeff_def]
  norm_num; ring

/-- Mixed boundary-interior mass matrix entry $\mathfrak{m}_{12} = -1/\sqrt{6}$ for $N \ge 2$. -/
theorem lobattoMassMatrix_one_two {N : ℕ} (hN : 2 ≤ N) :
    lobattoMassMatrix N ⟨1, by omega⟩ ⟨2, by omega⟩ = -1 / Real.sqrt 6 := by
  rw [lobattoMassMatrix_apply, lobattoPoly_one_def, lobattoPoly_add_two 0]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y *
          (lobattoCoeff 2 • (legendreReal 2 - legendreReal 0)).eval y) =
      fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (1 : ℝ) * (legendreReal 1).eval y)) *
        (lobattoCoeff 2 * ((legendreReal 2).eval y - (legendreReal 0).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_add, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff 1 0, lobattoCoeff_def]
  norm_num; ring

/-- Mixed boundary-interior mass matrix entry $\mathfrak{m}_{03} = \frac{1}{3\sqrt{10}}$ for
$N \ge 3$. -/
theorem lobattoMassMatrix_zero_three {N : ℕ} (hN : 3 ≤ N) :
    lobattoMassMatrix N 0 ⟨3, by omega⟩ = 1 / (3 * Real.sqrt 10) := by
  rw [lobattoMassMatrix_apply, Fin.val_zero, lobattoPoly_zero_def, lobattoPoly_add_two 1]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y *
          (lobattoCoeff 3 • (legendreReal 3 - legendreReal 1)).eval y) =
      fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (-1 : ℝ) * (legendreReal 1).eval y)) *
        (lobattoCoeff 3 * ((legendreReal 3).eval y - (legendreReal 1).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff (-1) 1, lobattoCoeff_def]
  norm_num; ring

/-- Mixed boundary-interior mass matrix entry $\mathfrak{m}_{13} = -\frac{1}{3\sqrt{10}}$ for
$N \ge 3$. -/
theorem lobattoMassMatrix_one_three {N : ℕ} (hN : 3 ≤ N) :
    lobattoMassMatrix N ⟨1, by omega⟩ ⟨3, by omega⟩ = -1 / (3 * Real.sqrt 10) := by
  rw [lobattoMassMatrix_apply, lobattoPoly_one_def, lobattoPoly_add_two 1]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y *
          (lobattoCoeff 3 • (legendreReal 3 - legendreReal 1)).eval y) =
      fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (1 : ℝ) * (legendreReal 1).eval y)) *
        (lobattoCoeff 3 * ((legendreReal 3).eval y - (legendreReal 1).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_add, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff 1 1, lobattoCoeff_def]
  norm_num; ring

/-- Vanishing of boundary-interior mass entries $\mathfrak{m}_{0k} = 0$ for $k \ge 4$. -/
theorem lobattoMassMatrix_zero_of_four_le {N : ℕ} {k : Fin (N + 1)} (hk : 4 ≤ k.val) :
    lobattoMassMatrix N 0 k = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  rw [lobattoMassMatrix_apply, Fin.val_zero, hm,
    show m + 4 = (m + 2) + 2 by omega, lobattoPoly_zero_def, lobattoPoly_add_two (m + 2)]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 - legendreReal 1)).eval y *
          (lobattoCoeff ((m + 2) + 2) • (legendreReal ((m + 2) + 2) - legendreReal (m + 2))).eval y)
      = fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (-1 : ℝ) * (legendreReal 1).eval y)) *
          (lobattoCoeff ((m + 2) + 2) *
            ((legendreReal ((m + 2) + 2)).eval y - (legendreReal (m + 2)).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff (-1) (m + 2)]; simp

/-- Vanishing of boundary-interior mass entries $\mathfrak{m}_{1k} = 0$ for $k \ge 4$. -/
theorem lobattoMassMatrix_one_of_four_le {N : ℕ} (hN : 1 ≤ N) {k : Fin (N + 1)}
    (hk : 4 ≤ k.val) :
    lobattoMassMatrix N ⟨1, by omega⟩ k = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  rw [lobattoMassMatrix_apply, hm,
    show m + 4 = (m + 2) + 2 by omega, lobattoPoly_one_def, lobattoPoly_add_two (m + 2)]
  have heq : (fun y : ℝ ↦
        ((1 / 2 : ℝ) • (legendreReal 0 + legendreReal 1)).eval y *
          (lobattoCoeff ((m + 2) + 2) • (legendreReal ((m + 2) + 2) - legendreReal (m + 2))).eval y)
      = fun y ↦ ((1 / 2 : ℝ) * ((legendreReal 0).eval y + (1 : ℝ) * (legendreReal 1).eval y)) *
          (lobattoCoeff ((m + 2) + 2) *
            ((legendreReal ((m + 2) + 2)).eval y - (legendreReal (m + 2)).eval y)) := by
    ext y; simp only [Polynomial.eval_smul, eval_add, eval_sub, smul_eq_mul]; ring
  rw [heq, integral_legendreReal_pm_mul_diff 1 (m + 2)]; simp

private lemma integral_lobattoPoly_mul_of_two_le {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) :
    ∫ y in (-1 : ℝ)..1, (lobattoPoly j).eval y * (lobattoPoly k).eval y =
      lobattoCoeff j * lobattoCoeff k *
        ((if j = k then 2 / (2 * (j : ℝ) + 1) else 0) -
          (if j = k - 2 then 2 / (2 * (j : ℝ) + 1) else 0) -
          (if j - 2 = k then 2 / (2 * ((j - 2 : ℕ) : ℝ) + 1) else 0) +
          (if j - 2 = k - 2 then 2 / (2 * ((j - 2 : ℕ) : ℝ) + 1) else 0)) := by
  rw [lobattoPoly_of_two_le hj, lobattoPoly_of_two_le hk]
  have heq : (fun y : ℝ ↦
        (lobattoCoeff j • (legendreReal j - legendreReal (j - 2))).eval y *
          (lobattoCoeff k • (legendreReal k - legendreReal (k - 2))).eval y) =
      fun y ↦ (lobattoCoeff j * lobattoCoeff k) *
        ((((legendreReal j).eval y * (legendreReal k).eval y -
            (legendreReal j).eval y * (legendreReal (k - 2)).eval y) -
          (legendreReal (j - 2)).eval y * (legendreReal k).eval y) +
          (legendreReal (j - 2)).eval y * (legendreReal (k - 2)).eval y) := by
    ext y; simp only [Polynomial.eval_smul, eval_sub, smul_eq_mul]; ring
  have h12 := (intervalIntegrable_legendreMul j k).sub (intervalIntegrable_legendreMul j (k - 2))
  have h123 := h12.sub (intervalIntegrable_legendreMul (j - 2) k)
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h123 (intervalIntegrable_legendreMul (j - 2) (k - 2)),
    intervalIntegral.integral_sub h12 (intervalIntegrable_legendreMul (j - 2) k),
    intervalIntegral.integral_sub (intervalIntegrable_legendreMul j k)
      (intervalIntegrable_legendreMul j (k - 2)),
    integral_legendreReal_mul, integral_legendreReal_mul,
    integral_legendreReal_mul, integral_legendreReal_mul]

/-- Interior diagonal mass matrix entry $\mathfrak{m}_{kk} = \frac{2}{(2k + 1)(2k - 3)}$ for
$k \ge 2$. -/
theorem lobattoMassMatrix_diag_of_two_le {N : ℕ} {k : Fin (N + 1)} (hk : 2 ≤ k.val) :
    lobattoMassMatrix N k k = 2 / ((2 * (k.val : ℝ) + 1) * (2 * (k.val : ℝ) - 3)) := by
  rw [lobattoMassMatrix_apply, integral_lobattoPoly_mul_of_two_le hk hk]
  have h1 : k.val ≠ k.val - 2 := by omega
  have h2 : k.val - 2 ≠ k.val := by omega
  simp only [↓reduceIte, h1, h2, sub_zero]
  have hk2 : (2 : ℝ) ≤ (k.val : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hcast : 2 * (((k.val - 2 : ℕ) : ℝ)) + 1 = 2 * (k.val : ℝ) - 3 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]; ring
  have hpos : (0 : ℝ) < 2 * (2 * (k.val : ℝ) - 1) := by linarith
  have hp1 : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by linarith
  have hm3 : (0 : ℝ) < 2 * (k.val : ℝ) - 3 := by linarith
  rw [hcast, lobattoCoeff_def, div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos.le]
  have hden1 : (2 * (k.val : ℝ) + 1) * (2 * (k.val : ℝ) - 3) ≠ 0 := mul_ne_zero hp1.ne' hm3.ne'
  rw [div_add_div _ _ hp1.ne' hm3.ne', div_mul_div_comm, one_mul]
  have hnum : 2 * (2 * (k.val : ℝ) - 3) + (2 * (k.val : ℝ) + 1) * 2 =
      4 * (2 * (k.val : ℝ) - 1) := by ring
  rw [hnum, div_eq_div_iff (mul_ne_zero hpos.ne' hden1) hden1]
  ring

/-- Interior superdiagonal mass matrix entry
$\mathfrak{m}_{k-2, k} = -\frac{1}{(2k - 3)\sqrt{(2k - 1)(2k - 5)}}$ for $j \ge 2$ with
$j + 2 = k$. -/
theorem lobattoMassMatrix_sub_two_of_two_le {N : ℕ} {j k : Fin (N + 1)}
    (hj : 2 ≤ j.val) (hjk : j.val + 2 = k.val) :
    lobattoMassMatrix N j k =
      -1 / ((2 * (k.val : ℝ) - 3) *
        Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) - 5))) := by
  have hk : 2 ≤ k.val := by omega
  rw [lobattoMassMatrix_apply, integral_lobattoPoly_mul_of_two_le hj hk]
  split_ifs with h1 h2 h3 h4 <;> try omega
  have hk4 : (4 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (show 4 ≤ k.val by omega)
  have hj_cast : (j.val : ℝ) = (k.val : ℝ) - 2 := by
    have := congrArg (Nat.cast : ℕ → ℝ) hjk; push_cast at this; linarith
  rw [lobattoCoeff_def, lobattoCoeff_def, hj_cast, zero_sub, sub_zero, add_zero]
  have h1 : 2 * (2 * ((k.val : ℝ) - 2) - 1) = 2 * (2 * (k.val : ℝ) - 5) := by ring
  have hp5 : (0 : ℝ) < 2 * (k.val : ℝ) - 5 := by linarith
  have hp1 : (0 : ℝ) < 2 * (k.val : ℝ) - 1 := by linarith
  have hp3 : (0 : ℝ) < 2 * (k.val : ℝ) - 3 := by linarith
  have hden : 2 * ((k.val : ℝ) - 2) + 1 = 2 * (k.val : ℝ) - 3 := by ring
  rw [h1, hden, div_mul_div_comm, one_mul, ← Real.sqrt_mul (by positivity)]
  have hprod : 2 * (2 * (k.val : ℝ) - 5) * (2 * (2 * (k.val : ℝ) - 1)) =
      4 * ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) - 5)) := by ring
  have h4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hprod, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hsq : Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) - 5)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hp1 hp5)
  field_simp [hp3.ne', hsq]

/-- Interior subdiagonal mass matrix entry
$\mathfrak{m}_{k+2, k} = -\frac{1}{(2k + 1)\sqrt{(2k - 1)(2k + 3)}}$ for $k \ge 2$ with
$j = k + 2$. -/
theorem lobattoMassMatrix_add_two_of_two_le {N : ℕ} {j k : Fin (N + 1)}
    (hk : 2 ≤ k.val) (hjk : j.val = k.val + 2) :
    lobattoMassMatrix N j k =
      -1 / ((2 * (k.val : ℝ) + 1) *
        Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) + 3))) := by
  rw [← (lobattoMassMatrix_isSymm N).apply, lobattoMassMatrix_sub_two_of_two_le hk hjk.symm]
  have hj_cast : (j.val : ℝ) = (k.val : ℝ) + 2 := by
    have := congrArg (Nat.cast : ℕ → ℝ) hjk; push_cast at this; exact this
  rw [hj_cast, show 2 * ((k.val : ℝ) + 2) - 3 = 2 * (k.val : ℝ) + 1 by ring,
    show 2 * ((k.val : ℝ) + 2) - 1 = 2 * (k.val : ℝ) + 3 by ring,
    show 2 * ((k.val : ℝ) + 2) - 5 = 2 * (k.val : ℝ) - 1 by ring,
    mul_comm (2 * (k.val : ℝ) + 3)]

/-- Vanishing of interior mass matrix entries $\mathfrak{m}_{jk} = 0$ when $|j - k| \notin \{0, 2\}$
($j, k \ge 2$). -/
theorem lobattoMassMatrix_eq_zero_of_two_le {N : ℕ} {j k : Fin (N + 1)}
    (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) (hne : j ≠ k)
    (hsub : j.val + 2 ≠ k.val) (hadd : j.val ≠ k.val + 2) :
    lobattoMassMatrix N j k = 0 := by
  rw [lobattoMassMatrix_apply, integral_lobattoPoly_mul_of_two_le hj hk]
  have h1 : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
  have h2 : j.val ≠ k.val - 2 := by omega
  have h3 : j.val - 2 ≠ k.val := by omega
  have h4 : j.val - 2 ≠ k.val - 2 := by omega
  simp [h1, h2, h3, h4]

/-- Complete closed-form entry formula for the interior block ($j, k \ge 2$) of the Lobatto mass
matrix $M_N$. -/
theorem lobattoMassMatrix_of_two_le {N : ℕ} {j k : Fin (N + 1)}
    (hj : 2 ≤ j.val) (hk : 2 ≤ k.val) :
    lobattoMassMatrix N j k =
      if j.val + 2 = k.val then
        -1 / ((2 * (k.val : ℝ) - 3) *
          Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) - 5)))
      else if j = k then
        2 / ((2 * (k.val : ℝ) + 1) * (2 * (k.val : ℝ) - 3))
      else if j.val = k.val + 2 then
        -1 / ((2 * (k.val : ℝ) + 1) *
          Real.sqrt ((2 * (k.val : ℝ) - 1) * (2 * (k.val : ℝ) + 3)))
      else 0 := by
  split_ifs with h1 h2 h3
  · exact lobattoMassMatrix_sub_two_of_two_le hj h1
  · subst h2; exact lobattoMassMatrix_diag_of_two_le hk
  · exact lobattoMassMatrix_add_two_of_two_le hk h3
  · exact lobattoMassMatrix_eq_zero_of_two_le hj hk h2 h1 h3

/-- Explicit $N = 4$ check: $\mathfrak{m}_{2,4} = -\frac{1}{5\sqrt{21}}$, differing by the factor
$2k - 3 = 5$ from the unscaled expression $-\frac{1}{\sqrt{(2 \cdot 4 - 1)(2 \cdot 4 - 5)}}$. -/
theorem lobattoMassMatrix_two_four_ne_unscaled :
    lobattoMassMatrix 4 ⟨2, by omega⟩ ⟨4, by omega⟩ ≠
      -1 / Real.sqrt ((2 * (4 : ℝ) - 1) * (2 * (4 : ℝ) - 5)) := by
  rw [lobattoMassMatrix_sub_two_of_two_le (by decide) rfl]
  intro heq
  have hs : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  norm_num at heq; field_simp [hs.ne'] at heq; linarith

/-- Symmetric $N = 4$ check: $\mathfrak{m}_{4,2} = -\frac{1}{5\sqrt{21}}$, differing by the factor
$2k + 1 = 5$ from the unscaled expression $-\frac{1}{\sqrt{(2 \cdot 2 - 1)(2 \cdot 2 + 3)}}$. -/
theorem lobattoMassMatrix_four_two_ne_unscaled :
    lobattoMassMatrix 4 ⟨4, by omega⟩ ⟨2, by omega⟩ ≠
      -1 / Real.sqrt ((2 * (2 : ℝ) - 1) * (2 * (2 : ℝ) + 3)) := by
  rw [lobattoMassMatrix_add_two_of_two_le (by decide) rfl]
  intro heq
  have hs : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  norm_num at heq; field_simp [hs.ne'] at heq; linarith

/-- Complete closed-form entry formula for the 1D Lobatto stiffness matrix $S_N$:
$\mathfrak{s}_{jk} = \pm 1/2$ on the $\{0, 1\} \times \{0, 1\}$ boundary block, $\delta_{jk}$ on
the interior block $j, k \ge 2$, and $0$ on the mixed boundary-interior blocks. -/
theorem lobattoStiffnessMatrix_eq (N : ℕ) (j k : Fin (N + 1)) :
    lobattoStiffnessMatrix N j k =
      if j.val < 2 ∧ k.val < 2 then (if j = k then 1 / 2 else -(1 / 2 : ℝ))
      else if 2 ≤ j.val ∧ 2 ≤ k.val then (if j = k then 1 else 0)
      else 0 := by
  by_cases h1 : j.val < 2 ∧ k.val < 2
  · rw [ite_eq_left h1]
    by_cases h2 : j = k
    · subst h2; simp only [↓reduceIte]
      rcases hj : j.val with _ | _ | m
      · rw [show j = 0 from Fin.ext hj]; exact lobattoStiffnessMatrix_zero_zero N
      · have hN : 1 ≤ N := by have := j.isLt; omega
        rw [show j = ⟨1, by omega⟩ from Fin.ext hj]; exact lobattoStiffnessMatrix_one_one hN
      · omega
    · rw [ite_eq_right fun h ↦ absurd h h2]
      have hjk_val : (j.val = 0 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val = 0) := by
        have : j.val ≠ k.val := fun h ↦ h2 (Fin.ext h); omega
      rcases hjk_val with ⟨hj, hk⟩ | ⟨hj, hk⟩
      · have hN : 1 ≤ N := by have := k.isLt; omega
        rw [show j = 0 from Fin.ext hj, show k = ⟨1, by omega⟩ from Fin.ext hk,
          lobattoStiffnessMatrix_zero_one hN]; norm_num
      · have hN : 1 ≤ N := by have := j.isLt; omega
        rw [show j = ⟨1, by omega⟩ from Fin.ext hj, show k = 0 from Fin.ext hk,
          lobattoStiffnessMatrix_one_zero hN]; norm_num
  · rw [ite_eq_right fun h ↦ absurd h h1]
    by_cases h3 : 2 ≤ j.val ∧ 2 ≤ k.val
    · rw [ite_eq_left h3]
      exact lobattoStiffnessMatrix_of_two_le h3.1 h3.2
    · rw [ite_eq_right fun h ↦ absurd h h3]
      by_cases hj2 : j.val < 2
      · have hk2 : 2 ≤ k.val := by omega
        rcases hj : j.val with _ | _ | m
        · rw [show j = 0 from Fin.ext hj]; exact lobattoStiffnessMatrix_zero_of_two_le hk2
        · have hN : 1 ≤ N := by have := j.isLt; omega
          rw [show j = ⟨1, by omega⟩ from Fin.ext hj]
          exact lobattoStiffnessMatrix_one_of_two_le hN hk2
        · omega
      · have hj2' : 2 ≤ j.val := by omega
        rcases hk : k.val with _ | _ | n
        · rw [show k = 0 from Fin.ext hk]; exact lobattoStiffnessMatrix_of_two_le_zero hj2'
        · have hN : 1 ≤ N := by have := k.isLt; omega
          rw [show k = ⟨1, by omega⟩ from Fin.ext hk]
          exact lobattoStiffnessMatrix_of_two_le_one hN hj2'
        · omega

/-- Closed-form boundary-block entry formula for the 1D Lobatto mass matrix $M_N$: for
$j, k \in \{0, 1\}$, $\mathfrak{m}_{jk} = 2/3$ if $j = k$ and $1/3$ otherwise. -/
theorem lobattoMassMatrix_boundary_eq (N : ℕ) (j k : Fin (N + 1))
    (hj : j.val < 2) (hk : k.val < 2) :
    lobattoMassMatrix N j k = if j = k then 2 / 3 else 1 / 3 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    rcases hj' : j.val with _ | _ | m
    · rw [show j = 0 from Fin.ext hj']; exact lobattoMassMatrix_zero_zero N
    · have hN : 1 ≤ N := by have := j.isLt; omega
      rw [show j = ⟨1, by omega⟩ from Fin.ext hj']; exact lobattoMassMatrix_one_one hN
    · omega
  · rw [ite_eq_right fun h ↦ absurd h hjk]
    have hjk_val : (j.val = 0 ∧ k.val = 1) ∨ (j.val = 1 ∧ k.val = 0) := by
      have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h); omega
    rcases hjk_val with ⟨hj', hk'⟩ | ⟨hj', hk'⟩
    · have hN : 1 ≤ N := by have := k.isLt; omega
      rw [show j = 0 from Fin.ext hj', show k = ⟨1, by omega⟩ from Fin.ext hk']
      exact lobattoMassMatrix_zero_one hN
    · have hN : 1 ≤ N := by have := j.isLt; omega
      rw [show j = ⟨1, by omega⟩ from Fin.ext hj', show k = 0 from Fin.ext hk']
      exact lobattoMassMatrix_one_zero hN

/-! ### 4. Complex Matrix Lifts, Boundary Projector $\Lambda_N$, and Rank-1 Decompositions -/

/-- Complex-lifted Lobatto mass matrix $M_N \in \mathbb{C}^{(N+1)\times(N+1)}$. -/
def lobattoMassMatrixC (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (lobattoMassMatrix N).map Complex.ofReal

/-- Definitional unfolding of `lobattoMassMatrixC`. -/
theorem lobattoMassMatrixC_def (N : ℕ) :
    lobattoMassMatrixC N = (lobattoMassMatrix N).map Complex.ofReal := rfl

@[simp, grind =]
theorem lobattoMassMatrixC_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoMassMatrixC N j k = ((lobattoMassMatrix N j k : ℝ) : ℂ) := rfl

/-- Complex-lifted Lobatto stiffness matrix $S_N \in \mathbb{C}^{(N+1)\times(N+1)}$. -/
def lobattoStiffnessMatrixC (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (lobattoStiffnessMatrix N).map Complex.ofReal

/-- Definitional unfolding of `lobattoStiffnessMatrixC`. -/
theorem lobattoStiffnessMatrixC_def (N : ℕ) :
    lobattoStiffnessMatrixC N = (lobattoStiffnessMatrix N).map Complex.ofReal := rfl

@[simp, grind =]
theorem lobattoStiffnessMatrixC_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoStiffnessMatrixC N j k = ((lobattoStiffnessMatrix N j k : ℝ) : ℂ) := rfl

/-- Complex lift of a real symmetric matrix is Hermitian. -/
theorem isHermitian_map_ofReal {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (hA.apply i j)

/-- Symmetry of `lobattoMassMatrixC`. -/
theorem lobattoMassMatrixC_isSymm (N : ℕ) : (lobattoMassMatrixC N).IsSymm := by
  ext j k; simpa [lobattoMassMatrixC_apply] using congrArg Complex.ofReal
    ((lobattoMassMatrix_isSymm N).apply j k)

/-- Hermitian symmetry of `lobattoMassMatrixC`. -/
theorem lobattoMassMatrixC_isHermitian (N : ℕ) : (lobattoMassMatrixC N).IsHermitian :=
  isHermitian_map_ofReal (lobattoMassMatrix_isSymm N)

/-- Symmetry of `lobattoStiffnessMatrixC`. -/
theorem lobattoStiffnessMatrixC_isSymm (N : ℕ) : (lobattoStiffnessMatrixC N).IsSymm := by
  ext j k; simpa [lobattoStiffnessMatrixC_apply] using congrArg Complex.ofReal
    ((lobattoStiffnessMatrix_isSymm N).apply j k)

/-- Hermitian symmetry of `lobattoStiffnessMatrixC`. -/
theorem lobattoStiffnessMatrixC_isHermitian (N : ℕ) : (lobattoStiffnessMatrixC N).IsHermitian :=
  isHermitian_map_ofReal (lobattoStiffnessMatrix_isSymm N)

/-- Boundary diagonal projector $\Lambda_N = \mathrm{diag}(1, 1, 0, \dots, 0) \in
\mathbb{R}^{(N+1)\times(N+1)}$ selecting the two boundary Lobatto modes $p \in \{0, 1\}$. -/
def lobattoBoundaryProj (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun p : Fin (N + 1) ↦ if p.val < 2 then 1 else 0

/-- Definitional unfolding of `lobattoBoundaryProj`. -/
theorem lobattoBoundaryProj_def (N : ℕ) :
    lobattoBoundaryProj N = Matrix.diagonal fun p : Fin (N + 1) ↦ if p.val < 2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem lobattoBoundaryProj_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoBoundaryProj N j k = if j = k then (if j.val < 2 then 1 else 0) else 0 := by
  simp [lobattoBoundaryProj_def, Matrix.diagonal_apply]

/-- Complex-lifted boundary diagonal projector $\Lambda_N \in \mathbb{C}^{(N+1)\times(N+1)}$. -/
def lobattoBoundaryProjC (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (lobattoBoundaryProj N).map Complex.ofReal

/-- Definitional unfolding of `lobattoBoundaryProjC`. -/
theorem lobattoBoundaryProjC_def (N : ℕ) :
    lobattoBoundaryProjC N = (lobattoBoundaryProj N).map Complex.ofReal := rfl

@[simp, grind =]
theorem lobattoBoundaryProjC_apply (N : ℕ) (j k : Fin (N + 1)) :
    lobattoBoundaryProjC N j k = if j = k then (if j.val < 2 then 1 else 0) else 0 := by
  rw [lobattoBoundaryProjC_def, Matrix.map_apply, lobattoBoundaryProj_apply]
  split_ifs <;> simp

/-- Symmetry of `lobattoBoundaryProj N`. -/
theorem lobattoBoundaryProj_isSymm (N : ℕ) : (lobattoBoundaryProj N).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of `lobattoBoundaryProj N`. -/
theorem lobattoBoundaryProj_posSemidef (N : ℕ) : (lobattoBoundaryProj N).PosSemidef := by
  rw [lobattoBoundaryProj_def, Matrix.posSemidef_diagonal_iff]
  intro p; split_ifs <;> norm_num

/-- Idempotency $\Lambda_N^2 = \Lambda_N$ of `lobattoBoundaryProj N`. -/
@[simp]
theorem lobattoBoundaryProj_mul_self (N : ℕ) :
    lobattoBoundaryProj N * lobattoBoundaryProj N = lobattoBoundaryProj N := by
  rw [lobattoBoundaryProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext p; split_ifs <;> ring

/-- Symmetry of `lobattoBoundaryProjC N`. -/
theorem lobattoBoundaryProjC_isSymm (N : ℕ) : (lobattoBoundaryProjC N).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, lobattoBoundaryProjC_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hjk : j ≠ k := fun h ↦ hkj h.symm
    simp [hkj, hjk]

/-- Hermitian symmetry of `lobattoBoundaryProjC N`. -/
theorem lobattoBoundaryProjC_isHermitian (N : ℕ) : (lobattoBoundaryProjC N).IsHermitian :=
  isHermitian_map_ofReal (lobattoBoundaryProj_isSymm N)

/-- Left-multiplying any matrix by `lobattoBoundaryProjC N1` retains rows $0, 1$ and zeroes
interior rows $i \ge 2$. -/
@[simp, grind =]
theorem lobattoBoundaryProjC_mul_apply {N1 : ℕ} {n : Type*}
    (U : Matrix (Fin (N1 + 1)) n ℂ) (i : Fin (N1 + 1)) (j : n) :
    (lobattoBoundaryProjC N1 * U) i j = if i.val < 2 then U i j else 0 := by
  simp only [Matrix.mul_apply, lobattoBoundaryProjC_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; split_ifs <;> simp
  · intro m _ hmi; simp [hmi.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Right-multiplying any matrix by `lobattoBoundaryProjC N2` retains columns $0, 1$ and zeroes
interior columns $j \ge 2$. -/
@[simp, grind =]
theorem mul_lobattoBoundaryProjC_apply {m : Type*} {N2 : ℕ}
    (U : Matrix m (Fin (N2 + 1)) ℂ) (i : m) (j : Fin (N2 + 1)) :
    (U * lobattoBoundaryProjC N2) i j = if j.val < 2 then U i j else 0 := by
  simp only [Matrix.mul_apply, lobattoBoundaryProjC_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]; split_ifs <;> simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Applying `lobattoBoundaryProjC N` to a vector retains entries $0, 1$ and zeroes $p \ge 2$. -/
@[simp, grind =]
theorem lobattoBoundaryProjC_mulVec_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (p : Fin (N + 1)) :
    (lobattoBoundaryProjC N *ᵥ v) p = if p.val < 2 then v p else 0 := by
  simp only [Matrix.mulVec, dotProduct, lobattoBoundaryProjC_apply]
  rw [Finset.sum_eq_single p]
  · simp only [↓reduceIte]; split_ifs <;> simp
  · intro q _ hqp; simp [hqp.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Idempotency $\Lambda_N^2 = \Lambda_N$ of `lobattoBoundaryProjC N`. -/
@[simp]
theorem lobattoBoundaryProjC_idempotent (N : ℕ) :
    lobattoBoundaryProjC N * lobattoBoundaryProjC N = lobattoBoundaryProjC N := by
  ext j k
  rw [lobattoBoundaryProjC_mul_apply, lobattoBoundaryProjC_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- Fundamental 1D endpoint pairing identity $\phi_j(1)\phi_k(1) + \phi_j(-1)\phi_k(-1) =
(\Lambda_N)_{jk}$ for all $N \in \mathbb{N}$ and $j, k \in \mathrm{Fin}(N + 1)$. -/
theorem lobattoPoly_endpoint_pair_eq_boundaryProj (N : ℕ) (j k : Fin (N + 1)) :
    (lobattoPoly j.val).eval 1 * (lobattoPoly k.val).eval 1 +
      (lobattoPoly j.val).eval (-1) * (lobattoPoly k.val).eval (-1) =
        lobattoBoundaryProj N j k := by
  rw [lobattoPoly_eval_one, lobattoPoly_eval_one, lobattoPoly_eval_neg_one,
    lobattoPoly_eval_neg_one, lobattoBoundaryProj_apply]
  by_cases hjk : j = k
  · subst hjk
    rcases hj : j.val with _ | _ | m <;> simp
  · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    rw [ite_eq_right fun h ↦ absurd h hjk]
    rcases hj : j.val with _ | _ | m <;> rcases hk : k.val with _ | _ | n <;>
      simp [hj, hk] at hne ⊢

/-- Rank-1 outer-product decomposition of $\Lambda_1 H A_2$ for $N_1 \ge 1$:
$\Lambda_1 H A_2 = e_0 \otimes (H_{0,\cdot}^\top A_2) + e_1 \otimes (H_{1,\cdot}^\top A_2)$. -/
theorem lobattoBoundaryProjC_mul_mul_eq_vecMulVec {N1 N2 : ℕ} (hN1 : 1 ≤ N1)
    (H : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ)
    (A2 : Matrix (Fin (N2 + 1)) (Fin (N2 + 1)) ℂ) :
    lobattoBoundaryProjC N1 * H * A2 =
      Matrix.vecMulVec (Pi.single 0 1) (Matrix.vecMul (fun q2 ↦ H 0 q2) A2) +
        Matrix.vecMulVec (Pi.single ⟨1, by omega⟩ 1)
          (Matrix.vecMul (fun q2 ↦ H ⟨1, by omega⟩ q2) A2) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [lobattoBoundaryProjC_mul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
  rcases hi : i.val with _ | _ | m
  · have hi0 : i = 0 := Fin.ext hi
    have h01 : (0 : Fin (N1 + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [hi0]; simp [h01]
  · have hi1 : i = ⟨1, by omega⟩ := Fin.ext hi
    have h10 : (⟨1, by omega⟩ : Fin (N1 + 1)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [hi1]; simp [h10]
  · have hi0 : i ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hi; omega
    have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by rw [h] at hi; simp at hi
    simp [hi0, hi1]

/-- Rank-1 outer-product decomposition of $A_1 H \Lambda_2$ for $N_2 \ge 1$:
$A_1 H \Lambda_2 = (A_1 H_{\cdot,0}) \otimes e_0^\top + (A_1 H_{\cdot,1}) \otimes e_1^\top$. -/
theorem mul_mul_lobattoBoundaryProjC_eq_vecMulVec {N1 N2 : ℕ} (hN2 : 1 ≤ N2)
    (A1 : Matrix (Fin (N1 + 1)) (Fin (N1 + 1)) ℂ)
    (H : Matrix (Fin (N1 + 1)) (Fin (N2 + 1)) ℂ) :
    A1 * H * lobattoBoundaryProjC N2 =
      Matrix.vecMulVec (A1 *ᵥ fun q1 ↦ H q1 0) (Pi.single 0 1) +
        Matrix.vecMulVec (A1 *ᵥ fun q1 ↦ H q1 ⟨1, by omega⟩)
          (Pi.single ⟨1, by omega⟩ 1) := by
  ext i j
  rw [mul_lobattoBoundaryProjC_apply]
  simp only [Matrix.mul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rcases hj : j.val with _ | _ | m
  · have hj0 : j = 0 := Fin.ext hj
    have h01 : (0 : Fin (N2 + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [hj0]; simp [h01]
  · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
    have h10 : (⟨1, by omega⟩ : Fin (N2 + 1)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [hj1]; simp [h10]
  · have hj0 : j ≠ 0 := fun h ↦ by rw [h, Fin.val_zero] at hj; omega
    have hj1 : j ≠ ⟨1, by omega⟩ := fun h ↦ by rw [h] at hj; simp at hj
    simp [hj0, hj1]

end Papers.arxiv_2405_16291
