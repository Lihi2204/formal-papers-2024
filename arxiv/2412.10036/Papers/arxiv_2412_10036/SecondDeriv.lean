module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_10036.ExpSeries
public import Papers.arxiv_2412_10036.FirstDeriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_10036.GaussianKernel

/-!
# Section 4 (Orders 4 and 6): Second-Derivative Gaussian RBF-HFD Formulas

This module formalizes Section 4, Subsection 4.1, and
rows 1–2 of Table 2 of Yadav, Satyanarayana, and Sreedhar
(`arXiv:2412.10036v1`), together with the general even-symmetric 1D second-derivative collocation,
saddle-point reduction, and local truncation error engine shared by Orders 4, 6, 8, and 10:

1. **General saddle-point reduction**: `fullD2System_iff_reduced` proves exact equivalence between
   the augmented symmetric $(n_S + n_M + 2) \times (n_S + n_M + 2)$ Gaussian collocation system
   (with $\alpha_0$ and Lagrange multiplier $\gamma$) and the reduced dimensionless system
   `mkD2Matrix sPos mPos` (eliminating $\alpha_0 = -2 \sum_j \alpha_j$ and subtracting row $0$).
2. **Generic LTE engine**: `symSecondDerivApprox`, `symSecondDerivLTE`, and
   `symSecondDerivLTE_sub_polyTau_isBigO` reduce local truncation error analysis to finite
   polynomial identities for any symmetric 1D second-derivative RBF-HFD stencil.
3. **Order 4 formula** (Table 2, row 1): exact `weightsD2Ord4`, `O(t^4)` Taylor expansions
   matching Table 2, flat-limit convergence to $(6/5, -1/10)$ ($\alpha_0 = -12/5$), and `O(h^6)`
   local truncation error `lteD2Ord4_isBigO` (together with `paper_table2_ord4_lte_discrepancy`).
4. **Order 6 formula** (Subsection 4.1, Eq. 11, Table 2, row 2): exact `weightsD2Ord6`, `O(t^4)`
   Taylor expansions matching Table 2, flat-limit convergence to $(3/44, 12/11, -2/11)$
   ($\alpha_0 = -51/22$), `O(h^8)` local truncation error `lteD2Ord6_isBigO`, and
   `paper_table2_ord6_lte_discrepancy` documenting the sign/factor reversal on line 493.

## Main declarations

* `Papers.arxiv_2412_10036.d2Phi1DExp`, `Papers.arxiv_2412_10036.d4Phi1DExp`,
  `Papers.arxiv_2412_10036.mkD2Matrix`, `Papers.arxiv_2412_10036.mkD2Rhs`,
  `Papers.arxiv_2412_10036.fullD2System_iff_reduced`
* `Papers.arxiv_2412_10036.symSecondDerivApprox`,
  `Papers.arxiv_2412_10036.symSecondDerivLTE`,
  `Papers.arxiv_2412_10036.symSecondDerivLTE_sub_polyTau_isBigO`
* `Papers.arxiv_2412_10036.weightsD2Ord4`,
  `Papers.arxiv_2412_10036.weightsD2Ord4_spec`,
  `Papers.arxiv_2412_10036.weightsD2Ord4_isBigO`,
  `Papers.arxiv_2412_10036.weightsD2Ord4_flat_limit`,
  `Papers.arxiv_2412_10036.lteD2Ord4_isBigO`,
  `Papers.arxiv_2412_10036.paper_table2_ord4_lte_discrepancy`
* `Papers.arxiv_2412_10036.weightsD2Ord6`,
  `Papers.arxiv_2412_10036.weightsD2Ord6_spec`,
  `Papers.arxiv_2412_10036.weightsD2Ord6_isBigO`,
  `Papers.arxiv_2412_10036.weightsD2Ord6_flat_limit`,
  `Papers.arxiv_2412_10036.lteD2Ord6_isBigO`,
  `Papers.arxiv_2412_10036.paper_table2_ord6_lte_discrepancy`

## Source correspondence

* Section 4 (`\label{Second_derivative_approximation}`, lines 364–378) and Table 2 rows 1–2
  (`\label{Table2_RBF_HFD}`, lines 464–494) of `main.tex`
  (`arXiv:2412.10036v1`).

## Formalization Notes

* Table 2, Order 4 (line 475, right column): reports $\tau_0 \approx \frac{h^4}{90} u^{(6)}$
  instead of $-\frac{h^4}{200} u^{(6)}$ (matching the left column's $-1/200$); see
  `paper_table2_ord4_lte_discrepancy`.
* Table 2, Order 6 (line 493): left column prints prefactor $\frac{-23 h^6}{2520}$ instead of
  $\frac{23 h^6}{55440}$ (wrong sign and factor $22$) before
  $(2520 \varepsilon^6 u'' + 756 \varepsilon^4 u^{(4)} + 54 \varepsilon^2 u^{(6)} + u^{(8)})$,
  and the right column prints $-\frac{23 h^6}{5040} u^{(8)}$; see
  `paper_table2_ord6_lte_discrepancy`.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. Dimensionless Gaussian Collocation Entries and Saddle-Point Reduction -/

/-- Exact `ExpPoly` entry $h^2 \partial_x^2 \phi(x - y)|_{x - y = d h} =
(-2 t + 4 d^2 t^2) e^{-d^2 t}$ for grid offset $d \in \mathbb{Z}$. -/
def d2Phi1DExp (d : ℤ) : ExpPoly :=
  [⟨-2, 1, -(d * d)⟩, ⟨4 * d * d, 2, -(d * d)⟩]

/-- Exact `ExpPoly` entry $h^4 \partial_x^4 \phi(x - y)|_{x - y = d h} =
(12 t^2 - 48 d^2 t^3 + 16 d^4 t^4) e^{-d^2 t}$ for grid offset $d \in \mathbb{Z}$. -/
def d4Phi1DExp (d : ℤ) : ExpPoly :=
  [⟨12, 2, -(d * d)⟩, ⟨-48 * d * d, 3, -(d * d)⟩, ⟨16 * d ^ 4, 4, -(d * d)⟩]

/-- Build the exact $(n_S + n_M) \times (n_S + n_M)$ reduced even-symmetric 1D second-derivative
Gaussian collocation matrix in dimensionless variable $t = \varepsilon^2 h^2$ for positive node
offsets `sPos` and Hermite derivative offsets `mPos`, eliminating $\alpha_0 = -2 \sum \alpha_i$
and subtracting the center-node equation $x_0$. -/
def mkD2Matrix {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ) :
    Matrix (Fin (nS + nM)) (Fin (nS + nM)) ExpPoly :=
  Matrix.of fun r c ↦
    Fin.addCases
      (fun rS ↦
        let j := sPos rS
        Fin.addCases
          (fun cS ↦ phi1DExp (j - sPos cS) ++ phi1DExp (j + sPos cS) ++
            (phi1DExp j).scale (-2) ++ (phi1DExp (sPos cS)).scale (-2) ++ [⟨2, 0, 0⟩])
          (fun cM ↦ d2Phi1DExp (j - mPos cM) ++ d2Phi1DExp (j + mPos cM) ++
            (d2Phi1DExp (mPos cM)).scale (-2)) c)
      (fun rM ↦
        let k := mPos rM
        Fin.addCases
          (fun cS ↦ d2Phi1DExp (k - sPos cS) ++ d2Phi1DExp (k + sPos cS) ++
            (d2Phi1DExp k).scale (-2))
          (fun cM ↦ d4Phi1DExp (k - mPos cM) ++ d4Phi1DExp (k + mPos cM)) c) r

/-- Build the exact right-hand side vector for `mkD2Matrix sPos mPos`. -/
def mkD2Rhs {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ) :
    Fin (nS + nM) → ExpPoly :=
  Fin.addCases (motive := fun _ ↦ ExpPoly)
    (fun rS ↦ d2Phi1DExp (sPos rS) ++ (d2Phi1DExp 0).neg)
    (fun rM ↦ d4Phi1DExp (mPos rM))

private theorem d2Phi1DExp_eval (d : ℤ) (ε h : ℝ) :
    (d2Phi1DExp d).eval (ε ^ 2 * h ^ 2) =
      h ^ 2 * iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((d : ℝ) * h) := by
  rw [iteratedDeriv_two_gaussian1D, gaussian1D_def]
  dsimp only [d2Phi1DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero,
    Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  have hexp : Real.exp (-((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * ((d : ℝ) * h) ^ 2)) := by
    congr 1; ring
  rw [hexp]
  ring

private theorem d4Phi1DExp_eval (d : ℤ) (ε h : ℝ) :
    (d4Phi1DExp d).eval (ε ^ 2 * h ^ 2) =
      h ^ 4 * iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) ((d : ℝ) * h) := by
  rw [iteratedDeriv_four_gaussian1D, gaussian1D_def]
  dsimp only [d4Phi1DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg]
  have hexp : Real.exp (-((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * ((d : ℝ) * h) ^ 2)) := by
    congr 1; ring
  rw [hexp]
  ring

private theorem phi1DExp_eval (d : ℤ) (ε h : ℝ) :
    (phi1DExp d).eval (ε ^ 2 * h ^ 2) = gaussian1D ε ((d : ℝ) * h) 0 := by
  rw [phi1DExp_eval_eq, gaussian1D_def, sub_zero,
    show -((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2) = -(ε ^ 2 * ((d : ℝ) * h) ^ 2) by ring]

/-- **Generic equivalence between the full symmetric 1D second-derivative RBF-HFD saddle-point
system** (in unknowns `(a, α₀, b, γ)` representing `(αᵢ)_{i ∈ sPos}, α₀, (βₖ)_{k ∈ mPos}, γ`
with center equation $x_0$, symmetric positive-node equations $x_j = j h$, Hermite equations at
$m_k h$, and constant exactness $\alpha_0 + 2 \sum_i \alpha_i = 0$) **and the reduced dimensionless
system** `mkD2Matrix sPos mPos`, valid for all `sPos, mPos`, all $\varepsilon \in \mathbb{R}$,
and all $h \neq 0$. -/
theorem fullD2System_iff_reduced {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    {ε h : ℝ} (hh : h ≠ 0) (α : Fin nS → ℝ) (α₀ : ℝ) (β : Fin nM → ℝ) (γ : ℝ) :
    ((α₀ + 2 * ∑ j, α j = 0) ∧
      (α₀ + 2 * ∑ j, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j +
        2 * ∑ k, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos k : ℝ) * h) * β k + γ =
        iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) 0) ∧
      (∀ i : Fin nS,
        gaussian1D ε ((sPos i : ℝ) * h) 0 * α₀ +
          ∑ j, (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
            gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j +
          ∑ k, (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i - mPos k : ℤ) : ℝ) * h) +
            iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) * β k +
          γ = iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((sPos i : ℝ) * h)) ∧
      (∀ r : Fin nM,
        iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos r : ℝ) * h) * α₀ +
          ∑ j, (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((mPos r - sPos j : ℤ) : ℝ) * h) +
            iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((mPos r + sPos j : ℤ) : ℝ) * h)) * α j +
          ∑ k, (iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) (((mPos r - mPos k : ℤ) : ℝ) * h) +
            iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) (((mPos r + mPos k : ℤ) : ℝ) * h)) * β k =
          iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) ((mPos r : ℝ) * h))) ↔
      (α₀ = -2 * ∑ j, α j ∧
       γ = iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) 0 - α₀ -
         2 * ∑ j, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j -
         2 * ∑ k, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos k : ℝ) * h) * β k ∧
       evalMatrix (mkD2Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
           Fin.addCases (fun j ↦ h ^ 2 * α j) β =
         evalVec (mkD2Rhs sPos mPos) (ε ^ 2 * h ^ 2)) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hrowS_eq : ∀ i : Fin nS,
      (evalMatrix (mkD2Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h ^ 2 * α j) β) (Fin.castAdd nM i) =
        evalVec (mkD2Rhs sPos mPos) (ε ^ 2 * h ^ 2) (Fin.castAdd nM i) ↔
      h ^ 2 * ((gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j, α j) +
        ∑ j, (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
          gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j +
        ∑ k, (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i - mPos k : ℤ) : ℝ) * h) +
          iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) * β k) -
        (-2 * ∑ j, α j + 2 * ∑ j, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j +
          2 * ∑ k, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos k : ℝ) * h) * β k)) =
      h ^ 2 * (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((sPos i : ℝ) * h) -
        iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) 0) := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkD2Matrix, mkD2Rhs, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_append, ExpPoly.eval_scale, ExpPoly.eval_neg, ExpPoly.eval_cons,
      ExpPoly.eval_nil, ExpTerm.eval_def, phi1DExp_eval, d2Phi1DExp_eval]
    simp only [Int.cast_ofNat, pow_zero, mul_one, zero_mul, Real.exp_zero, Int.cast_zero,
      add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hs_sum :
        (∑ x : Fin nS,
          (gaussian1D ε (((sPos i - sPos x : ℤ) : ℝ) * h) 0 +
            gaussian1D ε (((sPos i + sPos x : ℤ) : ℝ) * h) 0 +
            (-2 : ℤ) * gaussian1D ε ((sPos i : ℝ) * h) 0 +
            (-2 : ℤ) * gaussian1D ε ((sPos x : ℝ) * h) 0 + 2) * (h ^ 2 * α x)) =
        h ^ 2 * (gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j : Fin nS, α j) +
          ∑ j : Fin nS, (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
            gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j + 2 * ∑ j : Fin nS, α j -
          2 * ∑ j : Fin nS, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j) := by
      simp only [Int.cast_neg, Int.cast_ofNat, mul_sub, mul_add]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hm_sum :
        (∑ x : Fin nM,
          (h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
              (((sPos i - mPos x : ℤ) : ℝ) * h) +
            h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
              (((sPos i + mPos x : ℤ) : ℝ) * h) +
            (-2 : ℤ) * (h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
              ((mPos x : ℝ) * h))) * β x) =
        h ^ 2 * (∑ k : Fin nM, (iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
            (((sPos i - mPos k : ℤ) : ℝ) * h) +
          iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) * β k -
          2 * ∑ k : Fin nM, iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
            ((mPos k : ℝ) * h) * β k) := by
      simp only [Int.cast_neg, Int.cast_ofNat, mul_sub]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hs_sum, hm_sum]
    have hsum_simp1 :
        (∑ x : Fin nS, gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * α x)) =
        gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j : Fin nS, α j) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_simp2 : (∑ x : Fin nS, (-2 : ℝ) * α x) = -2 * ∑ j : Fin nS, α j := by
      rw [← Finset.mul_sum]
    have hsum_simp3 : (∑ x : Fin nS, (2 : ℝ) * (gaussian1D ε ((sPos x : ℝ) * h) 0 * α x)) =
        2 * ∑ j : Fin nS, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j := by
      rw [← Finset.mul_sum]
    have hsum_simp4 : (∑ x : Fin nM, (2 : ℝ) * (iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
        ((mPos x : ℝ) * h) * β x)) =
        2 * ∑ k : Fin nM, iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) ((mPos k : ℝ) * h) * β k := by
      rw [← Finset.mul_sum]
    have hnorm :
        h ^ 2 *
            (gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j : Fin nS, α j) +
              ∑ j : Fin nS,
                (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
                  gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j +
              2 * ∑ j : Fin nS, α j -
              2 * ∑ j : Fin nS, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j) +
          h ^ 2 *
            (∑ k : Fin nM,
                (iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((sPos i - mPos k : ℤ) : ℝ) * h) +
                  iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) *
                  β k -
              2 * ∑ k : Fin nM, iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
                ((mPos k : ℝ) * h) * β k) =
        h ^ 2 *
          ((gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j : Fin nS, α j) +
            ∑ j : Fin nS,
              (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
                gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j +
            ∑ k : Fin nM,
              (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i - mPos k : ℤ) : ℝ) * h) +
                iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) *
                β k) -
            (-2 * ∑ j : Fin nS, α j +
              2 * ∑ j : Fin nS, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j +
              2 * ∑ k : Fin nM, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0)
                ((mPos k : ℝ) * h) * β k)) := by
      ring
    rw [hsum_simp1, hsum_simp2, hsum_simp3, hsum_simp4, hnorm]
    constructor <;> intro heq <;> linarith
  have hrowM_eq : ∀ r : Fin nM,
      (evalMatrix (mkD2Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h ^ 2 * α j) β) (Fin.natAdd nS r) =
        evalVec (mkD2Rhs sPos mPos) (ε ^ 2 * h ^ 2) (Fin.natAdd nS r) ↔
      h ^ 4 * (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos r : ℝ) * h) * (-2 * ∑ j, α j) +
        ∑ j, (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((mPos r - sPos j : ℤ) : ℝ) * h) +
          iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((mPos r + sPos j : ℤ) : ℝ) * h)) * α j +
        ∑ k, (iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) (((mPos r - mPos k : ℤ) : ℝ) * h) +
          iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) (((mPos r + mPos k : ℤ) : ℝ) * h)) * β k) =
      h ^ 4 * iteratedDeriv 4 (fun x ↦ gaussian1D ε x 0) ((mPos r : ℝ) * h) := by
    intro r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkD2Matrix, mkD2Rhs, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_append, ExpPoly.eval_scale, d2Phi1DExp_eval, d4Phi1DExp_eval]
    have hs_sum :
        (∑ x : Fin nS,
          (h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((mPos r - sPos x : ℤ) : ℝ) * h) +
            h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((mPos r + sPos x : ℤ) : ℝ) * h) +
            (-2 : ℤ) * (h ^ 2 * iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) ((mPos r : ℝ) * h))) *
            (h ^ 2 * α x)) =
        h ^ 4 * (iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) ((mPos r : ℝ) * h) * (-2 * ∑ j, α j) +
          ∑ j : Fin nS, (iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0)
              (((mPos r - sPos j : ℤ) : ℝ) * h) +
            iteratedDeriv 2 (fun z ↦ gaussian1D ε z 0) (((mPos r + sPos j : ℤ) : ℝ) * h)) *
            α j) := by
      simp only [Int.cast_neg, Int.cast_ofNat, mul_add]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hm_sum :
        (∑ x : Fin nM,
          (h ^ 4 * iteratedDeriv 4 (fun z ↦ gaussian1D ε z 0) (((mPos r - mPos x : ℤ) : ℝ) * h) +
            h ^ 4 * iteratedDeriv 4 (fun z ↦ gaussian1D ε z 0) (((mPos r + mPos x : ℤ) : ℝ) * h)) *
            β x) =
        h ^ 4 * ∑ k : Fin nM, (iteratedDeriv 4 (fun z ↦ gaussian1D ε z 0)
            (((mPos r - mPos k : ℤ) : ℝ) * h) +
          iteratedDeriv 4 (fun z ↦ gaussian1D ε z 0) (((mPos r + mPos k : ℤ) : ℝ) * h)) * β k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hs_sum, hm_sum, ← mul_add]
  constructor
  · rintro ⟨hc, h0, hS, hM⟩
    have hα₀ : α₀ = -2 * ∑ j, α j := by linarith
    have hγ : γ = iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) 0 - α₀ -
        2 * ∑ j, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j -
        2 * ∑ k, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos k : ℝ) * h) * β k := by
      linarith
    refine ⟨hα₀, hγ, ?_⟩
    ext idx
    induction idx using Fin.addCases with
    | left i =>
      rw [hrowS_eq i]
      have hSi := hS i
      rw [hα₀] at hSi
      have hsub :
          (gaussian1D ε ((sPos i : ℝ) * h) 0 * (-2 * ∑ j, α j) +
            ∑ j, (gaussian1D ε (((sPos i - sPos j : ℤ) : ℝ) * h) 0 +
              gaussian1D ε (((sPos i + sPos j : ℤ) : ℝ) * h) 0) * α j +
            ∑ k, (iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i - mPos k : ℤ) : ℝ) * h) +
              iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) (((sPos i + mPos k : ℤ) : ℝ) * h)) *
              β k) -
            (-2 * ∑ j, α j + 2 * ∑ j, gaussian1D ε ((sPos j : ℝ) * h) 0 * α j +
              2 * ∑ k, iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((mPos k : ℝ) * h) * β k) =
          iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) ((sPos i : ℝ) * h) -
            iteratedDeriv 2 (fun x ↦ gaussian1D ε x 0) 0 := by linarith
      rw [hsub]
    | right r =>
      rw [hrowM_eq r]
      have hMr := hM r
      rw [hα₀] at hMr
      rw [hMr]
  · rintro ⟨hα₀, hγ, hred⟩
    refine ⟨by linarith, by linarith, fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := (hrowS_eq i).mp (congrFun hred (Fin.castAdd nM i))
      have hsc := mul_left_cancel₀ hh2 hi
      rw [hα₀]
      linarith
    · have hr := (hrowM_eq r).mp (congrFun hred (Fin.natAdd nS r))
      have hsc := mul_left_cancel₀ hh4 hr
      rw [hα₀]
      exact hsc

/-! ### 2. Generic Local Truncation Error Engine for Symmetric 1D Second-Derivative Stencils -/

/-- General even-symmetric 1D Hermite finite-difference approximation of $u''(x_0)$ with
dimensionless function weights `a i` at $\pm s_i h$ (where $a_0 = -2 \sum_i a_i$) and
second-derivative weights `b k` at $\pm m_k h$:
$$\sum_i \frac{a_i}{h^2} \bigl(u(x_0 - s_i h) + u(x_0 + s_i h) - 2 u(x_0)\bigr) +
  \sum_k b_k \bigl(u''(x_0 - m_k h) + u''(x_0 + m_k h)\bigr).$$ -/
noncomputable def symSecondDerivApprox {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  (∑ i : Fin nS, (a i / h ^ 2) * (u (x₀ - sPos i * h) + u (x₀ + sPos i * h) - 2 * u x₀)) +
  (∑ k : Fin nM, b k * (iteratedDeriv 2 u (x₀ - mPos k * h) +
    iteratedDeriv 2 u (x₀ + mPos k * h)))

theorem symSecondDerivApprox_def {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) :
    symSecondDerivApprox sPos mPos a b u x₀ h =
      (∑ i : Fin nS, (a i / h ^ 2) * (u (x₀ - sPos i * h) + u (x₀ + sPos i * h) - 2 * u x₀)) +
      (∑ k : Fin nM, b k * (iteratedDeriv 2 u (x₀ - mPos k * h) +
        iteratedDeriv 2 u (x₀ + mPos k * h))) := rfl

/-- Local truncation error $\tau_0 = \mathrm{approx} - u''(x_0)$ of a symmetric 1D
second-derivative RBF-HFD formula. -/
noncomputable def symSecondDerivLTE {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  symSecondDerivApprox sPos mPos a b u x₀ h - iteratedDeriv 2 u x₀

theorem symSecondDerivLTE_def {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) :
    symSecondDerivLTE sPos mPos a b u x₀ h =
      symSecondDerivApprox sPos mPos a b u x₀ h - iteratedDeriv 2 u x₀ := rfl

/-- Truncated polynomial surrogate of `symSecondDerivLTE` obtained by replacing `a, b` with
rational polynomials `pa, pb / D` in $t = \varepsilon^2 h^2$ and replacing shifted values of $u$
and $u''$ by their Taylor polynomials up to order $2r + 2$. -/
noncomputable def symSecondDerivPolyTau {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (u : ℝ → ℝ) (x₀ ε h : ℝ) : ℝ :=
  (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    (2 * ∑ m ∈ Finset.range (r + 1),
      (sPos i ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
        iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) +
  (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    (2 * ∑ m ∈ Finset.range (r + 1),
      (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
        iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) -
  iteratedDeriv 2 u x₀

theorem symSecondDerivPolyTau_def {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (u : ℝ → ℝ) (x₀ ε h : ℝ) :
    symSecondDerivPolyTau sPos mPos pa pb D r u x₀ ε h =
      (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        (2 * ∑ m ∈ Finset.range (r + 1),
          (sPos i ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
            iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) +
      (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        (2 * ∑ m ∈ Finset.range (r + 1),
          (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) -
      iteratedDeriv 2 u x₀ := rfl

private theorem sym_shift_div_sq_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {r : ℕ}
    (hu : ContDiff ℝ ((2 * r + 4 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ (u (x₀ - c * h) + u (x₀ + c * h) - 2 * u x₀) / h ^ 2 -
      (2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
          iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have hm := taylor_shift_1D_isBigO (u := u) (x₀ := x₀) (c := -c) (N := 2 * r + 4) hu
  have hp := taylor_shift_1D_isBigO (u := u) (x₀ := x₀) (c := c) (N := 2 * r + 4) hu
  have hadd : (fun h : ℝ ↦ (u (x₀ + -c * h) -
      ∑ k ∈ Finset.range (2 * r + 4),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) +
      (u (x₀ + c * h) - ∑ k ∈ Finset.range (2 * r + 4),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 4) :=
    (hm.add hp).mono nhdsWithin_le_nhds
  have hsum_eq : ∀ h : ℝ,
      (∑ k ∈ Finset.range (2 * r + 4),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) +
      (∑ k ∈ Finset.range (2 * r + 4),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) - 2 * u x₀ =
      h ^ 2 * (2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
          iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)) := by
    intro h
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ n : ℕ,
        ∑ k ∈ Finset.range (2 * n + 2),
          (((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k +
            (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) - 2 * u x₀ =
        h ^ 2 * (2 * ∑ m ∈ Finset.range n,
          (c ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
            iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)) := by
      intro n
      induction n with
      | zero =>
        simp only [Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
          pow_zero, pow_one, div_one, iteratedDeriv_zero, one_mul, mul_one]
        ring
      | succ n ih =>
        rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 by omega]
        nth_rw 1 [Finset.sum_range_succ, Finset.sum_range_succ]
        nth_rw 2 [Finset.sum_range_succ]
        have heven : (-c) ^ (2 * n + 2) = c ^ (2 * n + 2) := by
          rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_sq, ← pow_mul]
        have hodd : (-c) ^ (2 * n + 3) = -(c ^ (2 * n + 3)) := by
          calc (-c) ^ (2 * n + 3) = (-c) ^ (2 * n + 2) * (-c) := pow_succ (-c) (2 * n + 2)
            _ = c ^ (2 * n + 2) * (-c) := by rw [heven]
            _ = -(c ^ (2 * n + 3)) := by rw [pow_succ]; ring
        rw [show (2 * n + 2) + 1 = 2 * n + 3 by omega, heven, hodd]
        have hind :
            ∑ k ∈ Finset.range (2 * n + 2),
              (((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k +
                (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =
            2 * u x₀ + h ^ 2 * (2 * ∑ m ∈ Finset.range n,
              (c ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
                iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)) := by
          linarith
        rw [hind, show 2 * n + 2 = (2 * n) + 2 by omega]
        rw [show h ^ (2 * n + 2) = h ^ 2 * h ^ (2 * n) by rw [add_comm, pow_add]]
        ring
    simpa [show 2 * (r + 1) + 2 = 2 * r + 4 by omega] using hpair (r + 1)
  have hdiv := hadd.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ (h ^ 2)⁻¹) (𝓝[≠] 0))
  refine hdiv.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have hs := hsum_eq h
    have hx : x₀ + -c * h = x₀ - c * h := by ring
    rw [hx]
    have hnum : (u (x₀ - c * h) - ∑ k ∈ Finset.range (2 * r + 4),
          ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) +
        (u (x₀ + c * h) - ∑ k ∈ Finset.range (2 * r + 4),
          (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =
        (u (x₀ - c * h) + u (x₀ + c * h) - 2 * u x₀) -
          h ^ 2 * (2 * ∑ m ∈ Finset.range (r + 1),
            (c ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
              iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)) := by
      linarith
    rw [hnum]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    rw [show 2 * r + 4 = (2 * r + 2) + 2 by omega, pow_add]
    field_simp

private theorem sym_deriv2_shift_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {r : ℕ}
    (hu : ContDiff ℝ ((2 * r + 4 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ (iteratedDeriv 2 u (x₀ - c * h) + iteratedDeriv 2 u (x₀ + c * h)) -
      (2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m))) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have hu' : ContDiff ℝ (((2 * r + 2 + 2 : ℕ) : ℕ∞)) u := by
    simpa [Nat.add_assoc] using hu
  have hm := taylor_shift_deriv2_1D_isBigO (u := u) (x₀ := x₀) (c := -c) (N := 2 * r + 2) hu'
  have hp := taylor_shift_deriv2_1D_isBigO (u := u) (x₀ := x₀) (c := c) (N := 2 * r + 2) hu'
  refine (hm.add hp).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hx : x₀ + -c * h = x₀ - c * h := by ring
  rw [hx]
  have hsum_eq :
      (∑ k ∈ Finset.range (2 * r + 2),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 2) u x₀ * h ^ k) +
      (∑ k ∈ Finset.range (2 * r + 2),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 2) u x₀ * h ^ k) =
      2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m) := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ n : ℕ,
        ∑ k ∈ Finset.range (2 * n),
          (((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 2) u x₀ * h ^ k +
            (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 2) u x₀ * h ^ k) =
        2 * ∑ m ∈ Finset.range n,
          (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have heven : (-c) ^ (2 * n) = c ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
        have hodd : (-c) ^ (2 * n + 1) = -(c ^ (2 * n + 1)) := by
          calc (-c) ^ (2 * n + 1) = (-c) ^ (2 * n) * (-c) := pow_succ (-c) (2 * n)
            _ = c ^ (2 * n) * (-c) := by rw [heven]
            _ = -(c ^ (2 * n + 1)) := by rw [pow_succ]; ring
        rw [heven, hodd]
        ring
    simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using hpair (r + 1)
  linarith

private theorem intPoly_eval_cont_d2 (q : IntPoly) :
    Continuous (fun t : ℝ ↦ IntPoly.eval q t) := by
  induction q with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

/-- **Master analytic reduction for 1D second-derivative LTE**: if the dimensionless weights
`a(t), b(t)` match `pa(t)/D, pb(t)/D` to `O(t^{r+1})` on `𝓝 0`, then `symSecondDerivLTE` matches
its polynomial surrogate `symSecondDerivPolyTau` to `O(h^{2r+2})` on `𝓝[≠] 0` for every smooth
`u` and every `ε ∈ ℝ`. -/
theorem symSecondDerivLTE_sub_polyTau_isBigO {nS nM : ℕ}
    (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : ℝ → Fin nS → ℝ) (b : ℝ → Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (ha : ∀ i, (fun t ↦ a t i - IntPoly.eval (pa i) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    (hb : ∀ k, (fun t ↦ b t k - IntPoly.eval (pb k) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    {u : ℝ → ℝ} (hu : ContDiff ℝ ((2 * r + 4 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symSecondDerivLTE sPos mPos (a (ε ^ 2 * h ^ 2)) (b (ε ^ 2 * h ^ 2)) u x₀ h -
      symSecondDerivPolyTau sPos mPos pa pb D r u x₀ ε h) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have ht_tend : Tendsto (fun h : ℝ ↦ ε ^ 2 * h ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ ε ^ 2 * h ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have ht_pow : (fun h : ℝ ↦ (ε ^ 2 * h ^ 2) ^ (r + 1)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine Asymptotics.IsBigO.of_bound (|ε| ^ (2 * r + 2)) (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by omega,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have ha_h : ∀ i, (fun h : ℝ ↦ a (ε ^ 2 * h ^ 2) i -
      IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0] fun h ↦ h ^ (2 * r + 2) :=
    fun i ↦ (((ha i).comp_tendsto ht_tend).trans ht_pow).mono nhdsWithin_le_nhds
  have hb_h : ∀ k, (fun h : ℝ ↦ b (ε ^ 2 * h ^ 2) k -
      IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0] fun h ↦ h ^ (2 * r + 2) :=
    fun k ↦ (((hb k).comp_tendsto ht_tend).trans ht_pow).mono nhdsWithin_le_nhds
  have hpow1 : (fun h : ℝ ↦ h ^ (2 * r + 2)) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    have hc : Continuous (fun h : ℝ ↦ h ^ (2 * r + 2)) := continuous_pow (2 * r + 2)
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have ha_bdd : ∀ i, (fun h : ℝ ↦ a (ε ^ 2 * h ^ 2) i) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    intro i
    have hp_bdd : (fun h : ℝ ↦ IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0]
        fun _ ↦ (1 : ℝ) := by
      have hc : Continuous (fun h : ℝ ↦ IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) :=
        ((intPoly_eval_cont_d2 (pa i)).comp
          (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsum := ((ha_h i).trans hpow1).add hp_bdd
    exact hsum.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hb_bdd : ∀ k, (fun h : ℝ ↦ b (ε ^ 2 * h ^ 2) k) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    intro k
    have hp_bdd : (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0]
        fun _ ↦ (1 : ℝ) := by
      have hc : Continuous (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) :=
        ((intPoly_eval_cont_d2 (pb k)).comp
          (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsum := ((hb_h k).trans hpow1).add hp_bdd
    exact hsum.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hS_sum : (fun h : ℝ ↦ ∑ i : Fin nS,
      ((a (ε ^ 2 * h ^ 2) i / h ^ 2) *
          (u (x₀ - sPos i * h) + u (x₀ + sPos i * h) - 2 * u x₀) -
        (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          (2 * ∑ m ∈ Finset.range (r + 1),
            (sPos i ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
              iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun i _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ 2 * ∑ m ∈ Finset.range (r + 1),
      (sPos i ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ)) *
        iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsub : (fun h : ℝ ↦ (u (x₀ - sPos i * h) + u (x₀ + sPos i * h) - 2 * u x₀) / h ^ 2 -
        T h) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ (2 * r + 2) :=
      sym_shift_div_sq_isBigO (c := sPos i) hu
    have h1 := ((ha_bdd i).mul hsub).congr_right fun h ↦ one_mul _
    have h2 := ((ha_h i).mul hT_bdd).congr_right fun h ↦ mul_one _
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    dsimp only [T]
    field_simp
    ring
  have hM_sum : (fun h : ℝ ↦ ∑ k : Fin nM,
      (b (ε ^ 2 * h ^ 2) k * (iteratedDeriv 2 u (x₀ - mPos k * h) +
          iteratedDeriv 2 u (x₀ + mPos k * h)) -
        (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          (2 * ∑ m ∈ Finset.range (r + 1),
            (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
              iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun k _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ 2 * ∑ m ∈ Finset.range (r + 1),
      (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
        iteratedDeriv (2 * m + 2) u x₀ * h ^ (2 * m)
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsub : (fun h : ℝ ↦ (iteratedDeriv 2 u (x₀ - mPos k * h) +
        iteratedDeriv 2 u (x₀ + mPos k * h)) - T h) =O[𝓝[≠] 0]
        fun h : ℝ ↦ h ^ (2 * r + 2) :=
      (sym_deriv2_shift_isBigO (c := mPos k) hu).mono nhdsWithin_le_nhds
    have h1 := ((hb_bdd k).mul hsub).congr_right fun h ↦ one_mul _
    have h2 := ((hb_h k).mul hT_bdd).congr_right fun h ↦ mul_one _
    refine (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only [T]
    ring
  refine (hS_sum.add hM_sum).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [symSecondDerivLTE, symSecondDerivApprox, symSecondDerivPolyTau]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-! ### 3. Order 4 Formula (Table 2, Row 1) -/

private def qD2Ord4 : Matrix (Fin 2) (Fin 2) IntPoly :=
  Matrix.of ![
    ![
      [4500, -21480, 34438],
      [-2250, 1365, 11656]
    ],
    ![
      [-9000, 5460, 46624],
      [4500, 16020, 28313]
    ]
  ]

private def dD2Ord4 : Fin 2 → ℕ := ![4, 4]
private def scD2Ord4 : Fin 2 → ℤ :=
  ![4500000, 18000000]

/-- Exact integer numerator polynomials (over `denomD2Ord4 = 468750`) of the
Order-4 1D second-derivative Gaussian RBF-HFD weights `(h² α_-1, β_-1)` up to `t ^ 3`. -/
def polyD2Ord4 : Fin 2 → IntPoly :=
![
    [562500, 157500, -226575, -92969],
    [-46875, -78750, -50775, -1953]
  ]

/-- Common positive integer denominator `468750` for `polyD2Ord4`. -/
def denomD2Ord4 : ℤ := 468750

/-- Exact dimensionless Order-4 1D second-derivative Gaussian RBF-HFD weight vector
`(h² α_-1, β_-1)` as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD2Ord4 (t : ℝ) : Fin 2 → ℝ :=
  collocationSol (mkD2Matrix ![1] ![1]) (mkD2Rhs ![1] ![1]) polyD2Ord4 denomD2Ord4 t

private theorem preD2Ord4_ok :
    checkPrecondFast (mkD2Matrix ![1] ![1]) qD2Ord4 dD2Ord4 scD2Ord4 = true := by decide

private theorem resD2Ord4_ok :
    checkResidualFast (mkD2Matrix ![1] ![1]) (mkD2Rhs ![1] ![1]) qD2Ord4 dD2Ord4
      polyD2Ord4 denomD2Ord4 4 = true := by decide

/-- `weightsD2Ord4` uniquely solves the Order-4 Gaussian second-derivative collocation system
near $t = 0$. -/
theorem weightsD2Ord4_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD2Matrix ![1] ![1]) t *ᵥ weightsD2Ord4 t =
        evalVec (mkD2Rhs ![1] ![1]) t ∧
      ∀ v : Fin 2 → ℝ, evalMatrix (mkD2Matrix ![1] ![1]) t *ᵥ v =
        evalVec (mkD2Rhs ![1] ![1]) t → v = weightsD2Ord4 t :=
  eventually_collocationSol_spec _ _ _ preD2Ord4_ok

/-- **Order-4 weight Taylor expansions** (Table 2, row 1):
* $h^2 \alpha_{-1} = \frac{6}{5} + \frac{42}{125} t - \frac{3021}{6250} t^2 -
  \frac{92969}{468750} t^3 + O(t^4)$,
* $\beta_{-1} = -\frac{1}{10} - \frac{21}{125} t - \frac{677}{6250} t^2 -
  \frac{651}{156250} t^3 + O(t^4)$ (matching $-26250/156250$, $-16925/156250$, $-651/156250$),
and $\alpha_0 = -2 \alpha_{-1}$. -/
theorem weightsD2Ord4_isBigO (i : Fin 2) :
    (fun t : ℝ ↦ weightsD2Ord4 t i - IntPoly.eval (polyD2Ord4 i) t / (denomD2Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preD2Ord4_ok resD2Ord4_ok (by decide) i

/-- **Order-4 flat-limit convergence** ($\varepsilon \to 0$):
$(h^2 \alpha_{-1}, \beta_{-1}) \to (6/5, -1/10)$ (with $h^2 \alpha_0 \to -12/5$), matching
Collatz Table 3. -/
theorem weightsD2Ord4_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD2Ord4 t 0) (𝓝 0) (𝓝 (6 / 5 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD2Ord4 t 1) (𝓝 0) (𝓝 (-1 / 10 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD2Ord4_ok resD2Ord4_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD2Ord4_ok resD2Ord4_ok (by decide) 1).tendsto
  have hv0 : collocationSol (mkD2Matrix ![1] ![1]) (mkD2Rhs ![1] ![1])
      polyD2Ord4 denomD2Ord4 0 0 = 6 / 5 := by
    rw [collocationSol_zero]; norm_num [polyD2Ord4, denomD2Ord4]
  have hv1 : collocationSol (mkD2Matrix ![1] ![1]) (mkD2Rhs ![1] ![1])
      polyD2Ord4 denomD2Ord4 0 1 = -1 / 10 := by
    rw [collocationSol_zero]; norm_num [polyD2Ord4, denomD2Ord4]
  rw [hv0] at h0; rw [hv1] at h1
  exact ⟨h0, h1⟩

/-- **Order-4 Local Truncation Error** (Table 2, row 1):
$$\tau_0 = \frac{h^4}{200}\bigl(-140 \varepsilon^4 u''(x_0) - 28 \varepsilon^2 u^{(4)}(x_0) -
  u^{(6)}(x_0)\bigr) + O(h^6)$$
for every `ContDiff ℝ 8 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD2Ord4_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((8 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symSecondDerivLTE ![1] ![1]
        (fun i ↦ weightsD2Ord4 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD2Ord4 (ε ^ 2 * h ^ 2) (Fin.natAdd 1 k)) u x₀ h -
      (h ^ 4 / 200) * (-140 * ε ^ 4 * iteratedDeriv 2 u x₀ -
        28 * ε ^ 2 * iteratedDeriv 4 u x₀ - iteratedDeriv 6 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
  have hpow34 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
    have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0))).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
  have ha : ∀ i : Fin 1, (fun t : ℝ ↦ weightsD2Ord4 t (Fin.castAdd 1 i) -
      IntPoly.eval (polyD2Ord4 (Fin.castAdd 1 i)) t / (denomD2Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := fun i ↦ (weightsD2Ord4_isBigO (Fin.castAdd 1 i)).trans hpow34
  have hb : ∀ k : Fin 1, (fun t : ℝ ↦ weightsD2Ord4 t (Fin.natAdd 1 k) -
      IntPoly.eval (polyD2Ord4 (Fin.natAdd 1 k)) t / (denomD2Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := fun k ↦ (weightsD2Ord4_isBigO (Fin.natAdd 1 k)).trans hpow34
  have h1 := symSecondDerivLTE_sub_polyTau_isBigO ![1] ![1]
    (fun t i ↦ weightsD2Ord4 t (Fin.castAdd 1 i))
    (fun t k ↦ weightsD2Ord4 t (Fin.natAdd 1 k))
    (fun i ↦ polyD2Ord4 (Fin.castAdd 1 i))
    (fun k ↦ polyD2Ord4 (Fin.natAdd 1 k)) denomD2Ord4 2 ha hb hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (-49 / 3750 : ℝ) * ε ^ 2 * iteratedDeriv 6 u x₀ +
      (-743 / 5000 : ℝ) * ε ^ 4 * iteratedDeriv 4 u x₀ +
      (-7777 / 750000 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 6 u x₀ +
      (-31 / 150 : ℝ) * ε ^ 6 * iteratedDeriv 2 u x₀ +
      (-23281 / 1125000 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 4 u x₀ +
      (-151559 / 168750000 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 6 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symSecondDerivPolyTau ![1] ![1]
      (fun i ↦ polyD2Ord4 (Fin.castAdd 1 i)) (fun k ↦ polyD2Ord4 (Fin.natAdd 1 k))
      denomD2Ord4 2 u x₀ ε h -
      (h ^ 4 / 200) * (-140 * ε ^ 4 * iteratedDeriv 2 u x₀ -
        28 * ε ^ 2 * iteratedDeriv 4 u x₀ - iteratedDeriv 6 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyD2Ord4, denomD2Ord4]
    rw [symSecondDerivPolyTau_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the Order-4 compact-FD LTE sign/factor printed in Table 2** (line 475,
right column): evaluating the limiting scheme $(\varepsilon = 0)$ on $u(x) = x^6 / 720$ at
$x_0 = 0, h = 1$ yields `symSecondDerivLTE = -1/200` (matching the left column), whereas the right
column prints $+1/90$. -/
theorem paper_table2_ord4_lte_discrepancy :
    symSecondDerivLTE ![1] ![1] (fun _ ↦ (6 / 5 : ℝ)) (fun _ ↦ (-1 / 10 : ℝ))
      (fun x ↦ x ^ 6 / 720) 0 1 = -1 / 200 ∧
    ((-1 / 200 : ℝ) ≠ 1 / 90) := by
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ y ^ 6 / 720) x = x ^ 4 / 24 := by
    intro x
    have hfun : (fun y : ℝ ↦ y ^ 6 / 720) = fun y ↦ (1 / 720 : ℝ) * y ^ 6 := by
      ext y; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
    ring
  refine ⟨?_, by norm_num⟩
  simp only [symSecondDerivLTE, symSecondDerivApprox, Fin.sum_univ_one, Matrix.cons_val_zero, hd2]
  norm_num

/-! ### 4. Order 6 Formula (Subsection 4.1, Table 2 Row 2) -/

private def qD2Ord6 : Matrix (Fin 3) (Fin 3) IntPoly :=
  Matrix.of ![
    ![
      [15818868450000, 133648209618000, 533415491921620, 1324314376922460, 2257263915315867],
      [-25310189520000, -291792519110400, -1225298468658880, -2905968510096960,
         -4545907975946808],
      [-18982642140000, -121400159680800, -372978224803800, -728165298362040,
         -1001321963576730]
    ],
    ![
      [-3163773690000, -36474064888800, -153162308582360, -363246063762120, -568238496993351],
      [5062037904000, 73949580566400, 374307020188640, 758251560121440, 1148841158576544],
      [3796528428000, 35973339494400, 102930402128400, 189557315806320, 254077837646130]
    ],
    ![
      [-632754738000, -4046671989360, -12432607493460, -24272176612068, -33377398785891],
      [1012407580800, 9592890531840, 27448107234240, 50548617548352, 67754090038968],
      [759305685600, 3296898712800, 7893020381400, 13145968641960, 16268789831178]
    ]
  ]

private def dD2Ord6 : Fin 3 → ℕ := ![6, 6, 6]
private def scD2Ord6 : Fin 3 → ℤ :=
  ![1646417704200192000, 205802213025024000, 54880590140006400]

/-- Exact integer numerator polynomials (over `denomD2Ord6 = 28696360`) of the
Order-6 1D second-derivative Gaussian RBF-HFD weights `(h² α_-2, h² α_-1, β_-1)` up to
`t ^ 3`. -/
def polyD2Ord6 : Fin 3 → IntPoly :=
![
    [1956570, 8766450, 16096047, 12613961],
    [31305120, -14026320, -47354208, -18169188],
    [-5217520, -10519740, -8514990, -1142958]
  ]

/-- Common positive integer denominator `28696360` for `polyD2Ord6`. -/
def denomD2Ord6 : ℤ := 28696360

/-- Exact dimensionless Order-6 1D second-derivative Gaussian RBF-HFD weight vector
`(h² α_-2, h² α_-1, β_-1)` as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD2Ord6 (t : ℝ) : Fin 3 → ℝ :=
  collocationSol (mkD2Matrix ![2, 1] ![1]) (mkD2Rhs ![2, 1] ![1]) polyD2Ord6 denomD2Ord6 t

private theorem preD2Ord6_ok :
    checkPrecondFast (mkD2Matrix ![2, 1] ![1]) qD2Ord6 dD2Ord6 scD2Ord6 = true := by decide

private theorem resD2Ord6_ok :
    checkResidualFast (mkD2Matrix ![2, 1] ![1]) (mkD2Rhs ![2, 1] ![1]) qD2Ord6 dD2Ord6
      polyD2Ord6 denomD2Ord6 4 = true := by decide

/-- `weightsD2Ord6` uniquely solves the Order-6 Gaussian second-derivative collocation system
near $t = 0$. -/
theorem weightsD2Ord6_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD2Matrix ![2, 1] ![1]) t *ᵥ weightsD2Ord6 t =
        evalVec (mkD2Rhs ![2, 1] ![1]) t ∧
      ∀ v : Fin 3 → ℝ, evalMatrix (mkD2Matrix ![2, 1] ![1]) t *ᵥ v =
        evalVec (mkD2Rhs ![2, 1] ![1]) t → v = weightsD2Ord6 t :=
  eventually_collocationSol_spec _ _ _ preD2Ord6_ok

/-- **Order-6 weight Taylor expansions** (Table 2, row 2):
* $h^2 \alpha_{-2} = \frac{3}{44} + \frac{1035}{3388} t + \frac{1463277}{2608760} t^2 +
  \frac{12613961}{28696360} t^3 + O(t^4)$,
* $h^2 \alpha_{-1} = \frac{12}{11} - \frac{414}{847} t - \frac{538116}{326095} t^2 -
  \frac{4542297}{7174090} t^3 + O(t^4)$,
* $\beta_{-1} = -\frac{2}{11} - \frac{621}{1694} t - \frac{77409}{260876} t^2 -
  \frac{571479}{14348180} t^3 + O(t^4)$,
with $h^2 \alpha_0 = -2(h^2 \alpha_{-2} + h^2 \alpha_{-1}) = -\frac{51}{22} + \frac{621}{1694} t +
\frac{2841651}{1304380} t^2 + \frac{5555227}{14348180} t^3 + O(t^4)$. -/
theorem weightsD2Ord6_isBigO (i : Fin 3) :
    (fun t : ℝ ↦ weightsD2Ord6 t i - IntPoly.eval (polyD2Ord6 i) t / (denomD2Ord6 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preD2Ord6_ok resD2Ord6_ok (by decide) i

/-- **Order-6 flat-limit convergence** ($\varepsilon \to 0$):
$(h^2 \alpha_{-2}, h^2 \alpha_{-1}, \beta_{-1}) \to (3/44, 12/11, -2/11)$ (with
$h^2 \alpha_0 \to -51/22$), matching Collatz Table 3. -/
theorem weightsD2Ord6_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD2Ord6 t 0) (𝓝 0) (𝓝 (3 / 44 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD2Ord6 t 1) (𝓝 0) (𝓝 (12 / 11 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD2Ord6 t 2) (𝓝 0) (𝓝 (-2 / 11 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD2Ord6_ok resD2Ord6_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD2Ord6_ok resD2Ord6_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preD2Ord6_ok resD2Ord6_ok (by decide) 2).tendsto
  have hv0 : collocationSol (mkD2Matrix ![2, 1] ![1]) (mkD2Rhs ![2, 1] ![1])
      polyD2Ord6 denomD2Ord6 0 0 = 3 / 44 := by
    rw [collocationSol_zero]; norm_num [polyD2Ord6, denomD2Ord6]
  have hv1 : collocationSol (mkD2Matrix ![2, 1] ![1]) (mkD2Rhs ![2, 1] ![1])
      polyD2Ord6 denomD2Ord6 0 1 = 12 / 11 := by
    rw [collocationSol_zero]; norm_num [polyD2Ord6, denomD2Ord6]
  have hv2 : collocationSol (mkD2Matrix ![2, 1] ![1]) (mkD2Rhs ![2, 1] ![1])
      polyD2Ord6 denomD2Ord6 0 2 = -2 / 11 := by
    rw [collocationSol_zero]; norm_num [polyD2Ord6, denomD2Ord6]
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2
  exact ⟨h0, h1, h2⟩

/-- **Order-6 Local Truncation Error** (repaired Table 2, row 2):
$$\tau_0 = \frac{23 h^6}{55440}\bigl(2520 \varepsilon^6 u''(x_0) +
  756 \varepsilon^4 u^{(4)}(x_0) + 54 \varepsilon^2 u^{(6)}(x_0) + u^{(8)}(x_0)\bigr) +
  O(h^8)$$
for every `ContDiff ℝ 10 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD2Ord6_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((10 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symSecondDerivLTE ![2, 1] ![1]
        (fun i ↦ weightsD2Ord6 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD2Ord6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) u x₀ h -
      (23 * h ^ 6 / 55440) * (2520 * ε ^ 6 * iteratedDeriv 2 u x₀ +
        756 * ε ^ 4 * iteratedDeriv 4 u x₀ + 54 * ε ^ 2 * iteratedDeriv 6 u x₀ +
        iteratedDeriv 8 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  have h1 := symSecondDerivLTE_sub_polyTau_isBigO ![2, 1] ![1]
    (fun t i ↦ weightsD2Ord6 t (Fin.castAdd 1 i))
    (fun t k ↦ weightsD2Ord6 t (Fin.natAdd 2 k))
    (fun i ↦ polyD2Ord6 (Fin.castAdd 1 i))
    (fun k ↦ polyD2Ord6 (Fin.natAdd 2 k)) denomD2Ord6 3
    (fun i ↦ weightsD2Ord6_isBigO (Fin.castAdd 1 i))
    (fun k ↦ weightsD2Ord6_isBigO (Fin.natAdd 2 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (2691 / 948640 : ℝ) * ε ^ 2 * iteratedDeriv 8 u x₀ +
      (6679 / 94864 : ℝ) * ε ^ 4 * iteratedDeriv 6 u x₀ +
      (2270451 / 365226400 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 8 u x₀ +
      (50159 / 101640 : ℝ) * ε ^ 6 * iteratedDeriv 4 u x₀ +
      (8577677 / 117394200 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 6 u x₀ +
      (157349959 / 28925930880 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 8 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symSecondDerivPolyTau ![2, 1] ![1]
      (fun i ↦ polyD2Ord6 (Fin.castAdd 1 i)) (fun k ↦ polyD2Ord6 (Fin.natAdd 2 k))
      denomD2Ord6 3 u x₀ ε h -
      (23 * h ^ 6 / 55440) * (2520 * ε ^ 6 * iteratedDeriv 2 u x₀ +
        756 * ε ^ 4 * iteratedDeriv 4 u x₀ + 54 * ε ^ 2 * iteratedDeriv 6 u x₀ +
        iteratedDeriv 8 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 8) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyD2Ord6, denomD2Ord6]
    rw [symSecondDerivPolyTau_def, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the Order-6 LTE sign and leading coefficient printed in Table 2**
(line 493): at the limiting weights $(\varepsilon = 0)$ and $u(x) = x^8 / 8!$, $x_0 = 0, h = 1$,
the exact truncation error equals $+23/55440$, contradicting both the left column's $-23/2520$
and the right column's $-23/5040$. -/
theorem paper_table2_ord6_lte_discrepancy :
    symSecondDerivLTE ![2, 1] ![1] ![(3 / 44 : ℝ), (12 / 11 : ℝ)] ![(-2 / 11 : ℝ)]
      (fun x ↦ x ^ 8 / 40320) 0 1 = 23 / 55440 ∧
    (23 / 55440 : ℝ) ≠ -23 / 2520 ∧ (23 / 55440 : ℝ) ≠ -23 / 5040 := by
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ y ^ 8 / 40320) x = x ^ 6 / 720 := by
    intro x
    have hfun : (fun y : ℝ ↦ y ^ 8 / 40320) = fun y ↦ (1 / 40320 : ℝ) * y ^ 8 := by
      ext y; ring
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
    ring
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [symSecondDerivLTE, symSecondDerivApprox, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hd2]
  norm_num

end Papers.arxiv_2412_10036
