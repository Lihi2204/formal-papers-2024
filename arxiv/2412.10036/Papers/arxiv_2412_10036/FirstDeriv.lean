module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_10036.ExpSeries
public import Papers.arxiv_2412_10036.GaussianKernel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Orders 4 and 6): First-Derivative Gaussian RBF-HFD Formulas

This module formalizes Section 3, Subsection 3.1, and
rows 1–2 of Table 1 of Yadav, Satyanarayana, and Sreedhar
(`arXiv:2412.10036v1`), together with the general odd-symmetric 1D first-derivative collocation and
local truncation error engine shared by Orders 4, 6, 8, and 10:

1. **Test functions (`u₁`, `u₂`)**: `testFunU1` ($u_1(x) = \sin(x^2)$) and
   `testFunU2` ($u_2(x) = \sin(\pi x) + (e^x - 1) / (e - 1)$).
2. **General Gaussian collocation equivalence**: `fullD1System_iff_reduced` proves exact
   equivalence between the Section 2 odd-symmetric 1D Gaussian RBF-HFD collocation system (in
   `gaussian1D` and its `deriv`s) and the reduced dimensionless matrix `mkD1Matrix sPos mPos`.
3. **Order 4 formula**: exact closed-form weights `alphaNeg1ClosedOrd4` and `betaNeg1ClosedOrd4`
   verified for all $\varepsilon, h > 0$ (alongside `paper_table1_ord4_alpha_sign_counterexample`
   witnessing the missing minus sign on Table 1's printed $\alpha_{-1}$), `O(t^4)` Taylor expansion,
   flat-limit convergence to $(-3/4, -1/4)$, and `O(h^6)` local truncation error `lteD1Ord4_isBigO`.
4. **Order 6 formula**: exact $5 \times 5$ collocation matrix `order6FullMatrix` (`order6FullRhs`)
   from `\label{1D_RBF_HFD_Order6_Matrix}`, exact equivalence `order6FullSystem_iff_reduced` to
   the $3 \times 3$ odd-symmetric system ($\alpha_0 = 0$, $\gamma = 0$), `O(t^4)` weight expansions
   matching Table 1, flat-limit convergence to $(-1/36, -7/9, -1/3)$, and `O(h^8)` local truncation
   error `lteD1Ord6_isBigO`.

## Main declarations

* `Papers.arxiv_2412_10036.testFunU1`, `Papers.arxiv_2412_10036.testFunU2`
* `Papers.arxiv_2412_10036.fullD1System_iff_reduced`
* `Papers.arxiv_2412_10036.symFirstDerivApprox`,
  `Papers.arxiv_2412_10036.symFirstDerivLTE`,
  `Papers.arxiv_2412_10036.symFirstDerivLTE_sub_polyTau_isBigO`
* `Papers.arxiv_2412_10036.alphaNeg1ClosedOrd4`,
  `Papers.arxiv_2412_10036.betaNeg1ClosedOrd4`,
  `Papers.arxiv_2412_10036.d1Ord4_closed_form_solves_collocation`,
  `Papers.arxiv_2412_10036.paper_table1_ord4_alpha_sign_counterexample`,
  `Papers.arxiv_2412_10036.paper_table1_ord4_rhs_lte_discrepancy`
* `Papers.arxiv_2412_10036.weightsD1Ord4`,
  `Papers.arxiv_2412_10036.lteD1Ord4_isBigO`
* `Papers.arxiv_2412_10036.order6FullMatrix`,
  `Papers.arxiv_2412_10036.order6FullRhs`,
  `Papers.arxiv_2412_10036.order6FullSystem_iff_reduced`,
  `Papers.arxiv_2412_10036.weightsD1Ord6`,
  `Papers.arxiv_2412_10036.lteD1Ord6_isBigO`,
  `Papers.arxiv_2412_10036.paper_table1_ord6_rhs_lte_discrepancy`

## Source correspondence

* Section 3 (`\label{First_derivative_approximation}`, lines 139–181) and Table 1 rows 1–2
  (`\label{Table1_RBF_HFD}`, lines 283–312) of `main.tex`
  (`arXiv:2412.10036v1`).

## Formalization Notes

* Table 1, Order 4 (line 285): the displayed closed form for $\alpha_{-1}$ has positive limit
  $+3/(4h)$ as $\varepsilon \to 0$ (which is $\alpha_1 = -\alpha_{-1}$), whereas the right-hand
  column and exact collocation give $\alpha_{-1} = -3/(4h)$; see
  `paper_table1_ord4_alpha_sign_counterexample`.
* Table 1, Orders 4 and 6 right columns (lines 295, 311): print $\tau_0 \approx +\frac{h^4}{30}
  u^{(5)}$ instead of $-\frac{h^4}{120} u^{(5)}$ and $\tau_0 \approx -\frac{h^6}{420} u^{(7)}$
  instead of $+\frac{h^6}{1260} u^{(7)}$ for the limiting weights above them; see
  `paper_table1_ord4_rhs_lte_discrepancy` and `paper_table1_ord6_rhs_lte_discrepancy`.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. Benchmark Test Functions `u₁` and `u₂` (Equations 3–4) -/

/-- First 1D benchmark test function $u_1(x) = \sin(x^2)$. -/
noncomputable def testFunU1 (x : ℝ) : ℝ :=
  Real.sin (x ^ 2)

theorem testFunU1_def (x : ℝ) : testFunU1 x = Real.sin (x ^ 2) := rfl

/-- Second 1D benchmark test function $u_2(x) = \sin(\pi x) + (e^x - 1) / (e - 1)$. -/
noncomputable def testFunU2 (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x) + (Real.exp x - 1) / (Real.exp 1 - 1)

theorem testFunU2_def (x : ℝ) :
    testFunU2 x = Real.sin (Real.pi * x) + (Real.exp x - 1) / (Real.exp 1 - 1) := rfl

theorem contDiff_testFunU1 : ContDiff ℝ (⊤ : ℕ∞) testFunU1 :=
  Real.contDiff_sin.comp (contDiff_id.pow 2)

theorem contDiff_testFunU2 : ContDiff ℝ (⊤ : ℕ∞) testFunU2 :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
    ((Real.contDiff_exp.sub contDiff_const).div_const _)

/-! ### 2. Dimensionless Gaussian Collocation Entries for 1D First Derivative -/

/-- Exact `ExpPoly` entry $\phi(d) = e^{-d^2 t}$ for grid offset $d \in \mathbb{Z}$. -/
def phi1DExp (d : ℤ) : ExpPoly :=
  [⟨1, 0, -(d * d)⟩]

@[simp] theorem phi1DExp_eval_eq (d : ℤ) (t : ℝ) :
    (phi1DExp d).eval t = Real.exp (-((d : ℝ) * (d : ℝ)) * t) := by
  simp [phi1DExp]

/-- Exact `ExpPoly` entry $h \partial_x \phi(x - y)|_{x - y = d h} = -2 d t e^{-d^2 t}$. -/
def d1Phi1DExp (d : ℤ) : ExpPoly :=
  [⟨-2 * d, 1, -(d * d)⟩]

/-- Exact `ExpPoly` entry $h \partial_y \phi(x - y)|_{x - y = d h} = 2 d t e^{-d^2 t}$. -/
def d1yPhi1DExp (d : ℤ) : ExpPoly :=
  [⟨2 * d, 1, -(d * d)⟩]

/-- Exact `ExpPoly` entry $h^2 \partial_x \partial_y \phi(x - y)|_{x - y = d h} =
(2 t - 4 d^2 t^2) e^{-d^2 t}$. -/
def d1xyPhi1DExp (d : ℤ) : ExpPoly :=
  [⟨2, 1, -(d * d)⟩, ⟨-4 * d * d, 2, -(d * d)⟩]

/-- Build the exact $(n_S + n_M) \times (n_S + n_M)$ odd-symmetric 1D first-derivative Gaussian
collocation matrix in dimensionless variable $t = \varepsilon^2 h^2$ for positive node offsets
`sPos` and Hermite derivative offsets `mPos`. -/
def mkD1Matrix {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ) :
    Matrix (Fin (nS + nM)) (Fin (nS + nM)) ExpPoly :=
  Matrix.of fun r c ↦
    Fin.addCases
      (fun rS ↦
        let j := sPos rS
        Fin.addCases
          (fun cS ↦ ExpPoly.sub (phi1DExp (j - sPos cS)) (phi1DExp (j + sPos cS)))
          (fun cM ↦ d1Phi1DExp (j - mPos cM) ++ d1Phi1DExp (j + mPos cM)) c)
      (fun rM ↦
        let k := mPos rM
        Fin.addCases
          (fun cS ↦ ExpPoly.sub (d1yPhi1DExp (k - sPos cS)) (d1yPhi1DExp (k + sPos cS)))
          (fun cM ↦ d1xyPhi1DExp (k - mPos cM) ++ d1xyPhi1DExp (k + mPos cM)) c) r

/-- Build the exact right-hand side vector for `mkD1Matrix sPos mPos`. -/
def mkD1Rhs {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ) :
    Fin (nS + nM) → ExpPoly :=
  Fin.addCases (fun rS ↦ d1Phi1DExp (sPos rS)) (fun rM ↦ d1xyPhi1DExp (mPos rM))

@[simp] theorem mkD1Matrix_castAdd_castAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rS cS : Fin nS) :
    mkD1Matrix sPos mPos (Fin.castAdd nM rS) (Fin.castAdd nM cS) =
      ExpPoly.sub (phi1DExp (sPos rS - sPos cS)) (phi1DExp (sPos rS + sPos cS)) := by
  simp [mkD1Matrix]

@[simp] theorem mkD1Matrix_castAdd_natAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rS : Fin nS) (cM : Fin nM) :
    mkD1Matrix sPos mPos (Fin.castAdd nM rS) (Fin.natAdd nS cM) =
      d1Phi1DExp (sPos rS - mPos cM) ++ d1Phi1DExp (sPos rS + mPos cM) := by
  simp [mkD1Matrix]

@[simp] theorem mkD1Matrix_natAdd_castAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rM : Fin nM) (cS : Fin nS) :
    mkD1Matrix sPos mPos (Fin.natAdd nS rM) (Fin.castAdd nM cS) =
      ExpPoly.sub (d1yPhi1DExp (mPos rM - sPos cS)) (d1yPhi1DExp (mPos rM + sPos cS)) := by
  simp [mkD1Matrix]

@[simp] theorem mkD1Matrix_natAdd_natAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rM cM : Fin nM) :
    mkD1Matrix sPos mPos (Fin.natAdd nS rM) (Fin.natAdd nS cM) =
      d1xyPhi1DExp (mPos rM - mPos cM) ++ d1xyPhi1DExp (mPos rM + mPos cM) := by
  simp [mkD1Matrix]

@[simp] theorem mkD1Rhs_castAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rS : Fin nS) :
    mkD1Rhs sPos mPos (Fin.castAdd nM rS) = d1Phi1DExp (sPos rS) := by
  simp [mkD1Rhs]

@[simp] theorem mkD1Rhs_natAdd {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    (rM : Fin nM) :
    mkD1Rhs sPos mPos (Fin.natAdd nS rM) = d1xyPhi1DExp (mPos rM) := by
  simp [mkD1Rhs]

private theorem phi1DExp_eval_neg (d : ℤ) (ε h : ℝ) :
    (phi1DExp d).eval (ε ^ 2 * h ^ 2) = gaussian1D ε (-(d : ℝ) * h) 0 := by
  rw [phi1DExp_eval_eq, gaussian1D_def, sub_zero]
  congr 1; ring

private theorem d1Phi1DExp_eval_neg (d : ℤ) (ε h : ℝ) :
    (d1Phi1DExp d).eval (ε ^ 2 * h ^ 2) =
      h * deriv (fun y ↦ gaussian1D ε (-(d : ℝ) * h) y) 0 := by
  rw [deriv_gaussian1D_snd, gaussian1D_def, d1Phi1DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero, pow_one, add_zero,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  have hexp : Real.exp (-((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * (-(d : ℝ) * h) ^ 2)) := by congr 1; ring
  rw [hexp]; ring

private theorem d1yPhi1DExp_eval_neg (d : ℤ) (ε h : ℝ) :
    (d1yPhi1DExp d).eval (ε ^ 2 * h ^ 2) =
      h * deriv (fun x ↦ gaussian1D ε x 0) (-(d : ℝ) * h) := by
  rw [deriv_gaussian1D_fst, gaussian1D_def, d1yPhi1DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero, pow_one, add_zero,
    Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
  have hexp : Real.exp (-((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * (-(d : ℝ) * h) ^ 2)) := by congr 1; ring
  rw [hexp]; ring

private theorem d1xyPhi1DExp_eval_neg (d : ℤ) (ε h : ℝ) :
    (d1xyPhi1DExp d).eval (ε ^ 2 * h ^ 2) =
      h ^ 2 * deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) 0) (-(d : ℝ) * h) := by
  rw [deriv_fst_deriv_snd_gaussian1D, gaussian1D_def, d1xyPhi1DExp]
  simp only [ExpPoly.eval_cons, ExpPoly.eval_nil, ExpTerm.eval_def, sub_zero, add_zero,
    Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  have hexp : Real.exp (-((d : ℝ) * (d : ℝ)) * (ε ^ 2 * h ^ 2)) =
      Real.exp (-(ε ^ 2 * (-(d : ℝ) * h) ^ 2)) := by congr 1; ring
  rw [hexp]; ring

private theorem gaussian1D_shift_eq (ε x y z : ℝ) :
    gaussian1D ε (x - z) (y - z) = gaussian1D ε x y := by
  rw [gaussian1D_def, gaussian1D_def]; congr 1; ring

private theorem deriv_snd_gaussian1D_shift_eq (ε x y : ℝ) :
    deriv (fun y' ↦ gaussian1D ε x y') y = deriv (fun y' ↦ gaussian1D ε (x - y) y') 0 := by
  rw [deriv_gaussian1D_snd, deriv_gaussian1D_snd, gaussian1D_def, gaussian1D_def]
  simp only [sub_zero]

private theorem deriv_fst_gaussian1D_shift_eq (ε x y : ℝ) :
    deriv (fun x' ↦ gaussian1D ε x' y) x = deriv (fun x' ↦ gaussian1D ε x' 0) (x - y) := by
  rw [deriv_gaussian1D_fst, deriv_gaussian1D_fst, gaussian1D_def, gaussian1D_def]
  simp only [sub_zero]

private theorem deriv_fst_deriv_snd_shift_eq (ε x y : ℝ) :
    deriv (fun x' ↦ deriv (fun y' ↦ gaussian1D ε x' y') y) x =
      deriv (fun x' ↦ deriv (fun y' ↦ gaussian1D ε x' y') 0) (x - y) := by
  rw [deriv_fst_deriv_snd_gaussian1D, deriv_fst_deriv_snd_gaussian1D,
    gaussian1D_def, gaussian1D_def]
  simp only [sub_zero]

/-- **Generic equivalence between the full odd-symmetric 1D first-derivative Gaussian RBF-HFD
saddle-point system** (in unknowns `(α, α₀, β, γ)` on symmetric support offsets `±sPos` and
Hermite offsets `±mPos`, evaluated at `-sPos i * h`, center `0`, and `-mPos r * h`, with
polynomial $1$-exactness $\alpha_0 + \sum (\alpha_{-j} - \alpha_{-j}) = 0$) **and the reduced
dimensionless system** `mkD1Matrix sPos mPos`, valid for all `sPos, mPos`, all $\varepsilon \in
\mathbb{R}$, and all $h \neq 0$. -/
theorem fullD1System_iff_reduced {nS nM : ℕ} (sPos : Fin nS → ℤ) (mPos : Fin nM → ℤ)
    {ε h : ℝ} (hh : h ≠ 0) (α : Fin nS → ℝ) (α₀ : ℝ) (β : Fin nM → ℝ) (γ : ℝ) :
    ((α₀ + ∑ j, (α j - α j) = 0) ∧
      (gaussian1D ε 0 0 * α₀ +
        ∑ j, (gaussian1D ε 0 (-(sPos j : ℝ) * h) - gaussian1D ε 0 ((sPos j : ℝ) * h)) * α j +
        ∑ k, (deriv (fun y ↦ gaussian1D ε 0 y) (-(mPos k : ℝ) * h) +
          deriv (fun y ↦ gaussian1D ε 0 y) ((mPos k : ℝ) * h)) * β k + γ =
        deriv (fun y ↦ gaussian1D ε 0 y) 0) ∧
      (∀ i : Fin nS,
        gaussian1D ε (-(sPos i : ℝ) * h) 0 * α₀ +
          ∑ j, (gaussian1D ε (-(sPos i : ℝ) * h) (-(sPos j : ℝ) * h) -
            gaussian1D ε (-(sPos i : ℝ) * h) ((sPos j : ℝ) * h)) * α j +
          ∑ k, (deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) (-(mPos k : ℝ) * h) +
            deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) ((mPos k : ℝ) * h)) * β k + γ =
          deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) 0) ∧
      (∀ r : Fin nM,
        deriv (fun x ↦ gaussian1D ε x 0) (-(mPos r : ℝ) * h) * α₀ +
          ∑ j, (deriv (fun x ↦ gaussian1D ε x (-(sPos j : ℝ) * h)) (-(mPos r : ℝ) * h) -
            deriv (fun x ↦ gaussian1D ε x ((sPos j : ℝ) * h)) (-(mPos r : ℝ) * h)) * α j +
          ∑ k, (deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) (-(mPos k : ℝ) * h))
              (-(mPos r : ℝ) * h) +
            deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) ((mPos k : ℝ) * h))
              (-(mPos r : ℝ) * h)) * β k =
          deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) 0) (-(mPos r : ℝ) * h))) ↔
      (α₀ = 0 ∧ γ = 0 ∧
       evalMatrix (mkD1Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
           Fin.addCases (fun j ↦ h * α j) β =
         evalVec (mkD1Rhs sPos mPos) (ε ^ 2 * h ^ 2)) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hzero_row :
      (gaussian1D ε 0 0 * α₀ +
        ∑ j, (gaussian1D ε 0 (-(sPos j : ℝ) * h) - gaussian1D ε 0 ((sPos j : ℝ) * h)) * α j +
        ∑ k, (deriv (fun y ↦ gaussian1D ε 0 y) (-(mPos k : ℝ) * h) +
          deriv (fun y ↦ gaussian1D ε 0 y) ((mPos k : ℝ) * h)) * β k + γ =
        deriv (fun y ↦ gaussian1D ε 0 y) 0) ↔ α₀ + γ = 0 := by
    have hs0 : ∀ j : Fin nS,
        gaussian1D ε 0 (-(sPos j : ℝ) * h) - gaussian1D ε 0 ((sPos j : ℝ) * h) = 0 := by
      intro j; rw [gaussian1D_def, gaussian1D_def]; ring_nf
    have hm0 : ∀ k : Fin nM,
        deriv (fun y ↦ gaussian1D ε 0 y) (-(mPos k : ℝ) * h) +
          deriv (fun y ↦ gaussian1D ε 0 y) ((mPos k : ℝ) * h) = 0 := by
      intro k
      rw [deriv_gaussian1D_snd, deriv_gaussian1D_snd, gaussian1D_def, gaussian1D_def]
      have heq : Real.exp (-(ε ^ 2 * (0 - -(mPos k : ℝ) * h) ^ 2)) =
          Real.exp (-(ε ^ 2 * (0 - (mPos k : ℝ) * h) ^ 2)) := by congr 1; ring
      rw [heq]; ring
    have hd0 : deriv (fun y ↦ gaussian1D ε 0 y) 0 = 0 := by
      rw [deriv_gaussian1D_snd]; ring
    simp only [gaussian1D_self, one_mul, hs0, hm0, zero_mul, Finset.sum_const_zero, add_zero,
      hd0]
  have hrowS_eq : ∀ i : Fin nS,
      (evalMatrix (mkD1Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h * α j) β) (Fin.castAdd nM i) =
        evalVec (mkD1Rhs sPos mPos) (ε ^ 2 * h ^ 2) (Fin.castAdd nM i) ↔
      h * (∑ j, (gaussian1D ε (-(sPos i : ℝ) * h) (-(sPos j : ℝ) * h) -
          gaussian1D ε (-(sPos i : ℝ) * h) ((sPos j : ℝ) * h)) * α j +
        ∑ k, (deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) (-(mPos k : ℝ) * h) +
          deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) ((mPos k : ℝ) * h)) * β k) =
      h * deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_castAdd_castAdd,
      mkD1Matrix_castAdd_natAdd, mkD1Rhs_castAdd, Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_sub, ExpPoly.eval_append, phi1DExp_eval_neg, d1Phi1DExp_eval_neg]
    have hs_sum :
        (∑ x : Fin nS, (gaussian1D ε (-((sPos i - sPos x : ℤ) : ℝ) * h) 0 -
            gaussian1D ε (-((sPos i + sPos x : ℤ) : ℝ) * h) 0) * (h * α x)) =
        h * ∑ j : Fin nS, (gaussian1D ε (-(sPos i : ℝ) * h) (-(sPos j : ℝ) * h) -
          gaussian1D ε (-(sPos i : ℝ) * h) ((sPos j : ℝ) * h)) * α j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : gaussian1D ε (-((sPos i - sPos j : ℤ) : ℝ) * h) 0 =
          gaussian1D ε (-(sPos i : ℝ) * h) (-(sPos j : ℝ) * h) := by
        rw [gaussian1D_def, gaussian1D_def]; congr 1; push_cast; ring
      have h2 : gaussian1D ε (-((sPos i + sPos j : ℤ) : ℝ) * h) 0 =
          gaussian1D ε (-(sPos i : ℝ) * h) ((sPos j : ℝ) * h) := by
        rw [gaussian1D_def, gaussian1D_def]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    have hm_sum :
        (∑ x : Fin nM,
          (h * deriv (fun y ↦ gaussian1D ε (-((sPos i - mPos x : ℤ) : ℝ) * h) y) 0 +
            h * deriv (fun y ↦ gaussian1D ε (-((sPos i + mPos x : ℤ) : ℝ) * h) y) 0) * β x) =
        h * ∑ k : Fin nM,
          (deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) (-(mPos k : ℝ) * h) +
            deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) ((mPos k : ℝ) * h)) * β k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : deriv (fun y ↦ gaussian1D ε (-((sPos i - mPos k : ℤ) : ℝ) * h) y) 0 =
          deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) (-(mPos k : ℝ) * h) := by
        rw [deriv_snd_gaussian1D_shift_eq ε (-(sPos i : ℝ) * h)]
        congr 2; ext y; congr 1; push_cast; ring
      have h2 : deriv (fun y ↦ gaussian1D ε (-((sPos i + mPos k : ℤ) : ℝ) * h) y) 0 =
          deriv (fun y ↦ gaussian1D ε (-(sPos i : ℝ) * h) y) ((mPos k : ℝ) * h) := by
        rw [deriv_snd_gaussian1D_shift_eq ε (-(sPos i : ℝ) * h)]
        congr 2; ext y; congr 1; push_cast; ring
      rw [h1, h2]; ring
    rw [hs_sum, hm_sum, ← mul_add]
  have hrowM_eq : ∀ r : Fin nM,
      (evalMatrix (mkD1Matrix sPos mPos) (ε ^ 2 * h ^ 2) *ᵥ
          Fin.addCases (fun j ↦ h * α j) β) (Fin.natAdd nS r) =
        evalVec (mkD1Rhs sPos mPos) (ε ^ 2 * h ^ 2) (Fin.natAdd nS r) ↔
      h ^ 2 * (∑ j, (deriv (fun x ↦ gaussian1D ε x (-(sPos j : ℝ) * h)) (-(mPos r : ℝ) * h) -
          deriv (fun x ↦ gaussian1D ε x ((sPos j : ℝ) * h)) (-(mPos r : ℝ) * h)) * α j +
        ∑ k, (deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) (-(mPos k : ℝ) * h))
            (-(mPos r : ℝ) * h) +
          deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) ((mPos k : ℝ) * h))
            (-(mPos r : ℝ) * h)) * β k) =
      h ^ 2 * deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) 0) (-(mPos r : ℝ) * h) := by
    intro r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_natAdd_castAdd,
      mkD1Matrix_natAdd_natAdd, mkD1Rhs_natAdd, Fin.addCases_left, Fin.addCases_right]
    simp only [ExpPoly.eval_sub, ExpPoly.eval_append, d1yPhi1DExp_eval_neg, d1xyPhi1DExp_eval_neg]
    have hs_sum :
        (∑ x : Fin nS, (h * deriv (fun z ↦ gaussian1D ε z 0) (-((mPos r - sPos x : ℤ) : ℝ) * h) -
            h * deriv (fun z ↦ gaussian1D ε z 0) (-((mPos r + sPos x : ℤ) : ℝ) * h)) *
            (h * α x)) =
        h ^ 2 * ∑ j : Fin nS,
          (deriv (fun x ↦ gaussian1D ε x (-(sPos j : ℝ) * h)) (-(mPos r : ℝ) * h) -
            deriv (fun x ↦ gaussian1D ε x ((sPos j : ℝ) * h)) (-(mPos r : ℝ) * h)) * α j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : deriv (fun z ↦ gaussian1D ε z 0) (-((mPos r - sPos j : ℤ) : ℝ) * h) =
          deriv (fun x ↦ gaussian1D ε x (-(sPos j : ℝ) * h)) (-(mPos r : ℝ) * h) := by
        rw [deriv_fst_gaussian1D_shift_eq ε (-(mPos r : ℝ) * h)]; congr 1; push_cast; ring
      have h2 : deriv (fun z ↦ gaussian1D ε z 0) (-((mPos r + sPos j : ℤ) : ℝ) * h) =
          deriv (fun x ↦ gaussian1D ε x ((sPos j : ℝ) * h)) (-(mPos r : ℝ) * h) := by
        rw [deriv_fst_gaussian1D_shift_eq ε (-(mPos r : ℝ) * h)]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    have hm_sum :
        (∑ x : Fin nM,
          (h ^ 2 * deriv (fun z ↦ deriv (fun y ↦ gaussian1D ε z y) 0)
              (-((mPos r - mPos x : ℤ) : ℝ) * h) +
            h ^ 2 * deriv (fun z ↦ deriv (fun y ↦ gaussian1D ε z y) 0)
              (-((mPos r + mPos x : ℤ) : ℝ) * h)) * β x) =
        h ^ 2 * ∑ k : Fin nM,
          (deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) (-(mPos k : ℝ) * h))
              (-(mPos r : ℝ) * h) +
            deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) ((mPos k : ℝ) * h))
              (-(mPos r : ℝ) * h)) * β k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : deriv (fun z ↦ deriv (fun y ↦ gaussian1D ε z y) 0)
            (-((mPos r - mPos k : ℤ) : ℝ) * h) =
          deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) (-(mPos k : ℝ) * h))
            (-(mPos r : ℝ) * h) := by
        rw [deriv_fst_deriv_snd_shift_eq ε (-(mPos r : ℝ) * h)]; congr 1; push_cast; ring
      have h2 : deriv (fun z ↦ deriv (fun y ↦ gaussian1D ε z y) 0)
            (-((mPos r + mPos k : ℤ) : ℝ) * h) =
          deriv (fun x ↦ deriv (fun y ↦ gaussian1D ε x y) ((mPos k : ℝ) * h))
            (-(mPos r : ℝ) * h) := by
        rw [deriv_fst_deriv_snd_shift_eq ε (-(mPos r : ℝ) * h)]; congr 1; push_cast; ring
      rw [h1, h2]; ring
    rw [hs_sum, hm_sum, ← mul_add]
  constructor
  · rintro ⟨hc, hz, hS, hM⟩
    have hα₀ : α₀ = 0 := by simpa [sub_self, Finset.sum_const_zero, add_zero] using hc
    have hγ : γ = 0 := by have hz' := hzero_row.mp hz; linarith
    refine ⟨hα₀, hγ, ?_⟩
    ext row
    refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) row
    · rw [hrowS_eq i]
      have hSi := hS i
      rw [hα₀, hγ, mul_zero, zero_add, add_zero] at hSi
      rw [hSi]
    · rw [hrowM_eq r]
      have hMr := hM r
      rw [hα₀, mul_zero, zero_add] at hMr
      rw [hMr]
  · rintro ⟨rfl, rfl, hred⟩
    refine ⟨by simp, hzero_row.mpr (by ring), fun i ↦ ?_, fun r ↦ ?_⟩
    · have hi := (hrowS_eq i).mp (congrFun hred (Fin.castAdd nM i))
      have hic := mul_left_cancel₀ hh hi
      simpa [zero_mul, mul_zero, zero_add, add_zero] using hic
    · have hr := (hrowM_eq r).mp (congrFun hred (Fin.natAdd nS r))
      have hrc := mul_left_cancel₀ hh2 hr
      simpa [zero_mul, mul_zero, zero_add] using hrc

/-! ### 3. Generic Local Truncation Error Engine for Symmetric 1D First-Derivative Stencils -/

/-- General odd-symmetric 1D Hermite finite-difference approximation of $u'(x_0)$ with dimensionless
function weights `a i` at $\pm s_i h$ and derivative weights `b k` at $\pm m_k h$:
$$\sum_i \frac{a_i}{h} (u(x_0 - s_i h) - u(x_0 + s_i h)) +
  \sum_k b_k (u'(x_0 - m_k h) + u'(x_0 + m_k h)).$$ -/
noncomputable def symFirstDerivApprox {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  (∑ i : Fin nS, (a i / h) * (u (x₀ - sPos i * h) - u (x₀ + sPos i * h))) +
  (∑ k : Fin nM, b k * (deriv u (x₀ - mPos k * h) + deriv u (x₀ + mPos k * h)))

/-- Local truncation error $\tau_0 = \mathrm{approx} - u'(x_0)$ of a symmetric 1D first-derivative
RBF-HFD formula. -/
noncomputable def symFirstDerivLTE {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  symFirstDerivApprox sPos mPos a b u x₀ h - deriv u x₀

/-- Truncated polynomial surrogate of `symFirstDerivLTE` obtained by replacing `a, b` with rational
polynomials `pa, pb / D` in $t = \varepsilon^2 h^2$ and replacing $u, u'$ shifts by their Taylor
polynomials up to order $2r + 1$. -/
noncomputable def symFirstDerivPolyTau {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (u : ℝ → ℝ) (x₀ ε h : ℝ) : ℝ :=
  (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    (-2 * ∑ m ∈ Finset.range (r + 1),
      (sPos i ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
        iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) +
  (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
    (2 * ∑ m ∈ Finset.range (r + 1),
      (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
        iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) -
  iteratedDeriv 1 u x₀

theorem symFirstDerivPolyTau_def {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (u : ℝ → ℝ) (x₀ ε h : ℝ) :
    symFirstDerivPolyTau sPos mPos pa pb D r u x₀ ε h =
      (∑ i : Fin nS, (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        (-2 * ∑ m ∈ Finset.range (r + 1),
          (sPos i ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
            iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) +
      (∑ k : Fin nM, (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
        (2 * ∑ m ∈ Finset.range (r + 1),
          (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) -
      iteratedDeriv 1 u x₀ := rfl

private theorem antisym_shift_div_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {r : ℕ}
    (hu : ContDiff ℝ ((2 * r + 3 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ (u (x₀ - c * h) - u (x₀ + c * h)) / h -
      (-2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
          iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have hm := taylor_shift_1D_isBigO (u := u) (x₀ := x₀) (c := -c) (N := 2 * r + 3) hu
  have hp := taylor_shift_1D_isBigO (u := u) (x₀ := x₀) (c := c) (N := 2 * r + 3) hu
  have hdiff : (fun h : ℝ ↦ u (x₀ + -c * h) -
      ∑ k ∈ Finset.range (2 * r + 3),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k -
      (u (x₀ + c * h) - ∑ k ∈ Finset.range (2 * r + 3),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 3) :=
    (hm.sub hp).mono nhdsWithin_le_nhds
  have hsum_eq : ∀ h : ℝ,
      (∑ k ∈ Finset.range (2 * r + 3),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) -
      (∑ k ∈ Finset.range (2 * r + 3),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =
      h * (-2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
          iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)) := by
    intro h
    rw [← Finset.sum_sub_distrib]
    have hpair : ∀ n : ℕ,
        ∑ k ∈ Finset.range (2 * n + 1),
          (((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k -
            (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =
        h * (-2 * ∑ m ∈ Finset.range n,
          (c ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
            iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have heven0 : (-c) ^ (2 * n) = c ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
        have hodd : (-c) ^ (2 * n + 1) = -(c ^ (2 * n + 1)) := by
          calc (-c) ^ (2 * n + 1) = (-c) ^ (2 * n) * (-c) := pow_succ (-c) (2 * n)
            _ = c ^ (2 * n) * (-c) := by rw [heven0]
            _ = -(c ^ (2 * n + 1)) := by rw [pow_succ]; ring
        have heven : (-c) ^ (2 * n + 2) = c ^ (2 * n + 2) := by
          rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, neg_sq, ← pow_mul]
        rw [show (2 * n + 1) + 1 = 2 * n + 2 by omega, hodd, heven]
        ring
    simpa [show 2 * (r + 1) + 1 = 2 * r + 3 by omega] using hpair (r + 1)
  have hdiv := hdiff.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h⁻¹) (𝓝[≠] 0))
  refine hdiv.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    have hs := hsum_eq h
    have hx : x₀ + -c * h = x₀ - c * h := by ring
    rw [hx]
    have hnum : u (x₀ - c * h) - ∑ k ∈ Finset.range (2 * r + 3),
          ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k -
        (u (x₀ + c * h) - ∑ k ∈ Finset.range (2 * r + 3),
          (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv k u x₀ * h ^ k) =
        (u (x₀ - c * h) - u (x₀ + c * h)) -
          h * (-2 * ∑ m ∈ Finset.range (r + 1),
            (c ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
              iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)) := by linarith
    rw [hnum]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    rw [show 2 * r + 3 = (2 * r + 2) + 1 by omega, pow_succ]
    field_simp

private theorem sym_deriv_shift_isBigO {u : ℝ → ℝ} {x₀ c : ℝ} {r : ℕ}
    (hu : ContDiff ℝ ((2 * r + 3 : ℕ) : ℕ∞) u) :
    (fun h : ℝ ↦ (deriv u (x₀ - c * h) + deriv u (x₀ + c * h)) -
      (2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m))) =O[𝓝 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
  have hm := taylor_shift_deriv_1D_isBigO (u := u) (x₀ := x₀) (c := -c) (N := 2 * r + 2) hu
  have hp := taylor_shift_deriv_1D_isBigO (u := u) (x₀ := x₀) (c := c) (N := 2 * r + 2) hu
  refine (hm.add hp).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hx : x₀ + -c * h = x₀ - c * h := by ring
  rw [hx]
  have hsum_eq :
      (∑ k ∈ Finset.range (2 * r + 2),
        ((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 1) u x₀ * h ^ k) +
      (∑ k ∈ Finset.range (2 * r + 2),
        (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 1) u x₀ * h ^ k) =
      2 * ∑ m ∈ Finset.range (r + 1),
        (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
          iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m) := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ n : ℕ,
        ∑ k ∈ Finset.range (2 * n),
          (((-c) ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 1) u x₀ * h ^ k +
            (c ^ k / (Nat.factorial k : ℝ)) * iteratedDeriv (k + 1) u x₀ * h ^ k) =
        2 * ∑ m ∈ Finset.range n,
          (c ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
            iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m) := by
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

private theorem intPoly_eval_continuous (q : IntPoly) :
    Continuous (fun t : ℝ ↦ IntPoly.eval q t) := by
  induction q with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

/-- **Master analytic reduction for 1D first-derivative LTE**: if the dimensionless weights
`a(t), b(t)` match `pa(t)/D, pb(t)/D` to `O(t^{r+1})` on `𝓝 0`, then `symFirstDerivLTE` matches
its polynomial surrogate `symFirstDerivPolyTau` to `O(h^{2r+2})` on `𝓝[≠] 0` for every smooth `u`
and every `ε ∈ ℝ`. -/
theorem symFirstDerivLTE_sub_polyTau_isBigO {nS nM : ℕ}
    (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : ℝ → Fin nS → ℝ) (b : ℝ → Fin nM → ℝ)
    (pa : Fin nS → IntPoly) (pb : Fin nM → IntPoly) (D : ℤ) (r : ℕ)
    (ha : ∀ i, (fun t ↦ a t i - IntPoly.eval (pa i) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    (hb : ∀ k, (fun t ↦ b t k - IntPoly.eval (pb k) t / (D : ℝ)) =O[𝓝 0]
      fun t ↦ t ^ (r + 1))
    {u : ℝ → ℝ} (hu : ContDiff ℝ ((2 * r + 3 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE sPos mPos (a (ε ^ 2 * h ^ 2)) (b (ε ^ 2 * h ^ 2)) u x₀ h -
      symFirstDerivPolyTau sPos mPos pa pb D r u x₀ ε h) =O[𝓝[≠] 0]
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
        ((intPoly_eval_continuous (pa i)).comp
          (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsum := ((ha_h i).trans hpow1).add hp_bdd
    exact hsum.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hb_bdd : ∀ k, (fun h : ℝ ↦ b (ε ^ 2 * h ^ 2) k) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
    intro k
    have hp_bdd : (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) =O[𝓝[≠] 0]
        fun _ ↦ (1 : ℝ) := by
      have hc : Continuous (fun h : ℝ ↦ IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) :=
        ((intPoly_eval_continuous (pb k)).comp
          (continuous_const.mul (continuous_pow 2))).div_const _
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsum := ((hb_h k).trans hpow1).add hp_bdd
    exact hsum.congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring) EventuallyEq.rfl
  have hS_sum : (fun h : ℝ ↦ ∑ i : Fin nS,
      ((a (ε ^ 2 * h ^ 2) i / h) * (u (x₀ - sPos i * h) - u (x₀ + sPos i * h)) -
        (IntPoly.eval (pa i) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          (-2 * ∑ m ∈ Finset.range (r + 1),
            (sPos i ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
              iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun i _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ -2 * ∑ m ∈ Finset.range (r + 1),
      (sPos i ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) *
        iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsub : (fun h : ℝ ↦ (u (x₀ - sPos i * h) - u (x₀ + sPos i * h)) / h - T h) =O[𝓝[≠] 0]
        fun h : ℝ ↦ h ^ (2 * r + 2) := antisym_shift_div_isBigO (c := sPos i) hu
    have h1 := ((ha_bdd i).mul hsub).congr_right fun h ↦ one_mul _
    have h2 := ((ha_h i).mul hT_bdd).congr_right fun h ↦ mul_one _
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    dsimp only [T]
    field_simp
    ring
  have hM_sum : (fun h : ℝ ↦ ∑ k : Fin nM,
      (b (ε ^ 2 * h ^ 2) k * (deriv u (x₀ - mPos k * h) + deriv u (x₀ + mPos k * h)) -
        (IntPoly.eval (pb k) (ε ^ 2 * h ^ 2) / (D : ℝ)) *
          (2 * ∑ m ∈ Finset.range (r + 1),
            (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
              iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ (2 * r + 2) := by
    refine (Asymptotics.IsBigO.sum fun k _ ↦ ?_).congr_left fun h ↦ Finset.sum_apply h _ _
    let T : ℝ → ℝ := fun h ↦ 2 * ∑ m ∈ Finset.range (r + 1),
      (mPos k ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) *
        iteratedDeriv (2 * m + 1) u x₀ * h ^ (2 * m)
    have hT_bdd : T =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
      have hc : Continuous T := by unfold T; fun_prop
      exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hsub : (fun h : ℝ ↦
        (deriv u (x₀ - mPos k * h) + deriv u (x₀ + mPos k * h)) - T h) =O[𝓝[≠] 0]
        fun h : ℝ ↦ h ^ (2 * r + 2) :=
      (sym_deriv_shift_isBigO (c := mPos k) hu).mono nhdsWithin_le_nhds
    have h1 := ((hb_bdd k).mul hsub).congr_right fun h ↦ one_mul _
    have h2 := ((hb_h k).mul hT_bdd).congr_right fun h ↦ mul_one _
    refine (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only [T]
    ring
  refine (hS_sum.add hM_sum).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [symFirstDerivLTE, symFirstDerivApprox, symFirstDerivPolyTau]
  rw [iteratedDeriv_one, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-! ### 4. Order 4 Formula: Closed-Form Weights, Sign Erratum Witness, and LTE -/

/-- Exact closed-form weight $\alpha_{-1}(\varepsilon, h)$ for the Order-4 Gaussian RBF-HFD
first-derivative formula, valid for all $\varepsilon, h > 0$:
$$\alpha_{-1}(\varepsilon, h) =
  -\frac{2 \varepsilon^2 h e^{3 t} (-4 t + e^{4 t} - 1)}{-8 t e^{4 t} + e^{8 t} - 1},
  \qquad t = \varepsilon^2 h^2.$$ -/
noncomputable def alphaNeg1ClosedOrd4 (ε h : ℝ) : ℝ :=
  let t := ε ^ 2 * h ^ 2
  (-2 * ε ^ 2 * h * Real.exp (3 * t) * (-4 * t + Real.exp (4 * t) - 1)) /
    (-8 * t * Real.exp (4 * t) + Real.exp (8 * t) - 1)

/-- Verbatim formula printed in Table 1, Order 4 (line 285) of `arXiv:2412.10036v1` for
$\alpha_{-1}$, which omits the leading minus sign (giving $\alpha_1 = -\alpha_{-1}$). -/
noncomputable def paperAlphaNeg1PrintedOrd4 (ε h : ℝ) : ℝ :=
  let t := ε ^ 2 * h ^ 2
  2 * ε ^ 2 * h * Real.exp (3 * t) * (-4 * t + Real.exp (4 * t) - 1) /
    (-8 * t * Real.exp (4 * t) + Real.exp (8 * t) - 1)

/-- Exact closed-form weight $\beta_{-1}(\varepsilon, h)$ for the Order-4 Gaussian RBF-HFD
first-derivative formula from Table 1 (line 286):
$$\beta_{-1}(\varepsilon, h) =
  \frac{e^t (2 t \cosh(2 t) - \sinh(2 t))}{4 t - \sinh(4 t)}, \qquad t = \varepsilon^2 h^2.$$ -/
noncomputable def betaNeg1ClosedOrd4 (ε h : ℝ) : ℝ :=
  let t := ε ^ 2 * h ^ 2
  Real.exp t * (2 * t * Real.cosh (2 * t) - Real.sinh (2 * t)) / (4 * t - Real.sinh (4 * t))

private theorem sinh_gt_self_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one] at h
    norm_num at h
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hcube : 0 < x ^ 3 / 6 := by positivity
  have h1' : 1 + x + x ^ 2 / 2 < Real.exp x := by linarith
  have h2 : Real.exp (-x) < 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg]
    have hinv1 : (Real.exp x)⁻¹ < (1 + x + x ^ 2 / 2)⁻¹ := inv_strictAnti₀ hpos h1'
    have hinv2 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
      have hmul : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by
        have hid : (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
        have hx4 : 0 ≤ x ^ 4 / 4 := by positivity
        linarith
      exact (inv_le_iff_one_le_mul₀' hpos).mpr hmul
    exact lt_of_lt_of_le hinv1 hinv2
  linarith

/-- **Exact verification of the closed-form Order-4 Gaussian RBF-HFD weights**: for all
$\varepsilon > 0$ and $h > 0$, `(h * alphaNeg1ClosedOrd4 ε h, betaNeg1ClosedOrd4 ε h)` solves the
exact $2 \times 2$ Gaussian RBF-HFD collocation system. -/
theorem d1Ord4_closed_form_solves_collocation {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    evalMatrix (mkD1Matrix ![1] ![1]) (ε ^ 2 * h ^ 2) *ᵥ
      ![h * alphaNeg1ClosedOrd4 ε h, betaNeg1ClosedOrd4 ε h] =
    evalVec (mkD1Rhs ![1] ![1]) (ε ^ 2 * h ^ 2) := by
  set t : ℝ := ε ^ 2 * h ^ 2
  have ht : 0 < t := by positivity
  have hsinh : 4 * t < Real.sinh (4 * t) := sinh_gt_self_of_pos (by linarith)
  have hden1_eq : -8 * t * Real.exp (4 * t) + Real.exp (8 * t) - 1 =
      2 * Real.exp (4 * t) * (Real.sinh (4 * t) - 4 * t) := by
    rw [Real.sinh_eq]
    have he8 : Real.exp (8 * t) = Real.exp (4 * t) * Real.exp (4 * t) := by
      rw [← Real.exp_add]; ring_nf
    have hem4 : Real.exp (4 * t) * Real.exp (-(4 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have ha : h * alphaNeg1ClosedOrd4 ε h =
      -(t * Real.exp (3 * t) * (-4 * t + Real.exp (4 * t) - 1)) /
        (Real.exp (4 * t) * (Real.sinh (4 * t) - 4 * t)) := by
    unfold alphaNeg1ClosedOrd4
    dsimp only
    change h * ((-2 * ε ^ 2 * h * Real.exp (3 * t) * (-4 * t + Real.exp (4 * t) - 1)) /
      (-8 * t * Real.exp (4 * t) + Real.exp (8 * t) - 1)) = _
    rw [hden1_eq]
    have hth : ε ^ 2 * h * h = t := by dsimp [t]; ring
    have hexp : Real.exp (4 * t) ≠ 0 := (Real.exp_pos _).ne'
    have hsh : Real.sinh (4 * t) - 4 * t ≠ 0 := by linarith
    field_simp
    linear_combination -2 * Real.exp (3 * t) * (-4 * t + Real.exp (4 * t) - 1) * hth
  have hb : betaNeg1ClosedOrd4 ε h =
      -(Real.exp t * (2 * t * Real.cosh (2 * t) - Real.sinh (2 * t))) /
        (Real.sinh (4 * t) - 4 * t) := by
    unfold betaNeg1ClosedOrd4
    dsimp only
    change Real.exp t * (2 * t * Real.cosh (2 * t) - Real.sinh (2 * t)) /
      (4 * t - Real.sinh (4 * t)) = _
    rw [← neg_div_neg_eq]
    congr 1; ring
  set u : ℝ := Real.exp t
  have hu_ne : u ≠ 0 := (Real.exp_pos t).ne'
  have he2 : Real.exp (2 * t) = u ^ 2 := by dsimp [u]; rw [← Real.exp_nat_mul]; norm_num
  have hem2 : Real.exp (-(2 * t)) = (u ^ 2)⁻¹ := by rw [Real.exp_neg, he2]
  have he3 : Real.exp (3 * t) = u ^ 3 := by dsimp [u]; rw [← Real.exp_nat_mul]; norm_num
  have he4 : Real.exp (4 * t) = u ^ 4 := by dsimp [u]; rw [← Real.exp_nat_mul]; norm_num
  have hem4' : Real.exp (-(4 * t)) = (u ^ 4)⁻¹ := by rw [Real.exp_neg, he4]
  have hsh : (u ^ 4 - (u ^ 4)⁻¹) / 2 - 4 * t ≠ 0 := by
    rw [← hem4', ← he4, ← Real.sinh_eq]; linarith
  have hden_ne : u ^ 8 - 8 * t * u ^ 4 - 1 ≠ 0 := by
    intro h0
    apply hsh
    have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu_ne
    field_simp
    linarith
  ext i
  fin_cases i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (evalMatrix (mkD1Matrix ![1] ![1]) t (Fin.castAdd 1 0) (Fin.castAdd 1 0)) *
        (h * alphaNeg1ClosedOrd4 ε h) +
      (evalMatrix (mkD1Matrix ![1] ![1]) t (Fin.castAdd 1 0) (Fin.natAdd 1 0)) *
        betaNeg1ClosedOrd4 ε h =
      evalVec (mkD1Rhs ![1] ![1]) t (Fin.castAdd 1 0)
    simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_castAdd_castAdd,
      mkD1Matrix_castAdd_natAdd, mkD1Rhs_castAdd, Fin.isValue, Matrix.cons_val_zero]
    dsimp only [phi1DExp, d1Phi1DExp]
    simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
      ExpTerm.eval_def]
    norm_num [ha, hb]
    rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, show Real.exp (-(4 * t)) = (u ^ 4)⁻¹ from hem4',
      he2, hem2, he3, he4, show Real.exp (-t) = u⁻¹ by rw [Real.exp_neg]]
    have hd1 : -1 - u ^ 4 * t * 8 + u ^ 8 ≠ 0 := by convert hden_ne using 1; ring
    field_simp [hu_ne, hsh]
    apply mul_left_cancel₀ hd1
    have hcancel := mul_inv_cancel₀ hd1
    linear_combination (16 * u ^ 4 * t - 2 * u ^ 8 + 2) * hcancel
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (evalMatrix (mkD1Matrix ![1] ![1]) t (Fin.natAdd 1 0) (Fin.castAdd 1 0)) *
        (h * alphaNeg1ClosedOrd4 ε h) +
      (evalMatrix (mkD1Matrix ![1] ![1]) t (Fin.natAdd 1 0) (Fin.natAdd 1 0)) *
        betaNeg1ClosedOrd4 ε h =
      evalVec (mkD1Rhs ![1] ![1]) t (Fin.natAdd 1 0)
    simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_natAdd_castAdd,
      mkD1Matrix_natAdd_natAdd, mkD1Rhs_natAdd, Fin.isValue, Matrix.cons_val_zero]
    dsimp only [d1yPhi1DExp, d1xyPhi1DExp]
    simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
      ExpTerm.eval_def]
    norm_num [ha, hb]
    rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, show Real.exp (-(4 * t)) = (u ^ 4)⁻¹ from hem4',
      he2, hem2, he3, he4, show Real.exp (-t) = u⁻¹ by rw [Real.exp_neg]]
    have hd2 : -1 - t * u ^ 4 * 8 + u ^ 8 ≠ 0 := by convert hden_ne using 1; ring
    field_simp [hu_ne, hsh]
    apply mul_left_cancel₀ hd2
    have hcancel := mul_inv_cancel₀ hd2
    linear_combination (-16 * t * u ^ 4 - 4 * t * u ^ 8 + 4 * t + 32 * t ^ 2 * u ^ 4 +
      2 * u ^ 8 - 2) * hcancel

/-- **Counterexample to the printed sign of $\alpha_{-1}$ in Table 1, Order 4** (line 285):
for $\varepsilon = 1 > 0$ and $h = 1 > 0$, `paperAlphaNeg1PrintedOrd4 1 1` is strictly positive,
so putting $\alpha_1 = -\alpha_{-1}$ on $u(x) = x$ yields `symFirstDerivApprox < 0 ≠ deriv id 0 = 1`
and fails the Order-4 Gaussian collocation linear system. -/
theorem paper_table1_ord4_alpha_sign_counterexample :
    0 < paperAlphaNeg1PrintedOrd4 1 1 ∧
      symFirstDerivApprox ![1] ![1] ![1 * paperAlphaNeg1PrintedOrd4 1 1]
        ![betaNeg1ClosedOrd4 1 1] (fun x ↦ x) 0 1 ≠ deriv (fun x ↦ x) 0 ∧
      evalMatrix (mkD1Matrix ![1] ![1]) (1 ^ 2 * 1 ^ 2) *ᵥ
        ![1 * paperAlphaNeg1PrintedOrd4 1 1, betaNeg1ClosedOrd4 1 1] ≠
        evalVec (mkD1Rhs ![1] ![1]) (1 ^ 2 * 1 ^ 2) := by
  have hsh : (4 : ℝ) < Real.sinh 4 := sinh_gt_self_of_pos (by norm_num)
  have he4 : 5 < Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one] at h
    norm_num at h
    linarith
  have hden_eq : -8 * (1 : ℝ) * Real.exp 4 + Real.exp 8 - 1 =
      2 * Real.exp 4 * (Real.sinh 4 - 4) := by
    rw [Real.sinh_eq]
    have he8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have hem4 : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hpos_p : 0 < paperAlphaNeg1PrintedOrd4 1 1 := by
    dsimp only [paperAlphaNeg1PrintedOrd4]
    have hrew : 2 * 1 ^ 2 * 1 * Real.exp (3 * (1 ^ 2 * 1 ^ 2)) *
        (-4 * (1 ^ 2 * 1 ^ 2) + Real.exp (4 * (1 ^ 2 * 1 ^ 2)) - 1) /
        (-8 * (1 ^ 2 * 1 ^ 2) * Real.exp (4 * (1 ^ 2 * 1 ^ 2)) +
          Real.exp (8 * (1 ^ 2 * 1 ^ 2)) - 1) =
        (2 * Real.exp 3 * (Real.exp 4 - 5)) / (-8 * 1 * Real.exp 4 + Real.exp 8 - 1) := by
      ring_nf
    rw [hrew, hden_eq]
    have hexp3 : 0 < Real.exp 3 := Real.exp_pos 3
    have hexp4 : 0 < Real.exp 4 := Real.exp_pos 4
    have hnum : 0 < Real.exp 4 - 5 := by linarith
    have hdiff : 0 < Real.sinh 4 - 4 := by linarith
    exact div_pos (by positivity) (by positivity)
  have hb_neg : betaNeg1ClosedOrd4 1 1 < 0 := by
    dsimp only [betaNeg1ClosedOrd4]
    have hrew : Real.exp (1 ^ 2 * 1 ^ 2) *
        (2 * (1 ^ 2 * 1 ^ 2) * Real.cosh (2 * (1 ^ 2 * 1 ^ 2)) -
          Real.sinh (2 * (1 ^ 2 * 1 ^ 2))) /
        (4 * (1 ^ 2 * 1 ^ 2) - Real.sinh (4 * (1 ^ 2 * 1 ^ 2))) =
        Real.exp 1 * (2 * Real.cosh 2 - Real.sinh 2) / (4 - Real.sinh 4) := by
      ring_nf
    rw [hrew]
    have hnum_pos : 0 < 2 * Real.cosh 2 - Real.sinh 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have he2 : 0 < Real.exp 2 := Real.exp_pos 2
      have hem2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
      linarith
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    exact div_neg_of_pos_of_neg (mul_pos hexp1 hnum_pos) (by linarith)
  refine ⟨hpos_p, ?_, ?_⟩
  · have happrox : symFirstDerivApprox ![1] ![1] ![1 * paperAlphaNeg1PrintedOrd4 1 1]
        ![betaNeg1ClosedOrd4 1 1] (fun x ↦ x) 0 1 =
        -2 * paperAlphaNeg1PrintedOrd4 1 1 + 2 * betaNeg1ClosedOrd4 1 1 := by
      simp only [symFirstDerivApprox, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        deriv_id'']
      ring
    rw [happrox, deriv_id'']
    linarith
  · intro heq
    have hsol := congrFun (d1Ord4_closed_form_solves_collocation zero_lt_one zero_lt_one)
      (Fin.castAdd 1 0)
    have hbad := congrFun heq (Fin.castAdd 1 0)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsol hbad
    simp only [evalMatrix_apply, evalVec_apply, mkD1Rhs_castAdd, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hsol hbad
    have hcoeff : (mkD1Matrix ![1] ![1] (Fin.castAdd 1 0) 0).eval (1 ^ 2 * 1 ^ 2) =
        1 - Real.exp (-4) := by
      change (mkD1Matrix ![1] ![1] (Fin.castAdd 1 0) (Fin.castAdd 1 0)).eval (1 ^ 2 * 1 ^ 2) = _
      rw [mkD1Matrix_castAdd_castAdd, ExpPoly.eval_sub, phi1DExp_eval_eq, phi1DExp_eval_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, sub_self, Int.cast_zero, neg_zero, zero_mul,
        Real.exp_zero]
      congr 2; norm_num
    rw [hcoeff] at hsol hbad
    have hsum : paperAlphaNeg1PrintedOrd4 1 1 + alphaNeg1ClosedOrd4 1 1 = 0 := by
      dsimp only [paperAlphaNeg1PrintedOrd4, alphaNeg1ClosedOrd4]
      ring
    have hpos_m : 0 < 1 - Real.exp (-4) := by
      have : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    nlinarith

private def qD1Ord4 : Matrix (Fin 2) (Fin 2) IntPoly :=
  Matrix.of ![
    ![
      [15, -30, 48, 104],
      [15, 0, -12]
    ],
    ![
      [15, 0, -12],
      [15, 30, 28, 16]
    ]
  ]

private def dD1Ord4 : Fin 2 → ℕ := ![3, 3]
private def scD1Ord4 : Fin 2 → ℤ :=
  ![960, 960]

/-- Exact integer numerator polynomials (over `denomD1Ord4 = 120`) of the
Order-4 1D first-derivative Gaussian RBF-HFD weights up to `t ^ 3`. -/
def polyD1Ord4 : Fin 2 → IntPoly :=
  ![
    [-90, -30, 27, 3],
    [-30, -30, -3, 7]
  ]

/-- Common positive integer denominator `120` for `polyD1Ord4`. -/
def denomD1Ord4 : ℤ := 120

/-- Exact dimensionless Order-4 1D first-derivative Gaussian RBF-HFD weight vector
`(h * α_{-1}, β_{-1})` as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD1Ord4 (t : ℝ) : Fin 2 → ℝ :=
  collocationSol (mkD1Matrix ![1] ![1]) (mkD1Rhs ![1] ![1]) polyD1Ord4 denomD1Ord4 t

private theorem preD1Ord4_ok :
    checkPrecondFast (mkD1Matrix ![1] ![1]) qD1Ord4 dD1Ord4 scD1Ord4 = true := by decide

private theorem resD1Ord4_ok :
    checkResidualFast (mkD1Matrix ![1] ![1]) (mkD1Rhs ![1] ![1]) qD1Ord4 dD1Ord4
      polyD1Ord4 denomD1Ord4 4 = true := by decide

/-- `weightsD1Ord4` uniquely solves the Order-4 Gaussian collocation system near $t = 0$. -/
theorem weightsD1Ord4_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD1Matrix ![1] ![1]) t *ᵥ weightsD1Ord4 t =
        evalVec (mkD1Rhs ![1] ![1]) t ∧
      ∀ v : Fin 2 → ℝ, evalMatrix (mkD1Matrix ![1] ![1]) t *ᵥ v =
        evalVec (mkD1Rhs ![1] ![1]) t → v = weightsD1Ord4 t :=
  eventually_collocationSol_spec _ _ _ preD1Ord4_ok

/-- **Order-4 weight Taylor expansion**:
$h \alpha_{-1} = -\frac{3}{4} - \frac{t}{4} + \frac{9 t^2}{40} + \frac{t^3}{40} + O(t^4)$ and
$\beta_{-1} = -\frac{1}{4} - \frac{t}{4} - \frac{t^2}{40} + \frac{7 t^3}{120} + O(t^4)$. -/
theorem weightsD1Ord4_isBigO (i : Fin 2) :
    (fun t : ℝ ↦ weightsD1Ord4 t i - IntPoly.eval (polyD1Ord4 i) t / (denomD1Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preD1Ord4_ok resD1Ord4_ok (by decide) i

/-- **Order-4 flat-limit convergence** ($\varepsilon \to 0$):
$(h \alpha_{-1}, \beta_{-1}) \to (-3/4, -1/4)$, matching Collatz Table 3. -/
theorem weightsD1Ord4_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD1Ord4 t 0) (𝓝 0) (𝓝 (-3 / 4 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord4 t 1) (𝓝 0) (𝓝 (-1 / 4 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD1Ord4_ok resD1Ord4_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD1Ord4_ok resD1Ord4_ok (by decide) 1).tendsto
  have hv0 : collocationSol (mkD1Matrix ![1] ![1]) (mkD1Rhs ![1] ![1])
      polyD1Ord4 denomD1Ord4 0 0 = -3 / 4 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord4, denomD1Ord4]
  have hv1 : collocationSol (mkD1Matrix ![1] ![1]) (mkD1Rhs ![1] ![1])
      polyD1Ord4 denomD1Ord4 0 1 = -1 / 4 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord4, denomD1Ord4]
  rw [hv0] at h0
  rw [hv1] at h1
  exact ⟨h0, h1⟩

/-- **Order-4 Local Truncation Error** (Table 1, row 1):
$$\tau_0 = \frac{h^4}{120}\bigl(-60 \varepsilon^4 u'(x_0) - 20 \varepsilon^2 u^{(3)}(x_0) -
  u^{(5)}(x_0)\bigr) + O(h^6)$$
for every `ContDiff ℝ 7 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD1Ord4_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((7 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![1] ![1]
        (fun i ↦ weightsD1Ord4 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD1Ord4 (ε ^ 2 * h ^ 2) (Fin.natAdd 1 k)) u x₀ h -
      (h ^ 4 / 120) * (-60 * ε ^ 4 * deriv u x₀ - 20 * ε ^ 2 * iteratedDeriv 3 u x₀ -
        iteratedDeriv 5 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
  have hpow34 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
    have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0))).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
  have ha : ∀ i : Fin 1, (fun t : ℝ ↦ weightsD1Ord4 t (Fin.castAdd 1 i) -
      IntPoly.eval (polyD1Ord4 (Fin.castAdd 1 i)) t / (denomD1Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := fun i ↦ (weightsD1Ord4_isBigO (Fin.castAdd 1 i)).trans hpow34
  have hb : ∀ k : Fin 1, (fun t : ℝ ↦ weightsD1Ord4 t (Fin.natAdd 1 k) -
      IntPoly.eval (polyD1Ord4 (Fin.natAdd 1 k)) t / (denomD1Ord4 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := fun k ↦ (weightsD1Ord4_isBigO (Fin.natAdd 1 k)).trans hpow34
  have h1 := symFirstDerivLTE_sub_polyTau_isBigO ![1] ![1]
    (fun t i ↦ weightsD1Ord4 t (Fin.castAdd 1 i))
    (fun t k ↦ weightsD1Ord4 t (Fin.natAdd 1 k))
    (fun i ↦ polyD1Ord4 (Fin.castAdd 1 i))
    (fun k ↦ polyD1Ord4 (Fin.natAdd 1 k)) denomD1Ord4 2 ha hb hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (-1 / 60 : ℝ) * ε ^ 2 * iteratedDeriv 5 u x₀ +
      (-1 / 10 : ℝ) * ε ^ 4 * iteratedDeriv 3 u x₀ +
      (1 / 15 : ℝ) * ε ^ 6 * iteratedDeriv 1 u x₀ +
      (-7 / 1200 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 5 u x₀ +
      (1 / 20 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 3 u x₀ +
      (1 / 225 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 5 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symFirstDerivPolyTau ![1] ![1]
      (fun i ↦ polyD1Ord4 (Fin.castAdd 1 i)) (fun k ↦ polyD1Ord4 (Fin.natAdd 1 k))
      denomD1Ord4 2 u x₀ ε h -
      (h ^ 4 / 120) * (-60 * ε ^ 4 * deriv u x₀ - 20 * ε ^ 2 * iteratedDeriv 3 u x₀ -
        iteratedDeriv 5 u x₀)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 6 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [symFirstDerivPolyTau, rem, polyD1Ord4, denomD1Ord4]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, iteratedDeriv_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the Order-4 compact-FD LTE printed in Table 1 right column** (line 295):
at the limiting weights $(\varepsilon = 0)$ on $u(x) = x^5 / 120$ at $x_0 = 0, h = 1$,
`symFirstDerivLTE = -1/120`, whereas the right column prints $+1/30$. -/
theorem paper_table1_ord4_rhs_lte_discrepancy :
    symFirstDerivLTE ![1] ![1] ![(-3 / 4 : ℝ)] ![(-1 / 4 : ℝ)]
      (fun x ↦ x ^ 5 / 120) 0 1 = -1 / 120 ∧
    ((-1 / 120 : ℝ) ≠ 1 / 30) := by
  have hd : ∀ x : ℝ, deriv (fun y : ℝ ↦ y ^ 5 / 120) x = x ^ 4 / 24 := by
    intro x
    have hfun : (fun y : ℝ ↦ y ^ 5 / 120) = fun y ↦ (1 / 120 : ℝ) * y ^ 5 := by ext y; ring
    rw [← iteratedDeriv_one, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
    ring
  refine ⟨?_, by norm_num⟩
  simp only [symFirstDerivLTE, symFirstDerivApprox, Fin.sum_univ_one, Matrix.cons_val_zero, hd]
  norm_num

/-! ### 5. Order 6 Formula: Full $5 \times 5$ Matrix (Eq. 6), Weights, and LTE -/

/-- The exact $5 \times 5$ collocation matrix printed in Equation (6)
(`\label{1D_RBF_HFD_Order6_Matrix}`, lines 156–162) for the Order-6 1D first-derivative scheme
in unknowns $(\alpha_{-2}, \alpha_{-1}, \alpha_0, \beta_{-1}, \gamma)$. -/
noncomputable def order6FullMatrix (ε h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let t := ε ^ 2 * h ^ 2
  Matrix.of
    ![![1 - Real.exp (-16 * t), Real.exp (-t) - Real.exp (-9 * t), Real.exp (-4 * t),
        -2 * h * ε ^ 2 * Real.exp (-t) - 6 * h * ε ^ 2 * Real.exp (-9 * t), 1],
      ![Real.exp (-t) - Real.exp (-9 * t), 1 - Real.exp (-4 * t), Real.exp (-t),
        -4 * h * ε ^ 2 * Real.exp (-4 * t), 1],
      ![0, 0, 1, 0, 1],
      ![-2 * h * ε ^ 2 * Real.exp (-t) - 6 * h * ε ^ 2 * Real.exp (-9 * t),
        -4 * h * ε ^ 2 * Real.exp (-4 * t), 2 * h * ε ^ 2 * Real.exp (-t),
        2 * ε ^ 2 + Real.exp (-4 * t) * (-16 * ε ^ 4 * h ^ 2 + 2 * ε ^ 2), 0],
      ![0, 0, 1, 0, 0]]

/-- The exact right-hand side vector of Equation (6) (`\label{1D_RBF_HFD_Order6_Matrix}`,
lines 167–173). -/
noncomputable def order6FullRhs (ε h : ℝ) : Fin 5 → ℝ :=
  let t := ε ^ 2 * h ^ 2
  ![-4 * h * ε ^ 2 * Real.exp (-4 * t),
    -2 * h * ε ^ 2 * Real.exp (-t),
    0,
    Real.exp (-t) * (-4 * ε ^ 4 * h ^ 2 + 2 * ε ^ 2),
    0]

/-- **Equivalence of Equation (6)'s $5 \times 5$ augmented system and the $3 \times 3$
dimensionless odd-symmetric system**: for $h \neq 0$, a vector
$(\alpha_{-2}, \alpha_{-1}, \alpha_0, \beta_{-1}, \gamma)$ solves `order6FullMatrix ε h *ᵥ v =
order6FullRhs ε h` if and only if $\alpha_0 = 0$, $\gamma = 0$, and
$(h \alpha_{-2}, h \alpha_{-1}, \beta_{-1})$ solves `mkD1Matrix ![2, 1] ![1]`. -/
theorem order6FullSystem_iff_reduced {ε h : ℝ} (hh : h ≠ 0)
    (αm2 αm1 α0 βm1 γ : ℝ) :
    order6FullMatrix ε h *ᵥ ![αm2, αm1, α0, βm1, γ] = order6FullRhs ε h ↔
      α0 = 0 ∧ γ = 0 ∧
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2) *ᵥ ![h * αm2, h * αm1, βm1] =
        evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) := by
  have he4a : Real.exp (-(4 * (ε ^ 2 * h ^ 2))) = Real.exp (-4 * (ε ^ 2 * h ^ 2)) := by ring_nf
  have he9a : Real.exp (-(9 * (ε ^ 2 * h ^ 2))) = Real.exp (-9 * (ε ^ 2 * h ^ 2)) := by ring_nf
  have he16a : Real.exp (-(16 * (ε ^ 2 * h ^ 2))) = Real.exp (-16 * (ε ^ 2 * h ^ 2)) := by ring_nf
  constructor
  · intro hsys
    have hr4 := congrFun hsys 4
    have hr2 := congrFun hsys 2
    dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      at hr4 hr2
    rw [Fin.sum_univ_five] at hr4 hr2
    norm_num at hr4 hr2
    have hα0 : α0 = 0 := hr4
    have hγ : γ = 0 := by linarith
    refine ⟨hα0, hγ, ?_⟩
    have hr0 := congrFun hsys 0
    have hr1 := congrFun hsys 1
    have hr3 := congrFun hsys 3
    dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      at hr0 hr1 hr3
    rw [Fin.sum_univ_five] at hr0 hr1 hr3
    norm_num [hα0, hγ] at hr0 hr1 hr3
    simp only [he4a, he9a, he16a] at hr0 hr1 hr3
    ext i
    fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 0) (Fin.castAdd 1 0) * (h * αm2) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 0) (Fin.castAdd 1 1) * (h * αm1) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 0) (Fin.natAdd 2 0) * βm1 =
        evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.castAdd 1 0)
      simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_castAdd_castAdd,
        mkD1Matrix_castAdd_natAdd, mkD1Rhs_castAdd, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      dsimp only [phi1DExp, d1Phi1DExp]
      simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
        ExpTerm.eval_def]
      norm_num
      simp only [he4a, he9a, he16a]
      linear_combination h * hr0
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 1) (Fin.castAdd 1 0) * (h * αm2) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 1) (Fin.castAdd 1 1) * (h * αm1) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.castAdd 1 1) (Fin.natAdd 2 0) * βm1 =
        evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.castAdd 1 1)
      simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_castAdd_castAdd,
        mkD1Matrix_castAdd_natAdd, mkD1Rhs_castAdd, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      dsimp only [phi1DExp, d1Phi1DExp]
      simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
        ExpTerm.eval_def]
      norm_num
      simp only [he4a, he9a]
      linear_combination h * hr1
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.natAdd 2 0) (Fin.castAdd 1 0) * (h * αm2) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.natAdd 2 0) (Fin.castAdd 1 1) * (h * αm1) +
        evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
          (Fin.natAdd 2 0) (Fin.natAdd 2 0) * βm1 =
        evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.natAdd 2 0)
      simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_natAdd_castAdd,
        mkD1Matrix_natAdd_natAdd, mkD1Rhs_natAdd, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      dsimp only [d1yPhi1DExp, d1xyPhi1DExp]
      simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
        ExpTerm.eval_def]
      norm_num
      simp only [he4a, he9a]
      linear_combination h ^ 2 * hr3
  · rintro ⟨rfl, rfl, hred⟩
    have h0 := congrFun hred 0
    have h1 := congrFun hred 1
    have h2 := congrFun hred 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 0) (Fin.castAdd 1 0) * (h * αm2) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 0) (Fin.castAdd 1 1) * (h * αm1) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 0) (Fin.natAdd 2 0) * βm1 =
      evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.castAdd 1 0) at h0
    change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 1) (Fin.castAdd 1 0) * (h * αm2) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 1) (Fin.castAdd 1 1) * (h * αm1) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.castAdd 1 1) (Fin.natAdd 2 0) * βm1 =
      evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.castAdd 1 1) at h1
    change evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.natAdd 2 0) (Fin.castAdd 1 0) * (h * αm2) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.natAdd 2 0) (Fin.castAdd 1 1) * (h * αm1) +
      evalMatrix (mkD1Matrix ![2, 1] ![1]) (ε ^ 2 * h ^ 2)
        (Fin.natAdd 2 0) (Fin.natAdd 2 0) * βm1 =
      evalVec (mkD1Rhs ![2, 1] ![1]) (ε ^ 2 * h ^ 2) (Fin.natAdd 2 0) at h2
    simp only [evalMatrix_apply, evalVec_apply, mkD1Matrix_castAdd_castAdd,
      mkD1Matrix_castAdd_natAdd, mkD1Matrix_natAdd_castAdd, mkD1Matrix_natAdd_natAdd,
      mkD1Rhs_castAdd, mkD1Rhs_natAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1 h2
    dsimp only [phi1DExp, d1Phi1DExp, d1yPhi1DExp, d1xyPhi1DExp] at h0 h1 h2
    simp only [ExpPoly.eval_sub, ExpPoly.eval_append, ExpPoly.eval_cons, ExpPoly.eval_nil,
      ExpTerm.eval_def] at h0 h1 h2
    norm_num at h0 h1 h2
    simp only [he4a, he9a, he16a] at h0 h1 h2
    ext r
    fin_cases r
    · dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_five]
      norm_num
      simp only [he4a, he9a, he16a]
      apply mul_left_cancel₀ hh
      linear_combination h0
    · dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_five]
      norm_num
      simp only [he4a, he9a]
      apply mul_left_cancel₀ hh
      linear_combination h1
    · dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_five]
      norm_num
    · dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_five]
      norm_num
      simp only [he4a, he9a]
      apply mul_left_cancel₀ (pow_ne_zero 2 hh)
      linear_combination h2
    · dsimp only [order6FullMatrix, order6FullRhs, Matrix.of_apply, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_five]
      norm_num

private def qD1Ord6 : Matrix (Fin 3) (Fin 3) IntPoly :=
  Matrix.of ![
    ![
      [5880, 47040, 172704, 378112, 531960, 470976],
      [5880, -5880, -97188, -239540, -268707, -111225],
      [17640, 88200, 195300, 241500, 166095, 42975]
    ],
    ![
      [5880, -5880, -97188, -239540, -268707, -111225],
      [5880, -58800, 204456, 112, 369672, 602736],
      [17640, -70560, -42840, -87360, -82440, 31392]
    ],
    ![
      [5880, 29400, 65100, 80500, 55365, 14325],
      [5880, -23520, -14280, -29120, -27480, 10464],
      [17640, 35280, 63000, 78960, 62712, 32688]
    ]
  ]

private def dD1Ord6 : Fin 3 → ℕ := ![5, 5, 5]
private def scD1Ord6 : Fin 3 → ℤ :=
  ![121927680, 121927680, 40642560]

/-- Exact integer numerator polynomials (over `denomD1Ord6 = 756`) of the
Order-6 1D first-derivative Gaussian RBF-HFD weights up to `t ^ 3`. -/
def polyD1Ord6 : Fin 3 → IntPoly :=
  ![
    [-21, -84, -120, -32],
    [-588, -84, 258, -86],
    [-252, -252, 18, 102]
  ]

/-- Common positive integer denominator `756` for `polyD1Ord6`. -/
def denomD1Ord6 : ℤ := 756

/-- Exact dimensionless Order-6 1D first-derivative Gaussian RBF-HFD weight vector
`(h * α_{-2}, h * α_{-1}, β_{-1})` as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD1Ord6 (t : ℝ) : Fin 3 → ℝ :=
  collocationSol (mkD1Matrix ![2, 1] ![1]) (mkD1Rhs ![2, 1] ![1]) polyD1Ord6 denomD1Ord6 t

private theorem preD1Ord6_ok :
    checkPrecondFast (mkD1Matrix ![2, 1] ![1]) qD1Ord6 dD1Ord6 scD1Ord6 = true := by decide

private theorem resD1Ord6_ok :
    checkResidualFast (mkD1Matrix ![2, 1] ![1]) (mkD1Rhs ![2, 1] ![1]) qD1Ord6 dD1Ord6
      polyD1Ord6 denomD1Ord6 4 = true := by decide

/-- `weightsD1Ord6` uniquely solves the Order-6 Gaussian collocation system near $t = 0$. -/
theorem weightsD1Ord6_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD1Matrix ![2, 1] ![1]) t *ᵥ weightsD1Ord6 t =
        evalVec (mkD1Rhs ![2, 1] ![1]) t ∧
      ∀ v : Fin 3 → ℝ, evalMatrix (mkD1Matrix ![2, 1] ![1]) t *ᵥ v =
        evalVec (mkD1Rhs ![2, 1] ![1]) t → v = weightsD1Ord6 t :=
  eventually_collocationSol_spec _ _ _ preD1Ord6_ok

/-- **Order-6 weight Taylor expansions** (Table 1, row 2):
* $h \alpha_{-2} = -\frac{1}{36} - \frac{t}{9} - \frac{10 t^2}{63} - \frac{8 t^3}{189} + O(t^4)$,
* $h \alpha_{-1} = -\frac{7}{9} - \frac{t}{9} + \frac{43 t^2}{126} - \frac{43 t^3}{378} + O(t^4)$,
* $\beta_{-1} = -\frac{1}{3} - \frac{t}{3} + \frac{t^2}{42} + \frac{17 t^3}{126} + O(t^4)$. -/
theorem weightsD1Ord6_isBigO (i : Fin 3) :
    (fun t : ℝ ↦ weightsD1Ord6 t i - IntPoly.eval (polyD1Ord6 i) t / (denomD1Ord6 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preD1Ord6_ok resD1Ord6_ok (by decide) i

/-- **Order-6 flat-limit convergence** ($\varepsilon \to 0$):
$(h \alpha_{-2}, h \alpha_{-1}, \beta_{-1}) \to (-1/36, -7/9, -1/3)$, matching Collatz Table 3. -/
theorem weightsD1Ord6_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD1Ord6 t 0) (𝓝 0) (𝓝 (-1 / 36 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord6 t 1) (𝓝 0) (𝓝 (-7 / 9 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord6 t 2) (𝓝 0) (𝓝 (-1 / 3 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD1Ord6_ok resD1Ord6_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD1Ord6_ok resD1Ord6_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preD1Ord6_ok resD1Ord6_ok (by decide) 2).tendsto
  have hv0 : collocationSol (mkD1Matrix ![2, 1] ![1]) (mkD1Rhs ![2, 1] ![1])
      polyD1Ord6 denomD1Ord6 0 0 = -1 / 36 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord6, denomD1Ord6]
  have hv1 : collocationSol (mkD1Matrix ![2, 1] ![1]) (mkD1Rhs ![2, 1] ![1])
      polyD1Ord6 denomD1Ord6 0 1 = -7 / 9 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord6, denomD1Ord6]
  have hv2 : collocationSol (mkD1Matrix ![2, 1] ![1]) (mkD1Rhs ![2, 1] ![1])
      polyD1Ord6 denomD1Ord6 0 2 = -1 / 3 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord6, denomD1Ord6]
  rw [hv0] at h0
  rw [hv1] at h1
  rw [hv2] at h2
  exact ⟨h0, h1, h2⟩

/-- **Order-6 Local Truncation Error** (Table 1, row 2):
$$\tau_0 = \frac{h^6}{1260}\bigl(840 \varepsilon^6 u'(x_0) + 420 \varepsilon^4 u^{(3)}(x_0) +
  42 \varepsilon^2 u^{(5)}(x_0) + u^{(7)}(x_0)\bigr) + O(h^8)$$
for every `ContDiff ℝ 9 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD1Ord6_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((9 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![2, 1] ![1]
        (fun i ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) u x₀ h -
      (h ^ 6 / 1260) * (840 * ε ^ 6 * deriv u x₀ + 420 * ε ^ 4 * iteratedDeriv 3 u x₀ +
        42 * ε ^ 2 * iteratedDeriv 5 u x₀ + iteratedDeriv 7 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  have h1 := symFirstDerivLTE_sub_polyTau_isBigO ![2, 1] ![1]
    (fun t i ↦ weightsD1Ord6 t (Fin.castAdd 1 i))
    (fun t k ↦ weightsD1Ord6 t (Fin.natAdd 2 k))
    (fun i ↦ polyD1Ord6 (Fin.castAdd 1 i))
    (fun k ↦ polyD1Ord6 (Fin.natAdd 2 k)) denomD1Ord6 3
    (fun i ↦ weightsD1Ord6_isBigO (Fin.castAdd 1 i))
    (fun k ↦ weightsD1Ord6_isBigO (Fin.natAdd 2 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (1 / 210 : ℝ) * ε ^ 2 * iteratedDeriv 7 u x₀ +
      (17 / 210 : ℝ) * ε ^ 4 * iteratedDeriv 5 u x₀ +
      (2 / 7 : ℝ) * ε ^ 6 * iteratedDeriv 3 u x₀ +
      (47 / 5880 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 7 u x₀ +
      (1 / 28 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 5 u x₀ +
      (17 / 6615 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 7 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symFirstDerivPolyTau ![2, 1] ![1]
      (fun i ↦ polyD1Ord6 (Fin.castAdd 1 i)) (fun k ↦ polyD1Ord6 (Fin.natAdd 2 k))
      denomD1Ord6 3 u x₀ ε h -
      (h ^ 6 / 1260) * (840 * ε ^ 6 * deriv u x₀ + 420 * ε ^ 4 * iteratedDeriv 3 u x₀ +
        42 * ε ^ 2 * iteratedDeriv 5 u x₀ + iteratedDeriv 7 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 8) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [symFirstDerivPolyTau, rem, polyD1Ord6, denomD1Ord6]
    rw [Fin.sum_univ_two, Fin.sum_univ_one, iteratedDeriv_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the Order-6 compact-FD LTE printed in Table 1 right column** (line 311):
at the limiting weights $(\varepsilon = 0)$ on $u(x) = x^7 / 5040$ at $x_0 = 0, h = 1$,
`symFirstDerivLTE = +1/1260`, whereas the right column prints $-1/420$. -/
theorem paper_table1_ord6_rhs_lte_discrepancy :
    symFirstDerivLTE ![2, 1] ![1] ![(-1 / 36 : ℝ), (-7 / 9 : ℝ)] ![(-1 / 3 : ℝ)]
      (fun x ↦ x ^ 7 / 5040) 0 1 = 1 / 1260 ∧
    ((1 / 1260 : ℝ) ≠ -1 / 420) := by
  have hd : ∀ x : ℝ, deriv (fun y : ℝ ↦ y ^ 7 / 5040) x = x ^ 6 / 720 := by
    intro x
    have hfun : (fun y : ℝ ↦ y ^ 7 / 5040) = fun y ↦ (1 / 5040 : ℝ) * y ^ 7 := by ext y; ring
    rw [← iteratedDeriv_one, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
    ring
  refine ⟨?_, by norm_num⟩
  simp only [symFirstDerivLTE, symFirstDerivApprox, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hd]
  norm_num

end Papers.arxiv_2412_10036
