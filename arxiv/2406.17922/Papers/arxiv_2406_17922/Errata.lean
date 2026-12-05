/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Defs
public import Papers.arxiv_2406_17922.Square

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Statement Discrepancies and Grassmann-Odd Counterexamples (`arXiv:2406.17922v1`)

Machine-checked counterexamples and sharp repaired identities for the two statement discrepancies
in Section 5 (*Square*) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922v1`,
`L-infinity_action.tex`), evaluated both under the paper's
Grassmann-odd BV ghost coordinates $c^a \in L[1]$ (`v_c = c^0 V + c^1 W` in
`DifferentialGraded.BVAlgebra ℝ (Fin 0) (Fin 2)` and via the antisymmetrized `2`-ary homotopy
transfer bracket `Square.transferredBrackets 1 ![V, W]`) and for a single planar vector field:

1. **Quadratic edge-to-vertex pairing `⟨α^i, L_{v_c} h L_{v_c} β_j⟩`**
   (`L-infinity_action.tex:613–621`): expanding `⟨α^i, L_{v_c} I(ν_c^x dy - ν_c^y dx)⟩` swaps
   vector-field components, signs, and integration limits and drops the Grassmann-odd diagonal
   piece. For `V = ∂_x` and `W = y ∂_x` at vertex `α^2 = (1, 1)` and edge `β_0 = (1 - y) dx`,
   `square_quadBeta_grassmann_counterexample` proves that the true `2`-ary transferred bracket
   pairing vanishes (`0`), whereas the antisymmetrized printed expression evaluates to `-1 / 2`
   (giving a nonzero discrepancy `(1 / 2) • (c^0 * c^1) ≠ 0` in `BVAlgebra ℝ (Fin 0) (Fin 2)`).
2. **Intermediate `1`-form `ξ := L_{v_c} h L_{v_c} γ`** (`L-infinity_action.tex:624–631`): inside
   `½ (⋯)`, the middle term `div(v_c)(ν_c^x dy - ν_c^y dx)` omits the factor `2` required by
   `d(I(e)) = e`, and writes `div(v_c)` and `∫ div(v_c)` to the left of `v_c`. For `V = ∂_x` and
   `W = x^2 ∂_x` along edge `β^1 = [(1, 0), (1, 1)]`, `square_xiForm_grassmann_counterexample`
   proves that the true antisymmetrized `2`-ary bracket component is `1 / 2`, whereas the
   operator-ordered printed formula gives `-1 / 2` and the literal left-to-right Grassmann
   factor-order printed formula gives `-3 / 2`, yielding three pairwise distinct elements in
   `BVAlgebra ℝ (Fin 0) (Fin 2)`.

## Main declarations

* Grassmann-odd BV evaluation: `Papers.arxiv_2406_17922.Errata.bvQuadEval`,
  `bvQuadEval_eq_sub_smul`, `bvOddField_mul_smul_ne_zero`, `bvOddField_mul_smul_ne_of_ne`.
* Quadratic `β_j` pairing (`L613–621`): `printedSquareMiddleTwo`, `printedSquareQuadBetaTwo`,
  `printedSquareQuadBeta`, `square_quadBeta_grassmann_counterexample`,
  `square_quadBeta_singleField_counterexample`, `square_quadBeta_two_repaired`,
  `square_quadBeta_antisymm_repaired`, `square_quadBeta_singleField_repaired`.
* Intermediate `1`-form `ξ` (`L624–631`): `printedXiFormTwo`, `printedXiFormLiteralTwo`,
  `printedXiForm`, `square_xiFormTwo_diff`, `square_xiForm_diff`,
  `square_xiForm_grassmann_counterexample`, `square_xiForm_singleField_counterexample`,
  `square_xiFormTwo_repaired`, `square_xiForm_repaired`.

## Source correspondence

* `L-infinity_action.tex` (`arXiv:2406.17922v1`):
  Section 5 (*Square*), lines 613–621 and lines 624–631.

## Formalization Notes

* Formalizes the two Section 5 statement discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17922.Errata

open DifferentialGraded MeasureTheory

/-! ### 0. Grassmann-odd BV quadratic evaluation (`v_c = c⁰ V + c¹ W`) -/

section GrassmannBVEval

/-- Grassmann-odd quadratic evaluation `∑_{a,b : Fin 2} B(v_a, v_b) • (c^a * c^b)` in
`BVAlgebra ℝ (Fin 0) (Fin 2)` for a two-generator odd vector field `v_c = c⁰ V + c¹ W` with odd
ghost coordinates `c^a = bvOddField a`. -/
def bvQuadEval (B : Square.SquareVectorField → Square.SquareVectorField → ℝ)
    (V W : Square.SquareVectorField) : BVAlgebra ℝ (Fin 0) (Fin 2) :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    B (![V, W] a) (![V, W] b) •
      (bvOddField (R := ℝ) (ι₀ := Fin 0) a * bvOddField (R := ℝ) (ι₀ := Fin 0) b)

/-- Definitional formula for `bvQuadEval`. -/
theorem bvQuadEval_def (B : Square.SquareVectorField → Square.SquareVectorField → ℝ)
    (V W : Square.SquareVectorField) :
    bvQuadEval B V W =
      ∑ a : Fin 2, ∑ b : Fin 2,
        B (![V, W] a) (![V, W] b) •
          (bvOddField (R := ℝ) (ι₀ := Fin 0) a * bvOddField (R := ℝ) (ι₀ := Fin 0) b) := by rfl

/-- Because `(c⁰)² = (c¹)² = 0` and `c¹ c⁰ = -c⁰ c¹` in `BVAlgebra ℝ (Fin 0) (Fin 2)`, expanding
any bilinear expression along `v_c = c⁰ V + c¹ W` isolates `(B V W - B W V) • (c⁰ * c¹)`. -/
theorem bvQuadEval_eq_sub_smul (B : Square.SquareVectorField → Square.SquareVectorField → ℝ)
    (V W : Square.SquareVectorField) :
    bvQuadEval B V W =
      (B V W - B W V) •
        (bvOddField (R := ℝ) (ι₀ := Fin 0) 0 * bvOddField (R := ℝ) (ι₀ := Fin 0) 1) := by
  let c0 : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 0
  let c1 : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 1
  have hc00 : c0 * c0 = 0 := by rw [← sq]; exact bvOddField_sq 0
  have hc11 : c1 * c1 = 0 := by rw [← sq]; exact bvOddField_sq 1
  have hc10 : c1 * c0 = -(c0 * c1) :=
    Superalgebra.odd_mul_odd_comm (bvOddField_mem_one 1) (bvOddField_mem_one 0)
  rw [bvQuadEval_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change B V V • (c0 * c0) + B V W • (c0 * c1) + (B W V • (c1 * c0) + B W W • (c1 * c1)) =
    (B V W - B W V) • (c0 * c1)
  rw [hc00, hc11, hc10, smul_zero, smul_zero, zero_add, add_zero, smul_neg, sub_smul]
  rfl

private lemma bvDerivFieldOdd_one_zero_mul :
    bvDerivFieldOdd (R := ℝ) (ι₀ := Fin 0) (1 : Fin 2)
      (bvDerivFieldOdd (R := ℝ) (ι₀ := Fin 0) (0 : Fin 2)
        (bvOddField (R := ℝ) (ι₀ := Fin 0) 0 * bvOddField (R := ℝ) (ι₀ := Fin 0) 1)) = 1 := by
  have hleib := (isSuperderivation_bvDerivFieldOdd (R := ℝ) (ι₀ := Fin 0) (0 : Fin 2)).leibniz
    (bvOddField_mem_one (0 : Fin 2)) (bvOddField (R := ℝ) (ι₀ := Fin 0) 1)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [hleib, bvDerivFieldOdd_oddField_self, bvDerivFieldOdd_oddField_of_ne h10,
    one_mul, mul_zero, smul_zero, add_zero, bvDerivFieldOdd_oddField_self]

/-- Nonvanishing of `r • (c⁰ * c¹)` in `BVAlgebra ℝ (Fin 0) (Fin 2)` for every nonzero `r : ℝ`,
witnessed via the odd Darboux superderivations `bvDerivFieldOdd 0` and `bvDerivFieldOdd 1`. -/
theorem bvOddField_mul_smul_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (r • (bvOddField (R := ℝ) (ι₀ := Fin 0) 0 * bvOddField (R := ℝ) (ι₀ := Fin 0) 1) :
      BVAlgebra ℝ (Fin 0) (Fin 2)) ≠ 0 := by
  intro h0
  have h1 := congrArg (bvDerivFieldOdd (R := ℝ) (ι₀ := Fin 0) (1 : Fin 2))
    (congrArg (bvDerivFieldOdd (R := ℝ) (ι₀ := Fin 0) (0 : Fin 2)) h0)
  rw [map_smul, map_smul, bvDerivFieldOdd_one_zero_mul, map_zero, map_zero] at h1
  have h2 := congrArg (Superalgebra.semiFreeEval (0 : Fin 0 ⊕ Fin 2 → ℝ)) h1
  rw [AlgHom.map_smul_of_tower, map_one, map_zero, smul_eq_mul, mul_one] at h2
  exact hr h2

/-- Distinct real scalars produce distinct Grassmann-odd products `r • (c⁰ * c¹)` in
`BVAlgebra ℝ (Fin 0) (Fin 2)`. -/
theorem bvOddField_mul_smul_ne_of_ne {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) :
    (r₁ • (bvOddField (R := ℝ) (ι₀ := Fin 0) 0 * bvOddField (R := ℝ) (ι₀ := Fin 0) 1) :
      BVAlgebra ℝ (Fin 0) (Fin 2)) ≠
    r₂ • (bvOddField (R := ℝ) (ι₀ := Fin 0) 0 * bvOddField (R := ℝ) (ι₀ := Fin 0) 1) := by
  intro heq
  refine bvOddField_mul_smul_ne_zero (sub_ne_zero.mpr hr) ?_
  rw [sub_smul, sub_eq_zero]
  exact heq

end GrassmannBVEval

/-! ### 1. Section 5 quadratic `β_j` pairing (`L-infinity_action.tex:613–621`) -/

section SquareQuadBetaDiscrepancy

/-- Polarized bilinear form of the printed `L_{v_c} I(ν_c^x dy - ν_c^y dx)` contribution in
`L-infinity_action.tex:618–619` (`arXiv:2406.17922v1`), with outer field `V` on the left and inner
field `W` on the right. -/
def printedSquareMiddleTwo (V W : Square.SquareVectorField) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Square.vecX V p * Square.vecX W (p.1, 0) -
      Square.vecX V p * ∫ t in (0 : ℝ)..p.2, fderiv ℝ (Square.vecY W) (p.1, t) (1, 0)) +
  (1 / 2 : ℝ) *
    (-Square.vecY V p * Square.vecY W (0, p.2) +
      Square.vecY V p * ∫ t in (0 : ℝ)..p.2, fderiv ℝ (Square.vecX W) (t, p.2) (1, 0))

@[simp]
theorem printedSquareMiddleTwo_def (V W : Square.SquareVectorField) (p : ℝ × ℝ) :
    printedSquareMiddleTwo V W p =
      (1 / 2 : ℝ) *
        (Square.vecX V p * Square.vecX W (p.1, 0) -
          Square.vecX V p * ∫ t in (0 : ℝ)..p.2, fderiv ℝ (Square.vecY W) (p.1, t) (1, 0)) +
      (1 / 2 : ℝ) *
        (-Square.vecY V p * Square.vecY W (0, p.2) +
          Square.vecY V p * ∫ t in (0 : ℝ)..p.2, fderiv ℝ (Square.vecX W) (t, p.2) (1, 0)) := by
  rfl

/-- Full polarized bilinear form of the printed right-hand side for
`⟨α^i, L_{v_c} h L_{v_c} β_j⟩` in `L-infinity_action.tex:617–620` (`arXiv:2406.17922v1`). -/
def printedSquareQuadBetaTwo (V W : Square.SquareVectorField) (i j : Fin 4) : ℝ :=
  Square.evalAlpha i (Square.lieDeriv0 V (Square.interior1 W (Square.betaForm j) -
    ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 W (Square.betaForm j)) •
      Square.alphaForm m)) +
  printedSquareMiddleTwo V W (Square.squareVertex i) -
  ∑ k : Fin 4, Square.evalBeta k (Square.interior2 W Square.gammaForm) *
    Square.evalAlpha i (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k)))

@[simp]
theorem printedSquareQuadBetaTwo_def (V W : Square.SquareVectorField) (i j : Fin 4) :
    printedSquareQuadBetaTwo V W i j =
      Square.evalAlpha i (Square.lieDeriv0 V (Square.interior1 W (Square.betaForm j) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 W (Square.betaForm j)) •
          Square.alphaForm m)) +
      printedSquareMiddleTwo V W (Square.squareVertex i) -
      ∑ k : Fin 4, Square.evalBeta k (Square.interior2 W Square.gammaForm) *
        Square.evalAlpha i (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k))) := by rfl

/-- Single-field specialization of `printedSquareQuadBetaTwo` (`L-infinity_action.tex:617–620`). -/
def printedSquareQuadBeta (V : Square.SquareVectorField) (i j : Fin 4) : ℝ :=
  printedSquareQuadBetaTwo V V i j

@[simp]
theorem printedSquareQuadBeta_def (V : Square.SquareVectorField) (i j : Fin 4) :
    printedSquareQuadBeta V i j = printedSquareQuadBetaTwo V V i j := by rfl

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t) (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by push_cast; ring))
    (continuous_id.intervalIntegrable 0 1)
  norm_num at h
  exact h

private lemma evalAlpha_lieDeriv0_homotopyI1_betaForm_at_x (U : Square.SquareVectorField)
    (i k : Fin 4) (hUy : Square.vecY U (Square.squareVertex i) = 0)
    (hUx : Square.vecX U (Square.squareVertex i) = 1) :
    Square.evalAlpha i (Square.lieDeriv0 U (Square.homotopyI1 (Square.betaForm k))) =
      match k with
      | 0 => 1 - (1 / 2 : ℝ) * (Square.squareVertex i).2
      | 1 => (1 / 2 : ℝ) * (Square.squareVertex i).2
      | 2 => -(1 / 2 : ℝ) * (Square.squareVertex i).2
      | 3 => (1 / 2 : ℝ) * (Square.squareVertex i).2 := by
  let p := Square.squareVertex i
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fstCLM p := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndCLM p := hasFDerivAt_snd
  rw [Square.evalAlpha_apply, Square.form0Val_lieDeriv0, hUy, zero_mul, add_zero, hUx, one_mul]
  fin_cases k
  · have hfn : Square.form0Val (Square.homotopyI1 (Square.betaForm 0)) =
        fun q : ℝ × ℝ ↦ q.1 - (1 / 2 : ℝ) * (q.1 * q.2) :=
      funext fun ⟨x, y⟩ ↦ Square.form0Val_homotopyI1_betaForm 0 x y
    have h := hfst.fun_sub ((hfst.fun_mul hsnd).const_mul (1 / 2 : ℝ))
    change fderiv ℝ (Square.form0Val (Square.homotopyI1 (Square.betaForm 0))) p (1, 0) =
      1 - (1 / 2 : ℝ) * p.2
    rw [hfn, h.fderiv]; simp [fstCLM, sndCLM]
  · have hfn : Square.form0Val (Square.homotopyI1 (Square.betaForm 1)) =
        fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (q.1 * q.2) :=
      funext fun ⟨x, y⟩ ↦ Square.form0Val_homotopyI1_betaForm 1 x y
    have h := (hfst.fun_mul hsnd).const_mul (1 / 2 : ℝ)
    change fderiv ℝ (Square.form0Val (Square.homotopyI1 (Square.betaForm 1))) p (1, 0) =
      (1 / 2 : ℝ) * p.2
    rw [hfn, h.fderiv]; simp [fstCLM, sndCLM]
  · have hfn : Square.form0Val (Square.homotopyI1 (Square.betaForm 2)) =
        fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * (q.1 * q.2) :=
      funext fun ⟨x, y⟩ ↦ Square.form0Val_homotopyI1_betaForm 2 x y
    have h := (hfst.fun_mul hsnd).const_mul (-(1 / 2 : ℝ))
    change fderiv ℝ (Square.form0Val (Square.homotopyI1 (Square.betaForm 2))) p (1, 0) =
      -(1 / 2 : ℝ) * p.2
    rw [hfn, h.fderiv]; simp [fstCLM, sndCLM]
  · have hfn : Square.form0Val (Square.homotopyI1 (Square.betaForm 3)) =
        fun q : ℝ × ℝ ↦ -q.2 + (1 / 2 : ℝ) * (q.1 * q.2) :=
      funext fun ⟨x, y⟩ ↦ Square.form0Val_homotopyI1_betaForm 3 x y
    have h := hsnd.fun_neg.fun_add ((hfst.fun_mul hsnd).const_mul (1 / 2 : ℝ))
    change fderiv ℝ (Square.form0Val (Square.homotopyI1 (Square.betaForm 3))) p (1, 0) =
      (1 / 2 : ℝ) * p.2
    rw [hfn, h.fderiv]; simp [fstCLM, sndCLM]

private lemma id_sub_proj_interior1_dx_beta0 (p : ℝ × ℝ) :
    Square.form0Val (Square.interior1 (Square.monomialVecX 0 0) (Square.betaForm 0) -
      ∑ m : Fin 4, Square.evalAlpha m
        (Square.interior1 (Square.monomialVecX 0 0) (Square.betaForm 0)) •
          Square.alphaForm m) p = 0 := by
  rw [Square.form0Val_sub, Square.form0Val_sum]
  simp_rw [Square.form0Val_smul, Square.evalAlpha_apply, Square.form0Val_interior1,
    Square.vecX_monomialVecX, Square.vecY_monomialVecX,
    Square.form1CoeffX_betaForm_zero, Square.form1CoeffY_betaForm_zero]
  rw [Fin.sum_univ_four]
  simp only [Square.squareVertex_zero, Square.squareVertex_one, Square.squareVertex_two,
    Square.squareVertex_three, Square.form0Val_alphaForm_zero, Square.form0Val_alphaForm_one,
    Square.form0Val_alphaForm_two, Square.form0Val_alphaForm_three, pow_zero, mul_one, zero_mul,
    add_zero]
  ring

private lemma id_sub_proj_interior1_ydx_beta0 (p : ℝ × ℝ) :
    Square.form0Val (Square.interior1 (Square.monomialVecX 0 1) (Square.betaForm 0) -
      ∑ m : Fin 4, Square.evalAlpha m
        (Square.interior1 (Square.monomialVecX 0 1) (Square.betaForm 0)) •
          Square.alphaForm m) p = p.2 * (1 - p.2) := by
  rw [Square.form0Val_sub, Square.form0Val_sum]
  simp_rw [Square.form0Val_smul, Square.evalAlpha_apply, Square.form0Val_interior1,
    Square.vecX_monomialVecX, Square.vecY_monomialVecX,
    Square.form1CoeffX_betaForm_zero, Square.form1CoeffY_betaForm_zero]
  rw [Fin.sum_univ_four]
  simp only [Square.squareVertex_zero, Square.squareVertex_one, Square.squareVertex_two,
    Square.squareVertex_three, Square.form0Val_alphaForm_zero, Square.form0Val_alphaForm_one,
    Square.form0Val_alphaForm_two, Square.form0Val_alphaForm_three, pow_zero, pow_one, one_mul,
    zero_mul, add_zero]
  ring

/-- Grassmann-odd counterexample to the printed quadratic `β_j` formula
(`L-infinity_action.tex:613–621`, `arXiv:2406.17922v1`): for `V = ∂_x = monomialVecX 0 0` and
`W = y ∂_x = monomialVecX 0 1` at vertex `α^2 = (1, 1)` and edge `β_0 = (1 - y) dx`:
1. The true antisymmetrized `L_{v_c} I(ι_{v_c} γ)` contribution vanishes (`0`), whereas
   `printedSquareMiddleTwo V W (1, 1) - printedSquareMiddleTwo W V (1, 1) = -1 / 2`.
2. On the `2`-ary homotopy-transferred cochain bracket,
   `(Square.transferredBrackets 1 ![V, W] (0, Pi.single 0 1, 0)).1 2 = 0`, so its difference from
   `printedSquareQuadBetaTwo V W 2 0 - printedSquareQuadBetaTwo W V 2 0` is `1 / 2 ≠ 0`.
3. In `BVAlgebra ℝ (Fin 0) (Fin 2)` with odd ghost coordinates `c⁰ = bvOddField 0` and
   `c¹ = bvOddField 1` (`v_c = c⁰ V + c¹ W`), `(1 / 2) • (c⁰ * c¹) ≠ 0` and the true Grassmann-odd
   quadratic pairing does not equal the printed Grassmann-odd quadratic pairing. -/
theorem square_quadBeta_grassmann_counterexample :
    let V := Square.monomialVecX 0 0
    let W := Square.monomialVecX 0 1
    let c₀ : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 0
    let c₁ : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 1
    (Square.form0Val (Square.lieDeriv0 V (Square.homotopyI1 (Square.interior2 W Square.gammaForm)))
        (Square.squareVertex 2) -
      Square.form0Val (Square.lieDeriv0 W (Square.homotopyI1 (Square.interior2 V Square.gammaForm)))
        (Square.squareVertex 2) = 0 ∧
      printedSquareMiddleTwo V W (Square.squareVertex 2) -
        printedSquareMiddleTwo W V (Square.squareVertex 2) = -(1 / 2 : ℝ)) ∧
    ((Square.transferredBrackets 1 ![V, W] (0, Pi.single 0 1, 0)).1 2 -
        (printedSquareQuadBetaTwo V W 2 0 - printedSquareQuadBetaTwo W V 2 0) = 1 / 2 ∧
      (Square.transferredBrackets 1 ![V, W] (0, Pi.single 0 1, 0)).1 2 ≠
        printedSquareQuadBetaTwo V W 2 0 - printedSquareQuadBetaTwo W V 2 0) ∧
    (((1 / 2 : ℝ) • (c₀ * c₁) : BVAlgebra ℝ (Fin 0) (Fin 2)) ≠ 0 ∧
      bvQuadEval (fun U₁ U₂ ↦ Square.evalAlpha 2
          (Square.lieDeriv0 U₁ (Square.squareHomotopy1 (Square.lieDeriv1 U₂ (Square.betaForm 0)))))
        V W ≠
      bvQuadEval (fun U₁ U₂ ↦ printedSquareQuadBetaTwo U₁ U₂ 2 0) V W) := by
  intro V W c₀ c₁
  have hVx : Square.vecX V = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp [V]
  have hVy : Square.vecY V = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [V]
  have hWx : Square.vecX W = fun q : ℝ × ℝ ↦ q.2 := funext fun _ ↦ by simp [W]
  have hWy : Square.vecY W = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [W]
  have hfderivWx_x : ∀ x t : ℝ, fderiv ℝ (Square.vecX W) (x, t) (1, 0) = 0 := fun x t ↦ by
    rw [hWx, (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, t))).fderiv]
    rfl
  have hmid_true_VW : Square.form0Val
      (Square.lieDeriv0 V (Square.homotopyI1 (Square.interior2 W Square.gammaForm)))
      (Square.squareVertex 2) = 0 := by
    rw [Square.squareVertex_two, Square.lieDeriv0_homotopyI1_interior2_gammaForm_two]
    simp [hVx, hVy, hWy, hfderivWx_x]
  have hmid_true_WV : Square.form0Val
      (Square.lieDeriv0 W (Square.homotopyI1 (Square.interior2 V Square.gammaForm)))
      (Square.squareVertex 2) = 0 := by
    rw [Square.squareVertex_two, Square.lieDeriv0_homotopyI1_interior2_gammaForm_two]
    simp [hVx, hVy, hWx, hWy]
  have hmid_pr_VW : printedSquareMiddleTwo V W (Square.squareVertex 2) = 0 := by
    rw [printedSquareMiddleTwo_def, Square.squareVertex_two]
    simp [hVx, hVy, hWx, hWy]
  have hmid_pr_WV : printedSquareMiddleTwo W V (Square.squareVertex 2) = 1 / 2 := by
    rw [printedSquareMiddleTwo_def, Square.squareVertex_two]
    simp [hVx, hVy, hWx, hWy]
  have hterm1_VW : Square.evalAlpha 2 (Square.lieDeriv0 V
      (Square.interior1 W (Square.betaForm 0) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 W (Square.betaForm 0)) •
          Square.alphaForm m)) = 0 := by
    let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) sndCLM (Square.squareVertex 2) := hasFDerivAt_snd
    have hfd := (hsnd.fun_mul
      ((hasFDerivAt_const (1 : ℝ) (Square.squareVertex 2)).fun_sub hsnd)).fderiv
    rw [Square.evalAlpha_apply, Square.form0Val_lieDeriv0,
      show Square.form0Val _ = fun q : ℝ × ℝ ↦ q.2 * (1 - q.2) from
        funext id_sub_proj_interior1_ydx_beta0]
    change Square.vecX V (Square.squareVertex 2) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ q.2 * (1 - q.2)) (Square.squareVertex 2) (1, 0) +
      Square.vecY V (Square.squareVertex 2) * _ = 0
    rw [hfd, hVy]
    simp [sndCLM]
  have hterm1_WV : Square.evalAlpha 2 (Square.lieDeriv0 W
      (Square.interior1 V (Square.betaForm 0) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 V (Square.betaForm 0)) •
          Square.alphaForm m)) = 0 := by
    rw [Square.evalAlpha_apply, Square.form0Val_lieDeriv0,
      show Square.form0Val _ = fun _ : ℝ × ℝ ↦ (0 : ℝ) from
        funext id_sub_proj_interior1_dx_beta0]
    simp
  have hterm3_VW : (∑ k : Fin 4, Square.evalBeta k (Square.interior2 W Square.gammaForm) *
      Square.evalAlpha 2 (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k)))) = 0 := by
    have hb0 : Square.evalBeta 0 (Square.interior2 W Square.gammaForm) = 0 := by
      rw [Square.evalBeta_zero]; simp [hWy]
    have hb1 : Square.evalBeta 1 (Square.interior2 W Square.gammaForm) = 1 / 2 := by
      rw [Square.evalBeta_one]; simp [hWx, integral_id_zero_one]
    have hb2 : Square.evalBeta 2 (Square.interior2 W Square.gammaForm) = 0 := by
      rw [Square.evalBeta_two]; simp [hWy]
    have hb3 : Square.evalBeta 3 (Square.interior2 W Square.gammaForm) = -(1 / 2 : ℝ) := by
      rw [Square.evalBeta_three]; simp [hWx, integral_id_zero_one]
    have hv := fun k ↦ evalAlpha_lieDeriv0_homotopyI1_betaForm_at_x V 2 k (by simp [hVy])
      (by simp [hVx])
    rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3, hv 1, hv 3, Square.squareVertex_two]
    norm_num
  have hterm3_WV : (∑ k : Fin 4, Square.evalBeta k (Square.interior2 V Square.gammaForm) *
      Square.evalAlpha 2 (Square.lieDeriv0 W (Square.homotopyI1 (Square.betaForm k)))) = 0 := by
    have hb0 : Square.evalBeta 0 (Square.interior2 V Square.gammaForm) = 0 := by
      rw [Square.evalBeta_zero]; simp [hVy]
    have hb1 : Square.evalBeta 1 (Square.interior2 V Square.gammaForm) = 1 := by
      rw [Square.evalBeta_one]; simp [hVx]
    have hb2 : Square.evalBeta 2 (Square.interior2 V Square.gammaForm) = 0 := by
      rw [Square.evalBeta_two]; simp [hVy]
    have hb3 : Square.evalBeta 3 (Square.interior2 V Square.gammaForm) = -1 := by
      rw [Square.evalBeta_three]; simp [hVx]
    have hw := fun k ↦ evalAlpha_lieDeriv0_homotopyI1_betaForm_at_x W 2 k (by simp [hWy])
      (by simp [hWx])
    rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3, hw 1, hw 3, Square.squareVertex_two]
    norm_num
  have htrue_VW : Square.evalAlpha 2
      (Square.lieDeriv0 V (Square.squareHomotopy1 (Square.lieDeriv1 W (Square.betaForm 0)))) =
      0 := by
    rw [Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two, hterm1_VW, hterm3_VW,
      Square.squareVertex_two]
    simp [hVx, hVy, hWy, hfderivWx_x]
  have htrue_WV : Square.evalAlpha 2
      (Square.lieDeriv0 W (Square.squareHomotopy1 (Square.lieDeriv1 V (Square.betaForm 0)))) =
      0 := by
    rw [Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two, hterm1_WV, hterm3_WV,
      Square.squareVertex_two]
    simp [hVx, hVy, hWx, hWy]
  have hpr_VW : printedSquareQuadBetaTwo V W 2 0 = 0 := by
    rw [printedSquareQuadBetaTwo_def, hterm1_VW, hmid_pr_VW, hterm3_VW]; ring
  have hpr_WV : printedSquareQuadBetaTwo W V 2 0 = 1 / 2 := by
    rw [printedSquareQuadBetaTwo_def, hterm1_WV, hmid_pr_WV, hterm3_WV]; ring
  have hsingle :
      (Pi.single (0 : Fin 4) (1 : ℝ)) = fun k : Fin 4 ↦ if k = 0 then (1 : ℝ) else 0 := by
    ext k; by_cases hk : k = 0 <;> simp [hk]
  have hbr : (Square.transferredBrackets 1 ![V, W] (0, Pi.single 0 1, 0)).1 2 = 0 := by
    rw [hsingle, Square.transferredBrackets_one_betaForm, htrue_VW, htrue_WV, sub_self]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact bvOddField_mul_smul_ne_zero (by norm_num)
  · rw [bvQuadEval_eq_sub_smul, bvQuadEval_eq_sub_smul, htrue_VW, htrue_WV, hpr_VW, hpr_WV]
    exact bvOddField_mul_smul_ne_of_ne (by norm_num)

/-- Single-field counterexample to `printedSquareQuadBeta` (`L-infinity_action.tex:613–621`):
for the translation vector field `V = ∂_x = monomialVecX 0 0` at `(i, j) = (1, 0)` (vertex
`α^1 = (1, 0)`), `⟨α^1, L_{∂_x} h L_{∂_x} β_0⟩ = 0` while `printedSquareQuadBeta V 1 0 = 1 / 2`. -/
theorem square_quadBeta_singleField_counterexample :
    let V := Square.monomialVecX 0 0
    Square.evalAlpha 1 (Square.lieDeriv0 V (Square.squareHomotopy1
        (Square.lieDeriv1 V (Square.betaForm 0)))) = 0 ∧
      printedSquareQuadBeta V 1 0 = 1 / 2 ∧
      Square.evalAlpha 1 (Square.lieDeriv0 V (Square.squareHomotopy1
        (Square.lieDeriv1 V (Square.betaForm 0)))) ≠ printedSquareQuadBeta V 1 0 := by
  intro V
  have hVx : Square.vecX V = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp [V]
  have hVy : Square.vecY V = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [V]
  have hterm1_zero : Square.evalAlpha 1 (Square.lieDeriv0 V
      (Square.interior1 V (Square.betaForm 0) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 V (Square.betaForm 0)) •
          Square.alphaForm m)) = 0 := by
    rw [Square.evalAlpha_apply, Square.form0Val_lieDeriv0,
      show Square.form0Val _ = fun _ : ℝ × ℝ ↦ (0 : ℝ) from
        funext id_sub_proj_interior1_dx_beta0]
    simp
  have hterm3_zero : (∑ k : Fin 4, Square.evalBeta k (Square.interior2 V Square.gammaForm) *
      Square.evalAlpha 1 (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k)))) = 0 := by
    have hb0 : Square.evalBeta 0 (Square.interior2 V Square.gammaForm) = 0 := by
      rw [Square.evalBeta_zero]; simp [hVy]
    have hb2 : Square.evalBeta 2 (Square.interior2 V Square.gammaForm) = 0 := by
      rw [Square.evalBeta_two]; simp [hVy]
    have hv := fun k ↦ evalAlpha_lieDeriv0_homotopyI1_betaForm_at_x V 1 k (by simp [hVy])
      (by simp [hVx])
    rw [Fin.sum_univ_four, hb0, hb2, hv 1, hv 3, Square.squareVertex_one]
    norm_num
  have htrue : Square.evalAlpha 1 (Square.lieDeriv0 V (Square.squareHomotopy1
      (Square.lieDeriv1 V (Square.betaForm 0)))) = 0 := by
    rw [Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit, hterm1_zero,
      hterm3_zero, sub_zero, zero_add, hVx, hVy]
    simp
  have hpr : printedSquareQuadBeta V 1 0 = 1 / 2 := by
    rw [printedSquareQuadBeta_def, printedSquareQuadBetaTwo_def, hterm1_zero, hterm3_zero,
      sub_zero, zero_add, printedSquareMiddleTwo_def, hVx, hVy]
    simp
  exact ⟨htrue, hpr, by linarith⟩

/-- Repaired polarized bilinear identity for `⟨α^i, L_V h L_W β_j⟩`
(`L-infinity_action.tex:613–621`), retaining the Grassmann-odd diagonal terms
`-ν_V^x ν_W^y + ν_V^y ν_W^x` inside `½ (⋯)`. -/
theorem square_quadBeta_two_repaired (V W : Square.SquareVectorField) (i j : Fin 4) :
    Square.evalAlpha i (Square.lieDeriv0 V (Square.squareHomotopy1
        (Square.lieDeriv1 W (Square.betaForm j)))) =
      Square.evalAlpha i (Square.lieDeriv0 V (Square.interior1 W (Square.betaForm j) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 W (Square.betaForm j)) •
          Square.alphaForm m)) +
      (1 / 2 : ℝ) *
        (Square.vecX V (Square.squareVertex i) * (-Square.vecY W ((Square.squareVertex i).1, 0) -
            Square.vecY W (Square.squareVertex i) +
            ∫ t in (0 : ℝ)..(Square.squareVertex i).2,
              fderiv ℝ (Square.vecX W) ((Square.squareVertex i).1, t) (1, 0)) +
          Square.vecY V (Square.squareVertex i) * (Square.vecX W (Square.squareVertex i) +
            Square.vecX W (0, (Square.squareVertex i).2) -
            ∫ t in (0 : ℝ)..(Square.squareVertex i).1,
              fderiv ℝ (Square.vecY W) (t, (Square.squareVertex i).2) (0, 1))) -
      ∑ k : Fin 4, Square.evalBeta k (Square.interior2 W Square.gammaForm) *
        Square.evalAlpha i (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k))) :=
  Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two V W i j

/-- Repaired antisymmetrized `2`-ary transferred bracket formula on the `j`-th edge cochain
(`L-infinity_action.tex:613–621` under Grassmann-odd `v_c = c⁰ V + c¹ W`), isolating the
Grassmann-odd diagonal term `-(ν_V^x ν_W^y - ν_W^x ν_V^y)` at `squareVertex i`. -/
theorem square_quadBeta_antisymm_repaired (V W : Square.SquareVectorField) (i j : Fin 4) :
    (Square.transferredBrackets 1 ![V, W] (0, Pi.single j 1, 0)).1 i =
      (Square.evalAlpha i (Square.lieDeriv0 V (Square.interior1 W (Square.betaForm j) -
          ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 W (Square.betaForm j)) •
            Square.alphaForm m)) -
        Square.evalAlpha i (Square.lieDeriv0 W (Square.interior1 V (Square.betaForm j) -
          ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 V (Square.betaForm j)) •
            Square.alphaForm m))) -
      (Square.vecX V (Square.squareVertex i) * Square.vecY W (Square.squareVertex i) -
        Square.vecX W (Square.squareVertex i) * Square.vecY V (Square.squareVertex i)) +
      (1 / 2 : ℝ) *
        ((Square.vecX V (Square.squareVertex i) * (-Square.vecY W ((Square.squareVertex i).1, 0) +
              ∫ t in (0 : ℝ)..(Square.squareVertex i).2,
                fderiv ℝ (Square.vecX W) ((Square.squareVertex i).1, t) (1, 0)) +
            Square.vecY V (Square.squareVertex i) * (Square.vecX W (0, (Square.squareVertex i).2) -
              ∫ t in (0 : ℝ)..(Square.squareVertex i).1,
                fderiv ℝ (Square.vecY W) (t, (Square.squareVertex i).2) (0, 1))) -
          (Square.vecX W (Square.squareVertex i) * (-Square.vecY V ((Square.squareVertex i).1, 0) +
              ∫ t in (0 : ℝ)..(Square.squareVertex i).2,
                fderiv ℝ (Square.vecX V) ((Square.squareVertex i).1, t) (1, 0)) +
            Square.vecY W (Square.squareVertex i) * (Square.vecX V (0, (Square.squareVertex i).2) -
              ∫ t in (0 : ℝ)..(Square.squareVertex i).1,
                fderiv ℝ (Square.vecY V) (t, (Square.squareVertex i).2) (0, 1)))) -
      ((∑ k : Fin 4, Square.evalBeta k (Square.interior2 W Square.gammaForm) *
          Square.evalAlpha i (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k)))) -
        ∑ k : Fin 4, Square.evalBeta k (Square.interior2 V Square.gammaForm) *
          Square.evalAlpha i (Square.lieDeriv0 W (Square.homotopyI1 (Square.betaForm k)))) := by
  have hsingle : (Pi.single j (1 : ℝ)) = fun k : Fin 4 ↦ if k = j then (1 : ℝ) else 0 := by
    ext k; by_cases hk : k = j <;> simp [hk]
  rw [hsingle, Square.transferredBrackets_one_betaForm,
    Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two V W i j,
    Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_two W V i j]
  ring

/-- Repaired single-field identity for `⟨α^i, L_V h L_V β_j⟩` (`L-infinity_action.tex:613–621`). -/
theorem square_quadBeta_singleField_repaired (V : Square.SquareVectorField) (i j : Fin 4) :
    Square.evalAlpha i (Square.lieDeriv0 V (Square.squareHomotopy1
        (Square.lieDeriv1 V (Square.betaForm j)))) =
      Square.evalAlpha i (Square.lieDeriv0 V (Square.interior1 V (Square.betaForm j) -
        ∑ m : Fin 4, Square.evalAlpha m (Square.interior1 V (Square.betaForm j)) •
          Square.alphaForm m)) +
      (1 / 2 : ℝ) *
        (Square.vecX V (Square.squareVertex i) * (-Square.vecY V ((Square.squareVertex i).1, 0) +
            ∫ t in (0 : ℝ)..(Square.squareVertex i).2,
              fderiv ℝ (Square.vecX V) ((Square.squareVertex i).1, t) (1, 0)) +
          Square.vecY V (Square.squareVertex i) * (Square.vecX V (0, (Square.squareVertex i).2) -
            ∫ t in (0 : ℝ)..(Square.squareVertex i).1,
              fderiv ℝ (Square.vecY V) (t, (Square.squareVertex i).2) (0, 1))) -
      ∑ k : Fin 4, Square.evalBeta k (Square.interior2 V Square.gammaForm) *
        Square.evalAlpha i (Square.lieDeriv0 V (Square.homotopyI1 (Square.betaForm k))) :=
  Square.evalAlpha_lieDeriv0_squareHomotopy1_lieDeriv1_betaForm_explicit V i j

end SquareQuadBetaDiscrepancy

/-! ### 2. Section 5 intermediate `1`-form `ξ` (`L-infinity_action.tex:624–631`) -/

section SquareXiFormDiscrepancy

/-- Polarized bilinear form of the printed expression for `ξ := L_{v_c} h L_{v_c} γ` in
`L-infinity_action.tex:627–629` (`arXiv:2406.17922v1`) keeping outer field `V` and inner field `W`,
which omits the factor `2` on `div(W)(ν_V^x dy - ν_V^y dx)` inside `½ (⋯)`. -/
def printedXiFormTwo (V W : Square.SquareVectorField) : Square.SquareForm1 :=
  (1 / 2 : ℝ) •
    (Square.d0 (Square.xiPotentialTwo V W) +
      Square.funSmul1 (Square.divVec W) (Square.contDiff_divVec W)
        (Square.interior2 V Square.gammaForm) -
      Square.evalGamma (Square.lieDeriv2 W Square.gammaForm) •
        (Square.d0 (Square.interior1 V (Square.betaForm 1 + Square.betaForm 2)) +
          (2 : ℝ) • Square.interior2 V Square.gammaForm))

@[simp]
theorem printedXiFormTwo_def (V W : Square.SquareVectorField) :
    printedXiFormTwo V W =
      (1 / 2 : ℝ) •
        (Square.d0 (Square.xiPotentialTwo V W) +
          Square.funSmul1 (Square.divVec W) (Square.contDiff_divVec W)
            (Square.interior2 V Square.gammaForm) -
          Square.evalGamma (Square.lieDeriv2 W Square.gammaForm) •
            (Square.d0 (Square.interior1 V (Square.betaForm 1 + Square.betaForm 2)) +
              (2 : ℝ) • Square.interior2 V Square.gammaForm)) := by rfl

/-- Literal left-to-right Grassmann factor-order polarization of `L-infinity_action.tex:627–629`
(`arXiv:2406.17922v1`): in lines 628–629, `div(v_c)` and `∫_{[0,1]²} div(v_c)` are written to the
left of `v_c`, so expanding `v_c = c⁰ V + c¹ W` in literal factor order pairs `div(V)` with `W` in
the second and third terms while pairing outer `V` with inner `W` in `xiPotentialTwo V W`. -/
def printedXiFormLiteralTwo (V W : Square.SquareVectorField) : Square.SquareForm1 :=
  (1 / 2 : ℝ) •
    (Square.d0 (Square.xiPotentialTwo V W) +
      Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
        (Square.interior2 W Square.gammaForm) -
      Square.evalGamma (Square.lieDeriv2 V Square.gammaForm) •
        (Square.d0 (Square.interior1 W (Square.betaForm 1 + Square.betaForm 2)) +
          (2 : ℝ) • Square.interior2 W Square.gammaForm))

@[simp]
theorem printedXiFormLiteralTwo_def (V W : Square.SquareVectorField) :
    printedXiFormLiteralTwo V W =
      (1 / 2 : ℝ) •
        (Square.d0 (Square.xiPotentialTwo V W) +
          Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
            (Square.interior2 W Square.gammaForm) -
          Square.evalGamma (Square.lieDeriv2 V Square.gammaForm) •
            (Square.d0 (Square.interior1 W (Square.betaForm 1 + Square.betaForm 2)) +
              (2 : ℝ) • Square.interior2 W Square.gammaForm)) := by rfl

/-- Single-field specialization of `printedXiFormTwo` (`L-infinity_action.tex:627–629`). -/
def printedXiForm (V : Square.SquareVectorField) : Square.SquareForm1 :=
  printedXiFormTwo V V

@[simp]
theorem printedXiForm_def (V : Square.SquareVectorField) :
    printedXiForm V = printedXiFormTwo V V := by rfl

/-- On a single vector field `V`, `printedXiFormLiteralTwo V V` agrees with `printedXiForm V`. -/
theorem printedXiFormLiteralTwo_diag (V : Square.SquareVectorField) :
    printedXiFormLiteralTwo V V = printedXiForm V := by rfl

/-- Exact polarized difference `ξ(V, W) - printedXiFormTwo V W`: the printed expression lacks
`½ div(W)(ν_V^x dy - ν_V^y dx)`. -/
theorem square_xiFormTwo_diff (V W : Square.SquareVectorField) :
    Square.xiFormTwo V W - printedXiFormTwo V W =
      (1 / 2 : ℝ) • Square.funSmul1 (Square.divVec W) (Square.contDiff_divVec W)
        (Square.interior2 V Square.gammaForm) := by
  rw [Square.xiFormTwo_eq, printedXiFormTwo_def, ← smul_sub]
  congr 1
  rw [two_smul]
  abel

/-- Exact single-field difference `ξ(V) - printedXiForm V = ½ div(V)(ν_V^x dy - ν_V^y dx)`. -/
theorem square_xiForm_diff (V : Square.SquareVectorField) :
    Square.xiForm V - printedXiForm V =
      (1 / 2 : ℝ) • Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
        (Square.interior2 V Square.gammaForm) :=
  square_xiFormTwo_diff V V

private lemma divVec_constX : Square.divVec (Square.monomialVecX 0 0) = fun _ ↦ 0 := by
  funext q
  have hx : Square.vecX (Square.monomialVecX 0 0) = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp
  have hy : Square.vecY (Square.monomialVecX 0 0) = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp
  rw [Square.divVec_def, hx, hy]
  simp

private lemma divVec_x2 : Square.divVec (Square.monomialVecX 2 0) = fun q : ℝ × ℝ ↦ 2 * q.1 := by
  funext q
  have hx : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2)
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).pow 2
  have hx' : Square.vecX (Square.monomialVecX 2 0) = fun r : ℝ × ℝ ↦ r.1 ^ 2 :=
    funext fun _ ↦ by simp
  have hy' : Square.vecY (Square.monomialVecX 2 0) = fun _ : ℝ × ℝ ↦ 0 :=
    funext fun _ ↦ by simp
  rw [Square.divVec_def, hx', hy', hx.fderiv]
  simp

private lemma fderiv_x2_one_zero (x t : ℝ) :
    fderiv ℝ (Square.vecX (Square.monomialVecX 2 0)) (x, t) (1, 0) = 2 * x := by
  have hx' : Square.vecX (Square.monomialVecX 2 0) = fun r : ℝ × ℝ ↦ r.1 ^ 2 :=
    funext fun _ ↦ by simp
  have hx : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, t) := by
    simpa [smul_eq_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, t))).pow 2
  rw [hx', hx.fderiv]
  simp

private lemma evalGamma_lieDeriv2_x2 :
    Square.evalGamma (Square.lieDeriv2 (Square.monomialVecX 2 0) Square.gammaForm) = 1 := by
  rw [Square.evalGamma_apply]
  simp_rw [Square.form2Coeff_lieDeriv2_gammaForm, divVec_x2, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, one_mul]
  have h2x := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x) (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun x _ ↦ (hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring))
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  simpa using h2x

/-- Grassmann-odd counterexample to the printed `ξ := L_{v_c} h L_{v_c} γ` formula
(`L-infinity_action.tex:624–631`, `arXiv:2406.17922v1`): for `V = ∂_x = monomialVecX 0 0` and
`W = x^2 ∂_x = monomialVecX 2 0` paired with edge `β^1 = [(1, 0), (1, 1)]`:
1. The true `2`-ary transferred bracket component `(transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1`
   and `evalBeta 1 (xiFormTwo V W - xiFormTwo W V)` equal `1 / 2`.
2. The antisymmetrized operator-ordered printed formula
   `evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V)` equals `-1 / 2 ≠ 1 / 2`.
3. The antisymmetrized literal Grassmann factor-order printed formula
   `evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V)` equals `-3 / 2`,
   distinct from both `1 / 2` and `-1 / 2`.
4. In `BVAlgebra ℝ (Fin 0) (Fin 2)` (`c⁰ = bvOddField 0`, `c¹ = bvOddField 1`), the three
   corresponding Grassmann-odd elements `(1 / 2) • (c⁰ * c¹)`, `(-1 / 2) • (c⁰ * c¹)`, and
   `(-3 / 2) • (c⁰ * c¹)` are pairwise distinct. -/
theorem square_xiForm_grassmann_counterexample :
    let V := Square.monomialVecX 0 0
    let W := Square.monomialVecX 2 0
    let c₀ : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 0
    let c₁ : BVAlgebra ℝ (Fin 0) (Fin 2) := bvOddField 1
    ((Square.transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1 = 1 / 2 ∧
      Square.evalBeta 1 (Square.xiFormTwo V W - Square.xiFormTwo W V) = 1 / 2) ∧
    (Square.evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V) = -(1 / 2 : ℝ) ∧
      Square.evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V) ≠
        (Square.transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1) ∧
    (Square.evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V) =
        -(3 / 2 : ℝ) ∧
      Square.evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V) ≠
        (Square.transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1 ∧
      Square.evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V) ≠
        Square.evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V)) ∧
    (bvQuadEval (fun U₁ U₂ ↦ Square.evalBeta 1 (Square.xiFormTwo U₁ U₂)) V W =
        (1 / 2 : ℝ) • (c₀ * c₁) ∧
      bvQuadEval (fun U₁ U₂ ↦ Square.evalBeta 1 (printedXiFormTwo U₁ U₂)) V W =
        (-(1 / 2 : ℝ)) • (c₀ * c₁) ∧
      bvQuadEval (fun U₁ U₂ ↦ Square.evalBeta 1 (printedXiFormLiteralTwo U₁ U₂)) V W =
        (-(3 / 2 : ℝ)) • (c₀ * c₁) ∧
      ((1 / 2 : ℝ) • (c₀ * c₁) : BVAlgebra ℝ (Fin 0) (Fin 2)) ≠ (-(1 / 2 : ℝ)) • (c₀ * c₁) ∧
      ((1 / 2 : ℝ) • (c₀ * c₁) : BVAlgebra ℝ (Fin 0) (Fin 2)) ≠ (-(3 / 2 : ℝ)) • (c₀ * c₁) ∧
      ((-(1 / 2 : ℝ)) • (c₀ * c₁) : BVAlgebra ℝ (Fin 0) (Fin 2)) ≠ (-(3 / 2 : ℝ)) • (c₀ * c₁)) := by
  intro V W c₀ c₁
  have hVx : Square.vecX V = fun _ : ℝ × ℝ ↦ 1 := funext fun _ ↦ by simp [V]
  have hVy : Square.vecY V = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [V]
  have hWx : Square.vecX W = fun q : ℝ × ℝ ↦ q.1 ^ 2 := funext fun _ ↦ by simp [W]
  have hWy : Square.vecY W = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [W]
  have hdivV : Square.divVec V = fun _ ↦ 0 := divVec_constX
  have hdivW : Square.divVec W = fun q : ℝ × ℝ ↦ 2 * q.1 := divVec_x2
  have hfderivW : ∀ x t : ℝ, fderiv ℝ (Square.vecX W) (x, t) (1, 0) = 2 * x := fderiv_x2_one_zero
  have hevg_W : Square.evalGamma (Square.lieDeriv2 W Square.gammaForm) = 1 := evalGamma_lieDeriv2_x2
  have hxip_VW : ∀ x y : ℝ, Square.form0Val (Square.xiPotentialTwo V W) (x, y) = -2 * x * y := by
    intro x y
    rw [Square.form0Val_xiPotentialTwo, hVx, hVy, hWy]
    simp only [zero_mul, zero_sub, neg_mul]
    simp_rw [hfderivW, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hxip_WV : ∀ x y : ℝ, Square.form0Val (Square.xiPotentialTwo W V) (x, y) = 0 := by
    intro x y
    rw [Square.form0Val_xiPotentialTwo, hVx, hVy, hWy]
    simp
  have hd0_VW : Square.evalBeta 1 (Square.d0 (Square.xiPotentialTwo V W)) = -2 := by
    rw [Square.evalBeta_d0, Square.evalAlpha_apply, Square.evalAlpha_apply,
      show (1 + 1 : Fin 4) = 2 from rfl, Square.squareVertex_two, Square.squareVertex_one,
      hxip_VW, hxip_VW]
    norm_num
  have hd0_WV : Square.evalBeta 1 (Square.d0 (Square.xiPotentialTwo W V)) = 0 := by
    rw [Square.evalBeta_d0, Square.evalAlpha_apply, Square.evalAlpha_apply,
      show (1 + 1 : Fin 4) = 2 from rfl, Square.squareVertex_two, Square.squareVertex_one,
      hxip_WV, hxip_WV]
    norm_num
  have hdiv_WV : Square.evalBeta 1
      (Square.funSmul1 (Square.divVec W) (Square.contDiff_divVec W)
        (Square.interior2 V Square.gammaForm)) = 2 := by
    rw [Square.evalBeta_one]
    simp only [Square.form1CoeffY_funSmul1, Square.form1CoeffY_interior2,
      Square.form2Coeff_gammaForm, hdivW, hVx, mul_one]
    norm_num
  have hdiv_VW : Square.evalBeta 1
      (Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
        (Square.interior2 W Square.gammaForm)) = 0 := by
    rw [Square.evalBeta_one]
    simp only [Square.form1CoeffY_funSmul1, Square.form1CoeffY_interior2,
      Square.form2Coeff_gammaForm, hdivV, zero_mul, intervalIntegral.integral_zero]
  have hevg_V : Square.evalGamma (Square.lieDeriv2 V Square.gammaForm) = 0 := by
    rw [Square.evalGamma_apply]
    simp_rw [Square.form2Coeff_lieDeriv2_gammaForm, hdivV, intervalIntegral.integral_zero]
  have hb_V : Square.evalBeta 1
      (Square.d0 (Square.interior1 V (Square.betaForm 1 + Square.betaForm 2)) +
        (2 : ℝ) • Square.interior2 V Square.gammaForm) = 1 := by
    rw [map_add, map_smul, Square.evalBeta_d0, Square.evalAlpha_apply, Square.evalAlpha_apply,
      show (1 + 1 : Fin 4) = 2 from rfl, Square.squareVertex_two, Square.squareVertex_one,
      Square.form0Val_interior1, Square.form0Val_interior1, Square.evalBeta_one]
    simp [hVx, hVy]
    norm_num
  have hxi_VW : Square.evalBeta 1 (Square.xiFormTwo V W) = 1 / 2 := by
    rw [Square.xiFormTwo_eq, map_smul, map_sub, map_add, map_smul, map_smul, hd0_VW, hdiv_WV,
      hevg_W, hb_V]
    norm_num
  have hxi_WV : Square.evalBeta 1 (Square.xiFormTwo W V) = 0 := by
    rw [Square.xiFormTwo_eq, map_smul, map_sub, map_add, map_smul, map_smul, hd0_WV, hdiv_VW,
      hevg_V]
    norm_num
  have hpr_VW : Square.evalBeta 1 (printedXiFormTwo V W) = -(1 / 2 : ℝ) := by
    rw [printedXiFormTwo_def, map_smul, map_sub, map_add, map_smul, hd0_VW, hdiv_WV,
      hevg_W, hb_V]
    norm_num
  have hpr_WV : Square.evalBeta 1 (printedXiFormTwo W V) = 0 := by
    rw [printedXiFormTwo_def, map_smul, map_sub, map_add, map_smul, hd0_WV, hdiv_VW, hevg_V]
    norm_num
  have hlit_VW : Square.evalBeta 1 (printedXiFormLiteralTwo V W) = -1 := by
    rw [printedXiFormLiteralTwo_def, map_smul, map_sub, map_add, map_smul, hd0_VW, hdiv_VW, hevg_V]
    norm_num
  have hlit_WV : Square.evalBeta 1 (printedXiFormLiteralTwo W V) = 1 / 2 := by
    rw [printedXiFormLiteralTwo_def, map_smul, map_sub, map_add, map_smul, hd0_WV, hdiv_WV,
      hevg_W, hb_V]
    norm_num
  have hbr : (Square.transferredBrackets 1 ![V, W] (0, 0, 1)).2.1 1 = 1 / 2 := by
    rw [Square.transferredBrackets_one_gammaForm, hxi_VW, hxi_WV, sub_zero]
  have hsub_true : Square.evalBeta 1 (Square.xiFormTwo V W - Square.xiFormTwo W V) = 1 / 2 := by
    rw [map_sub, hxi_VW, hxi_WV, sub_zero]
  have hsub_pr : Square.evalBeta 1 (printedXiFormTwo V W - printedXiFormTwo W V) =
      -(1 / 2 : ℝ) := by
    rw [map_sub, hpr_VW, hpr_WV, sub_zero]
  have hsub_lit : Square.evalBeta 1 (printedXiFormLiteralTwo V W - printedXiFormLiteralTwo W V) =
      -(3 / 2 : ℝ) := by
    rw [map_sub, hlit_VW, hlit_WV]; norm_num
  refine ⟨⟨hbr, hsub_true⟩, ⟨hsub_pr, by linarith⟩, ⟨hsub_lit, by linarith, by linarith⟩,
    ?_, ?_, ?_, bvOddField_mul_smul_ne_of_ne (by norm_num),
    bvOddField_mul_smul_ne_of_ne (by norm_num), bvOddField_mul_smul_ne_of_ne (by norm_num)⟩
  · rw [bvQuadEval_eq_sub_smul, hxi_VW, hxi_WV, sub_zero]
  · rw [bvQuadEval_eq_sub_smul, hpr_VW, hpr_WV, sub_zero]
  · rw [bvQuadEval_eq_sub_smul, hlit_VW, hlit_WV]
    congr 1
    norm_num

/-- Single-field counterexample to `printedXiForm` (`L-infinity_action.tex:624–631`):
for the polynomial vector field `V = x^2 ∂_x = monomialVecX 2 0` along edge `β^1`,
`⟨β^1, ξ⟩ = 1 / 2` whereas `⟨β^1, printedXiForm V⟩ = -1 / 2 ≠ 1 / 2`. -/
theorem square_xiForm_singleField_counterexample :
    let V := Square.monomialVecX 2 0
    Square.evalBeta 1 (Square.xiForm V) = 1 / 2 ∧
      Square.evalBeta 1 (printedXiForm V) = -(1 / 2 : ℝ) ∧
      Square.evalBeta 1 (Square.xiForm V) ≠ Square.evalBeta 1 (printedXiForm V) := by
  intro V
  have hVx : Square.vecX V = fun q : ℝ × ℝ ↦ q.1 ^ 2 := funext fun _ ↦ by simp [V]
  have hVy : Square.vecY V = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [V]
  have hdivV : Square.divVec V = fun q : ℝ × ℝ ↦ 2 * q.1 := divVec_x2
  have hfderivV : ∀ x t : ℝ, fderiv ℝ (Square.vecX V) (x, t) (1, 0) = 2 * x := fderiv_x2_one_zero
  have hevg_V : Square.evalGamma (Square.lieDeriv2 V Square.gammaForm) = 1 := evalGamma_lieDeriv2_x2
  have hxip : ∀ x y : ℝ, Square.form0Val (Square.xiPotential V) (x, y) = -2 * x ^ 3 * y := by
    intro x y
    rw [Square.form0Val_xiPotential]
    simp_rw [hfderivV, hVx, hVy, zero_mul, zero_sub, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring
  have h1 : Square.evalBeta 1 (Square.d0 (Square.xiPotential V)) = -2 := by
    rw [Square.evalBeta_d0, Square.evalAlpha_apply, Square.evalAlpha_apply,
      show (1 + 1 : Fin 4) = 2 from rfl, Square.squareVertex_two, Square.squareVertex_one, hxip,
      hxip]
    norm_num
  have h2 : Square.evalBeta 1 (Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
      (Square.interior2 V Square.gammaForm)) = 2 := by
    rw [Square.evalBeta_one]
    simp only [Square.form1CoeffY_funSmul1, Square.form1CoeffY_interior2,
      Square.form2Coeff_gammaForm, hdivV, hVx, mul_one]
    norm_num
  have h4 : Square.evalBeta 1 (Square.d0 (Square.interior1 V
      (Square.betaForm 1 + Square.betaForm 2))) = -1 := by
    rw [Square.evalBeta_d0, Square.evalAlpha_apply, Square.evalAlpha_apply,
      show (1 + 1 : Fin 4) = 2 from rfl, Square.squareVertex_two, Square.squareVertex_one,
      Square.form0Val_interior1, Square.form0Val_interior1, hVx, hVy]
    simp
  have h5 : Square.evalBeta 1 (Square.interior2 V Square.gammaForm) = 1 := by
    rw [Square.evalBeta_one]
    simp [hVx]
  have htrue : Square.evalBeta 1 (Square.xiForm V) = 1 / 2 := by
    rw [Square.xiForm_eq, map_smul, map_sub, map_add, map_smul, map_smul, map_add, map_smul,
      h1, h2, hevg_V, h4, h5]
    norm_num
  have hdiff : Square.evalBeta 1 (Square.xiForm V) - Square.evalBeta 1 (printedXiForm V) = 1 := by
    rw [← map_sub, square_xiForm_diff, map_smul, h2]
    norm_num
  exact ⟨htrue, by linarith, by linarith⟩

/-- Repaired polarized bilinear identity for `ξ(V, W) := L_V h L_W γ`
(`L-infinity_action.tex:624–631`), restoring the factor `2` on
`div(W)(ν_V^x dy - ν_V^y dx)` inside `½ (⋯)` with outer field `V` and inner field `W`. -/
theorem square_xiFormTwo_repaired (V W : Square.SquareVectorField) :
    Square.xiFormTwo V W = (1 / 2 : ℝ) •
      (Square.d0 (Square.xiPotentialTwo V W) +
        (2 : ℝ) • Square.funSmul1 (Square.divVec W) (Square.contDiff_divVec W)
          (Square.interior2 V Square.gammaForm) -
        Square.evalGamma (Square.lieDeriv2 W Square.gammaForm) •
          (Square.d0 (Square.interior1 V (Square.betaForm 1 + Square.betaForm 2)) +
            (2 : ℝ) • Square.interior2 V Square.gammaForm)) :=
  Square.xiFormTwo_eq V W

/-- Repaired single-field identity for `ξ := L_V h L_V γ` (`L-infinity_action.tex:624–631`),
restoring the factor `2` on `div(V)(ν_V^x dy - ν_V^y dx)` inside `½ (⋯)`. -/
theorem square_xiForm_repaired (V : Square.SquareVectorField) :
    Square.xiForm V = (1 / 2 : ℝ) •
      (Square.d0 (Square.xiPotential V) +
        (2 : ℝ) • Square.funSmul1 (Square.divVec V) (Square.contDiff_divVec V)
          (Square.interior2 V Square.gammaForm) -
        Square.evalGamma (Square.lieDeriv2 V Square.gammaForm) •
          (Square.d0 (Square.interior1 V (Square.betaForm 1 + Square.betaForm 2)) +
            (2 : ℝ) • Square.interior2 V Square.gammaForm)) :=
  Square.xiForm_eq V

end SquareXiFormDiscrepancy

end Papers.arxiv_2406_17922.Errata

end
