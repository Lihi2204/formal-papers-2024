module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.OrderConditions
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.HermiteBirkhoff
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Appendix A Order-Condition Analysis, Stage-Order B-Series Criterion, and Errata Witnesses

Formalization of the Appendix A B-series analysis, stage-order B-series
criterion, smooth ODE local-truncation witness, Hermite–Lobatto collocation bridge to
`TwoDerivativeButcherTableau.hermiteBirkhoff`, and fifth- and sixth-order table errata witnesses
for `arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Smooth autonomous polynomial ODE isolating the fourth order-5 tree `[τ, [[τ]]]`:
  `appendixAOrderFiveODEF`, `appendixAOrderFiveODEFdot`, `appendixAOrderFiveExact`,
  `appendixAOrderFiveExact_isSolution`, `explicitStep_appendixAOrderFiveODE_three`.
- Explicit 4-stage 5th-order witness distinguishing `trueOrderFiveTree4` (`1 / 30`) from
  `printedOrderFiveTree4` (`-41 / 720`):
  `appendixAOrderFiveWitness`, `appendixAOrderFiveWitness_erratum`.
- Stage-order B-series criterion over canonical `TwoDerivativeButcherTableau`, 3-stage 6th-order
  Hermite–Lobatto collocation bridge to `TwoDerivativeButcherTableau.hermiteBirkhoff`, and
  printed `p = 6` row refutations:
  `hasBSeriesOrder_of_stageOrder`, `hermiteLobatto3s6p`, `hermiteLobatto3s6p_stageOrder_six`,
  `hermiteLobatto3s6p_quadOrder_six`, `hermiteLobatto3s6p_eq_hermiteBirkhoff`,
  `printedOrderSixRow7`, `printedOrderSixRow9`, `printedOrderSixRow10`, `printedOrderSixRow11`,
  `printedOrderSixRow13`, `hermiteLobatto3s6p_erratum`, `hermiteLobatto3s6p_additional_p6_errata`.
- Enumeration of all 20 pairwise non-isomorphic unordered rooted trees of order 6 over canonical
  `ButcherTree` and `ButcherTree.IsTreeIso`:
  `orderSixRootedTrees`, `orderSixRootedTrees_card_eq_twenty`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`, Appendix A
  `\label{OC-MDRK}`, lines 1552–1655).

## Formalization Notes

- In Appendix A, line 1563 (`p = 3`, second equation) prints
  `\mathbf{b} \mathbf{A} \mathbf{c}` with the transpose omitted on `\mathbf{b}^T`.
- Lines 1574–1576 (`p = 5`, fourth equation) print `\dot{\mathbf{b}}^T \mathbf{A} \mathbf{c}` in
  place of `\dot{\mathbf{b}}^T \mathbf{A} \dot{\mathbf{c}}`;
  `explicitStep_appendixAOrderFiveODE_three` and `appendixAOrderFiveWitness_erratum` prove that
  fifth-order local accuracy on `appendixAOrderFiveODEF` requires `trueOrderFiveTree4 = 1 / 30`
  while the printed expression evaluates to `-41 / 720` on `appendixAOrderFiveWitness`.
- In the `p = 6` table (lines 1592–1654):
  - Line 1602 (`1 / 36` row) leaves a dangling `\dot{\mathbf{b}}^T` with its operand omitted;
  - Lines 1605–1606 (`1 / 72` row) print `\dot{\mathbf{A}}^2 \mathbf{c}^2` in place of
    `\mathbf{A}^2 \mathbf{c}^2` (`printedOrderSixRow7`, `hermiteLobatto3s6p_erratum`);
  - Lines 1611–1642 (`1 / 48`, `1 / 60`, `1 / 90`, `1 / 144`, `1 / 180`, `1 / 240` rows) contain
    missing/altered terms (`hermiteLobatto3s6p_additional_p6_errata` proves that rows `1 / 48`,
    `1 / 60`, `1 / 90`, and `1 / 180` evaluate to `247 / 6400`, `43 / 2400`, `37 / 1440`, and
    `97 / 7200` on `hermiteLobatto3s6p`), formatting/notation typos on lines 1618–1619 and
    1634–1636 (`A`, `b^T`, `c`, `\mC`), and an unmatched `(` at line 1642;
  - Only 16 equations are listed rather than all 20 unordered rooted trees of order 6
    (`orderSixRootedTrees_card_eq_twenty`); `MDRKMethod.HasBSeriesOrder M 6` captures all 20
    order-6 equations uniformly.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

section AppendixAErrata

/-- Autonomous smooth polynomial vector field `F(y) = (1, y₀, y₁, y₀ y₂)` isolating the fourth
order-5 rooted tree `[τ, [[τ]]]` (`trueOrderFiveTree4`) in its fourth component. -/
def appendixAOrderFiveODEF (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1, y 0, y 1, y 0 * y 2]

/-- Exact total derivative `Fdot(y) = DF(y) F(y) = (0, 1, y₀, y₂ + y₀ y₁)` of
`appendixAOrderFiveODEF`. -/
def appendixAOrderFiveODEFdot (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 1, y 0, y 2 + y 0 * y 1]

/-- Exact trajectory `y(t) = (t, t^2 / 2, t^3 / 6, t^5 / 30)` of `y' = appendixAOrderFiveODEF(y)`
with `y(0) = 0`. -/
noncomputable def appendixAOrderFiveExact (t : ℝ) : Fin 4 → ℝ :=
  ![t, t ^ 2 / 2, t ^ 3 / 6, t ^ 5 / 30]

/-- `appendixAOrderFiveExact` solves `y(0) = 0`, `y'(t) = F(y(t))`, and `(F ∘ y)'(t) = Fdot(y(t))`
with fourth component `y₃(t) = t^5 / 30`. -/
theorem appendixAOrderFiveExact_isSolution :
    appendixAOrderFiveExact 0 = 0 ∧
      (∀ t : ℝ, appendixAOrderFiveExact t 3 = t ^ 5 / 30) ∧
      (∀ (t : ℝ) (i : Fin 4),
        HasDerivAt (fun s ↦ appendixAOrderFiveExact s i)
          (appendixAOrderFiveODEF (appendixAOrderFiveExact t) i) t) ∧
      (∀ (t : ℝ) (i : Fin 4),
        HasDerivAt (fun s ↦ appendixAOrderFiveODEF (appendixAOrderFiveExact s) i)
          (appendixAOrderFiveODEFdot (appendixAOrderFiveExact t) i) t) := by
  refine ⟨?_, fun _ ↦ rfl, fun t i ↦ ?_, fun t i ↦ ?_⟩
  · ext i; fin_cases i <;> simp [appendixAOrderFiveExact]
  · fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ s) 1 t
      exact hasDerivAt_id' t
    · exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv
        (by simp [appendixAOrderFiveExact, appendixAOrderFiveODEF])
    · exact ((hasDerivAt_pow 3 t).div_const 6).congr_deriv
        (by simp [appendixAOrderFiveExact, appendixAOrderFiveODEF]; ring)
    · exact ((hasDerivAt_pow 5 t).div_const 30).congr_deriv
        (by simp [appendixAOrderFiveExact, appendixAOrderFiveODEF]; ring)
  · fin_cases i
    · change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t
      exact hasDerivAt_const t (1 : ℝ)
    · change HasDerivAt (fun s : ℝ ↦ s) 1 t
      exact hasDerivAt_id' t
    · exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv
        (by simp [appendixAOrderFiveExact, appendixAOrderFiveODEFdot])
    · change HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s ^ 3 / 6))
        (appendixAOrderFiveODEFdot (appendixAOrderFiveExact t) 3) t
      exact ((hasDerivAt_id' t).mul ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv
        (by
          change 1 * (t ^ 3 / 6) + t * (↑3 * t ^ (3 - 1) / 6) = t ^ 3 / 6 + t * (t ^ 2 / 2)
          push_cast; ring)

/-- Universal B-series evaluation on `(appendixAOrderFiveODEF, appendixAOrderFiveODEFdot)`: for
every explicit `s`-stage `MDRKMethod M` and step `dt`, the fourth component of one step from `0` is
`dt ^ 5 * M.trueOrderFiveTree4` (so fifth-order accuracy requires
`M.trueOrderFiveTree4 = 1 / 30`). -/
theorem explicitStep_appendixAOrderFiveODE_three {s : ℕ} (M : MDRKMethod s) (hExp : M.IsExplicit)
    (dt : ℝ) :
    (M.explicitStep appendixAOrderFiveODEF appendixAOrderFiveODEFdot dt 0) 3 =
      dt ^ 5 * M.trueOrderFiveTree4 := by
  let F := appendixAOrderFiveODEF
  let Fdot := appendixAOrderFiveODEFdot
  let Y := M.explicitStages F Fdot dt 0
  have hsol :=
    (MDRKMethod.isStageSolution_iff.mp (M.isStageSolution_explicitStages hExp F Fdot dt 0)).1
  have hY0 : ∀ i : Fin s, Y i 0 = dt * M.c i := fun i ↦ by
    have hi := congrFun (hsol i) 0
    simp only [Y, F, Fdot, appendixAOrderFiveODEF, appendixAOrderFiveODEFdot, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, MDRKMethod.c_apply] at hi ⊢
    rw [hi, Finset.mul_sum]
  have hY1 : ∀ i : Fin s, Y i 1 = dt ^ 2 * ((M.A *ᵥ M.c) i + M.cdot i) := fun i ↦ by
    have hi := congrFun (hsol i) 1
    simp only [Y, F, Fdot, appendixAOrderFiveODEF, appendixAOrderFiveODEFdot, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one, zero_add, hY0, Matrix.mulVec, dotProduct,
      MDRKMethod.cdot_apply] at hi ⊢
    rw [hi, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hY2 : ∀ i : Fin s, Y i 2 =
      dt ^ 3 * ((M.A *ᵥ (M.A *ᵥ M.c)) i + (M.A *ᵥ M.cdot) i + (M.Adot *ᵥ M.c) i) := fun i ↦ by
    have hi := congrFun (hsol i) 2
    have hF2 : ∀ v : Fin 4 → ℝ, F v 2 = v 1 := fun _ ↦ rfl
    have hFd2 : ∀ v : Fin 4 → ℝ, Fdot v 2 = v 0 := fun _ ↦ rfl
    simp only [Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hF2, hFd2, hY1, hY0, zero_add, Matrix.mulVec, dotProduct] at hi ⊢
    rw [hi, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hF3 : ∀ v : Fin 4 → ℝ, F v 3 = v 0 * v 2 := fun _ ↦ rfl
  have hFd3 : ∀ v : Fin 4 → ℝ, Fdot v 3 = v 2 + v 0 * v 1 := fun _ ↦ rfl
  change (M.explicitStep F Fdot dt 0) 3 = _
  rw [MDRKMethod.explicitStep_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zero_add, hF3, hFd3]
  change (∑ j : Fin s, dt * M.b j * (Y j 0 * Y j 2)) +
      (∑ j : Fin s, dt ^ 2 * M.bdot j * (Y j 2 + Y j 0 * Y j 1)) = _
  simp only [hY0, hY1, hY2, MDRKMethod.trueOrderFiveTree4_def, dotProduct, Pi.mul_apply]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit 4-stage 5th-order two-derivative Runge–Kutta witness distinguishing
`trueOrderFiveTree4` (`1 / 30`) from `printedOrderFiveTree4` (`-41 / 720`). -/
noncomputable def appendixAOrderFiveWitness : MDRKMethod 4 where
  A := !![0, 0, 0, 0; (1 / 3 : ℝ), 0, 0, 0; (-2 / 9 : ℝ), (8 / 9 : ℝ), 0, 0;
    (7 / 16 : ℝ), 0, (9 / 16 : ℝ), 0]
  Adot := !![0, 0, 0, 0; (1 / 18 : ℝ), 0, 0, 0; (-2 / 27 : ℝ), 0, 0, 0;
    (1 / 16 : ℝ), 0, (1 / 16 : ℝ), 0]
  b := ![(1 / 5 : ℝ), 0, 0, (4 / 5 : ℝ)]
  bdot := ![(1 / 120 : ℝ), 0, (-9 / 40 : ℝ), (-1 / 12 : ℝ)]

/-- `appendixAOrderFiveWitness` is explicit, satisfies all 17 fifth-order B-series conditions
(`IsOrderFive`), has elementary weight `treeWeight t5_4 = 1 / 30`, and achieves fifth-order
accuracy `(explicitStep ... dt 0) 3 = dt^5 / 30` on `appendixAOrderFiveODEF`, whereas
`printedOrderFiveTree4` evaluates to `-41 / 720 ≠ 1 / 30`. -/
theorem appendixAOrderFiveWitness_erratum :
    appendixAOrderFiveWitness.IsExplicit ∧
      appendixAOrderFiveWitness.IsOrderFive ∧
      appendixAOrderFiveWitness.treeWeight MDRKMethod.t5_4 = 1 / 30 ∧
      appendixAOrderFiveWitness.trueOrderFiveTree4 = 1 / 30 ∧
      appendixAOrderFiveWitness.printedOrderFiveTree4 = -41 / 720 ∧
      appendixAOrderFiveWitness.printedOrderFiveTree4 ≠ 1 / 30 ∧
      (∀ dt : ℝ,
        (appendixAOrderFiveWitness.explicitStep
          appendixAOrderFiveODEF appendixAOrderFiveODEFdot dt 0) 3 =
          appendixAOrderFiveExact dt 3) := by
  let M := appendixAOrderFiveWitness
  have hExp : M.IsExplicit := MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [M, appendixAOrderFiveWitness]
  have hc : M.c = ![0, (1 / 3 : ℝ), (2 / 3 : ℝ), 1] := by
    ext i; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, MDRKMethod.c_apply, Fin.sum_univ_four]
  have hcd : M.cdot = ![0, (1 / 18 : ℝ), (-2 / 27 : ℝ), (1 / 8 : ℝ)] := by
    ext i; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, MDRKMethod.cdot_apply, Fin.sum_univ_four]
  have hAc : M.A *ᵥ M.c = ![0, 0, (8 / 27 : ℝ), (3 / 8 : ℝ)] := by
    ext i; rw [hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAcd : M.A *ᵥ M.cdot = ![0, 0, (4 / 81 : ℝ), (-1 / 24 : ℝ)] := by
    ext i; rw [hcd]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAc2 : M.A *ᵥ (M.c ^ 2) = ![0, 0, (8 / 81 : ℝ), (1 / 4 : ℝ)] := by
    ext i; rw [hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAc3 : M.A *ᵥ (M.c ^ 3) = ![0, 0, (8 / 243 : ℝ), (1 / 6 : ℝ)] := by
    ext i; rw [hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAdotc : M.Adot *ᵥ M.c = ![0, 0, 0, (1 / 24 : ℝ)] := by
    ext i; rw [hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAdotc2 : M.Adot *ᵥ (M.c ^ 2) = ![0, 0, 0, (1 / 36 : ℝ)] := by
    ext i; rw [hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAdotcd : M.Adot *ᵥ M.cdot = ![0, 0, 0, (-1 / 216 : ℝ)] := by
    ext i; rw [hcd]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAAc : M.A *ᵥ (M.A *ᵥ M.c) = ![0, 0, 0, (1 / 6 : ℝ)] := by
    ext i; rw [hAc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAAcd : M.A *ᵥ (M.A *ᵥ M.cdot) = ![0, 0, 0, (1 / 36 : ℝ)] := by
    ext i; rw [hAcd]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAAc2 : M.A *ᵥ (M.A *ᵥ (M.c ^ 2)) = ![0, 0, 0, (1 / 18 : ℝ)] := by
    ext i; rw [hAc2]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAAdotc : M.A *ᵥ (M.Adot *ᵥ M.c) = ![0, 0, 0, 0] := by
    ext i; rw [hAdotc]; fin_cases i <;>
      simp [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAdotAc : M.Adot *ᵥ (M.A *ᵥ M.c) = ![0, 0, 0, (1 / 54 : ℝ)] := by
    ext i; rw [hAc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAAAc : M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) = ![0, 0, 0, 0] := by
    ext i; rw [hAAc]; fin_cases i <;>
      simp [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAcc : M.A *ᵥ (M.c * (M.A *ᵥ M.c)) = ![0, 0, 0, (1 / 9 : ℝ)] := by
    ext i; rw [hAc, hc]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAccd : M.A *ᵥ (M.c * M.cdot) = ![0, 0, (4 / 243 : ℝ), (-1 / 36 : ℝ)] := by
    ext i; rw [hc, hcd]; fin_cases i <;>
      norm_num [M, appendixAOrderFiveWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have htrue : M.trueOrderFiveTree4 = 1 / 30 := by
    rw [MDRKMethod.trueOrderFiveTree4_def, hAAc, hAcd, hAdotc, hAc, hc, hcd]
    simp [M, appendixAOrderFiveWitness, dotProduct, Fin.sum_univ_four]
    norm_num
  have hprint : M.printedOrderFiveTree4 = -41 / 720 := by
    have hsub := M.printedOrderFiveTree4_sub_true
    rw [htrue, Matrix.mulVec_sub, hAc, hAcd] at hsub
    have hrhs : M.bdot ⬝ᵥ (![0, 0, (8 / 27 : ℝ), (3 / 8 : ℝ)] -
        ![0, 0, (4 / 81 : ℝ), (-1 / 24 : ℝ)]) = -13 / 144 := by
      simp [M, appendixAOrderFiveWitness, dotProduct, Fin.sum_univ_four]
      norm_num
    linarith
  have ho5 : M.IsOrderFive := by
    rw [MDRKMethod.isOrderFive_iff, MDRKMethod.isOrderFour_iff, MDRKMethod.isOrderThree_iff,
      MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff, htrue, hAAAc, hAAcd, hAAdotc,
      hAdotAc, hAAc2, hAcc, hAccd, hAAc, hAc3, hAc2, hAc, hAcd, hAdotc, hAdotc2, hAdotcd, hc, hcd]
    simp [M, appendixAOrderFiveWitness, dotProduct, Fin.sum_univ_four]
    norm_num
  have ht54 : M.treeWeight MDRKMethod.t5_4 = 1 / 30 :=
    (MDRKMethod.treeWeight_t5_4 M).trans htrue
  refine ⟨hExp, ho5, ht54, htrue, hprint,
    by change M.printedOrderFiveTree4 ≠ 1 / 30; rw [hprint]; norm_num, fun dt ↦ ?_⟩
  rw [explicitStep_appendixAOrderFiveODE_three M hExp dt, htrue]
  change dt ^ 5 * (1 / 30) = dt ^ 5 / 30
  ring

private lemma prod_stage_eq (g : ButcherTree → ℝ) (x : ℝ) (ts : List ButcherTree)
    (hg : ∀ u ∈ ts, g u = (1 / (u.density : ℝ)) * x ^ u.order) :
    (ts.map g).prod =
      (1 / ((ts.map ButcherTree.density).prod : ℝ)) * x ^ (ts.map ButcherTree.order).sum := by
  induction ts with
  | nil => simp
  | cons u rest ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.map_cons,
      List.sum_cons, hg u List.mem_cons_self,
      ih (fun v hv ↦ hg v (List.mem_cons_of_mem u hv)), pow_add, Nat.cast_mul,
      ← one_div_mul_one_div]
    ring

private lemma derivProdSum_stage_eq (g : ButcherTree → ℝ) (x : ℝ) (ts : List ButcherTree)
    (hg1 : ∀ u ∈ ts, g u = (1 / (u.density : ℝ)) * x ^ u.order)
    (hg2 : ∀ us, .node us ∈ ts → ∀ w ∈ us, g w = (1 / (w.density : ℝ)) * x ^ w.order) :
    ButcherTreeOps.derivProdSum g ts =
      (((ts.map ButcherTree.order).sum : ℕ) : ℝ) *
        (1 / ((ts.map ButcherTree.density).prod : ℝ)) *
        x ^ ((ts.map ButcherTree.order).sum - 1) := by
  induction ts with
  | nil => simp
  | cons c rest ih =>
    cases c with
    | node us =>
      rw [ButcherTreeOps.derivProdSum_cons,
        prod_stage_eq g x us (hg2 us List.mem_cons_self),
        prod_stage_eq g x rest (fun v hv ↦ hg1 v (List.mem_cons_of_mem _ hv)),
        hg1 (.node us) List.mem_cons_self,
        ih (fun v hv ↦ hg1 v (List.mem_cons_of_mem _ hv))
          (fun ws hws ↦ hg2 ws (List.mem_cons_of_mem _ hws))]
      let m := (us.map ButcherTree.order).sum
      let r := (rest.map ButcherTree.order).sum
      let Pus : ℝ := ((us.map ButcherTree.density).prod : ℝ)
      let Prest : ℝ := ((rest.map ButcherTree.density).prod : ℝ)
      have hm_ne : ((1 + m : ℕ) : ℝ) ≠ 0 := by positivity
      have hden_u : (1 / ((ButcherTree.node us).density : ℝ)) =
          (1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) := by
        rw [ButcherTree.density_node, ButcherTree.order_node, Nat.cast_mul, ← one_div_mul_one_div]
      have hden_cons : (1 / (((ButcherTree.node us :: rest).map ButcherTree.density).prod : ℝ)) =
          (1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) * (1 / Prest) := by
        rw [List.map_cons, List.prod_cons, Nat.cast_mul, ← one_div_mul_one_div, hden_u]
      have hsum_cons : ((ButcherTree.node us :: rest).map ButcherTree.order).sum = 1 + m + r := by
        simp [ButcherTree.order_node, m, r, Nat.add_assoc]
      have hterm1 : (1 / Pus * x ^ m) * (1 / Prest * x ^ r) =
          ((1 + m : ℕ) : ℝ) * ((1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) * (1 / Prest)) *
            x ^ (m + r) := by
        calc (1 / Pus * x ^ m) * (1 / Prest * x ^ r)
            = (1 / Pus) * (1 / Prest) * (x ^ m * x ^ r) := by ring
          _ = ((1 + m : ℕ) : ℝ) * ((1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) * (1 / Prest)) *
                x ^ (m + r) := by
              rw [← pow_add, ← mul_assoc ((1 + m : ℕ) : ℝ), ← mul_assoc ((1 + m : ℕ) : ℝ),
                mul_one_div_cancel hm_ne, one_mul]
      rw [hden_cons, hsum_cons, show 1 + m + r - 1 = m + r by omega]
      change (1 / Pus * x ^ m) * (1 / Prest * x ^ r) +
          (1 / ((ButcherTree.node us).density : ℝ) * x ^ (ButcherTree.node us).order) *
            ((r : ℝ) * (1 / Prest) * x ^ (r - 1)) = _
      rw [hterm1, hden_u, show (ButcherTree.node us).order = 1 + m from ButcherTree.order_node us]
      cases rest with
      | nil =>
        have hr0 : r = 0 := rfl
        simp [hr0]
      | cons d ds =>
        have hr1 : 1 ≤ r := by
          dsimp [r]
          rw [List.map_cons, List.sum_cons]
          have := ButcherTree.order_pos d
          omega
        have hpow : x ^ (1 + m) * x ^ (r - 1) = x ^ (m + r) := by
          rw [← pow_add, show 1 + m + (r - 1) = m + r by omega]
        have hterm2 : (1 / ((1 + m : ℕ) : ℝ) * (1 / Pus) * x ^ (1 + m)) *
            ((r : ℝ) * (1 / Prest) * x ^ (r - 1)) =
            (r : ℝ) * ((1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) * (1 / Prest)) * x ^ (m + r) := by
          calc (1 / ((1 + m : ℕ) : ℝ) * (1 / Pus) * x ^ (1 + m)) *
                ((r : ℝ) * (1 / Prest) * x ^ (r - 1))
              = (r : ℝ) * ((1 / ((1 + m : ℕ) : ℝ)) * (1 / Pus) * (1 / Prest)) *
                  (x ^ (1 + m) * x ^ (r - 1)) := by ring
            _ = _ := by rw [hpow]
        rw [hterm2]
        push_cast
        ring

/-- Stage-order B-series criterion: if `M.toTwoDerivativeButcherTableau` has stage order `p` and
quadrature order `p`, then `M.HasBSeriesOrder p` holds for all `ButcherTree`s of order `≤ p`. -/
theorem hasBSeriesOrder_of_stageOrder {s : ℕ} (M : MDRKMethod s) (p : ℕ)
    (hStage : M.toTwoDerivativeButcherTableau.HasStageOrder p)
    (hQuad : M.toTwoDerivativeButcherTableau.HasQuadratureOrder p) :
    M.HasBSeriesOrder p := by
  have hStage' : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      M.A *ᵥ (M.c ^ (k - 1)) + ((k - 1 : ℕ) : ℝ) • (M.Adot *ᵥ (M.c ^ (k - 2))) =
        (1 / (k : ℝ)) • (M.c ^ k) := by
    intro k hk1 hkp
    rw [NumericalAnalysis.TwoDerivativeButcherTableau.hasStageOrder_iff] at hStage
    ext i
    have hi := hStage i k hk1 hkp
    simp only [MDRKMethod.toTwoDerivativeButcherTableau_matrix1,
      MDRKMethod.toTwoDerivativeButcherTableau_matrix2,
      MDRKMethod.toTwoDerivativeButcherTableau_nodes] at hi
    rw [Nat.cast_sub hk1, Nat.cast_one]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [hi, div_eq_inv_mul, one_div]
  have hQuad' : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      M.b ⬝ᵥ (M.c ^ (k - 1)) + ((k - 1 : ℕ) : ℝ) * (M.bdot ⬝ᵥ (M.c ^ (k - 2))) =
        1 / (k : ℝ) := by
    intro k hk1 hkp
    rw [NumericalAnalysis.TwoDerivativeButcherTableau.hasQuadratureOrder_iff] at hQuad
    have hq := hQuad k hk1 hkp
    simp only [MDRKMethod.toTwoDerivativeButcherTableau_weights1,
      MDRKMethod.toTwoDerivativeButcherTableau_weights2,
      MDRKMethod.toTwoDerivativeButcherTableau_nodes] at hq
    rw [Nat.cast_sub hk1, Nat.cast_one]
    simp only [dotProduct, Pi.pow_apply]
    rw [hq, one_div]
  have hStg : ∀ n : ℕ, n ≤ p → ∀ t : ButcherTree, t.order = n →
      M.stageTreeWeight t = (1 / (t.density : ℝ)) • (M.c ^ t.order) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnp t htn
      cases t with
      | node ts =>
        have hk1 : 1 ≤ n := htn ▸ ButcherTree.order_pos (.node ts)
        have hsum : (ts.map ButcherTree.order).sum = n - 1 := by
          rw [ButcherTree.order_node] at htn; omega
        let P : ℝ := ((ts.map ButcherTree.density).prod : ℝ)
        have hf1 : (fun j : Fin s ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) =
            (1 / P) • (M.c ^ (n - 1)) := by
          ext j
          rw [prod_stage_eq (fun c ↦ M.stageTreeWeight c j) (M.c j) ts (fun u hu ↦ by
            have hlt : u.order < n := htn ▸ ButcherTree.order_mem_lt hu
            have hu_eq := congrFun (ih u.order hlt (hlt.le.trans hnp) u rfl) j
            simpa [Pi.smul_apply, smul_eq_mul] using hu_eq), hsum]
          simp [P, Pi.smul_apply, smul_eq_mul]
        have hf2 : (fun j : Fin s ↦
            ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) =
            (((n - 1 : ℕ) : ℝ) * (1 / P)) • (M.c ^ (n - 2)) := by
          ext j
          rw [derivProdSum_stage_eq (fun d ↦ M.stageTreeWeight d j) (M.c j) ts
            (fun u hu ↦ by
              have hlt : u.order < n := htn ▸ ButcherTree.order_mem_lt hu
              have hu_eq := congrFun (ih u.order hlt (hlt.le.trans hnp) u rfl) j
              simpa [Pi.smul_apply, smul_eq_mul] using hu_eq)
            (fun us hus w hw ↦ by
              have hlt1 : (ButcherTree.node us).order < n := htn ▸ ButcherTree.order_mem_lt hus
              have hlt2 : w.order < n := (ButcherTree.order_mem_lt hw).trans hlt1
              have hw_eq := congrFun (ih w.order hlt2 (hlt2.le.trans hnp) w rfl) j
              simpa [Pi.smul_apply, smul_eq_mul] using hw_eq),
            hsum, show n - 1 - 1 = n - 2 by omega]
          simp [P, Pi.smul_apply, smul_eq_mul]
        rw [MDRKMethod.stageTreeWeight_node, hf1, hf2, Matrix.mulVec_smul, Matrix.mulVec_smul,
          mul_comm (((n - 1 : ℕ) : ℝ)) (1 / P), ← smul_smul, ← smul_add, hStage' n hk1 hnp,
          smul_smul, htn, ButcherTree.density_node, htn, Nat.cast_mul, one_div_mul_one_div_rev]
  rw [MDRKMethod.hasBSeriesOrder_iff]
  intro t ht
  cases t with
  | node ts =>
    let n := (ButcherTree.node ts).order
    have hn1 : 1 ≤ n := ButcherTree.order_pos (.node ts)
    have hsum : (ts.map ButcherTree.order).sum = n - 1 := by
      dsimp [n]; rw [ButcherTree.order_node]; omega
    let P : ℝ := ((ts.map ButcherTree.density).prod : ℝ)
    have hf1 : (fun j : Fin s ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) =
        (1 / P) • (M.c ^ (n - 1)) := by
      ext j
      rw [prod_stage_eq (fun c ↦ M.stageTreeWeight c j) (M.c j) ts (fun u hu ↦ by
        have hlt : u.order ≤ p := (ButcherTree.order_mem_lt hu).le.trans ht
        have hu_eq := congrFun (hStg u.order hlt u rfl) j
        simpa [Pi.smul_apply, smul_eq_mul] using hu_eq), hsum]
      simp [P, Pi.smul_apply, smul_eq_mul]
    have hf2 : (fun j : Fin s ↦
        ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) =
        (((n - 1 : ℕ) : ℝ) * (1 / P)) • (M.c ^ (n - 2)) := by
      ext j
      rw [derivProdSum_stage_eq (fun d ↦ M.stageTreeWeight d j) (M.c j) ts
        (fun u hu ↦ by
          have hlt : u.order ≤ p := (ButcherTree.order_mem_lt hu).le.trans ht
          have hu_eq := congrFun (hStg u.order hlt u rfl) j
          simpa [Pi.smul_apply, smul_eq_mul] using hu_eq)
        (fun us hus w hw ↦ by
          have hlt : w.order ≤ p :=
            ((ButcherTree.order_mem_lt hw).trans (ButcherTree.order_mem_lt hus)).le.trans ht
          have hw_eq := congrFun (hStg w.order hlt w rfl) j
          simpa [Pi.smul_apply, smul_eq_mul] using hw_eq),
        hsum, show n - 1 - 1 = n - 2 by omega]
      simp [P, Pi.smul_apply, smul_eq_mul]
    rw [MDRKMethod.treeWeight_node, hf1, hf2, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, show ((n - 1 : ℕ) : ℝ) * (1 / P) * (M.bdot ⬝ᵥ M.c ^ (n - 2)) =
        (1 / P) * (((n - 1 : ℕ) : ℝ) * (M.bdot ⬝ᵥ M.c ^ (n - 2))) by ring,
      ← mul_add, hQuad' n hn1 ht, ButcherTree.density_node, show (ButcherTree.node ts).order = n
        from rfl, Nat.cast_mul, one_div_mul_one_div_rev]

/-- Three-stage sixth-order Hermite–Lobatto collocation method (`c = (0, 1/2, 1)`), providing a
rational sixth-order `MDRKMethod 3` witness (`HasBSeriesOrder 6`). -/
noncomputable def hermiteLobatto3s6p : MDRKMethod 3 where
  A := !![0, 0, 0; (101 / 480 : ℝ), (4 / 15 : ℝ), (11 / 480 : ℝ);
    (7 / 30 : ℝ), (8 / 15 : ℝ), (7 / 30 : ℝ)]
  Adot := !![0, 0, 0; (13 / 960 : ℝ), (-1 / 24 : ℝ), (-1 / 320 : ℝ);
    (1 / 60 : ℝ), 0, (-1 / 60 : ℝ)]
  b := ![(7 / 30 : ℝ), (8 / 15 : ℝ), (7 / 30 : ℝ)]
  bdot := ![(1 / 60 : ℝ), 0, (-1 / 60 : ℝ)]

private lemma hermiteLobatto3s6p_c : hermiteLobatto3s6p.c = ![0, (1 / 2 : ℝ), 1] := by
  ext i; fin_cases i <;>
    norm_num [hermiteLobatto3s6p, MDRKMethod.c_apply, Fin.sum_univ_three]

private lemma hermiteLobatto3s6p_cdot : hermiteLobatto3s6p.cdot = ![0, (-1 / 32 : ℝ), 0] := by
  ext i; fin_cases i <;>
    norm_num [hermiteLobatto3s6p, MDRKMethod.cdot_apply, Fin.sum_univ_three]

private lemma hermiteLobatto3s6p_nodes :
    hermiteLobatto3s6p.toTwoDerivativeButcherTableau.nodes = Quadrature.equidistantUnitNodes 2 := by
  rw [MDRKMethod.toTwoDerivativeButcherTableau_nodes, hermiteLobatto3s6p_c]
  ext j; fin_cases j <;> norm_num [Quadrature.equidistantUnitNodes_apply]

private lemma hermiteLobatto3s6p_A_mulVec (v : Fin 3 → ℝ) :
    hermiteLobatto3s6p.A *ᵥ v =
      ![0, (101 / 480 : ℝ) * v 0 + (4 / 15 : ℝ) * v 1 + (11 / 480 : ℝ) * v 2,
        (7 / 30 : ℝ) * v 0 + (8 / 15 : ℝ) * v 1 + (7 / 30 : ℝ) * v 2] := by
  ext i; fin_cases i <;>
    norm_num [hermiteLobatto3s6p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma hermiteLobatto3s6p_Adot_mulVec (v : Fin 3 → ℝ) :
    hermiteLobatto3s6p.Adot *ᵥ v =
      ![0, (13 / 960 : ℝ) * v 0 + (-1 / 24 : ℝ) * v 1 + (-1 / 320 : ℝ) * v 2,
        (1 / 60 : ℝ) * v 0 + (-1 / 60 : ℝ) * v 2] := by
  ext i; fin_cases i <;>
    norm_num [hermiteLobatto3s6p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma hermiteLobatto3s6p_b_dot (v : Fin 3 → ℝ) :
    hermiteLobatto3s6p.b ⬝ᵥ v =
      (7 / 30 : ℝ) * v 0 + (8 / 15 : ℝ) * v 1 + (7 / 30 : ℝ) * v 2 := by
  norm_num [hermiteLobatto3s6p, dotProduct, Fin.sum_univ_three]

private lemma hermiteLobatto3s6p_bdot_dot (v : Fin 3 → ℝ) :
    hermiteLobatto3s6p.bdot ⬝ᵥ v = (1 / 60 : ℝ) * v 0 + (-1 / 60 : ℝ) * v 2 := by
  norm_num [hermiteLobatto3s6p, dotProduct, Fin.sum_univ_three]

/-- `hermiteLobatto3s6p` has canonical two-derivative stage order `6`. -/
theorem hermiteLobatto3s6p_stageOrder_six :
    hermiteLobatto3s6p.toTwoDerivativeButcherTableau.HasStageOrder 6 := by
  rw [NumericalAnalysis.TwoDerivativeButcherTableau.hasStageOrder_iff]
  intro i m hm1 hm6
  simp only [MDRKMethod.toTwoDerivativeButcherTableau_matrix1,
    MDRKMethod.toTwoDerivativeButcherTableau_matrix2,
    MDRKMethod.toTwoDerivativeButcherTableau_nodes, hermiteLobatto3s6p_c]
  interval_cases m <;> fin_cases i <;>
    norm_num [hermiteLobatto3s6p, Fin.sum_univ_three]

/-- `hermiteLobatto3s6p` has canonical two-derivative quadrature order `6`. -/
theorem hermiteLobatto3s6p_quadOrder_six :
    hermiteLobatto3s6p.toTwoDerivativeButcherTableau.HasQuadratureOrder 6 := by
  rw [NumericalAnalysis.TwoDerivativeButcherTableau.hasQuadratureOrder_iff]
  intro m hm1 hm6
  simp only [MDRKMethod.toTwoDerivativeButcherTableau_weights1,
    MDRKMethod.toTwoDerivativeButcherTableau_weights2,
    MDRKMethod.toTwoDerivativeButcherTableau_nodes, hermiteLobatto3s6p_c]
  interval_cases m <;>
    norm_num [hermiteLobatto3s6p, Fin.sum_univ_three]

open NumericalAnalysis.TwoDerivativeButcherTableau in
/-- Exact identification of `hermiteLobatto3s6p.toTwoDerivativeButcherTableau` with the 3-node
equidistant canonical Hermite–Birkhoff collocation tableau. -/
theorem hermiteLobatto3s6p_eq_hermiteBirkhoff :
    hermiteLobatto3s6p.toTwoDerivativeButcherTableau =
      NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff
        (Quadrature.equidistantUnitNodes 2) :=
  eq_hermiteBirkhoff_of_hasStageOrder_and_hasQuadratureOrder
    hermiteLobatto3s6p_nodes (Quadrature.injective_equidistantUnitNodes 2)
    hermiteLobatto3s6p_stageOrder_six hermiteLobatto3s6p_quadOrder_six

/-- Algebraic expression for the `1 / 72` sixth-order equation (corresponding to `[τ, [[τ, τ]]] =
.node [t1, t4_3]`) with `Adot^2` in place of `A^2` in its first two terms. -/
def printedOrderSixRow7 {s : ℕ} (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ (M.c * (M.Adot *ᵥ (M.Adot *ᵥ (M.c ^ 2)))) +
    M.bdot ⬝ᵥ (M.Adot *ᵥ (M.Adot *ᵥ (M.c ^ 2))) +
    M.bdot ⬝ᵥ (M.c * (M.A *ᵥ (M.c ^ 2))) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ (M.c ^ 2))) +
    2 * (M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.Adot *ᵥ M.c)))) +
    M.bdot ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) +
    2 * (M.bdot ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c))) +
    2 * (M.bdot ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)))

/-- Printed `1 / 48` sixth-order equation (Row 9 of Appendix A). -/
def printedOrderSixRow9 {s : ℕ} (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c) * (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ ((M.A *ᵥ M.c) * (M.A *ᵥ M.c)) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ (M.A *ᵥ M.c))) +
    M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.c * M.cdot))) +
    M.bdot ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c)) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ (M.c ^ 2))) +
    M.bdot ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.A *ᵥ (M.c * M.cdot)) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.cdot)) +
    M.bdot ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) +
    M.bdot ⬝ᵥ (M.c ^ 2 * M.cdot) +
    M.bdot ⬝ᵥ (M.Adot *ᵥ M.cdot)

/-- Printed `1 / 60` sixth-order equation (Row 10 of Appendix A). -/
def printedOrderSixRow10 {s : ℕ} (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2 * (M.A *ᵥ M.c))) +
    M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2 * M.cdot)) +
    M.bdot ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c)) +
    2 * (M.b ⬝ᵥ ((M.Adot *ᵥ M.c) * (M.A *ᵥ M.c))) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 3)) +
    2 * (M.b ⬝ᵥ ((M.Adot *ᵥ M.c) * M.cdot)) +
    M.bdot ⬝ᵥ (M.c ^ 2 * M.cdot)

/-- Printed `1 / 90` sixth-order equation (Row 11 of Appendix A). -/
def printedOrderSixRow11 {s : ℕ} (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ ((M.A *ᵥ M.c) * (M.A *ᵥ (M.c ^ 2))) +
    M.bdot ⬝ᵥ (M.c * (M.A *ᵥ (M.c ^ 2))) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ (M.c ^ 2))) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 3)) +
    2 * (M.b ⬝ᵥ ((M.A *ᵥ M.c) * (M.Adot *ᵥ M.c))) +
    2 * (M.b ⬝ᵥ (M.Adot *ᵥ (M.Adot *ᵥ M.c))) +
    2 * (M.bdot ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)))

/-- Printed `1 / 180` sixth-order equation (Row 13 of Appendix A). -/
def printedOrderSixRow13 {s : ℕ} (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ ((M.A *ᵥ M.c) * (M.A *ᵥ (M.A *ᵥ M.c))) +
    M.b ⬝ᵥ ((M.A *ᵥ M.c) * (M.A *ᵥ M.cdot)) +
    M.b ⬝ᵥ ((M.A *ᵥ M.c) * (M.Adot *ᵥ M.c)) +
    M.b ⬝ᵥ ((M.Adot *ᵥ M.c) * (M.A *ᵥ M.c)) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ (M.A *ᵥ M.c))) +
    M.bdot ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c))) +
    M.b ⬝ᵥ ((M.Adot *ᵥ M.c) * M.cdot) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.cdot)) +
    M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.cdot)) +
    M.b ⬝ᵥ (M.Adot *ᵥ (M.Adot *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.c * (M.Adot *ᵥ M.c))

/-- `hermiteLobatto3s6p` satisfies all B-series order conditions through order 6
(`HasBSeriesOrder 6`), so its true elementary weight on `.node [t1, t4_3]` is `1 / 72`, whereas
`printedOrderSixRow7 hermiteLobatto3s6p` evaluates to `-10103 / 432000 ≠ 1 / 72`. -/
theorem hermiteLobatto3s6p_erratum :
    hermiteLobatto3s6p.HasBSeriesOrder 6 ∧
      hermiteLobatto3s6p.treeWeight (.node [MDRKMethod.t1, MDRKMethod.t4_3]) = 1 / 72 ∧
      printedOrderSixRow7 hermiteLobatto3s6p = -10103 / 432000 ∧
      printedOrderSixRow7 hermiteLobatto3s6p ≠ 1 / 72 := by
  have hb6 : hermiteLobatto3s6p.HasBSeriesOrder 6 :=
    hasBSeriesOrder_of_stageOrder hermiteLobatto3s6p 6
      hermiteLobatto3s6p_stageOrder_six hermiteLobatto3s6p_quadOrder_six
  have htw : hermiteLobatto3s6p.treeWeight (.node [MDRKMethod.t1, MDRKMethod.t4_3]) = 1 / 72 := by
    have h := MDRKMethod.hasBSeriesOrder_iff.mp hb6
      (.node [MDRKMethod.t1, MDRKMethod.t4_3]) (by simp)
    simpa using h
  have hpr : printedOrderSixRow7 hermiteLobatto3s6p = -10103 / 432000 := by
    simp only [printedOrderSixRow7, hermiteLobatto3s6p_A_mulVec, hermiteLobatto3s6p_Adot_mulVec,
      hermiteLobatto3s6p_b_dot, hermiteLobatto3s6p_bdot_dot, hermiteLobatto3s6p_c,
      Pi.mul_apply, Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hb6, htw, hpr, by rw [hpr]; norm_num⟩

/-- Refutation of printed sixth-order Rows 9, 10, 11, and 13 on the verified sixth-order witness
`hermiteLobatto3s6p`. -/
theorem hermiteLobatto3s6p_additional_p6_errata :
    (printedOrderSixRow9 hermiteLobatto3s6p = 247 / 6400 ∧
        printedOrderSixRow9 hermiteLobatto3s6p ≠ 1 / 48) ∧
      (printedOrderSixRow10 hermiteLobatto3s6p = 43 / 2400 ∧
        printedOrderSixRow10 hermiteLobatto3s6p ≠ 1 / 60) ∧
      (printedOrderSixRow11 hermiteLobatto3s6p = 37 / 1440 ∧
        printedOrderSixRow11 hermiteLobatto3s6p ≠ 1 / 90) ∧
      (printedOrderSixRow13 hermiteLobatto3s6p = 97 / 7200 ∧
        printedOrderSixRow13 hermiteLobatto3s6p ≠ 1 / 180) := by
  have h9 : printedOrderSixRow9 hermiteLobatto3s6p = 247 / 6400 := by
    simp only [printedOrderSixRow9, hermiteLobatto3s6p_A_mulVec, hermiteLobatto3s6p_Adot_mulVec,
      hermiteLobatto3s6p_b_dot, hermiteLobatto3s6p_bdot_dot, hermiteLobatto3s6p_c,
      hermiteLobatto3s6p_cdot, Pi.mul_apply, Pi.pow_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h10 : printedOrderSixRow10 hermiteLobatto3s6p = 43 / 2400 := by
    simp only [printedOrderSixRow10, hermiteLobatto3s6p_A_mulVec, hermiteLobatto3s6p_Adot_mulVec,
      hermiteLobatto3s6p_b_dot, hermiteLobatto3s6p_bdot_dot, hermiteLobatto3s6p_c,
      hermiteLobatto3s6p_cdot, Pi.mul_apply, Pi.pow_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h11 : printedOrderSixRow11 hermiteLobatto3s6p = 37 / 1440 := by
    simp only [printedOrderSixRow11, hermiteLobatto3s6p_A_mulVec, hermiteLobatto3s6p_Adot_mulVec,
      hermiteLobatto3s6p_b_dot, hermiteLobatto3s6p_bdot_dot, hermiteLobatto3s6p_c,
      Pi.mul_apply, Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h13 : printedOrderSixRow13 hermiteLobatto3s6p = 97 / 7200 := by
    simp only [printedOrderSixRow13, hermiteLobatto3s6p_A_mulVec, hermiteLobatto3s6p_Adot_mulVec,
      hermiteLobatto3s6p_b_dot, hermiteLobatto3s6p_bdot_dot, hermiteLobatto3s6p_c,
      hermiteLobatto3s6p_cdot, Pi.mul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨⟨h9, by rw [h9]; norm_num⟩, ⟨h10, by rw [h10]; norm_num⟩,
    ⟨h11, by rw [h11]; norm_num⟩, ⟨h13, by rw [h13]; norm_num⟩⟩

private def treeSig : ButcherTree → ℕ × ℕ × ℕ × ℕ
  | .node ts =>
    let cs := ts.map treeSig
    (1 + (cs.map (fun x ↦ x.1)).sum,
      (1 + (cs.map (fun x ↦ x.1)).sum) * (cs.map (fun x ↦ x.2.1)).prod,
      (cs.map (fun x ↦ x.2.2.1 + x.1 * x.2.1)).sum,
      (cs.map (fun x ↦ x.2.2.2 + x.2.1 + 2)).prod)

private lemma treeSig_eq_of_isTreeIso :
    ∀ {t u : ButcherTree}, t.IsTreeIso u → treeSig t = treeSig u := by
  suffices h : ∀ (n : ℕ) (t u : ButcherTree), sizeOf t = n →
      t.IsTreeIso u → treeSig t = treeSig u from
    fun {t u} hu ↦ h _ t u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t u hsz hiso
    cases hiso with
    | @node ts us ws hp hf =>
      have hws : ∀ w ∈ ws, sizeOf w < n := fun w hw ↦ by
        have hmem : w ∈ ts := hp.symm.subset hw
        have hlt1 := List.sizeOf_lt_of_mem hmem
        have hlt2 : sizeOf ts < sizeOf (ButcherTree.node ts) := by simp_wf
        omega
      have hmap : ws.map treeSig = us.map treeSig := by
        clear hp hsz
        induction hf with
        | nil => rfl
        | @cons a b as bs hab _ ihr =>
          simp only [List.map_cons]
          rw [ih (sizeOf a) (hws a List.mem_cons_self) a b rfl hab,
            ihr (fun w hw ↦ hws w (List.mem_cons_of_mem a hw))]
      have hperm : (ts.map treeSig).Perm (us.map treeSig) := hmap ▸ hp.map treeSig
      simp only [treeSig]
      rw [(hperm.map (fun x ↦ x.1)).sum_eq, (hperm.map (fun x ↦ x.2.1)).prod_eq,
        (hperm.map (fun x ↦ x.2.2.1 + x.1 * x.2.1)).sum_eq,
        (hperm.map (fun x ↦ x.2.2.2 + x.2.1 + 2)).prod_eq]

/-- Representative list of all 20 pairwise non-isomorphic unordered rooted trees of order 6. -/
def orderSixRootedTrees : List ButcherTree :=
  let t1 : ButcherTree := .node []
  let t2 : ButcherTree := .node [t1]
  let t3_1 : ButcherTree := .node [t1, t1]
  let t3_2 : ButcherTree := .node [t2]
  let t4_1 : ButcherTree := .node [t1, t1, t1]
  let t4_2 : ButcherTree := .node [t1, t2]
  let t4_3 : ButcherTree := .node [t3_1]
  let t4_4 : ButcherTree := .node [t3_2]
  [ .node [t1, t1, t1, t1, t1],
    .node [t1, t1, t1, t2],
    .node [t1, t1, t3_1],
    .node [t1, t1, t3_2],
    .node [t1, t2, t2],
    .node [t1, t4_1],
    .node [t1, t4_2],
    .node [t1, t4_3],
    .node [t1, t4_4],
    .node [t2, t3_1],
    .node [t2, t3_2],
    .node [.node [t1, t1, t1, t1]],
    .node [.node [t1, t1, t2]],
    .node [.node [t1, t3_1]],
    .node [.node [t1, t3_2]],
    .node [.node [t2, t2]],
    .node [.node [t4_1]],
    .node [.node [t4_2]],
    .node [.node [t4_3]],
    .node [.node [t4_4]] ]

/-- `orderSixRootedTrees` contains 20 `ButcherTree`s, every one in `ButcherTree.treesOfOrder 6`
of order 6, and no two are isomorphic under `ButcherTree.IsTreeIso`. -/
theorem orderSixRootedTrees_card_eq_twenty :
    orderSixRootedTrees.length = 20 ∧
      (∀ t ∈ orderSixRootedTrees, t ∈ ButcherTree.treesOfOrder 6 ∧ t.order = 6) ∧
      orderSixRootedTrees.Pairwise (fun t u ↦ ¬ t.IsTreeIso u) := by
  have hord : ∀ t ∈ orderSixRootedTrees, t.order = 6 := by
    simp [orderSixRootedTrees]
  refine ⟨by decide, fun t ht ↦ ⟨ButcherTree.mem_treesOfOrder_iff.mpr (hord t ht), hord t ht⟩,
    ?_⟩
  have hmap : orderSixRootedTrees.map treeSig =
      [(6, 6, 5, 1024), (6, 12, 8, 512), (6, 18, 13, 336), (6, 36, 25, 256),
       (6, 24, 11, 256), (6, 24, 20, 280), (6, 48, 39, 168), (6, 72, 60, 140),
       (6, 144, 120, 168), (6, 36, 16, 168), (6, 72, 28, 128), (6, 30, 29, 263),
       (6, 60, 57, 140), (6, 90, 87, 101), (6, 180, 174, 96), (6, 120, 110, 86),
       (6, 120, 119, 92), (6, 240, 238, 84), (6, 360, 359, 97), (6, 720, 719, 164)] := by
    simp [orderSixRootedTrees, treeSig]
  have hnd : (orderSixRootedTrees.map treeSig).Nodup := by
    rw [hmap]
    decide
  rw [List.Nodup, List.pairwise_map] at hnd
  exact hnd.imp fun hne hiso ↦ hne (treeSig_eq_of_isTreeIso hiso)

end AppendixAErrata

end Papers.arxiv_2412_15142
