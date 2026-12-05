module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Papers.arxiv_2409_19244.InvariantReduction

import Mathlib.Algebra.Field.GeomSum

/-!
# Constant-Coefficient Tenth-Order Recurrences and Literature Specializations

This module formalizes Section 3 (`\label{I3}`, Subsection 3.1 `\label{a=-1p}`,
and Subsection 3.2 `\label{shift1}`--`\label{shift2'}` and the four Sanbo--Elsayed cases) of
`arXiv:2409.19244v1`.

## Main declarations

- `Papers.arxiv_2409_19244.constAffineFactor`: affine-geometric factor
  $A^m + B P \sum_{j=0}^{m-1} A^j$ governing denominator evolution along constant-coefficient
  orbits.
- `Papers.arxiv_2409_19244.constTenthSol_denom_parity_iff`,
  `Papers.arxiv_2409_19244.constTenthSol_denom_forall_iff`,
  `Papers.arxiv_2409_19244.constTenthSol_denom_forall_one_iff`,
  `Papers.arxiv_2409_19244.constTenthSol_denom_forall_ne_one_iff`,
  `Papers.arxiv_2409_19244.constTenthSol_denom_forall_neg_one_iff` (and their unshifted
  counterparts `unshiftedConstSol_denom_*`): exact characterizations of global denominator
  non-vanishing solely in terms of initial five-lag products.
- `Papers.arxiv_2409_19244.constTenthSol_closedForm_sum`: constant-coefficient formula
  `\eqref{I3}` derived from `\eqref{anbn}`.
- `Papers.arxiv_2409_19244.constTenthSol_eq_prod_one`,
  `Papers.arxiv_2409_19244.constTenthSol_eq_prod_ne_one`,
  `Papers.arxiv_2409_19244.constTenthSol_eq_prod_one_of_init`,
  `Papers.arxiv_2409_19244.constTenthSol_eq_prod_ne_one_of_init`: closed-form solution
  `\eqref{sol1}` for $A = 1$ and $A \ne 1$.
- `Papers.arxiv_2409_19244.constTenthSol_neg_one_eq_prod`,
  `Papers.arxiv_2409_19244.constTenthSol_neg_one_cases`: Subsection 3.1 explicit parity and
  index-pair formulas `\eqref{a=-1p}` for $A = -1$.
- `Papers.arxiv_2409_19244.unshiftedConstSol_eq_prod_one`,
  `Papers.arxiv_2409_19244.unshiftedConstSol_eq_prod_ne_one`,
  `Papers.arxiv_2409_19244.indexChange_nine_sub`,
  `Papers.arxiv_2409_19244.unshiftedConstSol_sub_eq_prod_one`,
  `Papers.arxiv_2409_19244.unshiftedConstSol_sub_eq_prod_ne_one`,
  `Papers.arxiv_2409_19244.unshiftedTenthSeq_const_eq_prod_one`,
  `Papers.arxiv_2409_19244.unshiftedTenthSeq_const_eq_prod_ne_one`: Subsection 3.2
  initial-value reversed-shift formulas `\eqref{shift1}`--`\eqref{shift2'}` and direct
  `unshiftedTenthSeq` closed-form formulas.
- `Papers.arxiv_2409_19244.sanboElsayed_one_one`, `sanboElsayed_one_neg_one`,
  `sanboElsayed_neg_one_one`, `sanboElsayed_neg_one_neg_one` and concrete witnesses
  `sanboElsayed_*_witness`: all four constant-sign cases $(A, B) \in \{(\pm 1, \pm 1)\}$
  matching Section 3.2.1–3.2.4.

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`,
Section 3, lines 269–393):
- `\eqref{I3}`, `\eqref{sol1}`: `constTenthSol_closedForm_sum`, `constTenthSol_eq_prod_one`,
  `constTenthSol_eq_prod_ne_one`.
- `\eqref{a=-1p}`: `constTenthSol_neg_one_eq_prod`, `constTenthSol_neg_one_cases`, and the five
  explicit index-pair corollaries.
- `\eqref{change}`: `indexChange_nine_sub`.
- `\eqref{shift1}`, `\eqref{shift2}`, `\eqref{shift1'}`, `\eqref{shift2'}` and
  Sections 3.2.1–3.2.4: `unshiftedConstSol_*` and `sanboElsayed_*`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_19244

open Finset

/-! ### 1. Constant-coefficient closed-form formulas (`\eqref{I3}`, `\eqref{sol1}`) -/

section ConstantCoeffClosedForm

/-- Affine-geometric factor $A^m + B P \sum_{j=0}^{m-1} A^j$ governing the evolution of
five-lag products and denominators along constant-coefficient tenth-order orbits. -/
noncomputable def constAffineFactor (A B P : ℝ) (m : ℕ) : ℝ :=
  A ^ m + B * P * ∑ j ∈ range m, A ^ j

/-- Definitional unfolding of `constAffineFactor`. -/
theorem constAffineFactor_def (A B P : ℝ) (m : ℕ) :
    constAffineFactor A B P m = A ^ m + B * P * ∑ j ∈ range m, A ^ j := by rfl

@[simp, grind =] theorem constAffineFactor_apply (A B P : ℝ) (m : ℕ) :
    constAffineFactor A B P m = A ^ m + B * P * ∑ j ∈ range m, A ^ j := by rfl

/-- Base value `constAffineFactor A B P 0 = 1`. -/
theorem constAffineFactor_zero (A B P : ℝ) : constAffineFactor A B P 0 = 1 := by
  simp [constAffineFactor_apply]

/-- One-step affine recurrence
`constAffineFactor A B P (m + 1) = A * constAffineFactor A B P m + B * P`. -/
theorem constAffineFactor_succ (A B P : ℝ) (m : ℕ) :
    constAffineFactor A B P (m + 1) = A * constAffineFactor A B P m + B * P := by
  simp only [constAffineFactor_apply, pow_succ', Finset.sum_range_succ']
  simp only [pow_zero, mul_one, mul_add, Finset.mul_sum]
  have hsum : ∑ i ∈ range m, B * P * (A * A ^ i) = ∑ i ∈ range m, A * (B * P * A ^ i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Evaluation of `constAffineFactor` at $A = 1$. -/
theorem constAffineFactor_one_eq (B P : ℝ) (m : ℕ) :
    constAffineFactor 1 B P m = 1 + B * (m : ℝ) * P := by
  simp only [constAffineFactor_apply, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  ring

/-- Geometric closed form of `constAffineFactor` for $A \ne 1$. -/
theorem constAffineFactor_ne_one_eq {A : ℝ} (hA : A ≠ 1) (B P : ℝ) (m : ℕ) :
    constAffineFactor A B P m = A ^ m + B * (1 - A ^ m) / (1 - A) * P := by
  simp only [constAffineFactor_apply, geom_sum_eq hA m]
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  have hA1 : A - 1 ≠ 0 := sub_ne_zero.mpr hA
  field_simp [h1A, hA1]
  ring

/-- Parity evaluation of `constAffineFactor` at $A = -1$. -/
theorem constAffineFactor_neg_one_even_odd (B P : ℝ) (m : ℕ) :
    constAffineFactor (-1) B P m = if Even m then 1 else -1 + B * P := by
  induction m with
  | zero => rw [constAffineFactor_zero]; simp
  | succ m ih =>
    rw [constAffineFactor_succ, ih]
    rcases Nat.even_or_odd m with hm | hm
    · have hsucc : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp only [hm, ↓reduceIte, hsucc]
      ring
    · have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hm
      have hsucc : Even (m + 1) := Nat.even_add_one.mpr hne
      simp only [hne, ↓reduceIte, hsucc]
      ring

private lemma fiveLagProd_even_odd_const {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) (j : ℕ)
    (hdenom : ∀ m : ℕ, A + B * fiveLagProd x (2 * m + j) ≠ 0) (m : ℕ) :
    constAffineFactor A B (fiveLagProd x j) m ≠ 0 ∧
      fiveLagProd x (2 * m + j) =
        fiveLagProd x j / constAffineFactor A B (fiveLagProd x j) m := by
  have hx_sol := isShiftedTenthSol_const_iff_isDelaySolution.mpr hx
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, constAffineFactor_zero, div_one]
    exact ⟨one_ne_zero, trivial⟩
  | succ m ih =>
    obtain ⟨hGm_ne, hPm_eq⟩ := ih
    have hstep : 2 * (m + 1) + j = (2 * m + j) + 2 := by omega
    have hden_ne : A + B * fiveLagProd x (2 * m + j) ≠ 0 := hdenom m
    have hsucc_eq : constAffineFactor A B (fiveLagProd x j) (m + 1) =
        constAffineFactor A B (fiveLagProd x j) m * (A + B * fiveLagProd x (2 * m + j)) := by
      rw [constAffineFactor_succ, hPm_eq]
      field_simp [hGm_ne]
    have hG_succ_ne : constAffineFactor A B (fiveLagProd x j) (m + 1) ≠ 0 := by
      rw [hsucc_eq]; exact mul_ne_zero hGm_ne hden_ne
    refine ⟨hG_succ_ne, ?_⟩
    rw [hstep, fiveLagProd_add_two hx_sol (2 * m + j), hsucc_eq, hPm_eq, div_div]

private lemma fiveLagProd_even_odd_const_of_init {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) (r : ℕ)
    (hinit : ∀ m : ℕ, constAffineFactor A B (fiveLagProd x r) (m + 1) ≠ 0) (m : ℕ) :
    fiveLagProd x (2 * m + r) = fiveLagProd x r / constAffineFactor A B (fiveLagProd x r) m ∧
      A + B * fiveLagProd x (2 * m + r) =
        constAffineFactor A B (fiveLagProd x r) (m + 1) /
          constAffineFactor A B (fiveLagProd x r) m := by
  have hx_sol := isShiftedTenthSol_const_iff_isDelaySolution.mpr hx
  have hG : ∀ k : ℕ, constAffineFactor A B (fiveLagProd x r) k ≠ 0 := by
    intro k
    cases k with
    | zero => rw [constAffineFactor_zero]; exact one_ne_zero
    | succ k => exact hinit k
  induction m with
  | zero =>
    refine ⟨by rw [Nat.mul_zero, Nat.zero_add, constAffineFactor_zero, div_one], ?_⟩
    rw [Nat.mul_zero, Nat.zero_add, constAffineFactor_succ, constAffineFactor_zero, mul_one,
      div_one]
  | succ m ih =>
    obtain ⟨hPm_eq, hden_eq⟩ := ih
    have hstep : 2 * (m + 1) + r = (2 * m + r) + 2 := by omega
    have hGm : constAffineFactor A B (fiveLagProd x r) m ≠ 0 := hG m
    have hGm1 : constAffineFactor A B (fiveLagProd x r) (m + 1) ≠ 0 := hG (m + 1)
    have hPsucc : fiveLagProd x (2 * (m + 1) + r) =
        fiveLagProd x r / constAffineFactor A B (fiveLagProd x r) (m + 1) := by
      rw [hstep, fiveLagProd_add_two hx_sol (2 * m + r), hden_eq, hPm_eq]
      field_simp [hGm, hGm1]
    refine ⟨hPsucc, ?_⟩
    rw [constAffineFactor_succ A B (fiveLagProd x r) (m + 1), hPsucc]
    field_simp [hGm1]

/-- Parity-wise characterization of denominator non-vanishing along `2 * m + r` solely in terms
of the initial five-lag product `fiveLagProd x r`. -/
theorem constTenthSol_denom_parity_iff {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) (r : ℕ) :
    (∀ m : ℕ, A + B * fiveLagProd x (2 * m + r) ≠ 0) ↔
      ∀ m : ℕ, constAffineFactor A B (fiveLagProd x r) (m + 1) ≠ 0 := by
  refine ⟨fun hdenom m ↦ (fiveLagProd_even_odd_const hx r hdenom (m + 1)).1, fun hinit m ↦ ?_⟩
  rw [(fiveLagProd_even_odd_const_of_init hx r hinit m).2]
  have hGm : constAffineFactor A B (fiveLagProd x r) m ≠ 0 := by
    cases m with
    | zero => rw [constAffineFactor_zero]; exact one_ne_zero
    | succ m => exact hinit m
  exact div_ne_zero (hinit m) hGm

/-- Global characterization of denominator non-vanishing along a constant-coefficient shifted
solution solely in terms of the two initial five-lag products `fiveLagProd x 0` and
`fiveLagProd x 1`. -/
theorem constTenthSol_denom_forall_iff {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) :
    (∀ n : ℕ, A + B * fiveLagProd x n ≠ 0) ↔
      (∀ m : ℕ, constAffineFactor A B (fiveLagProd x 0) (m + 1) ≠ 0) ∧
      (∀ m : ℕ, constAffineFactor A B (fiveLagProd x 1) (m + 1) ≠ 0) := by
  rw [← constTenthSol_denom_parity_iff hx 0, ← constTenthSol_denom_parity_iff hx 1]
  refine ⟨fun h ↦ ⟨fun m ↦ h (2 * m + 0), fun m ↦ h (2 * m + 1)⟩, fun ⟨h0, h1⟩ n ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have heq : 2 * (n / 2) + 0 = n := by omega
    simpa only [heq] using h0 (n / 2)
  · have heq : 2 * (n / 2) + 1 = n := by omega
    simpa only [heq] using h1 (n / 2)

/-- Initial-value characterization of global denominator non-vanishing for $A = 1$. -/
theorem constTenthSol_denom_forall_one_iff {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp 1 B) x) :
    (∀ n : ℕ, 1 + B * fiveLagProd x n ≠ 0) ↔
      (∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProd x 0 ≠ 0) ∧
      (∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProd x 1 ≠ 0) := by
  rw [constTenthSol_denom_forall_iff hx]
  simp only [constAffineFactor_one_eq]

/-- Initial-value characterization of global denominator non-vanishing for $A \ne 1$. -/
theorem constTenthSol_denom_forall_ne_one_iff {A B : ℝ} (hA : A ≠ 1) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) :
    (∀ n : ℕ, A + B * fiveLagProd x n ≠ 0) ↔
      (∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) * fiveLagProd x 0 ≠ 0) ∧
      (∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) * fiveLagProd x 1 ≠ 0) := by
  rw [constTenthSol_denom_forall_iff hx]
  simp only [constAffineFactor_ne_one_eq hA]

/-- Initial-value characterization of global denominator non-vanishing for $A = -1$: non-vanishing
at all $n \in \mathbb{N}$ is equivalent to the two initial inequalities
$-1 + B P_0 \ne 0$ and $-1 + B P_1 \ne 0$. -/
theorem constTenthSol_denom_forall_neg_one_iff {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x) :
    (∀ n : ℕ, -1 + B * fiveLagProd x n ≠ 0) ↔
      -1 + B * fiveLagProd x 0 ≠ 0 ∧ -1 + B * fiveLagProd x 1 ≠ 0 := by
  rw [constTenthSol_denom_forall_iff hx]
  have hsingle : ∀ P : ℝ,
      (∀ m : ℕ, constAffineFactor (-1) B P (m + 1) ≠ 0) ↔ -1 + B * P ≠ 0 := fun P ↦ by
    refine ⟨fun h ↦ ?_, fun hP m ↦ ?_⟩
    · have h0 := h 0
      rw [constAffineFactor_neg_one_even_odd] at h0
      simpa [show ¬ Even (1 : ℕ) by decide] using h0
    · rw [constAffineFactor_neg_one_even_odd]
      split_ifs
      · exact one_ne_zero
      · exact hP
  rw [hsingle, hsingle]

/-- **Equation `\eqref{I3}`** derived from the general closed-form solution `\eqref{anbn}` under
constant coefficients $A_n = A$, $B_n = B$ and nonzero initial terms. -/
theorem constTenthSol_closedForm_sum {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hinit : ∀ i < 10, x i ≠ 0) (hdenom : ∀ n : ℕ, A + B * fiveLagProd x n ≠ 0)
    (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (A ^ (5 * s + k / 2) + B * fiveLagProd x (k % 2) * ∑ j ∈ range (5 * s + k / 2), A ^ j) /
        (A ^ (5 * s + 1 + k / 2) +
          B * fiveLagProd x (k % 2) * ∑ j ∈ range (5 * s + 1 + k / 2), A ^ j) := by
  have hx_sol := isShiftedTenthSol_const_iff_isDelaySolution.mpr hx
  rw [shiftedTenthSol_closedForm_div hx_sol hinit hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hsum : ∀ m : ℕ,
      (∏ _t ∈ range m, A) +
        ∑ i ∈ range m, B * fiveLagProd x (k % 2) * ∏ _k₂ ∈ Ico (i + 1) m, A =
      A ^ m + B * fiveLagProd x (k % 2) * ∑ j ∈ range m, A ^ j := fun m ↦ by
    rw [Finset.prod_const, Finset.card_range, Finset.mul_sum]
    congr 1
    have hreindex :
        (∑ i ∈ range m, B * fiveLagProd x (k % 2) * ∏ _k₂ ∈ Ico (i + 1) m, A) =
        ∑ i ∈ range m, B * fiveLagProd x (k % 2) * A ^ (m - 1 - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < m := Finset.mem_range.mp hi
      rw [Finset.prod_const, Nat.card_Ico]
      have hexp : m - (i + 1) = m - 1 - i := by omega
      rw [hexp]
    rw [hreindex, ← Finset.sum_range_reflect (fun j ↦ B * fiveLagProd x (k % 2) * A ^ j) m]
  rw [hsum (5 * s + k / 2), hsum (5 * s + 1 + k / 2)]

private theorem constTenthSol_eq_prod_factor_parity {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) (n k : ℕ)
    (hinit : ∀ m : ℕ, constAffineFactor A B (fiveLagProd x (k % 2)) (m + 1) ≠ 0) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        constAffineFactor A B (fiveLagProd x (k % 2)) (5 * s + k / 2) /
        constAffineFactor A B (fiveLagProd x (k % 2)) (5 * s + 1 + k / 2) := by
  have hx_sol := isShiftedTenthSol_const_iff_isDelaySolution.mpr hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 10 * (n + 1) + k = (10 * n + k) + 10 := by omega
    have hidx : 10 * n + k = 2 * (5 * n + k / 2) + k % 2 := by omega
    have hden_eq := (fiveLagProd_even_odd_const_of_init hx (k % 2) hinit (5 * n + k / 2)).2
    have hsucc : 5 * n + 1 + k / 2 = (5 * n + k / 2) + 1 := by omega
    have hrec : x ((10 * n + k) + 10) =
        x (10 * n + k) *
          (constAffineFactor A B (fiveLagProd x (k % 2)) (5 * n + k / 2) /
            constAffineFactor A B (fiveLagProd x (k % 2)) (5 * n + 1 + k / 2)) := by
      rw [hx_sol.apply (10 * n + k), hidx, hden_eq, hsucc, div_div_eq_mul_div, mul_div_assoc]
    rw [hstep, hrec, ih, Finset.prod_range_succ]
    ring

private theorem constTenthSol_eq_prod_factor {A B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hdenom : ∀ n : ℕ, A + B * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        constAffineFactor A B (fiveLagProd x (k % 2)) (5 * s + k / 2) /
        constAffineFactor A B (fiveLagProd x (k % 2)) (5 * s + 1 + k / 2) :=
  constTenthSol_eq_prod_factor_parity hx n k
    ((constTenthSol_denom_parity_iff hx (k % 2)).mp fun m ↦ hdenom (2 * m + k % 2))

/-- **Closed-form solution `\eqref{sol1}` ($A = 1$) from initial values**: for any solution of
$x_{n+10} = \frac{x_n}{1 + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}}$ whose initial-value
denominators $1 + B (m + 1) P_{k \bmod 2}$ are nonzero for all $m \in \mathbb{N}$, $x_{10n+k}$
equals the rational product formula. -/
theorem constTenthSol_eq_prod_one_of_init {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp 1 B) x) (n k : ℕ)
    (hinit : ∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProd x (k % 2) ≠ 0) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (1 + B * ((5 * s + k / 2 : ℕ) : ℝ) * fiveLagProd x (k % 2)) /
        (1 + B * ((5 * s + k / 2 + 1 : ℕ) : ℝ) * fiveLagProd x (k % 2)) := by
  have hinit' : ∀ m : ℕ, constAffineFactor 1 B (fiveLagProd x (k % 2)) (m + 1) ≠ 0 := by
    intro m; rw [constAffineFactor_one_eq]; exact hinit m
  rw [constTenthSol_eq_prod_factor_parity hx n k hinit']
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h1 : 5 * s + 1 + k / 2 = 5 * s + k / 2 + 1 := by omega
  rw [h1, constAffineFactor_one_eq, constAffineFactor_one_eq]

/-- **Closed-form solution `\eqref{sol1}` ($A \ne 1$) from initial values**: for any solution of
$x_{n+10} = \frac{x_n}{A + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}}$ with $A \ne 1$ whose
initial-value geometric denominators are nonzero for all $m \in \mathbb{N}$, $x_{10n+k}$ equals
the geometric rational product formula. -/
theorem constTenthSol_eq_prod_ne_one_of_init {A B : ℝ} (hA : A ≠ 1) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x) (n k : ℕ)
    (hinit : ∀ m : ℕ,
      A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) * fiveLagProd x (k % 2) ≠ 0) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (A ^ (5 * s + k / 2) +
          B * (1 - A ^ (5 * s + k / 2)) / (1 - A) * fiveLagProd x (k % 2)) /
        (A ^ (5 * s + 1 + k / 2) +
          B * (1 - A ^ (5 * s + 1 + k / 2)) / (1 - A) * fiveLagProd x (k % 2)) := by
  have hinit' : ∀ m : ℕ, constAffineFactor A B (fiveLagProd x (k % 2)) (m + 1) ≠ 0 := by
    intro m; rw [constAffineFactor_ne_one_eq hA]; exact hinit m
  rw [constTenthSol_eq_prod_factor_parity hx n k hinit']
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [constAffineFactor_ne_one_eq hA, constAffineFactor_ne_one_eq hA]

/-- **Closed-form solution `\eqref{sol1}` ($A = 1$)**: for any solution of
$x_{n+10} = \frac{x_n}{1 + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}}$ with non-vanishing
denominators, $x_{10n+k}$ equals the rational product formula for all $n, k \in \mathbb{N}$. -/
theorem constTenthSol_eq_prod_one {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp 1 B) x)
    (hdenom : ∀ n : ℕ, 1 + B * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (1 + B * ((5 * s + k / 2 : ℕ) : ℝ) * fiveLagProd x (k % 2)) /
        (1 + B * ((5 * s + k / 2 + 1 : ℕ) : ℝ) * fiveLagProd x (k % 2)) := by
  rw [constTenthSol_eq_prod_factor hx hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h1 : 5 * s + 1 + k / 2 = 5 * s + k / 2 + 1 := by omega
  rw [h1, constAffineFactor_one_eq, constAffineFactor_one_eq]

/-- **Closed-form solution `\eqref{sol1}` ($A \ne 1$)**: for any solution of
$x_{n+10} = \frac{x_n}{A + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}}$ with $A \ne 1$ and
non-vanishing denominators, $x_{10n+k}$ equals the geometric rational product formula for all
$n, k \in \mathbb{N}$. -/
theorem constTenthSol_eq_prod_ne_one {A B : ℝ} (hA : A ≠ 1) {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp A B) x)
    (hdenom : ∀ n : ℕ, A + B * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (A ^ (5 * s + k / 2) +
          B * (1 - A ^ (5 * s + k / 2)) / (1 - A) * fiveLagProd x (k % 2)) /
        (A ^ (5 * s + 1 + k / 2) +
          B * (1 - A ^ (5 * s + 1 + k / 2)) / (1 - A) * fiveLagProd x (k % 2)) := by
  rw [constTenthSol_eq_prod_factor hx hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [constAffineFactor_ne_one_eq hA, constAffineFactor_ne_one_eq hA]

end ConstantCoeffClosedForm

/-! ### 2. The case $A = -1$ (`\eqref{a=-1p}`) -/

section CaseANegOne

/-- For $A = -1$, non-vanishing of the two initial denominators $-1 + B P_0 \ne 0$ and
$-1 + B P_1 \ne 0$ implies that every denominator $-1 + B P_n$ ($n \in \mathbb{N}$) is
nonzero. -/
theorem neg_one_denom_forall_of_init {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) :
    ∀ n : ℕ, -1 + B * fiveLagProd x n ≠ 0 :=
  (constTenthSol_denom_forall_neg_one_iff hx).mpr ⟨h0, h1⟩

private lemma neg_one_pow_five_mul (s : ℕ) : (-1 : ℝ) ^ (5 * s) = (-1 : ℝ) ^ s := by
  have h5 : (-1 : ℝ) ^ 5 = -1 := by norm_num
  rw [pow_mul, h5]

private lemma neg_one_factor_rewrite (B P : ℝ) (s m : ℕ) :
    ((-1 : ℝ) ^ (5 * s + m) + B * (1 - (-1 : ℝ) ^ (5 * s + m)) / (1 - (-1 : ℝ)) * P) /
      ((-1 : ℝ) ^ (5 * s + 1 + m) +
        B * (1 - (-1 : ℝ) ^ (5 * s + 1 + m)) / (1 - (-1 : ℝ)) * P) =
    ((-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m - (-1 : ℝ) ^ s) / 2 * P) /
      (-(-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m + (-1 : ℝ) ^ s) / 2 * P) := by
  have hm_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hm_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h2 : 5 * s + 1 + m = (5 * s + m) + 1 := by omega
  rw [h2, pow_add (-1 : ℝ) (5 * s + m) 1, pow_add (-1 : ℝ) (5 * s) m, pow_one,
    neg_one_pow_five_mul]
  have hnum : (-1 : ℝ) ^ m *
      ((-1 : ℝ) ^ s * (-1 : ℝ) ^ m + B * (1 - (-1 : ℝ) ^ s * (-1 : ℝ) ^ m) / (1 - -1) * P) =
      (-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m - (-1 : ℝ) ^ s) / 2 * P := by
    have : (1 - (-1 : ℝ)) = 2 := by norm_num
    rw [this]
    calc (-1 : ℝ) ^ m *
          ((-1 : ℝ) ^ s * (-1 : ℝ) ^ m + B * (1 - (-1 : ℝ) ^ s * (-1 : ℝ) ^ m) / 2 * P)
        = (-1 : ℝ) ^ s * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) +
            B * ((-1 : ℝ) ^ m - (-1 : ℝ) ^ s * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m)) / 2 * P := by ring
      _ = (-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m - (-1 : ℝ) ^ s) / 2 * P := by rw [hm_sq]; ring
  have hden : (-1 : ℝ) ^ m *
      ((-1 : ℝ) ^ s * (-1 : ℝ) ^ m * -1 +
        B * (1 - (-1 : ℝ) ^ s * (-1 : ℝ) ^ m * -1) / (1 - -1) * P) =
      -(-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m + (-1 : ℝ) ^ s) / 2 * P := by
    have : (1 - (-1 : ℝ)) = 2 := by norm_num
    rw [this]
    calc (-1 : ℝ) ^ m *
          ((-1 : ℝ) ^ s * (-1 : ℝ) ^ m * -1 +
            B * (1 - (-1 : ℝ) ^ s * (-1 : ℝ) ^ m * -1) / 2 * P)
        = -((-1 : ℝ) ^ s * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m)) +
            B * ((-1 : ℝ) ^ m + (-1 : ℝ) ^ s * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m)) / 2 * P := by ring
      _ = -(-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ m + (-1 : ℝ) ^ s) / 2 * P := by rw [hm_sq]; ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ hm_ne]

/-- **Subsection 3.1 product formula (`L285`)** for $A = -1$. -/
theorem constTenthSol_neg_one_eq_prod {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        ((-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ (k / 2) - (-1 : ℝ) ^ s) / 2 * fiveLagProd x (k % 2)) /
        (-(-1 : ℝ) ^ s + B * ((-1 : ℝ) ^ (k / 2) + (-1 : ℝ) ^ s) / 2 * fiveLagProd x (k % 2)) := by
  have hdenom := neg_one_denom_forall_of_init hx h0 h1
  rw [constTenthSol_eq_prod_ne_one (by norm_num) hx hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  exact neg_one_factor_rewrite B (fiveLagProd x (k % 2)) s (k / 2)

/-- **Subsection 3.1 explicit parity cases (`\eqref{a=-1p}`)** for $A = -1$: for even $n$,
$x_{10n+k} = x_k$; for odd $n$, $x_{10n+k}$ equals $x_k / (-1 + B P_{\tau(k)})$ when
$\lfloor k/2 \rfloor$ is even and $x_k (-1 + B P_{\tau(k)})$ when $\lfloor k/2 \rfloor$ is odd. -/
theorem constTenthSol_neg_one_cases {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      if Even n then x k
      else if Even (k / 2) then x k / (-1 + B * fiveLagProd x (k % 2))
      else x k * (-1 + B * fiveLagProd x (k % 2)) := by
  have hdenom := neg_one_denom_forall_of_init hx h0 h1
  have hP_ne : -1 + B * fiveLagProd x (k % 2) ≠ 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> [rw [hk]; rw [hk]] <;> assumption
  have hfac : ∀ s : ℕ,
      constAffineFactor (-1) B (fiveLagProd x (k % 2)) (5 * s + k / 2) /
        constAffineFactor (-1) B (fiveLagProd x (k % 2)) (5 * s + 1 + k / 2) =
      if Even (k / 2) then
        if Even s then (-1 + B * fiveLagProd x (k % 2))⁻¹ else -1 + B * fiveLagProd x (k % 2)
      else
        if Even s then -1 + B * fiveLagProd x (k % 2) else (-1 + B * fiveLagProd x (k % 2))⁻¹ := by
    intro s
    rw [constAffineFactor_neg_one_even_odd, constAffineFactor_neg_one_even_odd]
    have h5s : Even (5 * s) ↔ Even s := by
      simp [Nat.even_mul, show ¬ Even (5 : ℕ) by decide]
    have hsucc : 5 * s + 1 + k / 2 = (5 * s + k / 2) + 1 := by omega
    simp only [hsucc, Nat.even_add_one, Nat.even_add, h5s]
    by_cases hm : Even (k / 2) <;> by_cases hs : Even s <;> simp [hm, hs]
  rw [constTenthSol_eq_prod_factor hx hdenom n k]
  have hprod_pair : ∀ m : ℕ,
      (∏ s ∈ range (2 * m),
        constAffineFactor (-1) B (fiveLagProd x (k % 2)) (5 * s + k / 2) /
          constAffineFactor (-1) B (fiveLagProd x (k % 2)) (5 * s + 1 + k / 2)) = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih, one_mul]
      rw [hfac (2 * m), hfac (2 * m + 1)]
      have hev : Even (2 * m) := even_two_mul m
      have hodd : ¬ Even (2 * m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      simp only [hev, ↓reduceIte, hodd]
      split_ifs <;> simp only [inv_mul_cancel₀ hP_ne, mul_inv_cancel₀ hP_ne]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn.exists_two_nsmul n
    rw [smul_eq_mul, hprod_pair m, mul_one,
      ite_eq_left_iff.mpr fun hne ↦ (hne (even_two_mul m)).elim]
  · obtain ⟨m, rfl⟩ := hn
    have hev : Even (2 * m) := even_two_mul m
    have hnot_even : ¬ Even (2 * m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
    rw [ite_eq_right_iff.mpr fun he ↦ (hnot_even he).elim, Finset.prod_range_succ, hprod_pair m,
      one_mul, hfac (2 * m)]
    simp only [hev, ↓reduceIte]
    split_ifs <;> simp [div_eq_mul_inv]

/-- Explicit case $k \in \{0, 1\}$ of `\eqref{a=-1p}`. -/
theorem constTenthSol_neg_one_k01 {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (n : ℕ) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    x (10 * n + k) =
      if Even n then x k
      else x k / (-1 + B * (x k * x (k + 2) * x (k + 4) * x (k + 6) * x (k + 8))) := by
  rw [constTenthSol_neg_one_cases hx h0 h1 n k]
  rcases hk with rfl | rfl <;> simp [fiveLagProd_apply]

/-- Explicit case $k \in \{2, 3\}$ of `\eqref{a=-1p}`. -/
theorem constTenthSol_neg_one_k23 {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (n : ℕ) {k : ℕ} (hk : k = 2 ∨ k = 3) :
    x (10 * n + k) =
      if Even n then x k
      else x k * (-1 + B * (x (k - 2) * x k * x (k + 2) * x (k + 4) * x (k + 6))) := by
  rw [constTenthSol_neg_one_cases hx h0 h1 n k]
  rcases hk with rfl | rfl <;> simp [fiveLagProd_apply]

/-- Explicit case $k \in \{4, 5\}$ of `\eqref{a=-1p}`. -/
theorem constTenthSol_neg_one_k45 {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (n : ℕ) {k : ℕ} (hk : k = 4 ∨ k = 5) :
    x (10 * n + k) =
      if Even n then x k
      else x k / (-1 + B * (x (k - 4) * x (k - 2) * x k * x (k + 2) * x (k + 4))) := by
  rw [constTenthSol_neg_one_cases hx h0 h1 n k]
  rcases hk with rfl | rfl <;> simp [fiveLagProd_apply]

/-- Explicit case $k \in \{6, 7\}$ of `\eqref{a=-1p}`. -/
theorem constTenthSol_neg_one_k67 {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (n : ℕ) {k : ℕ} (hk : k = 6 ∨ k = 7) :
    x (10 * n + k) =
      if Even n then x k
      else x k * (-1 + B * (x (k - 6) * x (k - 4) * x (k - 2) * x k * x (k + 2))) := by
  rw [constTenthSol_neg_one_cases hx h0 h1 n k]
  rcases hk with rfl | rfl <;> simp [fiveLagProd_apply, show ¬ Even (3 : ℕ) by decide]

/-- Explicit case $k \in \{8, 9\}$ of `\eqref{a=-1p}`. -/
theorem constTenthSol_neg_one_k89 {B : ℝ} {x : ℕ → ℝ}
    (hx : Dynamics.IsDelaySolution (constTenthOp (-1) B) x)
    (h0 : -1 + B * fiveLagProd x 0 ≠ 0) (h1 : -1 + B * fiveLagProd x 1 ≠ 0)
    (n : ℕ) {k : ℕ} (hk : k = 8 ∨ k = 9) :
    x (10 * n + k) =
      if Even n then x k
      else x k / (-1 + B * (x (k - 8) * x (k - 6) * x (k - 4) * x (k - 2) * x k)) := by
  rw [constTenthSol_neg_one_cases hx h0 h1 n k]
  rcases hk with rfl | rfl <;> simp [fiveLagProd_apply, show Even (4 : ℕ) by decide]

end CaseANegOne

/-! ### 3. Reversed-shift unshifted formulas (`\eqref{shift1}`--`\eqref{shift2'}`) and
Sanbo--Elsayed cases -/

section KnownLiteratureCases

private lemma shift9_fiveLagProd_eq (x : ℤ → ℝ) (τ : ℕ) :
    fiveLagProd (fun m : ℕ ↦ x ((m : ℤ) - 9)) τ =
      x ((τ : ℤ) - 9) * x ((τ : ℤ) - 7) * x ((τ : ℤ) - 5) *
        x ((τ : ℤ) - 3) * x ((τ : ℤ) - 1) := by
  rw [fiveLagProd_apply]
  push_cast; ring_nf

/-- Parity-wise initial-value characterization of denominator non-vanishing for an unshifted
constant-coefficient solution `x : ℤ → ℝ`. -/
theorem unshiftedConstSol_denom_parity_iff {A B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x) (r : ℕ) :
    (∀ m : ℕ, A + B * fiveLagProdInt x (((2 * m + r : ℕ) : ℤ) - 9) ≠ 0) ↔
      ∀ m : ℕ, constAffineFactor A B (fiveLagProdInt x ((r : ℤ) - 9)) (m + 1) ≠ 0 := by
  have hdelay := isDelaySolution_shift9_iff_isUnshiftedTenthSol.mpr hx
  simpa only [fiveLagProd_shift9] using constTenthSol_denom_parity_iff hdelay r

/-- Global initial-value characterization of denominator non-vanishing for an unshifted
constant-coefficient solution `x : ℤ → ℝ`. -/
theorem unshiftedConstSol_denom_forall_iff {A B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x) :
    (∀ n : ℕ, A + B * fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ↔
      (∀ m : ℕ, constAffineFactor A B (fiveLagProdInt x (-9)) (m + 1) ≠ 0) ∧
      (∀ m : ℕ, constAffineFactor A B (fiveLagProdInt x (-8)) (m + 1) ≠ 0) := by
  have hdelay := isDelaySolution_shift9_iff_isUnshiftedTenthSol.mpr hx
  have h0 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
  have h1 : ((1 : ℕ) : ℤ) - 9 = -8 := by norm_num
  simpa only [fiveLagProd_shift9, h0, h1] using constTenthSol_denom_forall_iff hdelay

/-- Initial-value characterization of global denominator non-vanishing for unshifted solutions
with $A = 1$. -/
theorem unshiftedConstSol_denom_forall_one_iff {B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ B) x) :
    (∀ n : ℕ, 1 + B * fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ↔
      (∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (-9) ≠ 0) ∧
      (∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (-8) ≠ 0) := by
  rw [unshiftedConstSol_denom_forall_iff hx]
  simp only [constAffineFactor_one_eq]

/-- Initial-value characterization of global denominator non-vanishing for unshifted solutions
with $A \ne 1$. -/
theorem unshiftedConstSol_denom_forall_ne_one_iff {A B : ℝ} (hA : A ≠ 1) {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x) :
    (∀ n : ℕ, A + B * fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ↔
      (∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) * fiveLagProdInt x (-9) ≠ 0) ∧
      (∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) * fiveLagProdInt x (-8) ≠ 0) := by
  rw [unshiftedConstSol_denom_forall_iff hx]
  simp only [constAffineFactor_ne_one_eq hA]

/-- Initial-value characterization of global denominator non-vanishing for unshifted solutions
with $A = -1$. -/
theorem unshiftedConstSol_denom_forall_neg_one_iff {B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ B) x) :
    (∀ n : ℕ, -1 + B * fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ↔
      -1 + B * fiveLagProdInt x (-9) ≠ 0 ∧ -1 + B * fiveLagProdInt x (-8) ≠ 0 := by
  have hdelay := isDelaySolution_shift9_iff_isUnshiftedTenthSol.mpr hx
  have h0 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
  have h1 : ((1 : ℕ) : ℤ) - 9 = -8 := by norm_num
  simpa only [fiveLagProd_shift9, h0, h1] using constTenthSol_denom_forall_neg_one_iff hdelay

/-- **Equation `\eqref{shift1}`**: reversed $9$-shift formula for $A = 1$ on `x : ℤ → ℝ`
under the initial-value non-vanishing condition along parity `k % 2`. -/
theorem unshiftedConstSol_eq_prod_one {B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ B) x) (n k : ℕ)
    (hinit : ∀ m : ℕ,
      1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (((k % 2 : ℕ) : ℤ) - 9) ≠ 0) :
    x ((10 * n + k : ℕ) - 9 : ℤ) =
      x ((k : ℤ) - 9) * ∏ s ∈ range n,
        (1 + B * ((5 * s + k / 2 : ℕ) : ℝ) *
          (x (((k % 2 : ℕ) : ℤ) - 9) * x (((k % 2 : ℕ) : ℤ) - 7) *
            x (((k % 2 : ℕ) : ℤ) - 5) * x (((k % 2 : ℕ) : ℤ) - 3) *
            x (((k % 2 : ℕ) : ℤ) - 1))) /
        (1 + B * ((5 * s + k / 2 + 1 : ℕ) : ℝ) *
          (x (((k % 2 : ℕ) : ℤ) - 9) * x (((k % 2 : ℕ) : ℤ) - 7) *
            x (((k % 2 : ℕ) : ℤ) - 5) * x (((k % 2 : ℕ) : ℤ) - 3) *
            x (((k % 2 : ℕ) : ℤ) - 1))) := by
  have hdelay := isDelaySolution_shift9_iff_isUnshiftedTenthSol.mpr hx
  have hinit' : ∀ m : ℕ,
      1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProd (fun r : ℕ ↦ x ((r : ℤ) - 9)) (k % 2) ≠ 0 := by
    intro m; rw [fiveLagProd_shift9]; exact hinit m
  simpa only [shift9_fiveLagProd_eq] using constTenthSol_eq_prod_one_of_init hdelay n k hinit'

/-- **Equation `\eqref{shift2}`**: reversed $9$-shift formula for $A \ne 1$ on `x : ℤ → ℝ`
under the initial-value non-vanishing condition along parity `k % 2`. -/
theorem unshiftedConstSol_eq_prod_ne_one {A B : ℝ} (hA : A ≠ 1) {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x) (n k : ℕ)
    (hinit : ∀ m : ℕ,
      A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
        fiveLagProdInt x (((k % 2 : ℕ) : ℤ) - 9) ≠ 0) :
    x ((10 * n + k : ℕ) - 9 : ℤ) =
      x ((k : ℤ) - 9) * ∏ s ∈ range n,
        (A ^ (5 * s + k / 2) + B * (1 - A ^ (5 * s + k / 2)) / (1 - A) *
          (x (((k % 2 : ℕ) : ℤ) - 9) * x (((k % 2 : ℕ) : ℤ) - 7) *
            x (((k % 2 : ℕ) : ℤ) - 5) * x (((k % 2 : ℕ) : ℤ) - 3) *
            x (((k % 2 : ℕ) : ℤ) - 1))) /
        (A ^ (5 * s + 1 + k / 2) + B * (1 - A ^ (5 * s + 1 + k / 2)) / (1 - A) *
          (x (((k % 2 : ℕ) : ℤ) - 9) * x (((k % 2 : ℕ) : ℤ) - 7) *
            x (((k % 2 : ℕ) : ℤ) - 5) * x (((k % 2 : ℕ) : ℤ) - 3) *
            x (((k % 2 : ℕ) : ℤ) - 1))) := by
  have hdelay := isDelaySolution_shift9_iff_isUnshiftedTenthSol.mpr hx
  have hinit' : ∀ m : ℕ,
      A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
        fiveLagProd (fun r : ℕ ↦ x ((r : ℤ) - 9)) (k % 2) ≠ 0 := by
    intro m; rw [fiveLagProd_shift9]; exact hinit m
  simpa only [shift9_fiveLagProd_eq] using
    constTenthSol_eq_prod_ne_one_of_init hA hdelay n k hinit'

/-- **Change of variables `\eqref{change}`**: for $k \le 9$ and $j = 9 - k$, one has
$\lfloor j / 2 \rfloor = 4 - \lfloor k / 2 \rfloor$ and $j \bmod 2 = 1 - (k \bmod 2)$. -/
theorem indexChange_nine_sub {k : ℕ} (hk : k ≤ 9) :
    (9 - k) / 2 = 4 - k / 2 ∧ (9 - k) % 2 = 1 - k % 2 := by
  omega

/-- **Equation `\eqref{shift1'}`**: index-reversed closed form for $A = 1$ and $j \le 9$ under
the initial-value non-vanishing condition. -/
theorem unshiftedConstSol_sub_eq_prod_one {B : ℝ} {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ B) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : ∀ m : ℕ,
      1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0) :
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        (1 + B * ((5 * s + 4 - j / 2 : ℕ) : ℝ) *
          (x (-((j % 2 : ℕ) : ℤ) - 8) * x (-((j % 2 : ℕ) : ℤ) - 6) *
            x (-((j % 2 : ℕ) : ℤ) - 4) * x (-((j % 2 : ℕ) : ℤ) - 2) *
            x (-((j % 2 : ℕ) : ℤ)))) /
        (1 + B * ((5 * s + 5 - j / 2 : ℕ) : ℝ) *
          (x (-((j % 2 : ℕ) : ℤ) - 8) * x (-((j % 2 : ℕ) : ℤ) - 6) *
            x (-((j % 2 : ℕ) : ℤ) - 4) * x (-((j % 2 : ℕ) : ℤ) - 2) *
            x (-((j % 2 : ℕ) : ℤ)))) := by
  have hm9 : (((9 - j) % 2 : ℕ) : ℤ) - 9 = -((j % 2 : ℕ) : ℤ) - 8 := by omega
  have hinit' : ∀ m : ℕ,
      1 + B * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x ((((9 - j) % 2 : ℕ) : ℤ) - 9) ≠ 0 := by
    intro m; rw [hm9]; exact hinit m
  have h1 := unshiftedConstSol_eq_prod_one hx n (9 - j) hinit'
  have hidx : ((10 * n + (9 - j) : ℕ) : ℤ) - 9 = 10 * (n : ℤ) - (j : ℤ) := by
    push_cast [hj]; ring
  have hk_init : ((9 - j : ℕ) : ℤ) - 9 = -(j : ℤ) := by push_cast [hj]; ring
  rw [hidx, hk_init] at h1
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have he1 : 5 * s + (9 - j) / 2 = 5 * s + 4 - j / 2 := by omega
  have he2 : 5 * s + (9 - j) / 2 + 1 = 5 * s + 5 - j / 2 := by omega
  have hm7 : (((9 - j) % 2 : ℕ) : ℤ) - 7 = -((j % 2 : ℕ) : ℤ) - 6 := by omega
  have hm5 : (((9 - j) % 2 : ℕ) : ℤ) - 5 = -((j % 2 : ℕ) : ℤ) - 4 := by omega
  have hm3 : (((9 - j) % 2 : ℕ) : ℤ) - 3 = -((j % 2 : ℕ) : ℤ) - 2 := by omega
  have hm1 : (((9 - j) % 2 : ℕ) : ℤ) - 1 = -((j % 2 : ℕ) : ℤ) := by omega
  rw [he2, he1, hm9, hm7, hm5, hm3, hm1]

/-- **Equation `\eqref{shift2'}`**: index-reversed closed form for $A \ne 1$ and $j \le 9$ under
the initial-value non-vanishing condition. -/
theorem unshiftedConstSol_sub_eq_prod_ne_one {A B : ℝ} (hA : A ≠ 1) {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ A) (fun _ ↦ B) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : ∀ m : ℕ,
      A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
        fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0) :
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        (A ^ (5 * s + 4 - j / 2) + B * (1 - A ^ (5 * s + 4 - j / 2)) / (1 - A) *
          (x (-((j % 2 : ℕ) : ℤ) - 8) * x (-((j % 2 : ℕ) : ℤ) - 6) *
            x (-((j % 2 : ℕ) : ℤ) - 4) * x (-((j % 2 : ℕ) : ℤ) - 2) *
            x (-((j % 2 : ℕ) : ℤ)))) /
        (A ^ (5 * s + 5 - j / 2) + B * (1 - A ^ (5 * s + 5 - j / 2)) / (1 - A) *
          (x (-((j % 2 : ℕ) : ℤ) - 8) * x (-((j % 2 : ℕ) : ℤ) - 6) *
            x (-((j % 2 : ℕ) : ℤ) - 4) * x (-((j % 2 : ℕ) : ℤ) - 2) *
            x (-((j % 2 : ℕ) : ℤ)))) := by
  have hm9 : (((9 - j) % 2 : ℕ) : ℤ) - 9 = -((j % 2 : ℕ) : ℤ) - 8 := by omega
  have hinit' : ∀ m : ℕ,
      A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
        fiveLagProdInt x ((((9 - j) % 2 : ℕ) : ℤ) - 9) ≠ 0 := by
    intro m; rw [hm9]; exact hinit m
  have h1 := unshiftedConstSol_eq_prod_ne_one hA hx n (9 - j) hinit'
  have hidx : ((10 * n + (9 - j) : ℕ) : ℤ) - 9 = 10 * (n : ℤ) - (j : ℤ) := by
    push_cast [hj]; ring
  have hk_init : ((9 - j : ℕ) : ℤ) - 9 = -(j : ℤ) := by push_cast [hj]; ring
  rw [hidx, hk_init] at h1
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have he1 : 5 * s + (9 - j) / 2 = 5 * s + 4 - j / 2 := by omega
  have he2 : 5 * s + 1 + (9 - j) / 2 = 5 * s + 5 - j / 2 := by omega
  have hm7 : (((9 - j) % 2 : ℕ) : ℤ) - 7 = -((j % 2 : ℕ) : ℤ) - 6 := by omega
  have hm5 : (((9 - j) % 2 : ℕ) : ℤ) - 5 = -((j % 2 : ℕ) : ℤ) - 4 := by omega
  have hm3 : (((9 - j) % 2 : ℕ) : ℤ) - 3 = -((j % 2 : ℕ) : ℤ) - 2 := by omega
  have hm1 : (((9 - j) % 2 : ℕ) : ℤ) - 1 = -((j % 2 : ℕ) : ℤ) := by omega
  rw [he2, he1, hm9, hm7, hm5, hm3, hm1]

private lemma prod_a_init_eq (x : ℤ → ℝ) (j : ℕ) :
    (∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))) =
      x (-((j % 2 : ℕ) : ℤ) - 8) * x (-((j % 2 : ℕ) : ℤ) - 6) *
        x (-((j % 2 : ℕ) : ℤ) - 4) * x (-((j % 2 : ℕ) : ℤ) - 2) *
        x (-((j % 2 : ℕ) : ℤ)) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  have h0 : -((j % 2 + 2 * 0 : ℕ) : ℤ) = -((j % 2 : ℕ) : ℤ) := by push_cast; ring
  have h1 : -((j % 2 + 2 * 1 : ℕ) : ℤ) = -((j % 2 : ℕ) : ℤ) - 2 := by push_cast; ring
  have h2 : -((j % 2 + 2 * 2 : ℕ) : ℤ) = -((j % 2 : ℕ) : ℤ) - 4 := by push_cast; ring
  have h3 : -((j % 2 + 2 * 3 : ℕ) : ℤ) = -((j % 2 : ℕ) : ℤ) - 6 := by push_cast; ring
  have h4 : -((j % 2 + 2 * 4 : ℕ) : ℤ) = -((j % 2 : ℕ) : ℤ) - 8 := by push_cast; ring
  rw [h0, h1, h2, h3, h4]
  ring

private lemma prod_a_init_eq_fiveLagProdInt (x : ℤ → ℝ) (j : ℕ) :
    (∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))) =
      fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) := by
  rw [prod_a_init_eq, fiveLagProdInt_apply]
  have h2 : -((j % 2 : ℕ) : ℤ) - 8 + 2 = -((j % 2 : ℕ) : ℤ) - 6 := by ring
  have h4 : -((j % 2 : ℕ) : ℤ) - 8 + 4 = -((j % 2 : ℕ) : ℤ) - 4 := by ring
  have h6 : -((j % 2 : ℕ) : ℤ) - 8 + 6 = -((j % 2 : ℕ) : ℤ) - 2 := by ring
  have h8 : -((j % 2 : ℕ) : ℤ) - 8 + 8 = -((j % 2 : ℕ) : ℤ) := by ring
  rw [h2, h4, h6, h8]

/-- **Section 3.2.1 (`A = 1, B = 1`)**: Sanbo--Elsayed Theorem 2 closed form with
$M_j = 5 - \lfloor j / 2 \rfloor$, $a_m = x_{-m}$, and $P_j = \prod_{k=0}^4 a_{\tau(j)+2k}$,
under the initial-value non-vanishing condition. -/
theorem sanboElsayed_one_one {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ 1) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : ∀ m : ℕ,
      1 + ((m + 1 : ℕ) : ℝ) * (∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))) ≠ 0) :
    let M : ℕ := 5 - j / 2
    let P : ℝ := ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        (1 + ((5 * s + M - 1 : ℕ) : ℝ) * P) / (1 + ((5 * s + M : ℕ) : ℝ) * P) := by
  intro M P
  have hinit' : ∀ m : ℕ,
      1 + 1 * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0 := by
    intro m; rw [one_mul, ← prod_a_init_eq_fiveLagProdInt]; exact hinit m
  have h1 := unshiftedConstSol_sub_eq_prod_one hx n hj hinit'
  rw [h1, ← prod_a_init_eq x j]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hm1 : 5 * s + 4 - j / 2 = 5 * s + M - 1 := by dsimp only [M]; omega
  have hm2 : 5 * s + 5 - j / 2 = 5 * s + M := by dsimp only [M]; omega
  rw [hm2, hm1]
  simp only [one_mul, P]

/-- **Section 3.2.2 (`A = 1, B = -1`)**: Sanbo--Elsayed Theorem 5 closed form under the
initial-value non-vanishing condition. -/
theorem sanboElsayed_one_neg_one {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ -1) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : ∀ m : ℕ,
      1 - ((m + 1 : ℕ) : ℝ) * (∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))) ≠ 0) :
    let M : ℕ := 5 - j / 2
    let P : ℝ := ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        (1 - ((5 * s + M - 1 : ℕ) : ℝ) * P) / (1 - ((5 * s + M : ℕ) : ℝ) * P) := by
  intro M P
  have hinit' : ∀ m : ℕ,
      1 + (-1 : ℝ) * ((m + 1 : ℕ) : ℝ) * fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0 := by
    intro m
    rw [← prod_a_init_eq_fiveLagProdInt]
    simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using hinit m
  have h1 := unshiftedConstSol_sub_eq_prod_one hx n hj hinit'
  rw [h1, ← prod_a_init_eq x j]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hm1 : 5 * s + 4 - j / 2 = 5 * s + M - 1 := by dsimp only [M]; omega
  have hm2 : 5 * s + 5 - j / 2 = 5 * s + M := by dsimp only [M]; omega
  rw [hm2, hm1]
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, P]

/-- **Section 3.2.3 (`A = -1, B = 1`)**: Sanbo--Elsayed Theorem 7 closed form under the single
initial-value inequality $-1 + P_j \ne 0$. -/
theorem sanboElsayed_neg_one_one {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ 1) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : -1 + ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ)) ≠ 0) :
    let M : ℕ := 5 - j / 2
    let P : ℝ := ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        ((-1 : ℝ) ^ (5 * s + M - 1) + (1 - (-1 : ℝ) ^ (5 * s + M - 1)) / 2 * P) /
        ((-1 : ℝ) ^ (5 * s + M) + (1 - (-1 : ℝ) ^ (5 * s + M)) / 2 * P) := by
  intro M P
  have hinit' : ∀ m : ℕ,
      (-1 : ℝ) ^ (m + 1) + 1 * (1 - (-1 : ℝ) ^ (m + 1)) / (1 - (-1 : ℝ)) *
        fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0 := by
    intro m
    rw [← constAffineFactor_ne_one_eq (by norm_num), constAffineFactor_neg_one_even_odd]
    split_ifs
    · exact one_ne_zero
    · rw [one_mul, ← prod_a_init_eq_fiveLagProdInt]; exact hinit
  have h1 := unshiftedConstSol_sub_eq_prod_ne_one (by norm_num) hx n hj hinit'
  rw [h1, ← prod_a_init_eq x j]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hm1 : 5 * s + 4 - j / 2 = 5 * s + M - 1 := by dsimp only [M]; omega
  have hm2 : 5 * s + 5 - j / 2 = 5 * s + M := by dsimp only [M]; omega
  have htwo : (1 - (-1 : ℝ)) = 2 := by norm_num
  rw [hm2, hm1]
  simp only [one_mul, htwo, P]

/-- **Section 3.2.4 (`A = -1, B = -1`)**: Sanbo--Elsayed Theorem 10 closed form under the single
initial-value inequality $-1 - P_j \ne 0$. -/
theorem sanboElsayed_neg_one_neg_one {x : ℤ → ℝ}
    (hx : IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ -1) x) (n : ℕ) {j : ℕ} (hj : j ≤ 9)
    (hinit : -1 - ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ)) ≠ 0) :
    let M : ℕ := 5 - j / 2
    let P : ℝ := ∏ k ∈ range 5, x (-((j % 2 + 2 * k : ℕ) : ℤ))
    x (10 * (n : ℤ) - (j : ℤ)) =
      x (-(j : ℤ)) * ∏ s ∈ range n,
        ((-1 : ℝ) ^ (5 * s + M - 1) +
          (-1 - (-1 : ℝ) ^ (((5 * s + M : ℕ) : ℤ) - 2)) / 2 * P) /
        ((-1 : ℝ) ^ (5 * s + M) + (-1 - (-1 : ℝ) ^ (5 * s + M - 1)) / 2 * P) := by
  intro M P
  have hinit' : ∀ m : ℕ,
      (-1 : ℝ) ^ (m + 1) + (-1 : ℝ) * (1 - (-1 : ℝ) ^ (m + 1)) / (1 - (-1 : ℝ)) *
        fiveLagProdInt x (-((j % 2 : ℕ) : ℤ) - 8) ≠ 0 := by
    intro m
    rw [← constAffineFactor_ne_one_eq (by norm_num), constAffineFactor_neg_one_even_odd]
    split_ifs
    · exact one_ne_zero
    · rw [← prod_a_init_eq_fiveLagProdInt]
      simpa only [neg_one_mul, ← sub_eq_add_neg] using hinit
  have h1 := unshiftedConstSol_sub_eq_prod_ne_one (by norm_num) hx n hj hinit'
  rw [h1, ← prod_a_init_eq x j]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hm1 : 5 * s + 4 - j / 2 = 5 * s + M - 1 := by dsimp only [M]; omega
  have hm2 : 5 * s + 5 - j / 2 = 5 * s + M := by dsimp only [M]; omega
  have hM_ge : 1 ≤ M := by dsimp only [M]; omega
  have hpow1 : ((5 * s + M - 1 : ℕ) : ℤ) = (((5 * s + M : ℕ) : ℤ) - 2) + 1 := by omega
  have hpow2 : 5 * s + M = (5 * s + M - 1) + 1 := by omega
  have hsign1 : (-1 : ℝ) * (1 - (-1 : ℝ) ^ (5 * s + M - 1)) =
      -1 - (-1 : ℝ) ^ (((5 * s + M : ℕ) : ℤ) - 2) := by
    rw [← zpow_natCast (-1 : ℝ) (5 * s + M - 1), hpow1, zpow_add₀ (by norm_num), zpow_one]
    ring
  have hsign2 : (-1 : ℝ) * (1 - (-1 : ℝ) ^ (5 * s + M)) =
      -1 - (-1 : ℝ) ^ (5 * s + M - 1) := by
    nth_rw 1 [hpow2]; rw [pow_succ]; ring
  have htwo : (1 - (-1 : ℝ)) = 2 := by norm_num
  rw [hm2, hm1, htwo, hsign1, hsign2]

private lemma unshiftedTenthSeq_fiveLagProdInt_mod_two (A B : ℝ) (init : Fin 10 → ℝ) (k : ℕ) :
    fiveLagProdInt (unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init) (((k % 2 : ℕ) : ℤ) - 9) =
      init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
        init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩ := by
  rw [fiveLagProdInt_apply]
  have h0 : (((k % 2 : ℕ) : ℤ) - 9) = ((⟨k % 2, by omega⟩ : Fin 10).1 : ℤ) - 9 := by
    simp
  have h2 : (((k % 2 : ℕ) : ℤ) - 9) + 2 = ((⟨k % 2 + 2, by omega⟩ : Fin 10).1 : ℤ) - 9 := by
    push_cast; ring
  have h4 : (((k % 2 : ℕ) : ℤ) - 9) + 4 = ((⟨k % 2 + 4, by omega⟩ : Fin 10).1 : ℤ) - 9 := by
    push_cast; ring
  have h6 : (((k % 2 : ℕ) : ℤ) - 9) + 6 = ((⟨k % 2 + 6, by omega⟩ : Fin 10).1 : ℤ) - 9 := by
    push_cast; ring
  have h8 : (((k % 2 : ℕ) : ℤ) - 9) + 8 = ((⟨k % 2 + 8, by omega⟩ : Fin 10).1 : ℤ) - 9 := by
    push_cast; ring
  rw [h0, h2, h4, h6, h8, unshiftedTenthSeq_init, unshiftedTenthSeq_init,
    unshiftedTenthSeq_init, unshiftedTenthSeq_init, unshiftedTenthSeq_init]

/-- Direct closed-form formula (`A = 1`) for the canonical unshifted sequence
`unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init`, requiring no external solution hypothesis. -/
theorem unshiftedTenthSeq_const_eq_prod_one (B : ℝ) (init : Fin 10 → ℝ) (n k : ℕ)
    (hinit : ∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) *
      (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
        init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩) ≠ 0) :
    unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init ((10 * n + k : ℕ) - 9 : ℤ) =
      unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init ((k : ℤ) - 9) * ∏ s ∈ range n,
        (1 + B * ((5 * s + k / 2 : ℕ) : ℝ) *
          (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
            init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩)) /
        (1 + B * ((5 * s + k / 2 + 1 : ℕ) : ℝ) *
          (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
            init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩)) := by
  have hsol := isUnshiftedTenthSol_unshiftedTenthSeq (fun _ ↦ (1 : ℝ)) (fun _ ↦ B) init
  have hP := unshiftedTenthSeq_fiveLagProdInt_mod_two 1 B init k
  have hinit' : ∀ m : ℕ, 1 + B * ((m + 1 : ℕ) : ℝ) *
      fiveLagProdInt (unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init)
        (((k % 2 : ℕ) : ℤ) - 9) ≠ 0 := by
    intro m; rw [hP]; exact hinit m
  have hres := unshiftedConstSol_eq_prod_one hsol n k hinit'
  have hP' : unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 9) *
      unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 7) *
      unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 5) *
      unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 3) *
      unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 1) =
      init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
        init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩ := by
    rw [← hP, fiveLagProdInt_apply]
    ring_nf
  simpa only [hP'] using hres

/-- Direct closed-form formula (`A ≠ 1`) for the canonical unshifted sequence
`unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init`, requiring no external solution hypothesis. -/
theorem unshiftedTenthSeq_const_eq_prod_ne_one {A : ℝ} (hA : A ≠ 1) (B : ℝ)
    (init : Fin 10 → ℝ) (n k : ℕ)
    (hinit : ∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
      (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
        init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩) ≠ 0) :
    unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init ((10 * n + k : ℕ) - 9 : ℤ) =
      unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init ((k : ℤ) - 9) * ∏ s ∈ range n,
        (A ^ (5 * s + k / 2) + B * (1 - A ^ (5 * s + k / 2)) / (1 - A) *
          (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
            init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩)) /
        (A ^ (5 * s + 1 + k / 2) + B * (1 - A ^ (5 * s + 1 + k / 2)) / (1 - A) *
          (init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
            init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩)) := by
  have hsol := isUnshiftedTenthSol_unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init
  have hP := unshiftedTenthSeq_fiveLagProdInt_mod_two A B init k
  have hinit' : ∀ m : ℕ, A ^ (m + 1) + B * (1 - A ^ (m + 1)) / (1 - A) *
      fiveLagProdInt (unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init)
        (((k % 2 : ℕ) : ℤ) - 9) ≠ 0 := by
    intro m; rw [hP]; exact hinit m
  have hres := unshiftedConstSol_eq_prod_ne_one hA hsol n k hinit'
  have hP' : unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 9) *
      unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 7) *
      unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 5) *
      unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 3) *
      unshiftedTenthSeq (fun _ ↦ A) (fun _ ↦ B) init (((k % 2 : ℕ) : ℤ) - 1) =
      init ⟨k % 2, by omega⟩ * init ⟨k % 2 + 2, by omega⟩ * init ⟨k % 2 + 4, by omega⟩ *
        init ⟨k % 2 + 6, by omega⟩ * init ⟨k % 2 + 8, by omega⟩ := by
    rw [← hP, fiveLagProdInt_apply]
    ring_nf
  simpa only [hP'] using hres

/-- Concrete non-degenerate joint-hypothesis witness for the `(A, B) = (1, 1)` Sanbo--Elsayed
case constructed via `unshiftedTenthSeq`. -/
theorem sanboElsayed_one_one_witness :
    let init : Fin 10 → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
    let x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ 1) init
    IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ 1) x ∧
      (∀ n : ℕ, 1 + fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ∧ x 1 = 2 / 3 := by
  dsimp only
  set init : Fin 10 → ℝ := fun i ↦ if i.1 = 0 then 2 else 1
  set x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ 1) init
  have hsol : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ 1) x :=
    isUnshiftedTenthSol_unshiftedTenthSeq _ _ init
  have hP0 : fiveLagProdInt x (-9) = 2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two 1 1 init 0
    simp only [Nat.zero_mod, Nat.cast_zero, zero_sub] at h
    rw [h]
    norm_num [init]
  have hP1 : fiveLagProdInt x (-8) = 1 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two 1 1 init 1
    have hidx : ((1 % 2 : ℕ) : ℤ) - 9 = -8 := by norm_num
    rw [hidx] at h
    rw [h]
    norm_num [init]
  have hden : ∀ n : ℕ, 1 + fiveLagProdInt x ((n : ℤ) - 9) ≠ 0 := by
    have hall := (unshiftedConstSol_denom_forall_one_iff hsol).mpr ⟨fun m ↦ by
      rw [hP0]; positivity, fun m ↦ by rw [hP1]; positivity⟩
    intro n; simpa only [one_mul] using hall n
  have hx1 : x 1 = 2 / 3 := by
    have hstep := hsol.apply 0
    have hidx1 : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    have hidx9 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
    have h0 : x (-9) = 2 := by
      simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ 1) init ⟨0, by omega⟩
    rw [hidx1, hidx9, h0, hP0] at hstep
    norm_num at hstep
    exact hstep
  exact ⟨hsol, hden, hx1⟩

/-- Concrete non-degenerate joint-hypothesis witness for the `(A, B) = (1, -1)` Sanbo--Elsayed
case constructed via `unshiftedTenthSeq`. -/
theorem sanboElsayed_one_neg_one_witness :
    let init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then -2 else 1
    let x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ -1) init
    IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ -1) x ∧
      (∀ n : ℕ, 1 - fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ∧ x 1 = -2 / 3 := by
  dsimp only
  set init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then -2 else 1
  set x := unshiftedTenthSeq (fun _ ↦ 1) (fun _ ↦ -1) init
  have hsol : IsUnshiftedTenthSol (fun _ ↦ 1) (fun _ ↦ -1) x :=
    isUnshiftedTenthSol_unshiftedTenthSeq _ _ init
  have hP0 : fiveLagProdInt x (-9) = -2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two 1 (-1) init 0
    simp only [Nat.zero_mod, Nat.cast_zero, zero_sub] at h
    rw [h]
    norm_num [init]
  have hP1 : fiveLagProdInt x (-8) = -2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two 1 (-1) init 1
    have hidx : ((1 % 2 : ℕ) : ℤ) - 9 = -8 := by norm_num
    rw [hidx] at h
    rw [h]
    norm_num [init]
  have hden : ∀ n : ℕ, 1 - fiveLagProdInt x ((n : ℤ) - 9) ≠ 0 := by
    have hall := (unshiftedConstSol_denom_forall_one_iff hsol).mpr ⟨fun m ↦ by
      rw [hP0]; linarith [Nat.cast_nonneg (α := ℝ) m], fun m ↦ by
      rw [hP1]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    intro n; simpa only [neg_one_mul, ← sub_eq_add_neg] using hall n
  have hx1 : x 1 = -2 / 3 := by
    have hstep := hsol.apply 0
    have hidx1 : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    have hidx9 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
    have h0 : x (-9) = -2 := by
      simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ 1) (fun _ ↦ -1) init ⟨0, by omega⟩
    rw [hidx1, hidx9, h0, hP0] at hstep
    rw [hstep]
    norm_num
  exact ⟨hsol, hden, hx1⟩

/-- Concrete non-degenerate joint-hypothesis witness for the `(A, B) = (-1, 1)` Sanbo--Elsayed
case constructed via `unshiftedTenthSeq`. -/
theorem sanboElsayed_neg_one_one_witness :
    let init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then 2 else 1
    let x := unshiftedTenthSeq (fun _ ↦ -1) (fun _ ↦ 1) init
    IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ 1) x ∧
      (∀ n : ℕ, -1 + fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ∧ x 1 = 2 := by
  dsimp only
  set init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then 2 else 1
  set x := unshiftedTenthSeq (fun _ ↦ -1) (fun _ ↦ 1) init
  have hsol : IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ 1) x :=
    isUnshiftedTenthSol_unshiftedTenthSeq _ _ init
  have hP0 : fiveLagProdInt x (-9) = 2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two (-1) 1 init 0
    simp only [Nat.zero_mod, Nat.cast_zero, zero_sub] at h
    rw [h]
    norm_num [init]
  have hP1 : fiveLagProdInt x (-8) = 2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two (-1) 1 init 1
    have hidx : ((1 % 2 : ℕ) : ℤ) - 9 = -8 := by norm_num
    rw [hidx] at h
    rw [h]
    norm_num [init]
  have hden : ∀ n : ℕ, -1 + fiveLagProdInt x ((n : ℤ) - 9) ≠ 0 := by
    have hall := (unshiftedConstSol_denom_forall_neg_one_iff hsol).mpr ⟨by
      rw [hP0]; norm_num, by rw [hP1]; norm_num⟩
    intro n; simpa only [one_mul] using hall n
  have hx1 : x 1 = 2 := by
    have hstep := hsol.apply 0
    have hidx1 : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    have hidx9 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
    have h0 : x (-9) = 2 := by
      simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ -1) (fun _ ↦ 1) init ⟨0, by omega⟩
    rw [hidx1, hidx9, h0, hP0] at hstep
    rw [hstep]
    norm_num
  exact ⟨hsol, hden, hx1⟩

/-- Concrete non-degenerate joint-hypothesis witness for the `(A, B) = (-1, -1)` Sanbo--Elsayed
case constructed via `unshiftedTenthSeq`. -/
theorem sanboElsayed_neg_one_neg_one_witness :
    let init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then 2 else 1
    let x := unshiftedTenthSeq (fun _ ↦ -1) (fun _ ↦ -1) init
    IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ -1) x ∧
      (∀ n : ℕ, -1 - fiveLagProdInt x ((n : ℤ) - 9) ≠ 0) ∧ x 1 = -2 / 3 := by
  dsimp only
  set init : Fin 10 → ℝ := fun i ↦ if i.1 ≤ 1 then 2 else 1
  set x := unshiftedTenthSeq (fun _ ↦ -1) (fun _ ↦ -1) init
  have hsol : IsUnshiftedTenthSol (fun _ ↦ -1) (fun _ ↦ -1) x :=
    isUnshiftedTenthSol_unshiftedTenthSeq _ _ init
  have hP0 : fiveLagProdInt x (-9) = 2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two (-1) (-1) init 0
    simp only [Nat.zero_mod, Nat.cast_zero, zero_sub] at h
    rw [h]
    norm_num [init]
  have hP1 : fiveLagProdInt x (-8) = 2 := by
    have h := unshiftedTenthSeq_fiveLagProdInt_mod_two (-1) (-1) init 1
    have hidx : ((1 % 2 : ℕ) : ℤ) - 9 = -8 := by norm_num
    rw [hidx] at h
    rw [h]
    norm_num [init]
  have hden : ∀ n : ℕ, -1 - fiveLagProdInt x ((n : ℤ) - 9) ≠ 0 := by
    have hall := (unshiftedConstSol_denom_forall_neg_one_iff hsol).mpr ⟨by
      rw [hP0]; norm_num, by rw [hP1]; norm_num⟩
    intro n; simpa only [neg_one_mul, ← sub_eq_add_neg] using hall n
  have hx1 : x 1 = -2 / 3 := by
    have hstep := hsol.apply 0
    have hidx1 : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    have hidx9 : ((0 : ℕ) : ℤ) - 9 = -9 := by norm_num
    have h0 : x (-9) = 2 := by
      simpa [x, init] using unshiftedTenthSeq_init (fun _ ↦ -1) (fun _ ↦ -1) init ⟨0, by omega⟩
    rw [hidx1, hidx9, h0, hP0] at hstep
    rw [hstep]
    norm_num
  exact ⟨hsol, hden, hx1⟩

end KnownLiteratureCases

end Papers.arxiv_2409_19244
