module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PuncturedTorusSkein.ChebyshevBasis
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frohman--Gelca Discrepancy, Recursion Rule, and Symmetries (Sections 2--3)

This module formalizes Sections 2 and 3 of Siki Wang and Helen Wong,
*Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus* (`arXiv:2405.20159v2`),
inside `namespace Papers.arxiv_2405_20159` on top of the skein algebra structures
`KnotTheory.PuncturedTorusSkein` and `KnotTheory.TorusSkein`. See `README.md`
(`## Formalization Notes`) for notes on the typographical matrix-entry correction in Lemma 3.2.

## Main declarations

* `Papers.arxiv_2405_20159.ex_closed_21_01`, `Papers.arxiv_2405_20159.ex_holed_21_01`,
  `Papers.arxiv_2405_20159.ex_curve_22`:
  Examples 2.1, 2.2, and 2.3.
* `Papers.arxiv_2405_20159.frohmanGelca_divisible_by_eta`:
  Proposition 2.4.
* `Papers.arxiv_2405_20159.discrepancy`,
  `Papers.arxiv_2405_20159.torusCurve_mul_eq_add_eta_mul_discrepancy`:
  Definition 2.5 and Equation `(1)`.
* `Papers.arxiv_2405_20159.discrepancy_eq_zero_of_det_le_one`,
  `Papers.arxiv_2405_20159.discrepancy_2_0_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_2_1_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_2_q_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_p_0_0_1`:
  Lemmas 2.7, 2.8, and Proposition 2.9.
* `Papers.arxiv_2405_20159.recursion_rule`:
  Theorem 3.1 (five-term Recursion Rule).
* `Papers.arxiv_2405_20159.sl2Act_discrepancy`,
  `Papers.arxiv_2405_20159.dehn_source_typo_counterexample`,
  `Papers.arxiv_2405_20159.discrepancy_one_recursion`,
  `Papers.arxiv_2405_20159.discrepancy_s_recursion`:
  Lemma 3.2, Corollary 3.3, and Corollary 3.4.
* `Papers.arxiv_2405_20159.tw`, `Papers.arxiv_2405_20159.opp`,
  `Papers.arxiv_2405_20159.rev`, `Papers.arxiv_2405_20159.tw_discrepancy`,
  `Papers.arxiv_2405_20159.opp_discrepancy`, `Papers.arxiv_2405_20159.rev_discrepancy`,
  `Papers.arxiv_2405_20159.discrepancy_1_0_p_q_eq_rev_tw`,
  `Papers.arxiv_2405_20159.discrepancy_1_0_p_q_eq_rev_tw_zpow`:
  Definition 3.5, Lemmas 3.6--3.8, and Corollary 3.9.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### Section 2: Examples, Frohman--Gelca Divisibility, and Discrepancy $D$ -/

/-- The raw Frohman--Gelca defect
$\binom{p}{q}_T \binom{r}{s}_T - A^{ps-rq}\binom{p+r}{q+s}_T - A^{-(ps-rq)}\binom{p-r}{q-s}_T$
in `PuncturedTorusSkein R A`. -/
noncomputable def fgDefect (A : Rˣ) (p q r s : ℤ) : PuncturedTorusSkein R A :=
  torusCurve A p q * torusCurve A r s -
    (A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) -
    (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s)

theorem fgDefect_def (A : Rˣ) (p q r s : ℤ) :
    fgDefect (R := R) A p q r s =
      torusCurve A p q * torusCurve A r s -
        (A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) -
        (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) := by
  rw [fgDefect]

/-- Example 2.1 (L175): in the closed torus skein algebra $K_A(T^2)$,
$(2, 1)_T \cdot (0, 1)_T = A^2 T_2((1, 1)_T) + A^{-2} T_2((1, 0)_T)$. -/
theorem ex_closed_21_01 (A : Rˣ) :
    TorusSkein.curve R A 2 1 * TorusSkein.curve R A 0 1 =
      (A ^ (2 : ℤ) : Rˣ) • Polynomial.aeval (TorusSkein.curve R A 1 1)
        (Polynomial.Chebyshev.C R 2) +
      (A ^ (-2 : ℤ) : Rˣ) • Polynomial.aeval (TorusSkein.curve R A 1 0)
        (Polynomial.Chebyshev.C R 2) := by
  rw [TorusSkein.curve_mul_curve, TorusSkein.aeval_chebyshev_C_curve,
    TorusSkein.aeval_chebyshev_C_curve]
  norm_num

/-- Example L233: $\binom{2}{2}_T = T_2(\binom{1}{1}_T) = z^2 - 2$. -/
theorem ex_curve_22 (A : Rˣ) :
    torusCurve (R := R) A 2 2 = z A ^ 2 - 2 := by
  have h := aeval_chebyshev_C_torusCurve (R := R) A 2 1 1
  rw [torusCurve_one_one] at h
  norm_num at h
  rw [← h, Polynomial.Chebyshev.C_two]
  simp [map_ofNat]

private lemma torusCurve_two_zero (A : Rˣ) :
    torusCurve (R := R) A 2 0 = x A ^ 2 - 2 := by
  have h := aeval_chebyshev_C_torusCurve (R := R) A 2 1 0
  rw [torusCurve_one_zero] at h
  norm_num at h
  rw [← h, Polynomial.Chebyshev.C_two]
  simp [map_ofNat]

private lemma torusCurve_two_one_eq (A : Rˣ) :
    torusCurve (R := R) A 2 1 =
      (↑A⁻¹ : R) • (x A * z A) - (A ^ (-2 : ℤ) : Rˣ).val • y A := by
  have h := torusCurve_mul_det_one (R := R) A (p := 1) (q := 0) (r := 1) (s := 1) (by decide)
  norm_num at h
  rw [show torusCurve (R := R) A 0 (-1) = y A by
      rw [show torusCurve (R := R) A 0 (-1) = torusCurve A (-0) (-1) by simp,
        torusCurve_neg, torusCurve_zero_one]] at h
  rw [torusCurve_two_one]
  have h1 := congr_arg ((↑A⁻¹ : R) • ·) h
  rw [smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul, Units.inv_mul, one_smul]
    at h1
  have hinv : (↑A⁻¹ : R) * (↑A⁻¹ : R) = (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [← Units.val_mul]; exact congr_arg Units.val (by group)
  rw [hinv] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma torusCurve_two_neg_one_eq (A : Rˣ) :
    torusCurve (R := R) A 2 (-1) =
      A.val • (x A * zAlt A) - (A ^ (2 : ℤ) : Rˣ).val • y A := by
  have h := torusCurve_mul_det_one (R := R) A (p := 1) (q := 0) (r := 1) (s := -1) (by decide)
  norm_num at h
  have h1 := congr_arg (A.val • ·) h
  rw [smul_add, Units.smul_def, Units.smul_def, smul_smul, smul_smul, Units.mul_inv, one_smul]
    at h1
  have hsq : A.val * A.val = (A ^ (2 : ℤ) : Rˣ).val := by
    rw [← Units.val_mul, ← sq]; rfl
  rw [hsq] at h1
  exact eq_sub_of_add_eq h1.symm

private lemma unit_val_mul_zpow (A : Rˣ) (a b : ℤ) :
    (A ^ a : Rˣ).val * (A ^ b : Rˣ).val = (A ^ (a + b) : Rˣ).val := by
  rw [← Units.val_mul, ← zpow_add]

/-- Example 2.2 (L197): in the one-hole torus skein algebra $K_A(\Sigma_{1,1})$,
$\binom{2}{1}_T \cdot \binom{0}{1}_T = A^2 \binom{2}{2}_T + A^{-2} \binom{2}{0}_T + \eta$. -/
theorem ex_holed_21_01 (A : Rˣ) :
    torusCurve (R := R) A 2 1 * torusCurve A 0 1 =
      (A ^ (2 : ℤ) : Rˣ) • torusCurve A 2 2 +
      (A ^ (-2 : ℤ) : Rˣ) • torusCurve A 2 0 + eta A := by
  have hz_y : z (R := R) A * y A =
      (A ^ (2 : ℤ) : Rˣ).val • (y A * z A) -
        ((A ^ (3 : ℤ) : Rˣ).val - (↑A⁻¹ : R)) • x A := by
    have h := qCommutator_y_z (R := R) A
    rw [qCommutator_def, qDiffSq_def] at h
    have h1 := congr_arg (A.val • ·) h
    simp only [smul_sub, smul_smul, Units.mul_inv, one_smul, mul_sub] at h1
    have hc1 : A.val * A.val = (A ^ (2 : ℤ) : Rˣ).val := by
      rw [← Units.val_mul, ← sq]; rfl
    have hc2 : A.val * (A ^ (2 : ℤ) : Rˣ).val = (A ^ (3 : ℤ) : Rˣ).val := by
      rw [← Units.val_mul]; exact congr_arg Units.val (by group)
    have hc3 : A.val * (A ^ (-2 : ℤ) : Rˣ).val = (↑A⁻¹ : R) := by
      rw [← Units.val_mul]; exact congr_arg Units.val (by group)
    have hsq2 : (A ^ 2 : Rˣ).val = (A ^ (2 : ℤ) : Rˣ).val := rfl
    rw [hsq2, hc1, hc2, hc3, sub_eq_iff_eq_add] at h1
    rw [h1]
    abel
  have hzy_prod : x (R := R) A * (z A * y A) =
      (A ^ (2 : ℤ) : Rˣ).val • (x A * y A * z A) -
        ((A ^ (3 : ℤ) : Rˣ).val - (↑A⁻¹ : R)) • x A ^ 2 := by
    rw [hz_y, mul_sub, mul_smul_comm, mul_smul_comm, mul_assoc, sq]
  rw [torusCurve_two_one_eq, torusCurve_zero_one, ex_curve_22, torusCurve_two_zero, eta_eq_sub_w,
    w_def, casimirExpr_def, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (x A), hzy_prod,
    ← sq, Units.smul_def, Units.smul_def, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul]
  have h1 : (↑A⁻¹ : R) * (A ^ (2 : ℤ) : Rˣ).val = A.val := by
    rw [← Units.val_mul]; exact congr_arg Units.val (by group)
  have h2 : (↑A⁻¹ : R) * ((A ^ (3 : ℤ) : Rˣ).val - (↑A⁻¹ : R)) =
      (A ^ (2 : ℤ) : Rˣ).val - (A ^ (-2 : ℤ) : Rˣ).val := by
    rw [mul_sub]
    have ha : (↑A⁻¹ : R) * (A ^ (3 : ℤ) : Rˣ).val = (A ^ (2 : ℤ) : Rˣ).val := by
      rw [← Units.val_mul]; exact congr_arg Units.val (by group)
    have hb : (↑A⁻¹ : R) * (↑A⁻¹ : R) = (A ^ (-2 : ℤ) : Rˣ).val := by
      rw [← Units.val_mul]; exact congr_arg Units.val (by group)
    rw [ha, hb]
  have hsq_pos : (A ^ 2 : Rˣ).val = (A ^ (2 : ℤ) : Rˣ).val := rfl
  rw [h1, h2, hsq_pos, sub_smul]
  simp only [← one_add_one_eq_two, smul_add, add_smul, one_smul]
  abel

/-- Proposition 2.4 (L249): for all $p, q, r, s \in \mathbb{Z}$, the
Frohman--Gelca defect lies in the principal ideal generated by $\eta = \partial + A^2 + A^{-2}$. -/
theorem frohmanGelca_divisible_by_eta (A : Rˣ) (p q r s : ℤ) :
    ∃ d : PuncturedTorusSkein R A, fgDefect (R := R) A p q r s = eta A * d := by
  rw [← mem_ker_fillPunctureAlgHom_iff, fgDefect_def, map_sub, map_sub, map_mul,
    Units.smul_def, Units.smul_def, map_smul, map_smul,
    fillPunctureAlgHom_torusCurve, fillPunctureAlgHom_torusCurve,
    fillPunctureAlgHom_torusCurve, fillPunctureAlgHom_torusCurve,
    TorusSkein.curve_mul_curve, Units.smul_def, Units.smul_def]
  abel

/-- Definition 2.5 (L267): the Frohman--Gelca discrepancy
$D\binom{p\ r}{q\ s} \in K_A(\Sigma_{1,1})$, defined canonically as the unique quotient by $\eta$
of the Frohman--Gelca defect. -/
noncomputable def discrepancy (A : Rˣ) (p q r s : ℤ) : PuncturedTorusSkein R A :=
  divEta A (fgDefect A p q r s)

theorem discrepancy_def (A : Rˣ) (p q r s : ℤ) :
    discrepancy (R := R) A p q r s = divEta A (fgDefect A p q r s) := by
  rw [discrepancy]

/-- Equation (1) (L275): exact defining expansion of $\binom{p}{q}_T \binom{r}{s}_T$
in terms of `discrepancy A p q r s`. -/
theorem torusCurve_mul_eq_add_eta_mul_discrepancy (A : Rˣ) (p q r s : ℤ) :
    torusCurve (R := R) A p q * torusCurve A r s =
      (A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) +
      (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) +
      eta A * discrepancy A p q r s := by
  have hker : fillPunctureAlgHom (R := R) A (fgDefect A p q r s) = 0 := by
    obtain ⟨d, hd⟩ := frohmanGelca_divisible_by_eta (R := R) A p q r s
    exact (mem_ker_fillPunctureAlgHom_iff A _).mpr ⟨d, hd⟩
  have hmul : eta (R := R) A * discrepancy A p q r s = fgDefect A p q r s := by
    rw [discrepancy_def]
    exact eta_mul_divEta A hker
  rw [hmul, fgDefect_def]
  abel

/-- Uniqueness characterization of `discrepancy`: any $d$ satisfying Equation (1)
equals `discrepancy A p q r s`. -/
theorem discrepancy_eq_of_mul_eq {A : Rˣ} {p q r s : ℤ} {d : PuncturedTorusSkein R A}
    (h : torusCurve (R := R) A p q * torusCurve A r s =
      (A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) +
      (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) +
      eta A * d) :
    discrepancy A p q r s = d := by
  apply eta_mul_cancel A
  have h0 := torusCurve_mul_eq_add_eta_mul_discrepancy (R := R) A p q r s
  have hsub := sub_eq_zero.mpr (h0.symm.trans h)
  have h1 : eta (R := R) A * discrepancy A p q r s - eta A * d = 0 := by
    have : (A ^ (p * s - r * q) : Rˣ) • torusCurve (R := R) A (p + r) (q + s) +
        (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) +
        eta A * discrepancy A p q r s -
        ((A ^ (p * s - r * q) : Rˣ) • torusCurve A (p + r) (q + s) +
          (A ^ (-(p * s - r * q)) : Rˣ) • torusCurve A (p - r) (q - s) + eta A * d) =
        eta A * discrepancy A p q r s - eta A * d := by abel
    rw [← this]; exact hsub
  exact sub_eq_zero.mp h1

/-- Sign symmetry in the first curve: $D\binom{-p\ r}{-q\ s} = D\binom{p\ r}{q\ s}$. -/
theorem discrepancy_neg_left (A : Rˣ) (p q r s : ℤ) :
    discrepancy (R := R) A (-p) (-q) r s = discrepancy A p q r s := by
  apply discrepancy_eq_of_mul_eq
  rw [torusCurve_neg, torusCurve_mul_eq_add_eta_mul_discrepancy A p q r s]
  have hdet : (-p) * s - r * (-q) = -(p * s - r * q) := by ring
  have h1 : torusCurve (R := R) A (-p + r) (-q + s) = torusCurve A (p - r) (q - s) := by
    rw [← torusCurve_neg A (p - r) (q - s)]; congr 1 <;> ring
  have h2 : torusCurve (R := R) A (-p - r) (-q - s) = torusCurve A (p + r) (q + s) := by
    rw [← torusCurve_neg A (p + r) (q + s)]; congr 1 <;> ring
  rw [hdet, neg_neg, h1, h2]
  abel

/-- Sign symmetry in the second curve: $D\binom{p\ -r}{q\ -s} = D\binom{p\ r}{q\ s}$. -/
theorem discrepancy_neg_right (A : Rˣ) (p q r s : ℤ) :
    discrepancy (R := R) A p q (-r) (-s) = discrepancy A p q r s := by
  apply discrepancy_eq_of_mul_eq
  rw [torusCurve_neg, torusCurve_mul_eq_add_eta_mul_discrepancy A p q r s]
  have hdet : p * (-s) - (-r) * q = -(p * s - r * q) := by ring
  have h1 : torusCurve (R := R) A (p + -r) (q + -s) = torusCurve A (p - r) (q - s) := by
    congr 1
  have h2 : torusCurve (R := R) A (p - -r) (q - -s) = torusCurve A (p + r) (q + s) := by
    congr 1 <;> ring
  rw [hdet, neg_neg, h1, h2]
  abel

/-- Lemma 2.7 (L293): if $|p s - r q| \in \{0, 1\}$, then
$D\binom{p\ r}{q\ s} = 0$. -/
theorem discrepancy_eq_zero_of_det_le_one (A : Rˣ) {p q r s : ℤ}
    (h : (p * s - r * q).natAbs ≤ 1) :
    discrepancy (R := R) A p q r s = 0 := by
  apply discrepancy_eq_of_mul_eq
  rw [mul_zero, add_zero]
  by_cases h0 : p * s - r * q = 0
  · rw [h0, neg_zero, zpow_zero, one_smul, one_smul]
    exact torusCurve_mul_det_zero A h0
  · have h1 : (p * s - r * q).natAbs = 1 := by omega
    exact torusCurve_mul_det_one A h1

/-- Lemma 2.8 (L298, part 1): $D\binom{2\ 0}{0\ 1} = 0$. -/
theorem discrepancy_2_0_0_1 (A : Rˣ) :
    discrepancy (R := R) A 2 0 0 1 = 0 := by
  apply discrepancy_eq_of_mul_eq
  rw [mul_zero, add_zero]
  have h1b : (0 : ℤ) + 1 = 1 := by ring
  have h2a : (2 : ℤ) - 0 = 2 := by ring
  have h2b : (0 : ℤ) - 1 = -1 := by ring
  rw [show (2 : ℤ) * 1 - 0 = 2 by ring, h1b, h2a, h2b, torusCurve_two_zero, torusCurve_zero_one,
    torusCurve_two_one_eq, torusCurve_two_neg_one_eq, sub_mul, sq, mul_assoc, x_mul_y, mul_add,
    mul_smul_comm, mul_smul_comm, Units.smul_def, Units.smul_def, smul_sub, smul_sub, smul_smul,
    smul_smul, smul_smul, smul_smul]
  have h1 : (A ^ (2 : ℤ) : Rˣ).val * (↑A⁻¹ : R) = A.val := by
    rw [← Units.val_mul]; exact congr_arg Units.val (by group)
  have h2 : (A ^ (2 : ℤ) : Rˣ).val * (A ^ (-2 : ℤ) : Rˣ).val = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have h3 : (A ^ (-2 : ℤ) : Rˣ).val * A.val = (↑A⁻¹ : R) := by
    rw [← Units.val_mul]; exact congr_arg Units.val (by group)
  have h4 : (A ^ (-2 : ℤ) : Rˣ).val * (A ^ (2 : ℤ) : Rˣ).val = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  rw [h1, h2, h3, h4, one_smul, two_mul, mul_zero, add_zero]
  abel

/-- Lemma 2.8 (L298, part 2): $D\binom{2\ 0}{1\ 1} = 1$. -/
theorem discrepancy_2_1_0_1 (A : Rˣ) :
    discrepancy (R := R) A 2 1 0 1 = 1 := by
  apply discrepancy_eq_of_mul_eq
  have hdet : (2 : ℤ) * 1 - 0 * 1 = 2 := by ring
  have h1a : (2 : ℤ) + 0 = 2 := by ring
  have h1b : (1 : ℤ) + 1 = 2 := by ring
  have h2a : (2 : ℤ) - 0 = 2 := by ring
  have h2b : (1 : ℤ) - 1 = 0 := by ring
  rw [hdet, h1a, h1b, h2a, h2b, mul_one, ex_holed_21_01]

/-! ### Section 3: The Five-Term Recursion Rule, Mapping Class Reduction, and Symmetries -/

/-- Theorem 3.1 (L327, Recursion Rule): expanding associativity
$\binom{u}{v}_T \cdot (\binom{p}{q}_T \cdot \binom{r}{s}_T) =
(\binom{u}{v}_T \cdot \binom{p}{q}_T) \cdot \binom{r}{s}_T$ yields the five-term recursion
for `discrepancy`. -/
theorem recursion_rule (A : Rˣ) (u v p q r s : ℤ) :
    torusCurve (R := R) A u v * discrepancy A p q r s +
      (A ^ (p * s - r * q) : Rˣ) • discrepancy A u v (p + r) (q + s) +
      (A ^ (-(p * s - r * q)) : Rˣ) • discrepancy A u v (p - r) (q - s) =
    discrepancy A u v p q * torusCurve A r s +
      (A ^ (u * q - p * v) : Rˣ) • discrepancy A (u + p) (v + q) r s +
      (A ^ (-(u * q - p * v)) : Rˣ) • discrepancy A (u - p) (v - q) r s := by
  apply eta_mul_cancel A
  have hassoc : torusCurve (R := R) A u v * (torusCurve A p q * torusCurve A r s) =
      (torusCurve A u v * torusCurve A p q) * torusCurve A r s := (mul_assoc _ _ _).symm
  rw [torusCurve_mul_eq_add_eta_mul_discrepancy A p q r s,
    torusCurve_mul_eq_add_eta_mul_discrepancy A u v p q,
    mul_add, mul_add, add_mul, add_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    torusCurve_mul_eq_add_eta_mul_discrepancy A u v (p + r) (q + s),
    torusCurve_mul_eq_add_eta_mul_discrepancy A u v (p - r) (q - s),
    torusCurve_mul_eq_add_eta_mul_discrepancy A (u + p) (v + q) r s,
    torusCurve_mul_eq_add_eta_mul_discrepancy A (u - p) (v - q) r s] at hassoc
  have hcomm_u : torusCurve (R := R) A u v * (eta A * discrepancy A p q r s) =
      eta A * (torusCurve A u v * discrepancy A p q r s) := by
    rw [← mul_assoc, ← (commute_eta A (torusCurve A u v)).eq, mul_assoc]
  have hcomm_r : eta (R := R) A * discrepancy A u v p q * torusCurve A r s =
      eta A * (discrepancy A u v p q * torusCurve A r s) := by
    rw [mul_assoc]
  rw [hcomm_u, hcomm_r] at hassoc
  simp only [smul_add, Units.smul_def, smul_smul, unit_val_mul_zpow] at hassoc
  have he1 : (p * s - r * q) + (u * (q + s) - (p + r) * v) =
      (u * q - p * v) + ((u + p) * s - r * (v + q)) := by ring
  have he2 : (p * s - r * q) + -(u * (q + s) - (p + r) * v) =
      -(u * q - p * v) + -((u - p) * s - r * (v - q)) := by ring
  have he3 : -(p * s - r * q) + (u * (q - s) - (p - r) * v) =
      (u * q - p * v) + -((u + p) * s - r * (v + q)) := by ring
  have he4 : -(p * s - r * q) + -(u * (q - s) - (p - r) * v) =
      -(u * q - p * v) + ((u - p) * s - r * (v - q)) := by ring
  have hc1 : torusCurve (R := R) A (u + (p + r)) (v + (q + s)) =
      torusCurve A (u + p + r) (v + q + s) := by congr 1 <;> ring
  have hc2 : torusCurve (R := R) A (u - (p + r)) (v - (q + s)) =
      torusCurve A (u - p - r) (v - q - s) := by congr 1 <;> ring
  have hc3 : torusCurve (R := R) A (u + (p - r)) (v + (q - s)) =
      torusCurve A (u + p - r) (v + q - s) := by congr 1 <;> ring
  have hc4 : torusCurve (R := R) A (u - (p - r)) (v - (q - s)) =
      torusCurve A (u - p + r) (v - q + s) := by congr 1 <;> ring
  rw [he1, he2, he3, he4, hc1, hc2, hc3, hc4] at hassoc
  have hsub := sub_eq_zero.mpr hassoc
  have hcancel :
      eta (R := R) A * (torusCurve A u v * discrepancy A p q r s +
        (A ^ (p * s - r * q) : Rˣ) • discrepancy A u v (p + r) (q + s) +
        (A ^ (-(p * s - r * q)) : Rˣ) • discrepancy A u v (p - r) (q - s)) -
      eta A * (discrepancy A u v p q * torusCurve A r s +
        (A ^ (u * q - p * v) : Rˣ) • discrepancy A (u + p) (v + q) r s +
        (A ^ (-(u * q - p * v)) : Rˣ) • discrepancy A (u - p) (v - q) r s) = 0 := by
    rw [mul_add, mul_add, mul_add, mul_add, Units.smul_def, Units.smul_def, Units.smul_def,
      Units.smul_def, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    rw [← hsub]
    abel
  exact sub_eq_zero.mp hcancel

/-- Lemma 3.2 (L353, corrected matrix entries): for any
$\gamma = \begin{pmatrix} a & c \\ b & d \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$,
$\gamma_* (D\binom{p\ r}{q\ s}) = D\binom{ap+cq\ \ ar+cs}{bp+dq\ \ br+ds}$.
(See `dehn_source_typo_counterexample` for the two matrix-entry typos in the displayed RHS of
L355 in the paper.) -/
theorem sl2Act_discrepancy (A : Rˣ) (γ : SL(2, ℤ)) (p q r s : ℤ) :
    sl2Act (R := R) A γ (discrepancy A p q r s) =
      discrepancy A
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s) := by
  symm
  apply discrepancy_eq_of_mul_eq
  have hmul := congr_arg (sl2Act (R := R) A γ) (torusCurve_mul_eq_add_eta_mul_discrepancy A p q r s)
  simp only [map_mul, map_add, Units.smul_def, map_smul, sl2Act_torusCurve, sl2Act_eta] at hmul
  have hdet_eq :
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s) -
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) =
      p * s - r * q := by
    have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    linear_combination (p * s - r * q) * hγ
  rw [hmul, hdet_eq]
  congr 1
  congr 1
  · congr 1; ring_nf
  · congr 1; ring_nf

/-- Counterexample witnessing the typographical matrix-entry errors in Lemma 3.2 (L355),
where the displayed RHS writes `D(ap+cq, ar+cs; cr+ds, br+ds)` (top-right `cr+ds`, bottom-left
`ar+cs`) instead of `D(ap+cq, bp+dq; ar+cs, br+ds)`. Taking $\gamma = I_2$ ($a = d = 1, b = c = 0$)
and $(p, q, r, s) = (2, 1, 0, 1)$, the true value is $D(2, 1; 0, 1) = 1 \neq 0 = D(2, 0; 1, 1)$. -/
theorem dehn_source_typo_counterexample [Nontrivial R] (A : Rˣ) :
    let γ : SL(2, ℤ) := 1
    let a := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    let c := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    let b := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    let d := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    sl2Act (R := R) A γ (discrepancy A 2 1 0 1) ≠
      discrepancy A (a * 2 + c * 1) (a * 0 + c * 1) (c * 0 + d * 1) (b * 0 + d * 1) := by
  intro γ a c b d
  have ha : a = 1 := rfl
  have hc : c = 0 := rfl
  have hb : b = 0 := rfl
  have hd : d = 1 := rfl
  rw [ha, hc, hb, hd]
  norm_num
  rw [show sl2Act (R := R) A 1 (discrepancy A 2 1 0 1) = discrepancy A 2 1 0 1 by simp,
    discrepancy_2_1_0_1]
  have hzero : discrepancy (R := R) A 2 0 1 1 = 0 := by
    have hact := sl2Act_discrepancy (R := R) A ModularGroup.T 2 0 0 1
    simp [ModularGroup.coe_T, discrepancy_2_0_0_1] at hact
    exact hact.symm
  rw [hzero]
  exact one_ne_zero

/-- Proposition 2.9 (L306): $D\binom{p\ 0}{0\ 1} = 0$ for all $p \in \mathbb{Z}$. -/
theorem discrepancy_p_0_0_1 (A : Rˣ) (p : ℤ) :
    discrepancy (R := R) A p 0 0 1 = 0 := by
  have hnat : ∀ n : ℕ, discrepancy (R := R) A (n : ℤ) 0 0 1 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · exact discrepancy_eq_zero_of_det_le_one A (by decide)
      · exact discrepancy_eq_zero_of_det_le_one A (by decide)
      · have hrec := recursion_rule (R := R) A 1 0 (n + 1) 0 0 1
        have h01 : discrepancy (R := R) A 1 0 (n + 1) 0 = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by omega)
        have h1 : discrepancy (R := R) A 1 0 (n + 1) 1 = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by omega)
        have h2 : discrepancy (R := R) A 1 0 (n + 1) (-1) = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by omega)
        have hprev : discrepancy (R := R) A (n + 1) 0 0 1 = 0 := ih (n + 1) (by omega)
        have hprev2 : discrepancy (R := R) A (1 - ((n : ℤ) + 1)) 0 0 1 = 0 := by
          rw [show (1 : ℤ) - ((n : ℤ) + 1) = -(n : ℤ) by ring,
            show (0 : ℤ) = -0 by rfl, discrepancy_neg_left]
          exact ih n (by omega)
        have hadd : (1 : ℤ) + ((n : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
        have hsub0 : (0 : ℤ) - 1 = -1 := by ring
        simp only [zero_mul, sub_zero, add_zero, zero_add, h01, hprev, h1, hsub0, h2, hprev2,
          mul_zero, zero_mul, smul_zero, zpow_zero, one_smul, hadd] at hrec
        exact hrec.symm
  rcases p with n | n
  · exact hnat n
  · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      show (0 : ℤ) = -0 by rfl, discrepancy_neg_left]
    exact hnat (n + 1)

/-- Corollary 3.3 (L361): five-term recursion increasing $p$ when $r = 0$,
$s = 1$. -/
theorem discrepancy_one_recursion (A : Rˣ) (p q : ℤ) :
    discrepancy (R := R) A (p + 1) q 0 1 =
      (A ^ (-q) : Rˣ) • (torusCurve A 1 0 * discrepancy A p q 0 1) -
      (A ^ (-2 * q) : Rˣ) • discrepancy A (p - 1) q 0 1 +
      (A ^ (-p - q) : Rˣ) • discrepancy A 1 0 p (q - 1) -
      (A ^ (-q) : Rˣ) • (discrepancy A 1 0 p q * torusCurve A 0 1) +
      (A ^ (p - q) : Rˣ) • discrepancy A 1 0 p (q + 1) := by
  have h := recursion_rule (R := R) A 1 0 p q 0 1
  have h1 : (1 : ℤ) * q - p * 0 = q := by ring
  have h2 : p * 1 - 0 * q = p := by ring
  have h3 : (1 : ℤ) + p = p + 1 := by ring
  have h4 : discrepancy (R := R) A (1 - p) (0 - q) 0 1 = discrepancy A (p - 1) q 0 1 := by
    rw [← discrepancy_neg_left A (p - 1) q 0 1]; congr 1 <;> ring
  rw [h1, h2, h3, zero_add, add_zero, sub_zero, h4] at h
  have hscale := congr_arg ((A ^ (-q) : Rˣ).val • ·) h
  simp only [smul_add, Units.smul_def, smul_smul, unit_val_mul_zpow] at hscale
  have ha1 : -q + p = p - q := by ring
  have ha2 : -q + -p = -p - q := by ring
  have ha3 : -q + q = 0 := by ring
  have ha4 : -q + -q = -2 * q := by ring
  rw [ha1, ha2, ha3, ha4, zpow_zero, Units.val_one, one_smul] at hscale
  have hsol : discrepancy (R := R) A (p + 1) q 0 1 =
      (A ^ (-q) : Rˣ).val • (torusCurve A 1 0 * discrepancy A p q 0 1) +
      (A ^ (p - q) : Rˣ).val • discrepancy A 1 0 p (q + 1) +
      (A ^ (-p - q) : Rˣ).val • discrepancy A 1 0 p (q - 1) -
      (A ^ (-q) : Rˣ).val • (discrepancy A 1 0 p q * torusCurve A 0 1) -
      (A ^ (-2 * q) : Rˣ).val • discrepancy A (p - 1) q 0 1 := by
    have := sub_eq_zero.mpr hscale
    rw [← sub_eq_zero]
    rw [← neg_eq_zero, ← this]
    abel
  rw [hsol]
  simp only [Units.smul_def]
  abel

/-- Corollary 3.4 (L371): recursion increasing $s$ when $r = 0$. -/
theorem discrepancy_s_recursion (A : Rˣ) (p q s : ℤ) :
    discrepancy (R := R) A p q 0 (s + 1) =
      discrepancy A p q 0 s * torusCurve A 0 1 -
      discrepancy A p q 0 (s - 1) +
      (A ^ (p * s) : Rˣ) • discrepancy A p (q + s) 0 1 +
      (A ^ (-(p * s)) : Rˣ) • discrepancy A p (q - s) 0 1 := by
  have h := recursion_rule (R := R) A p q 0 s 0 1
  have hd0 : (0 : ℤ) * 1 - 0 * s = 0 := by ring
  have h0s01 : discrepancy (R := R) A 0 s 0 1 = 0 :=
    discrepancy_eq_zero_of_det_le_one A (by omega)
  have hps : p * s - 0 * q = p * s := by ring
  rw [hd0, h0s01, hps, mul_zero, zero_add, add_zero, sub_zero, zpow_zero, one_smul, neg_zero,
    zpow_zero, one_smul, add_zero, sub_zero] at h
  have hsol : discrepancy (R := R) A p q 0 (s + 1) =
      discrepancy A p q 0 s * torusCurve A 0 1 +
      (A ^ (p * s) : Rˣ) • discrepancy A p (q + s) 0 1 +
      (A ^ (-(p * s)) : Rˣ) • discrepancy A p (q - s) 0 1 -
      discrepancy A p q 0 (s - 1) := by
    have := sub_eq_zero.mpr h
    rw [← sub_eq_zero, ← this]
    abel
  rw [hsol]
  abel

/-! ### Section 3.3: Twist, Opposition, and Reverse Symmetries -/

/-- Definition 3.5 (L393): the twist automorphism $\mathrm{tw} = \tau_-$ on $K_A(\Sigma_{1,1})$,
acting on $\mathcal{M}_T$ by $\eta^k \binom{i}{j}_T \mapsto \eta^k \binom{i}{j + i}_T$. -/
noncomputable def tw (A : Rˣ) : PuncturedTorusSkein R A ≃ₐ[R] PuncturedTorusSkein R A :=
  tauMinus A

theorem tw_def (A : Rˣ) : tw (R := R) A = tauMinus A := by
  rw [tw]

@[simp]
theorem tw_eta (A : Rˣ) : tw (R := R) A (eta A) = eta A := by
  rw [tw_def, tauMinus_eta]

@[simp]
theorem tw_torusCurve (A : Rˣ) (i j : ℤ) :
    tw (R := R) A (torusCurve A i j) = torusCurve A i (j + i) := by
  rw [tw_def, tauMinus_def, sl2Act_torusCurve]
  simp [TauCeti.ModularGroup.coe_tPrime, add_comm]

@[simp]
theorem tw_symm_torusCurve (A : Rˣ) (i j : ℤ) :
    (tw (R := R) A).symm (torusCurve A i j) = torusCurve A i (j - i) := by
  apply (AlgEquiv.symm_apply_eq _).mpr
  rw [tw_torusCurve]; congr 1; ring

@[simp]
theorem tw_mtBasisElem (A : Rˣ) (k : ℕ) (i j : ℤ) :
    tw (R := R) A (eta A ^ k * torusCurve A i j) = eta A ^ k * torusCurve A i (j + i) := by
  rw [map_mul, map_pow, tw_eta, tw_torusCurve]

/-- Definition 3.5 (L395): the $\sigma$-semilinear opposition involution $\mathrm{opp}$ on
$K_A(\Sigma_{1,1})$ along a scalar involution $\sigma \colon R \to+* R$ with $\sigma(A) = A^{-1}$,
acting on $\mathcal{M}_T$ by $c \cdot \eta^k \binom{i}{j}_T \mapsto \sigma(c) \cdot \eta^k
\binom{i}{i - j}_T$. -/
noncomputable def opp (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    PuncturedTorusSkein R A →+* PuncturedTorusSkein R A :=
  oppHom σ hσA

theorem opp_def (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    opp σ hσA = oppHom σ hσA := by
  rw [opp]

@[simp]
theorem opp_eta (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) :
    opp σ hσA (eta A) = eta A := by
  rw [opp_def, oppHom_eta]

@[simp]
theorem opp_torusCurve (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (i j : ℤ) :
    opp σ hσA (torusCurve A i j) = torusCurve A i (i - j) := by
  rw [opp_def, oppHom_torusCurve]

theorem opp_invol {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (hσ2 : ∀ r, σ (σ r) = r) (u : PuncturedTorusSkein R A) :
    opp σ hσA (opp σ hσA u) = u := by
  have hcomp : σ.comp σ = RingHom.id R := RingHom.ext hσ2
  rw [opp_def]
  exact oppHom_invol hcomp hσA u

/-- Definition 3.5 (L397): the $R$-linear reverse anti-involution $\mathrm{rev}$ on
$K_A(\Sigma_{1,1})$, acting on $\mathcal{M}_T$ by $\eta^k \binom{i}{j}_T \mapsto \eta^k
\binom{j}{i}_T$. -/
noncomputable def rev (A : Rˣ) : PuncturedTorusSkein R A ≃ₗ[R] PuncturedTorusSkein R A :=
  revEquiv A

theorem rev_def (A : Rˣ) : rev (R := R) A = revEquiv A := by
  rw [rev]

@[simp]
theorem rev_eta (A : Rˣ) : rev (R := R) A (eta A) = eta A := by
  rw [rev_def, revEquiv_eta]

@[simp]
theorem rev_torusCurve (A : Rˣ) (i j : ℤ) :
    rev (R := R) A (torusCurve A i j) = torusCurve A j i := by
  rw [rev_def, revEquiv_torusCurve]

theorem rev_mul (A : Rˣ) (u v : PuncturedTorusSkein R A) :
    rev (R := R) A (u * v) = rev A v * rev A u := by
  rw [rev_def, revEquiv_mul]

@[simp]
theorem rev_invol (A : Rˣ) (u : PuncturedTorusSkein R A) :
    rev (R := R) A (rev A u) = u := by
  rw [rev_def, revEquiv_invol]

/-- Lemma 3.6 (L414): $\mathrm{tw}(D\binom{p\ 0}{q\ 1}) = D\binom{p\ 0}{p+q\ 1}$. -/
theorem tw_discrepancy (A : Rˣ) (p q : ℤ) :
    tw (R := R) A (discrepancy A p q 0 1) = discrepancy A p (p + q) 0 1 := by
  rw [tw_def, tauMinus_def, sl2Act_discrepancy]
  simp [TauCeti.ModularGroup.coe_tPrime]

/-- Inverse twist action on discrepancy:
$\mathrm{tw}^{-1}(D\binom{p\ 0}{q\ 1}) = D\binom{p\ 0}{q-p\ 1}$. -/
theorem tw_symm_discrepancy (A : Rˣ) (p q : ℤ) :
    (tw (R := R) A).symm (discrepancy A p q 0 1) = discrepancy A p (q - p) 0 1 := by
  apply (AlgEquiv.symm_apply_eq _).mpr
  rw [tw_discrepancy]; congr 1; ring

/-- Iterated twist action on discrepancy:
$\mathrm{tw}^a(D\binom{p\ 0}{q\ 1}) = D\binom{p\ 0}{a p + q\ 1}$ for all $a \in \mathbb{N}$. -/
theorem tw_pow_discrepancy (A : Rˣ) (a : ℕ) (p q : ℤ) :
    ((tw (R := R) A) ^ a) (discrepancy A p q 0 1) = discrepancy A p ((a : ℤ) * p + q) 0 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, tw_discrepancy]
    congr 1; push_cast; ring

/-- General iterated twist action on discrepancy for any $s \in \mathbb{Z}$:
$\mathrm{tw}^a(D\binom{p\ 0}{q\ s}) = D\binom{p\ 0}{a p + q\ s}$. -/
theorem tw_pow_discrepancy_s (A : Rˣ) (a : ℕ) (p q s : ℤ) :
    ((tw (R := R) A) ^ a) (discrepancy A p q 0 s) = discrepancy A p ((a : ℤ) * p + q) 0 s := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, tw_def, tauMinus_def, sl2Act_discrepancy]
    simp only [TauCeti.ModularGroup.coe_tPrime, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
    congr 1; push_cast; ring

/-- General integer-power twist action on discrepancy:
$\mathrm{tw}^a(D\binom{p\ 0}{q\ s}) = D\binom{p\ 0}{a p + q\ s}$ for all $a \in \mathbb{Z}$. -/
theorem tw_zpow_discrepancy_s (A : Rˣ) (a : ℤ) (p q s : ℤ) :
    ((tw (R := R) A) ^ a) (discrepancy A p q 0 s) = discrepancy A p (a * p + q) 0 s := by
  rcases a with n | n
  · simpa using tw_pow_discrepancy_s A n p q s
  · rw [zpow_negSucc, ← _root_.inv_pow]
    have hinv : ∀ k : ℕ, ((tw (R := R) A)⁻¹ ^ k) (discrepancy A p q 0 s) =
        discrepancy A p (q - (k : ℤ) * p) 0 s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih]
        change (tw (R := R) A).symm (discrepancy A p (q - (k : ℤ) * p) 0 s) = _
        apply (AlgEquiv.symm_apply_eq _).mpr
        have h1 := tw_pow_discrepancy_s (R := R) A 1 p (q - ((k + 1 : ℕ) : ℤ) * p) s
        simp only [pow_one, Nat.cast_one, one_mul] at h1
        rw [h1]; congr 1; push_cast; ring
    rw [hinv (n + 1)]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- Helper: $\sigma(A^k) = A^{-k}$ for any ring hom $\sigma$ with $\sigma(A) = A^{-1}$. -/
theorem map_zpow_of_map_unit {σ : R →+* R} {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (k : ℤ) :
    σ (A ^ k : Rˣ).val = (A ^ (-k) : Rˣ).val := by
  have hσ_inv : σ (↑A⁻¹ : R) = A.val := by
    have h1 : σ A.val * σ (↑A⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hσA] at h1
    have h2 := congr_arg (A.val * ·) h1
    rw [← mul_assoc, Units.mul_inv, one_mul, mul_one] at h2
    exact h2
  have hnat : ∀ n : ℕ, σ (A ^ n : Rˣ).val = (A ^ (-(n : ℤ)) : Rˣ).val := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hexp : -((n + 1 : ℕ) : ℤ) = -1 + -(n : ℤ) := by omega
      rw [pow_succ', Units.val_mul, map_mul, hσA, ih, hexp, zpow_add, zpow_neg_one, Units.val_mul]
  rcases k with n | n
  · simpa using hnat n
  · rw [zpow_negSucc, ← _root_.inv_pow, Units.val_pow_eq_pow_val, map_pow, hσ_inv,
      show -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Lemma 3.7 (L422, general $s$):
$\mathrm{opp}(D\binom{p\ 0}{q\ s}) = D\binom{p\ 0}{p - q\ s}$ (specializing to $s = 1$ in
`opp_discrepancy`). -/
theorem opp_discrepancy_s (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (p q s : ℤ) :
    opp σ hσA (discrepancy A p q 0 s) = discrepancy A p (p - q) 0 s := by
  symm
  apply discrepancy_eq_of_mul_eq
  have hmul := congr_arg (opp σ hσA) (torusCurve_mul_eq_add_eta_mul_discrepancy A p q 0 s)
  simp only [map_mul, map_add, Units.smul_def, opp_def, oppHom_smul hσA, oppHom_torusCurve,
    oppHom_eta, map_zpow_of_map_unit hσA] at hmul
  rw [show (0 : ℤ) - s = -s by ring, show torusCurve (R := R) A 0 (-s) = torusCurve A 0 s by
    rw [show torusCurve (R := R) A 0 (-s) = torusCurve A (-0) (-s) by simp, torusCurve_neg]] at hmul
  have hdet : p * s - 0 * (p - q) = p * s := by ring
  have hdet' : p * s - 0 * q = p * s := by ring
  have h1 : torusCurve (R := R) A (p + 0) (p + 0 - (q + s)) =
      torusCurve A (p + 0) (p - q - s) := by congr 1; ring
  have h2 : torusCurve (R := R) A (p - 0) (p - 0 - (q - s)) =
      torusCurve A (p - 0) (p - q + s) := by congr 1; ring
  rw [hdet', neg_neg, h1, h2] at hmul
  rw [hdet, hmul, ← opp_def]
  simp only [Units.smul_def, add_zero, sub_zero]
  abel

/-- Lemma 3.7 (L422): $\mathrm{opp}(D\binom{p\ 0}{q\ 1}) = D\binom{p\ 0}{p-q\ 1}$. -/
theorem opp_discrepancy (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (p q : ℤ) :
    opp σ hσA (discrepancy A p q 0 1) = discrepancy A p (p - q) 0 1 :=
  opp_discrepancy_s σ hσA p q 1

/-- Vertical reflection on discrepancy:
$\mathrm{refl}_\sigma(D\binom{p\ 0}{q\ s}) = D\binom{p\ 0}{-q\ s}$. -/
theorem reflHom_discrepancy_s (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (p q s : ℤ) :
    reflHom σ hσA (discrepancy A p q 0 s) = discrepancy A p (-q) 0 s := by
  have hopp := opp_discrepancy_s σ hσA p q s
  rw [opp_def, oppHom_def] at hopp
  have h1 := congr_arg (tauMinus (R := R) A).symm hopp
  change (tauMinus A).symm (tauMinus A (reflHom σ hσA (discrepancy A p q 0 s))) =
    (tw A).symm (discrepancy A p (p - q) 0 s) at h1
  rw [AlgEquiv.symm_apply_apply] at h1
  have h2 := tw_zpow_discrepancy_s (R := R) A (-1) p (p - q) s
  rw [zpow_neg_one] at h2
  change (tw A).symm (discrepancy A p (p - q) 0 s) = discrepancy A p (-1 * p + (p - q)) 0 s at h2
  rw [h2] at h1
  rw [h1]; congr 1; ring

/-- Lemma 3.8 (L434, general $(p, q, r, s)$):
$\mathrm{rev}(D\binom{s\ q}{r\ p}) = D\binom{p\ r}{q\ s}$. -/
theorem rev_discrepancy_general (A : Rˣ) (p q r s : ℤ) :
    rev (R := R) A (discrepancy A s r q p) = discrepancy A p q r s := by
  symm
  apply discrepancy_eq_of_mul_eq
  have hmul := congr_arg (rev (R := R) A) (torusCurve_mul_eq_add_eta_mul_discrepancy A s r q p)
  rw [rev_mul, rev_torusCurve, rev_torusCurve, map_add, map_add, Units.smul_def, Units.smul_def,
    map_smul, map_smul, rev_torusCurve, rev_torusCurve, rev_mul, rev_eta,
    ← (commute_eta A _).eq] at hmul
  have hdet : s * p - q * r = p * s - r * q := by ring
  have h1 : torusCurve (R := R) A (r + p) (s + q) = torusCurve A (p + r) (q + s) := by
    congr 1 <;> ring
  have h2 : torusCurve (R := R) A (r - p) (s - q) = torusCurve A (p - r) (q - s) := by
    rw [← torusCurve_neg A (p - r) (q - s)]; congr 1 <;> ring
  rw [hdet, h1, h2] at hmul
  simpa only [Units.smul_def] using hmul

/-- Lemma 3.8 (L434): $\mathrm{rev}(D\binom{1\ q}{0\ p}) = D\binom{p\ 0}{q\ 1}$. -/
theorem rev_discrepancy (A : Rˣ) (p q : ℤ) :
    rev (R := R) A (discrepancy A 1 0 q p) = discrepancy A p q 0 1 :=
  rev_discrepancy_general A p q 0 1

/-- Inverse form of Lemma 3.8:
$D\binom{1\ p}{0\ q} = \mathrm{rev}(D\binom{q\ 0}{p\ 1})$. -/
theorem discrepancy_1_0_p_q_eq_rev (A : Rˣ) (p q : ℤ) :
    discrepancy (R := R) A 1 0 p q = rev A (discrepancy A q p 0 1) := by
  rw [← rev_discrepancy A q p, rev_invol]

/-- Corollary 3.9 (L445): if $q > 0$ and $p = a q + c$ with $a \in \mathbb{N}$
($a \ge 0$), then
$D\binom{1\ p}{0\ q} = (\mathrm{rev} \circ \mathrm{tw}^a)(D\binom{q\ 0}{c\ 1})$.
See `discrepancy_1_0_p_q_eq_rev_tw_zpow` for arbitrary $a \in \mathbb{Z}$. -/
theorem discrepancy_1_0_p_q_eq_rev_tw (A : Rˣ) {p q c : ℤ} {a : ℕ}
    (hp : p = (a : ℤ) * q + c) :
    discrepancy (R := R) A 1 0 p q = rev A (((tw A) ^ a) (discrepancy A q c 0 1)) := by
  rw [tw_pow_discrepancy, ← hp, discrepancy_1_0_p_q_eq_rev]

/-- Integer-power version of Corollary 3.9 (L445): for any $a \in \mathbb{Z}$,
if $p = a q + c$, then
$D\binom{1\ p}{0\ q} = (\mathrm{rev} \circ \mathrm{tw}^a)(D\binom{q\ 0}{c\ 1})$. -/
theorem discrepancy_1_0_p_q_eq_rev_tw_zpow (A : Rˣ) {p q c a : ℤ}
    (hp : p = a * q + c) :
    discrepancy (R := R) A 1 0 p q = rev A (((tw A) ^ a) (discrepancy A q c 0 1)) := by
  rw [tw_zpow_discrepancy_s, ← hp, discrepancy_1_0_p_q_eq_rev]

/-- Parity evaluation of $D\binom{2\ 0}{q\ 1}$ for all $q \in \mathbb{Z}$ (used in Algorithm 2
initialization and Proposition 4.1):
$D\binom{2\ 0}{q\ 1} = 0$ if $2 \mid q$ and $1$ otherwise. -/
theorem discrepancy_2_q_0_1 (A : Rˣ) (q : ℤ) :
    discrepancy (R := R) A 2 q 0 1 = if Even q then 0 else 1 := by
  have hdiv : (q / 2) * 2 + q % 2 = q := by omega
  have htw := tw_zpow_discrepancy_s (R := R) A (q / 2) 2 (q % 2) 1
  rw [hdiv] at htw
  rw [← htw]
  have hmod : q % 2 = 0 ∨ q % 2 = 1 := Int.emod_two_eq_zero_or_one q
  rcases hmod with h0 | h1
  · have hev : Even q := Int.even_iff.mpr h0
    rw [h0, discrepancy_2_0_0_1, map_zero, ite_eq_left hev]
  · have hodd : ¬Even q := by rw [Int.even_iff]; omega
    rw [h1, discrepancy_2_1_0_1, map_one, ite_eq_right hodd]

/-- Standard conjugation involution `laurentConj` on `ℤ[T;T⁻¹]` exchanging
$T \leftrightarrow T^{-1}$ (matching $\overline{c}$ in Definition 3.5). -/
noncomputable def laurentConj : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  (LaurentPolynomial.invert (R := ℤ)).toRingHom

theorem laurentConj_genericUnit :
    laurentConj (LaurentPolynomial.genericUnit ℤ).val =
      (↑(LaurentPolynomial.genericUnit ℤ)⁻¹ : LaurentPolynomial ℤ) := by
  rw [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]
  exact LaurentPolynomial.invert_T 1

theorem laurentConj_invol (f : LaurentPolynomial ℤ) : laurentConj (laurentConj f) = f := by
  change LaurentPolynomial.invert (R := ℤ) (LaurentPolynomial.invert (R := ℤ) f) = f
  have h := (LaurentPolynomial.invert (R := ℤ)).apply_symm_apply f
  rwa [LaurentPolynomial.invert_symm] at h

end Papers.arxiv_2405_20159
