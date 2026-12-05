module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09866.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric Power Allocation Policy: Derivatives, KKT Solution, and Lemma 3

Formalizes the derivative analysis, quadratic KKT characterization, and complete existence,
uniqueness, and optimality statement of Lemma 3 (`\label{lem_optimal_solution_simple}`,
Equations (9)–(18), `T_W_Com_v2.tex:295-349`) of Lanwei Zhang, Jamie Evans, and Jingge Zhu,
*Power Allocation for Compute-and-Forward over Fading Channels* (`arXiv:2411.09866v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09866.kktD`, `Papers.arxiv_2411_09866.kktB`,
  `Papers.arxiv_2411_09866.kktC`: quadratic KKT coefficients $d_m$, $b_m$, and $c_m(\lambda)$,
  with factorized denominator `symRate_denom_poly_eq` and discriminant identities
  `kkt_discriminant_eq` and `kkt_discriminant_nonneg`.
- `Papers.arxiv_2411_09866.rawRateSymDeriv`,
  `Papers.arxiv_2411_09866.rawRateSymScaledDeriv`,
  `Papers.arxiv_2411_09866.rawRateSymSecondDeriv`: first and second derivatives of the symmetric
  unclipped rate $R_m(P_m)$ (`hasDerivAt_rawRateSym`, `hasDerivAt_rawRateSymDeriv`,
  `rawRateSymSecondDeriv_neg`, `rawRateSym_sub_le_deriv_mul`, `rawRateSym_sub_lt_deriv_mul`).
- `Papers.arxiv_2411_09866.eq12_printed_denom_ne_true_denom`: concrete witness showing that the
  printed denominator in Equation (12) (`T_W_Com_v2.tex:316-319`) differs from the true second
  derivative (both with and without the $1 / (2 \ln 2)$ factor).
- `Papers.arxiv_2411_09866.pKKT`: closed-form KKT power function $P_m^{\mathrm{KKT}}(\lambda)$
  (Equation (11)), satisfying `eq_optimal_solution_T3` (Equation (16)),
  `pKKT_nonneg_iff`, `pKKT_pos_iff`, `rawRateSymScaledDeriv_pKKT` (Equation (15)),
  `pKKT_rawRateSymScaledDeriv`, `pKKT_antitone`, `pKKT_strictAnti`, `continuousOn_pKKT`,
  `continuousOn_posPart_pKKT`, `pKKT_ge_sqrt_inv_lam`, and `tendsto_pKKT_nhdsWithin_zero`.
- `Papers.arxiv_2411_09866.existsUnique_kkt_multiplier`,
  `Papers.arxiv_2411_09866.isOptimalDP2Sym_posPart_pKKT`,
  `Papers.arxiv_2411_09866.eq_posPart_pKKT_of_isOptimalDP2Sym`,
  `Papers.arxiv_2411_09866.lem_optimal_solution_simple`: full Lemma 3 establishing existence
  and uniqueness of the Lagrange multiplier $\lambda^* > 0$, global optimality of
  $P_m^* = (P_m^{\mathrm{KKT}}(\lambda^*))^+$, and uniqueness of the optimal policy on
  $\mathcal{S}$.

## Source correspondence

- Equation (12) (`T_W_Com_v2.tex:316-319`): `rawRateSymSecondDeriv`, `hasDerivAt_rawRateSymDeriv`,
  `rawRateSymSecondDeriv_neg`, `eq12_printed_denom_ne_true_denom`.
- Equations (11), (15)–(16) `\label{eq_P_KKT}`,
  `\label{eq_optimal_solution_T3}` (`T_W_Com_v2.tex:305-338`): `pKKT`, `rawRateSymScaledDeriv_pKKT`,
  `eq_optimal_solution_T3`.
- Lemma 3 `\label{lem_optimal_solution_simple}`, Equations (9)–(18) (`T_W_Com_v2.tex:295-347`):
  `existsUnique_kkt_multiplier`, `isOptimalDP2Sym_posPart_pKKT`,
  `eq_posPart_pKKT_of_isOptimalDP2Sym`, `lem_optimal_solution_simple`.

## Formalization notes

In `T_W_Com_v2.tex:316-319` (Equation (12)), the printed denominator has
$(\|\mathbf{a}\|^2 + P_m \|\mathbf{h}_m\|^2)^2 (1 + P_m \|\mathbf{h}_m\|^2)^2$ instead of
$(\|\mathbf{a}\|^2 + P_m \epsilon(\mathbf{h}_m, \mathbf{a}))^2 (1 + P_m \|\mathbf{h}_m\|^2)^2$,
and omits the factor $1 / (2 \ln 2)$; see `eq12_printed_denom_ne_true_denom` and `README.md`.
Lemma 3 (`lem_optimal_solution_simple`) makes explicit the standard regularity/Slater conditions
$\mathbf{h}_m \ne 0$ on $\mathcal{S}$, $\exists m \in \mathcal{S}, \mathbf{h}_m^T \mathbf{a} \ne 0$,
and $\bar{P} > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open Filter Real Set
open scoped InnerProductSpace BigOperators

section KKTPolynomialAndDerivatives

variable {L : ℕ}

/-- Quadratic KKT coefficient $d_m = \|\mathbf{h}_m\|^2 \left(\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
(\mathbf{h}_m^T \mathbf{a})^2\right)$ (`T_W_Com_v2.tex:311, 336`). -/
noncomputable def kktD (h a : Vec L) : ℝ :=
  ‖h‖ ^ 2 * misalignment h a

theorem kktD_def (h a : Vec L) :
    kktD h a = ‖h‖ ^ 2 * misalignment h a := rfl

/-- Linear KKT coefficient $b_m = 2 \|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
(\mathbf{h}_m^T \mathbf{a})^2$ (`T_W_Com_v2.tex:311, 336`). -/
noncomputable def kktB (h a : Vec L) : ℝ :=
  2 * ‖h‖ ^ 2 * ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2

theorem kktB_def (h a : Vec L) :
    kktB h a = 2 * ‖h‖ ^ 2 * ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2 := rfl

/-- Constant KKT coefficient $c_m(\lambda) = \|\mathbf{a}\|^2 -
\frac{(\mathbf{h}_m^T \mathbf{a})^2}{\lambda}$ (`T_W_Com_v2.tex:311, 336`). -/
noncomputable def kktC (h a : Vec L) (lam : ℝ) : ℝ :=
  ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2 / lam

theorem kktC_def (h a : Vec L) (lam : ℝ) :
    kktC h a lam = ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2 / lam := rfl

/-- Decomposition $b_m = \|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 + \epsilon(\mathbf{h}_m, \mathbf{a})$
into a sum of non-negative terms (`T_W_Com_v2.tex:311, 346`). -/
theorem kktB_eq (h a : Vec L) :
    kktB h a = ‖h‖ ^ 2 * ‖a‖ ^ 2 + misalignment h a := by
  rw [kktB_def, misalignment_def]; ring

theorem kktD_nonneg (h a : Vec L) : 0 ≤ kktD h a :=
  mul_nonneg (sq_nonneg _) (misalignment_nonneg h a)

theorem kktB_nonneg (h a : Vec L) : 0 ≤ kktB h a := by
  rw [kktB_eq]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (misalignment_nonneg h a)

theorem kktB_pos {h a : Vec L} (hh : h ≠ 0) (ha : a ≠ 0) : 0 < kktB h a := by
  rw [kktB_eq]
  have hh_sq : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hmis : 0 ≤ misalignment h a := misalignment_nonneg h a
  nlinarith

theorem kktD_eq_zero_iff (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    kktD h a = 0 ↔ AreCollinear h a := by
  rw [kktD_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, misalignment_eq_zero_iff h ha]
  exact ⟨fun h_or ↦ h_or.elim (fun h0 ↦ h0 ▸ zero_areCollinear a) id, Or.inr⟩

theorem kktD_pos_iff (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    0 < kktD h a ↔ ¬AreCollinear h a := by
  rw [← kktD_eq_zero_iff h ha]
  have h_nonneg := kktD_nonneg h a
  exact ⟨fun hpos hzero ↦ ne_of_gt hpos hzero,
    fun hne ↦ lt_of_le_of_ne h_nonneg (Ne.symm hne)⟩

/-- Factorized denominator identity connecting the product of the numerator and denominator of the
symmetric rate ratio to the quadratic KKT polynomial (`T_W_Com_v2.tex:332, 336`):
$$(1 + P \|\mathbf{h}\|^2) (\|\mathbf{a}\|^2 + P \epsilon(\mathbf{h}, \mathbf{a})) =
d P^2 + b P + \|\mathbf{a}\|^2.$$ -/
theorem symRate_denom_poly_eq (h a : Vec L) (P : ℝ) :
    (1 + P * ‖h‖ ^ 2) * (‖a‖ ^ 2 + P * misalignment h a) =
      kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2 := by
  rw [kktD_def, kktB_def, misalignment_def]; ring

theorem symRate_num_pos (h : Vec L) {P : ℝ} (hP : 0 ≤ P) :
    0 < 1 + P * ‖h‖ ^ 2 := by
  have h1 : 0 ≤ P * ‖h‖ ^ 2 := mul_nonneg hP (sq_nonneg _)
  linarith

theorem symRate_den_pos (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    0 < ‖a‖ ^ 2 + P * misalignment h a := by
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hmis : 0 ≤ P * misalignment h a := mul_nonneg hP (misalignment_nonneg h a)
  linarith

theorem symRate_denom_poly_pos (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    0 < kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2 := by
  rw [← symRate_denom_poly_eq]
  exact mul_pos (symRate_num_pos h hP) (symRate_den_pos h ha hP)

/-- Exact discriminant identity for the quadratic KKT equation (`T_W_Com_v2.tex:308, 344`):
$$b_m^2 - 4 d_m c_m(\lambda) = (\mathbf{h}_m^T \mathbf{a})^4 +
\frac{4 d_m (\mathbf{h}_m^T \mathbf{a})^2}{\lambda}.$$ -/
theorem kkt_discriminant_eq (h a : Vec L) (lam : ℝ) :
    (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam =
      ⟪h, a⟫_ℝ ^ 4 + 4 * kktD h a * ⟪h, a⟫_ℝ ^ 2 / lam := by
  rw [kktB_def, kktD_def, kktC_def, misalignment_def]; ring

/-- For $\lambda > 0$, the quadratic KKT discriminant $b_m^2 - 4 d_m c_m(\lambda)$ is non-negative
(`T_W_Com_v2.tex:308, 344`). -/
theorem kkt_discriminant_nonneg (h a : Vec L) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam := by
  rw [kkt_discriminant_eq]
  have hd : 0 ≤ kktD h a := kktD_nonneg h a
  positivity

/-- First derivative $R_m'(P_m)$ of the symmetric unclipped computation rate `rawRateSym`
(`T_W_Com_v2.tex:328-332`):
$$R_m'(P_m) = \frac{1}{2 \ln 2} \frac{(\mathbf{h}_m^T \mathbf{a})^2}{d_m P_m^2 + b_m P_m +
\|\mathbf{a}\|^2}.$$ -/
noncomputable def rawRateSymDeriv (h a : Vec L) (P : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    (⟪h, a⟫_ℝ ^ 2 / (kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2))

theorem rawRateSymDeriv_def (h a : Vec L) (P : ℝ) :
    rawRateSymDeriv h a P =
      (1 / (2 * Real.log 2)) *
        (⟪h, a⟫_ℝ ^ 2 / (kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2)) := rfl

/-- Rescaled derivative $(2 \ln 2) R_m'(P_m)$ appearing on the left-hand side of Equation (15)
(`\label{eq_op_sol_T3_fraction}`, `T_W_Com_v2.tex:331-334`):
$$\frac{(\mathbf{h}_m^T \mathbf{a})^2}{d_m P_m^2 + b_m P_m + \|\mathbf{a}\|^2}.$$ -/
noncomputable def rawRateSymScaledDeriv (h a : Vec L) (P : ℝ) : ℝ :=
  ⟪h, a⟫_ℝ ^ 2 / (kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2)

theorem rawRateSymScaledDeriv_def (h a : Vec L) (P : ℝ) :
    rawRateSymScaledDeriv h a P =
      ⟪h, a⟫_ℝ ^ 2 / (kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2) := rfl

theorem rawRateSymDeriv_eq_scaled_div (h a : Vec L) (P : ℝ) :
    rawRateSymDeriv h a P = rawRateSymScaledDeriv h a P / (2 * Real.log 2) := by
  rw [rawRateSymDeriv_def, rawRateSymScaledDeriv_def]; ring

/-- Second derivative $R_m''(P_m)$ of the symmetric unclipped computation rate `rawRateSym`
(Equation (12), `T_W_Com_v2.tex:316-319`):
$$R_m''(P_m) = -\frac{1}{2 \ln 2} \frac{(\mathbf{h}_m^T \mathbf{a})^2 (2 d_m P_m + b_m)}
{(1 + P_m \|\mathbf{h}_m\|^2)^2 (\|\mathbf{a}\|^2 + P_m \epsilon(\mathbf{h}_m, \mathbf{a}))^2}.$$ -/
noncomputable def rawRateSymSecondDeriv (h a : Vec L) (P : ℝ) : ℝ :=
  -(1 / (2 * Real.log 2)) *
    (⟪h, a⟫_ℝ ^ 2 * (2 * kktD h a * P + kktB h a) /
      ((1 + P * ‖h‖ ^ 2) ^ 2 * (‖a‖ ^ 2 + P * misalignment h a) ^ 2))

theorem rawRateSymSecondDeriv_def (h a : Vec L) (P : ℝ) :
    rawRateSymSecondDeriv h a P =
      -(1 / (2 * Real.log 2)) *
        (⟪h, a⟫_ℝ ^ 2 * (2 * kktD h a * P + kktB h a) /
          ((1 + P * ‖h‖ ^ 2) ^ 2 * (‖a‖ ^ 2 + P * misalignment h a) ^ 2)) := rfl

/-- Expanded numerator factor of Equation (12) (`T_W_Com_v2.tex:316-319`):
$$2 d_m P_m + b_m = \|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 +
(1 + 2 P_m \|\mathbf{h}_m\|^2)\left(\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
(\mathbf{h}_m^T \mathbf{a})^2\right).$$ -/
theorem two_mul_kktD_add_kktB (h a : Vec L) (P : ℝ) :
    2 * kktD h a * P + kktB h a =
      ‖h‖ ^ 2 * ‖a‖ ^ 2 + (1 + 2 * P * ‖h‖ ^ 2) * misalignment h a := by
  rw [kktD_def, kktB_def, misalignment_def]; ring

theorem rawRateSymDeriv_nonneg (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ rawRateSymDeriv h a P := by
  rw [rawRateSymDeriv_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha hP
  positivity

theorem rawRateSymDeriv_pos (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P)
    (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    0 < rawRateSymDeriv h a P := by
  rw [rawRateSymDeriv_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha hP
  have hnum : 0 < ⟪h, a⟫_ℝ ^ 2 := sq_pos_of_ne_zero hinner
  positivity

/-- Equation (12) (`T_W_Com_v2.tex:316-319`): for $\mathbf{a} \ne 0$, $P \ge 0$, and
$\mathbf{h}_m^T \mathbf{a} \ne 0$, the second derivative of $R_m$ is strictly negative:
$R_m''(P) < 0$. -/
theorem rawRateSymSecondDeriv_neg {h a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P)
    (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    rawRateSymSecondDeriv h a P < 0 := by
  have hh : h ≠ 0 := by rintro rfl; exact hinner (by simp)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum1 : 0 < ⟪h, a⟫_ℝ ^ 2 := sq_pos_of_ne_zero hinner
  have hnum2 : 0 < 2 * kktD h a * P + kktB h a := by
    have hd : 0 ≤ kktD h a := kktD_nonneg h a
    have hb : 0 < kktB h a := kktB_pos hh ha
    nlinarith
  have hden1 : 0 < 1 + P * ‖h‖ ^ 2 := symRate_num_pos h hP
  have hden2 : 0 < ‖a‖ ^ 2 + P * misalignment h a := symRate_den_pos h ha hP
  have hpos :
      0 < (1 / (2 * Real.log 2)) *
        (⟪h, a⟫_ℝ ^ 2 * (2 * kktD h a * P + kktB h a) /
          ((1 + P * ‖h‖ ^ 2) ^ 2 * (‖a‖ ^ 2 + P * misalignment h a) ^ 2)) := by
    positivity
  rw [rawRateSymSecondDeriv_def]
  linarith

/-- First derivative of the symmetric unclipped computation rate `rawRateSym`
(`T_W_Com_v2.tex:330-332`). -/
theorem hasDerivAt_rawRateSym (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    HasDerivAt (rawRateSym h a) (rawRateSymDeriv h a P) P := by
  have hu_pos : 0 < 1 + P * ‖h‖ ^ 2 := symRate_num_pos h hP
  have hv_pos : 0 < ‖a‖ ^ 2 + P * misalignment h a := symRate_den_pos h ha hP
  have hu : HasDerivAt (fun x : ℝ ↦ 1 + x * ‖h‖ ^ 2) (‖h‖ ^ 2) P := by
    simpa using (hasDerivAt_id P).mul_const (‖h‖ ^ 2) |>.const_add 1
  have hv : HasDerivAt (fun x : ℝ ↦ ‖a‖ ^ 2 + x * misalignment h a) (misalignment h a) P := by
    simpa using (hasDerivAt_id P).mul_const (misalignment h a) |>.const_add (‖a‖ ^ 2)
  have hdiv := hu.div hv (ne_of_gt hv_pos)
  have hlog := hdiv.log (ne_of_gt (div_pos hu_pos hv_pos))
  have hlogb :
      HasDerivAt (rawRateSym h a)
        ((1 / 2 : ℝ) *
          ((((‖h‖ ^ 2 * (‖a‖ ^ 2 + P * misalignment h a) -
              (1 + P * ‖h‖ ^ 2) * misalignment h a) /
              (‖a‖ ^ 2 + P * misalignment h a) ^ 2) /
            ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a))) /
            Real.log 2)) P :=
    (hlog.div_const (Real.log 2)).const_mul (1 / 2 : ℝ)
  refine hlogb.congr_deriv ?_
  have hnum_eq :
      ‖h‖ ^ 2 * (‖a‖ ^ 2 + P * misalignment h a) -
        (1 + P * ‖h‖ ^ 2) * misalignment h a = ⟪h, a⟫_ℝ ^ 2 := by
    rw [misalignment_def]; ring
  rw [hnum_eq, rawRateSymDeriv_def, ← symRate_denom_poly_eq]
  field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]

/-- Second derivative of the symmetric unclipped computation rate `rawRateSym`
(Equation (12), `T_W_Com_v2.tex:316-319`). -/
theorem hasDerivAt_rawRateSymDeriv (h : Vec L) {a : Vec L} (ha : a ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    HasDerivAt (rawRateSymDeriv h a) (rawRateSymSecondDeriv h a P) P := by
  have hw_pos : 0 < kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha hP
  have hw :
      HasDerivAt (fun x : ℝ ↦ kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2)
        (2 * kktD h a * P + kktB h a) P := by
    have h1 : HasDerivAt (fun x : ℝ ↦ kktD h a * x ^ 2) (kktD h a * (2 * P)) P := by
      simpa using ((hasDerivAt_pow 2 P).const_mul (kktD h a))
    have h2 : HasDerivAt (fun x : ℝ ↦ kktB h a * x) (kktB h a) P := by
      simpa using (hasDerivAt_id P).const_mul (kktB h a)
    refine ((h1.add h2).add_const (‖a‖ ^ 2)).congr_deriv ?_
    ring
  have hquot :
      HasDerivAt (fun x : ℝ ↦ ⟪h, a⟫_ℝ ^ 2 / (kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2))
        (-(⟪h, a⟫_ℝ ^ 2 * (2 * kktD h a * P + kktB h a)) /
          (kktD h a * P ^ 2 + kktB h a * P + ‖a‖ ^ 2) ^ 2) P := by
    refine ((hasDerivAt_const P (⟪h, a⟫_ℝ ^ 2)).div hw (ne_of_gt hw_pos)).congr_deriv ?_
    ring
  refine (hquot.const_mul (1 / (2 * Real.log 2))).congr_deriv ?_
  rw [rawRateSymSecondDeriv_def, ← symRate_denom_poly_eq]
  ring

/-- Concrete counterexample to the printed Equation (12) (`T_W_Com_v2.tex:316-319`): for
$\mathbf{h} = (1, 2)^T$, $\mathbf{a} = (1, 1)^T$, and $P = 1$, the printed denominator
$(\|\mathbf{a}\|^2 + P \|\mathbf{h}\|^2)^2 (1 + P \|\mathbf{h}\|^2)^2$ differs from the true
denominator $(\|\mathbf{a}\|^2 + P \epsilon(\mathbf{h}, \mathbf{a}))^2 (1 + P \|\mathbf{h}\|^2)^2$,
so `rawRateSymSecondDeriv h a 1` strictly differs from the printed formula both without and with
the $1 / (2 \ln 2)$ factor. -/
theorem eq12_printed_denom_ne_true_denom :
    let h : Vec 2 := WithLp.toLp 2 ![1, 2]
    let a : Vec 2 := WithLp.toLp 2 ![1, 1]
    let num := ⟪h, a⟫_ℝ ^ 2 *
      (‖h‖ ^ 2 * ‖a‖ ^ 2 + (1 + 2 * (1 : ℝ) * ‖h‖ ^ 2) * misalignment h a)
    let printedDen := (‖a‖ ^ 2 + (1 : ℝ) * ‖h‖ ^ 2) ^ 2 * (1 + (1 : ℝ) * ‖h‖ ^ 2) ^ 2
    rawRateSymSecondDeriv h a 1 ≠ -(num / printedDen) ∧
      rawRateSymSecondDeriv h a 1 ≠ -(1 / (2 * Real.log 2)) * (num / printedDen) := by
  intro h a num printedDen
  have hh_sq : ‖h‖ ^ 2 = 5 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [h]
  have ha_sq : ‖a‖ ^ 2 = 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]; norm_num [a]
  have hinner : ⟪h, a⟫_ℝ = 3 := by
    rw [inner_eq_sum, Fin.sum_univ_two]; norm_num [h, a]
  have hmis : misalignment h a = 1 := by
    rw [misalignment_def, hh_sq, ha_sq, hinner]; norm_num
  have hnum : num = 189 := by
    dsimp only [num]; rw [hinner, hh_sq, ha_sq, hmis]; norm_num
  have hpden : printedDen = 1764 := by
    dsimp only [printedDen]; rw [ha_sq, hh_sq]; norm_num
  have htrue : rawRateSymSecondDeriv h a 1 = -(1 / (2 * Real.log 2)) * (7 / 12) := by
    rw [rawRateSymSecondDeriv_def, two_mul_kktD_add_kktB, hh_sq, ha_sq, hinner, hmis]
    ring
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hinv_gt : (1 / 2 : ℝ) < 1 / (2 * Real.log 2) := by
    rw [one_div_lt_one_div (by norm_num) (by positivity)]
    linarith
  rw [htrue, hnum, hpden]
  constructor
  · apply ne_of_lt; nlinarith
  · apply ne_of_lt
    have hcoeff : 0 < 1 / (2 * Real.log 2) := by positivity
    nlinarith

/-- The first derivative $R_m'$ is antitone on $[0, \infty)$. -/
theorem rawRateSymDeriv_antitoneOn (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    AntitoneOn (rawRateSymDeriv h a) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx; change 0 ≤ y at hy
  rw [rawRateSymDeriv_def, rawRateSymDeriv_def]
  have hlog : 0 ≤ 1 / (2 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hlog
  have hden_x : 0 < kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha hx
  have hden_le :
      kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2 ≤
        kktD h a * y ^ 2 + kktB h a * y + ‖a‖ ^ 2 := by
    have hd : 0 ≤ kktD h a := kktD_nonneg h a
    have hb : 0 ≤ kktB h a := kktB_nonneg h a
    have hsq : x ^ 2 ≤ y ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy)
    nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_x hden_le

/-- When $\mathbf{a} \ne 0$ and $\mathbf{h}^T \mathbf{a} \ne 0$, the first derivative $R_m'$ is
strictly decreasing on $[0, \infty)$. -/
theorem rawRateSymDeriv_strictAntiOn {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    StrictAntiOn (rawRateSymDeriv h a) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx; change 0 ≤ y at hy
  have hh : h ≠ 0 := by rintro rfl; exact hinner (by simp)
  rw [rawRateSymDeriv_def, rawRateSymDeriv_def]
  have hlog : 0 < 1 / (2 * Real.log 2) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine mul_lt_mul_of_pos_left ?_ hlog
  have hden_x : 0 < kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2 :=
    symRate_denom_poly_pos h ha hx
  have hden_lt :
      kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2 <
        kktD h a * y ^ 2 + kktB h a * y + ‖a‖ ^ 2 := by
    have hd : 0 ≤ kktD h a := kktD_nonneg h a
    have hb : 0 < kktB h a := kktB_pos hh ha
    have hsq : x ^ 2 ≤ y ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact le_of_lt hxy)
    nlinarith
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hinner) hden_x hden_lt

private theorem exists_mvt_rawRateSym (h : Vec L) {a : Vec L} (ha : a ≠ 0)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ c ∈ Ioo u v, rawRateSym h a v - rawRateSym h a u = rawRateSymDeriv h a c * (v - u) := by
  have hcont : ContinuousOn (rawRateSym h a) (Icc u v) := fun t ht ↦
    (hasDerivAt_rawRateSym h ha (le_trans hu ht.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (rawRateSym h a) (Ioo u v) := fun t ht ↦
    (hasDerivAt_rawRateSym h ha
      (le_trans hu (le_of_lt ht.1))).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (rawRateSym h a) huv hcont hdiff
  rw [(hasDerivAt_rawRateSym h ha (le_trans hu (le_of_lt hc.1))).deriv] at hslope
  exact ⟨c, hc, ((eq_div_iff (ne_of_gt (sub_pos.mpr huv))).mp hslope).symm⟩

/-- When $\mathbf{a} \ne 0$ and $\mathbf{h}^T \mathbf{a} \ne 0$, the symmetric unclipped rate
$R_m$ is strictly increasing on $[0, \infty)$ (`T_W_Com_v2.tex:346, 426`). -/
theorem rawRateSym_strictMonoOn {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    StrictMonoOn (rawRateSym h a) (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  obtain ⟨c, hc, hmul⟩ := exists_mvt_rawRateSym h ha hx hxy
  have hpos := rawRateSymDeriv_pos h ha (le_trans hx (le_of_lt hc.1)) hinner
  have hdiff_pos : 0 < rawRateSym h a y - rawRateSym h a x := by
    rw [hmul]; exact mul_pos hpos (sub_pos.mpr hxy)
  linarith

/-- First-order concavity inequality for $R_m$ (`T_W_Com_v2.tex:409`): for $\mathbf{a} \ne 0$ and
$x, y \ge 0$,
$$R_m(y) - R_m(x) \le R_m'(x) (y - x).$$ -/
theorem rawRateSym_sub_le_deriv_mul (h : Vec L) {a : Vec L} (ha : a ≠ 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rawRateSym h a y - rawRateSym h a x ≤ rawRateSymDeriv h a x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hc, hmul⟩ := exists_mvt_rawRateSym h ha hx hxy
    rw [hmul]
    exact mul_le_mul_of_nonneg_right
      (rawRateSymDeriv_antitoneOn h ha hx (le_trans hx (le_of_lt hc.1)) (le_of_lt hc.1))
      (le_of_lt (sub_pos.mpr hxy))
  · simp
  · obtain ⟨c, hc, hmul⟩ := exists_mvt_rawRateSym h ha hy hyx
    have hge := rawRateSymDeriv_antitoneOn h ha (le_trans hy (le_of_lt hc.1)) hx (le_of_lt hc.2)
    have hmul_ge : rawRateSymDeriv h a x * (x - y) ≤ rawRateSym h a x - rawRateSym h a y := by
      rw [hmul]; exact mul_le_mul_of_nonneg_right hge (le_of_lt (sub_pos.mpr hyx))
    linarith

/-- Strict first-order concavity inequality for $R_m$: when $\mathbf{a} \ne 0$,
$\mathbf{h}^T \mathbf{a} \ne 0$, $x, y \ge 0$, and $x \ne y$,
$$R_m(y) - R_m(x) < R_m'(x) (y - x).$$ -/
theorem rawRateSym_sub_lt_deriv_mul {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    rawRateSym h a y - rawRateSym h a x < rawRateSymDeriv h a x * (y - x) := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨c, hc, hmul⟩ := exists_mvt_rawRateSym h ha hx hxy
    rw [hmul]
    exact mul_lt_mul_of_pos_right
      (rawRateSymDeriv_strictAntiOn ha hinner hx (le_trans hx (le_of_lt hc.1)) hc.1)
      (sub_pos.mpr hxy)
  · obtain ⟨c, hc, hmul⟩ := exists_mvt_rawRateSym h ha hy hyx
    have hgt := rawRateSymDeriv_strictAntiOn ha hinner (le_trans hy (le_of_lt hc.1)) hx hc.2
    have hmul_gt : rawRateSymDeriv h a x * (x - y) < rawRateSym h a x - rawRateSym h a y := by
      rw [hmul]; exact mul_lt_mul_of_pos_right hgt (sub_pos.mpr hyx)
    linarith

end KKTPolynomialAndDerivatives

section KKTSolutionAndLemma3

variable {L M : ℕ}

/-- Closed-form KKT power function $P_m^{\mathrm{KKT}}(\lambda)$ for problem $DP2^{(s)}$
(Equation (11), `T_W_Com_v2.tex:305-310`):
$$P_m^{\mathrm{KKT}}(\lambda) = \begin{cases}
\frac{1}{\lambda} - \frac{1}{\|\mathbf{h}_m\|^2}, &
  \text{if } \mathbf{h}_m \text{ is collinear with } \mathbf{a}, \\[4pt]
\frac{-b_m + \sqrt{b_m^2 - 4 d_m c_m(\lambda)}}{2 d_m}, &
  \text{if } \mathbf{h}_m \text{ is not collinear with } \mathbf{a}.
\end{cases}$$ -/
noncomputable def pKKT (h a : Vec L) (lam : ℝ) : ℝ := by
  classical
  exact if AreCollinear h a then
    1 / lam - 1 / ‖h‖ ^ 2
  else
    (-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (2 * kktD h a)

theorem pKKT_collinear {h a : Vec L} (hcol : AreCollinear h a) (lam : ℝ) :
    pKKT h a lam = 1 / lam - 1 / ‖h‖ ^ 2 := by
  classical
  simp only [pKKT, hcol, ↓reduceIte]

theorem pKKT_not_collinear {h a : Vec L} (hnotcol : ¬AreCollinear h a) (lam : ℝ) :
    pKKT h a lam =
      (-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (2 * kktD h a) := by
  classical
  simp only [pKKT, hnotcol, ↓reduceIte]

/-- Auxiliary linear factor identity: $d_m P_m^{\mathrm{KKT}}(\lambda) + b_m > 0$ for
$\mathbf{a} \ne 0$ and $\mathbf{h} \ne 0$. -/
theorem kktD_mul_pKKT_add_kktB_pos {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    (lam : ℝ) :
    0 < kktD h a * pKKT h a lam + kktB h a := by
  have hb : 0 < kktB h a := kktB_pos hh ha
  by_cases hcol : AreCollinear h a
  · have hd0 : kktD h a = 0 := (kktD_eq_zero_iff h ha).mpr hcol
    rw [hd0, zero_mul, zero_add]; exact hb
  · rw [pKKT_not_collinear hcol]
    have hd_ne : kktD h a ≠ 0 := ne_of_gt ((kktD_pos_iff h ha).mpr hcol)
    have heq :
        kktD h a *
            ((-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (2 * kktD h a)) +
          kktB h a =
        (kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / 2 := by
      field_simp [hd_ne]; ring
    rw [heq]
    have hsqrt : 0 ≤ √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam) := Real.sqrt_nonneg _
    linarith

/-- Equation (16) (`\label{eq_optimal_solution_T3}`, `T_W_Com_v2.tex:335-338`): for
$\mathbf{a} \ne 0$, $\mathbf{h} \ne 0$, and $\lambda > 0$, $P_m^{\mathrm{KKT}}(\lambda)$
satisfies the quadratic KKT equation
$$d_m (P_m^{\mathrm{KKT}}(\lambda))^2 + b_m P_m^{\mathrm{KKT}}(\lambda) + c_m(\lambda) = 0.$$ -/
theorem eq_optimal_solution_T3 {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    kktD h a * (pKKT h a lam) ^ 2 + kktB h a * pKKT h a lam + kktC h a lam = 0 := by
  by_cases hcol : AreCollinear h a
  · rw [pKKT_collinear hcol]
    have hmis0 : misalignment h a = 0 := (misalignment_eq_zero_iff h ha).mpr hcol
    have hd0 : kktD h a = 0 := (kktD_eq_zero_iff h ha).mpr hcol
    have hinner_sq : ⟪h, a⟫_ℝ ^ 2 = ‖h‖ ^ 2 * ‖a‖ ^ 2 := by rw [misalignment_def] at hmis0; linarith
    have hb_eq : kktB h a = ‖h‖ ^ 2 * ‖a‖ ^ 2 := by rw [kktB_eq, hmis0, add_zero]
    rw [hd0, hb_eq, kktC_def, hinner_sq]
    have hh_ne : ‖h‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hh)
    field_simp [hh_ne, ne_of_gt hlam]; ring
  · rw [pKKT_not_collinear hcol]
    have hd_ne : kktD h a ≠ 0 := ne_of_gt ((kktD_pos_iff h ha).mpr hcol)
    have hdisc : 0 ≤ (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam :=
      kkt_discriminant_nonneg h a hlam
    have hcalc :
        kktD h a *
            ((-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (2 * kktD h a)) ^ 2 +
          kktB h a *
            ((-kktB h a + √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (2 * kktD h a)) +
          kktC h a lam =
        ((√((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) ^ 2 -
          ((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam)) / (4 * kktD h a) := by
      field_simp [hd_ne]; ring
    rw [hcalc, Real.sq_sqrt hdisc, sub_self, zero_div]

/-- Factored form of the quadratic KKT equation:
$P_m^{\mathrm{KKT}}(\lambda) (d_m P_m^{\mathrm{KKT}}(\lambda) + b_m) = -c_m(\lambda)$. -/
theorem pKKT_mul_linear_eq_neg_kktC {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    pKKT h a lam * (kktD h a * pKKT h a lam + kktB h a) = -kktC h a lam := by
  have hquad := eq_optimal_solution_T3 ha hh hlam; linarith

/-- For $\mathbf{a} \ne 0$, $\mathbf{h} \ne 0$, and $\lambda > 0$,
$P_m^{\mathrm{KKT}}(\lambda) \ge 0$ if and only if
$\lambda \le (\mathbf{h}^T \mathbf{a})^2 / \|\mathbf{a}\|^2$ (`T_W_Com_v2.tex:336-346`). -/
theorem pKKT_nonneg_iff {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ pKKT h a lam ↔ lam ≤ ⟪h, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 := by
  have hlin_pos := kktD_mul_pKKT_add_kktB_pos ha hh lam
  have hfact := pKKT_mul_linear_eq_neg_kktC ha hh hlam
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have h1 : 0 ≤ pKKT h a lam ↔ 0 ≤ pKKT h a lam * (kktD h a * pKKT h a lam + kktB h a) :=
    ⟨fun hp ↦ mul_nonneg hp (le_of_lt hlin_pos),
      fun hmul ↦ nonneg_of_mul_nonneg_left hmul hlin_pos⟩
  rw [h1, hfact, kktC_def, neg_sub, sub_nonneg, le_div_iff₀ hlam, mul_comm (‖a‖ ^ 2) lam,
    ← le_div_iff₀ ha_sq]

/-- For $\mathbf{a} \ne 0$, $\mathbf{h} \ne 0$, and $\lambda > 0$,
$P_m^{\mathrm{KKT}}(\lambda) > 0$ if and only if
$\lambda < (\mathbf{h}^T \mathbf{a})^2 / \|\mathbf{a}\|^2$ (`T_W_Com_v2.tex:336-346`). -/
theorem pKKT_pos_iff {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < pKKT h a lam ↔ lam < ⟪h, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 := by
  have hlin_pos := kktD_mul_pKKT_add_kktB_pos ha hh lam
  have hfact := pKKT_mul_linear_eq_neg_kktC ha hh hlam
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have h1 : 0 < pKKT h a lam ↔ 0 < pKKT h a lam * (kktD h a * pKKT h a lam + kktB h a) :=
    ⟨fun hp ↦ mul_pos hp hlin_pos,
      fun hmul ↦ pos_of_mul_pos_left hmul (le_of_lt hlin_pos)⟩
  rw [h1, hfact, kktC_def, neg_sub, sub_pos, lt_div_iff₀ hlam, mul_comm (‖a‖ ^ 2) lam,
    ← lt_div_iff₀ ha_sq]

/-- Equation (15) (`\label{eq_op_sol_T3_fraction}`, `T_W_Com_v2.tex:331-334`): whenever
$P_m^{\mathrm{KKT}}(\lambda) \ge 0$ (with $\mathbf{a} \ne 0$, $\mathbf{h} \ne 0$, and
$\lambda > 0$), the rescaled derivative at $P_m^{\mathrm{KKT}}(\lambda)$ equals $\lambda$. -/
theorem rawRateSymScaledDeriv_pKKT {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (hP : 0 ≤ pKKT h a lam) :
    rawRateSymScaledDeriv h a (pKKT h a lam) = lam := by
  have hquad := eq_optimal_solution_T3 ha hh hlam
  rw [kktC_def] at hquad
  have hden_eq : kktD h a * (pKKT h a lam) ^ 2 + kktB h a * pKKT h a lam + ‖a‖ ^ 2 =
      ⟪h, a⟫_ℝ ^ 2 / lam := by linarith
  have hden_pos := symRate_denom_poly_pos h ha hP
  have hinner_pos : 0 < ⟪h, a⟫_ℝ ^ 2 :=
    (div_pos_iff_of_pos_right hlam).mp (hden_eq ▸ hden_pos)
  rw [rawRateSymScaledDeriv_def, hden_eq, div_div_cancel₀ (ne_of_gt hinner_pos)]

theorem rawRateSymDeriv_pKKT {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) (hP : 0 ≤ pKKT h a lam) :
    rawRateSymDeriv h a (pKKT h a lam) = lam / (2 * Real.log 2) := by
  rw [rawRateSymDeriv_eq_scaled_div, rawRateSymScaledDeriv_pKKT ha hh hlam hP]

/-- Left-inverse property of `pKKT` and `rawRateSymScaledDeriv` on $[0, \infty)$: for
$\mathbf{a} \ne 0$, $\mathbf{h}^T \mathbf{a} \ne 0$, and $x \ge 0$,
$P^{\mathrm{KKT}}(\text{rawRateSymScaledDeriv}(\mathbf{h}, \mathbf{a}, x)) = x$. -/
theorem pKKT_rawRateSymScaledDeriv {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) :
    pKKT h a (rawRateSymScaledDeriv h a x) = x := by
  have hh : h ≠ 0 := by rintro rfl; exact hinner (by simp)
  set lam := rawRateSymScaledDeriv h a x
  have hden_pos : 0 < kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2 := symRate_denom_poly_pos h ha hx
  have hinner_pos : 0 < ⟪h, a⟫_ℝ ^ 2 := sq_pos_of_ne_zero hinner
  have hlam_pos : 0 < lam := div_pos hinner_pos hden_pos
  have hx_quad : kktD h a * x ^ 2 + kktB h a * x + kktC h a lam = 0 := by
    rw [kktC_def, show lam = ⟪h, a⟫_ℝ ^ 2 / (kktD h a * x ^ 2 + kktB h a * x + ‖a‖ ^ 2) from rfl,
      div_div_cancel₀ (ne_of_gt hinner_pos)]
    ring
  have hp_quad := eq_optimal_solution_T3 ha hh hlam_pos
  have hdiff : (pKKT h a lam - x) * ((kktD h a * pKKT h a lam + kktB h a) + kktD h a * x) = 0 := by
    linarith
  have hfactor_pos : 0 < (kktD h a * pKKT h a lam + kktB h a) + kktD h a * x :=
    add_pos_of_pos_of_nonneg (kktD_mul_pKKT_add_kktB_pos ha hh lam)
      (mul_nonneg (kktD_nonneg h a) hx)
  rcases mul_eq_zero.mp hdiff with hsub | hfac
  · exact sub_eq_zero.mp hsub
  · linarith

/-- Monotonicity of $P_m^{\mathrm{KKT}}(\lambda)$ (`T_W_Com_v2.tex:349`): for $\mathbf{a} \ne 0$
and $0 < \lambda_1 \le \lambda_2$, $P_m^{\mathrm{KKT}}(\lambda_2) \le
P_m^{\mathrm{KKT}}(\lambda_1)$. -/
theorem pKKT_antitone {h a : Vec L} (ha : a ≠ 0) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hle : lam1 ≤ lam2) :
    pKKT h a lam2 ≤ pKKT h a lam1 := by
  by_cases hcol : AreCollinear h a
  · rw [pKKT_collinear hcol, pKKT_collinear hcol]
    have hinv : 1 / lam2 ≤ 1 / lam1 := one_div_le_one_div_of_le hlam1 hle
    linarith
  · rw [pKKT_not_collinear hcol, pKKT_not_collinear hcol]
    have hd : 0 < kktD h a := (kktD_pos_iff h ha).mpr hcol
    have hdisc_le :
        (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam2 ≤
          (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam1 := by
      rw [kkt_discriminant_eq, kkt_discriminant_eq]
      have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 4 * kktD h a * ⟪h, a⟫_ℝ ^ 2 by positivity)
        hlam1 hle
      linarith
    have hsqrt_le := Real.sqrt_le_sqrt hdisc_le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Strict antitonicity of $P_m^{\mathrm{KKT}}(\lambda)$ when $\mathbf{a} \ne 0$ and
$\mathbf{h}^T \mathbf{a} \ne 0$ (`T_W_Com_v2.tex:349, 426`): for $0 < \lambda_1 < \lambda_2$,
$P_m^{\mathrm{KKT}}(\lambda_2) < P_m^{\mathrm{KKT}}(\lambda_1)$. -/
theorem pKKT_strictAnti {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0)
    {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlt : lam1 < lam2) :
    pKKT h a lam2 < pKKT h a lam1 := by
  have hlam2 : 0 < lam2 := lt_trans hlam1 hlt
  by_cases hcol : AreCollinear h a
  · rw [pKKT_collinear hcol, pKKT_collinear hcol]
    have hinv : 1 / lam2 < 1 / lam1 := one_div_lt_one_div_of_lt hlam1 hlt
    linarith
  · rw [pKKT_not_collinear hcol, pKKT_not_collinear hcol]
    have hd : 0 < kktD h a := (kktD_pos_iff h ha).mpr hcol
    have hdisc2_nonneg := kkt_discriminant_nonneg h a hlam2
    have hdisc_lt :
        (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam2 <
          (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam1 := by
      rw [kkt_discriminant_eq, kkt_discriminant_eq]
      have hnum_pos : 0 < 4 * kktD h a * ⟪h, a⟫_ℝ ^ 2 :=
        mul_pos (mul_pos (by norm_num) hd) (sq_pos_of_ne_zero hinner)
      have hdiv := div_lt_div_of_pos_left hnum_pos hlam1 hlt
      linarith
    have hsqrt_lt := Real.sqrt_lt_sqrt hdisc2_nonneg hdisc_lt
    exact div_lt_div_of_pos_right (by linarith) (by linarith)

private theorem rawRateSymDeriv_posPart_pKKT_mul_le {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lamStar y : ℝ} (hlam : 0 < lamStar) (hy : 0 ≤ y) :
    rawRateSymDeriv h a (posPart (pKKT h a lamStar)) * (y - posPart (pKKT h a lamStar)) ≤
      (lamStar / (2 * Real.log 2)) * (y - posPart (pKKT h a lamStar)) := by
  set x := posPart (pKKT h a lamStar)
  by_cases hp : 0 ≤ pKKT h a lamStar
  · have hx_eq : x = pKKT h a lamStar := posPart_eq_self_iff.mpr hp
    rw [hx_eq, rawRateSymDeriv_pKKT ha hh hlam hp]
  · push Not at hp
    have hx0 : x = 0 := posPart_eq_zero_iff.mpr (le_of_lt hp)
    rw [hx0, sub_zero]
    have hlam_gt : ⟪h, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 < lamStar := by
      by_contra hle; push Not at hle
      linarith [(pKKT_nonneg_iff ha hh hlam).mpr hle]
    have hderiv0 : rawRateSymDeriv h a 0 = (⟪h, a⟫_ℝ ^ 2 / ‖a‖ ^ 2) / (2 * Real.log 2) := by
      rw [rawRateSymDeriv_def]; simp [div_eq_mul_inv, mul_comm]
    have hlog_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hderiv_le : rawRateSymDeriv h a 0 ≤ lamStar / (2 * Real.log 2) := by
      rw [hderiv0]
      exact div_le_div_of_nonneg_right (le_of_lt hlam_gt) (le_of_lt hlog_pos)
    exact mul_le_mul_of_nonneg_right hderiv_le hy

/-- Pointwise KKT upper bound for $(P_m^{\mathrm{KKT}}(\lambda^*))^+$: for $\mathbf{a} \ne 0$,
$\mathbf{h} \ne 0$, $\lambda^* > 0$, and $y \ge 0$,
$$R_m(y) - R_m((P_m^{\mathrm{KKT}}(\lambda^*))^+) \le
\frac{\lambda^*}{2 \ln 2} \left(y - (P_m^{\mathrm{KKT}}(\lambda^*))^+\right).$$ -/
theorem rawRateSym_sub_posPart_pKKT_le {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lamStar y : ℝ} (hlam : 0 < lamStar) (hy : 0 ≤ y) :
    rawRateSym h a y - rawRateSym h a (posPart (pKKT h a lamStar)) ≤
      (lamStar / (2 * Real.log 2)) * (y - posPart (pKKT h a lamStar)) :=
  le_trans (rawRateSym_sub_le_deriv_mul h ha (posPart_nonneg _) hy)
    (rawRateSymDeriv_posPart_pKKT_mul_le ha hh hlam hy)

/-- Strict pointwise KKT upper bound for $(P_m^{\mathrm{KKT}}(\lambda^*))^+$: for
$\mathbf{a} \ne 0$, $\mathbf{h} \ne 0$, $\lambda^* > 0$, $y \ge 0$, and
$y \ne (P_m^{\mathrm{KKT}}(\lambda^*))^+$,
$$R_m(y) - R_m((P_m^{\mathrm{KKT}}(\lambda^*))^+) <
\frac{\lambda^*}{2 \ln 2} \left(y - (P_m^{\mathrm{KKT}}(\lambda^*))^+\right).$$ -/
theorem rawRateSym_sub_posPart_pKKT_lt {h a : Vec L} (ha : a ≠ 0) (hh : h ≠ 0)
    {lamStar y : ℝ} (hlam : 0 < lamStar) (hy : 0 ≤ y)
    (hne : y ≠ posPart (pKKT h a lamStar)) :
    rawRateSym h a y - rawRateSym h a (posPart (pKKT h a lamStar)) <
      (lamStar / (2 * Real.log 2)) * (y - posPart (pKKT h a lamStar)) := by
  by_cases hinner : ⟪h, a⟫_ℝ = 0
  · have hp_neg : pKKT h a lamStar ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hle := (pKKT_nonneg_iff ha hh hlam).mp (le_of_lt hgt)
      rw [hinner] at hle; simp at hle; linarith
    have hx0 : posPart (pKKT h a lamStar) = 0 := posPart_eq_zero_iff.mpr hp_neg
    rw [hx0] at hne ⊢
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
    have hrate_eq : rawRateSym h a y = rawRateSym h a 0 := by
      have hmis : misalignment h a = ‖h‖ ^ 2 * ‖a‖ ^ 2 := by
        rw [misalignment_def, hinner]; ring
      have hnum_pos : 0 < 1 + y * ‖h‖ ^ 2 := symRate_num_pos h hy
      have hratio : (1 + y * ‖h‖ ^ 2) / (‖a‖ ^ 2 + y * misalignment h a) = (‖a‖ ^ 2)⁻¹ := by
        rw [hmis, show ‖a‖ ^ 2 + y * (‖h‖ ^ 2 * ‖a‖ ^ 2) = (1 + y * ‖h‖ ^ 2) * ‖a‖ ^ 2 by ring,
          div_mul_eq_div_div, div_self (ne_of_gt hnum_pos), one_div]
      rw [rawRateSym_zero]
      change (1 / 2 : ℝ) * Real.logb 2 ((1 + y * ‖h‖ ^ 2) / (‖a‖ ^ 2 + y * misalignment h a)) = _
      rw [hratio]
    rw [hrate_eq, sub_self, sub_zero]
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · exact lt_of_lt_of_le
      (rawRateSym_sub_lt_deriv_mul ha hinner (posPart_nonneg _) hy (Ne.symm hne))
      (rawRateSymDeriv_posPart_pKKT_mul_le ha hh hlam hy)

/-- Continuity of $\lambda \mapsto P_m^{\mathrm{KKT}}(\lambda)$ on $(0, \infty)$. -/
theorem continuousOn_pKKT (h a : Vec L) : ContinuousOn (pKKT h a) (Ioi 0) := by
  by_cases hcol : AreCollinear h a
  · refine ContinuousOn.congr ?_ (fun lam _ ↦ pKKT_collinear hcol lam)
    exact (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx).sub continuousOn_const
  · refine ContinuousOn.congr ?_ (fun lam _ ↦ pKKT_not_collinear hcol lam)
    have hc : ContinuousOn (fun lam ↦ kktC h a lam) (Ioi 0) := by
      refine ContinuousOn.congr ?_ (fun lam _ ↦ kktC_def h a lam)
      exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx)
    have hdisc : ContinuousOn (fun lam ↦ (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam) (Ioi 0) :=
      continuousOn_const.sub (continuousOn_const.mul hc)
    exact (continuousOn_const.add (Real.continuous_sqrt.comp_continuousOn hdisc)).div_const _

/-- Continuity of $\lambda \mapsto (P_m^{\mathrm{KKT}}(\lambda))^+$ on $(0, \infty)$. -/
theorem continuousOn_posPart_pKKT (h a : Vec L) :
    ContinuousOn (fun lam ↦ posPart (pKKT h a lam)) (Ioi 0) :=
  Continuous.comp_continuousOn (continuous_const.max continuous_id) (continuousOn_pKKT h a)

/-- Explicit square-root lower bound on $P_m^{\mathrm{KKT}}(\lambda)$ in the non-collinear regime
($\neg\mathrm{AreCollinear}(\mathbf{h}, \mathbf{a})$, $\mathbf{a} \ne 0$, $\lambda > 0$):
$$\frac{|\mathbf{h}^T \mathbf{a}|}{\sqrt{d_m}} \sqrt{\frac{1}{\lambda}} - \frac{b_m}{2 d_m}
\le P_m^{\mathrm{KKT}}(\lambda).$$ -/
theorem pKKT_ge_sqrt_inv_lam {h a : Vec L} (hnotcol : ¬AreCollinear h a)
    (ha : a ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (|⟪h, a⟫_ℝ| / √(kktD h a)) * √(1 / lam) - kktB h a / (2 * kktD h a) ≤ pKKT h a lam := by
  have hd : 0 < kktD h a := (kktD_pos_iff h ha).mpr hnotcol
  have hsd_pos : 0 < √(kktD h a) := Real.sqrt_pos.mpr hd
  rw [pKKT_not_collinear hnotcol]
  set t := 2 * √(kktD h a) * |⟪h, a⟫_ℝ| * √(1 / lam)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_sq : t ^ 2 = 4 * kktD h a * ⟪h, a⟫_ℝ ^ 2 / lam := by
    dsimp only [t]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hd), sq_abs,
      Real.sq_sqrt (by positivity)]
    ring
  have hdisc_ge : t ^ 2 ≤ (kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam := by
    rw [ht_sq, kkt_discriminant_eq]
    have h4 : 0 ≤ ⟪h, a⟫_ℝ ^ 4 := by positivity
    linarith
  have ht_le_sqrt : t ≤ √((kktB h a) ^ 2 - 4 * kktD h a * kktC h a lam) := by
    rw [← Real.sqrt_sq ht_nonneg]
    exact Real.sqrt_le_sqrt hdisc_ge
  have hrew : (|⟪h, a⟫_ℝ| / √(kktD h a)) * √(1 / lam) - kktB h a / (2 * kktD h a) =
      (-kktB h a + t) / (2 * kktD h a) := by
    dsimp only [t]
    have hsd_sq : √(kktD h a) ^ 2 = kktD h a := Real.sq_sqrt (le_of_lt hd)
    field_simp [ne_of_gt hd, ne_of_gt hsd_pos]
    nlinarith [hsd_sq]
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Divergence of $P_m^{\mathrm{KKT}}(\lambda)$ to $+\infty$ as $\lambda \to 0^+$ whenever
$\mathbf{a} \ne 0$ and $\mathbf{h}^T \mathbf{a} \ne 0$. -/
theorem tendsto_pKKT_nhdsWithin_zero {h a : Vec L} (ha : a ≠ 0) (hinner : ⟪h, a⟫_ℝ ≠ 0) :
    Tendsto (pKKT h a) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro B
  by_cases hcol : AreCollinear h a
  · set M := max 1 (B + 1 / ‖h‖ ^ 2)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM_pos)] with lam hlam
    rw [pKKT_collinear hcol]
    have hinv : M < 1 / lam :=
      (lt_one_div hlam.1 hM_pos).mp hlam.2
    have hBM : B + 1 / ‖h‖ ^ 2 ≤ M := le_max_right _ _
    linarith
  · have hd : 0 < kktD h a := (kktD_pos_iff h ha).mpr hcol
    set c := |⟪h, a⟫_ℝ| / √(kktD h a)
    set d0 := kktB h a / (2 * kktD h a)
    have hc_pos : 0 < c := div_pos (abs_pos.mpr hinner) (Real.sqrt_pos.mpr hd)
    set M := max 1 ((B + d0) / c)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr (sq_pos_of_pos hM_pos))] with lam hlam
    have hinv : M ^ 2 < 1 / lam :=
      (lt_one_div hlam.1 (sq_pos_of_pos hM_pos)).mp hlam.2
    have hsqrt : M ≤ √(1 / lam) := Real.le_sqrt_of_sq_le (le_of_lt hinv)
    have hBM : (B + d0) / c ≤ M := le_max_right _ _
    have hcM : B + d0 ≤ c * √(1 / lam) := by
      have h1 : B + d0 ≤ c * M := (div_le_iff₀' hc_pos).mp hBM
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc_pos))
    have hbound := pKKT_ge_sqrt_inv_lam hcol ha hlam.1
    linarith

/-- Existence and uniqueness of the positive Lagrange multiplier $\lambda^* > 0$ solving
$\sum_{m \in \mathcal{S}} f_m (P_m^{\mathrm{KKT}}(\lambda^*))^+ = \bar{P}$
(Lemma 3, Equation (10), `T_W_Com_v2.tex:295-303`). -/
theorem existsUnique_kkt_multiplier (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (hS : ∀ m ∈ S, model.h m ≠ 0) (hAlign : ∃ m ∈ S, ⟪model.h m, model.a⟫_ℝ ≠ 0)
    (hPbar : 0 < model.Pbar) :
    ∃! lamStar : ℝ, 0 < lamStar ∧
      (∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lamStar)) = model.Pbar := by
  set q : ℝ → ℝ := fun lam ↦ ∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lam)
  have hq_cont : ContinuousOn q (Ioi 0) := by
    have hsum : ∀ s : Finset (Fin M),
        ContinuousOn (fun lam ↦ ∑ m ∈ s, model.f m * posPart (pKKT (model.h m) model.a lam))
          (Ioi 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact (continuousOn_const.mul (continuousOn_posPart_pKKT (model.h m) model.a)).add ih
    exact hsum S
  set lamHi := max 1 (1 + ∑ m ∈ S, ⟪model.h m, model.a⟫_ℝ ^ 2 / ‖model.a‖ ^ 2)
  have hlamHi_pos : 0 < lamHi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq_hi : q lamHi = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hterm_le : ⟪model.h m, model.a⟫_ℝ ^ 2 / ‖model.a‖ ^ 2 ≤
        ∑ k ∈ S, ⟪model.h k, model.a⟫_ℝ ^ 2 / ‖model.a‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ⟪model.h k, model.a⟫_ℝ ^ 2 / ‖model.a‖ ^ 2)
        (fun k _ ↦ by positivity) hm
    have hlt : ⟪model.h m, model.a⟫_ℝ ^ 2 / ‖model.a‖ ^ 2 < lamHi :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hp_neg : pKKT (model.h m) model.a lamHi ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [(pKKT_nonneg_iff model.a_ne_zero (hS m hm) hlamHi_pos).mp (le_of_lt hpos)]
    rw [posPart_eq_zero_iff.mpr hp_neg, mul_zero]
  obtain ⟨m0, hm0, hinner0⟩ := hAlign
  have hev1 : ∀ᶠ lam in nhdsWithin 0 (Ioi 0), lam ∈ Ioo 0 lamHi :=
    Ioo_mem_nhdsGT hlamHi_pos
  have hev2 : ∀ᶠ lam in nhdsWithin 0 (Ioi 0),
      model.Pbar / model.f m0 ≤ pKKT (model.h m0) model.a lam :=
    (tendsto_atTop.mp (tendsto_pKKT_nhdsWithin_zero model.a_ne_zero hinner0))
      (model.Pbar / model.f m0)
  obtain ⟨lamLo, ⟨hlamLo_pos, hlamLo_lt⟩, hlo_ge⟩ := (hev1.and hev2).exists
  have hq_lo : model.Pbar ≤ q lamLo := by
    have hterm : model.Pbar ≤ model.f m0 * posPart (pKKT (model.h m0) model.a lamLo) := by
      have h1 : model.Pbar ≤ model.f m0 * pKKT (model.h m0) model.a lamLo :=
        (div_le_iff₀' (model.f_pos m0)).mp hlo_ge
      exact le_trans h1 (mul_le_mul_of_nonneg_left (self_le_posPart _) (model.f_nonneg m0))
    exact le_trans hterm
      (Finset.single_le_sum (f := fun k ↦ model.f k * posPart (pKKT (model.h k) model.a lamLo))
        (fun k _ ↦ mul_nonneg (model.f_nonneg k) (posPart_nonneg _)) hm0)
  have hsub : Icc lamLo lamHi ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hlamLo_pos hx.1
  obtain ⟨lamStar, hmem, hq_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hlamLo_lt) (hq_cont.mono hsub)
      ⟨by rw [hq_hi]; exact le_of_lt hPbar, hq_lo⟩
  have hstrict : ∀ {l1 l2 : ℝ}, 0 < l1 → l1 < l2 → 0 < q l2 → q l2 < q l1 := by
    intro l1 l2 hl1 hlt hq2
    have hl2 : 0 < l2 := lt_trans hl1 hlt
    have hex : ∃ m ∈ S, 0 < model.f m * posPart (pKKT (model.h m) model.a l2) := by
      by_contra hall; push Not at hall
      have hle : q l2 ≤ 0 := Finset.sum_nonpos hall
      linarith
    obtain ⟨m, hm, hm_pos⟩ := hex
    have hp2_pos : 0 < pKKT (model.h m) model.a l2 :=
      posPart_pos_iff.mp (pos_of_mul_pos_right hm_pos (model.f_nonneg m))
    have hinner_m : ⟪model.h m, model.a⟫_ℝ ≠ 0 := by
      intro h0
      have hlt2 := (pKKT_pos_iff model.a_ne_zero (hS m hm) hl2).mp hp2_pos
      rw [h0] at hlt2; simp at hlt2; linarith
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
      (posPart_mono (pKKT_antitone model.a_ne_zero hl1 (le_of_lt hlt))) (model.f_nonneg k))
      ⟨m, hm, mul_lt_mul_of_pos_left ?_ (model.f_pos m)⟩
    have hp_lt := pKKT_strictAnti model.a_ne_zero hinner_m hl1 hlt
    rw [posPart_eq_self_iff.mpr (le_of_lt hp2_pos),
      posPart_eq_self_iff.mpr (le_of_lt (lt_trans hp2_pos hp_lt))]
    exact hp_lt
  refine ⟨lamStar, ⟨lt_of_lt_of_le hlamLo_pos hmem.1, hq_eq⟩, fun lam' ⟨hlam', hq'⟩ ↦ ?_⟩
  rcases lt_trichotomy lam' lamStar with hlt | heq | hgt
  · have := hstrict hlam' hlt (by rw [hq_eq]; exact hPbar); linarith
  · exact heq
  · have hq_lam'_pos : 0 < q lam' := by change 0 < ∑ m ∈ S, _; rw [hq']; exact hPbar
    have := hstrict (lt_of_lt_of_le hlamLo_pos hmem.1) hgt hq_lam'_pos; linarith

/-- Lemma 3 (`\label{lem_optimal_solution_simple}`, Equations (9)–(18), `T_W_Com_v2.tex:295-347`):
for any support set $\mathcal{S} \subseteq \{1, \ldots, M\}$ of nonzero channel states
($\mathbf{h}_m \ne 0$ for all $m \in \mathcal{S}$) and multiplier $\lambda^* > 0$, if
$P_m^* = (P_m^{\mathrm{KKT}}(\lambda^*))^+$ satisfies the power equality constraint
$\sum_{m \in \mathcal{S}} f_m P_m^* = \bar{P}$, then $P^*$ is a global optimal solution of problem
$DP2^{(s)}$ on $\mathcal{S}$. -/
theorem isOptimalDP2Sym_posPart_pKKT (model : DiscreteFadingModel L M)
    (S : Finset (Fin M)) (hS : ∀ m ∈ S, model.h m ≠ 0)
    {lamStar : ℝ} (hlam : 0 < lamStar)
    (hsum : (∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lamStar)) = model.Pbar) :
    IsOptimalDP2Sym model S (fun m ↦ posPart (pKKT (model.h m) model.a lamStar)) := by
  set Pstar : SymmetricPolicy M := fun m ↦ posPart (pKKT (model.h m) model.a lamStar)
  have hFeas : IsFeasibleDP2Sym model S Pstar :=
    { nonneg := fun m _ ↦ posPart_nonneg _
      avg_power_le := le_of_eq hsum }
  refine ⟨hFeas, fun P hP ↦ ?_⟩
  have hterm :
      ∀ m ∈ S,
        model.f m * rawRateSym (model.h m) model.a (P m) -
          model.f m * rawRateSym (model.h m) model.a (Pstar m) ≤
        (lamStar / (2 * Real.log 2)) * (model.f m * P m - model.f m * Pstar m) := by
    intro m hm
    have hbound :=
      rawRateSym_sub_posPart_pKKT_le model.a_ne_zero (hS m hm) hlam (hP.nonneg m hm)
    have hmul := mul_le_mul_of_nonneg_left hbound (model.f_nonneg m)
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum] at hsum_le
  have hlog_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hrhs_nonpos :
      (lamStar / (2 * Real.log 2)) * ((∑ m ∈ S, model.f m * P m) - model.Pbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hlam) (le_of_lt hlog_pos))
      (sub_nonpos.mpr hP.avg_power_le)
  change (∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (P m)) ≤
    ∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (Pstar m)
  linarith

/-- Uniqueness of the optimal policy for $DP2^{(s)}$ on $\mathcal{S}$: any optimal policy $P^*$ of
$DP2^{(s)}$ must agree on $\mathcal{S}$ with $(P_m^{\mathrm{KKT}}(\lambda^*))^+$. -/
theorem eq_posPart_pKKT_of_isOptimalDP2Sym (model : DiscreteFadingModel L M)
    (S : Finset (Fin M)) (hS : ∀ m ∈ S, model.h m ≠ 0)
    {lamStar : ℝ} (hlam : 0 < lamStar)
    (hsum : (∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lamStar)) = model.Pbar)
    {Pstar : SymmetricPolicy M} (hOpt : IsOptimalDP2Sym model S Pstar) :
    ∀ m ∈ S, Pstar m = posPart (pKKT (model.h m) model.a lamStar) := by
  set Pkkt : SymmetricPolicy M := fun m ↦ posPart (pKKT (model.h m) model.a lamStar)
  have hFeas : IsFeasibleDP2Sym model S Pkkt :=
    { nonneg := fun m _ ↦ posPart_nonneg _
      avg_power_le := le_of_eq hsum }
  have hobj_ge : dp2SymObj model S Pkkt ≤ dp2SymObj model S Pstar := hOpt.2 Pkkt hFeas
  intro m0 hm0
  by_contra hne
  have hle : ∀ m ∈ S,
      model.f m * rawRateSym (model.h m) model.a (Pstar m) -
        model.f m * rawRateSym (model.h m) model.a (Pkkt m) ≤
      (lamStar / (2 * Real.log 2)) * (model.f m * Pstar m - model.f m * Pkkt m) := by
    intro m hm
    have hmul := mul_le_mul_of_nonneg_left
      (rawRateSym_sub_posPart_pKKT_le model.a_ne_zero (hS m hm) hlam (hOpt.1.nonneg m hm))
      (model.f_nonneg m)
    linarith
  have hlt :
      model.f m0 * rawRateSym (model.h m0) model.a (Pstar m0) -
        model.f m0 * rawRateSym (model.h m0) model.a (Pkkt m0) <
      (lamStar / (2 * Real.log 2)) * (model.f m0 * Pstar m0 - model.f m0 * Pkkt m0) := by
    have hmul := mul_lt_mul_of_pos_left
      (rawRateSym_sub_posPart_pKKT_lt model.a_ne_zero (hS m0 hm0) hlam (hOpt.1.nonneg m0 hm0) hne)
      (model.f_pos m0)
    linarith
  have hsum_lt := Finset.sum_lt_sum hle ⟨m0, hm0, hlt⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum] at hsum_lt
  have hlog_pos : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hrhs_nonpos :
      (lamStar / (2 * Real.log 2)) * ((∑ m ∈ S, model.f m * Pstar m) - model.Pbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (le_of_lt hlam) (le_of_lt hlog_pos))
      (sub_nonpos.mpr hOpt.1.avg_power_le)
  have hobj_lt : dp2SymObj model S Pstar < dp2SymObj model S Pkkt := by
    change (∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (Pstar m)) <
      ∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (Pkkt m)
    linarith
  linarith

/-- Full Lemma 3 (`\label{lem_optimal_solution_simple}`, `T_W_Com_v2.tex:295-347`): for any support
set $\mathcal{S}$ of nonzero channel states containing at least one state with
$\mathbf{h}_m^T \mathbf{a} \ne 0$ and any positive power budget $\bar{P} > 0$, there exists a
unique Lagrange multiplier $\lambda^* > 0$ such that
$\sum_{m \in \mathcal{S}} f_m (P_m^{\mathrm{KKT}}(\lambda^*))^+ = \bar{P}$, the policy
$P_m^* = (P_m^{\mathrm{KKT}}(\lambda^*))^+$ is globally optimal for $DP2^{(s)}$, and every optimal
solution of $DP2^{(s)}$ agrees with $P^*$ on $\mathcal{S}$. -/
theorem lem_optimal_solution_simple (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (hS : ∀ m ∈ S, model.h m ≠ 0) (hAlign : ∃ m ∈ S, ⟪model.h m, model.a⟫_ℝ ≠ 0)
    (hPbar : 0 < model.Pbar) :
    ∃! lamStar : ℝ, 0 < lamStar ∧
      (∑ m ∈ S, model.f m * posPart (pKKT (model.h m) model.a lamStar)) = model.Pbar ∧
      IsOptimalDP2Sym model S (fun m ↦ posPart (pKKT (model.h m) model.a lamStar)) ∧
      ∀ Pstar : SymmetricPolicy M, IsOptimalDP2Sym model S Pstar →
        ∀ m ∈ S, Pstar m = posPart (pKKT (model.h m) model.a lamStar) := by
  obtain ⟨lamStar, ⟨hlam, hsum⟩, huniq⟩ := existsUnique_kkt_multiplier model S hS hAlign hPbar
  refine ⟨lamStar, ⟨hlam, hsum, isOptimalDP2Sym_posPart_pKKT model S hS hlam hsum,
    fun Pstar hOpt ↦ eq_posPart_pKKT_of_isOptimalDP2Sym model S hS hlam hsum hOpt⟩,
    fun lam' h' ↦ huniq lam' ⟨h'.1, h'.2.1⟩⟩

end KKTSolutionAndLemma3

end Papers.arxiv_2411_09866
