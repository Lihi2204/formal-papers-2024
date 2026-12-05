module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Delplancke, Kris Thielemans,
   Matthias J. Ehrhardt, "Accelerated Convergent Motion Compensated Image Reconstruction",
   arXiv:2410.10503 (v1), https://arxiv.org/abs/2410.10503. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2410_10503.Model

/-!
# Convergence Rate Comparison for Motion-Compensated Image Reconstruction

Formalizes Section 2.2 (`summary.tex:395-411`) of Delplancke, Thielemans, and Ehrhardt
(`arXiv:2410.10503v1`): the per-epoch contraction factor $l(\kappa, n) =
(1 - 2 n^{-1} (1 + \sqrt{1 + \kappa})^{-1})^n$, the SPDHG and PDHG condition numbers
$\kappa^{\mathrm{SPDHG}}_N = \max_i \|A_i\|^2 / (\alpha N)$ and
$\kappa^{\mathrm{PDHG}}_N = \|(A_1, \dots, A_N)\|^2 / (\alpha N)$, the per-epoch linear
convergence rates $r^{\mathrm{SPDHG}}_N = l(\kappa^{\mathrm{SPDHG}}_N, N)$ and
$r^{\mathrm{PDHG}}_N = l(\kappa^{\mathrm{PDHG}}_N, 1)$, and the acceleration inequality
$l(\kappa / N, N) < l(\kappa, 1)$ for all $N \ge 2$ and $\kappa \ge 10$.

## Main declarations

- Rate factor & elementary bounds: `rateFactor`, `rateFactor_def`, `rateFactor_apply`,
  `rateFactor_zero`, `rateFactor_one`, `rateFactor_nonneg`, `rateFactor_lt_one`,
  `rateFactor_le_exp`.
- SPDHG & PDHG condition numbers and rates: `spdhgCondNumber`, `pdhgCondNumber`,
  `spdhgEpochRate`, `pdhgEpochRate`, `pdhgCondNumber_le_mul_spdhgCondNumber`.
- Rate comparison & acceleration: `rateFactor_div_lt_one_of_ge_ten`,
  `rateFactor_div_eq_one_at_one`, `exp_neg_one_lt_rateFactor_one_of_ge_ten`,
  `spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving`, `exists_mcir_acceleration_witness`.

## Source correspondence

- `summary.tex:401`: `rateFactor`, `rateFactor_le_exp`.
- `summary.tex:402-408` (Theorem 1): `spdhgCondNumber`, `pdhgCondNumber`, `spdhgEpochRate`,
  `pdhgEpochRate`.
- `summary.tex:409`: `rateFactor_div_lt_one_of_ge_ten`, `rateFactor_div_eq_one_at_one`,
  `exp_neg_one_lt_rateFactor_one_of_ge_ten`, `spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2410_10503

/-! ### 1. Per-Epoch Rate Factor and Elementary Bounds -/

section RateFactor

/-- Per-epoch contraction factor
$l(\kappa, n) = \bigl(1 - 2 n^{-1} (1 + \sqrt{1 + \kappa})^{-1}\bigr)^n$ (`summary.tex:401`). -/
@[expose] noncomputable def rateFactor (κ : ℝ) (n : ℕ) : ℝ :=
  (1 - 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹) ^ n

/-- Definitional formula for `rateFactor`. -/
theorem rateFactor_def (κ : ℝ) (n : ℕ) :
    rateFactor κ n = (1 - 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹) ^ n := rfl

/-- Evaluation formula for `rateFactor`. -/
@[simp, grind =]
theorem rateFactor_apply (κ : ℝ) (n : ℕ) :
    rateFactor κ n = (1 - 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹) ^ n := rfl

/-- At $n = 0$, `rateFactor κ 0 = 1`. -/
theorem rateFactor_zero (κ : ℝ) : rateFactor κ 0 = 1 := by
  simp [rateFactor]

/-- At $n = 1$, $l(\kappa, 1) = 1 - 2 (1 + \sqrt{1 + \kappa})^{-1}$. -/
theorem rateFactor_one (κ : ℝ) :
    rateFactor κ 1 = 1 - 2 * (1 + Real.sqrt (1 + κ))⁻¹ := by
  simp [rateFactor]

private lemma rateFactor_base_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ := by
  have hsqrt : 1 ≤ Real.sqrt (1 + κ) := Real.one_le_sqrt.mpr (by linarith)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : 2 ≤ (n : ℝ) * (1 + Real.sqrt (1 + κ)) := by nlinarith
  have hden_pos : 0 < (n : ℝ) * (1 + Real.sqrt (1 + κ)) := by linarith
  have hfrac : 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ ≤ 1 := by
    have heq : 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ =
        2 / ((n : ℝ) * (1 + Real.sqrt (1 + κ))) := by
      rw [div_eq_mul_inv, mul_inv, mul_assoc]
    rw [heq, div_le_one hden_pos]
    exact hden
  linarith

private lemma rateFactor_base_lt_one {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 1 + Real.sqrt (1 + κ) := by positivity
  have hpos : 0 < 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ := by positivity
  linarith

/-- Nonnegativity of the contraction factor $l(\kappa, n) \ge 0$ for $\kappa \ge 0$
and $n \ge 1$. -/
theorem rateFactor_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ rateFactor κ n :=
  pow_nonneg (rateFactor_base_nonneg hκ hn) n

/-- Strict contraction bound $l(\kappa, n) < 1$ for $\kappa \ge 0$ and $n \ge 1$. -/
theorem rateFactor_lt_one {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    rateFactor κ n < 1 :=
  pow_lt_one₀ (rateFactor_base_nonneg hκ hn) (rateFactor_base_lt_one hκ hn) (by omega)

/-- Exponential upper bound $l(\kappa / n, n) \le \exp(-2 / (1 + \sqrt{1 + \kappa / n}))$
for $\kappa \ge 0$ and $n \ge 1$, derived from $1 - x \le e^{-x}$. -/
theorem rateFactor_le_exp {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    rateFactor (κ / (n : ℝ)) n ≤ Real.exp (-2 / (1 + Real.sqrt (1 + κ / (n : ℝ)))) := by
  have hκn : 0 ≤ κ / (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  set x : ℝ := 2 * (n : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ / (n : ℝ)))⁻¹
  have hbase : 0 ≤ 1 - x := rateFactor_base_nonneg hκn hn
  have hstep : (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
    pow_le_pow_left₀ hbase (Real.one_sub_le_exp_neg x) n
  have hexp : (Real.exp (-x)) ^ n = Real.exp (-2 / (1 + Real.sqrt (1 + κ / (n : ℝ)))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [x]
    field_simp [hn_ne]
  simpa only [rateFactor_apply, x, hexp] using hstep

end RateFactor

/-! ### 2. SPDHG and PDHG Condition Numbers and Per-Epoch Rates -/

section ConditionNumbersAndRates

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Condition number of SPDHG with $N$ gates (`summary.tex:405`):
$\kappa^{\mathrm{SPDHG}}_N = \max_i \|A_i\|^2 / (\alpha N)$. -/
@[expose] noncomputable def spdhgCondNumber (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖gateOp A D i‖ ^ 2) /
    (α * (N : ℝ))

/-- Definitional formula for `spdhgCondNumber`. -/
theorem spdhgCondNumber_def (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgCondNumber α hN A D =
      (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖gateOp A D i‖ ^ 2) /
        (α * (N : ℝ)) := rfl

/-- Evaluation formula for `spdhgCondNumber`. -/
@[simp, grind =]
theorem spdhgCondNumber_apply (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgCondNumber α hN A D =
      (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖gateOp A D i‖ ^ 2) /
        (α * (N : ℝ)) := rfl

/-- Condition number of full-batch PDHG with $N$ gates (`summary.tex:405`):
$\kappa^{\mathrm{PDHG}}_N = \|(A_1, \dots, A_N)\|^2 / (\alpha N)$. -/
@[expose] noncomputable def pdhgCondNumber (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  ‖stackedGateOp A D‖ ^ 2 / (α * (N : ℝ))

/-- Definitional formula for `pdhgCondNumber`. -/
theorem pdhgCondNumber_def (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgCondNumber α A D = ‖stackedGateOp A D‖ ^ 2 / (α * (N : ℝ)) := rfl

/-- Evaluation formula for `pdhgCondNumber`. -/
@[simp, grind =]
theorem pdhgCondNumber_apply (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgCondNumber α A D = ‖stackedGateOp A D‖ ^ 2 / (α * (N : ℝ)) := rfl

/-- Per-epoch linear convergence rate of SPDHG (`summary.tex:406`):
$r^{\mathrm{SPDHG}}_N = l(\kappa^{\mathrm{SPDHG}}_N, N)$. -/
@[expose] noncomputable def spdhgEpochRate (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  rateFactor (spdhgCondNumber α hN A D) N

/-- Definitional formula for `spdhgEpochRate`. -/
theorem spdhgEpochRate_def (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgEpochRate α hN A D = rateFactor (spdhgCondNumber α hN A D) N := rfl

/-- Evaluation formula for `spdhgEpochRate`. -/
@[simp, grind =]
theorem spdhgEpochRate_apply (α : ℝ) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    spdhgEpochRate α hN A D = rateFactor (spdhgCondNumber α hN A D) N := rfl

/-- Per-epoch linear convergence rate of PDHG (`summary.tex:406`):
$r^{\mathrm{PDHG}}_N = l(\kappa^{\mathrm{PDHG}}_N, 1)$. -/
@[expose] noncomputable def pdhgEpochRate (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) : ℝ :=
  rateFactor (pdhgCondNumber α A D) 1

/-- Definitional formula for `pdhgEpochRate`. -/
theorem pdhgEpochRate_def (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgEpochRate α A D = rateFactor (pdhgCondNumber α A D) 1 := rfl

/-- Evaluation formula for `pdhgEpochRate`. -/
@[simp, grind =]
theorem pdhgEpochRate_apply (α : ℝ) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgEpochRate α A D = rateFactor (pdhgCondNumber α A D) 1 := rfl

/-- Nonnegativity of `spdhgCondNumber` when $\alpha \ge 0$. -/
theorem spdhgCondNumber_nonneg {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    0 ≤ spdhgCondNumber α hN A D := by
  rw [spdhgCondNumber_apply]
  have hsup : 0 ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖gateOp A D i‖ ^ 2 :=
    le_trans (sq_nonneg _) (Finset.le_sup' (fun i ↦ ‖gateOp A D i‖ ^ 2) (Finset.mem_univ ⟨0, hN⟩))
  positivity

/-- Nonnegativity of `pdhgCondNumber` when $\alpha \ge 0$. -/
theorem pdhgCondNumber_nonneg {α : ℝ} (hα : 0 ≤ α) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    0 ≤ pdhgCondNumber α A D := by
  rw [pdhgCondNumber_apply]
  positivity

/-- Nonnegativity and strict contraction of `spdhgEpochRate` for $\alpha \ge 0$ and $N \ge 1$. -/
theorem spdhgEpochRate_nonneg_and_lt_one {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    0 ≤ spdhgEpochRate α hN A D ∧ spdhgEpochRate α hN A D < 1 :=
  ⟨rateFactor_nonneg (spdhgCondNumber_nonneg hα hN A D) hN,
   rateFactor_lt_one (spdhgCondNumber_nonneg hα hN A D) hN⟩

/-- Nonnegativity and strict contraction of `pdhgEpochRate` for $\alpha \ge 0$. -/
theorem pdhgEpochRate_nonneg_and_lt_one {α : ℝ} (hα : 0 ≤ α) {N : ℕ}
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    0 ≤ pdhgEpochRate α A D ∧ pdhgEpochRate α A D < 1 :=
  ⟨rateFactor_nonneg (pdhgCondNumber_nonneg hα A D) le_rfl,
   rateFactor_lt_one (pdhgCondNumber_nonneg hα A D) le_rfl⟩

/-- General upper bound relating PDHG and SPDHG condition numbers:
$\kappa^{\mathrm{PDHG}}_N \le N \kappa^{\mathrm{SPDHG}}_N$. -/
theorem pdhgCondNumber_le_mul_spdhgCondNumber {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X)) :
    pdhgCondNumber α A D ≤ (N : ℝ) * spdhgCondNumber α hN A D := by
  rw [pdhgCondNumber_apply, spdhgCondNumber_apply, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ‖stackedGateOp A D‖ ^ 2
      ≤ ∑ i : Fin N, ‖gateOp A D i‖ ^ 2 := norm_stackedGateOp_sq_le_sum A D
    _ ≤ ∑ _i : Fin N,
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.le_sup' (fun j ↦ ‖gateOp A D j‖ ^ 2) (Finset.mem_univ i)
    _ = (N : ℝ) *
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ ‖gateOp A D j‖ ^ 2) := by
        simp [nsmul_eq_mul]

end ConditionNumbersAndRates

/-! ### 3. Main Rate-Comparison Theorem (`summary.tex:409`) -/

section RateComparisonProofs

private lemma exp_neg_le_quartic_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  have hexp_ge : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    have h5 : ∑ i ∈ Finset.range 5, x ^ i / (i.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have hden_pos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ :=
        inv_anti₀ hden_pos hexp_ge
    _ ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
        refine le_of_mul_le_mul_left ?_ hden_pos
        rw [mul_inv_cancel₀ hden_pos.ne']
        have hid : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) *
            (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24) =
            1 + (x ^ 6 / 72 + x ^ 8 / 576) := by ring
        rw [hid]
        exact le_add_of_nonneg_right (by positivity)

private lemma rateFactor_two_lt_one_of_ge_ten {κ : ℝ} (hκ : 10 ≤ κ) :
    rateFactor (κ / 2) 2 < rateFactor κ 1 := by
  set u : ℝ := Real.sqrt (1 + κ / 2)
  set v : ℝ := Real.sqrt (1 + κ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 1 + κ / 2 := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = 1 + κ := Real.sq_sqrt (by linarith)
  have hu1_ne : 1 + u ≠ 0 := by linarith
  have hv1_ne : 1 + v ≠ 0 := by linarith
  have hl2 : rateFactor (κ / 2) 2 = u ^ 2 / (u + 1) ^ 2 := by
    rw [rateFactor_apply]
    push_cast
    have hbase : 1 - 2 * (2 : ℝ)⁻¹ * (1 + u)⁻¹ = u / (u + 1) := by
      field_simp [hu1_ne]
      ring
    rw [hbase, div_pow]
  have hl1 : rateFactor κ 1 = (v - 1) / (v + 1) := by
    rw [rateFactor_one]
    field_simp [hv1_ne]
    ring
  rw [hl2, hl1, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 0 < 2 * u ^ 4 - 5 * u ^ 2 - 4 * u - 1 := by
    have hu_ge6 : 6 ≤ u ^ 2 := by linarith
    have hu_gt2 : 2 < u := by nlinarith only [hu_pos, hu_ge6]
    have hu4_ge : 6 * u ^ 2 ≤ u ^ 4 := by nlinarith only [hu_ge6]
    nlinarith only [hu_ge6, hu_gt2, hu4_ge]
  have hsq_lt : (2 * u ^ 2 + 2 * u + 1) ^ 2 < ((2 * u + 1) * v) ^ 2 := by
    have hv_rel : v ^ 2 = 2 * u ^ 2 - 1 := by linarith
    have hdiff : ((2 * u + 1) * v) ^ 2 - (2 * u ^ 2 + 2 * u + 1) ^ 2 =
        2 * (2 * u ^ 4 - 5 * u ^ 2 - 4 * u - 1) := by
      calc ((2 * u + 1) * v) ^ 2 - (2 * u ^ 2 + 2 * u + 1) ^ 2
          = (2 * u + 1) ^ 2 * v ^ 2 - (2 * u ^ 2 + 2 * u + 1) ^ 2 := by ring
        _ = (2 * u + 1) ^ 2 * (2 * u ^ 2 - 1) - (2 * u ^ 2 + 2 * u + 1) ^ 2 := by rw [hv_rel]
        _ = 2 * (2 * u ^ 4 - 5 * u ^ 2 - 4 * u - 1) := by ring
    linarith
  have hlin_lt : 2 * u ^ 2 + 2 * u + 1 < (2 * u + 1) * v := by
    nlinarith only [hsq_lt, show 0 < 2 * u ^ 2 + 2 * u + 1 by positivity,
      show 0 < (2 * u + 1) * v by positivity]
  nlinarith only [hlin_lt]

private lemma rateFactor_three_exp_lt_one_of_ge_ten {κ : ℝ} (hκ : 10 ≤ κ) :
    Real.exp (-2 / (1 + Real.sqrt (1 + κ / 3))) < rateFactor κ 1 := by
  set s : ℝ := Real.sqrt (1 + κ / 3)
  set t : ℝ := Real.sqrt (1 + κ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + κ / 3 := Real.sq_sqrt (by linarith)
  have ht_sq : t ^ 2 = 1 + κ := Real.sq_sqrt (by linarith)
  set x : ℝ := 2 / (1 + s)
  have hx_pos : 0 < x := by positivity
  have hexp_le : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 :=
    exp_neg_le_quartic_of_nonneg hx_pos.le
  have hquartic_lt : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 < rateFactor κ 1 := by
    rw [rateFactor_one]
    have hs1_ne : 1 + s ≠ 0 := by linarith
    have ht1_ne : 1 + t ≠ 0 := by linarith
    have h_lhs : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 =
        1 - (2 * (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1)) / (3 * (1 + s) ^ 4) := by
      dsimp only [x]
      field_simp [hs1_ne]
      ring
    have h_rhs : 1 - 2 * (1 + t)⁻¹ = 1 - 2 / (1 + t) := by
      rw [div_eq_mul_inv]
    rw [h_lhs, h_rhs, sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hs_gt2 : 2 < s := by nlinarith only [hs_pos, hs_sq, hκ]
    have ht_rel : t ^ 2 = 3 * s ^ 2 - 2 := by linarith
    have hpoly : 0 < (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) ^ 2 * (3 * s ^ 2 - 2) -
        (3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2) ^ 2 := by
      have hfac : 0 < (s - 2) *
          (18 * s ^ 7 + 90 * s ^ 6 + 207 * s ^ 5 + 282 * s ^ 4 +
            261 * s ^ 3 + 216 * s ^ 2 + 264 * s + 480) :=
        mul_pos (by linarith) (by positivity)
      linarith [show (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) ^ 2 * (3 * s ^ 2 - 2) -
          (3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2) ^ 2 =
          (s - 2) *
            (18 * s ^ 7 + 90 * s ^ 6 + 207 * s ^ 5 + 282 * s ^ 4 +
              261 * s ^ 3 + 216 * s ^ 2 + 264 * s + 480) + 954 by ring]
    have hsq_lt : (3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2) ^ 2 <
        ((3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * t) ^ 2 := by
      calc (3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2) ^ 2
          < (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) ^ 2 * (3 * s ^ 2 - 2) := by linarith
        _ = (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) ^ 2 * t ^ 2 := by rw [ht_rel]
        _ = ((3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * t) ^ 2 := by ring
    have hlin_lt : 3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2 <
        (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * t := by
      nlinarith only [hsq_lt,
        show 0 < 3 * s ^ 4 + 9 * s ^ 3 + 12 * s ^ 2 + 7 * s + 2 by positivity,
        show 0 < (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * t by positivity]
    linarith [show 2 * (3 * (1 + s) ^ 4) =
        6 * s ^ 4 + 24 * s ^ 3 + 36 * s ^ 2 + 24 * s + 6 by ring,
      show 2 * (3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * (1 + t) =
        2 * ((3 * s ^ 3 + 6 * s ^ 2 + 5 * s + 1) * t) +
          (6 * s ^ 3 + 12 * s ^ 2 + 10 * s + 2) by ring]
  have hneg_x : -x = -2 / (1 + Real.sqrt (1 + κ / 3)) := by
    dsimp only [x, s]
    ring
  rw [← hneg_x]
  exact hexp_le.trans_lt hquartic_lt

/-- **Main Rate-Comparison Theorem** (`summary.tex:409`): for every $\kappa \ge 10$ and every
number of gates $N \ge 2$, $l(\kappa / N, N) < l(\kappa, 1)$. -/
theorem rateFactor_div_lt_one_of_ge_ten {κ : ℝ} (hκ : 10 ≤ κ) {N : ℕ} (hN : 2 ≤ N) :
    rateFactor (κ / (N : ℝ)) N < rateFactor κ 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · simpa using rateFactor_two_lt_one_of_ge_ten hκ
  · have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
    have hdiv_le : κ / (N : ℝ) ≤ κ / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hN_ge3
    have hsqrt_le : Real.sqrt (1 + κ / (N : ℝ)) ≤ Real.sqrt (1 + κ / 3) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < 1 + Real.sqrt (1 + κ / (N : ℝ)) := by positivity
    have hfrac_le : 2 / (1 + Real.sqrt (1 + κ / 3)) ≤ 2 / (1 + Real.sqrt (1 + κ / (N : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
    calc rateFactor (κ / (N : ℝ)) N
        ≤ Real.exp (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) :=
          rateFactor_le_exp (by linarith) (by omega)
      _ ≤ Real.exp (-2 / (1 + Real.sqrt (1 + κ / 3))) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [show -2 / (1 + Real.sqrt (1 + κ / (N : ℝ))) =
            -(2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) by ring,
            show -2 / (1 + Real.sqrt (1 + κ / 3)) =
            -(2 / (1 + Real.sqrt (1 + κ / 3))) by ring]
      _ < rateFactor κ 1 := rateFactor_three_exp_lt_one_of_ge_ten hκ

/-- Boundary sharpness at $N = 1$: with a single gate, $l(\kappa / 1, 1) = l(\kappa, 1)$. -/
theorem rateFactor_div_eq_one_at_one (κ : ℝ) :
    rateFactor (κ / (1 : ℕ)) 1 = rateFactor κ 1 := by
  simp

/-- Asymptotic limit comparison (`summary.tex:411`): as $N \to \infty$,
$l(\kappa / N, N) \to e^{-1} < l(\kappa, 1)$ whenever $\kappa \ge 10$. -/
theorem exp_neg_one_lt_rateFactor_one_of_ge_ten {κ : ℝ} (hκ : 10 ≤ κ) :
    Real.exp (-1) < rateFactor κ 1 := by
  have hexp_half : Real.exp (-1) < 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
      have h3 : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ) = 5 / 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      linarith
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ ≤ ((5 : ℝ) / 2)⁻¹ := inv_anti₀ (by norm_num) hexp1
      _ < 1 / 2 := by norm_num
  have hsqrt_gt3 : 3 < Real.sqrt (1 + κ) := by
    have h9 : Real.sqrt 9 < Real.sqrt (1 + κ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hden_pos : 0 < 1 + Real.sqrt (1 + κ) := by positivity
  have hinv_lt : 2 * (1 + Real.sqrt (1 + κ))⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  rw [rateFactor_one]
  linarith

/-- Asymptotic limit of the SPDHG contraction factor (`summary.tex:411`): for every $\kappa \ge 0$,
$\lim_{N \to \infty} l(\kappa / N, N) = e^{-1}$. -/
theorem tendsto_rateFactor_div_atTop {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun N : ℕ ↦ rateFactor (κ / (N : ℝ)) N) atTop (𝓝 (Real.exp (-1))) := by
  have hdiv : Tendsto (fun N : ℕ ↦ κ / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrad : Tendsto (fun N : ℕ ↦ 1 + Real.sqrt (1 + κ / (N : ℝ))) atTop (𝓝 2) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 + κ / (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (1 + κ / (N : ℝ))) atTop (𝓝 1) := by
      have hcomp : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ fun N : ℕ ↦ 1 + κ / (N : ℝ))
          atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp h1
      simpa [Function.comp_def, Real.sqrt_one] using hcomp
    have hadd : Tendsto (fun N : ℕ ↦ 1 + Real.sqrt (1 + κ / (N : ℝ))) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hsqrt
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at hadd
  have hneg_prod :
      Tendsto (fun N : ℕ ↦ -2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) atTop (𝓝 (-1)) := by
    have hinv : Tendsto (fun N : ℕ ↦ (-2 : ℝ) * (1 + Real.sqrt (1 + κ / (N : ℝ)))⁻¹)
        atTop (𝓝 ((-2 : ℝ) * (2 : ℝ)⁻¹)) :=
      tendsto_const_nhds.mul (hrad.inv₀ (by norm_num))
    rw [show (-2 : ℝ) * (2 : ℝ)⁻¹ = -1 by norm_num] at hinv
    refine hinv.congr fun N ↦ ?_
    ring
  have hupper_lim :
      Tendsto (fun N : ℕ ↦ Real.exp (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))))
        atTop (𝓝 (Real.exp (-1))) :=
    (Real.continuous_exp.tendsto (-1)).comp hneg_prod
  have hden_lim :
      Tendsto (fun N : ℕ ↦ 1 - 2 * (N : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ / (N : ℝ)))⁻¹)
        atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))))
        atTop (𝓝 (0 * (-1))) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hneg_prod
    rw [zero_mul] at h0
    have h1 : Tendsto (fun N : ℕ ↦
        1 + (N : ℝ)⁻¹ * (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ))))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    refine h1.congr fun N ↦ ?_
    ring
  have hlower_lim :
      Tendsto (fun N : ℕ ↦
        Real.exp ((-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) /
          (1 - 2 * (N : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ / (N : ℝ)))⁻¹)))
        atTop (𝓝 (Real.exp (-1))) := by
    have hquot : Tendsto (fun N : ℕ ↦
        (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) /
          (1 - 2 * (N : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ / (N : ℝ)))⁻¹))
        atTop (𝓝 ((-1) / 1)) :=
      hneg_prod.div hden_lim one_ne_zero
    rw [div_one] at hquot
    exact (Real.continuous_exp.tendsto (-1)).comp hquot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    set x : ℝ := 2 * (N : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ / (N : ℝ)))⁻¹
    have hdiv_nn : 0 ≤ κ / (N : ℝ) := by positivity
    have hsqrt : 1 ≤ Real.sqrt (1 + κ / (N : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
    have hden : 4 ≤ (N : ℝ) * (1 + Real.sqrt (1 + κ / (N : ℝ))) := by nlinarith
    have hden_pos : 0 < (N : ℝ) * (1 + Real.sqrt (1 + κ / (N : ℝ))) := by linarith
    have hx_le : x ≤ 1 / 2 := by
      have hrad_ne : 1 + Real.sqrt (1 + κ / (N : ℝ)) ≠ 0 := by linarith
      have heq : x = 2 / ((N : ℝ) * (1 + Real.sqrt (1 + κ / (N : ℝ)))) := by
        dsimp only [x]; field_simp [hN_ne, hrad_ne]
      rw [heq, div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hinv_le : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
      have heq : (1 - x)⁻¹ = x / (1 - x) + 1 := by field_simp [h1x_pos.ne']; ring
      rw [heq]
      exact Real.add_one_le_exp (x / (1 - x))
    have hexp_le_base : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
      calc Real.exp (-(x / (1 - x)))
          = (Real.exp (x / (1 - x)))⁻¹ := Real.exp_neg _
        _ ≤ ((1 - x)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr h1x_pos) hinv_le
        _ = 1 - x := inv_inv (1 - x)
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le_base N
    rw [← Real.exp_nat_mul] at hpow
    rw [rateFactor_apply]
    have harg : (N : ℝ) * -(x / (1 - x)) =
        (-2 / (1 + Real.sqrt (1 + κ / (N : ℝ)))) / (1 - x) := by
      dsimp only [x]
      field_simp [hN_ne, h1x_pos.ne']
    rw [harg] at hpow
    exact hpow
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact rateFactor_le_exp hκ hN

/-- Without dividing $\kappa$ by $N$, Bernoulli's inequality yields $l(\kappa, 1) < l(\kappa, N)$
for every $\kappa > 0$ and $N \ge 2$. -/
theorem rateFactor_one_lt_of_pos {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 2 ≤ N) :
    rateFactor κ 1 < rateFactor κ N := by
  have hsqrt : 1 < Real.sqrt (1 + κ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num) (by linarith : (1 : ℝ) < 1 + κ)
  set c : ℝ := 2 * (1 + Real.sqrt (1 + κ))⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  have hbern_weak : ∀ (y : ℝ), 0 ≤ y → y ≤ 1 → ∀ m : ℕ, 1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
    intro y hy0 hy1 m
    induction m with
    | zero => simp
    | succ k ih =>
        have h1y : 0 ≤ 1 - y := by linarith
        have hmul : (1 - (k : ℝ) * y) * (1 - y) ≤ (1 - y) ^ k * (1 - y) :=
          mul_le_mul_of_nonneg_right ih h1y
        have hexp : (1 - (k : ℝ) * y) * (1 - y) =
            (1 - ((k + 1 : ℕ) : ℝ) * y) + (k : ℝ) * y ^ 2 := by
          push_cast; ring
        have hrem : 0 ≤ (k : ℝ) * y ^ 2 := by positivity
        rw [pow_succ]
        linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  set N' : ℕ := 2 + m
  have hN'_ge2 : (2 : ℝ) ≤ (N' : ℝ) := by
    dsimp only [N']; push_cast; linarith
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by linarith
  set y : ℝ := c / (N' : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := by
    dsimp only [y]; rw [div_lt_one hN'_pos]; linarith
  have hweak := hbern_weak y hy_pos.le hy_lt1.le (1 + m)
  have hmul_le : (1 - ((1 + m : ℕ) : ℝ) * y) * (1 - y) ≤
      (1 - y) ^ (1 + m) * (1 - y) :=
    mul_le_mul_of_nonneg_right hweak (by linarith)
  have h1m_pos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) := by push_cast; linarith
  have hexp_strict : (1 - ((1 + m : ℕ) : ℝ) * y) * (1 - y) =
      (1 - (N' : ℝ) * y) + ((1 + m : ℕ) : ℝ) * y ^ 2 := by
    dsimp only [N']; push_cast; ring
  have hNy : (N' : ℝ) * y = c := mul_div_cancel₀ c hN'_pos.ne'
  have hrem_pos : 0 < ((1 + m : ℕ) : ℝ) * y ^ 2 := by positivity
  rw [rateFactor_one, rateFactor_apply]
  have h1 : 1 - 2 * (1 + Real.sqrt (1 + κ))⁻¹ = 1 - c := rfl
  have h2 : 1 - 2 * (N' : ℝ)⁻¹ * (1 + Real.sqrt (1 + κ))⁻¹ = 1 - y := by
    dsimp only [y, c]; ring
  rw [h1, h2, show N' = (1 + m) + 1 by dsimp only [N']; omega, pow_succ]
  linarith

end RateComparisonProofs

/-! ### 4. Norm-Preserving Acceleration Theorem and Concrete Witness -/

section NormPreservingAcceleration

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- When $D_i$ preserves $\|A x\|$, the gate operator norm equals $\|A\|$. -/
theorem norm_gateOp_eq_of_norm_preserving {N : ℕ} (A : X →L[ℝ] Y)
    (D : Fin N → (X →L[ℝ] X)) (i : Fin N) (hpres : ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    ‖gateOp A D i‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    rw [gateOp_apply, hpres x]
    exact A.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hpres x, ← gateOp_apply]
    exact (gateOp A D i).le_opNorm x

/-- Exact SPDHG condition number under norm-preserving displacements:
$\kappa^{\mathrm{SPDHG}}_N = (\|A\|^2 / \alpha) / N$. -/
theorem spdhgCondNumber_eq_of_norm_preserving {α : ℝ} {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (hpres : ∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    spdhgCondNumber α hN A D = (‖A‖ ^ 2 / α) / (N : ℝ) := by
  rw [spdhgCondNumber_apply]
  have hsup : (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖gateOp A D i‖ ^ 2) =
      ‖A‖ ^ 2 := by
    have hcongr : (fun i : Fin N ↦ ‖gateOp A D i‖ ^ 2) = fun _ ↦ ‖A‖ ^ 2 := by
      ext i
      rw [norm_gateOp_eq_of_norm_preserving A D i (hpres i)]
    simp only [hcongr]
    exact Finset.sup'_const _ _
  rw [hsup, div_div]

/-- Exact PDHG condition number under norm-preserving displacements:
$\kappa^{\mathrm{PDHG}}_N = \|A\|^2 / \alpha$. -/
theorem pdhgCondNumber_eq_of_norm_preserving {α : ℝ} {N : ℕ} (hN : 0 < N)
    (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (hpres : ∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    pdhgCondNumber α A D = ‖A‖ ^ 2 / α := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [pdhgCondNumber_apply, norm_stackedGateOp_sq_of_norm_preserving A D hpres]
  field_simp [hN_ne]

/-- **SPDHG vs. PDHG Acceleration Theorem** (`summary.tex:409`): when $N \ge 2$,
$\kappa = \|A\|^2 / \alpha \ge 10$, and $\|A (D_i x)\| = \|A x\|$ for every gate $i$,
$\kappa^{\mathrm{SPDHG}}_N = (\|A\|^2 / \alpha) / N$, $\kappa^{\mathrm{PDHG}}_N = \|A\|^2 / \alpha$,
and $r^{\mathrm{SPDHG}}_N < r^{\mathrm{PDHG}}_N$. -/
theorem spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving {α : ℝ}
    {N : ℕ} (hN : 2 ≤ N) (A : X →L[ℝ] Y) (D : Fin N → (X →L[ℝ] X))
    (hκ : 10 ≤ ‖A‖ ^ 2 / α) (hpres : ∀ i : Fin N, ∀ x : X, ‖A (D i x)‖ = ‖A x‖) :
    spdhgCondNumber α (by omega) A D = (‖A‖ ^ 2 / α) / (N : ℝ) ∧
    pdhgCondNumber α A D = ‖A‖ ^ 2 / α ∧
    spdhgEpochRate α (by omega) A D < pdhgEpochRate α A D := by
  have hspdhg := spdhgCondNumber_eq_of_norm_preserving (α := α) (by omega : 0 < N) A D hpres
  have hpdhg := pdhgCondNumber_eq_of_norm_preserving (α := α) (by omega : 0 < N) A D hpres
  refine ⟨hspdhg, hpdhg, ?_⟩
  rw [spdhgEpochRate_apply, pdhgEpochRate_apply, hspdhg, hpdhg]
  exact rateFactor_div_lt_one_of_ge_ten hκ hN

/-- Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with $N = 2$ gates
($D_0 = I$, $D_1 = -I$, $A = \sqrt{10} I$, $\alpha = 1$), exhibiting a genuine primal–dual
saddle point and strict per-epoch acceleration $r^{\mathrm{SPDHG}}_2 < r^{\mathrm{PDHG}}_2$. -/
theorem exists_mcir_acceleration_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (D : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (d : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2))
      (yStar : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
      D 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      D 1 = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      A = Real.sqrt 10 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      10 ≤ ‖A‖ ^ 2 / (1 : ℝ) ∧
      IsMCIRSaddlePoint (1 : ℝ) A D d xStar yStar ∧
      spdhgEpochRate (1 : ℝ) (by omega) A D < pdhgEpochRate (1 : ℝ) A D := by
  let id2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Real.sqrt 10 • id2
  let D : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = 0 then id2 else -id2
  have hnorm_id : ‖id2‖ = 1 := ContinuousLinearMap.norm_id
  have hnorm_A : ‖A‖ = Real.sqrt 10 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 10), hnorm_id, mul_one]
  have hκ : 10 ≤ ‖A‖ ^ 2 / (1 : ℝ) := by
    rw [hnorm_A, Real.sq_sqrt (by norm_num), div_one]
  have hpres : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2), ‖A (D i x)‖ = ‖A x‖ := by
    intro i x
    fin_cases i
    · simp [D, id2]
    · simp [D, id2, norm_neg]
  refine ⟨A, D, 0, 0, 0, rfl, rfl, rfl, hκ, ?_, ?_⟩
  · rw [isMCIRSaddlePoint_iff (by norm_num : (0 : ℝ) ≤ 1)]
    refine ⟨by simp, fun i ↦ by simp⟩
  · exact (spdhgEpochRate_lt_pdhgEpochRate_of_norm_preserving
      (by omega : 2 ≤ 2) A D hκ hpres).2.2

end NormPreservingAcceleration

end Papers.arxiv_2410_10503
