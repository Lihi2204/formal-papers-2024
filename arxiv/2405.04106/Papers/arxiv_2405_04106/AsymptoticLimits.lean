module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic limits for purely core and core subset proportions in `M_2(F_q)`

This module formalizes the real-analysis and natural-number asymptotic limits used in
`Theorem \ref{Asymptotic main thm}` from Rissner and Werner, "Counting core sets in matrix rings
over finite fields" (`arXiv:2405.04106`), working over standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.purelyCoreC1`, `purelyCoreC2`, `purelyCoreC3`, `purelyCoreC4`,
  and `purelyCoreTotalFormula`: closed-form counts `c₁(q)`, `c₂(q)`, `c₃(q)`, `c₄(q)`, and
  `c(q) = c₁(q) c₂(q) c₃(q) c₄(q)` of purely core subsets across LIN, IRR, SQR, and SQD classes.
* `Papers.arxiv_2405_04106.purelyCore_exponent_sum`: the exponent identity
  `q + (q ^ 2 - q) * ((q ^ 2 - q) / 2) + (q ^ 3 - q) + (q ^ 2 + q) * ((q ^ 2 - q) / 2) = q ^ 4`.
* `Papers.arxiv_2405_04106.tendsto_purelyCoreC2_div`, `tendsto_purelyCoreC3_div`, and
  `tendsto_purelyCoreC4_div`: Bernoulli-based asymptotic limits for `c₂(q)`, `c₃(q)`, and `c₄(q)`.
* `Papers.arxiv_2405_04106.tendsto_purelyCoreTotalFormula_div_two_pow_pow_four`: convergence of
  `c(q) / 2 ^ (q ^ 4)` to `1`.
* `Papers.arxiv_2405_04106.tendsto_purelyCore_div_core_of_bound` and
  `Papers.arxiv_2405_04106.tendsto_purelyCore_div_core_of_bound_of_le`: abstract filter limits
  showing `c(q) / (c(q) + c'(q)) → 1` and `(c(q) + c'(q)) / 2 ^ (q ^ 4) → 1` under the bound
  `c'(q) < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c(q)`.

## Source correspondence

* `section-asymptotics.tex:125-145`: `purelyCoreC1`–`purelyCoreTotalFormula`,
  `tendsto_purelyCoreC2_div`, `tendsto_purelyCoreC3_div`, `tendsto_purelyCoreC4_div`,
  `purelyCore_exponent_sum`, and `tendsto_purelyCoreTotalFormula_div_two_pow_pow_four`
  (with `2 ^ (q - 1) - 1` in `c₃(q)` matching `Table \ref{Noncore table}` and
  `Theorem \ref{SQR thm}`).
* `section-asymptotics.tex:148-153`: `tendsto_purelyCore_div_core_of_bound` and
  `tendsto_purelyCore_div_core_of_bound_of_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

section PurelyCoreFormula

/-- The purely core count `c₁(q) = 2 ^ q` across LIN minimal polynomial classes of `M_2(F_q)`. -/
def purelyCoreC1 (q : ℕ) : ℕ := 2 ^ q

/-- Unfolding formula for `purelyCoreC1`. -/
theorem purelyCoreC1_def (q : ℕ) : purelyCoreC1 q = 2 ^ q := by
  rw [purelyCoreC1]

/-- For every `q : ℕ`, `0 < purelyCoreC1 q`. -/
theorem purelyCoreC1_pos (q : ℕ) : 0 < purelyCoreC1 q := by
  rw [purelyCoreC1_def]
  exact pow_pos (by norm_num) q

/-- The purely core count `c₂(q) = (2 ^ (q ^ 2 - q) - (q ^ 2 - q)) ^ ((q ^ 2 - q) / 2)` across
IRR minimal polynomial classes of `M_2(F_q)`. -/
def purelyCoreC2 (q : ℕ) : ℕ :=
  (2 ^ (q ^ 2 - q) - (q ^ 2 - q)) ^ ((q ^ 2 - q) / 2)

/-- Unfolding formula for `purelyCoreC2`. -/
theorem purelyCoreC2_def (q : ℕ) :
    purelyCoreC2 q = (2 ^ (q ^ 2 - q) - (q ^ 2 - q)) ^ ((q ^ 2 - q) / 2) := by
  rw [purelyCoreC2]

/-- For every `q : ℕ`, `0 < purelyCoreC2 q`. -/
theorem purelyCoreC2_pos (q : ℕ) : 0 < purelyCoreC2 q := by
  rw [purelyCoreC2_def]
  exact pow_pos (Nat.sub_pos_of_lt Nat.lt_two_pow_self) _

/-- The purely core count `c₃(q) = (2 ^ (q ^ 2 - 1) - (q + 1) * (2 ^ (q - 1) - 1)) ^ q` across
SQR minimal polynomial classes of `M_2(F_q)`. -/
def purelyCoreC3 (q : ℕ) : ℕ :=
  (2 ^ (q ^ 2 - 1) - (q + 1) * (2 ^ (q - 1) - 1)) ^ q

/-- Unfolding formula for `purelyCoreC3`. -/
theorem purelyCoreC3_def (q : ℕ) :
    purelyCoreC3 q = (2 ^ (q ^ 2 - 1) - (q + 1) * (2 ^ (q - 1) - 1)) ^ q := by
  rw [purelyCoreC3]

/-- The purely core count `c₄(q) = (2 ^ (q ^ 2 + q) - (q + 1) * (2 ^ (q + 1) - q - 2)) ^
((q ^ 2 - q) / 2)` across SQD minimal polynomial classes of `M_2(F_q)`. -/
def purelyCoreC4 (q : ℕ) : ℕ :=
  (2 ^ (q ^ 2 + q) - (q + 1) * (2 ^ (q + 1) - q - 2)) ^ ((q ^ 2 - q) / 2)

/-- Unfolding formula for `purelyCoreC4`. -/
theorem purelyCoreC4_def (q : ℕ) :
    purelyCoreC4 q =
      (2 ^ (q ^ 2 + q) - (q + 1) * (2 ^ (q + 1) - q - 2)) ^ ((q ^ 2 - q) / 2) := by
  rw [purelyCoreC4]

/-- The total closed-form count `c(q) = c₁(q) * c₂(q) * c₃(q) * c₄(q)` of purely core subsets
of `M_2(F_q)`. -/
def purelyCoreTotalFormula (q : ℕ) : ℕ :=
  purelyCoreC1 q * purelyCoreC2 q * purelyCoreC3 q * purelyCoreC4 q

/-- Unfolding formula for `purelyCoreTotalFormula`. -/
theorem purelyCoreTotalFormula_def (q : ℕ) :
    purelyCoreTotalFormula q =
      purelyCoreC1 q * purelyCoreC2 q * purelyCoreC3 q * purelyCoreC4 q := by
  rw [purelyCoreTotalFormula]

private lemma add_one_lt_two_pow {q : ℕ} (hq : 2 ≤ q) : q + 1 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ']
    omega

private lemma add_two_lt_two_pow_succ {q : ℕ} (hq : 2 ≤ q) : q + 2 < 2 ^ (q + 1) := by
  have hlt := add_one_lt_two_pow hq
  rw [pow_succ']
  omega

private lemma sqr_noncore_lt_two_pow {q : ℕ} (hq : 2 ≤ q) :
    (q + 1) * (2 ^ (q - 1) - 1) < 2 ^ (q ^ 2 - 1) := by
  have hsub : 2 ^ (q - 1) - 1 < 2 ^ (q - 1) :=
    Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos
  have h1 : (q + 1) * (2 ^ (q - 1) - 1) < (q + 1) * 2 ^ (q - 1) :=
    Nat.mul_lt_mul_of_pos_left hsub (Nat.succ_pos q)
  have h2 : (q + 1) * 2 ^ (q - 1) ≤ 2 ^ q * 2 ^ (q - 1) :=
    Nat.mul_le_mul_right _ (add_one_lt_two_pow hq).le
  have hexp : q + (q - 1) ≤ q ^ 2 - 1 := by
    have hmul : 2 * q ≤ q ^ 2 := by
      simpa [sq] using Nat.mul_le_mul_right q hq
    omega
  have h3 : 2 ^ q * 2 ^ (q - 1) ≤ 2 ^ (q ^ 2 - 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact h1.trans_le (h2.trans h3)

private lemma sqd_noncore_lt_two_pow {q : ℕ} (hq : 2 ≤ q) :
    (q + 1) * (2 ^ (q + 1) - q - 2) < 2 ^ (q ^ 2 + q) := by
  have hsub_pos : 0 < q + 2 := by omega
  have hsub : 2 ^ (q + 1) - q - 2 < 2 ^ (q + 1) := by
    have hlt := add_two_lt_two_pow_succ hq
    omega
  have h1 : (q + 1) * (2 ^ (q + 1) - q - 2) < (q + 1) * 2 ^ (q + 1) :=
    Nat.mul_lt_mul_of_pos_left hsub (Nat.succ_pos q)
  have h2 : (q + 1) * 2 ^ (q + 1) ≤ 2 ^ q * 2 ^ (q + 1) :=
    Nat.mul_le_mul_right _ (add_one_lt_two_pow hq).le
  have hexp : q + (q + 1) ≤ q ^ 2 + q := by
    have hmul : 2 * q ≤ q ^ 2 := by
      simpa [sq] using Nat.mul_le_mul_right q hq
    omega
  have h3 : 2 ^ q * 2 ^ (q + 1) ≤ 2 ^ (q ^ 2 + q) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact h1.trans_le (h2.trans h3)

/-- For every `q ≥ 2`, `0 < purelyCoreC3 q`. -/
theorem purelyCoreC3_pos {q : ℕ} (hq : 2 ≤ q) : 0 < purelyCoreC3 q := by
  rw [purelyCoreC3_def]
  exact pow_pos (Nat.sub_pos_of_lt (sqr_noncore_lt_two_pow hq)) _

/-- For every `q ≥ 2`, `0 < purelyCoreC4 q`. -/
theorem purelyCoreC4_pos {q : ℕ} (hq : 2 ≤ q) : 0 < purelyCoreC4 q := by
  rw [purelyCoreC4_def]
  exact pow_pos (Nat.sub_pos_of_lt (sqd_noncore_lt_two_pow hq)) _

/-- For every `q ≥ 2`, `0 < purelyCoreTotalFormula q`. -/
theorem purelyCoreTotalFormula_pos {q : ℕ} (hq : 2 ≤ q) : 0 < purelyCoreTotalFormula q := by
  rw [purelyCoreTotalFormula_def]
  exact mul_pos (mul_pos (mul_pos (purelyCoreC1_pos q) (purelyCoreC2_pos q))
    (purelyCoreC3_pos hq)) (purelyCoreC4_pos hq)

end PurelyCoreFormula

section PurelyCoreLimit

private lemma two_mul_sq_sub_self_div_two (q : ℕ) : 2 * ((q ^ 2 - q) / 2) = q ^ 2 - q := by
  have hsq : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hsq]
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmul : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma mul_sq_sub_one_eq (q : ℕ) : (q ^ 2 - 1) * q = q ^ 3 - q := by
  cases q with
  | zero => norm_num
  | succ n =>
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos n)
    have h2 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
    zify [h1, h2]
    ring

/-- The exponent sum identity
`q + (q ^ 2 - q) * ((q ^ 2 - q) / 2) + (q ^ 3 - q) + (q ^ 2 + q) * ((q ^ 2 - q) / 2) = q ^ 4`. -/
theorem purelyCore_exponent_sum (q : ℕ) :
    q + (q ^ 2 - q) * ((q ^ 2 - q) / 2) + (q ^ 3 - q) + (q ^ 2 + q) * ((q ^ 2 - q) / 2) =
      q ^ 4 := by
  cases q with
  | zero => norm_num
  | succ n =>
    set q := n + 1
    have hq_sq : q ≤ q ^ 2 := by simpa [sq] using Nat.le_mul_self q
    have hq_cube : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
    have hcombine :
        (q ^ 2 - q) * ((q ^ 2 - q) / 2) + (q ^ 2 + q) * ((q ^ 2 - q) / 2) =
          q ^ 2 * (q ^ 2 - q) := by
      rw [← add_mul]
      have hsum : q ^ 2 - q + (q ^ 2 + q) = q ^ 2 * 2 := by omega
      rw [hsum, mul_assoc, two_mul_sq_sub_self_div_two]
    have hrearr :
        q + (q ^ 2 - q) * ((q ^ 2 - q) / 2) + (q ^ 3 - q) + (q ^ 2 + q) * ((q ^ 2 - q) / 2) =
          q + q ^ 2 * (q ^ 2 - q) + (q ^ 3 - q) := by
      omega
    rw [hrearr]
    zify [hq_sq, hq_cube]
    ring

private lemma pow_sub_div_two_pow_mul {b k n : ℕ} (hb : b ≤ 2 ^ k) :
    (((2 ^ k - b) ^ n : ℕ) : ℝ) / (2 : ℝ) ^ (k * n) = (1 - (b : ℝ) / (2 : ℝ) ^ k) ^ n := by
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [Nat.cast_pow, pow_mul, ← div_pow, Nat.cast_sub hb, Nat.cast_pow, Nat.cast_ofNat,
    sub_div, div_self h2k]

private lemma tendsto_one_sub_pow_of_le_inv_two_pow {x : ℕ → ℝ} {n : ℕ → ℕ} {Q : ℕ}
    (hx0 : ∀ q, Q ≤ q → 0 ≤ x q) (hx1 : ∀ q, Q ≤ q → x q ≤ 1)
    (hbound : ∀ q, Q ≤ q → (n q : ℝ) * x q ≤ (1 / 2 : ℝ) ^ q) :
    Filter.Tendsto (fun q : ℕ ↦ (1 - x q) ^ n q) Filter.atTop (nhds 1) := by
  have hlow : ∀ᶠ q in Filter.atTop, 1 - (1 / 2 : ℝ) ^ q ≤ (1 - x q) ^ n q := by
    refine Filter.eventually_atTop.mpr ⟨Q, fun q hq ↦ ?_⟩
    have hbern := one_add_mul_sub_le_pow (a := 1 - x q) (by linarith [hx1 q hq]) (n q)
    have hmul := hbound q hq
    linarith
  have hhigh : ∀ᶠ q in Filter.atTop, (1 - x q) ^ n q ≤ (1 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨Q, fun q hq ↦ ?_⟩
    exact pow_le_one₀ (sub_nonneg.mpr (hx1 q hq)) (sub_le_self _ (hx0 q hq))
  have hlim_low : Filter.Tendsto (fun q : ℕ ↦ 1 - (1 / 2 : ℝ) ^ q) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh

private lemma tendsto_pow_sub_div_two_pow_mul {b k n : ℕ → ℕ} {Q : ℕ}
    (hb : ∀ q, Q ≤ q → b q ≤ 2 ^ k q)
    (hprod : ∀ q, Q ≤ q → n q * b q * 2 ^ q ≤ 2 ^ k q) :
    Filter.Tendsto
      (fun q : ℕ ↦ (((2 ^ k q - b q) ^ n q : ℕ) : ℝ) / (2 : ℝ) ^ (k q * n q))
      Filter.atTop (nhds 1) := by
  refine Filter.Tendsto.congr' ?_ (tendsto_one_sub_pow_of_le_inv_two_pow
    (x := fun q ↦ (b q : ℝ) / (2 : ℝ) ^ k q) (n := n) (Q := Q) ?_ ?_ ?_)
  · refine Filter.eventually_atTop.mpr ⟨Q, fun q hq ↦ ?_⟩
    exact (pow_sub_div_two_pow_mul (hb q hq)).symm
  · intro q _
    positivity
  · intro q hq
    exact div_le_one_of_le₀ (by exact_mod_cast hb q hq) (by positivity)
  · intro q hq
    have hnat : ((n q : ℝ) * (b q : ℝ)) * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ k q := by
      exact_mod_cast hprod q hq
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k q := by positivity
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    rw [one_div_pow, ← mul_div_assoc, div_le_div_iff₀ h2k_pos h2q_pos]
    simpa [one_mul] using hnat

/-- Asymptotic convergence `c₂(q) / 2 ^ ((q ^ 2 - q) * ((q ^ 2 - q) / 2)) → 1`. -/
theorem tendsto_purelyCoreC2_div :
    Filter.Tendsto
      (fun q : ℕ ↦ (purelyCoreC2 q : ℝ) / (2 : ℝ) ^ ((q ^ 2 - q) * ((q ^ 2 - q) / 2)))
      Filter.atTop (nhds 1) := by
  simp_rw [purelyCoreC2_def]
  refine tendsto_pow_sub_div_two_pow_mul (Q := 6) (fun q _ ↦ Nat.lt_two_pow_self.le) ?_
  intro q hq
  have h1 : (q ^ 2 - q) / 2 ≤ q ^ 2 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have h2 : q ^ 2 - q ≤ q ^ 2 := Nat.sub_le _ _
  have hq_le : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have h3 : q ^ 4 ≤ 2 ^ (4 * q) := by
    calc
      q ^ 4 ≤ (2 ^ q) ^ 4 := Nat.pow_le_pow_left hq_le 4
      _ = 2 ^ (4 * q) := by rw [← pow_mul, mul_comm]
  have h4 : (q ^ 2 - q) / 2 * (q ^ 2 - q) * 2 ^ q ≤ 2 ^ (4 * q) * 2 ^ q := by
    have hmul : (q ^ 2 - q) / 2 * (q ^ 2 - q) ≤ q ^ 4 := by
      calc
        (q ^ 2 - q) / 2 * (q ^ 2 - q) ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul h1 h2
        _ = q ^ 4 := by ring
    exact Nat.mul_le_mul_right _ (hmul.trans h3)
  have hexp : 4 * q + q ≤ q ^ 2 - q := by
    have h6 : 6 * q ≤ q ^ 2 := by simpa [sq] using Nat.mul_le_mul_right q hq
    omega
  calc
    (q ^ 2 - q) / 2 * (q ^ 2 - q) * 2 ^ q ≤ 2 ^ (4 * q) * 2 ^ q := h4
    _ = 2 ^ (4 * q + q) := by rw [← pow_add]
    _ ≤ 2 ^ (q ^ 2 - q) := Nat.pow_le_pow_right (by norm_num) hexp

/-- Asymptotic convergence `c₃(q) / 2 ^ (q ^ 3 - q) → 1`. -/
theorem tendsto_purelyCoreC3_div :
    Filter.Tendsto (fun q : ℕ ↦ (purelyCoreC3 q : ℝ) / (2 : ℝ) ^ (q ^ 3 - q))
      Filter.atTop (nhds 1) := by
  simp_rw [purelyCoreC3_def, ← mul_sq_sub_one_eq]
  refine tendsto_pow_sub_div_two_pow_mul (Q := 4)
    (fun q hq ↦ (sqr_noncore_lt_two_pow (by omega)).le) ?_
  intro q hq
  have hq2 : 2 ≤ q := by omega
  have hq1 : q + 1 ≤ 2 ^ q := (add_one_lt_two_pow hq2).le
  have hsub : 2 ^ (q - 1) - 1 ≤ 2 ^ (q - 1) := Nat.sub_le _ _
  have hb : (q + 1) * (2 ^ (q - 1) - 1) ≤ 2 ^ q * 2 ^ (q - 1) :=
    Nat.mul_le_mul hq1 hsub
  have hq_le : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hexp : q + (q + (q - 1)) + q ≤ q ^ 2 - 1 := by
    have h4 : 4 * q ≤ q ^ 2 := by simpa [sq] using Nat.mul_le_mul_right q hq
    omega
  calc
    q * ((q + 1) * (2 ^ (q - 1) - 1)) * 2 ^ q
        ≤ 2 ^ q * (2 ^ q * 2 ^ (q - 1)) * 2 ^ q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hq_le hb)
    _ = 2 ^ (q + (q + (q - 1)) + q) := by simp only [pow_add]
    _ ≤ 2 ^ (q ^ 2 - 1) := Nat.pow_le_pow_right (by norm_num) hexp

/-- Asymptotic convergence `c₄(q) / 2 ^ ((q ^ 2 + q) * ((q ^ 2 - q) / 2)) → 1`. -/
theorem tendsto_purelyCoreC4_div :
    Filter.Tendsto
      (fun q : ℕ ↦ (purelyCoreC4 q : ℝ) / (2 : ℝ) ^ ((q ^ 2 + q) * ((q ^ 2 - q) / 2)))
      Filter.atTop (nhds 1) := by
  simp_rw [purelyCoreC4_def]
  refine tendsto_pow_sub_div_two_pow_mul (Q := 5)
    (fun q hq ↦ (sqd_noncore_lt_two_pow (by omega)).le) ?_
  intro q hq
  have hq2 : 2 ≤ q := by omega
  have h1 : (q ^ 2 - q) / 2 ≤ q ^ 2 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hq_le : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have hpow2 : q ^ 2 ≤ 2 ^ (2 * q) := by
    calc
      q ^ 2 ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hq_le 2
      _ = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm]
  have hq1 : q + 1 ≤ 2 ^ q := (add_one_lt_two_pow hq2).le
  have hb : (q + 1) * (2 ^ (q + 1) - q - 2) ≤ 2 ^ q * 2 ^ (q + 1) :=
    Nat.mul_le_mul hq1 ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hexp : 2 * q + (q + (q + 1)) + q ≤ q ^ 2 + q := by
    have h5 : 5 * q ≤ q ^ 2 := by simpa [sq] using Nat.mul_le_mul_right q hq
    omega
  calc
    (q ^ 2 - q) / 2 * ((q + 1) * (2 ^ (q + 1) - q - 2)) * 2 ^ q
        ≤ 2 ^ (2 * q) * (2 ^ q * 2 ^ (q + 1)) * 2 ^ q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (h1.trans hpow2) hb)
    _ = 2 ^ (2 * q + (q + (q + 1)) + q) := by simp only [pow_add]
    _ ≤ 2 ^ (q ^ 2 + q) := Nat.pow_le_pow_right (by norm_num) hexp

/-- `Theorem \ref{Asymptotic main thm}` (asymptotic formula for purely core subsets):
`purelyCoreTotalFormula q / 2 ^ (q ^ 4) → 1` as `q → ∞`. -/
theorem tendsto_purelyCoreTotalFormula_div_two_pow_pow_four :
    Filter.Tendsto (fun q : ℕ ↦ (purelyCoreTotalFormula q : ℝ) / (2 : ℝ) ^ (q ^ 4))
      Filter.atTop (nhds 1) := by
  have heq :
      (fun q : ℕ ↦ (purelyCoreTotalFormula q : ℝ) / (2 : ℝ) ^ (q ^ 4)) =
        fun q : ℕ ↦
          ((purelyCoreC2 q : ℝ) / (2 : ℝ) ^ ((q ^ 2 - q) * ((q ^ 2 - q) / 2))) *
            ((purelyCoreC3 q : ℝ) / (2 : ℝ) ^ (q ^ 3 - q)) *
              ((purelyCoreC4 q : ℝ) / (2 : ℝ) ^ ((q ^ 2 + q) * ((q ^ 2 - q) / 2))) := by
    ext q
    rw [purelyCoreTotalFormula_def, purelyCoreC1_def]
    have hexp : (2 : ℝ) ^ (q ^ 4) =
        (2 : ℝ) ^ q * (2 : ℝ) ^ ((q ^ 2 - q) * ((q ^ 2 - q) / 2)) *
          (2 : ℝ) ^ (q ^ 3 - q) * (2 : ℝ) ^ ((q ^ 2 + q) * ((q ^ 2 - q) / 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add, purelyCore_exponent_sum q]
    rw [hexp]
    push_cast
    have h2q : (2 : ℝ) ^ q ≠ 0 := by positivity
    field_simp [h2q]
  rw [heq]
  simpa only [mul_one] using
    (tendsto_purelyCoreC2_div.mul tendsto_purelyCoreC3_div).mul tendsto_purelyCoreC4_div

end PurelyCoreLimit

section CoreComparisonLimits

/-- `1 / 2 ^ ((q ^ 2 - q) / 2) → 0` as `q → ∞`. -/
theorem tendsto_inv_two_pow_sq_sub_self_div_two :
    Filter.Tendsto (fun q : ℕ ↦ 1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) Filter.atTop (nhds 0) := by
  have hlow : ∀ᶠ q in Filter.atTop, (0 : ℝ) ≤ 1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2) :=
    Filter.Eventually.of_forall fun _ ↦ by positivity
  have hhigh : ∀ᶠ q in Filter.atTop,
      1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2) ≤ (1 / 2 : ℝ) ^ q := by
    refine Filter.eventually_atTop.mpr ⟨3, fun q hq ↦ ?_⟩
    have hq_le : q ≤ (q ^ 2 - q) / 2 := by
      have hsq : q ^ 2 - q = q * (q - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      have h2q : 2 * q ≤ q * (q - 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left q (by omega)
      have hmul : 2 * q ≤ 2 * ((q ^ 2 - q) / 2) := by
        rw [two_mul_sq_sub_self_div_two, hsq]
        exact h2q
      omega
    have hpow : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ ((q ^ 2 - q) / 2) :=
      pow_le_pow_right₀ (by norm_num) hq_le
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hlow hhigh

private lemma tendsto_div_of_bound_of_le {l : Filter ℕ} (hl : l ≤ Filter.atTop) {c c' : ℕ → ℝ}
    (hc : ∀ᶠ q in l, 0 < c q) (hc' : ∀ᶠ q in l, 0 ≤ c' q)
    (hbound : ∀ᶠ q in l, c' q < (1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) * c q) :
    Filter.Tendsto (fun q : ℕ ↦ c' q / c q) l (nhds 0) := by
  have hlow : ∀ᶠ q in l, (0 : ℝ) ≤ c' q / c q := by
    filter_upwards [hc, hc'] with q hcq hc'q
    exact div_nonneg hc'q hcq.le
  have hhigh : ∀ᶠ q in l, c' q / c q ≤ 1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2) := by
    filter_upwards [hc, hbound] with q hcq hbq
    exact (div_le_iff₀ hcq).mpr hbq.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_two_pow_sq_sub_self_div_two.mono_left hl) hlow hhigh

/-- Along any filter `l ≤ Filter.atTop`, if `0 < c q`, `0 ≤ c' q`, and
`c' q < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c q` eventually along `l`, then `c q / (c q + c' q) → 1`
along `l`. -/
theorem tendsto_purelyCore_div_add_of_bound_of_le {l : Filter ℕ} (hl : l ≤ Filter.atTop)
    {c c' : ℕ → ℝ} (hc : ∀ᶠ q in l, 0 < c q) (hc' : ∀ᶠ q in l, 0 ≤ c' q)
    (hbound : ∀ᶠ q in l, c' q < (1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) * c q) :
    Filter.Tendsto (fun q : ℕ ↦ c q / (c q + c' q)) l (nhds 1) := by
  have hratio : Filter.Tendsto (fun q : ℕ ↦ c' q / c q) l (nhds 0) :=
    tendsto_div_of_bound_of_le hl hc hc' hbound
  have hden : Filter.Tendsto (fun q : ℕ ↦ 1 + c' q / c q) l (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hratio
  have hinv : Filter.Tendsto (fun q : ℕ ↦ (1 + c' q / c q)⁻¹) l (nhds 1) := by
    simpa only [inv_one] using hden.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [hc, hc'] with q hcq hc'q
  have hne : c q ≠ 0 := hcq.ne'
  have hsum : c q + c' q ≠ 0 := (add_pos_of_pos_of_nonneg hcq hc'q).ne'
  field_simp [hne, hsum]

/-- Along any filter `l ≤ Filter.atTop`, if `0 < c q`, `0 ≤ c' q`,
`c' q < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c q` eventually along `l`, and `c q / 2 ^ (q ^ 4) → 1`
along `l`, then `(c q + c' q) / 2 ^ (q ^ 4) → 1` along `l`. -/
theorem tendsto_purelyCore_add_div_two_pow_pow_four_of_bound_of_le {l : Filter ℕ}
    (hl : l ≤ Filter.atTop) {c c' : ℕ → ℝ} (hc : ∀ᶠ q in l, 0 < c q)
    (hc' : ∀ᶠ q in l, 0 ≤ c' q)
    (hbound : ∀ᶠ q in l, c' q < (1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) * c q)
    (hlim : Filter.Tendsto (fun q : ℕ ↦ c q / (2 : ℝ) ^ (q ^ 4)) l (nhds 1)) :
    Filter.Tendsto (fun q : ℕ ↦ (c q + c' q) / (2 : ℝ) ^ (q ^ 4)) l (nhds 1) := by
  have hratio : Filter.Tendsto (fun q : ℕ ↦ c' q / c q) l (nhds 0) :=
    tendsto_div_of_bound_of_le hl hc hc' hbound
  have hfactor : Filter.Tendsto (fun q : ℕ ↦ 1 + c' q / c q) l (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hratio
  have hprod : Filter.Tendsto (fun q : ℕ ↦ (c q / (2 : ℝ) ^ (q ^ 4)) * (1 + c' q / c q))
      l (nhds 1) := by
    simpa only [mul_one] using hlim.mul hfactor
  refine hprod.congr' ?_
  filter_upwards [hc] with q hcq
  have hne : c q ≠ 0 := hcq.ne'
  field_simp [hne]

/-- Filter-generalized form of `Theorem \ref{Asymptotic main thm}` parts (2)–(3): along any
`l ≤ Filter.atTop`, if `0 < c q`, `0 ≤ c' q`, and `c' q < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c q`
eventually along `l`, and `c q / 2 ^ (q ^ 4) → 1` along `l`, then `c q / (c q + c' q) → 1` and
`(c q + c' q) / 2 ^ (q ^ 4) → 1` along `l`. -/
theorem tendsto_purelyCore_div_core_of_bound_of_le {l : Filter ℕ} (hl : l ≤ Filter.atTop)
    {c c' : ℕ → ℝ} (hc : ∀ᶠ q in l, 0 < c q) (hc' : ∀ᶠ q in l, 0 ≤ c' q)
    (hbound : ∀ᶠ q in l, c' q < (1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) * c q)
    (hlim : Filter.Tendsto (fun q : ℕ ↦ c q / (2 : ℝ) ^ (q ^ 4)) l (nhds 1)) :
    Filter.Tendsto (fun q : ℕ ↦ c q / (c q + c' q)) l (nhds 1) ∧
      Filter.Tendsto (fun q : ℕ ↦ (c q + c' q) / (2 : ℝ) ^ (q ^ 4)) l (nhds 1) :=
  ⟨tendsto_purelyCore_div_add_of_bound_of_le hl hc hc' hbound,
    tendsto_purelyCore_add_div_two_pow_pow_four_of_bound_of_le hl hc hc' hbound hlim⟩

/-- If `c, c' : ℕ → ℝ` satisfy `0 < c q`, `0 ≤ c' q`, and
`c' q < (1 / 2 ^ ((q ^ 2 - q) / 2)) * c q` for all sufficiently large `q`, and
`c q / 2 ^ (q ^ 4) → 1`, then `c q / (c q + c' q) → 1` and `(c q + c' q) / 2 ^ (q ^ 4) → 1`. -/
theorem tendsto_purelyCore_div_core_of_bound {c c' : ℕ → ℝ}
    (hc : ∀ᶠ q in Filter.atTop, 0 < c q) (hc' : ∀ᶠ q in Filter.atTop, 0 ≤ c' q)
    (hbound : ∀ᶠ q in Filter.atTop, c' q < (1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2)) * c q)
    (hlim : Filter.Tendsto (fun q : ℕ ↦ c q / (2 : ℝ) ^ (q ^ 4)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun q : ℕ ↦ c q / (c q + c' q)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun q : ℕ ↦ (c q + c' q) / (2 : ℝ) ^ (q ^ 4)) Filter.atTop (nhds 1) :=
  tendsto_purelyCore_div_core_of_bound_of_le le_rfl hc hc' hbound hlim

end CoreComparisonLimits

end Papers.arxiv_2405_04106
