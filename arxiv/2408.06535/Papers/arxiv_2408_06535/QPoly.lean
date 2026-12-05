module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodek Bryc, "Stationary Distribution of
   open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer
   ensemble", arXiv:2408.06535, https://arxiv.org/abs/2408.06535, DOI:
   https://doi.org/10.30757/ALEA.v22-04. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06535.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Polynomiality, Power Series, and Bounds for `w_\sigma(z)` (`arXiv:2408.06535`)

Formalization of Jackson $q$-derivative identities, Lemma 1, the convergent
power-series representation `\eqref{w-def}`, extremal composition bounds and $z \to 1^-$ limits,
and the explicit $L = 1$ two-layer weight formulas for Wlodek Bryc, *"Stationary distribution of
open asymmetric simple exclusion processes on an interval as a marginal of a two-layer ensemble"*
(`arXiv:2408.06535`, ALEA 22, 131-148, 2025). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06535.qDerivMulId_sub_mul_qDeriv`,
  `Papers.arxiv_2408_06535.qDeriv_inv_qPochhammer`,
  `Papers.arxiv_2408_06535.qDeriv_inv_one_sub`: Jackson $q$-commutation `\eqref{D-q-comm}` and
  reciprocal $q$-Pochhammer differentiation `\eqref{Dq-prop}`.
* `Papers.arxiv_2408_06535.qStepD_coeff_nonneg`, `Papers.arxiv_2408_06535.qStepD_natDegree_le`,
  `Papers.arxiv_2408_06535.qStepD_coeff_top`, `Papers.arxiv_2408_06535.wPoly_coeff_nonneg`,
  `Papers.arxiv_2408_06535.wPoly_natDegree_le`, `Papers.arxiv_2408_06535.wPoly_natDegree_eq`,
  `Papers.arxiv_2408_06535.qDeriv_poly_div_qPochhammer`,
  `Papers.arxiv_2408_06535.qDerivMulId_poly_div_qPochhammer`,
  `Papers.arxiv_2408_06535.wRational_eq_wPoly`: polynomiality, nonnegativity, degree bounds, and
  agreement with the rational expression `\eqref{w2Dq}` (Lemma 1).
* `Papers.arxiv_2408_06535.summable_pow_mul_prod_qInt`,
  `Papers.arxiv_2408_06535.wPoly_eval_eq_qPochhammer_mul_tsum`,
  `Papers.arxiv_2408_06535.wPoly_eval_zero`, `Papers.arxiv_2408_06535.wPoly_pos_of_nonneg`,
  `Papers.arxiv_2408_06535.wPoly_q_zero`, `Papers.arxiv_2408_06535.wPoly_ones`,
  `Papers.arxiv_2408_06535.wPoly_single_le_wPoly`,
  `Papers.arxiv_2408_06535.wPoly_le_wPoly_ones`,
  `Papers.arxiv_2408_06535.wPoly_ones_sub_single_le`,
  `Papers.arxiv_2408_06535.wPoly_eval_one`: power series `\eqref{w-def}`, positivity, extremal
  inequalities, and evaluation at $z = 0, 1$.
* `Papers.arxiv_2408_06535.twoLayerWeight_finOne`,
  `Papers.arxiv_2408_06535.twoLayerTildeWeight_finOne`: explicit $L = 1$ evaluations of $Q$ and
  $\widetilde{Q}$.

## Source correspondence

Corresponds to Section 1.2 (`\label{Dq-def}`, lines 426-461),
Section 1.3 ($L = 1$ formulas, lines 586-614), and Section 2.1 (`\label{D-q-comm}`,
Lemma 1 `\label{lem1}`, lines 832-952) of `main.tex` (`arXiv:2408.06535`).
-/

public section

namespace Papers.arxiv_2408_06535

open scoped BigOperators Polynomial

/-! ### 1. Jackson derivative identities -/

section QDerivIdentities

/-- The $q$-commutation identity `(D_q z) f - q z (D_q f) = f` away from `0` for `q ≠ 1`. -/
theorem qDerivMulId_sub_mul_qDeriv {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0) (f : ℝ → ℝ) :
    qDerivMulId q f z - q * z * QCalculus.qDeriv q f z = f z := by
  rw [qDerivMulId_apply, QCalculus.qDeriv_of_ne_zero hz, QCalculus.qDeriv_of_ne_zero hz]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp
  ring

private lemma qPochhammer_ne_zero_of_succ {z q : ℝ} {n : ℕ}
    (hP : QAnalogue.qPochhammer z q (n + 1) ≠ 0) :
    QAnalogue.qPochhammer z q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_succ_right] at hP
  exact left_ne_zero_of_mul hP

private lemma qPochhammer_mul_ne_zero_of_succ {z q : ℝ} {n : ℕ}
    (hP : QAnalogue.qPochhammer z q (n + 1) ≠ 0) :
    QAnalogue.qPochhammer (q * z) q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_succ_left, mul_comm z q] at hP
  exact right_ne_zero_of_mul hP

/-- Jackson derivative of `(z; q)_n⁻¹` for `q ≠ 1`, `z ≠ 0`, and `(z; q)_{n+1} ≠ 0`. -/
theorem qDeriv_inv_qPochhammer (n : ℕ) {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0)
    (hP : QAnalogue.qPochhammer z q (n + 1) ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ (QAnalogue.qPochhammer t q n)⁻¹) z =
      QAnalogue.qInt q n / QAnalogue.qPochhammer z q (n + 1) := by
  have hn : QAnalogue.qPochhammer z q n ≠ 0 := qPochhammer_ne_zero_of_succ hP
  have hqz : QAnalogue.qPochhammer (q * z) q n ≠ 0 := qPochhammer_mul_ne_zero_of_succ hP
  have hden : (1 - q) * z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq.symm) hz
  rw [QCalculus.qDeriv_of_ne_zero hz, div_eq_div_iff hden hP, sub_mul]
  have h1 : (QAnalogue.qPochhammer z q n)⁻¹ * QAnalogue.qPochhammer z q (n + 1) =
      1 - z * q ^ n := by
    rw [QAnalogue.qPochhammer_succ_right, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have h2 : (QAnalogue.qPochhammer (q * z) q n)⁻¹ * QAnalogue.qPochhammer z q (n + 1) =
      1 - z := by
    rw [QAnalogue.qPochhammer_succ_left, mul_comm z q, mul_left_comm, inv_mul_cancel₀ hqz, mul_one]
  rw [h1, h2]
  calc
    1 - z * q ^ n - (1 - z) = z * (1 - q ^ n) := by ring
    _ = z * ((1 - q) * QAnalogue.qInt q n) := by rw [QAnalogue.one_sub_mul_qInt]
    _ = QAnalogue.qInt q n * ((1 - q) * z) := by ring

/-- Jackson derivative of `(1 - t)⁻¹` away from `0` when `(z; q)_2 ≠ 0` and `q ≠ 1`. -/
theorem qDeriv_inv_one_sub {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0)
    (hP : QAnalogue.qPochhammer z q 2 ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ (1 - t)⁻¹) z = 1 / QAnalogue.qPochhammer z q 2 := by
  simpa [QAnalogue.qPochhammer_one, QAnalogue.qInt_one_right] using
    qDeriv_inv_qPochhammer 1 hq hz hP

end QDerivIdentities

/-! ### 2. Polynomiality, coefficients, degree bounds, and rational equivalence -/

section PolynomialAndRational

private lemma qInt_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ QAnalogue.qInt q n := by
  rw [QAnalogue.qInt_def]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq i

private lemma qInt_mono {q : ℝ} (hq : 0 ≤ q) {m n : ℕ} (hmn : m ≤ n) :
    QAnalogue.qInt q m ≤ QAnalogue.qInt q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [QAnalogue.qInt_add]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq m) (qInt_nonneg hq k))

private lemma qInt_zero_left_of_pos {n : ℕ} (hn : 0 < n) : QAnalogue.qInt (0 : ℝ) n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [QAnalogue.qInt_succ', zero_mul, add_zero]

private lemma qPochhammer_zero_left (q : ℝ) (n : ℕ) : QAnalogue.qPochhammer 0 q n = 1 := by
  rw [QAnalogue.qPochhammer_def]; simp

private lemma qPochhammer_zero_right_succ (a : ℝ) (n : ℕ) :
    QAnalogue.qPochhammer a 0 (n + 1) = 1 - a := by
  rw [QAnalogue.qPochhammer_succ_left, mul_zero, qPochhammer_zero_left, mul_one]

private lemma qPochhammer_pos {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    0 < QAnalogue.qPochhammer a q n := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
  rcases le_or_gt 0 a with ha0 | ha0
  · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans_lt ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hq0 k)).trans_lt zero_lt_one

/-- Nonnegativity of coefficients under `qStepD` for `q ≥ 0`. -/
theorem qStepD_coeff_nonneg {q : ℝ} (hq : 0 ≤ q) (d : ℕ) {p : ℝ[X]}
    (hp : ∀ j : ℕ, 0 ≤ p.coeff j) (j : ℕ) :
    0 ≤ (qStepD q d p).coeff j := by
  rw [qStepD_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  refine mul_nonneg (hp i) (add_nonneg ?_ ?_)
  · refine mul_nonneg (mul_nonneg (pow_nonneg hq i) (qInt_nonneg hq (d - i))) ?_
    split_ifs <;> norm_num
  · refine mul_nonneg (qInt_nonneg hq i) ?_
    split_ifs <;> norm_num

/-- Degree bound `(qStepD q d p).natDegree ≤ p.natDegree`. -/
theorem qStepD_natDegree_le (q : ℝ) (d : ℕ) (p : ℝ[X]) :
    (qStepD q d p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [qStepD_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
  have hj1k : j - 1 < k := lt_of_le_of_lt (Nat.sub_le j 1) hjk
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  simp

/-- Top coefficient formula for `qStepD q d p` at `p.natDegree`. -/
theorem qStepD_coeff_top (q : ℝ) (d : ℕ) (p : ℝ[X]) :
    (qStepD q d p).coeff p.natDegree =
      p.coeff p.natDegree * q ^ p.natDegree * QAnalogue.qInt q (d - p.natDegree) := by
  rw [qStepD_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      (Polynomial.C (p.coeff j) *
        (Polynomial.C (q ^ j * QAnalogue.qInt q (d - j)) * Polynomial.X ^ j +
          Polynomial.C (QAnalogue.qInt q j) * Polynomial.X ^ (j - 1))).coeff p.natDegree =
      if j = p.natDegree then
        p.coeff p.natDegree * q ^ p.natDegree * QAnalogue.qInt q (d - p.natDegree)
      else 0 := by
    intro j hj
    have hjle : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    have hsec : QAnalogue.qInt q j * (if p.natDegree = j - 1 then (1 : ℝ) else 0) = 0 := by
      rcases j with _ | j
      · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    rw [hsec, add_zero]
    by_cases hjp : j = p.natDegree
    · subst hjp; simp [mul_assoc]
    · simp [hjp, Ne.symm hjp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Action of `qStepD` on a constant polynomial `C c`. -/
theorem qStepD_C (q : ℝ) (d : ℕ) (c : ℝ) :
    qStepD q d (Polynomial.C c) = Polynomial.C (c * QAnalogue.qInt q d) := by
  rw [qStepD_def, Polynomial.natDegree_C, zero_add, Finset.sum_range_one]
  simp [Polynomial.C_mul]

private lemma qStepD_zero_X (d : ℕ) : qStepD 0 d Polynomial.X = 1 := by
  rw [qStepD_def, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private noncomputable def wConsRec (q : ℝ) (s : ℕ) (p : ℝ[X]) (m : ℕ) : ℝ[X] :=
  Nat.rec (qStepD q (s + 1) p) (fun i acc ↦ qStepD q (s + 2 + i) (Polynomial.X * acc)) m

private lemma wConsRec_zero (q : ℝ) (s : ℕ) (p : ℝ[X]) :
    wConsRec q s p 0 = qStepD q (s + 1) p := rfl

private lemma wConsRec_succ (q : ℝ) (s : ℕ) (p : ℝ[X]) (m : ℕ) :
    wConsRec q s p (m + 1) = qStepD q (s + 2 + m) (Polynomial.X * wConsRec q s p m) := rfl

private lemma wBlocksPoly_cons_eq (q : ℝ) (k : ℕ) (rest : List ℕ) :
    wBlocksPoly q (k :: rest) = wConsRec q rest.sum (wBlocksPoly q rest) (k - 1) := by
  rw [wBlocksPoly_cons]; rfl

private lemma wConsRec_coeff_nonneg {q : ℝ} (hq : 0 ≤ q) (s : ℕ) {p : ℝ[X]}
    (hp : ∀ j : ℕ, 0 ≤ p.coeff j) (m j : ℕ) :
    0 ≤ (wConsRec q s p m).coeff j := by
  induction m generalizing j with
  | zero =>
    rw [wConsRec_zero]
    exact qStepD_coeff_nonneg hq (s + 1) hp j
  | succ m ihm =>
    rw [wConsRec_succ]
    refine qStepD_coeff_nonneg hq (s + 2 + m) (fun i ↦ ?_) j
    cases i with
    | zero => simp
    | succ i => rw [Polynomial.coeff_X_mul]; exact ihm i

/-- Coefficient nonnegativity of `wBlocksPoly q blocks` for `q ≥ 0`. -/
theorem wBlocksPoly_coeff_nonneg {q : ℝ} (hq : 0 ≤ q) (blocks : List ℕ) (j : ℕ) :
    0 ≤ (wBlocksPoly q blocks).coeff j := by
  induction blocks generalizing j with
  | nil =>
    rw [wBlocksPoly_nil, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | cons k rest ih =>
    rw [wBlocksPoly_cons_eq]
    exact wConsRec_coeff_nonneg hq rest.sum ih (k - 1) j

/-- Coefficient nonnegativity of `wPoly q σ` for `q ≥ 0`. -/
theorem wPoly_coeff_nonneg {q : ℝ} (hq : 0 ≤ q) {L : ℕ} (σ : Composition (L + 1)) (j : ℕ) :
    0 ≤ (wPoly q σ).coeff j := by
  rw [wPoly_def]
  exact wBlocksPoly_coeff_nonneg hq σ.blocks j

private lemma wConsRec_natDegree_le (q : ℝ) (s : ℕ) (p : ℝ[X]) (m : ℕ) :
    (wConsRec q s p m).natDegree ≤ p.natDegree + m := by
  induction m with
  | zero =>
    rw [wConsRec_zero, add_zero]
    exact qStepD_natDegree_le q (s + 1) p
  | succ m ihm =>
    rw [wConsRec_succ]
    have h1 := qStepD_natDegree_le q (s + 2 + m) (Polynomial.X * wConsRec q s p m)
    have h2 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := wConsRec q s p m)
    rw [Polynomial.natDegree_X] at h2
    exact h1.trans (h2.trans (by omega))

/-- Degree bound for `wBlocksPoly q blocks` when all block sizes are positive. -/
theorem wBlocksPoly_natDegree_le (q : ℝ) (blocks : List ℕ) (hb : ∀ k ∈ blocks, 0 < k) :
    (wBlocksPoly q blocks).natDegree ≤ blocks.sum - blocks.length := by
  induction blocks with
  | nil => simp [wBlocksPoly_nil]
  | cons k rest ih =>
    have hk : 0 < k := hb k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 0 < b := fun b hmem ↦ hb b (List.mem_cons_of_mem k hmem)
    have hih : (wBlocksPoly q rest).natDegree ≤ rest.sum - rest.length := ih hrest
    have hlen : rest.length ≤ rest.sum := List.length_le_sum_of_one_le rest hrest
    rw [wBlocksPoly_cons_eq]
    refine (wConsRec_natDegree_le q rest.sum (wBlocksPoly q rest) (k - 1)).trans ?_
    simp only [List.sum_cons, List.length_cons]
    omega

/-- Degree bound `(wPoly q σ).natDegree ≤ L + 1 - σ.blocks.length`. -/
theorem wPoly_natDegree_le (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) :
    (wPoly q σ).natDegree ≤ L + 1 - σ.blocks.length := by
  rw [wPoly_def]
  have h := wBlocksPoly_natDegree_le q σ.blocks fun _ hk ↦ σ.blocks_pos hk
  rwa [σ.blocks_sum] at h

private lemma qStepD_natDegree_and_leadingCoeff {q : ℝ} (hq : 0 < q) {d : ℕ} {p : ℝ[X]}
    (hpd : p.natDegree < d) (hplc : 0 < p.leadingCoeff) :
    (qStepD q d p).natDegree = p.natDegree ∧ 0 < (qStepD q d p).leadingCoeff := by
  have htop : 0 < (qStepD q d p).coeff p.natDegree := by
    rw [qStepD_coeff_top]
    exact mul_pos (mul_pos hplc (pow_pos hq p.natDegree))
      (QCalculus.qInt_pos hq.le (Nat.sub_pos_of_lt hpd))
  have hdeg : (qStepD q d p).natDegree = p.natDegree :=
    le_antisymm (qStepD_natDegree_le q d p) (Polynomial.le_natDegree_of_ne_zero htop.ne')
  exact ⟨hdeg, by rwa [Polynomial.leadingCoeff, hdeg]⟩

private lemma wConsRec_natDegree_and_leadingCoeff {q : ℝ} (hq : 0 < q) (s : ℕ) {p : ℝ[X]}
    (hps : p.natDegree ≤ s) (hplc : 0 < p.leadingCoeff) (m : ℕ) :
    (wConsRec q s p m).natDegree = p.natDegree + m ∧
      0 < (wConsRec q s p m).leadingCoeff := by
  induction m with
  | zero =>
    rw [wConsRec_zero, add_zero]
    exact qStepD_natDegree_and_leadingCoeff hq (Nat.lt_succ_of_le hps) hplc
  | succ m ihm =>
    obtain ⟨hdm, hlcm⟩ := ihm
    rw [wConsRec_succ]
    have hne : wConsRec q s p m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlcm.ne'
    have hXdeg : (Polynomial.X * wConsRec q s p m).natDegree = p.natDegree + m + 1 := by
      rw [Polynomial.natDegree_X_mul hne, hdm]
    have hXlc : 0 < (Polynomial.X * wConsRec q s p m).leadingCoeff := by
      rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
    have hlt : (Polynomial.X * wConsRec q s p m).natDegree < s + 2 + m := by rw [hXdeg]; omega
    obtain ⟨hd, hc⟩ := qStepD_natDegree_and_leadingCoeff hq (d := s + 2 + m) hlt hXlc
    exact ⟨hd.trans hXdeg, hc⟩

private lemma wBlocksPoly_natDegree_and_leadingCoeff {q : ℝ} (hq : 0 < q) (blocks : List ℕ)
    (hb : ∀ k ∈ blocks, 0 < k) :
    (wBlocksPoly q blocks).natDegree = blocks.sum - blocks.length ∧
      0 < (wBlocksPoly q blocks).leadingCoeff := by
  induction blocks with
  | nil => simp [wBlocksPoly_nil]
  | cons k rest ih =>
    have hk : 0 < k := hb k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 0 < b := fun b hmem ↦ hb b (List.mem_cons_of_mem k hmem)
    obtain ⟨hdeg_rest, hlc_rest⟩ := ih hrest
    have hlen : rest.length ≤ rest.sum := List.length_le_sum_of_one_le rest hrest
    rw [wBlocksPoly_cons_eq]
    obtain ⟨hd, hc⟩ := wConsRec_natDegree_and_leadingCoeff hq rest.sum (by omega) hlc_rest (k - 1)
    refine ⟨?_, hc⟩
    rw [hd, hdeg_rest]; simp only [List.sum_cons, List.length_cons]; omega

/-- Exact degree `(wPoly q σ).natDegree = L + 1 - σ.blocks.length` for `q > 0`. -/
theorem wPoly_natDegree_eq {q : ℝ} (hq : 0 < q) {L : ℕ} (σ : Composition (L + 1)) :
    (wPoly q σ).natDegree = L + 1 - σ.blocks.length := by
  rw [wPoly_def]
  have h := (wBlocksPoly_natDegree_and_leadingCoeff hq σ.blocks fun _ hk ↦ σ.blocks_pos hk).1
  rwa [σ.blocks_sum] at h

/-- Strict positivity of `(wPoly q σ).leadingCoeff` for `q > 0`. -/
theorem wPoly_leadingCoeff_pos {q : ℝ} (hq : 0 < q) {L : ℕ} (σ : Composition (L + 1)) :
    0 < (wPoly q σ).leadingCoeff := by
  rw [wPoly_def]
  exact (wBlocksPoly_natDegree_and_leadingCoeff hq σ.blocks fun _ hk ↦ σ.blocks_pos hk).2

private lemma qInt_mul_pow_sub_eq {q : ℝ} {d j : ℕ} (hjd : j ≤ d) :
    q ^ j * QAnalogue.qInt q d - q ^ d * QAnalogue.qInt q j =
      q ^ j * QAnalogue.qInt q (d - j) := by
  have hadd := congrArg (q ^ j * ·) (QAnalogue.qInt_add q (d - j) j)
  rw [Nat.sub_add_cancel hjd, mul_add, ← mul_assoc, ← pow_add,
    add_comm j (d - j), Nat.sub_add_cancel hjd] at hadd
  linarith

private lemma qDeriv_pow_div_qPochhammer {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0)
    {d j : ℕ} (hjd : j ≤ d) (hP : QAnalogue.qPochhammer z q (d + 1) ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ t ^ j / QAnalogue.qPochhammer t q d) z =
      (q ^ j * QAnalogue.qInt q (d - j) * z ^ j + QAnalogue.qInt q j * z ^ (j - 1)) /
        QAnalogue.qPochhammer z q (d + 1) := by
  have hd : QAnalogue.qPochhammer z q d ≠ 0 := qPochhammer_ne_zero_of_succ hP
  have hinv : (QAnalogue.qPochhammer z q d)⁻¹ =
      (1 - z * q ^ d) / QAnalogue.qPochhammer z q (d + 1) := by
    rw [inv_eq_one_div, div_eq_div_iff hd hP, QAnalogue.qPochhammer_succ_right, one_mul, mul_comm]
  have hfn : (fun t ↦ t ^ j / QAnalogue.qPochhammer t q d) =
      fun t ↦ t ^ j * (QAnalogue.qPochhammer t q d)⁻¹ := by ext t; rw [div_eq_mul_inv]
  rw [hfn, QCalculus.qDeriv_mul _ _ _ hz, QCalculus.qDeriv_pow hq j z,
    qDeriv_inv_qPochhammer d hq hz hP, hinv, mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ z j, mul_pow]
    calc
      QAnalogue.qInt q (j + 1) * z ^ j * (1 - z * q ^ d) +
          q ^ (j + 1) * (z ^ j * z) * QAnalogue.qInt q d
        = (q ^ (j + 1) * QAnalogue.qInt q d - q ^ d * QAnalogue.qInt q (j + 1)) * (z ^ j * z) +
            QAnalogue.qInt q (j + 1) * z ^ j := by ring
      _ = q ^ (j + 1) * QAnalogue.qInt q (d - (j + 1)) * (z ^ j * z) +
            QAnalogue.qInt q (j + 1) * z ^ j := by rw [qInt_mul_pow_sub_eq hjd]

/-- Jackson derivative of `p(z) / (z; q)_d` for `p.natDegree ≤ d`. -/
theorem qDeriv_poly_div_qPochhammer {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0) {d : ℕ} {p : ℝ[X]}
    (hpd : p.natDegree ≤ d) (hP : QAnalogue.qPochhammer z q (d + 1) ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ p.eval t / QAnalogue.qPochhammer t q d) z =
      (qStepD q d p).eval z / QAnalogue.qPochhammer z q (d + 1) := by
  have hfun : (fun t ↦ p.eval t / QAnalogue.qPochhammer t q d) =
      fun t ↦ ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (t ^ j / QAnalogue.qPochhammer t q d) := by
    ext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_assoc']
  rw [hfun, QCalculus.qDeriv_fun_sum _ q _ hz, qStepD_def, Polynomial.eval_finsetSum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hpd
  rw [QCalculus.qDeriv_const_mul q _ _ hz, qDeriv_pow_div_qPochhammer hq hz hjd hP, mul_div_assoc']
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- Jackson `(D_q z)` operator on `p(z) / (z; q)_d` for `(X * p).natDegree ≤ d`. -/
theorem qDerivMulId_poly_div_qPochhammer {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0) {d : ℕ} {p : ℝ[X]}
    (hpd : (Polynomial.X * p).natDegree ≤ d) (hP : QAnalogue.qPochhammer z q (d + 1) ≠ 0) :
    qDerivMulId q (fun t ↦ p.eval t / QAnalogue.qPochhammer t q d) z =
      (qStepD q d (Polynomial.X * p)).eval z / QAnalogue.qPochhammer z q (d + 1) := by
  rw [qDerivMulId_apply]
  have hfun : (fun t ↦ t * (p.eval t / QAnalogue.qPochhammer t q d)) =
      fun t ↦ (Polynomial.X * p).eval t / QAnalogue.qPochhammer t q d := by
    ext t; rw [Polynomial.eval_mul, Polynomial.eval_X, mul_div_assoc']
  rw [hfun]
  exact qDeriv_poly_div_qPochhammer hq hz hpd hP

private lemma qDeriv_congr_of_ne_zero {q : ℝ} {f g : ℝ → ℝ} {z : ℝ} (hz : z ≠ 0)
    (h1 : f z = g z) (h2 : f (q * z) = g (q * z)) :
    QCalculus.qDeriv q f z = QCalculus.qDeriv q g z := by
  rw [QCalculus.qDeriv_of_ne_zero hz, QCalculus.qDeriv_of_ne_zero hz, h1, h2]

private lemma qDerivMulId_congr_of_ne_zero {q : ℝ} {f g : ℝ → ℝ} {z : ℝ} (hz : z ≠ 0)
    (h1 : f z = g z) (h2 : f (q * z) = g (q * z)) :
    qDerivMulId q f z = qDerivMulId q g z := by
  rw [qDerivMulId_apply, qDerivMulId_apply]
  exact qDeriv_congr_of_ne_zero hz (by rw [h1]) (by rw [h2])

private lemma hasDerivAt_inv_one_sub_zero : HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) 1 0 := by
  convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).inv
    (by norm_num) using 1
  · ext u; simp
  · norm_num

private lemma qDeriv_zero_inv_one_sub {g : ℝ → ℝ} (hg : ∀ t : ℝ, t ≠ 1 → g t = (1 - t)⁻¹)
    {z : ℝ} (hz : z ≠ 1) :
    QCalculus.qDeriv 0 g z = (1 - z)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    have hev : g =ᶠ[nhds (0 : ℝ)] fun u : ℝ ↦ (1 - u)⁻¹ :=
      eventually_nhds_iff.mpr ⟨{t : ℝ | t ≠ 1}, hg, isOpen_ne, by norm_num⟩
    rw [QCalculus.qDeriv_zero, hev.deriv_eq, hasDerivAt_inv_one_sub_zero.deriv, sub_zero, inv_one]
  · rw [QCalculus.qDeriv_of_ne_zero hz0, zero_mul, sub_zero, one_mul, hg z hz,
      hg 0 (by norm_num), sub_zero, inv_one]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    field_simp; ring

private lemma qDerivMulId_zero_inv_one_sub {g : ℝ → ℝ} (hg : ∀ t : ℝ, t ≠ 1 → g t = (1 - t)⁻¹)
    {z : ℝ} (hz : z ≠ 1) :
    qDerivMulId 0 g z = (1 - z)⁻¹ := by
  rw [qDerivMulId_apply]
  by_cases hz0 : z = 0
  · subst hz0
    have hev : (fun u : ℝ ↦ u * g u) =ᶠ[nhds (0 : ℝ)] fun u : ℝ ↦ u * (1 - u)⁻¹ :=
      eventually_nhds_iff.mpr
        ⟨{t : ℝ | t ≠ 1}, fun t ht ↦ by dsimp only; rw [hg t ht], isOpen_ne, by norm_num⟩
    have hmul : HasDerivAt (fun u : ℝ ↦ u * (1 - u)⁻¹) 1 0 := by
      convert (hasDerivAt_id (0 : ℝ)).mul hasDerivAt_inv_one_sub_zero using 1
      · ext u; simp
      · norm_num
    rw [QCalculus.qDeriv_zero, hev.deriv_eq, hmul.deriv, sub_zero, inv_one]
  · rw [QCalculus.qDeriv_of_ne_zero hz0, zero_mul, sub_zero, one_mul, zero_mul, sub_zero,
      hg z hz, mul_div_cancel_left₀ _ hz0]

private lemma compQOp_zero_inv_one_sub (blocks : List ℕ) (g : ℝ → ℝ)
    (hg : ∀ t : ℝ, t ≠ 1 → g t = (1 - t)⁻¹) {z : ℝ} (hz : z ≠ 1) :
    compQOp 0 blocks g z = (1 - z)⁻¹ := by
  induction blocks generalizing g z with
  | nil => rw [compQOp_nil]; exact hg z hz
  | cons k rest ih =>
    rw [compQOp_cons, compQBlockOp_def]
    have h1 : ∀ t : ℝ, t ≠ 1 → QCalculus.qDeriv 0 (compQOp 0 rest g) t = (1 - t)⁻¹ :=
      fun t ht ↦ qDeriv_zero_inv_one_sub (fun u hu ↦ ih g hg hu) ht
    have hiter : ∀ n : ℕ, ∀ u, u ≠ 1 →
        (qDerivMulId 0)^[n] (QCalculus.qDeriv 0 (compQOp 0 rest g)) u = (1 - u)⁻¹ := by
      intro n
      induction n with
      | zero => exact h1
      | succ n ihn =>
        intro u hu
        rw [Function.iterate_succ_apply']
        exact qDerivMulId_zero_inv_one_sub ihn hu
    exact hiter (k - 1) z hz

private lemma wConsRec_zero_left (s m : ℕ) : wConsRec 0 s 1 m = 1 := by
  induction m with
  | zero =>
    rw [wConsRec_zero, ← Polynomial.C_1, qStepD_C, qInt_zero_left_of_pos (Nat.succ_pos _),
      mul_one, Polynomial.C_1]
  | succ m ihm =>
    rw [wConsRec_succ, ihm, mul_one, qStepD_zero_X]

private lemma wBlocksPoly_zero_left (blocks : List ℕ) : wBlocksPoly 0 blocks = 1 := by
  induction blocks with
  | nil => exact wBlocksPoly_nil 0
  | cons k rest ih =>
    rw [wBlocksPoly_cons_eq, ih]
    exact wConsRec_zero_left rest.sum (k - 1)

private lemma wConsRec_rational {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (s : ℕ)
    (p : ℝ[X]) (hps : p.natDegree ≤ s) (g : ℝ → ℝ)
    (hg : ∀ {t : ℝ}, t ≠ 0 → QAnalogue.qPochhammer t q (s + 1) ≠ 0 →
      g t = p.eval t / QAnalogue.qPochhammer t q (s + 1)) (i : ℕ) :
    (wConsRec q s p i).natDegree ≤ s + i ∧
      ∀ {v : ℝ}, v ≠ 0 → QAnalogue.qPochhammer v q (s + 2 + i) ≠ 0 →
        (qDerivMulId q)^[i] (QCalculus.qDeriv q g) v =
          (wConsRec q s p i).eval v / QAnalogue.qPochhammer v q (s + 2 + i) := by
  induction i with
  | zero =>
    rw [wConsRec_zero, add_zero]
    refine ⟨(qStepD_natDegree_le q (s + 1) p).trans hps, fun {v} hv hPv ↦ ?_⟩
    rw [Function.iterate_zero_apply,
      qDeriv_congr_of_ne_zero (g := fun u ↦ p.eval u / QAnalogue.qPochhammer u q (s + 1)) hv
        (hg hv (qPochhammer_ne_zero_of_succ hPv))
        (hg (mul_ne_zero hq0 hv) (qPochhammer_mul_ne_zero_of_succ hPv))]
    exact qDeriv_poly_div_qPochhammer hq1 hv (hps.trans (Nat.le_succ _)) hPv
  | succ i ihi =>
    obtain ⟨hdeg_i, heq_i⟩ := ihi
    rw [wConsRec_succ]
    have hXdeg1 : (Polynomial.X * wConsRec q s p i).natDegree ≤ s + (i + 1) := by
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := wConsRec q s p i)
      rw [Polynomial.natDegree_X] at h1
      omega
    have hXdeg : (Polynomial.X * wConsRec q s p i).natDegree ≤ s + 2 + i :=
      hXdeg1.trans (by omega)
    refine ⟨(qStepD_natDegree_le q (s + 2 + i) _).trans hXdeg1, fun {v} hv hPv ↦ ?_⟩
    rw [Function.iterate_succ_apply',
      qDerivMulId_congr_of_ne_zero
        (g := fun u ↦ (wConsRec q s p i).eval u / QAnalogue.qPochhammer u q (s + 2 + i)) hv
        (heq_i hv (qPochhammer_ne_zero_of_succ hPv))
        (heq_i (mul_ne_zero hq0 hv) (qPochhammer_mul_ne_zero_of_succ hPv))]
    exact qDerivMulId_poly_div_qPochhammer hq1 hv hXdeg hPv

private lemma wBlocksRational_eq_wBlocksPoly_div {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (blocks : List ℕ) (hb : ∀ k ∈ blocks, 0 < k) :
    ∀ {z : ℝ}, z ≠ 0 → QAnalogue.qPochhammer z q (blocks.sum + 1) ≠ 0 →
      compQOp q blocks (fun t ↦ (1 - t)⁻¹) z =
        (wBlocksPoly q blocks).eval z / QAnalogue.qPochhammer z q (blocks.sum + 1) := by
  induction blocks with
  | nil =>
    intro z _ _
    rw [compQOp_nil, wBlocksPoly_nil, List.sum_nil, zero_add, QAnalogue.qPochhammer_one,
      Polynomial.eval_one, one_div]
  | cons k rest ih =>
    intro z hz hP
    have hk : 0 < k := hb k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 0 < b := fun b hb' ↦ hb b (List.mem_cons_of_mem k hb')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hdeg_rest : (wBlocksPoly q rest).natDegree ≤ rest.sum :=
      (wBlocksPoly_natDegree_le q rest hrest).trans (Nat.sub_le _ _)
    have hrec := wConsRec_rational hq0 hq1 rest.sum (wBlocksPoly q rest) hdeg_rest
      (compQOp q rest (fun t ↦ (1 - t)⁻¹)) (fun {t} ht hPt ↦ ih hrest ht hPt) m
    rw [compQOp_cons, compQBlockOp_def, wBlocksPoly_cons_eq, Nat.succ_sub_one]
    have hm_sum : rest.sum + 2 + m = (m.succ :: rest).sum + 1 := by
      simp only [List.sum_cons]; omega
    rw [← hm_sum]
    exact hrec.2 hz (by rwa [hm_sum])

/-- Agreement of the rational expression `wRational q σ z` and the polynomial `(wPoly q σ).eval z`
away from `0` and the zeros of `(z; q)_{L+2}` for `q ≠ 1`. -/
theorem wRational_eq_wPoly {q : ℝ} (hq : q ≠ 1) {L : ℕ} (σ : Composition (L + 1))
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (L + 2) ≠ 0) :
    wRational q σ z = (wPoly q σ).eval z := by
  by_cases hq0 : q = 0
  · subst hq0
    have hz1 : z ≠ 1 := fun h1 ↦ by
      subst h1; rw [QAnalogue.qPochhammer_succ_left, sub_self, zero_mul] at hP; exact hP rfl
    rw [wRational_def, wPoly_def, wBlocksPoly_zero_left, Polynomial.eval_one,
      compQOp_zero_inv_one_sub σ.blocks _ (fun _ _ ↦ rfl) hz1,
      qPochhammer_zero_right_succ, mul_inv_cancel₀ (sub_ne_zero.mpr hz1.symm)]
  · have hsum : σ.blocks.sum + 1 = L + 2 := by rw [σ.blocks_sum]
    have hrat := wBlocksRational_eq_wBlocksPoly_div hq0 hq σ.blocks (fun _ hk ↦ σ.blocks_pos hk)
      hz (by rwa [hsum])
    rw [wRational_def, hrat, hsum, wPoly_def, mul_div_cancel₀ _ hP]

end PolynomialAndRational

/-! ### 3. Power series representation `\eqref{w-def}`, bounds, and evaluations -/

section PowerSeriesAndBounds

private lemma qInt_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    QAnalogue.qInt q n ≤ (1 - q)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hq1)]
  calc
    QAnalogue.qInt q n * (1 - q) = 1 - q ^ n := by rw [mul_comm, QAnalogue.one_sub_mul_qInt]
    _ ≤ 1 := sub_le_self 1 (pow_nonneg hq0 n)

private lemma summable_pow_mul_bounded {z C : ℝ} (hz : |z| < 1) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, |a n| ≤ C) :
    Summable (fun n : ℕ ↦ z ^ n * a n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ |z| ^ n * C)
    ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_right C) fun n ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ha n) (pow_nonneg (abs_nonneg z) n)

/-- Summability of the power series in `\eqref{w-def}` for `0 ≤ q < 1` and `|z| < 1`. -/
theorem summable_pow_mul_prod_qInt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (σ : Composition (L + 1)) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ z ^ n *
      ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j]) := by
  refine summable_pow_mul_bounded hz (C := ∏ j : Fin σ.blocks.length, (1 - q)⁻¹ ^ σ.blocks[j])
    fun n ↦ ?_
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (qInt_nonneg hq0 _) _)]
  exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (qInt_nonneg hq0 _) _) fun j _ ↦
    pow_le_pow_left₀ (qInt_nonneg hq0 _) (qInt_le_inv_one_sub hq0 hq1 _) _

private lemma qPochhammer_ne_zero_of_abs_lt_one {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz : |z| < 1) (n : ℕ) :
    QAnalogue.qPochhammer z q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro k _ hzk
  have hlt : |z * q ^ k| < 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right (abs_nonneg z) (pow_le_one₀ hq0 hq1.le)).trans_lt hz
  rw [← sub_eq_zero.mp hzk, abs_one] at hlt
  exact lt_irrefl 1 hlt

private lemma abs_mul_q_mem_U {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 < |t|) (ht1 : |t| < 1) :
    0 < |q * t| ∧ |q * t| < 1 := by
  rw [abs_mul, abs_of_pos hq0]
  exact ⟨mul_pos hq0 ht0, (mul_le_of_le_one_left (abs_nonneg t) hq1.le).trans_lt ht1⟩

private noncomputable def qDerivPoly (q : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j * QAnalogue.qInt q j) * Polynomial.X ^ (j - 1)

private lemma qDerivPoly_eval {q : ℝ} (hq : q ≠ 1) (p : ℝ[X]) {z : ℝ} (hz : z ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ p.eval t) z = (qDerivPoly q p).eval z := by
  have heq : (fun t ↦ p.eval t) = fun t ↦ ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j * t ^ j := funext fun t ↦ p.eval_eq_sum_range t
  rw [heq, QCalculus.qDeriv_fun_sum _ q _ hz, qDerivPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [QCalculus.qDeriv_const_mul q _ _ hz, QCalculus.qDeriv_pow hq j z]
  simp [mul_assoc]

private lemma qDerivPoly_coeff_eq_zero_of_le {q : ℝ} {p : ℝ[X]} {d : ℕ}
    (hp : ∀ i, d + 1 ≤ i → p.coeff i = 0) :
    ∀ i, d ≤ i → (qDerivPoly q p).coeff i = 0 := by
  intro i hi
  rw [qDerivPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases j with _ | j
  · simp
  · by_cases hji : j = i
    · subst hji; rw [hp (j + 1) (by omega), zero_mul, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

private lemma qDerivPoly_X_mul_coeff_eq_zero_of_le {q : ℝ} {p : ℝ[X]} {d : ℕ}
    (hp : ∀ i, d ≤ i → p.coeff i = 0) :
    ∀ i, d ≤ i → (qDerivPoly q (Polynomial.X * p)).coeff i = 0 := by
  refine qDerivPoly_coeff_eq_zero_of_le fun i hi ↦ ?_
  rcases i with _ | i
  · simp
  · rw [Polynomial.coeff_X_mul]; exact hp i (by omega)

private lemma iterate_qDerivMulId_sub_on_U {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {f₀ f₁ f₂ : ℝ → ℝ} (h : ∀ t, 0 < |t| → |t| < 1 → f₀ t = f₁ t - f₂ t) (m : ℕ) :
    ∀ t, 0 < |t| → |t| < 1 →
      (qDerivMulId q)^[m] f₀ t = (qDerivMulId q)^[m] f₁ t - (qDerivMulId q)^[m] f₂ t := by
  induction m with
  | zero => exact h
  | succ m ihm =>
    intro t ht0 ht1
    obtain ⟨hqt0, hqt1⟩ := abs_mul_q_mem_U hq0 hq1 ht0 ht1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply',
      qDerivMulId_congr_of_ne_zero
        (g := fun u ↦ (qDerivMulId q)^[m] f₁ u - (qDerivMulId q)^[m] f₂ u)
        (abs_pos.mp ht0) (ihm t ht0 ht1) (ihm (q * t) hqt0 hqt1),
      qDerivMulId_apply, qDerivMulId_apply, qDerivMulId_apply]
    have hfun : (fun u ↦ u * ((qDerivMulId q)^[m] f₁ u - (qDerivMulId q)^[m] f₂ u)) =
        fun u ↦ u * (qDerivMulId q)^[m] f₁ u - u * (qDerivMulId q)^[m] f₂ u := by
      ext u; ring
    rw [hfun, QCalculus.qDeriv_sub q _ _ (abs_pos.mp ht0)]

private lemma compQOp_sub_on_U {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (blocks : List ℕ)
    (f g₁ g₂ : ℝ → ℝ) (hfg : ∀ t : ℝ, 0 < |t| → |t| < 1 → f t = g₁ t - g₂ t)
    {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    compQOp q blocks f z = compQOp q blocks g₁ z - compQOp q blocks g₂ z := by
  induction blocks generalizing f g₁ g₂ z with
  | nil => rw [compQOp_nil, compQOp_nil, compQOp_nil]; exact hfg z hz0 hz1
  | cons k rest ih =>
    have hrest : ∀ t, 0 < |t| → |t| < 1 →
        compQOp q rest f t = compQOp q rest g₁ t - compQOp q rest g₂ t :=
      fun t ht0 ht1 ↦ ih f g₁ g₂ hfg ht0 ht1
    have hqstep : ∀ t, 0 < |t| → |t| < 1 →
        QCalculus.qDeriv q (compQOp q rest f) t =
          QCalculus.qDeriv q (compQOp q rest g₁) t - QCalculus.qDeriv q (compQOp q rest g₂) t := by
      intro t ht0 ht1
      obtain ⟨hqt0, hqt1⟩ := abs_mul_q_mem_U hq0 hq1 ht0 ht1
      rw [qDeriv_congr_of_ne_zero
          (g := fun u ↦ compQOp q rest g₁ u - compQOp q rest g₂ u)
          (abs_pos.mp ht0) (hrest t ht0 ht1) (hrest (q * t) hqt0 hqt1),
        QCalculus.qDeriv_sub q _ _ (abs_pos.mp ht0)]
    rw [compQOp_cons, compQOp_cons, compQOp_cons, compQBlockOp_def, compQBlockOp_def,
      compQBlockOp_def]
    exact iterate_qDerivMulId_sub_on_U hq0 hq1 hqstep (k - 1) z hz0 hz1

private lemma compQOp_zero_fun (q : ℝ) (blocks : List ℕ) (z : ℝ) :
    compQOp q blocks (fun _ ↦ 0) z = 0 := by
  induction blocks generalizing z with
  | nil => simp [compQOp_nil]
  | cons k rest ih =>
    have h1 : QCalculus.qDeriv q (compQOp q rest (fun _ ↦ 0)) = fun _ ↦ 0 := by
      ext t; rw [show compQOp q rest (fun _ ↦ 0) = fun _ ↦ 0 from funext ih,
        QCalculus.qDeriv_const]
    have hfix : qDerivMulId q (fun _ ↦ 0) = fun _ ↦ 0 := by
      ext t; simp [qDerivMulId_apply, QCalculus.qDeriv_const]
    rw [compQOp_cons, compQBlockOp_def, h1, Function.iterate_fixed hfix]

private lemma compQOp_congr_on_U {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (blocks : List ℕ)
    {f g : ℝ → ℝ} (hfg : ∀ t : ℝ, 0 < |t| → |t| < 1 → f t = g t)
    {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    compQOp q blocks f z = compQOp q blocks g z := by
  have h := compQOp_sub_on_U hq0 hq1 blocks f g (fun _ ↦ 0)
    (fun t ht0 ht1 ↦ by rw [hfg t ht0 ht1, sub_zero]) hz0 hz1
  rwa [compQOp_zero_fun, sub_zero] at h

private noncomputable def qDerivStepRec (q : ℝ) (p₀ : ℝ[X]) (m : ℕ) : ℝ[X] :=
  Nat.rec p₀ (fun _ acc ↦ qDerivPoly q (Polynomial.X * acc)) m

private lemma qDerivStepRec_zero (q : ℝ) (p₀ : ℝ[X]) : qDerivStepRec q p₀ 0 = p₀ := rfl

private lemma qDerivStepRec_succ (q : ℝ) (p₀ : ℝ[X]) (m : ℕ) :
    qDerivStepRec q p₀ (m + 1) = qDerivPoly q (Polynomial.X * qDerivStepRec q p₀ m) := rfl

private lemma qDerivStepRec_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (Pr : ℝ[X]) (f : ℝ → ℝ)
    (hPr : ∀ t : ℝ, 0 < |t| → |t| < 1 → f t = Pr.eval t) (i : ℕ) :
    ∀ u : ℝ, 0 < |u| → |u| < 1 →
      (qDerivMulId q)^[i] (QCalculus.qDeriv q f) u =
        (qDerivStepRec q (qDerivPoly q Pr) i).eval u := by
  induction i with
  | zero =>
    intro u hu0 hu1
    obtain ⟨hqu0, hqu1⟩ := abs_mul_q_mem_U hq0 hq1 hu0 hu1
    rw [Function.iterate_zero_apply, qDerivStepRec_zero,
      qDeriv_congr_of_ne_zero (g := fun t ↦ Pr.eval t) (abs_pos.mp hu0)
        (hPr u hu0 hu1) (hPr (q * u) hqu0 hqu1)]
    exact qDerivPoly_eval hq1.ne Pr (abs_pos.mp hu0)
  | succ i ihi =>
    intro u hu0 hu1
    obtain ⟨hqu0, hqu1⟩ := abs_mul_q_mem_U hq0 hq1 hu0 hu1
    rw [Function.iterate_succ_apply', qDerivStepRec_succ,
      qDerivMulId_congr_of_ne_zero
        (g := fun t ↦ (qDerivStepRec q (qDerivPoly q Pr) i).eval t) (abs_pos.mp hu0)
        (ihi u hu0 hu1) (ihi (q * u) hqu0 hqu1),
      qDerivMulId_apply]
    have hfun : (fun v ↦ v * (qDerivStepRec q (qDerivPoly q Pr) i).eval v) =
        fun v ↦ (Polynomial.X * qDerivStepRec q (qDerivPoly q Pr) i).eval v := by
      ext v; simp
    rw [hfun]
    exact qDerivPoly_eval hq1.ne _ (abs_pos.mp hu0)

private lemma qDerivStepRec_coeff_eq_zero {q : ℝ} {Pr : ℝ[X]} {d : ℕ}
    (hPr : ∀ i, d + 1 ≤ i → Pr.coeff i = 0) (n : ℕ) :
    ∀ i, d ≤ i → (qDerivStepRec q (qDerivPoly q Pr) n).coeff i = 0 := by
  induction n with
  | zero => rw [qDerivStepRec_zero]; exact qDerivPoly_coeff_eq_zero_of_le hPr
  | succ n ihn => rw [qDerivStepRec_succ]; exact qDerivPoly_X_mul_coeff_eq_zero_of_le ihn

private lemma compQOp_poly_exists {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (blocks : List ℕ)
    (hb : ∀ k ∈ blocks, 0 < k) :
    ∀ p : ℝ[X], ∃ P' : ℝ[X],
      (∀ t : ℝ, 0 < |t| → |t| < 1 → compQOp q blocks (fun u ↦ p.eval u) t = P'.eval t) ∧
      (∀ d : ℕ, (∀ i, d + blocks.length ≤ i → p.coeff i = 0) → ∀ i, d ≤ i → P'.coeff i = 0) := by
  induction blocks with
  | nil =>
    intro p
    refine ⟨p, fun _ _ _ ↦ by rw [compQOp_nil], fun d hd i hi ↦ hd i hi⟩
  | cons k rest ih =>
    intro p
    have hk : 0 < k := hb k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 0 < b := fun b hb' ↦ hb b (List.mem_cons_of_mem k hb')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨Pr, hPr_eval, hPr_deg⟩ := ih hrest p
    refine ⟨qDerivStepRec q (qDerivPoly q Pr) m, ?_, ?_⟩
    · intro t ht0 ht1
      rw [compQOp_cons, compQBlockOp_def, Nat.succ_sub_one]
      exact qDerivStepRec_eval hq0 hq1 Pr _ hPr_eval m t ht0 ht1
    · intro d hd
      have hPr_d1 : ∀ i, d + 1 ≤ i → Pr.coeff i = 0 :=
        hPr_deg (d + 1) fun i hi ↦ hd i (by rw [List.length_cons]; omega)
      exact qDerivStepRec_coeff_eq_zero hPr_d1 m

private lemma compQOp_poly_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (blocks : List ℕ)
    (hb : ∀ k ∈ blocks, 0 < k) (p : ℝ[X]) (hp : ∀ i, blocks.length ≤ i → p.coeff i = 0)
    {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    compQOp q blocks (fun t ↦ p.eval t) z = 0 := by
  obtain ⟨P', hP'_eval, hP'_deg⟩ := compQOp_poly_exists hq0 hq1 blocks hb p
  have hP0 : P' = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ by
    rw [hP'_deg 0 (fun j hj ↦ hp j (by simpa using hj)) i (Nat.zero_le i), Polynomial.coeff_zero])
  rw [hP'_eval z hz0 hz1, hP0, Polynomial.eval_zero]

private noncomputable def powSeries (c : ℕ → ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, c n * t ^ (n + s)

private lemma summable_powSeries {c : ℕ → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) (s : ℕ)
    {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ c n * t ^ (n + s)) := by
  have hfn : (fun n : ℕ ↦ c n * t ^ (n + s)) = fun n : ℕ ↦ t ^ n * (t ^ s * c n) := by
    ext n; rw [pow_add]; ring
  rw [hfn]
  refine summable_pow_mul_bounded ht (C := |t| ^ s * C) fun n ↦ ?_
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hc n) (pow_nonneg (abs_nonneg t) s)

private lemma qDeriv_powSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ n, |c n| ≤ C) (s : ℕ) {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    QCalculus.qDeriv q (powSeries c (s + 1)) z =
      powSeries (fun n ↦ c n * QAnalogue.qInt q (n + s + 1)) s z := by
  obtain ⟨_, hqz1⟩ := abs_mul_q_mem_U hq0 hq1 hz0 hz1
  have hs1 := summable_powSeries hc (s + 1) hz1
  have hs2 := summable_powSeries hc (s + 1) hqz1
  rw [QCalculus.qDeriv_of_ne_zero (abs_pos.mp hz0), powSeries, powSeries, ← hs1.tsum_sub hs2,
    div_eq_mul_inv, ← tsum_mul_right, powSeries]
  refine tsum_congr fun n ↦ ?_
  have hpow := QCalculus.qDeriv_pow hq1.ne (n + s + 1) z
  rw [QCalculus.qDeriv_of_ne_zero (abs_pos.mp hz0), Nat.succ_sub_one, div_eq_mul_inv] at hpow
  calc
    (c n * z ^ (n + (s + 1)) - c n * (q * z) ^ (n + (s + 1))) * ((1 - q) * z)⁻¹
      = c n * ((z ^ (n + s + 1) - (q * z) ^ (n + s + 1)) * ((1 - q) * z)⁻¹) := by ring
    _ = c n * (QAnalogue.qInt q (n + s + 1) * z ^ (n + s)) := by rw [hpow]
    _ = c n * QAnalogue.qInt q (n + s + 1) * z ^ (n + s) := by ring

private lemma qDerivMulId_powSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ n, |c n| ≤ C) (s : ℕ) {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    qDerivMulId q (powSeries c s) z =
      powSeries (fun n ↦ c n * QAnalogue.qInt q (n + s + 1)) s z := by
  have hmul : ∀ t : ℝ, |t| < 1 → t * powSeries c s t = powSeries c (s + 1) t := by
    intro t _
    rw [powSeries, powSeries, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [← add_assoc, pow_succ]; ring
  obtain ⟨_, hqz1⟩ := abs_mul_q_mem_U hq0 hq1 hz0 hz1
  rw [qDerivMulId_apply, qDeriv_congr_of_ne_zero (abs_pos.mp hz0) (hmul z hz1) (hmul (q * z) hqz1)]
  exact qDeriv_powSeries hq0 hq1 hc s hz0 hz1

private lemma compQBlockOp_powSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ n, |c n| ≤ C) (k s : ℕ) (hk : 0 < k)
    {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    compQBlockOp q k (powSeries c (s + 1)) z =
      powSeries (fun n ↦ c n * QAnalogue.qInt q (n + s + 1) ^ k) s z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [compQBlockOp_def, Nat.succ_sub_one]
  have hiter : ∀ i : ℕ, ∀ t : ℝ, 0 < |t| → |t| < 1 →
      (qDerivMulId q)^[i] (QCalculus.qDeriv q (powSeries c (s + 1))) t =
        powSeries (fun n ↦ c n * QAnalogue.qInt q (n + s + 1) ^ (i + 1)) s t := by
    intro i
    induction i with
    | zero =>
      intro t ht0 ht1
      simpa [pow_one] using qDeriv_powSeries hq0 hq1 hc s ht0 ht1
    | succ i ihi =>
      intro t ht0 ht1
      obtain ⟨hqt0, hqt1⟩ := abs_mul_q_mem_U hq0 hq1 ht0 ht1
      have hci : ∀ n, |c n * QAnalogue.qInt q (n + s + 1) ^ (i + 1)| ≤
          C * (1 - q)⁻¹ ^ (i + 1) := by
        intro n
        rw [abs_mul, abs_pow, abs_of_nonneg (qInt_nonneg hq0.le _)]
        exact mul_le_mul (hc n) (pow_le_pow_left₀ (qInt_nonneg hq0.le _)
          (qInt_le_inv_one_sub hq0.le hq1 _) _) (pow_nonneg (qInt_nonneg hq0.le _) _) hC
      rw [Function.iterate_succ_apply',
        qDerivMulId_congr_of_ne_zero (abs_pos.mp ht0) (ihi t ht0 ht1) (ihi (q * t) hqt0 hqt1),
        qDerivMulId_powSeries hq0 hq1 hci s ht0 ht1]
      refine congrArg (fun f ↦ powSeries f s t) (funext fun n ↦ ?_)
      rw [pow_succ']; ring
  exact hiter m z hz0 hz1

private lemma prod_fin_cons (k : ℕ) (rest : List ℕ) (f : ℕ → ℕ → ℝ) :
    ∏ j : Fin (k :: rest).length, f (j : ℕ) (k :: rest)[j] =
      f 0 k * ∏ j : Fin rest.length, f ((j : ℕ) + 1) rest[j] := by
  let e : Fin (rest.length + 1) ≃ Fin (k :: rest).length := finCongr List.length_cons.symm
  have heq := Fintype.prod_equiv e
    (fun j : Fin (rest.length + 1) ↦ f (e j : ℕ) (k :: rest)[e j])
    (fun j : Fin (k :: rest).length ↦ f (j : ℕ) (k :: rest)[j]) (fun _ ↦ rfl)
  rw [← heq, Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
  · simp [e]
  · simp [e]

private lemma compQOp_powSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (blocks : List ℕ)
    (hb : ∀ k ∈ blocks, 0 < k) :
    ∀ {c : ℕ → ℝ} {C : ℝ}, 0 ≤ C → (∀ n, |c n| ≤ C) → ∀ s : ℕ,
      ∀ {z : ℝ}, 0 < |z| → |z| < 1 →
        compQOp q blocks (powSeries c (s + blocks.length)) z =
          powSeries (fun n ↦ c n * ∏ j : Fin blocks.length,
            QAnalogue.qInt q (n + s + j + 1) ^ blocks[j]) s z := by
  induction blocks with
  | nil => intro c C _ _ s z _ _; simp [compQOp_nil]
  | cons k rest ih =>
    intro c C hC hc s z hz0 hz1
    have hk : 0 < k := hb k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 0 < b := fun b hb' ↦ hb b (List.mem_cons_of_mem k hb')
    have hcongr : ∀ t, 0 < |t| → |t| < 1 →
        compQOp q rest (powSeries c (s + (k :: rest).length)) t =
          powSeries (fun n ↦ c n * ∏ j : Fin rest.length,
            QAnalogue.qInt q (n + (s + 1) + j + 1) ^ rest[j]) (s + 1) t := by
      intro t ht0 ht1
      rw [show s + (k :: rest).length = (s + 1) + rest.length by rw [List.length_cons]; omega]
      exact ih hrest hC hc (s + 1) ht0 ht1
    have hprod_bdd : ∀ n, |c n * ∏ j : Fin rest.length,
        QAnalogue.qInt q (n + (s + 1) + j + 1) ^ rest[j]| ≤
        C * ∏ j : Fin rest.length, (1 - q)⁻¹ ^ rest[j] := by
      intro n
      have hpn : 0 ≤ ∏ j : Fin rest.length,
          QAnalogue.qInt q (n + (s + 1) + j + 1) ^ rest[j] :=
        Finset.prod_nonneg fun j _ ↦ pow_nonneg (qInt_nonneg hq0.le _) _
      rw [abs_mul, abs_of_nonneg hpn]
      exact mul_le_mul (hc n) (Finset.prod_le_prod₀
        (fun j _ ↦ pow_nonneg (qInt_nonneg hq0.le _) _) fun j _ ↦
        pow_le_pow_left₀ (qInt_nonneg hq0.le _) (qInt_le_inv_one_sub hq0.le hq1 _) _)
        hpn hC
    have hC' : 0 ≤ C * ∏ j : Fin rest.length, (1 - q)⁻¹ ^ rest[j] := by
      refine mul_nonneg hC (Finset.prod_nonneg fun j _ ↦ ?_)
      exact pow_nonneg (inv_nonneg.mpr (sub_pos.mpr hq1).le) _
    rw [compQOp_cons]
    have hblock : compQBlockOp q k (compQOp q rest (powSeries c (s + (k :: rest).length))) z =
        compQBlockOp q k (powSeries (fun n ↦ c n * ∏ j : Fin rest.length,
          QAnalogue.qInt q (n + (s + 1) + j + 1) ^ rest[j]) (s + 1)) z := by
      simpa [compQOp_cons, compQOp_nil] using compQOp_congr_on_U hq0 hq1 [k] hcongr hz0 hz1
    rw [hblock, compQBlockOp_powSeries hq0 hq1 hC' hprod_bdd k s hk hz0 hz1]
    refine congrArg (fun f ↦ powSeries f s z) (funext fun n ↦ ?_)
    have hprod_eq : (∏ j : Fin rest.length, QAnalogue.qInt q (n + (s + 1) + j + 1) ^ rest[j]) *
          QAnalogue.qInt q (n + s + 1) ^ k =
        ∏ j : Fin (k :: rest).length, QAnalogue.qInt q (n + s + j + 1) ^ (k :: rest)[j] := by
      rw [prod_fin_cons k rest (fun j b ↦ QAnalogue.qInt q (n + s + j + 1) ^ b), add_zero,
        mul_comm (QAnalogue.qInt q (n + s + 1) ^ k)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show n + s + ((j : ℕ) + 1) + 1 = n + (s + 1) + (j : ℕ) + 1 by omega]
    rw [mul_assoc, hprod_eq]

private lemma geom_sum_mul_one_sub (t : ℝ) (m : ℕ) :
    (1 - t) * ∑ i ∈ Finset.range m, t ^ i = 1 - t ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma wPoly_eval_eq_qPochhammer_mul_tsum_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {L : ℕ} (σ : Composition (L + 1)) {z : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1) :
    (wPoly q σ).eval z = QAnalogue.qPochhammer z q (L + 2) *
      ∑' n : ℕ, z ^ n *
        ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j] := by
  have hP : QAnalogue.qPochhammer z q (L + 2) ≠ 0 :=
    qPochhammer_ne_zero_of_abs_lt_one hq0.le hq1 hz1 (L + 2)
  rw [← wRational_eq_wPoly hq1.ne σ (abs_pos.mp hz0) hP, wRational_def]
  congr 1
  let m := σ.blocks.length
  let P_m : ℝ[X] := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  have hdiff : ∀ t : ℝ, 0 < |t| → |t| < 1 →
      (1 - t)⁻¹ - P_m.eval t = powSeries (fun _ ↦ 1) m t := by
    intro t _ ht1
    have htne1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr htne1.symm
    have hgeom_fin : (1 - t) * ∑ i ∈ Finset.range m, t ^ i = 1 - t ^ m :=
      geom_sum_mul_one_sub t m
    dsimp only [P_m]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hlhs : (1 - t)⁻¹ - ∑ i ∈ Finset.range m, t ^ i = t ^ m * (1 - t)⁻¹ := by
      refine eq_sub_iff_add_eq.mpr ?_ |>.symm
      calc
        t ^ m * (1 - t)⁻¹ + ∑ i ∈ Finset.range m, t ^ i
          = (t ^ m + (1 - t) * ∑ i ∈ Finset.range m, t ^ i) * (1 - t)⁻¹ := by field_simp
        _ = (1 - t)⁻¹ := by rw [hgeom_fin]; ring
    rw [hlhs, powSeries, ← tsum_geometric_of_abs_lt_one ht1, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [one_mul, pow_add, mul_comm (t ^ m)]
  have hsub := compQOp_sub_on_U hq0 hq1 σ.blocks (fun t ↦ (1 - t)⁻¹ - P_m.eval t)
    (fun t ↦ (1 - t)⁻¹) (fun t ↦ P_m.eval t) (fun _ _ _ ↦ rfl) hz0 hz1
  have hpoly0 : compQOp q σ.blocks (fun t ↦ P_m.eval t) z = 0 := by
    refine compQOp_poly_eq_zero hq0 hq1 σ.blocks (fun _ hk ↦ σ.blocks_pos hk) P_m (fun i hi ↦ ?_)
      hz0 hz1
    dsimp only [P_m]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ by have hjm := Finset.mem_range.mp hj; omega)]
  rw [hpoly0, sub_zero] at hsub
  rw [← hsub, compQOp_congr_on_U hq0 hq1 σ.blocks hdiff hz0 hz1]
  have hpow := compQOp_powSeries hq0 hq1 σ.blocks (fun _ hk ↦ σ.blocks_pos hk)
    (c := fun _ ↦ 1) (C := 1) zero_le_one (fun _ ↦ by norm_num) 0 hz0 hz1
  rw [zero_add] at hpow
  rw [hpow, powSeries]
  exact tsum_congr fun n ↦ by simp only [one_mul, add_zero]; rw [mul_comm]

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x := by
  have h : (fun x : ℝ ↦ p.eval x) =
      fun x ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * x ^ j :=
    funext fun x ↦ p.eval_eq_sum_range x
  rw [h]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)

private lemma tendsto_one_div_add_two :
    Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
  have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd

/-- Power series representation `\eqref{w-def}` of `(wPoly q σ).eval z` for `0 ≤ q < 1` and
`|z| < 1`. -/
theorem wPoly_eval_eq_qPochhammer_mul_tsum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {L : ℕ} (σ : Composition (L + 1)) {z : ℝ} (hz : |z| < 1) :
    (wPoly q σ).eval z = QAnalogue.qPochhammer z q (L + 2) *
      ∑' n : ℕ, z ^ n *
        ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j] := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro h; subst h; norm_num at hz)
    have hprod : ∀ n : ℕ,
        ∏ j : Fin σ.blocks.length, QAnalogue.qInt (0 : ℝ) (n + j + 1) ^ σ.blocks[j] = 1 :=
      fun _ ↦ Finset.prod_eq_one fun _ _ ↦ by rw [qInt_zero_left_of_pos (Nat.succ_pos _), one_pow]
    simp_rw [hprod, mul_one, tsum_geometric_of_abs_lt_one hz, wPoly_def, wBlocksPoly_zero_left,
      Polynomial.eval_one, qPochhammer_zero_right_succ, mul_inv_cancel₀ hz1]
  · by_cases hz0 : z = 0
    · subst hz0
      let a : ℕ → ℝ := fun n ↦
        ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j]
      let C : ℝ := ∏ j : Fin σ.blocks.length, (1 - q)⁻¹ ^ σ.blocks[j]
      have ha0 : ∀ n, 0 ≤ a n := fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ pow_nonneg (qInt_nonneg hq_pos.le _) _
      have ha_le : ∀ n, a n ≤ C := fun _ ↦
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (qInt_nonneg hq_pos.le _) _) fun _ _ ↦
          pow_le_pow_left₀ (qInt_nonneg hq_pos.le _) (qInt_le_inv_one_sub hq_pos.le hq1 _) _
      let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
      have hu_tend : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)) := tendsto_one_div_add_two
      have hu_pos : ∀ k, 0 < u k := fun k ↦ by positivity
      have hu_le : ∀ k, u k ≤ 1 / 2 := fun k ↦ by
        dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hu_lt : ∀ k, |u k| < 1 := fun k ↦ by
        rw [abs_of_pos (hu_pos k)]; exact (hu_le k).trans_lt (by norm_num)
      have htsum_tend : Filter.Tendsto (fun k ↦ ∑' n : ℕ, u k ^ n * a n)
          Filter.atTop (nhds (a 0)) := by
        have hlim0 : Filter.Tendsto (fun k ↦ u k * (2 * C)) Filter.atTop (nhds (0 : ℝ)) := by
          simpa only [zero_mul] using hu_tend.mul_const (2 * C)
        refine tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0)
        have hs := summable_pow_mul_prod_qInt hq_pos.le hq1 σ (hu_lt k)
        have hshift : ∑' n : ℕ, u k ^ n * a n = a 0 + u k * ∑' n : ℕ, u k ^ n * a (n + 1) := by
          rw [hs.tsum_eq_zero_add, pow_zero, one_mul, ← tsum_mul_left]
          exact congrArg (a 0 + ·) (tsum_congr fun n ↦ by dsimp only [a]; rw [pow_succ']; ring)
        rw [hshift, add_sub_cancel_left, norm_mul, Real.norm_eq_abs, abs_of_pos (hu_pos k)]
        refine mul_le_mul_of_nonneg_left ?_ (hu_pos k).le
        have hs_next : Summable (fun n : ℕ ↦ u k ^ n * a (n + 1)) :=
          summable_pow_mul_bounded (hu_lt k) fun n ↦ by
            rw [abs_of_nonneg (ha0 _)]; exact ha_le _
        have hs_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * C) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
        calc
          ‖∑' n : ℕ, u k ^ n * a (n + 1)‖
            ≤ ∑' n : ℕ, ‖u k ^ n * a (n + 1)‖ := norm_tsum_le_tsum_norm hs_next.norm
          _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * C :=
              hs_next.norm.tsum_le_tsum (fun n ↦ by
                rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos (hu_pos k), abs_of_nonneg (ha0 _)]
                exact mul_le_mul (pow_le_pow_left₀ (hu_pos k).le (hu_le k) n) (ha_le _)
                  (ha0 _) (by positivity)) hs_half
          _ = 2 * C := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hpoch_tend : Filter.Tendsto (fun k : ℕ ↦ QAnalogue.qPochhammer (u k) q (L + 2))
          Filter.atTop (nhds 1) := by
        simp_rw [QAnalogue.qPochhammer_def]
        have hp : Filter.Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range (L + 2), (1 - u k * q ^ j))
            Filter.atTop (nhds (∏ _j ∈ Finset.range (L + 2), (1 : ℝ))) := by
          refine tendsto_finsetProd _ fun j _ ↦ ?_
          simpa only [zero_mul, sub_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (hu_tend.mul_const (q ^ j))
        rwa [Finset.prod_const_one] at hp
      have hlhs_tend := ((continuous_poly_eval (wPoly q σ)).tendsto 0).comp hu_tend
      have heq_seq : ∀ k : ℕ, (wPoly q σ).eval (u k) =
          QAnalogue.qPochhammer (u k) q (L + 2) * ∑' n : ℕ, u k ^ n * a n := fun k ↦
        wPoly_eval_eq_qPochhammer_mul_tsum_of_pos hq_pos hq1 σ
          (by rw [abs_of_pos (hu_pos k)]; exact hu_pos k) (hu_lt k)
      have hlim := tendsto_nhds_unique (hlhs_tend.congr heq_seq) (hpoch_tend.mul htsum_tend)
      rw [qPochhammer_zero_left, one_mul]
      have hsum0 : ∑' n : ℕ, (0 : ℝ) ^ n * a n = a 0 :=
        (tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]).trans (by simp)
      rw [hsum0]
      exact hlim.trans (one_mul _)
    · exact wPoly_eval_eq_qPochhammer_mul_tsum_of_pos hq_pos hq1 σ (abs_pos.mpr hz0) hz

/-- Explicit evaluation of `wPoly q σ` at `z = 0` for `0 ≤ q < 1`. -/
theorem wPoly_eval_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ} (σ : Composition (L + 1)) :
    (wPoly q σ).eval 0 = ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (j + 1) ^ σ.blocks[j] := by
  rw [wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 σ (z := 0) (by norm_num),
    qPochhammer_zero_left, one_mul, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp

/-- Strict positivity `0 < (wPoly q σ).eval z` for `0 ≤ q < 1` and `z ≥ 0`. -/
theorem wPoly_pos_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (σ : Composition (L + 1)) {z : ℝ} (hz : 0 ≤ z) :
    0 < (wPoly q σ).eval z := by
  have h0 : 0 < (wPoly q σ).eval 0 := by
    rw [wPoly_eval_zero hq0 hq1 σ]
    exact Finset.prod_pos fun j _ ↦ pow_pos (QCalculus.qInt_pos hq0 (Nat.succ_pos _)) _
  have h0_le : (wPoly q σ).eval 0 ≤ (wPoly q σ).eval z := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, (wPoly q σ).eval_eq_sum_range z]
    have hmem : 0 ∈ Finset.range ((wPoly q σ).natDegree + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    simpa using Finset.single_le_sum (f := fun j ↦ (wPoly q σ).coeff j * z ^ j)
      (fun j _ ↦ mul_nonneg (wPoly_coeff_nonneg hq0 σ j) (pow_nonneg hz j)) hmem
  exact lt_of_lt_of_le h0 h0_le

/-- Degeneration `wPoly 0 σ = 1` at `q = 0`. -/
theorem wPoly_q_zero {L : ℕ} (σ : Composition (L + 1)) : wPoly 0 σ = 1 := by
  rw [wPoly_def, wBlocksPoly_zero_left]

private lemma wBlocksPoly_replicate_one (q : ℝ) (m : ℕ) :
    wBlocksPoly q (List.replicate m 1) = Polynomial.C (QAnalogue.qFactorial q m) := by
  induction m with
  | zero => simp [wBlocksPoly_nil, QAnalogue.qFactorial_zero]
  | succ m ih =>
    rw [List.replicate_succ, wBlocksPoly_cons]
    simp [List.sum_replicate, ih, qStepD_C, QAnalogue.qFactorial_succ]

/-- Evaluation of `wPoly` at the all-ones composition `(1, 1, ..., 1)`. -/
theorem wPoly_ones (q : ℝ) {L : ℕ} (σ : Composition (L + 1))
    (hσ : σ.blocks = List.replicate (L + 1) 1) (z : ℝ) :
    (wPoly q σ).eval z = QAnalogue.qFactorial q (L + 1) := by
  rw [wPoly_def, hσ, wBlocksPoly_replicate_one, Polynomial.eval_C]

private lemma prod_fin_blocks_congr {b₁ b₂ : List ℕ} (h : b₁ = b₂) (f : ℕ → ℕ → ℝ) :
    ∏ j : Fin b₁.length, f (j : ℕ) b₁[j] = ∏ j : Fin b₂.length, f (j : ℕ) b₂[j] := by
  subst h; rfl

private lemma prod_fin_single (f : ℕ → ℝ) (k : ℕ) :
    ∏ j : Fin ([k]).length, f j ^ [k][j] = f 0 ^ k := by
  simp

private lemma prod_fin_replicate_one (f : ℕ → ℝ) (m : ℕ) :
    ∏ j : Fin (List.replicate m 1).length, f j ^ (List.replicate m 1)[j] =
      ∏ j ∈ Finset.range m, f j := by
  let e : Fin (List.replicate m 1).length ≃ Fin m := finCongr List.length_replicate
  have h := Fintype.prod_equiv e
    (fun j : Fin (List.replicate m 1).length ↦ f j ^ (List.replicate m 1)[j])
    (fun j : Fin m ↦ f j) fun j ↦ by simp [e]
  rw [h]
  exact Fin.prod_univ_eq_prod_range f m

private lemma sum_fin_getElem (l : List ℕ) : ∑ j : Fin l.length, l[j] = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    let e : Fin (a :: l).length ≃ Fin (l.length + 1) := finCongr List.length_cons
    have h := Fintype.sum_equiv e (fun j : Fin (a :: l).length ↦ (a :: l)[j])
      (fun j : Fin (l.length + 1) ↦ (a :: l)[j.1]'(by simpa [List.length_cons] using j.isLt))
      (fun _ ↦ rfl)
    rw [h, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.sum_cons]
    exact congrArg (a + ·) ih

/-- Lower extremal bound `w_{(L+1)}(z) ≤ w_\sigma(z)` for `0 ≤ q < 1` and `0 ≤ z < 1`. -/
theorem wPoly_single_le_wPoly {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (σ : Composition (L + 1)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (wPoly q (Composition.single (L + 1) (Nat.succ_pos L))).eval z ≤ (wPoly q σ).eval z := by
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 _ hz_abs,
    wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 σ hz_abs]
  refine mul_le_mul_of_nonneg_left ?_ (qPochhammer_pos hz1 hq0 hq1.le (L + 2)).le
  refine (summable_pow_mul_prod_qInt hq0 hq1 _ hz_abs).tsum_le_tsum (fun n ↦ ?_)
    (summable_pow_mul_prod_qInt hq0 hq1 σ hz_abs)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 n)
  have hsingle : ∏ j : Fin (Composition.single (L + 1) (Nat.succ_pos L)).blocks.length,
      QAnalogue.qInt q (n + j + 1) ^
        (Composition.single (L + 1) (Nat.succ_pos L)).blocks[j] =
      QAnalogue.qInt q (n + 1) ^ (L + 1) := by
    rw [prod_fin_blocks_congr (Composition.single_blocks (Nat.succ_pos L))
        (fun j b ↦ QAnalogue.qInt q (n + j + 1) ^ b),
      prod_fin_single (fun j ↦ QAnalogue.qInt q (n + j + 1)) (L + 1), add_zero]
  have hpow_sum : QAnalogue.qInt q (n + 1) ^ (L + 1) =
      ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + 1) ^ σ.blocks[j] := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_getElem, σ.blocks_sum]
  rw [hsingle, hpow_sum]
  exact Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (qInt_nonneg hq0 _) _) fun j _ ↦
    pow_le_pow_left₀ (qInt_nonneg hq0 _) (qInt_mono hq0 (by omega)) _

/-- Upper extremal bound `w_\sigma(z) ≤ w_{(1, ..., 1)}(z) = [L+1]_q!` for `0 ≤ q < 1` and
`0 ≤ z < 1`. -/
theorem wPoly_le_wPoly_ones {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (σ : Composition (L + 1)) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (wPoly q σ).eval z ≤ (wPoly q (Composition.ones (L + 1))).eval z := by
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  rw [wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 σ hz_abs,
    wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 (Composition.ones (L + 1)) hz_abs]
  refine mul_le_mul_of_nonneg_left ?_ (qPochhammer_pos hz1 hq0 hq1.le (L + 2)).le
  refine (summable_pow_mul_prod_qInt hq0 hq1 σ hz_abs).tsum_le_tsum (fun n ↦ ?_)
    (summable_pow_mul_prod_qInt hq0 hq1 (Composition.ones (L + 1)) hz_abs)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 n)
  have hones : ∏ j : Fin (Composition.ones (L + 1)).blocks.length,
      QAnalogue.qInt q (n + j + 1) ^ (Composition.ones (L + 1)).blocks[j] =
      ∏ i : Fin (L + 1), QAnalogue.qInt q (n + i + 1) := by
    rw [prod_fin_blocks_congr (Composition.ones_blocks (L + 1))
        (fun j b ↦ QAnalogue.qInt q (n + j + 1) ^ b),
      prod_fin_replicate_one (fun j ↦ QAnalogue.qInt q (n + j + 1)) (L + 1),
      ← Fin.prod_univ_eq_prod_range (fun i ↦ QAnalogue.qInt q (n + i + 1)) (L + 1)]
  rw [hones, ← σ.prod_prod_apply_embedding (fun i : Fin (L + 1) ↦ QAnalogue.qInt q (n + i + 1))]
  have hlen : (Finset.univ : Finset (Fin σ.length)).prod
      (fun j ↦ QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j]) =
      ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j] := rfl
  rw [← hlen]
  refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (qInt_nonneg hq0 _) _) fun j _ ↦ ?_
  have hpow : QAnalogue.qInt q (n + j + 1) ^ σ.blocks[j] =
      ∏ _k : Fin (σ.blocksFun j), QAnalogue.qInt q (n + j + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [hpow]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ qInt_nonneg hq0 _) fun k _ ↦ qInt_mono hq0 ?_
  have htake_pos : ∀ i ∈ σ.blocks.take j, 1 ≤ i := fun i hi ↦
    σ.one_le_blocks (List.mem_of_mem_take hi)
  have hle_take : (j : ℕ) ≤ σ.sizeUpTo j := by
    have hlen_take : (σ.blocks.take j).length = j := by
      rw [List.length_take, min_eq_left (Nat.le_of_lt j.isLt)]
    simpa [Composition.sizeUpTo, hlen_take] using List.length_le_sum_of_one_le _ htake_pos
  have hle_emb : (j : ℕ) ≤ (σ.embedding j k : ℕ) := by rw [Composition.coe_embedding]; omega
  omega

private lemma qPochhammer_le_one_sub_mul {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) (L : ℕ) :
    QAnalogue.qPochhammer z q (L + 2) ≤ (1 - z) * (1 - q * z) := by
  rw [show L + 2 = 2 + L by omega, QAnalogue.qPochhammer_add]
  have h2 : QAnalogue.qPochhammer z q 2 = (1 - z) * (1 - q * z) := by
    rw [QAnalogue.qPochhammer_succ_right, QAnalogue.qPochhammer_one, pow_one, mul_comm z q]
  have hzq2 : z * q ^ 2 ≤ 1 :=
    (mul_le_of_le_one_right hz0 (pow_le_one₀ hq0 hq1.le)).trans hz1.le
  have htail_le : QAnalogue.qPochhammer (z * q ^ 2) q L ≤ 1 := by
    rw [QAnalogue.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr ?_) fun k _ ↦ sub_le_self _ ?_
    · exact (mul_le_of_le_one_right (mul_nonneg hz0 (pow_nonneg hq0 2))
        (pow_le_one₀ hq0 hq1.le)).trans hzq2
    · exact mul_nonneg (mul_nonneg hz0 (pow_nonneg hq0 2)) (pow_nonneg hq0 k)
  rw [h2]
  exact mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr hz1.le)
      (sub_nonneg.mpr ((mul_le_of_le_one_left hz0 hq1.le).trans hz1.le))) htail_le

private lemma prod_range_sub_prod_range_le {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {a b : ℕ → ℝ} (hb0 : ∀ j < m, 0 ≤ b j) (hba : ∀ j < m, b j ≤ a j)
    (haM : ∀ j < m, a j ≤ M) :
    ∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j ≤
      M ^ (m - 1) * ∑ j ∈ Finset.range m, (a j - b j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih (fun j hj ↦ hb0 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hba j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ haM j (Nat.lt_succ_of_lt hj))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hm0 : 0 ≤ a m := (hb0 m (Nat.lt_succ_self m)).trans (hba m (Nat.lt_succ_self m))
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range m, (a j - b j) := Finset.sum_nonneg fun j hj ↦
      sub_nonneg.mpr (hba j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hprod_b : ∏ j ∈ Finset.range m, b j ≤ M ^ m := by
      refine (Finset.prod_le_prod₀ (fun j hj ↦ hb0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
        fun j hj ↦ (hba j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).trans
          (haM j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).trans_eq ?_
      rw [Finset.prod_const, Finset.card_range]
    rcases m with _ | m
    · simp
    · calc
        (∏ j ∈ Finset.range (m + 1), a j) * a (m + 1) -
            (∏ j ∈ Finset.range (m + 1), b j) * b (m + 1)
          = (∏ j ∈ Finset.range (m + 1), a j - ∏ j ∈ Finset.range (m + 1), b j) * a (m + 1) +
              (∏ j ∈ Finset.range (m + 1), b j) * (a (m + 1) - b (m + 1)) := by ring
        _ ≤ (M ^ m * ∑ j ∈ Finset.range (m + 1), (a j - b j)) * M +
              M ^ (m + 1) * (a (m + 1) - b (m + 1)) :=
            add_le_add (mul_le_mul hih (haM (m + 1) (Nat.lt_succ_self _)) hm0
              (mul_nonneg (pow_nonneg hM m) hsum0))
              (mul_le_mul_of_nonneg_right hprod_b
                (sub_nonneg.mpr (hba (m + 1) (Nat.lt_succ_self _))))
        _ = M ^ (m + 1) *
              ((∑ j ∈ Finset.range (m + 1), (a j - b j)) + (a (m + 1) - b (m + 1))) := by
            rw [pow_succ]; ring

/-- Quantitative rate `[L+1]_q! - w_{(L+1)}(z) ≤ L q / (1 - q)^{L+1} * (1 - z)` for `0 ≤ q < 1`
and `0 ≤ z < 1`. -/
theorem wPoly_ones_sub_single_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    QAnalogue.qFactorial q (L + 1) -
        (wPoly q (Composition.single (L + 1) (Nat.succ_pos L))).eval z ≤
      (L : ℝ) * q / (1 - q) ^ (L + 1) * (1 - z) := by
  have hz_abs : |z| < 1 := abs_lt.mpr ⟨by linarith, hz1⟩
  have hones := wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 (Composition.ones (L + 1)) hz_abs
  rw [wPoly_ones q (Composition.ones (L + 1)) (Composition.ones_blocks (L + 1)) z] at hones
  have hsing := wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1
    (Composition.single (L + 1) (Nat.succ_pos L)) hz_abs
  have hs1 := summable_pow_mul_prod_qInt hq0 hq1 (Composition.ones (L + 1)) hz_abs
  have hs2 :=
    summable_pow_mul_prod_qInt hq0 hq1 (Composition.single (L + 1) (Nat.succ_pos L)) hz_abs
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hM : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr h1q.le
  have hterm_le : ∀ n : ℕ,
      z ^ n * ∏ j : Fin (Composition.ones (L + 1)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^ (Composition.ones (L + 1)).blocks[j] -
      z ^ n * ∏ j : Fin (Composition.single (L + 1) (Nat.succ_pos L)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^
          (Composition.single (L + 1) (Nat.succ_pos L)).blocks[j] ≤
      z ^ n * ((L : ℝ) * q ^ (n + 1) / (1 - q) ^ (L + 1)) := by
    intro n
    have hprod1 : ∏ j : Fin (Composition.ones (L + 1)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^ (Composition.ones (L + 1)).blocks[j] =
        ∏ j ∈ Finset.range (L + 1), QAnalogue.qInt q (n + j + 1) := by
      rw [prod_fin_blocks_congr (Composition.ones_blocks (L + 1))
          (fun j b ↦ QAnalogue.qInt q (n + j + 1) ^ b),
        prod_fin_replicate_one (fun j ↦ QAnalogue.qInt q (n + j + 1)) (L + 1)]
    have hprod2 : ∏ j : Fin (Composition.single (L + 1) (Nat.succ_pos L)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^ (Composition.single (L + 1) (Nat.succ_pos L)).blocks[j] =
        ∏ _j ∈ Finset.range (L + 1), QAnalogue.qInt q (n + 1) := by
      rw [prod_fin_blocks_congr (Composition.single_blocks (Nat.succ_pos L))
          (fun j b ↦ QAnalogue.qInt q (n + j + 1) ^ b),
        prod_fin_single (fun j ↦ QAnalogue.qInt q (n + j + 1)) (L + 1), add_zero,
        Finset.prod_const, Finset.card_range]
    rw [hprod1, hprod2, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz0 n)
    have hbound := prod_range_sub_prod_range_le hM
      (a := fun j ↦ QAnalogue.qInt q (n + j + 1)) (b := fun _ ↦ QAnalogue.qInt q (n + 1))
      (m := L + 1) (fun _ _ ↦ qInt_nonneg hq0 _) (fun j _ ↦ qInt_mono hq0 (by omega))
      (fun j _ ↦ qInt_le_inv_one_sub hq0 hq1 _)
    have hsum_le : ∑ j ∈ Finset.range (L + 1),
        (QAnalogue.qInt q (n + j + 1) - QAnalogue.qInt q (n + 1)) ≤
        (L : ℝ) * (q ^ (n + 1) * (1 - q)⁻¹) := by
      rw [Finset.sum_range_succ', add_zero, sub_self, add_zero]
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [show n + (j + 1) + 1 = (n + 1) + (j + 1) by omega, QAnalogue.qInt_add,
        add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (qInt_le_inv_one_sub hq0 hq1 _) (pow_nonneg hq0 _)
    refine hbound.trans ?_
    rw [Nat.add_sub_cancel]
    calc
      (1 - q)⁻¹ ^ L * ∑ j ∈ Finset.range (L + 1),
          (QAnalogue.qInt q (n + j + 1) - QAnalogue.qInt q (n + 1))
        ≤ (1 - q)⁻¹ ^ L * ((L : ℝ) * (q ^ (n + 1) * (1 - q)⁻¹)) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hM L)
      _ = (L : ℝ) * q ^ (n + 1) / (1 - q) ^ (L + 1) := by
          rw [div_eq_mul_inv, pow_succ (1 - q) L, mul_inv, ← inv_pow]; ring
  have hqz_lt : q * z < 1 := (mul_le_of_le_one_left hz0 hq1.le).trans_lt hz1
  have hfn : (fun n : ℕ ↦ z ^ n * ((L : ℝ) * q ^ (n + 1) / (1 - q) ^ (L + 1))) =
      fun n : ℕ ↦ ((L : ℝ) * q / (1 - q) ^ (L + 1)) * (q * z) ^ n :=
    funext fun n ↦ by rw [pow_succ, mul_pow]; ring
  have hs_rhs : Summable (fun n : ℕ ↦ z ^ n * ((L : ℝ) * q ^ (n + 1) / (1 - q) ^ (L + 1))) := by
    rw [hfn]; exact (summable_geometric_of_lt_one (mul_nonneg hq0 hz0) hqz_lt).mul_left _
  have htsum_le : ∑' n : ℕ, z ^ n * ∏ j : Fin (Composition.ones (L + 1)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^ (Composition.ones (L + 1)).blocks[j] -
      ∑' n : ℕ, z ^ n * ∏ j : Fin (Composition.single (L + 1) (Nat.succ_pos L)).blocks.length,
        QAnalogue.qInt q (n + j + 1) ^
          (Composition.single (L + 1) (Nat.succ_pos L)).blocks[j] ≤
      ((L : ℝ) * q / (1 - q) ^ (L + 1)) * (1 - q * z)⁻¹ := by
    rw [← hs1.tsum_sub hs2]
    refine ((hs1.sub hs2).tsum_le_tsum hterm_le hs_rhs).trans_eq ?_
    rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hq0 hz0) hqz_lt]
  have h1qz : 1 - q * z ≠ 0 := (sub_pos.mpr hqz_lt).ne'
  rw [hones, hsing, ← mul_sub]
  calc
    QAnalogue.qPochhammer z q (L + 2) * _
      ≤ QAnalogue.qPochhammer z q (L + 2) *
          (((L : ℝ) * q / (1 - q) ^ (L + 1)) * (1 - q * z)⁻¹) :=
        mul_le_mul_of_nonneg_left htsum_le (qPochhammer_pos hz1 hq0 hq1.le (L + 2)).le
    _ ≤ ((1 - z) * (1 - q * z)) * (((L : ℝ) * q / (1 - q) ^ (L + 1)) * (1 - q * z)⁻¹) :=
        mul_le_mul_of_nonneg_right (qPochhammer_le_one_sub_mul hq0 hq1 hz0 hz1 L)
          (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg L) hq0) (pow_nonneg h1q.le _))
            (inv_nonneg.mpr (sub_pos.mpr hqz_lt).le))
    _ = (L : ℝ) * q / (1 - q) ^ (L + 1) * (1 - z) := by
        rw [mul_assoc (1 - z), mul_left_comm (1 - q * z), mul_inv_cancel₀ h1qz, mul_one]; ring

/-- Evaluation `(wPoly q σ).eval 1 = [L+1]_q!` for all compositions `σ` and `0 ≤ q < 1`. -/
theorem wPoly_eval_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {L : ℕ}
    (σ : Composition (L + 1)) :
    (wPoly q σ).eval 1 = QAnalogue.qFactorial q (L + 1) := by
  let z : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hz0 : ∀ k, 0 ≤ z k := fun k ↦
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hz1 : ∀ k, z k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have hz_tend : Filter.Tendsto z Filter.atTop (nhds (1 : ℝ)) := by
    simpa [z] using tendsto_const_nhds.sub tendsto_one_div_add_two
  have hl_tend := ((continuous_poly_eval (wPoly q σ)).tendsto 1).comp hz_tend
  have hC_tend : Filter.Tendsto (fun k : ℕ ↦ QAnalogue.qFactorial q (L + 1) -
      (L : ℝ) * q / (1 - q) ^ (L + 1) * (1 - z k)) Filter.atTop
      (nhds (QAnalogue.qFactorial q (L + 1))) := by
    have hsub : Filter.Tendsto (fun k : ℕ ↦ 1 - z k) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hz_tend
    simpa using tendsto_const_nhds.sub (hsub.const_mul ((L : ℝ) * q / (1 - q) ^ (L + 1)))
  have hle : (wPoly q σ).eval 1 ≤ QAnalogue.qFactorial q (L + 1) := by
    refine le_of_tendsto hl_tend (Filter.Eventually.of_forall fun k ↦ ?_)
    have h1 := wPoly_le_wPoly_ones hq0 hq1 σ (hz0 k) (hz1 k)
    rwa [wPoly_ones q (Composition.ones (L + 1)) (Composition.ones_blocks (L + 1)) (z k)] at h1
  have hge : QAnalogue.qFactorial q (L + 1) ≤ (wPoly q σ).eval 1 := by
    refine le_of_tendsto_of_tendsto' hC_tend hl_tend fun k ↦ ?_
    have hdiff := wPoly_ones_sub_single_le hq0 hq1 L (hz0 k) (hz1 k)
    have hmid := wPoly_single_le_wPoly hq0 hq1 σ (hz0 k) (hz1 k)
    dsimp only [Function.comp_def]
    linarith
  exact le_antisymm hle hge

end PowerSeriesAndBounds

/-! ### 4. Explicit `L = 1` evaluations (`main.tex:587-611`) -/

section FinOneEvaluations

private lemma rwPath_finOne_one (τ ξ : Config 1) :
    rwPath τ ξ 1 = bitInt (τ 0) - bitInt (ξ 0) := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, rwPath_succ, Fin.castSucc_zero, rwPath_zero, zero_add]

private lemma rwPathMin_finOne (τ ξ : Config 1) :
    rwPathMin (rwPath τ ξ) = min 0 (bitInt (τ 0) - bitInt (ξ 0)) := by
  rw [rwPathMin_def]
  refine le_antisymm (le_min ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (rwPath_zero τ ξ))
    ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (rwPath_finOne_one τ ξ))) ?_
  exact Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> simp [rwPath_finOne_one]

private lemma rwPathMax_finOne (τ ξ : Config 1) :
    rwPathMax (rwPath τ ξ) = max 0 (bitInt (τ 0) - bitInt (ξ 0)) := by
  rw [rwPathMax_def]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [rwPath_finOne_one]) ?_
  exact max_le ((rwPath_zero τ ξ).symm.trans_le (Finset.le_sup' _ (Finset.mem_univ 0)))
    ((rwPath_finOne_one τ ξ).symm.trans_le (Finset.le_sup' _ (Finset.mem_univ 1)))

private lemma twoLayerComposition_finOne_eq (τ ξ : Config 1) :
    (twoLayerComposition τ ξ).blocks = if τ 0 = ξ 0 then [2] else [1, 1] := by
  rw [twoLayerComposition_blocks, pathBlocks_def, rwPathMin_finOne, rwPathMax_finOne]
  have hval : ∀ y : ℤ, heightCount (rwPath τ ξ) y =
      (if (0 : ℤ) = y then 1 else 0) + (if rwPath τ ξ 1 = y then 1 else 0) := by
    intro y
    rw [heightCount_def, Finset.card_filter, Fin.sum_univ_two, rwPath_zero]
  cases hτ : τ 0 <;> cases hξ : ξ 0 <;> simp [hτ, hξ, rwPath_finOne_one, hval, List.range_succ]

private lemma wBlocksPoly_two (q : ℝ) : wBlocksPoly q [2] = 1 + Polynomial.C q * Polynomial.X := by
  rw [wBlocksPoly_cons, wBlocksPoly_nil, List.sum_nil, zero_add]
  change qStepD q 2 (Polynomial.X * qStepD q 1 1) = 1 + Polynomial.C q * Polynomial.X
  rw [← Polynomial.C_1, qStepD_C, QAnalogue.qInt_one_right, mul_one, Polynomial.C_1, mul_one,
    qStepD_def, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp [QAnalogue.qInt_one_right, add_comm]

/-- Explicit `L = 1` formula for `twoLayerWeight q a b τ ξ`. -/
theorem twoLayerWeight_finOne (q a b : ℝ) (τ ξ : Config 1) :
    twoLayerWeight q a b τ ξ =
      if τ 0 = ξ 0 then 1 + q * (a * b) else if ξ 0 then a * (1 + q) else b * (1 + q) := by
  rw [twoLayerWeight_def, wPoly_def, twoLayerComposition_finOne_eq, rwPathMin_finOne]
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  have h1 : rwPath τ ξ 1 = bitInt (τ 0) - bitInt (ξ 0) := rwPath_finOne_one τ ξ
  have hones : wBlocksPoly q [1, 1] = Polynomial.C (1 + q) := by
    rw [show ([1, 1] : List ℕ) = List.replicate 2 1 from rfl, wBlocksPoly_replicate_one q 2,
      QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, one_mul, QAnalogue.qInt_succ',
      QAnalogue.qInt_one_right, mul_one]
  cases hτ : τ 0 <;> cases hξ : ξ 0 <;>
    simp [hτ, hξ, hlast, h1, wBlocksPoly_two, hones]

/-- Explicit `L = 1` formula for `twoLayerTildeWeight q a b τ ξ` when `(a * b; q)_3 ≠ 0`. -/
theorem twoLayerTildeWeight_finOne {q a b : ℝ} (hP : QAnalogue.qPochhammer (a * b) q 3 ≠ 0)
    (τ ξ : Config 1) :
    twoLayerTildeWeight q a b τ ξ =
      (if τ 0 = false then
        a ^ (if ξ 0 then 1 else 0) + q * a * b ^ (if ξ 0 then 0 else 1)
      else
        b ^ (if ξ 0 then 0 else 1) + q * a ^ (if ξ 0 then 1 else 0) * b) /
        (1 - a * b * q ^ 2) := by
  have h2 : QAnalogue.qPochhammer (a * b) q 2 ≠ 0 := qPochhammer_ne_zero_of_succ hP
  rw [twoLayerTildeWeight_def, QAnalogue.qPochhammer_succ_right (a * b) q 2,
    div_mul_cancel_left₀ h2, twoLayerWeight_finOne, inv_mul_eq_div]
  cases hτ : τ 0 <;> cases hξ : ξ 0 <;> simp <;> ring

end FinOneEvaluations

end Papers.arxiv_2408_06535
