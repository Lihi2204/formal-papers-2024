module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.DiscreteMomentsGeneral
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Section 5.2: Affine `q`-Krawtchouk and Dual `q`-Hahn Krylov Moments

Formalizes Section 5.2 (`\label{sec:qKrdHn}`, `main.tex:962-1012`) of Ryu Sasaki, *Towards
verifications of Krylov complexity* (`arXiv:2403.06391v2`), under standard Lean axioms:

1. Exact evaluation and positivity of `\norm{\eta}^2 = \sum_{x=0}^N (q^{-x} - 1)^2` and the
   sign erratum in `\eqref{aqK2}` (`main.tex:990`, repeated at `1048` and `1091`).
2. The affine `q`-Krawtchouk system (`0 < q < 1`, `0 < p < q⁻¹`): birth-death rates, orthogonal
   polynomials, difference equation, self-duality, three-term recurrence, double-commutator
   closure, and exact Krylov moments `\eqref{aqK1}`.
3. The dual `q`-Hahn system (`0 < q < 1`, `0 < a, b < 1`, `a * b ≠ q`): birth-death rates,
   orthogonal polynomials on the `q`-quadratic lattice, difference equation, three-term
   recurrence, double-commutator closure, and exact Krylov moments `\eqref{dqH1}`.

## Main declarations

- `qInvSubOne`, `normSq_qInv_sub_one`, `normSq_qInv_sub_one_pos`, `normSq_qInv_sub_one_erratum`:
  exact norm squared of `η(x) = q⁻ˣ - 1` and universal erratum against `\eqref{aqK2}`.
- `affineQKrawtchoukB`, `affineQKrawtchoukD`, `affineQKrawtchoukP`,
  `affineQKrawtchouk_moments`, `affineQKrawtchouk_krylovMoment_even`: affine `q`-Krawtchouk
  system and `\eqref{aqK1}`.
- `dualQHahnB`, `dualQHahnD`, `dualQHahnEta`, `dualQHahnP`, `dualQHahn_moments`,
  `dualQHahn_krylovMoment_even`: dual `q`-Hahn system and `\eqref{dqH1}`.

## Source correspondence

- `main.tex` `\label{sec:qKrdHn}` (`main.tex:962-1012`), equations `\eqref{aqK1}`, `\eqref{aqK2}`,
  and `\eqref{dqH1}` (`arXiv:2403.06391v2`), plus repeated `\norm{\eta}^2` formulas at
  `main.tex:1048` and `main.tex:1091`.

## Formalization Notes

- In `\eqref{aqK2}` (`main.tex:990`, repeated at `main.tex:1048` and `main.tex:1091`), the printed
  factor `(1 - q^N (1 - 2q))` has a sign error and should be `(1 - q^N (1 + 2q))`. Established
  for all `0 < q < 1` and `1 ≤ N` by `normSq_qInv_sub_one` and `normSq_qInv_sub_one_erratum`,
  with explicit witnesses at `N = 1, q = 1 / 2` and `N = 4, q = 1 / 2`.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section QPowerHelpers

private lemma one_lt_zpow_of_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : z < 0) :
    1 < q ^ z := by
  let m : ℕ := (-z).toNat
  rw [show z = -(m : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
  exact (one_lt_inv₀ (pow_pos hq0 m)).mpr (pow_lt_one₀ hq0.le hq1 (by omega : m ≠ 0))

private lemma zpow_le_one_of_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 0 ≤ z) :
    q ^ z ≤ 1 := by
  rw [show z = (z.toNat : ℤ) by omega, zpow_natCast]; exact pow_le_one₀ hq0.le hq1.le

private lemma one_sub_mul_pow_pos {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < 1 - c * q ^ k :=
  sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le) hc0.le) (by linarith))

private lemma one_sub_mul_zpow_pos {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {z : ℤ} (hz : 0 ≤ z) : 0 < 1 - c * q ^ z :=
  sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (zpow_le_one_of_nonneg hq0 hq1 hz) hc0.le) (by linarith))

private lemma q_zpow_neg_nat (q : ℝ) (n : ℕ) : q ^ (-(n : ℤ)) = (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast]

private lemma q_zpow_neg_succ (q : ℝ) (n : ℕ) :
    q ^ (-((n + 1 : ℕ) : ℤ)) = q⁻¹ * (q ^ n)⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast, pow_succ', mul_inv]

private lemma q_zpow_sub_nat {q : ℝ} (hq : q ≠ 0) (a b : ℕ) :
    q ^ ((a : ℤ) - b) = q ^ a * (q ^ b)⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg, zpow_natCast]

private lemma q_zpow_sub_one {q : ℝ} (hq : q ≠ 0) (x : ℕ) :
    q ^ ((x : ℤ) - 1) = q ^ x * q⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg_one]

private lemma qPochhammer_zpow_neg_eq_zero {q : ℝ} (hq : q ≠ 0) {m k : ℕ} (hm : m < k) :
    QAnalogue.qPochhammer (q ^ (-(m : ℤ))) q k = 0 := by
  rw [QAnalogue.qPochhammer_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
  rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq), sub_self]

private lemma qPochhammer_pos_of_lt_one {a q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < QAnalogue.qPochhammer a q k := by
  rw [QAnalogue.qPochhammer_def]
  exact Finset.prod_pos fun j _ ↦ one_sub_mul_pow_pos ha0 ha1 hq0 hq1 j

private lemma qPochhammer_zpow_neg_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N k : ℕ} (hk : k ≤ N) : QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k ≠ 0 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro j hj
  have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  rw [← zpow_natCast, ← zpow_add₀ hq0.ne']
  exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne

private lemma qPochhammer_zpow_neg_succ_div {q : ℝ} (hq : q ≠ 0) (n k : ℕ) :
    QAnalogue.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q k * (1 - q ^ (-(n : ℤ) + (k : ℤ) - 1)) =
      (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k := by
  have h1 := QAnalogue.qPochhammer_succ_left (q ^ (-((n + 1 : ℕ) : ℤ))) q k
  have h2 := QAnalogue.qPochhammer_succ_right (q ^ (-((n + 1 : ℕ) : ℤ))) q k
  rw [show q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) by
    rw [← zpow_add_one₀ hq]; congr 1; omega] at h1
  rw [show q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ k = q ^ (-(n : ℤ) + (k : ℤ) - 1) by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega] at h2
  exact h2.symm.trans h1

private lemma qPochhammer_zpow_neg_pred {q : ℝ} (hq : q ≠ 0) {n k : ℕ} (_hn : 1 ≤ n) :
    QAnalogue.qPochhammer (q ^ (-((n - 1 : ℕ) : ℤ))) q k * (1 - q ^ (-(n : ℤ))) =
      QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * (1 - q ^ (-(n : ℤ) + (k : ℤ))) := by
  have h1 := QAnalogue.qPochhammer_succ_left (q ^ (-(n : ℤ))) q k
  have h2 := QAnalogue.qPochhammer_succ_right (q ^ (-(n : ℤ))) q k
  rw [show q ^ (-(n : ℤ)) * q = q ^ (-((n - 1 : ℕ) : ℤ)) by
    rw [← zpow_add_one₀ hq]; congr 1; omega] at h1
  rw [show q ^ (-(n : ℤ)) * q ^ k = q ^ (-(n : ℤ) + (k : ℤ)) by
    rw [← zpow_natCast, ← zpow_add₀ hq]] at h2
  rw [mul_comm, ← h1, h2]

end QPowerHelpers

section NormSqQInv

/-- The sinusoidal coordinate `η(x) = q⁻ˣ - 1` (`\eqref{5eta}`). -/
def qInvSubOne (q : ℝ) (x : ℕ) : ℝ := q ^ (-(x : ℤ)) - 1

lemma qInvSubOne_def (q : ℝ) (x : ℕ) : qInvSubOne q x = q ^ (-(x : ℤ)) - 1 := by rfl

@[simp]
lemma qInvSubOne_zero (q : ℝ) : qInvSubOne q 0 = 0 := by simp [qInvSubOne_def]

private lemma inv_pow_eq_zpow_neg (q : ℝ) (x : ℕ) : (q⁻¹) ^ x = q ^ (-(x : ℤ)) := by
  rw [_root_.zpow_neg, zpow_natCast, inv_pow]

lemma qInvSubOne_eq_inv_pow (q : ℝ) (x : ℕ) : qInvSubOne q x = (q⁻¹) ^ x - 1 := by
  rw [qInvSubOne_def, inv_pow_eq_zpow_neg]

lemma qInvSubOne_strictMono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMono (qInvSubOne q) := fun _ _ hmn ↦ by
  simp_rw [qInvSubOne_eq_inv_pow]
  exact sub_lt_sub_right (pow_lt_pow_right₀ ((one_lt_inv₀ hq0).mpr hq1) hmn) 1

/-- Exact norm squared of `η(x) = q⁻ˣ - 1` on `{0, …, N}` (corrected `\eqref{aqK2}`). -/
theorem normSq_qInv_sub_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 =
      (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) / (1 - q ^ 2) := by
  have hden : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hq_ne : q ≠ 0 := hq0.ne'
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hqN : q ^ N ≠ 0 := pow_ne_zero N hq_ne
      have hz2 : q ^ (-2 * (N : ℤ)) = (q ^ N)⁻¹ ^ 2 := by
        rw [show (-2 * (N : ℤ)) = -(N : ℤ) * 2 by omega, _root_.zpow_mul, zpow_ofNat,
          q_zpow_neg_nat]
      have hz4 : q ^ (-2 * ((N + 1 : ℕ) : ℤ)) = q⁻¹ ^ 2 * (q ^ N)⁻¹ ^ 2 := by
        rw [show (-2 * ((N + 1 : ℕ) : ℤ)) = -(2 : ℕ) + -2 * (N : ℤ) by omega, zpow_add₀ hq_ne,
          hz2, _root_.zpow_neg, zpow_natCast, ← inv_pow]
      rw [hz2, q_zpow_neg_succ q N, hz4, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hden, hq_ne, hqN]; ring

/-- Equivalent `(q⁻¹) ^ x` form of `normSq_qInv_sub_one`. -/
theorem normSq_qInv_sub_one_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∑ x ∈ range (N + 1), ((q⁻¹) ^ x - 1) ^ 2 =
      (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) / (1 - q ^ 2) := by
  simp_rw [inv_pow_eq_zpow_neg]; exact normSq_qInv_sub_one hq0 hq1 N

/-- Strict positivity of `∑_{x=0}^N ((q⁻¹)^x - 1)^2` for `0 < q < 1` and `1 ≤ N`. -/
theorem normSq_qInv_sub_one_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    0 < ∑ x ∈ range (N + 1), ((q⁻¹) ^ x - 1) ^ 2 :=
  Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, Finset.mem_range.mpr (by omega),
    by rw [pow_one]; exact sq_pos_of_pos (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1))⟩

/-- Strict positivity of `∑_{x=0}^N (q^{-x} - 1)^2` for `0 < q < 1` and `1 ≤ N`. -/
theorem normSq_qInv_sub_one_zpow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    0 < ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 := by
  simp_rw [← inv_pow_eq_zpow_neg]; exact normSq_qInv_sub_one_pos hq0 hq1 hN

/-- **Source erratum (`\eqref{aqK2}`, `main.tex:990, 1048, 1091`)**: for every `0 < q < 1` and
`1 ≤ N`, the true `‖η‖²` is strictly less than the printed formula with `(1 - q^N(1 - 2q))`. -/
theorem normSq_qInv_sub_one_lt_paper {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 <
      (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 - 2 * q)) / (1 - q ^ 2) := by
  rw [normSq_qInv_sub_one hq0 hq1 N]
  have hdiff : q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 + 2 * q)) <
      q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 - 2 * q)) :=
    mul_lt_mul_of_pos_left (by nlinarith [pow_pos hq0 N])
      (mul_pos (zpow_pos hq0 _) (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))))
  linarith [div_lt_div_of_pos_right hdiff (by nlinarith : 0 < 1 - q ^ 2)]

/-- **Source erratum (`\eqref{aqK2}`, `main.tex:990, 1048, 1091`)**: for every `0 < q < 1` and
`1 ≤ N`, the true norm squared differs from the paper's formula. -/
theorem normSq_qInv_sub_one_erratum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 ≠
      (N : ℝ) + q ^ (-2 * (N : ℤ)) * (1 - q ^ N) * (1 - q ^ N * (1 - 2 * q)) / (1 - q ^ 2) :=
  ne_of_lt (normSq_qInv_sub_one_lt_paper hq0 hq1 hN)

/-- Explicit witness at `N = 1, q = 1 / 2`: true sum is `1`, `\eqref{aqK2}` gives `11 / 3`. -/
theorem normSq_qInv_sub_one_erratum_witness_one :
    ∑ x ∈ range 2, ((1 / 2 : ℝ) ^ (-(x : ℤ)) - 1) ^ 2 = 1 ∧
      (1 : ℝ) + (1 / 2 : ℝ) ^ (-2 * (1 : ℤ)) * (1 - (1 / 2 : ℝ) ^ 1) *
        (1 - (1 / 2 : ℝ) ^ 1 * (1 - 2 * (1 / 2 : ℝ))) / (1 - (1 / 2 : ℝ) ^ 2) = 11 / 3 ∧
      (1 : ℝ) ≠ 11 / 3 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simp [Finset.sum_range_succ]; norm_num

/-- Explicit witness at `N = 4, q = 1 / 2`: true sum is `284`, `\eqref{aqK2}` gives `324`. -/
theorem normSq_qInv_sub_one_erratum_witness_four :
    ∑ x ∈ range 5, ((1 / 2 : ℝ) ^ (-(x : ℤ)) - 1) ^ 2 = 284 ∧
      (4 : ℝ) + (1 / 2 : ℝ) ^ (-2 * (4 : ℤ)) * (1 - (1 / 2 : ℝ) ^ 4) *
        (1 - (1 / 2 : ℝ) ^ 4 * (1 - 2 * (1 / 2 : ℝ))) / (1 - (1 / 2 : ℝ) ^ 2) = 324 ∧
      (284 : ℝ) ≠ 324 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simp [Finset.sum_range_succ]; norm_num

end NormSqQInv

section QSystemClosureData

/-- Shared `R₀(H) = ((q - 1)^2 / q) (H + 1)^2` for affine `q`-Krawtchouk and dual `q`-Hahn. -/
def qSystemR0 (q : ℝ) : ℝ[X] := C ((q - 1) ^ 2 / q) * (X + 1) ^ 2

lemma qSystemR0_def (q : ℝ) : qSystemR0 q = C ((q - 1) ^ 2 / q) * (X + 1) ^ 2 := by rfl

/-- Shared `R₁(H) = ((q - 1)^2 / q) (H + 1)` for affine `q`-Krawtchouk and dual `q`-Hahn. -/
def qSystemR1 (q : ℝ) : ℝ[X] := C ((q - 1) ^ 2 / q) * (X + 1)

lemma qSystemR1_def (q : ℝ) : qSystemR1 q = C ((q - 1) ^ 2 / q) * (X + 1) := by rfl

/-- Frequency root `α₊(E(n)) = (q⁻¹ - 1) q⁻ⁿ`. -/
def qSystemAlphaPlus (q : ℝ) (n : ℕ) : ℝ := (q⁻¹ - 1) * q ^ (-(n : ℤ))

lemma qSystemAlphaPlus_def (q : ℝ) (n : ℕ) :
    qSystemAlphaPlus q n = (q⁻¹ - 1) * q ^ (-(n : ℤ)) := by rfl

/-- Frequency root `α₋(E(n)) = (q - 1) q⁻ⁿ`. -/
def qSystemAlphaMinus (q : ℝ) (n : ℕ) : ℝ := (q - 1) * q ^ (-(n : ℤ))

lemma qSystemAlphaMinus_def (q : ℝ) (n : ℕ) :
    qSystemAlphaMinus q n = (q - 1) * q ^ (-(n : ℤ)) := by rfl

private lemma qSystem_alpha_sum {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) :
    qSystemAlphaPlus q n + qSystemAlphaMinus q n = (qSystemR1 q).eval (qInvSubOne q n) := by
  rw [qSystemAlphaPlus_def, qSystemAlphaMinus_def, qSystemR1_def, qInvSubOne_def]
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_one, sub_add_cancel]
  field_simp [hq0]; ring

private lemma qSystem_alpha_prod {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) :
    qSystemAlphaPlus q n * qSystemAlphaMinus q n = -(qSystemR0 q).eval (qInvSubOne q n) := by
  rw [qSystemAlphaPlus_def, qSystemAlphaMinus_def, qSystemR0_def, qInvSubOne_def]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, sub_add_cancel]
  field_simp [hq0]; ring

private lemma qSystem_alpha_plus_diff (q : ℝ) (n : ℕ) :
    qInvSubOne q (n + 1) - qInvSubOne q n = qSystemAlphaPlus q n := by
  rw [qInvSubOne_def, qInvSubOne_def, qSystemAlphaPlus_def, q_zpow_neg_succ, q_zpow_neg_nat]; ring

private lemma qSystem_alpha_minus_diff {q : ℝ} (hq0 : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    qInvSubOne q (n - 1) - qInvSubOne q n = qSystemAlphaMinus q n := by
  rw [qInvSubOne_def, qInvSubOne_def, qSystemAlphaMinus_def]
  have hpow : q ^ (-((n - 1 : ℕ) : ℤ)) = q * q ^ (-(n : ℤ)) := by
    rw [show (-((n - 1 : ℕ) : ℤ)) = 1 + -(n : ℤ) by omega, zpow_add₀ hq0, zpow_one]
  rw [hpow]; ring

private lemma qSystem_alpha_shift {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) :
    qSystemAlphaMinus q (n + 1) = -qSystemAlphaPlus q n := by
  rw [qSystemAlphaMinus_def, qSystemAlphaPlus_def, q_zpow_neg_succ, q_zpow_neg_nat]
  field_simp [hq0]; ring

end QSystemClosureData

section AffineQKrawtchouk

/-- Birth rate `B(x) = (q^{x - N} - 1)(1 - p q^{x + 1})` for affine `q`-Krawtchouk. -/
def affineQKrawtchoukB (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  (q ^ ((x : ℤ) - N) - 1) * (1 - p * q ^ (x + 1))

lemma affineQKrawtchoukB_def (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    affineQKrawtchoukB q N p x = (q ^ ((x : ℤ) - N) - 1) * (1 - p * q ^ (x + 1)) := by rfl

/-- Death rate `D(x) = p q^{x - N}(1 - q^x)` for affine `q`-Krawtchouk. -/
def affineQKrawtchoukD (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  p * q ^ ((x : ℤ) - N) * (1 - q ^ x)

lemma affineQKrawtchoukD_def (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    affineQKrawtchoukD q N p x = p * q ^ ((x : ℤ) - N) * (1 - q ^ x) := by rfl

/-- Three-term recurrence coefficient `A_n = -B(n)` for affine `q`-Krawtchouk. -/
def affineQKrawtchoukA (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  -(q ^ ((n : ℤ) - N) - 1) * (1 - p * q ^ (n + 1))

lemma affineQKrawtchoukA_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukA q N p n = -(q ^ ((n : ℤ) - N) - 1) * (1 - p * q ^ (n + 1)) := by rfl

/-- Three-term recurrence coefficient `C_n = -D(n)` for affine `q`-Krawtchouk. -/
def affineQKrawtchoukC (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  -p * q ^ ((n : ℤ) - N) * (1 - q ^ n)

lemma affineQKrawtchoukC_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukC q N p n = -p * q ^ ((n : ℤ) - N) * (1 - q ^ n) := by rfl

/-- Affine `q`-Krawtchouk polynomial `P_n(y)` in the coordinate `y = q^{-x} - 1`. -/
def affineQKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 - (y + 1) * q ^ j)

lemma affineQKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) (y : ℝ) :
    affineQKrawtchoukP q N p n y =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        ∏ j ∈ range k, (1 - (y + 1) * q ^ j) := by rfl

/-- Polynomial `R_{-1}(H)` for the affine `q`-Krawtchouk double-commutator closure. -/
def affineQKrawtchoukRm1 (q : ℝ) (N : ℕ) (p : ℝ) : ℝ[X] :=
  C (-(q - 1) ^ 2 * (q ^ N - 1) * (p * q - 1) / (q * q ^ N)) +
    C (-(q - 1) ^ 2 * (p * q * q ^ N + p - 2 * q ^ N + 1) / (q * q ^ N)) * X +
    C ((q - 1) ^ 2 / q) * X ^ 2

lemma affineQKrawtchoukRm1_def (q : ℝ) (N : ℕ) (p : ℝ) :
    affineQKrawtchoukRm1 q N p =
      C (-(q - 1) ^ 2 * (q ^ N - 1) * (p * q - 1) / (q * q ^ N)) +
        C (-(q - 1) ^ 2 * (p * q * q ^ N + p - 2 * q ^ N + 1) / (q * q ^ N)) * X +
        C ((q - 1) ^ 2 / q) * X ^ 2 := by rfl

/-- Birth-death rate verification for affine `q`-Krawtchouk (`0 < q < 1`, `0 < p < q⁻¹`). -/
theorem affineQKrawtchouk_isBirthDeathRates {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < q⁻¹) :
    IsBirthDeathRates N (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) := by
  have hpq1 : p * q < 1 := (mul_lt_mul_of_pos_right hp1 hq0).trans_eq (inv_mul_cancel₀ hq0.ne')
  rw [isBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx1 _ ↦ ?_, by simp [affineQKrawtchoukD_def],
    by simp [affineQKrawtchoukB_def]⟩
  · rw [affineQKrawtchoukB_def]
    refine mul_pos (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))) ?_
    rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_pos (mul_pos hp0 hq0) hpq1 hq0 hq1 x
  · rw [affineQKrawtchoukD_def]
    exact mul_pos (mul_pos hp0 (zpow_pos hq0 _))
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

/-- Normalization `affineQKrawtchoukP q N p n 0 = 1`. -/
@[simp]
theorem affineQKrawtchoukP_zero_arg (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukP q N p n 0 = 1 := by
  rw [affineQKrawtchoukP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) (by simp), mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for affine `q`-Krawtchouk. -/
theorem affineQKrawtchoukP_eta_zero (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukP q N p n (qInvSubOne q 0) = 1 := by
  rw [qInvSubOne_zero, affineQKrawtchoukP_zero_arg]

private lemma affineQKrawtchoukP_eta_eq (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    affineQKrawtchoukP q N p n (qInvSubOne q x) =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k := by
  rw [affineQKrawtchoukP_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [QAnalogue.qPochhammer_def]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [qInvSubOne_def, sub_add_cancel]

/-- Self-duality `P_n(η(x)) = P_x(η(n))` for affine `q`-Krawtchouk on `0 ≤ n, x ≤ N`. -/
theorem affineQKrawtchoukP_eta_symm {q : ℝ} (hq : q ≠ 0) {N : ℕ} (p : ℝ) {n x : ℕ}
    (hn : n ≤ N) (hx : x ≤ N) :
    affineQKrawtchoukP q N p n (qInvSubOne q x) =
      affineQKrawtchoukP q N p x (qInvSubOne q n) := by
  rw [affineQKrawtchoukP_eta_eq, affineQKrawtchoukP_eta_eq]
  have hs : ∀ m y : ℕ, m ≤ N →
      (∑ k ∈ range (m + 1),
        (QAnalogue.qPochhammer (q ^ (-(m : ℤ))) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k) =
      ∑ k ∈ range (N + 1),
        (QAnalogue.qPochhammer (q ^ (-(m : ℤ))) q k *
          QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) := fun m y hm ↦ by
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ by
      have hmk : m < k := by rw [Finset.mem_range] at hkm; omega
      rw [qPochhammer_zpow_neg_eq_zero hq hmk, zero_mul, zero_div, zero_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs n x hn, hs x n hx]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_comm (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k)]

private noncomputable def affineQKrawtchoukDiffOp (q : ℝ) (N : ℕ) (p : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x :=
    affineQKrawtchoukB q N p x * (f x - f (x + 1)) +
      affineQKrawtchoukD q N p x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma affineQKrawtchoukDiffOp_basis_step {q : ℝ} (hq0 : 0 < q) (N : ℕ) (p : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    affineQKrawtchoukDiffOp q N p (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) =
      (q ^ (-(k : ℤ)) - 1) • (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k) +
        (-(1 - q ^ k) * (1 - p * q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) * q ^ (-(k : ℤ))) •
          (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (k - 1)) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, affineQKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq_ne : q ≠ 0 := hq0.ne'
  set Pq := QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r
  have hgk : QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) =
      Pq * (1 - q ^ (-(x : ℤ)) * q ^ r) := QAnalogue.qPochhammer_succ_right _ q r
  have hgx1 : QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) =
      (1 - q ^ (-((x + 1 : ℕ) : ℤ))) * Pq := by
    have hs := QAnalogue.qPochhammer_succ_left (q ^ (-((x + 1 : ℕ) : ℤ))) q r
    rwa [show q ^ (-((x + 1 : ℕ) : ℤ)) * q = q ^ (-(x : ℤ)) by
      rw [← zpow_add_one₀ hq_ne]; congr 1; omega] at hs
  have hBdiff :
      QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
        QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) =
      Pq * (q ^ (-(x : ℤ) - 1) * (1 - q ^ (r + 1))) := by
    rw [hgk, hgx1, show q ^ (-((x + 1 : ℕ) : ℤ)) = q ^ (-(x : ℤ) - 1) by congr 1; omega,
      show q ^ (-(x : ℤ)) * q ^ r = q ^ (-(x : ℤ) - 1) * q ^ (r + 1) by
        rw [← zpow_natCast q r, ← zpow_natCast q (r + 1), ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
        congr 1; omega]
    ring
  have hDterm :
      affineQKrawtchoukD q N p x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q (r + 1)) =
        p * q ^ ((x : ℤ) - N) * (1 - q ^ (r + 1)) *
          QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [affineQKrawtchoukD_def, qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r + 1)
        (by omega)]
      simp
    · have hg_l := QAnalogue.qPochhammer_succ_left (q ^ (-(x : ℤ))) q r
      have hg_m := QAnalogue.qPochhammer_succ_right (q ^ (-((x - 1 : ℕ) : ℤ))) q r
      have hp_eq : q ^ (-(x : ℤ)) * q = q ^ (-((x - 1 : ℕ) : ℤ)) := by
        rw [← zpow_add_one₀ hq_ne]; congr 1; omega
      have hpow_m : q ^ (-((x - 1 : ℕ) : ℤ)) * q ^ r = q ^ (-(x : ℤ)) * q ^ (r + 1) := by
        rw [← hp_eq, mul_assoc, ← pow_succ']
      have hsub : (1 - q ^ x) * q ^ (-(x : ℤ)) = -(1 - q ^ (-(x : ℤ))) := by
        rw [q_zpow_neg_nat]; field_simp [pow_ne_zero x hq_ne]; ring
      set Pm := QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q r
      rw [affineQKrawtchoukD_def, hg_l, hp_eq, hg_m, hpow_m,
        show p * q ^ ((x : ℤ) - N) * (1 - q ^ x) *
            ((1 - q ^ (-(x : ℤ))) * Pm - Pm * (1 - q ^ (-(x : ℤ)) * q ^ (r + 1))) =
          p * q ^ ((x : ℤ) - N) * ((1 - q ^ x) * q ^ (-(x : ℤ))) * (q ^ (r + 1) - 1) * Pm by
          ring, hsub,
        show p * q ^ ((x : ℤ) - N) * -(1 - q ^ (-(x : ℤ))) * (q ^ (r + 1) - 1) * Pm =
          p * q ^ ((x : ℤ) - N) * (1 - q ^ (r + 1)) * ((1 - q ^ (-(x : ℤ))) * Pm) by ring]
  rw [hBdiff, hDterm, hgk, affineQKrawtchoukB_def]
  have hz_x1 : q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ := by
    rw [show (-(x : ℤ) - 1) = -(x : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hq_ne, q_zpow_neg_nat,
      _root_.zpow_neg_one]
  have hz_kN : q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ := by
    rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne]
  rw [q_zpow_sub_nat hq_ne x N, q_zpow_neg_nat q x, hz_x1, hz_kN, q_zpow_neg_succ q r, pow_succ,
    pow_succ]
  field_simp [hq_ne, pow_ne_zero x hq_ne, pow_ne_zero N hq_ne, pow_ne_zero r hq_ne]
  ring

/-- Difference equation for affine `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem affineQKrawtchouk_diff {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < q⁻¹)
    {n x : ℕ} (hn : n ≤ N) (_hx : x ≤ N) :
    affineQKrawtchoukB q N p x *
        (affineQKrawtchoukP q N p n (qInvSubOne q x) -
          affineQKrawtchoukP q N p n (qInvSubOne q (x + 1))) +
      affineQKrawtchoukD q N p x *
        (affineQKrawtchoukP q N p n (qInvSubOne q x) -
          affineQKrawtchoukP q N p n (qInvSubOne q (x - 1))) =
      qInvSubOne q n * affineQKrawtchoukP q N p n (qInvSubOne q x) := by
  let φ : ℕ → ℕ → ℝ := fun k y ↦ QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k
  let eig : ℕ → ℝ := fun k ↦ q ^ (-(k : ℤ)) - 1
  let sub : ℕ → ℝ := fun k ↦
    -(1 - q ^ k) * (1 - p * q ^ k) * (1 - q ^ ((k : ℤ) - 1 - N)) * q ^ (-(k : ℤ))
  let c : ℕ → ℝ := fun k ↦
    QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer (p * q) q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)
  have h0 : affineQKrawtchoukDiffOp q N p (φ 0) = eig 0 • φ 0 := by
    ext y; simp [affineQKrawtchoukDiffOp, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      affineQKrawtchoukDiffOp q N p (φ k) = eig k • φ k + sub k • φ (k - 1) :=
    fun k hk _ ↦ affineQKrawtchoukDiffOp_basis_step hq0 N p hk
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hkn
    have hq_ne : q ≠ 0 := hq0.ne'
    have hpq1 : p * q < 1 :=
      (mul_lt_mul_of_pos_right hp1 hq0).trans_eq (inv_mul_cancel₀ hq_ne)
    have hf_q : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
    have hf_pq : 1 - p * q ^ (k + 1) ≠ 0 := by
      rw [pow_succ', ← mul_assoc]
      exact (one_sub_mul_pow_pos (mul_pos hp0 hq0) hpq1 hq0 hq1 k).ne'
    have hf_N : 1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) ≠ 0 :=
      sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
    have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
      rw [← zpow_natCast, ← zpow_add₀ hq_ne]; congr 1; omega
    have hc_step : c (k + 1) =
        c k * ((1 - q ^ (-(n : ℤ)) * q ^ k) * q /
          ((1 - q ^ (k + 1)) * (1 - p * q ^ (k + 1)) *
            (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) := by
      dsimp only [c]
      rw [QAnalogue.qPochhammer_succ_right _ q k, QAnalogue.qPochhammer_succ_right q q k,
        QAnalogue.qPochhammer_succ_right (p * q) q k,
        QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k, hpN,
        show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
        show 1 - p * q * q ^ k = 1 - p * q ^ (k + 1) by rw [pow_succ']; ring,
        pow_succ, div_mul_div_comm]
      congr 1 <;> ring
    have hD_ne : (1 - q ^ (k + 1)) * (1 - p * q ^ (k + 1)) *
        (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hf_q hf_pq) hf_N
    have hcs : c (k + 1) * sub (k + 1) =
        c k * (-((1 - q ^ (-(n : ℤ)) * q ^ k) * (q * q ^ (-((k + 1 : ℕ) : ℤ))))) := by
      rw [hc_step, mul_assoc]; congr 1; dsimp only [sub]
      rw [show ((1 - q ^ (-(n : ℤ)) * q ^ k) * q / _) *
            (-(1 - q ^ (k + 1)) * (1 - p * q ^ (k + 1)) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)) *
              q ^ (-((k + 1 : ℕ) : ℤ))) =
          -((1 - q ^ (-(n : ℤ)) * q ^ k) * (q * q ^ (-((k + 1 : ℕ) : ℤ)))) *
            (((1 - q ^ (k + 1)) * (1 - p * q ^ (k + 1)) *
              (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N))) /
              ((1 - q ^ (k + 1)) * (1 - p * q ^ (k + 1)) *
                (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) by ring,
        div_self hD_ne, mul_one]
    rw [hcs, show q * q ^ (-((k + 1 : ℕ) : ℤ)) = q ^ (-(k : ℤ)) by
      rw [mul_comm, ← zpow_add_one₀ hq_ne]; congr 1; omega]
    dsimp only [eig]
    rw [show c k * (q ^ (-(k : ℤ)) - 1) + c k * -((1 - q ^ (-(n : ℤ)) * q ^ k) * q ^ (-(k : ℤ))) =
        c k * (q ^ (-(n : ℤ)) * q ^ k * q ^ (-(k : ℤ)) - 1) by ring,
      show q ^ (-(n : ℤ)) * q ^ k * q ^ (-(k : ℤ)) = q ^ (-(n : ℤ)) by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, mul_one]]
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (affineQKrawtchoukDiffOp q N p) φ eig sub c n h0 hstep hrec) x
  have hsum_fn : ∀ y, (∑ k ∈ range (n + 1), c k • φ k) y =
      affineQKrawtchoukP q N p n (qInvSubOne q y) := fun y ↦ by
    rw [affineQKrawtchoukP_eta_eq, Finset.sum_apply]; rfl
  simpa only [affineQKrawtchoukDiffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, hsum_fn, eig, qInvSubOne_def] using heval

/-- Three-term recurrence for affine `q`-Krawtchouk polynomials on `{0, …, N}`. -/
theorem affineQKrawtchouk_threeTerm {N : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < q⁻¹)
    {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    qInvSubOne q x * affineQKrawtchoukP q N p n (qInvSubOne q x) =
      affineQKrawtchoukA q N p n *
          (affineQKrawtchoukP q N p (n + 1) (qInvSubOne q x) -
            affineQKrawtchoukP q N p n (qInvSubOne q x)) +
        affineQKrawtchoukC q N p n *
          (affineQKrawtchoukP q N p (n - 1) (qInvSubOne q x) -
            affineQKrawtchoukP q N p n (qInvSubOne q x)) := by
  have hdiff := affineQKrawtchouk_diff hq0 hq1 hp0 hp1 hx hn
  rw [show affineQKrawtchoukA q N p n = -affineQKrawtchoukB q N p n by
      rw [affineQKrawtchoukA_def, affineQKrawtchoukB_def]; ring,
    show affineQKrawtchoukC q N p n = -affineQKrawtchoukD q N p n by
      rw [affineQKrawtchoukC_def, affineQKrawtchoukD_def]; ring]
  have hBD := (isBirthDeathRates_iff _ _ _).mp
    (affineQKrawtchouk_isBirthDeathRates (N := N) hq0 hq1 hp0 hp1)
  have hBterm :
      -affineQKrawtchoukB q N p n *
          (affineQKrawtchoukP q N p (n + 1) (qInvSubOne q x) -
            affineQKrawtchoukP q N p n (qInvSubOne q x)) =
        affineQKrawtchoukB q N p n *
          (affineQKrawtchoukP q N p x (qInvSubOne q n) -
            affineQKrawtchoukP q N p x (qInvSubOne q (n + 1))) := by
    rcases eq_or_lt_of_le hn with hn_eq | hn_lt
    · simp [hn_eq, hBD.2.2.2]
    · rw [affineQKrawtchoukP_eta_symm hq0.ne' p hn hx,
        affineQKrawtchoukP_eta_symm hq0.ne' p hn_lt hx]; ring
  have hDterm :
      -affineQKrawtchoukD q N p n *
          (affineQKrawtchoukP q N p (n - 1) (qInvSubOne q x) -
            affineQKrawtchoukP q N p n (qInvSubOne q x)) =
        affineQKrawtchoukD q N p n *
          (affineQKrawtchoukP q N p x (qInvSubOne q n) -
            affineQKrawtchoukP q N p x (qInvSubOne q (n - 1))) := by
    rw [affineQKrawtchoukP_eta_symm hq0.ne' p hn hx,
      affineQKrawtchoukP_eta_symm hq0.ne' p (Nat.le_trans (Nat.sub_le n 1) hn) hx]; ring
  rw [hBterm, hDterm, hdiff, affineQKrawtchoukP_eta_symm hq0.ne' p hn hx]

private lemma affineQKrawtchouk_hR_diag {q : ℝ} (hq0 : 0 < q) (N : ℕ) (p : ℝ) (n : ℕ) :
    (qSystemR0 q).eval (qInvSubOne q n) *
        (-(affineQKrawtchoukA q N p n + affineQKrawtchoukC q N p n)) =
      -(affineQKrawtchoukRm1 q N p).eval (qInvSubOne q n) := by
  rw [qSystemR0_def, affineQKrawtchoukA_def, affineQKrawtchoukC_def, affineQKrawtchoukRm1_def,
    qInvSubOne_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, sub_add_cancel]
  have hq_ne : q ≠ 0 := hq0.ne'
  rw [q_zpow_neg_nat, q_zpow_sub_nat hq_ne, pow_succ]
  field_simp [hq_ne, pow_ne_zero n hq_ne, pow_ne_zero N hq_ne]; ring

/-- End-to-end Krylov moment theorem and double-commutator closure for the affine `q`-Krawtchouk
system (`\eqref{aqK1}`). -/
theorem affineQKrawtchouk_moments {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < q⁻¹) :
    let B := affineQKrawtchoukB q N p
    let D := affineQKrawtchoukD q N p
    let η := qInvSubOne q
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (qInvSubOne q n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ qInvSubOne q n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (qSystemR0 q) +
          liouville H ηMat * Polynomial.aeval H (qSystemR1 q) +
          Polynomial.aeval H (affineQKrawtchoukRm1 q N p) ∧
      ηMat ≠ 0 ∧
      0 < ‖ηMat‖ ^ 2 ∧
      0 < ∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * p * (q⁻¹ - 1) ^ (2 * m) *
            (∑ n ∈ range N, q ^ ((n : ℤ) + 1 - N) * (q ^ ((n : ℤ) - N) - 1) *
              (1 - p * q ^ (n + 1)) * (1 - q ^ (n + 1)) * q ^ (-(2 * m * n : ℤ))) /
            (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  have hBD := affineQKrawtchouk_isBirthDeathRates (N := N) hq0 hq1 hp0 hp1
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → qInvSubOne q m ≠ qInvSubOne q n :=
    fun _ _ _ _ hmn ↦ (qInvSubOne_strictMono hq0 hq1).injective.ne hmn
  have hf0 : ∀ n, n ≤ N → affineQKrawtchoukP q N p n (qInvSubOne q 0) ≠ 0 := by
    intro n _; rw [affineQKrawtchoukP_eta_zero]; exact one_ne_zero
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [qInvSubOne_def]
      simp only [Nat.cast_one, Int.reduceNeg, _root_.zpow_neg, zpow_ofNat, pow_one, ne_eq]
      exact (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne')
  have hmain := discrete_system_moments_of_data hBD hη_nz hE_inj hf0
    (fun n x hn hx ↦ affineQKrawtchouk_diff hq0 hq1 hp0 hp1 hn hx)
    (fun n hn x hx ↦ affineQKrawtchouk_threeTerm hq0 hq1 hp0 hp1 hn hx)
    (by simp [affineQKrawtchoukC_def])
    (by simp [affineQKrawtchoukA_def])
    (fun n _ ↦ qSystem_alpha_sum hq0.ne' n)
    (fun n _ ↦ qSystem_alpha_prod hq0.ne' n)
    (fun n _ ↦ qSystem_alpha_plus_diff q n)
    (fun n hn1 _ ↦ qSystem_alpha_minus_diff hq0.ne' hn1)
    (fun n _ ↦ qSystem_alpha_shift hq0.ne' n)
    (fun n _ ↦ affineQKrawtchouk_hR_diag hq0 N p n)
  rcases hmain with ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hnorm_pos, hmom⟩
  refine ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, hη_nz, pow_pos (norm_pos_iff.mpr hη_nz) 2,
    by simpa only [qInvSubOne_def] using hnorm_pos, fun m hm ↦ ?_⟩
  rcases hmom m hm with ⟨heven, hodd⟩
  refine ⟨?_, hodd⟩
  rw [heven]
  have hsum :
      ∑ n ∈ range N, affineQKrawtchoukA q N p n * affineQKrawtchoukC q N p (n + 1) *
        qSystemAlphaPlus q n ^ (2 * m) =
      p * (q⁻¹ - 1) ^ (2 * m) *
        ∑ n ∈ range N, q ^ ((n : ℤ) + 1 - N) * (q ^ ((n : ℤ) - N) - 1) *
          (1 - p * q ^ (n + 1)) * (1 - q ^ (n + 1)) * q ^ (-(2 * m * n : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [affineQKrawtchoukA_def, affineQKrawtchoukC_def, qSystemAlphaPlus_def, mul_pow,
      show (q ^ (-(n : ℤ))) ^ (2 * m) = q ^ (-(2 * m * n : ℤ)) by
        rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring,
      show q ^ (((n + 1 : ℕ) : ℤ) - N) = q ^ ((n : ℤ) + 1 - N) by congr 1]
    ring
  rw [hsum]; simp only [qInvSubOne_def]; ring

/-- Closed-form even Krylov moment `\eqref{aqK1}` for the affine `q`-Krawtchouk Hamiltonian. -/
theorem affineQKrawtchouk_krylovMoment_even {N : ℕ} (hN : 1 ≤ N) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < q⁻¹) {m : ℕ} (hm : 1 ≤ m) :
    let H := birthDeathHam N (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ qInvSubOne q x.val
    ηMat ≠ 0 ∧
      0 < ‖ηMat‖ ^ 2 ∧
      krylovMoment H ηMat (2 * m) =
        2 * p * (q⁻¹ - 1) ^ (2 * m) *
          (∑ n ∈ range N, q ^ ((n : ℤ) + 1 - N) * (q ^ ((n : ℤ) - N) - 1) *
            (1 - p * q ^ (n + 1)) * (1 - q ^ (n + 1)) * q ^ (-(2 * m * n : ℤ))) /
          (∑ x ∈ range (N + 1), (q ^ (-(x : ℤ)) - 1) ^ 2) :=
  let ⟨_, _, _, _, _, _, _, _, hη_nz, hη_pos, _, hmom⟩ :=
    affineQKrawtchouk_moments hN hq0 hq1 hp0 hp1
  ⟨hη_nz, hη_pos, (hmom m hm).1⟩

end AffineQKrawtchouk

section DualQHahn

/-- Birth rate `B(x)` for the dual `q`-Hahn system. -/
def dualQHahnB (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  (q ^ ((x : ℤ) - N) - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ ((x : ℤ) - 1)) /
    ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) * (1 - a * b * q ^ (2 * x)))

lemma dualQHahnB_def (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualQHahnB q N a b x =
      (q ^ ((x : ℤ) - N) - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ ((x : ℤ) - 1)) /
        ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) * (1 - a * b * q ^ (2 * x))) := by rfl

/-- Death rate `D(x)` for the dual `q`-Hahn system. -/
def dualQHahnD (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * q ^ ((x : ℤ) - N - 1) * (1 - q ^ x) * (1 - a * b * q ^ (x + N - 1)) *
    (1 - b * q ^ ((x : ℤ) - 1)) /
    ((1 - a * b * q ^ (2 * (x : ℤ) - 2)) * (1 - a * b * q ^ (2 * (x : ℤ) - 1)))

lemma dualQHahnD_def (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualQHahnD q N a b x =
      a * q ^ ((x : ℤ) - N - 1) * (1 - q ^ x) * (1 - a * b * q ^ (x + N - 1)) *
        (1 - b * q ^ ((x : ℤ) - 1)) /
        ((1 - a * b * q ^ (2 * (x : ℤ) - 2)) * (1 - a * b * q ^ (2 * (x : ℤ) - 1))) := by rfl

/-- Sinusoidal coordinate `η(x) = (q⁻ˣ - 1)(1 - a b q^{x - 1})` for dual `q`-Hahn. -/
def dualQHahnEta (q a b : ℝ) (x : ℕ) : ℝ :=
  (q ^ (-(x : ℤ)) - 1) * (1 - a * b * q ^ ((x : ℤ) - 1))

lemma dualQHahnEta_def (q a b : ℝ) (x : ℕ) :
    dualQHahnEta q a b x = (q ^ (-(x : ℤ)) - 1) * (1 - a * b * q ^ ((x : ℤ) - 1)) := by rfl

@[simp]
lemma dualQHahnEta_zero (q a b : ℝ) : dualQHahnEta q a b 0 = 0 := by
  simp [dualQHahnEta_def]

/-- Three-term recurrence coefficient `A_n = -(1 - a q^n)(q^{n - N} - 1)` for dual `q`-Hahn. -/
def dualQHahnA (q : ℝ) (N : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  -(1 - a * q ^ n) * (q ^ ((n : ℤ) - N) - 1)

lemma dualQHahnA_def (q : ℝ) (N : ℕ) (a : ℝ) (n : ℕ) :
    dualQHahnA q N a n = -(1 - a * q ^ n) * (q ^ ((n : ℤ) - N) - 1) := by rfl

/-- Three-term recurrence coefficient `C_n = -a q⁻¹ (1 - q^n)(q^{n - N} - b)`
for dual `q`-Hahn. -/
def dualQHahnC (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  -a * q⁻¹ * (1 - q ^ n) * (q ^ ((n : ℤ) - N) - b)

lemma dualQHahnC_def (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    dualQHahnC q N a b n = -a * q⁻¹ * (1 - q ^ n) * (q ^ ((n : ℤ) - N) - b) := by rfl

/-- Dual `q`-Hahn polynomial `P_n(y)` explicitly expressed as a polynomial in `y = η(x)`. -/
def dualQHahnP (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
      (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
        QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
    ∏ j ∈ range k, (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * (y + 1 + a * b * q⁻¹))

lemma dualQHahnP_def (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) :
    dualQHahnP q N a b n y =
      ∑ k ∈ range (n + 1),
        (QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
          (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
            QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)) *
        ∏ j ∈ range k, (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * (y + 1 + a * b * q⁻¹)) := by
  rfl

/-- Polynomial `R_{-1}(H)` for the dual `q`-Hahn double-commutator closure. -/
def dualQHahnRm1 (q : ℝ) (N : ℕ) (a b : ℝ) : ℝ[X] :=
  C (-(a - 1) * (q - 1) ^ 2 * (q ^ N - 1) / (q * q ^ N)) +
    C (-(q - 1) ^ 2 * (-a * b * q ^ N + a * q * q ^ N + a - 2 * q * q ^ N + q) /
      (q ^ 2 * q ^ N)) * X +
    C ((q - 1) ^ 2 * (a * b + q) / q ^ 2) * X ^ 2

lemma dualQHahnRm1_def (q : ℝ) (N : ℕ) (a b : ℝ) :
    dualQHahnRm1 q N a b =
      C (-(a - 1) * (q - 1) ^ 2 * (q ^ N - 1) / (q * q ^ N)) +
        C (-(q - 1) ^ 2 * (-a * b * q ^ N + a * q * q ^ N + a - 2 * q * q ^ N + q) /
          (q ^ 2 * q ^ N)) * X +
        C ((q - 1) ^ 2 * (a * b + q) / q ^ 2) * X ^ 2 := by rfl

/-- Birth-death rate verification for dual `q`-Hahn (`0 < q < 1`, `0 < a, b < 1`, `a * b ≠ q`). -/
theorem dualQHahn_isBirthDeathRates {N : ℕ} (_hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    IsBirthDeathRates N (dualQHahnB q N a b) (dualQHahnD q N a b) := by
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab1 : a * b < 1 := by nlinarith
  rw [isBirthDeathRates_iff]
  refine ⟨?_, ?_, by simp [dualQHahnD_def], by simp [dualQHahnB_def]⟩
  · intro x hx
    rw [dualQHahnB_def]
    have hqN : 0 < q ^ ((x : ℤ) - N) - 1 :=
      sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega))
    have haq : 0 < 1 - a * q ^ x := one_sub_mul_pow_pos ha0 ha1 hq0 hq1 x
    have hd2 : 0 < 1 - a * b * q ^ (2 * x) := one_sub_mul_pow_pos hab0 hab1 hq0 hq1 (2 * x)
    rcases Nat.eq_zero_or_pos x with rfl | hx1
    · simp only [Nat.cast_zero, zero_sub, pow_zero, mul_one, mul_zero] at hqN haq hd2 ⊢
      have hc_ne : 1 - a * b * q ^ (-1 : ℤ) ≠ 0 := by
        rw [_root_.zpow_neg_one]; intro h0; apply hab; field_simp [hq0.ne'] at h0; linarith
      rw [show (q ^ (-(N : ℤ)) - 1) * (1 - a) * (1 - a * b * q ^ (-1 : ℤ)) /
          ((1 - a * b * q ^ (-1 : ℤ)) * (1 - a * b)) =
          (q ^ (-(N : ℤ)) - 1) * (1 - a) / (1 - a * b) by field_simp [hc_ne, hd2.ne']]
      exact div_pos (mul_pos hqN haq) hd2
    · exact div_pos
        (mul_pos (mul_pos hqN haq) (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)))
        (mul_pos (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)) hd2)
  · intro x hx1 hxN
    rw [dualQHahnD_def]
    exact div_pos
      (mul_pos (mul_pos (mul_pos (mul_pos ha0 (zpow_pos hq0 _))
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))))
        (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 (x + N - 1)))
        (one_sub_mul_zpow_pos hb0 hb1 hq0 hq1 (by omega)))
      (mul_pos (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega))
        (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)))

/-- Strict positivity of `∑_{x=0}^N (dualQHahnEta q a b x)^2` for `1 ≤ N`. -/
theorem dualQHahnEta_normSq_pos {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 < b) (hb1 : b < 1) :
    0 < ∑ x ∈ range (N + 1), dualQHahnEta q a b x ^ 2 := by
  have hmem : (1 : ℕ) ∈ range (N + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 0 < dualQHahnEta q a b 1 ^ 2 := by
    rw [dualQHahnEta_def]
    have hq_inv : 1 < q ^ (-(1 : ℤ)) := one_lt_zpow_of_neg hq0 hq1 (by omega)
    have hab1 : a * b < 1 := by nlinarith
    simp only [Nat.cast_one, sub_self, zpow_zero, mul_one]
    exact sq_pos_of_pos (mul_pos (sub_pos.mpr hq_inv) (sub_pos.mpr hab1))
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, hmem, h1⟩

private def dualQHahnBasis (q a b : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∏ j ∈ range k, (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * (y + 1 + a * b * q⁻¹))

private def dualQHahnCoeff (q : ℝ) (N : ℕ) (a : ℝ) (n k : ℕ) : ℝ :=
  QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q k * q ^ k /
    (QAnalogue.qPochhammer q q k * QAnalogue.qPochhammer a q k *
      QAnalogue.qPochhammer (q ^ (-(N : ℤ))) q k)

private lemma dualQHahnCoeff_succ_k {q : ℝ} (hq : q ≠ 0) (N : ℕ) (a : ℝ) (n k : ℕ) :
    dualQHahnCoeff q N a n (k + 1) =
      dualQHahnCoeff q N a n k * ((1 - q ^ (-(n : ℤ)) * q ^ k) * q /
        ((1 - q ^ (k + 1)) * (1 - a * q ^ k) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) := by
  have hpN : q ^ (-(N : ℤ)) * q ^ k = q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega
  rw [dualQHahnCoeff, dualQHahnCoeff, QAnalogue.qPochhammer_succ_right _ q k,
    QAnalogue.qPochhammer_succ_right q q k, QAnalogue.qPochhammer_succ_right a q k,
    QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q k, hpN,
    show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'], pow_succ, div_mul_div_comm]
  congr 1 <;> ring

private lemma dualQHahnBasis_eta (q : ℝ) (hq : q ≠ 0) (a b : ℝ) (k x : ℕ) :
    dualQHahnBasis q a b k (dualQHahnEta q a b x) =
      QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k *
        QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q k := by
  rw [dualQHahnBasis, QAnalogue.qPochhammer_def, QAnalogue.qPochhammer_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [dualQHahnEta_def, show q ^ (2 * (j : ℤ) - 1) = q ^ j * q ^ j * q⁻¹ by
      rw [show 2 * (j : ℤ) - 1 = (j : ℤ) + (j : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg_one],
    q_zpow_sub_one hq x, q_zpow_neg_nat]
  field_simp [hq, pow_ne_zero x hq]; ring

private lemma dualQHahnBasis_mul_arg {q : ℝ} (hq : q ≠ 0) (a b : ℝ) (k : ℕ) (y : ℝ) :
    y * dualQHahnBasis q a b k y =
      q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * b * q ^ ((k : ℤ) - 1)) *
          dualQHahnBasis q a b k y -
        q ^ (-(k : ℤ)) * dualQHahnBasis q a b (k + 1) y := by
  rw [dualQHahnBasis, dualQHahnBasis, Finset.prod_range_succ]
  set P := ∏ j ∈ range k, (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * (y + 1 + a * b * q⁻¹))
  rw [show q ^ (2 * (k : ℤ) - 1) = q ^ k * q ^ k * q⁻¹ by
      rw [show 2 * (k : ℤ) - 1 = (k : ℤ) + (k : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, _root_.zpow_neg_one],
    q_zpow_neg_nat, q_zpow_sub_one hq k]
  field_simp [hq, pow_ne_zero k hq]; ring

/-- Normalization `dualQHahnP q N a b n 0 = 1`. -/
@[simp]
theorem dualQHahnP_zero_arg (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    dualQHahnP q N a b n 0 = 1 := by
  rw [dualQHahnP_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hprod : ∏ j ∈ range k,
        (1 + a * b * q ^ (2 * (j : ℤ) - 1) - q ^ j * ((0 : ℝ) + 1 + a * b * q⁻¹)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)) ?_
      simp only [Nat.cast_zero, mul_zero, zero_sub, _root_.zpow_neg_one, pow_zero, zero_add,
        one_mul]
      ring
    rw [hprod, mul_zero]
  · simp

/-- Normalization `P_n(η(0)) = 1` for dual `q`-Hahn. -/
theorem dualQHahnP_eta_zero (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    dualQHahnP q N a b n (dualQHahnEta q a b 0) = 1 := by
  rw [dualQHahnEta_zero, dualQHahnP_zero_arg]

private lemma dualQHahnP_eta_eq {q : ℝ} (hq : q ≠ 0) (N : ℕ) (a b : ℝ) (n x : ℕ) :
    dualQHahnP q N a b n (dualQHahnEta q a b x) =
      ∑ k ∈ range (n + 1),
        dualQHahnCoeff q N a n k *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k *
            QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q k) := by
  rw [dualQHahnP_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← dualQHahnBasis_eta q hq a b k x]; rfl

private noncomputable def dualQHahnDiffOp (q : ℝ) (N : ℕ) (a b : ℝ) :
    (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f x :=
    dualQHahnB q N a b x * (f x - f (x + 1)) + dualQHahnD q N a b x * (f x - f (x - 1))
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma dualQHahn_diff_alg (q u M K a b : ℝ)
    (hq : q ≠ 0) (hu : u ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0) (hd : 1 - a * b * (u ^ 2 * q⁻¹) ≠ 0) :
    (u * M⁻¹ - 1) * (1 - a * u) * (1 - a * b * (u * q⁻¹) * K) * (1 - K * q) * (u⁻¹ * q⁻¹) /
          (1 - a * b * (u ^ 2 * q⁻¹)) +
        a * (u * M⁻¹ * q⁻¹) * (1 - a * b * (u * M * q⁻¹)) * (1 - b * (u * q⁻¹)) *
          (1 - K * q) * (1 - u⁻¹ * K) / (1 - a * b * (u ^ 2 * q⁻¹)) =
      (q⁻¹ * K⁻¹ - 1) * (1 - u⁻¹ * K) * (1 - a * b * (u * q⁻¹) * K) +
        -(q⁻¹ * K⁻¹) * (1 - K * q) * (1 - a * K) * (1 - K * M⁻¹) := by
  rw [← add_div, div_eq_iff hd]; field_simp [hq, hu, hM, hK]; ring

private lemma dualQHahnDiffOp_basis_step_pos {N : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (ha1 : a < 1)
    {r x : ℕ} (hx1 : 1 ≤ x) :
    dualQHahnB q N a b x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ (((x + 1 : ℕ) : ℤ) - 1)) q (r + 1)) +
        dualQHahnD q N a b x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1)) q (r + 1)) =
      (q ^ (-((r + 1 : ℕ) : ℤ)) - 1) *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) *
            QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (r + 1)) +
        -q ^ (-((r + 1 : ℕ) : ℤ)) * (1 - q ^ (r + 1)) * (1 - a * q ^ r) *
            (1 - q ^ (((r + 1 : ℕ) : ℤ) - 1 - N)) *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r *
            QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q r) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab1 : a * b < 1 := by nlinarith
  have hu_ne : q ^ x ≠ 0 := (pow_pos hq0 x).ne'
  have hd_2x2 : 1 - a * b * q ^ (2 * (x : ℤ) - 2) ≠ 0 :=
    (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)).ne'
  have hd_2x : 1 - a * b * q ^ (2 * x) ≠ 0 :=
    (one_sub_mul_pow_pos hab0 hab1 hq0 hq1 (2 * x)).ne'
  set Pq := QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q r
  set Pq1 := QAnalogue.qPochhammer (q ^ (-(x : ℤ)) * q) q r
  set Pab := QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q r
  set Pab1 := QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1) * q) q r
  have hqxr := QAnalogue.qPochhammer_succ_right (q ^ (-(x : ℤ))) q r
  have hqxr' := QAnalogue.qPochhammer_succ_left (q ^ (-(x : ℤ))) q r
  have habr := QAnalogue.qPochhammer_succ_right (a * b * q ^ ((x : ℤ) - 1)) q r
  have habr' := QAnalogue.qPochhammer_succ_left (a * b * q ^ ((x : ℤ) - 1)) q r
  have hp_xp1 : q ^ (-((x + 1 : ℕ) : ℤ)) * q = q ^ (-(x : ℤ)) := by
    rw [← zpow_add_one₀ hq_ne]; congr 1; omega
  have hp_axp1 : a * b * q ^ (((x + 1 : ℕ) : ℤ) - 1) = a * b * q ^ ((x : ℤ) - 1) * q := by
    rw [show q ^ (((x + 1 : ℕ) : ℤ) - 1) = q ^ ((x : ℤ) - 1) * q by
      rw [← zpow_add_one₀ hq_ne]; congr 1; omega]; ring
  have hp_xm1 : q ^ (-((x - 1 : ℕ) : ℤ)) = q ^ (-(x : ℤ)) * q := by
    rw [← zpow_add_one₀ hq_ne]; congr 1; omega
  have hp_axm1 : a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1) * q = a * b * q ^ ((x : ℤ) - 1) := by
    rw [mul_assoc, show q ^ (((x - 1 : ℕ) : ℤ) - 1) * q = q ^ ((x : ℤ) - 1) by
      rw [← zpow_add_one₀ hq_ne]; congr 1; omega]
  have hp3 : q ^ (-(x : ℤ) - 1) = (q ^ x)⁻¹ * q⁻¹ := by
    rw [show (-(x : ℤ) - 1) = -(x : ℤ) + -1 by omega, zpow_add₀ hq_ne, q_zpow_neg_nat,
      _root_.zpow_neg_one]
  have hp5 : q ^ (((x - 1 : ℕ) : ℤ) - 1) = q ^ x * q⁻¹ * q⁻¹ := by
    rw [show (((x - 1 : ℕ) : ℤ) - 1) = (x : ℤ) + -1 + -1 by omega, zpow_add₀ hq_ne,
      zpow_add₀ hq_ne, zpow_natCast, _root_.zpow_neg_one]
  have hp7 : q ^ (2 * (x : ℤ) - 2) = (q ^ x) ^ 2 * q⁻¹ * q⁻¹ := by
    rw [show 2 * (x : ℤ) - 2 = (x : ℤ) * 2 + -1 + -1 by omega, zpow_add₀ hq_ne, zpow_add₀ hq_ne,
      _root_.zpow_mul, zpow_ofNat, zpow_natCast, _root_.zpow_neg_one]
  have hp8 : q ^ (2 * (x : ℤ) - 1) = (q ^ x) ^ 2 * q⁻¹ := by
    rw [show 2 * (x : ℤ) - 1 = (x : ℤ) * 2 + -1 by omega, zpow_add₀ hq_ne, _root_.zpow_mul,
      zpow_ofNat, zpow_natCast, _root_.zpow_neg_one]
  have hp10 : q ^ ((x : ℤ) - N - 1) = q ^ x * (q ^ N)⁻¹ * q⁻¹ := by
    rw [show (x : ℤ) - N - 1 = (x : ℤ) + -(N : ℤ) + -1 by omega, zpow_add₀ hq_ne,
      zpow_add₀ hq_ne, zpow_natCast, q_zpow_neg_nat, _root_.zpow_neg_one]
  have hp11 : q ^ (x + N - 1) = q ^ x * q ^ N * q⁻¹ := by
    rw [← zpow_natCast, Nat.cast_sub (by omega : 1 ≤ x + N), Nat.cast_add, Nat.cast_one,
      show (x : ℤ) + (N : ℤ) - 1 = (x : ℤ) + (N : ℤ) + -1 by omega, zpow_add₀ hq_ne,
      zpow_add₀ hq_ne, zpow_natCast, zpow_natCast, _root_.zpow_neg_one]
  have hB_eq :
      dualQHahnB q N a b x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x + 1 : ℕ) : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ (((x + 1 : ℕ) : ℤ) - 1)) q (r + 1)) =
        Pq * Pab *
          ((q ^ ((x : ℤ) - N) - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ ((x : ℤ) - 1) * q ^ r) *
            (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) / (1 - a * b * q ^ (2 * (x : ℤ) - 1))) := by
    have hab_step : (1 - a * b * q ^ ((x : ℤ) - 1)) * Pab1 =
        Pab * (1 - a * b * q ^ ((x : ℤ) - 1) * q ^ r) := by rw [← habr', habr]
    have hpoly :
        (1 - q ^ (-(x : ℤ)) * q ^ r) * (1 - a * b * q ^ ((x : ℤ) - 1)) -
          (1 - q ^ (-((x + 1 : ℕ) : ℤ))) * (1 - a * b * q ^ ((x : ℤ) - 1) * q * q ^ r) =
        (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) * (1 - a * b * q ^ (2 * x)) := by
      rw [q_zpow_neg_nat, q_zpow_neg_succ, hp3, q_zpow_sub_one hq_ne, mul_comm 2 x, pow_mul,
        pow_succ']; field_simp [hq_ne, hu_ne]; ring
    rw [hqxr, habr', QAnalogue.qPochhammer_succ_left (q ^ (-((x + 1 : ℕ) : ℤ))), hp_xp1,
      hp_axp1, QAnalogue.qPochhammer_succ_right (a * b * q ^ ((x : ℤ) - 1) * q),
      show Pq * (1 - q ^ (-(x : ℤ)) * q ^ r) * ((1 - a * b * q ^ ((x : ℤ) - 1)) * Pab1) -
          (1 - q ^ (-((x + 1 : ℕ) : ℤ))) * Pq *
            (Pab1 * (1 - a * b * q ^ ((x : ℤ) - 1) * q * q ^ r)) =
        Pq * Pab1 * ((1 - q ^ (-(x : ℤ)) * q ^ r) * (1 - a * b * q ^ ((x : ℤ) - 1)) -
          (1 - q ^ (-((x + 1 : ℕ) : ℤ))) *
            (1 - a * b * q ^ ((x : ℤ) - 1) * q * q ^ r)) by ring, hpoly, dualQHahnB_def]
    calc _ = Pq * ((1 - a * b * q ^ ((x : ℤ) - 1)) * Pab1) *
            (((q ^ ((x : ℤ) - N) - 1) * (1 - a * q ^ x) * (1 - q ^ (r + 1)) * q ^ (-(x : ℤ) - 1) *
              (1 - a * b * q ^ (2 * x))) /
              ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) * (1 - a * b * q ^ (2 * x)))) := by ring
      _ = _ := by rw [hab_step, mul_div_mul_right _ _ hd_2x]; ring
  have hD_eq :
      dualQHahnD q N a b x *
          (QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (r + 1) -
            QAnalogue.qPochhammer (q ^ (-((x - 1 : ℕ) : ℤ))) q (r + 1) *
              QAnalogue.qPochhammer (a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1)) q (r + 1)) =
        Pq * Pab *
          (a * q ^ ((x : ℤ) - N - 1) * (1 - a * b * q ^ (x + N - 1)) *
            (1 - b * q ^ ((x : ℤ) - 1)) * (1 - q ^ (r + 1)) * (1 - q ^ (-(x : ℤ)) * q ^ r) /
            (1 - a * b * q ^ (2 * (x : ℤ) - 1))) := by
    have hq_step : (1 - q ^ (-(x : ℤ))) * Pq1 = Pq * (1 - q ^ (-(x : ℤ)) * q ^ r) := by
      rw [← hqxr', hqxr]
    have hpoly_d :
        (1 - q ^ x) *
          ((1 - q ^ (-(x : ℤ))) * (1 - a * b * q ^ ((x : ℤ) - 1) * q ^ r) -
            (1 - q ^ (-(x : ℤ)) * q * q ^ r) * (1 - a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1))) =
        (1 - q ^ (-(x : ℤ))) * (1 - q ^ (r + 1)) * (1 - a * b * q ^ (2 * (x : ℤ) - 2)) := by
      rw [q_zpow_neg_nat, q_zpow_sub_one hq_ne, hp5, hp7, pow_succ']
      field_simp [hq_ne, hu_ne]; ring
    rw [hqxr', habr, hp_xm1, QAnalogue.qPochhammer_succ_right (q ^ (-(x : ℤ)) * q),
      QAnalogue.qPochhammer_succ_left (a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1)), hp_axm1,
      dualQHahnD_def]
    calc _ = Pab * Pq1 *
            ((a * q ^ ((x : ℤ) - N - 1) * (1 - a * b * q ^ (x + N - 1)) *
              (1 - b * q ^ ((x : ℤ) - 1)) * ((1 - q ^ x) *
                ((1 - q ^ (-(x : ℤ))) * (1 - a * b * q ^ ((x : ℤ) - 1) * q ^ r) -
                  (1 - q ^ (-(x : ℤ)) * q * q ^ r) *
                    (1 - a * b * q ^ (((x - 1 : ℕ) : ℤ) - 1))))) /
              ((1 - a * b * q ^ (2 * (x : ℤ) - 2)) * (1 - a * b * q ^ (2 * (x : ℤ) - 1)))) := by
            ring
      _ = Pab * ((1 - q ^ (-(x : ℤ))) * Pq1) *
            ((a * q ^ ((x : ℤ) - N - 1) * (1 - a * b * q ^ (x + N - 1)) *
              (1 - b * q ^ ((x : ℤ) - 1)) * (1 - q ^ (r + 1)) *
              (1 - a * b * q ^ (2 * (x : ℤ) - 2))) /
              ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) * (1 - a * b * q ^ (2 * (x : ℤ) - 2)))) := by
            rw [hpoly_d]; ring
      _ = _ := by rw [hq_step, mul_div_mul_right _ _ hd_2x2]; ring
  have hfactor : ∀ A B C D : ℝ,
      A * (Pq * B * (Pab * C)) + D * (Pq * Pab) = Pq * Pab * (A * B * C + D) :=
    fun _ _ _ _ ↦ by ring
  rw [hB_eq, hD_eq, hqxr, habr, ← mul_add, hfactor]
  congr 1
  have hd' : 1 - a * b * ((q ^ x) ^ 2 * q⁻¹) ≠ 0 := by
    have hd_2x1 : 1 - a * b * q ^ (2 * (x : ℤ) - 1) ≠ 0 :=
      (one_sub_mul_zpow_pos hab0 hab1 hq0 hq1 (by omega)).ne'
    rwa [← hp8]
  rw [q_zpow_neg_nat, hp3, q_zpow_sub_one hq_ne, hp8, q_zpow_sub_nat hq_ne, hp10, hp11,
    q_zpow_neg_succ q r, show q ^ (((r + 1 : ℕ) : ℤ) - 1 - N) = q ^ r * (q ^ N)⁻¹ by
      rw [show (((r + 1 : ℕ) : ℤ) - 1 - N) = (r : ℤ) - N by omega, q_zpow_sub_nat hq_ne],
    pow_succ]
  exact dualQHahn_diff_alg q (q ^ x) (q ^ N) (q ^ r) a b hq_ne hu_ne (pow_pos hq0 N).ne'
    (pow_pos hq0 r).ne' hd'

private lemma dualQHahnDiffOp_basis_step {N : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hab : a * b ≠ q) {k : ℕ} (hk : 1 ≤ k) :
    dualQHahnDiffOp q N a b
        (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k *
          QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q k) =
      (q ^ (-(k : ℤ)) - 1) •
        (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q k *
          QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q k) +
      (-q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) * (1 - q ^ ((k : ℤ) - 1 - N))) •
        (fun x : ℕ ↦ QAnalogue.qPochhammer (q ^ (-(x : ℤ))) q (k - 1) *
          QAnalogue.qPochhammer (a * b * q ^ ((x : ℤ) - 1)) q (k - 1)) := by
  ext x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, dualQHahnDiffOp, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_pos x with rfl | hx1
  · have hq_ne : q ≠ 0 := hq0.ne'
    have hab1 : a * b < 1 := by nlinarith
    rw [show dualQHahnD q N a b 0 = 0 by simp [dualQHahnD_def], zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [dualQHahnB_def]
      simp only [QAnalogue.qPochhammer_one, QAnalogue.qPochhammer_zero, Nat.cast_zero,
        zero_add, neg_zero, zpow_zero, sub_self, zero_mul, pow_zero, mul_one, zero_sub,
        pow_one, _root_.zpow_neg_one]
      have habq_ne : 1 - a * b * q⁻¹ ≠ 0 := by
        intro h0; apply hab; field_simp [hq_ne] at h0; linarith
      have hab_ne : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab1.ne'
      rw [q_zpow_neg_nat, show q ^ (-((1 : ℕ) : ℤ)) = q⁻¹ by simp,
        show q ^ (((1 : ℕ) : ℤ) - 1) = 1 by simp,
        show (((1 : ℕ) : ℤ) - 1 - N) = -(N : ℤ) by omega, q_zpow_neg_nat,
        show 2 * (0 : ℤ) - 1 = -1 by rfl, _root_.zpow_neg_one]
      field_simp [hq_ne, pow_ne_zero N hq_ne, habq_ne, hab_ne]; ring
    · rw [qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r + 1) (by omega),
        qPochhammer_zpow_neg_eq_zero hq_ne (m := 0) (k := r) hr1,
        qPochhammer_zpow_neg_eq_zero hq_ne (m := 1) (k := r + 1) (by omega)]
      simp
  · exact dualQHahnDiffOp_basis_step_pos hq0 hq1 ha0 hb0 hb1 ha1 hx1

/-- Difference equation for dual `q`-Hahn polynomials on `{0, …, N}`. -/
theorem dualQHahn_diff {N : ℕ} (_hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q)
    {n x : ℕ} (hn : n ≤ N) (_hx : x ≤ N) :
    dualQHahnB q N a b x *
        (dualQHahnP q N a b n (dualQHahnEta q a b x) -
          dualQHahnP q N a b n (dualQHahnEta q a b (x + 1))) +
      dualQHahnD q N a b x *
        (dualQHahnP q N a b n (dualQHahnEta q a b x) -
          dualQHahnP q N a b n (dualQHahnEta q a b (x - 1))) =
      qInvSubOne q n * dualQHahnP q N a b n (dualQHahnEta q a b x) := by
  let φ : ℕ → ℕ → ℝ := fun k y ↦
    QAnalogue.qPochhammer (q ^ (-(y : ℤ))) q k *
      QAnalogue.qPochhammer (a * b * q ^ ((y : ℤ) - 1)) q k
  let eig : ℕ → ℝ := fun k ↦ q ^ (-(k : ℤ)) - 1
  let sub : ℕ → ℝ := fun k ↦
    -q ^ (-(k : ℤ)) * (1 - q ^ k) * (1 - a * q ^ (k - 1)) * (1 - q ^ ((k : ℤ) - 1 - N))
  let c : ℕ → ℝ := dualQHahnCoeff q N a n
  have h0 : dualQHahnDiffOp q N a b (φ 0) = eig 0 • φ 0 := by
    ext y; simp [dualQHahnDiffOp, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n →
      dualQHahnDiffOp q N a b (φ k) = eig k • φ k + sub k • φ (k - 1) :=
    fun k hk _ ↦ dualQHahnDiffOp_basis_step hq0 hq1 ha0 ha1 hb0 hb1 hab hk
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hkn
    have hq_ne : q ≠ 0 := hq0.ne'
    have hf_q : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
    have hf_a : 1 - a * q ^ k ≠ 0 := (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 k).ne'
    have hf_N : 1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N) ≠ 0 :=
      sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
    have hD_ne : (1 - q ^ (k + 1)) * (1 - a * q ^ k) *
        (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hf_q hf_a) hf_N
    have hcs : c (k + 1) * sub (k + 1) =
        c k * (-((1 - q ^ (-(n : ℤ)) * q ^ k) * (q * q ^ (-((k + 1 : ℕ) : ℤ))))) := by
      dsimp only [c, sub]
      rw [dualQHahnCoeff_succ_k hq_ne N a n k, Nat.add_sub_cancel, mul_assoc]
      congr 1
      rw [show ((1 - q ^ (-(n : ℤ)) * q ^ k) * q / _) *
            (-q ^ (-((k + 1 : ℕ) : ℤ)) * (1 - q ^ (k + 1)) * (1 - a * q ^ k) *
              (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N))) =
          -((1 - q ^ (-(n : ℤ)) * q ^ k) * (q * q ^ (-((k + 1 : ℕ) : ℤ)))) *
            (((1 - q ^ (k + 1)) * (1 - a * q ^ k) * (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N))) /
              ((1 - q ^ (k + 1)) * (1 - a * q ^ k) *
                (1 - q ^ (((k + 1 : ℕ) : ℤ) - 1 - N)))) by ring,
        div_self hD_ne, mul_one]
    rw [hcs, show q * q ^ (-((k + 1 : ℕ) : ℤ)) = q ^ (-(k : ℤ)) by
      rw [mul_comm, ← zpow_add_one₀ hq_ne]; congr 1; omega]
    dsimp only [eig]
    rw [show c k * (q ^ (-(k : ℤ)) - 1) + c k * -((1 - q ^ (-(n : ℤ)) * q ^ k) * q ^ (-(k : ℤ))) =
        c k * (q ^ (-(n : ℤ)) * q ^ k * q ^ (-(k : ℤ)) - 1) by ring,
      show q ^ (-(n : ℤ)) * q ^ k * q ^ (-(k : ℤ)) = q ^ (-(n : ℤ)) by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, mul_one]]
  have heval := congr_fun (Hypergeometric.map_sum_eq_smul_of_bidiagonal
    (dualQHahnDiffOp q N a b) φ eig sub c n h0 hstep hrec) x
  have hsum_fn : ∀ y, (∑ k ∈ range (n + 1), c k • φ k) y =
      dualQHahnP q N a b n (dualQHahnEta q a b y) := fun y ↦ by
    rw [dualQHahnP_eta_eq hq0.ne', Finset.sum_apply]; rfl
  simpa only [dualQHahnDiffOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    hsum_fn, eig, qInvSubOne_def] using heval

private lemma dualQHahn_threeTerm_interior_alg (q U M K a b : ℝ)
    (hq : q ≠ 0) (hU : U ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0)
    (hfnr : 1 - U⁻¹ * K ≠ 0) (hfn0 : 1 - U⁻¹ ≠ 0) :
    K⁻¹ * q⁻¹ * (1 - K * q) * (1 - a * b * K) -
        K⁻¹ * ((1 - K * q) * (1 - a * K) * (1 - M⁻¹ * K) / ((1 - U⁻¹ * K) * q)) =
      -(1 - a * U) * (U * M⁻¹ - 1) * ((1 - U⁻¹ * q⁻¹) / (1 - U⁻¹ * K) - 1) +
        -a * q⁻¹ * (1 - U) * (U * M⁻¹ - b) * ((1 - U⁻¹ * K * q) / (1 - U⁻¹) - 1) := by
  have hUK : U - K ≠ 0 := fun h ↦ hfnr (by
    rw [show 1 - U⁻¹ * K = (U - K) / U by field_simp [hU], h, zero_div])
  have hU1 : U - 1 ≠ 0 := fun h ↦ hfn0 (by
    rw [show 1 - U⁻¹ = (U - 1) / U by field_simp [hU], h, zero_div])
  rw [show 1 - U⁻¹ * K = (U - K) / U by field_simp [hU],
    show 1 - U⁻¹ = (U - 1) / U by field_simp [hU]]
  field_simp [hq, hU, hM, hK, hUK, hU1]; ring

private lemma dualQHahn_threeTerm_interior {N n r : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hn : n ≤ N) (hkn : r + 1 ≤ n) :
    dualQHahnCoeff q N a n (r + 1) * q ^ (-((r + 1 : ℕ) : ℤ)) * (1 - q ^ (r + 1)) *
          (1 - a * b * q ^ (((r + 1 : ℕ) : ℤ) - 1)) -
        dualQHahnCoeff q N a n r * q ^ (-(r : ℤ)) =
      dualQHahnA q N a n *
          (dualQHahnCoeff q N a (n + 1) (r + 1) - dualQHahnCoeff q N a n (r + 1)) +
        dualQHahnC q N a b n *
          (dualQHahnCoeff q N a (n - 1) (r + 1) - dualQHahnCoeff q N a n (r + 1)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have hn1 : 1 ≤ n := by omega
  have hf_q : 1 - q ^ (r + 1) ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
  have hf_a : 1 - a * q ^ r ≠ 0 := (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 r).ne'
  have hf_N : 1 - q ^ (-(N : ℤ)) * q ^ r ≠ 0 := by
    rw [← zpow_natCast, ← zpow_add₀ hq_ne]
    exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_nr : 1 - q ^ (-(n : ℤ) + (r : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hf_n0 : 1 - q ^ (-(n : ℤ)) ≠ 0 :=
    sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
  have hnr_ne : 1 - q ^ (-(n : ℤ)) * q ^ r ≠ 0 := by rwa [← zpow_natCast, ← zpow_add₀ hq_ne]
  have hc_curr :
      dualQHahnCoeff q N a n (r + 1) =
        dualQHahnCoeff q N a n r * ((1 - q ^ (-(n : ℤ)) * q ^ r) * q /
          ((1 - q ^ (r + 1)) * (1 - a * q ^ r) * (1 - q ^ (-(N : ℤ)) * q ^ r))) := by
    rw [dualQHahnCoeff_succ_k hq_ne N a n r, show (((r + 1 : ℕ) : ℤ) - 1 - N) =
      -(N : ℤ) + (r : ℤ) by omega, ← zpow_natCast q r, ← zpow_add₀ hq_ne (-(N : ℤ)) (r : ℤ)]
  have hc_succ :
      dualQHahnCoeff q N a (n + 1) (r + 1) =
        dualQHahnCoeff q N a n (r + 1) *
          ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ) + (r : ℤ)))) := by
    have hs := qPochhammer_zpow_neg_succ_div hq_ne n (r + 1)
    rw [show (-(n : ℤ) + ((r + 1 : ℕ) : ℤ) - 1) = (-(n : ℤ) + (r : ℤ)) by omega] at hs
    rw [dualQHahnCoeff, dualQHahnCoeff, show QAnalogue.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ)))
        q (r + 1) = QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ) + (r : ℤ)))) by
      rw [← mul_div_assoc]; exact eq_div_of_mul_eq hf_nr (by linear_combination hs)]
    ring
  have hc_pred :
      dualQHahnCoeff q N a (n - 1) (r + 1) =
        dualQHahnCoeff q N a n (r + 1) *
          ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ)))) := by
    rw [dualQHahnCoeff, dualQHahnCoeff, show QAnalogue.qPochhammer (q ^ (-((n - 1 : ℕ) : ℤ)))
        q (r + 1) = QAnalogue.qPochhammer (q ^ (-(n : ℤ))) q (r + 1) *
        ((1 - q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ))) / (1 - q ^ (-(n : ℤ)))) by
      rw [← mul_div_assoc]
      exact eq_div_of_mul_eq hf_n0 (qPochhammer_zpow_neg_pred hq_ne (k := r + 1) hn1)]
    ring
  have hc_inv :
      dualQHahnCoeff q N a n r =
        dualQHahnCoeff q N a n (r + 1) *
          ((1 - q ^ (r + 1)) * (1 - a * q ^ r) * (1 - q ^ (-(N : ℤ)) * q ^ r) /
            ((1 - q ^ (-(n : ℤ)) * q ^ r) * q)) := by
    rw [hc_curr, mul_assoc, div_mul_div_cancel₀ (mul_ne_zero (mul_ne_zero hf_q hf_a) hf_N),
      div_self (mul_ne_zero hnr_ne hq_ne), mul_one]
  rw [hc_succ, hc_pred, hc_inv, dualQHahnA_def, dualQHahnC_def]
  have h6 : q ^ (-(n : ℤ) + (r : ℤ)) = (q ^ n)⁻¹ * q ^ r := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast]
  have h7 : q ^ (-(n : ℤ) + ((r + 1 : ℕ) : ℤ)) = (q ^ n)⁻¹ * q ^ r * q := by
    rw [zpow_add₀ hq_ne, q_zpow_neg_nat, zpow_natCast, pow_succ]; ring
  have halg := dualQHahn_threeTerm_interior_alg q (q ^ n) (q ^ N) (q ^ r) a b hq_ne
    (pow_pos hq0 n).ne' (pow_pos hq0 N).ne' (pow_pos hq0 r).ne'
    (by rwa [← h6]) (by rwa [← q_zpow_neg_nat q n])
  rw [q_zpow_neg_succ q r, q_zpow_neg_nat q r, show q ^ (((r + 1 : ℕ) : ℤ) - 1) = q ^ r by simp,
    q_zpow_neg_succ q n, h6, h7, q_zpow_sub_nat hq_ne, pow_succ q r, q_zpow_neg_nat q n,
    q_zpow_neg_nat q N, mul_comm q⁻¹ (q ^ r)⁻¹, mul_comm q⁻¹ (q ^ n)⁻¹]
  set C0 := dualQHahnCoeff q N a n (r + 1)
  linear_combination C0 * halg

/-- Three-term recurrence for dual `q`-Hahn polynomials on `{0, …, N}`. -/
theorem dualQHahn_threeTerm {N : ℕ} (_hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    dualQHahnEta q a b x * dualQHahnP q N a b n (dualQHahnEta q a b x) =
      dualQHahnA q N a n *
          (dualQHahnP q N a b (n + 1) (dualQHahnEta q a b x) -
            dualQHahnP q N a b n (dualQHahnEta q a b x)) +
        dualQHahnC q N a b n *
          (dualQHahnP q N a b (n - 1) (dualQHahnEta q a b x) -
            dualQHahnP q N a b n (dualQHahnEta q a b x)) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  set y : ℝ := dualQHahnEta q a b x
  have hc_zero : ∀ m k, m < k → dualQHahnCoeff q N a m k = 0 := fun m k hmk ↦ by
    rw [dualQHahnCoeff, qPochhammer_zpow_neg_eq_zero hq_ne hmk, zero_mul, zero_div]
  have hP_sum : ∀ m, m ≤ N →
      dualQHahnP q N a b m y =
        ∑ k ∈ range (N + 1), dualQHahnCoeff q N a m k * dualQHahnBasis q a b k y := fun m hm ↦ by
    rw [dualQHahnP_def]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ ?_
    have hmk : m < k := by rw [Finset.mem_range] at hkm; omega
    have hc0 := hc_zero m k hmk; dsimp only [dualQHahnCoeff] at hc0; rw [hc0, zero_mul]
  have hN1_zero : dualQHahnBasis q a b (N + 1) y = 0 := by
    rw [dualQHahnBasis_eta q hq_ne a b (N + 1) x,
      qPochhammer_zpow_neg_eq_zero hq_ne (by omega : x < N + 1), zero_mul]
  have hyP :
      y * dualQHahnP q N a b n y =
        ∑ k ∈ range (N + 1),
          (dualQHahnCoeff q N a n k * q ^ (-(k : ℤ)) * (1 - q ^ k) *
              (1 - a * b * q ^ ((k : ℤ) - 1)) -
            (if 1 ≤ k then dualQHahnCoeff q N a n (k - 1) * q ^ (-((k - 1 : ℕ) : ℤ)) else 0)) *
            dualQHahnBasis q a b k y := by
    rw [hP_sum n hn, Finset.mul_sum]
    simp_rw [fun k ↦ show y * (dualQHahnCoeff q N a n k * dualQHahnBasis q a b k y) =
        dualQHahnCoeff q N a n k * q ^ (-(k : ℤ)) * (1 - q ^ k) *
            (1 - a * b * q ^ ((k : ℤ) - 1)) * dualQHahnBasis q a b k y -
          dualQHahnCoeff q N a n k * q ^ (-(k : ℤ)) * dualQHahnBasis q a b (k + 1) y by
      rw [mul_left_comm, dualQHahnBasis_mul_arg hq_ne a b k y]; ring, Finset.sum_sub_distrib]
    have hshift :
        (∑ k ∈ range (N + 1),
          dualQHahnCoeff q N a n k * q ^ (-(k : ℤ)) * dualQHahnBasis q a b (k + 1) y) =
        ∑ k ∈ range (N + 1),
          (if 1 ≤ k then dualQHahnCoeff q N a n (k - 1) * q ^ (-((k - 1 : ℕ) : ℤ)) else 0) *
            dualQHahnBasis q a b k y := by
      rw [Finset.sum_range_succ, hN1_zero, mul_zero, add_zero, Finset.sum_range_succ',
        ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]
    rw [hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hRHS :
      dualQHahnA q N a n * (dualQHahnP q N a b (n + 1) y - dualQHahnP q N a b n y) +
        dualQHahnC q N a b n * (dualQHahnP q N a b (n - 1) y - dualQHahnP q N a b n y) =
      ∑ k ∈ range (N + 1),
        (dualQHahnA q N a n * (dualQHahnCoeff q N a (n + 1) k - dualQHahnCoeff q N a n k) +
          dualQHahnC q N a b n * (dualQHahnCoeff q N a (n - 1) k - dualQHahnCoeff q N a n k)) *
          dualQHahnBasis q a b k y := by
    have hlin : ∀ m, m ≤ N → ∀ c0 : ℝ,
        c0 * (dualQHahnP q N a b m y - dualQHahnP q N a b n y) =
          ∑ k ∈ range (N + 1), c0 * (dualQHahnCoeff q N a m k - dualQHahnCoeff q N a n k) *
            dualQHahnBasis q a b k y := fun m hm c0 ↦ by
      rw [hP_sum m hm, hP_sum n hn, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hA_term : dualQHahnA q N a n * (dualQHahnP q N a b (n + 1) y - dualQHahnP q N a b n y) =
        ∑ k ∈ range (N + 1), dualQHahnA q N a n *
          (dualQHahnCoeff q N a (n + 1) k - dualQHahnCoeff q N a n k) *
            dualQHahnBasis q a b k y := by
      rcases eq_or_lt_of_le hn with hn_eq | hn_lt
      · simp [hn_eq, show dualQHahnA q N a N = 0 by simp [dualQHahnA_def]]
      · exact hlin (n + 1) hn_lt _
    rw [hA_term, hlin (n - 1) (by omega) _, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hyP, hRHS]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [dualQHahnCoeff]
  · rw [ite_eq_left_iff.mpr (by omega)]
    rcases lt_trichotomy k (n + 1) with hkn | hkn | hkn
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel]; exact dualQHahn_threeTerm_interior hq0 hq1 ha0 ha1 hn (by omega)
    · rw [hkn, hc_zero n (n + 1) (Nat.lt_succ_self n), hc_zero (n - 1) (n + 1) (by omega),
        zero_mul, zero_mul, sub_zero, sub_self, mul_zero, add_zero, Nat.add_sub_cancel]
      set D := (1 - q ^ (n + 1)) * (1 - a * q ^ n) * (1 - (q ^ N)⁻¹ * q ^ n)
      have hD_ne : D ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne')
          (one_sub_mul_pow_pos ha0 ha1 hq0 hq1 n).ne') ?_
        rw [← q_zpow_neg_nat, ← zpow_natCast, ← zpow_add₀ hq_ne]
        exact sub_ne_zero.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)).ne
      have hc_top : dualQHahnCoeff q N a (n + 1) (n + 1) =
          dualQHahnCoeff q N a n n * ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * q / D) := by
        rw [dualQHahnCoeff, dualQHahnCoeff, QAnalogue.qPochhammer_succ_left,
          show q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) by
            rw [← zpow_add_one₀ hq_ne]; congr 1; omega,
          QAnalogue.qPochhammer_succ_right q q n, QAnalogue.qPochhammer_succ_right a q n,
          QAnalogue.qPochhammer_succ_right (q ^ (-(N : ℤ))) q n, q_zpow_neg_nat q N,
          show 1 - q * q ^ n = 1 - q ^ (n + 1) by rw [pow_succ'], pow_succ, div_mul_div_comm]
        dsimp only [D]; congr 1 <;> ring
      rw [hc_top, dualQHahnA_def, mul_assoc]
      set Cnn := dualQHahnCoeff q N a n n
      have hq_eq : -(q ^ n)⁻¹ =
          -(1 - a * q ^ n) * (q ^ n * (q ^ N)⁻¹ - 1) * ((1 - q⁻¹ * (q ^ n)⁻¹) * q / D) := by
        rw [mul_div_assoc', eq_div_iff hD_ne]; dsimp only [D]; rw [pow_succ']
        field_simp [hq_ne, (pow_pos hq0 n).ne', (pow_pos hq0 N).ne']; ring
      rw [q_zpow_neg_nat q n, q_zpow_neg_succ q n, q_zpow_sub_nat hq_ne]
      linear_combination Cnn * hq_eq
    · rw [hc_zero n k (by omega), hc_zero n (k - 1) (by omega), hc_zero (n + 1) k hkn,
        hc_zero (n - 1) k (by omega)]; ring

private lemma dualQHahn_hR_diag {q : ℝ} (hq0 : 0 < q) (N : ℕ) (a b : ℝ) (n : ℕ) :
    (qSystemR0 q).eval (qInvSubOne q n) *
        (-(dualQHahnA q N a n + dualQHahnC q N a b n)) =
      -(dualQHahnRm1 q N a b).eval (qInvSubOne q n) := by
  rw [qSystemR0_def, dualQHahnA_def, dualQHahnC_def, dualQHahnRm1_def, qInvSubOne_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, sub_add_cancel]
  have hq_ne : q ≠ 0 := hq0.ne'
  rw [q_zpow_neg_nat, q_zpow_sub_nat hq_ne]
  field_simp [hq_ne, pow_ne_zero n hq_ne, pow_ne_zero N hq_ne]; ring

/-- End-to-end Krylov moment theorem and double-commutator closure for the dual `q`-Hahn system
(`\eqref{dqH1}`). -/
theorem dualQHahn_moments {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    let B := dualQHahnB q N a b
    let D := dualQHahnD q N a b
    let η := dualQHahnEta q a b
    let H := birthDeathHam N B D
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ η x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (qInvSubOne q n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ qInvSubOne q n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (qSystemR0 q) +
          liouville H ηMat * Polynomial.aeval H (qSystemR1 q) +
          Polynomial.aeval H (dualQHahnRm1 q N a b) ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * a * q⁻¹ * (q⁻¹ - 1) ^ (2 * m) *
            (∑ n ∈ range N, (1 - a * q ^ n) * (q ^ ((n : ℤ) - N) - 1) * (1 - q ^ (n + 1)) *
              (q ^ ((n : ℤ) + 1 - N) - b) * q ^ (-(2 * m * n : ℤ))) /
            (∑ x ∈ range (N + 1),
              ((q ^ (-(x : ℤ)) - 1) * (1 - a * b * q ^ ((x : ℤ) - 1))) ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  have hBD := dualQHahn_isBirthDeathRates hN hq0 hq1 ha0 ha1 hb0 hb1 hab
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → qInvSubOne q m ≠ qInvSubOne q n :=
    fun _ _ _ _ hmn ↦ (qInvSubOne_strictMono hq0 hq1).injective.ne hmn
  have hf0 : ∀ n, n ≤ N → dualQHahnP q N a b n (dualQHahnEta q a b 0) ≠ 0 := by
    intro n _; rw [dualQHahnP_eta_zero]; exact one_ne_zero
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ dualQHahnEta q a b x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by
      rw [dualQHahnEta_def]
      have hq1' : q ^ (-(1 : ℤ)) - 1 ≠ 0 := by
        rw [show (-(1 : ℤ)) = -1 from rfl, _root_.zpow_neg_one]
        exact (sub_pos.mpr ((one_lt_inv₀ hq0).mpr hq1)).ne'
      have hab' : 1 - a * b ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
      simpa using mul_ne_zero hq1' hab')
  have hmain := discrete_system_moments_of_data hBD hη_nz hE_inj hf0
    (fun n x hn hx ↦ dualQHahn_diff hN hq0 hq1 ha0 ha1 hb0 hb1 hab hn hx)
    (fun n hn x hx ↦ dualQHahn_threeTerm hN hq0 hq1 ha0 ha1 hn hx)
    (by simp [dualQHahnC_def])
    (by simp [dualQHahnA_def])
    (fun n _ ↦ qSystem_alpha_sum hq0.ne' n)
    (fun n _ ↦ qSystem_alpha_prod hq0.ne' n)
    (fun n _ ↦ qSystem_alpha_plus_diff q n)
    (fun n hn1 _ ↦ qSystem_alpha_minus_diff hq0.ne' hn1)
    (fun n _ ↦ qSystem_alpha_shift hq0.ne' n)
    (fun n _ ↦ dualQHahn_hR_diag hq0 N a b n)
  rcases hmain with ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, _, hmom⟩
  refine ⟨U, d, hd_pos, hUl, hUr, hHU, hEnn, htwocom, fun m hm ↦ ?_⟩
  rcases hmom m hm with ⟨heven, hodd⟩
  refine ⟨?_, hodd⟩
  rw [heven]
  have hsum :
      ∑ n ∈ range N, dualQHahnA q N a n * dualQHahnC q N a b (n + 1) *
        qSystemAlphaPlus q n ^ (2 * m) =
      a * q⁻¹ * (q⁻¹ - 1) ^ (2 * m) *
        ∑ n ∈ range N, (1 - a * q ^ n) * (q ^ ((n : ℤ) - N) - 1) * (1 - q ^ (n + 1)) *
          (q ^ ((n : ℤ) + 1 - N) - b) * q ^ (-(2 * m * n : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [dualQHahnA_def, dualQHahnC_def, qSystemAlphaPlus_def, mul_pow,
      show (q ^ (-(n : ℤ))) ^ (2 * m) = q ^ (-(2 * m * n : ℤ)) by
        rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring,
      show q ^ (((n + 1 : ℕ) : ℤ) - N) = q ^ ((n : ℤ) + 1 - N) by congr 1]
    ring
  rw [hsum]; simp only [dualQHahnEta_def]; ring

/-- Closed-form even Krylov moment `\eqref{dqH1}` for the dual `q`-Hahn Hamiltonian. -/
theorem dualQHahn_krylovMoment_even {N : ℕ} (hN : 1 ≤ N) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) {m : ℕ} (hm : 1 ≤ m) :
    let H := birthDeathHam N (dualQHahnB q N a b) (dualQHahnD q N a b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ dualQHahnEta q a b x.val
    krylovMoment H ηMat (2 * m) =
      2 * a * q⁻¹ * (q⁻¹ - 1) ^ (2 * m) *
        (∑ n ∈ range N, (1 - a * q ^ n) * (q ^ ((n : ℤ) - N) - 1) * (1 - q ^ (n + 1)) *
          (q ^ ((n : ℤ) + 1 - N) - b) * q ^ (-(2 * m * n : ℤ))) /
        (∑ x ∈ range (N + 1),
          ((q ^ (-(x : ℤ)) - 1) * (1 - a * b * q ^ ((x : ℤ) - 1))) ^ 2) :=
  let ⟨_, _, _, _, _, _, _, _, hmom⟩ := dualQHahn_moments hN hq0 hq1 ha0 ha1 hb0 hb1 hab
  (hmom m hm).1

end DualQHahn

end

end Papers.arxiv_2403_06391
