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

import Papers.arxiv_2408_06535.QPoly

/-!
# Boundary and Bulk Weight Identities for the Two-Layer Ensemble (`arXiv:2408.06535`)

Formalization of the boundary and bulk recurrence equations for the rescaled two-layer weight
`\widetilde{Q}` of Wlodek Bryc, *"Stationary distribution of open asymmetric simple exclusion
processes on an interval as a marginal of a two-layer ensemble"* (`arXiv:2408.06535`, ALEA 22,
131-148, 2025). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06535.compQOp_split_pair`,
  `Papers.arxiv_2408_06535.compQOp_prepend_one`,
  `Papers.arxiv_2408_06535.compQOp_append_one`: Jackson operator commutation identities for
  adjacent part increments, minimal-height prepending, and maximal-height appending.
* `Papers.arxiv_2408_06535.wTilde_sub_mul_of_split_pair`,
  `Papers.arxiv_2408_06535.wTilde_sub_mul_of_prepend_one`,
  `Papers.arxiv_2408_06535.wTilde_sub_mul_of_append_one`: normalized rational identities for
  `\widetilde{w}_\sigma(z)`.
* `Papers.arxiv_2408_06535.twoLayerWeight_left_eq`,
  `Papers.arxiv_2408_06535.twoLayerWeight_right_eq`,
  `Papers.arxiv_2408_06535.twoLayerWeight_bulk_eq`: polynomial-level two-layer identities over
  all real boundary parameters.
* `Papers.arxiv_2408_06535.twoLayerTildeWeight_left_eq`,
  `Papers.arxiv_2408_06535.twoLayerTildeWeight_right_eq`,
  `Papers.arxiv_2408_06535.twoLayerTildeWeight_bulk_eq`,
  `Papers.arxiv_2408_06535.theorem2`: left boundary, right boundary, and bulk recurrence
  equations for `\widetilde{Q}`.

## Source correspondence

Corresponds to Theorem 2 (`\label{thm2}`, lines
559-585) and Section 2.2 (lines 954-1861, covering both generic and all exceptional boundary
cases) of `main.tex` (`arXiv:2408.06535`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06535

open scoped BigOperators Polynomial

/-! ### 1. Operator commutation on `compQOp` and `\widetilde{w}_\sigma` identities -/

section OperatorCommutation

private lemma qDerivMulId_sub_mul_qDeriv' {q z : ℝ} (hq : q ≠ 1) (hz : z ≠ 0) (f : ℝ → ℝ) :
    qDerivMulId q f z - q * (z * QCalculus.qDeriv q f z) = f z := by
  rw [← mul_assoc]; exact qDerivMulId_sub_mul_qDeriv hq hz f

private lemma iterate_qDerivMulId_congr_of_pow {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) {f g : ℝ → ℝ}
    {z : ℝ} (hz : z ≠ 0) (h : ∀ j ≤ n + 1, f (z * q ^ j) = g (z * q ^ j)) :
    (qDerivMulId q)^[n] (QCalculus.qDeriv q f) z =
      (qDerivMulId q)^[n] (QCalculus.qDeriv q g) z := by
  induction n generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
      QCalculus.qDeriv_of_ne_zero hz, QCalculus.qDeriv_of_ne_zero hz]
    have h0 := h 0 (Nat.zero_le _)
    have h1 := h 1 (le_refl _)
    rw [pow_zero, mul_one] at h0
    rw [pow_one, mul_comm z q] at h1
    rw [h0, h1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', qDerivMulId_apply,
      qDerivMulId_apply, QCalculus.qDeriv_of_ne_zero hz, QCalculus.qDeriv_of_ne_zero hz]
    have hz0 := ih hz fun j hj ↦ h j (hj.trans (Nat.le_succ _))
    have hzq := ih (mul_ne_zero hq0 hz) fun j hj ↦ by
      have hpow := h (j + 1) (Nat.add_le_add_right hj 1)
      rwa [pow_succ', ← mul_assoc, mul_comm z q] at hpow
    rw [hz0, hzq]

private lemma compQBlockOp_congr_of_pow {q : ℝ} (hq0 : q ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    {f g : ℝ → ℝ} {z : ℝ} (hz : z ≠ 0) (h : ∀ j ≤ k, f (z * q ^ j) = g (z * q ^ j)) :
    compQBlockOp q k f z = compQBlockOp q k g z := by
  rw [compQBlockOp_def, compQBlockOp_def]
  exact iterate_qDerivMulId_congr_of_pow hq0 (k - 1) hz fun j hj ↦ h j (hj.trans (by omega))

private lemma compQOp_congr_of_pow {q : ℝ} (hq0 : q ≠ 0) (xs : List ℕ) (hxs : ∀ k ∈ xs, 1 ≤ k)
    {f g : ℝ → ℝ} {z : ℝ} (hz : z ≠ 0)
    (h : ∀ j ≤ xs.sum, f (z * q ^ j) = g (z * q ^ j)) :
    compQOp q xs f z = compQOp q xs g z := by
  induction xs generalizing z with
  | nil => rw [compQOp_nil, compQOp_nil]; simpa using h 0 (Nat.zero_le _)
  | cons k rest ih =>
    have hk : 1 ≤ k := hxs k List.mem_cons_self
    have hrest : ∀ b ∈ rest, 1 ≤ b := fun b hb ↦ hxs b (List.mem_cons_of_mem k hb)
    rw [compQOp_cons, compQOp_cons]
    refine compQBlockOp_congr_of_pow hq0 k hk hz fun i hi ↦ ?_
    refine ih hrest (mul_ne_zero hz (pow_ne_zero i hq0)) fun j hj ↦ ?_
    have hij := h (i + j) (by simp only [List.sum_cons]; omega)
    rwa [pow_add, ← mul_assoc] at hij

private lemma compQOp_congr_nz {q : ℝ} (hq0 : q ≠ 0) (xs : List ℕ) {f g : ℝ → ℝ}
    (h : ∀ t : ℝ, t ≠ 0 → f t = g t) {z : ℝ} (hz : z ≠ 0) :
    compQOp q xs f z = compQOp q xs g z := by
  induction xs generalizing z with
  | nil => rw [compQOp_nil, compQOp_nil]; exact h z hz
  | cons k rest ih =>
    rw [compQOp_cons, compQOp_cons, compQBlockOp_def, compQBlockOp_def]
    exact iterate_qDerivMulId_congr_of_pow hq0 (k - 1) hz fun j _ ↦
      ih (mul_ne_zero hz (pow_ne_zero j hq0))

private lemma iterate_qDerivMulId_sub_mul {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) (f₁ f₂ : ℝ → ℝ)
    {z : ℝ} (hz : z ≠ 0) :
    (qDerivMulId q)^[n] (QCalculus.qDeriv q (fun t ↦ f₁ t - q * f₂ t)) z =
      (qDerivMulId q)^[n] (QCalculus.qDeriv q f₁) z -
        q * (qDerivMulId q)^[n] (QCalculus.qDeriv q f₂) z := by
  induction n generalizing z with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, Function.iterate_zero_apply,
      QCalculus.qDeriv_sub q f₁ (fun t ↦ q * f₂ t) hz, QCalculus.qDeriv_const_mul q q f₂ hz]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      qDerivMulId_apply, qDerivMulId_apply, qDerivMulId_apply, QCalculus.qDeriv_of_ne_zero hz,
      QCalculus.qDeriv_of_ne_zero hz, QCalculus.qDeriv_of_ne_zero hz, ih hz,
      ih (mul_ne_zero hq0 hz)]
    ring

private lemma compQOp_sub_mul {q : ℝ} (hq0 : q ≠ 0) (xs : List ℕ) (f₁ f₂ : ℝ → ℝ)
    {z : ℝ} (hz : z ≠ 0) :
    compQOp q xs (fun t ↦ f₁ t - q * f₂ t) z =
      compQOp q xs f₁ z - q * compQOp q xs f₂ z := by
  induction xs generalizing z with
  | nil => simp [compQOp_nil]
  | cons k rest ih =>
    rw [compQOp_cons, compQOp_cons, compQOp_cons, compQBlockOp_def, compQBlockOp_def,
      compQBlockOp_def]
    have hcongr : (qDerivMulId q)^[k - 1]
          (QCalculus.qDeriv q (compQOp q rest (fun t ↦ f₁ t - q * f₂ t))) z =
        (qDerivMulId q)^[k - 1]
          (QCalculus.qDeriv q (fun t ↦ compQOp q rest f₁ t - q * compQOp q rest f₂ t)) z :=
      iterate_qDerivMulId_congr_of_pow hq0 (k - 1) hz fun j _ ↦
        ih (mul_ne_zero hz (pow_ne_zero j hq0))
    rw [hcongr, iterate_qDerivMulId_sub_mul hq0 (k - 1) _ _ hz]

private lemma compQBlockOp_succ_eq {q : ℝ} (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) :
    compQBlockOp q (k + 1) f = compQBlockOp q k (fun t ↦ t * QCalculus.qDeriv q f t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [compQBlockOp_def, compQBlockOp_def, Nat.succ_add_sub_one, Nat.succ_sub_one,
    Function.iterate_succ_apply]
  congr 1
  rw [qDerivMulId_def]

private lemma compQOp_split_pair_nil {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (G : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    compQOp q [a, b + 1] G z - q * compQOp q [a + 1, b] G z = compQOp q [a, b] G z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let H : ℝ → ℝ := compQBlockOp q m.succ G
  have h0 : compQOp q [a, m.succ] G z = compQOp q [a] H z := by
    simp only [compQOp_cons, compQOp_nil, H]
  have h1 : compQOp q [a, m.succ + 1] G z = compQOp q [a] (qDerivMulId q H) z := by
    rw [compQOp_cons, compQOp_cons, compQOp_nil, compQBlockOp_add_two, compQOp_cons, compQOp_nil]
  have h2 : compQOp q [a + 1, m.succ] G z =
      compQOp q [a] (fun t ↦ t * QCalculus.qDeriv q H t) z := by
    rw [compQOp_cons, compQOp_cons, compQOp_nil, compQBlockOp_succ_eq a ha H, compQOp_cons,
      compQOp_nil]
  rw [h1, h2, h0, ← compQOp_sub_mul hq0 [a] _ _ hz]
  exact compQOp_congr_nz hq0 [a] (fun t ht ↦ qDerivMulId_sub_mul_qDeriv' hq1 ht H) hz

/-- Operator commutation for adjacent composition parts: subtracting `q` times the `(a + 1, b)`
operator from the `(a, b + 1)` operator yields the `(a, b)` operator away from zero. -/
theorem compQOp_split_pair {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (xs : List ℕ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (G : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    compQOp q (xs ++ [a, b + 1]) G z - q * compQOp q (xs ++ [a + 1, b]) G z =
      compQOp q (xs ++ [a, b]) G z := by
  rw [compQOp_append, compQOp_append, compQOp_append, ← compQOp_sub_mul hq0 xs _ _ hz]
  exact compQOp_congr_nz hq0 xs (fun t ht ↦ compQOp_split_pair_nil hq0 hq1 ha hb G ht) hz

/-- Leftmost operator commutation for prepending a unit block versus incrementing the leading
positive block. -/
theorem compQOp_prepend_one {q : ℝ} (hq1 : q ≠ 1) {k : ℕ} (hk : 1 ≤ k) (rest : List ℕ)
    (G : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    compQOp q ((k + 1) :: rest) G z - q * z * compQOp q (1 :: k :: rest) G z =
      compQOp q (k :: rest) G z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [compQOp_cons, compQOp_cons, compQBlockOp_add_two, compQBlockOp_one,
    ← compQOp_cons q m.succ rest G]
  exact qDerivMulId_sub_mul_qDeriv hq1 hz (compQOp q (m.succ :: rest) G)

private lemma qDeriv_inv_one_sub_eq_qDerivMulId {q t : ℝ} (ht : t ≠ 0) (ht1 : t ≠ 1)
    (hqt1 : q * t ≠ 1) :
    QCalculus.qDeriv q (fun u ↦ (1 - u)⁻¹) t = qDerivMulId q (fun u ↦ (1 - u)⁻¹) t := by
  rw [qDerivMulId_apply, QCalculus.qDeriv_of_ne_zero ht, QCalculus.qDeriv_of_ne_zero ht]
  congr 1
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have h2 : 1 - q * t ≠ 0 := sub_ne_zero.mpr hqt1.symm
  rw [mul_comm q t] at h2 ⊢; field_simp; ring

private lemma ne_one_of_qPochhammer_ne_zero {z q : ℝ} {n m : ℕ}
    (hP : QAnalogue.qPochhammer z q n ≠ 0) (hm : m < n) : z * q ^ m ≠ 1 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff] at hP
  exact fun h ↦ hP m (Finset.mem_range.mpr hm) (by rw [h, sub_self])

private lemma compQOp_append_one_of_qPochhammer {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (xs : List ℕ) (hxs : ∀ b ∈ xs, 1 ≤ b) {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z ≠ 0)
    (hP : QAnalogue.qPochhammer z q (xs.sum + k + 2) ≠ 0) :
    compQOp q (xs ++ [k, 1]) (fun t ↦ (1 - t)⁻¹) z -
        q * compQOp q (xs ++ [k + 1]) (fun t ↦ (1 - t)⁻¹) z =
      compQOp q (xs ++ [k]) (fun t ↦ (1 - t)⁻¹) z := by
  have h1 : compQOp q (xs ++ [k, 1]) (fun t ↦ (1 - t)⁻¹) z =
      compQOp q (xs ++ [k]) (QCalculus.qDeriv q (fun t ↦ (1 - t)⁻¹)) z := by
    rw [show xs ++ [k, 1] = (xs ++ [k]) ++ [1] by simp, compQOp_append, compQOp_cons,
      compQOp_nil, compQBlockOp_one]
  have h2 : compQOp q (xs ++ [k + 1]) (fun t ↦ (1 - t)⁻¹) z =
      compQOp q (xs ++ [k]) (fun t ↦ t * QCalculus.qDeriv q (fun u ↦ (1 - u)⁻¹) t) z := by
    rw [compQOp_append, compQOp_append, compQOp_cons, compQOp_nil, compQOp_cons, compQOp_nil,
      compQBlockOp_succ_eq k hk (fun t ↦ (1 - t)⁻¹)]
  rw [h1, h2, ← compQOp_sub_mul hq0 (xs ++ [k]) _ _ hz]
  refine compQOp_congr_of_pow hq0 (xs ++ [k]) ?_ hz fun j hj ↦ ?_
  · intro b hb; rw [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl <;> [exact hxs b hb; exact hk]
  · have hsum : (xs ++ [k]).sum = xs.sum + k := by simp
    have hzj : z * q ^ j ≠ 0 := mul_ne_zero hz (pow_ne_zero j hq0)
    have hqt1 : q * (z * q ^ j) ≠ 1 := by
      have h := ne_one_of_qPochhammer_ne_zero hP (by omega : j + 1 < xs.sum + k + 2)
      rwa [pow_succ', ← mul_assoc, mul_comm z q, mul_assoc] at h
    nth_rw 1 [qDeriv_inv_one_sub_eq_qDerivMulId hzj (ne_one_of_qPochhammer_ne_zero hP (by omega))
      hqt1]
    exact qDerivMulId_sub_mul_qDeriv' hq1 hzj (fun u ↦ (1 - u)⁻¹)

/-- Rightmost operator commutation for appending a unit block to `(1 - t)⁻¹` versus
incrementing the trailing positive block. -/
theorem compQOp_append_one {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (xs : List ℕ)
    (hxs : ∀ b ∈ xs, 1 ≤ b) {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z ≠ 0)
    (hzq : ∀ m : ℕ, z * q ^ m ≠ 1) :
    compQOp q (xs ++ [k, 1]) (fun t ↦ (1 - t)⁻¹) z -
        q * compQOp q (xs ++ [k + 1]) (fun t ↦ (1 - t)⁻¹) z =
      compQOp q (xs ++ [k]) (fun t ↦ (1 - t)⁻¹) z :=
  compQOp_append_one_of_qPochhammer hq0 hq1 xs hxs hk hz <| by
    rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
    exact fun m _ ↦ sub_ne_zero.mpr (hzq m).symm

private lemma qPochhammer_zero_right_succ (z : ℝ) (n : ℕ) :
    QAnalogue.qPochhammer z 0 (n + 1) = 1 - z := by
  induction n with
  | zero => simp [QAnalogue.qPochhammer_one]
  | succ n ih =>
    rw [QAnalogue.qPochhammer_succ_right, ih, zero_pow (Nat.succ_ne_zero n), mul_zero,
      sub_zero, mul_one]

private lemma qPochhammer_ne_zero_of_succ {z q : ℝ} {n : ℕ}
    (hP : QAnalogue.qPochhammer z q (n + 1) ≠ 0) : QAnalogue.qPochhammer z q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_succ_right] at hP; exact left_ne_zero_of_mul hP

/-- Relation between `wTilde` and `compQOp` away from `0` and the poles of `(z; q)_{L+2}` for
`q ≠ 1`. -/
theorem wTilde_eq_compQOp {q : ℝ} (hq1 : q ≠ 1) {L : ℕ} (σ : Composition (L + 1))
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (L + 2) ≠ 0) :
    wTilde q σ z = compQOp q σ.blocks (fun t ↦ (1 - t)⁻¹) z := by
  rw [wTilde_def, ← wRational_eq_wPoly hq1 σ hz hP, wRational_def, mul_div_cancel_left₀ _ hP]

/-- Degeneration of `wTilde` at `q = 0`. -/
theorem wTilde_zero_left {L : ℕ} (σ : Composition (L + 1)) (z : ℝ) :
    wTilde 0 σ z = (1 - z)⁻¹ := by
  rw [wTilde_def, wPoly_q_zero, Polynomial.eval_one, qPochhammer_zero_right_succ, one_div]

/-- Split-pair recurrence for `wTilde` away from zero and the poles of `(z; q)_{L+3}`. -/
theorem wTilde_sub_mul_of_split_pair {q : ℝ} (hq1 : q ≠ 1) {L : ℕ}
    (σ : Composition (L + 1)) (σ₁ σ₂ : Composition (L + 2)) (xs ys : List ℕ) (a b : ℕ)
    (hσ : σ.blocks = xs ++ [a, b] ++ ys) (hσ₁ : σ₁.blocks = xs ++ [a, b + 1] ++ ys)
    (hσ₂ : σ₂.blocks = xs ++ [a + 1, b] ++ ys)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (L + 3) ≠ 0) :
    wTilde q σ₁ z - q * wTilde q σ₂ z = wTilde q σ z := by
  by_cases hq0 : q = 0
  · subst hq0; simp [wTilde_zero_left]
  · rw [wTilde_eq_compQOp hq1 σ₁ hz hP, wTilde_eq_compQOp hq1 σ₂ hz hP,
      wTilde_eq_compQOp hq1 σ hz (qPochhammer_ne_zero_of_succ hP), hσ₁, hσ₂, hσ,
      compQOp_append q (xs ++ [a, b + 1]) ys, compQOp_append q (xs ++ [a + 1, b]) ys,
      compQOp_append q (xs ++ [a, b]) ys]
    exact compQOp_split_pair hq0 hq1 xs (σ.blocks_pos (by rw [hσ]; simp : a ∈ σ.blocks))
      (σ.blocks_pos (by rw [hσ]; simp : b ∈ σ.blocks)) _ hz

/-- Leading-block prepend recurrence for `wTilde` away from zero and the poles of
`(z; q)_{L+3}`. -/
theorem wTilde_sub_mul_of_prepend_one {q : ℝ} (hq1 : q ≠ 1) {L : ℕ}
    (σ : Composition (L + 1)) (σ₁ σ₂ : Composition (L + 2)) (k : ℕ) (rest : List ℕ)
    (hσ : σ.blocks = k :: rest) (hσ₁ : σ₁.blocks = (k + 1) :: rest)
    (hσ₂ : σ₂.blocks = 1 :: k :: rest)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (L + 3) ≠ 0) :
    wTilde q σ₁ z - q * z * wTilde q σ₂ z = wTilde q σ z := by
  by_cases hq0 : q = 0
  · subst hq0; simp [wTilde_zero_left]
  · rw [wTilde_eq_compQOp hq1 σ₁ hz hP, wTilde_eq_compQOp hq1 σ₂ hz hP,
      wTilde_eq_compQOp hq1 σ hz (qPochhammer_ne_zero_of_succ hP), hσ₁, hσ₂, hσ]
    exact compQOp_prepend_one hq1 (σ.blocks_pos (by rw [hσ]; simp : k ∈ σ.blocks)) rest _ hz

/-- Trailing-block append recurrence for `wTilde` away from zero and the poles of
`(z; q)_{L+3}`. -/
theorem wTilde_sub_mul_of_append_one {q : ℝ} (hq1 : q ≠ 1) {L : ℕ}
    (σ : Composition (L + 1)) (σ₁ σ₂ : Composition (L + 2)) (xs : List ℕ) (k : ℕ)
    (hσ : σ.blocks = xs ++ [k]) (hσ₁ : σ₁.blocks = xs ++ [k, 1])
    (hσ₂ : σ₂.blocks = xs ++ [k + 1])
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (L + 3) ≠ 0) :
    wTilde q σ₁ z - q * wTilde q σ₂ z = wTilde q σ z := by
  by_cases hq0 : q = 0
  · subst hq0; simp [wTilde_zero_left]
  · rw [wTilde_eq_compQOp hq1 σ₁ hz hP, wTilde_eq_compQOp hq1 σ₂ hz hP,
      wTilde_eq_compQOp hq1 σ hz (qPochhammer_ne_zero_of_succ hP), hσ₁, hσ₂, hσ]
    have hsum : xs.sum + k + 2 = L + 3 := by
      have h := σ.blocks_sum; rw [hσ, List.sum_append, List.sum_singleton] at h; omega
    exact compQOp_append_one_of_qPochhammer hq0 hq1 xs
      (fun b hb ↦ σ.blocks_pos (by rw [hσ]; simp [hb] : b ∈ σ.blocks))
      (σ.blocks_pos (by rw [hσ]; simp : k ∈ σ.blocks)) hz (by rwa [hsum])

end OperatorCommutation

/-! ### 2. Path blocks update lemmas and `Fin.succAbove` helper -/

section PathBlocksHelpers

private lemma heightCount_lt_min_eq_zero {N : ℕ} {γ : Fin (N + 1) → ℤ} {y : ℤ}
    (hy : y < rwPathMin γ) : heightCount γ y = 0 := by
  rw [heightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj; have := rwPathMin_le γ j; omega

private lemma heightCount_gt_max_eq_zero {N : ℕ} {γ : Fin (N + 1) → ℤ} {y : ℤ}
    (hy : rwPathMax γ < y) : heightCount γ y = 0 := by
  rw [heightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj; have := le_rwPathMax γ j; omega

private lemma pathBlocks_prepend_one_shift {N : ℕ} {γ : Fin (N + 1) → ℤ} {γ' : Fin (N + 2) → ℤ}
    (d c : ℤ) (hmin : rwPathMin γ' = d + rwPathMin γ - 1) (hmax : rwPathMax γ' = d + rwPathMax γ)
    (hc : c = d + rwPathMin γ - 1)
    (hh : ∀ y : ℤ, heightCount γ' y = heightCount γ (y - d) + if c = y then 1 else 0) :
    pathBlocks γ' = 1 :: pathBlocks γ := by
  have hmM := rwPathMin_le_rwPathMax γ
  rw [pathBlocks_def, pathBlocks_def, hmin, hmax]
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  rcases i with _ | i
  · rw [List.getElem_cons_zero, List.getElem_map, List.getElem_range, hh, Nat.cast_zero, add_zero,
      heightCount_lt_min_eq_zero (by omega), zero_add, hc]; simp only [↓reduceIte]
  · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    rw [hh, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]; congr 1; omega

private lemma pathBlocks_append_one_shift {N : ℕ} {γ : Fin (N + 1) → ℤ} {γ' : Fin (N + 2) → ℤ}
    (d c : ℤ) (hmin : rwPathMin γ' = d + rwPathMin γ) (hmax : rwPathMax γ' = d + rwPathMax γ + 1)
    (hc : c = d + rwPathMax γ + 1)
    (hh : ∀ y : ℤ, heightCount γ' y = heightCount γ (y - d) + if c = y then 1 else 0) :
    pathBlocks γ' = pathBlocks γ ++ [1] := by
  have hmM := rwPathMin_le_rwPathMax γ
  rw [pathBlocks_def, pathBlocks_def, hmin, hmax]
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  by_cases hlt : i < (rwPathMax γ - rwPathMin γ).toNat + 1
  · rw [List.getElem_append_left (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_range]
    rw [hh, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]; congr 1; omega
  · have hi_eq : i = (rwPathMax γ - rwPathMin γ).toNat + 1 := by omega
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt)]
    simp only [List.length_map, List.length_range, hi_eq, Nat.sub_self, List.getElem_singleton,
      List.getElem_map, List.getElem_range, hh]
    have heq : c = d + rwPathMin γ + (((rwPathMax γ - rwPathMin γ).toNat + 1 : ℕ) : ℤ) := by
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), heightCount_gt_max_eq_zero (by omega)]

private lemma pathBlocks_inc_at_shift {N : ℕ} {γ : Fin (N + 1) → ℤ} {γ' : Fin (N + 2) → ℤ}
    (d c : ℤ) (J : ℕ) (hmin : rwPathMin γ' = d + rwPathMin γ)
    (hmax : rwPathMax γ' = d + rwPathMax γ) (hJ : c = d + rwPathMin γ + (J : ℤ))
    (hh : ∀ y : ℤ, heightCount γ' y = heightCount γ (y - d) + if c = y then 1 else 0) :
    (pathBlocks γ').length = (pathBlocks γ).length ∧
      ∀ i : ℕ, (hi : i < (pathBlocks γ).length) →
        (pathBlocks γ')[i]'(by simp [pathBlocks_length, hmin, hmax] at hi ⊢; omega) =
          (pathBlocks γ)[i] + if i = J then 1 else 0 := by
  refine ⟨by simp [pathBlocks_length, hmin, hmax], fun i hi ↦ ?_⟩
  simp only [pathBlocks_def, hmin, List.getElem_map, List.getElem_range]
  rw [hh, show d + rwPathMin γ + (i : ℤ) - d = rwPathMin γ + (i : ℤ) by ring]; congr 1
  by_cases hi_eq : i = J
  · subst hi_eq; simp only [hJ, ↓reduceIte]
  · simp only [hi_eq, show c ≠ d + rwPathMin γ + (i : ℤ) by omega, ↓reduceIte]

private lemma list_take_pair_drop_getElem (l : List ℕ) (a b J' i : ℕ) (hJ : J' + 1 < l.length)
    (hi : i < (l.take J' ++ [a, b] ++ l.drop (J' + 2)).length) :
    (l.take J' ++ [a, b] ++ l.drop (J' + 2))[i] =
      if i < J' then l[i]'(by
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
          List.length_drop] at hi; omega)
      else if i = J' then a else if i = J' + 1 then b else l[i]'(by
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
          List.length_drop] at hi; omega) := by
  have hlen1 : (l.take J').length = J' := List.length_take_of_le (by omega)
  split_ifs with h1 h2 h3
  · rw [List.getElem_append_left (by simp [hlen1]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · subst h2; rw [List.getElem_append_left (by simp [hlen1]),
      List.getElem_append_right (by omega)]; simp [hlen1]
  · subst h3; rw [List.getElem_append_left (by simp [hlen1]),
      List.getElem_append_right (by omega)]; simp [hlen1]
  · rw [List.getElem_append_right (by simp [hlen1]; omega), List.getElem_drop]
    congr 1; simp only [List.length_append, hlen1, List.length_cons, List.length_nil]; omega

private lemma list_eq_take_pair_drop {l : List ℕ} {J' : ℕ} (hJ : J' + 1 < l.length) :
    l = l.take J' ++ [l[J'], l[J' + 1]] ++ l.drop (J' + 2) := by
  refine List.ext_getElem (by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
      List.length_drop]; omega) fun i hi1 hi2 ↦ ?_
  rw [list_take_pair_drop_getElem l (l[J']) (l[J' + 1]) J' i hJ hi2]
  split_ifs with h1 h2 h3 <;> simp_all

private lemma list_inc_pair_eq {l l₁ : List ℕ} {J' k : ℕ} (hJ : J' + 1 < l.length)
    (hlen : l₁.length = l.length) (hk : k = J' ∨ k = J' + 1)
    (h : ∀ i : ℕ, (hi : i < l.length) →
      l₁[i]'(hlen ▸ hi) = l[i] + if i = k then 1 else 0) :
    l₁ = l.take J' ++
      [l[J'] + (if k = J' then 1 else 0), l[J' + 1] + (if k = J' + 1 then 1 else 0)] ++
      l.drop (J' + 2) := by
  refine List.ext_getElem (by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
      List.length_drop]; omega) fun i hi1 hi2 ↦ ?_
  refine (h i (hlen ▸ hi1)).trans ?_
  rw [list_take_pair_drop_getElem l _ _ J' i hJ hi2]
  by_cases h1 : i < J'
  · rcases hk with rfl | rfl
    · simp [h1, h1.ne]
    · simp [h1, show i ≠ J' + 1 by omega]
  · by_cases h2 : i = J'
    · subst h2; rcases hk with rfl | rfl <;> simp
    · by_cases h3 : i = J' + 1
      · subst h3; rcases hk with rfl | rfl <;> simp [Nat.ne_of_gt (Nat.lt_succ_self _)]
      · rcases hk with rfl | rfl <;> simp [h1, h2, h3]

private lemma list_inc_head_eq {l l₁ : List ℕ} (hl : l ≠ []) (hlen : l₁.length = l.length)
    (h : ∀ i : ℕ, (hi : i < l.length) → l₁[i]'(hlen ▸ hi) = l[i] + if i = 0 then 1 else 0) :
    l₁ = (l.head hl + 1) :: l.tail := by
  have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  refine List.ext_getElem (by simp [hlen, List.length_tail]; omega) fun i hi1 hi2 ↦ ?_
  refine (h i (hlen ▸ hi1)).trans ?_
  rcases i with _ | i <;> simp [List.head_eq_getElem, List.getElem_tail]

private lemma list_inc_last_eq {l l₂ : List ℕ} (hl : l ≠ []) (hlen : l₂.length = l.length)
    (h : ∀ i : ℕ, (hi : i < l.length) →
      l₂[i]'(hlen ▸ hi) = l[i] + if i = l.length - 1 then 1 else 0) :
    l₂ = l.dropLast ++ [l.getLast hl + 1] := by
  have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  refine List.ext_getElem (by simp [hlen, List.length_dropLast]; omega) fun i hi1 hi2 ↦ ?_
  refine (h i (hlen ▸ hi1)).trans ?_
  by_cases hlt : i < l.length - 1
  · rw [List.getElem_append_left (by simpa [List.length_dropLast] using hlt),
      List.getElem_dropLast, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hlt.ne), add_zero]
  · have hi_eq : i = l.length - 1 := by omega
    rw [List.getElem_append_right (by simpa [List.length_dropLast] using Nat.le_of_not_lt hlt)]
    simp [List.length_dropLast, hi_eq, List.getLast_eq_getElem]

private lemma wTilde_sub_mul_of_inc_pair {q : ℝ} (hq1 : q ≠ 1) {N : ℕ}
    (σ : Composition (N + 1)) (σ₁ σ₂ : Composition (N + 2)) (J' : ℕ)
    (hJ : J' + 1 < σ.blocks.length)
    (hlen1 : σ₁.blocks.length = σ.blocks.length) (hlen2 : σ₂.blocks.length = σ.blocks.length)
    (h1 : ∀ i : ℕ, (hi : i < σ.blocks.length) →
      σ₁.blocks[i]'(hlen1 ▸ hi) = σ.blocks[i] + if i = J' + 1 then 1 else 0)
    (h2 : ∀ i : ℕ, (hi : i < σ.blocks.length) →
      σ₂.blocks[i]'(hlen2 ▸ hi) = σ.blocks[i] + if i = J' then 1 else 0)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (N + 3) ≠ 0) :
    wTilde q σ₁ z - q * wTilde q σ₂ z = wTilde q σ z :=
  wTilde_sub_mul_of_split_pair hq1 σ σ₁ σ₂ (σ.blocks.take J') (σ.blocks.drop (J' + 2))
    (σ.blocks[J']) (σ.blocks[J' + 1]) (list_eq_take_pair_drop hJ)
    (by simpa using list_inc_pair_eq hJ hlen1 (Or.inr rfl) h1)
    (by simpa using list_inc_pair_eq hJ hlen2 (Or.inl rfl) h2) hz hP

private lemma wTilde_sub_mul_of_inc_head {q : ℝ} (hq1 : q ≠ 1) {N : ℕ}
    (σ : Composition (N + 1)) (σ₁ σ₂ : Composition (N + 2))
    (hlen1 : σ₁.blocks.length = σ.blocks.length)
    (h1 : ∀ i : ℕ, (hi : i < σ.blocks.length) →
      σ₁.blocks[i]'(hlen1 ▸ hi) = σ.blocks[i] + if i = 0 then 1 else 0)
    (h2 : σ₂.blocks = 1 :: σ.blocks)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (N + 3) ≠ 0) :
    wTilde q σ₁ z - q * z * wTilde q σ₂ z = wTilde q σ z := by
  have hne : σ.blocks ≠ [] := fun hempty ↦ by have h := σ.blocks_sum; rw [hempty] at h; simp at h
  have hcons : σ.blocks = σ.blocks.head hne :: σ.blocks.tail := (List.cons_head_tail hne).symm
  exact wTilde_sub_mul_of_prepend_one hq1 σ σ₁ σ₂ (σ.blocks.head hne) σ.blocks.tail
    hcons (list_inc_head_eq hne hlen1 h1) (by rw [h2, ← hcons]) hz hP

private lemma wTilde_sub_mul_of_inc_last {q : ℝ} (hq1 : q ≠ 1) {N : ℕ}
    (σ : Composition (N + 1)) (σ₁ σ₂ : Composition (N + 2))
    (h1 : σ₁.blocks = σ.blocks ++ [1]) (hlen2 : σ₂.blocks.length = σ.blocks.length)
    (h2 : ∀ i : ℕ, (hi : i < σ.blocks.length) →
      σ₂.blocks[i]'(hlen2 ▸ hi) = σ.blocks[i] + if i = σ.blocks.length - 1 then 1 else 0)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (N + 3) ≠ 0) :
    wTilde q σ₁ z - q * wTilde q σ₂ z = wTilde q σ z := by
  have hne : σ.blocks ≠ [] := fun hempty ↦ by have h := σ.blocks_sum; rw [hempty] at h; simp at h
  have hsnoc : σ.blocks = σ.blocks.dropLast ++ [σ.blocks.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have h1' : σ₁.blocks = σ.blocks.dropLast ++ [σ.blocks.getLast hne, 1] := by
    rw [h1]; nth_rw 1 [hsnoc]; rw [List.append_assoc]; rfl
  exact wTilde_sub_mul_of_append_one hq1 σ σ₁ σ₂ σ.blocks.dropLast (σ.blocks.getLast hne)
    hsnoc h1' (list_inc_last_eq hne hlen2 h2) hz hP

private lemma wTilde_sub_mul_twoLayer_min {q : ℝ} (hq1 : q ≠ 1) {N : ℕ}
    (τ ξ : Config N) (τ₁ ξ₁ τ₂ ξ₂ : Config (N + 1)) (d₁ d₂ c₁ c₂ : ℤ)
    (hmin1 : rwPathMin (rwPath τ₁ ξ₁) = d₁ + rwPathMin (rwPath τ ξ))
    (hmax1 : rwPathMax (rwPath τ₁ ξ₁) = d₁ + rwPathMax (rwPath τ ξ))
    (hc1 : c₁ = d₁ + rwPathMin (rwPath τ ξ))
    (hh1 : ∀ y : ℤ, heightCount (rwPath τ₁ ξ₁) y =
      heightCount (rwPath τ ξ) (y - d₁) + if c₁ = y then 1 else 0)
    (hmin2 : rwPathMin (rwPath τ₂ ξ₂) = d₂ + rwPathMin (rwPath τ ξ) - 1)
    (hmax2 : rwPathMax (rwPath τ₂ ξ₂) = d₂ + rwPathMax (rwPath τ ξ))
    (hc2 : c₂ = d₂ + rwPathMin (rwPath τ ξ) - 1)
    (hh2 : ∀ y : ℤ, heightCount (rwPath τ₂ ξ₂) y =
      heightCount (rwPath τ ξ) (y - d₂) + if c₂ = y then 1 else 0)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (N + 3) ≠ 0) :
    wTilde q (twoLayerComposition τ₁ ξ₁) z - q * z * wTilde q (twoLayerComposition τ₂ ξ₂) z =
      wTilde q (twoLayerComposition τ ξ) z := by
  have hσ := twoLayerComposition_blocks τ ξ
  have hσ₁ := twoLayerComposition_blocks τ₁ ξ₁
  have hσ₂ := twoLayerComposition_blocks τ₂ ξ₂
  have hinc1 := pathBlocks_inc_at_shift d₁ c₁ 0 hmin1 hmax1 (by omega) hh1
  have hprep2 := pathBlocks_prepend_one_shift d₂ c₂ hmin2 hmax2 hc2 hh2
  refine wTilde_sub_mul_of_inc_head hq1 _ _ _ (by rw [hσ₁, hσ, hinc1.1])
    (fun i hi ↦ by simpa only [hσ₁, hσ] using hinc1.2 i (by simpa only [hσ] using hi))
    (by rw [hσ₂, hσ, hprep2]) hz hP

private lemma wTilde_sub_mul_twoLayer_ge_min {q : ℝ} (hq1 : q ≠ 1) {N : ℕ}
    (τ ξ : Config N) (τ₁ ξ₁ τ₂ ξ₂ : Config (N + 1)) (d₁ d₂ c₁ c₂ : ℤ)
    (hx_ge : rwPathMin (rwPath τ ξ) ≤ c₂ - d₂) (hx_le : c₂ - d₂ ≤ rwPathMax (rwPath τ ξ))
    (hc_rel : c₁ - d₁ = c₂ - d₂ + 1)
    (hmin1 : rwPathMin (rwPath τ₁ ξ₁) = d₁ + rwPathMin (rwPath τ ξ))
    (hmax1 : rwPathMax (rwPath τ₁ ξ₁) = d₁ + max (rwPathMax (rwPath τ ξ)) (c₁ - d₁))
    (hh1 : ∀ y : ℤ, heightCount (rwPath τ₁ ξ₁) y =
      heightCount (rwPath τ ξ) (y - d₁) + if c₁ = y then 1 else 0)
    (hmin2 : rwPathMin (rwPath τ₂ ξ₂) = d₂ + rwPathMin (rwPath τ ξ))
    (hmax2 : rwPathMax (rwPath τ₂ ξ₂) = d₂ + rwPathMax (rwPath τ ξ))
    (hh2 : ∀ y : ℤ, heightCount (rwPath τ₂ ξ₂) y =
      heightCount (rwPath τ ξ) (y - d₂) + if c₂ = y then 1 else 0)
    {z : ℝ} (hz : z ≠ 0) (hP : QAnalogue.qPochhammer z q (N + 3) ≠ 0) :
    wTilde q (twoLayerComposition τ₁ ξ₁) z - q * wTilde q (twoLayerComposition τ₂ ξ₂) z =
      wTilde q (twoLayerComposition τ ξ) z := by
  have hσ := twoLayerComposition_blocks τ ξ
  have hσ₁ := twoLayerComposition_blocks τ₁ ξ₁
  have hσ₂ := twoLayerComposition_blocks τ₂ ξ₂
  let J : ℕ := (c₂ - d₂ - rwPathMin (rwPath τ ξ)).toNat
  have hinc2 := pathBlocks_inc_at_shift d₂ c₂ J hmin2 hmax2 (by omega) hh2
  have hl2 : (twoLayerComposition τ₂ ξ₂).blocks.length =
      (twoLayerComposition τ ξ).blocks.length := by rw [hσ₂, hσ, hinc2.1]
  rcases lt_or_eq_of_le hx_le with hlt | heq
  · have hinc1 := pathBlocks_inc_at_shift d₁ c₁ (J + 1) hmin1
      (by rw [hmax1]; omega) (by omega) hh1
    have hJ : J + 1 < (twoLayerComposition τ ξ).blocks.length := by
      rw [hσ, pathBlocks_length]; omega
    refine wTilde_sub_mul_of_inc_pair hq1 _ _ _ J hJ (by rw [hσ₁, hσ, hinc1.1]) hl2
      (fun i hi ↦ by simpa only [hσ₁, hσ] using hinc1.2 i (by simpa only [hσ] using hi))
      (fun i hi ↦ by simpa only [hσ₂, hσ] using hinc2.2 i (by simpa only [hσ] using hi)) hz hP
  · have happ1 := pathBlocks_append_one_shift d₁ c₁ hmin1 (by rw [hmax1]; omega) (by omega) hh1
    have hJ_last : J = (twoLayerComposition τ ξ).blocks.length - 1 := by
      rw [hσ, pathBlocks_length]; omega
    refine wTilde_sub_mul_of_inc_last hq1 _ _ _ (by rw [hσ₁, hσ, happ1]) hl2
      (fun i hi ↦ ?_) hz hP
    have h := hinc2.2 i (by simpa only [hσ] using hi); rw [hJ_last] at h
    simpa only [hσ₂, hσ] using h

private lemma stats_of_succAbove {N : ℕ} {γ' : Fin (N + 2) → ℤ} {γ : Fin (N + 1) → ℤ}
    (p : Fin (N + 2)) (h : ∀ k : Fin (N + 1), γ' (p.succAbove k) = γ k) :
    (∀ y : ℤ, heightCount γ' y = heightCount γ y + if γ' p = y then 1 else 0) ∧
      rwPathMin γ' = min (rwPathMin γ) (γ' p) ∧
      rwPathMax γ' = max (rwPathMax γ) (γ' p) := by
  refine ⟨fun y ↦ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [heightCount_def, heightCount_def, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succAbove (fun j ↦ if γ' j = y then 1 else 0) p]
    simp only [h]; omega
  · obtain ⟨k, hk⟩ := exists_rwPathMin γ
    refine le_min ?_ (rwPathMin_le γ' p)
    rw [← hk, ← h k]; exact rwPathMin_le γ' (p.succAbove k)
  · obtain ⟨j, hj⟩ := exists_rwPathMin γ'; rw [← hj]
    rcases eq_or_ne j p with rfl | hne
    · exact min_le_right _ _
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [h k]; exact (min_le_left _ _).trans (rwPathMin_le γ k)
  · obtain ⟨j, hj⟩ := exists_rwPathMax γ'; rw [← hj]
    rcases eq_or_ne j p with rfl | hne
    · exact le_max_right _ _
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [h k]; exact (le_rwPathMax γ k).trans (le_max_left _ _)
  · obtain ⟨k, hk⟩ := exists_rwPathMax γ
    refine max_le ?_ (le_rwPathMax γ' p)
    rw [← hk, ← h k]; exact le_rwPathMax γ' (p.succAbove k)

end PathBlocksHelpers

/-! ### 3. Polynomial continuation and `twoLayerWeight`/`twoLayerTildeWeight` bridges -/

section PolynomialContinuation

private lemma qPochhammer_ne_zero_of_abs_lt_one {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz : |z| < 1) (n : ℕ) : QAnalogue.qPochhammer z q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro k _ hk
  have hlt : |z * q ^ k| < 1 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right (abs_nonneg z) (pow_le_one₀ hq0 hq1.le)).trans_lt hz
  rw [(sub_eq_zero.mp hk).symm, abs_one] at hlt; exact lt_irrefl 1 hlt

private lemma poly_eq_zero_of_inj_roots {P : ℝ[X]} (f : ℕ → ℝ) (hf : Function.Injective f)
    (h : ∀ n : ℕ, P.eval (f n) = 0) : P = 0 := by
  by_contra hP
  have hsub : Finset.image f (Finset.range (P.roots.card + 1)) ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Finset.mem_image] at hx; obtain ⟨n, _, rfl⟩ := hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (h n))
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_range] at hcard1
  have := Multiset.toFinset_card_le P.roots; omega

private lemma poly_extend_two_vars (F : ℝ → ℝ → ℝ)
    (h_poly_b : ∀ a : ℝ, ∃ P : ℝ[X], ∀ b : ℝ, P.eval b = F a b)
    (h_poly_a : ∀ b : ℝ, ∃ Q : ℝ[X], ∀ a : ℝ, Q.eval a = F a b)
    (h_pos : ∀ a b : ℝ, 0 < a → 0 < b → a * b < 1 → F a b = 0) :
    ∀ a b : ℝ, F a b = 0 := by
  have h_pos_a : ∀ a b : ℝ, 0 < a → F a b = 0 := fun a b ha ↦ by
    obtain ⟨P, hP⟩ := h_poly_b a
    let f : ℕ → ℝ := fun n ↦ (a * ((n : ℝ) + 2))⁻¹
    have hfinj : Function.Injective f := fun m n hmn ↦
      Nat.cast_injective (add_right_cancel (mul_left_cancel₀ ha.ne' (inv_injective hmn)))
    have hP0 : P = 0 := poly_eq_zero_of_inj_roots f hfinj fun n ↦ (hP _).trans <|
      h_pos a (f n) ha (inv_pos.mpr (mul_pos ha (by positivity))) <| by
        have h1 : a * f n = ((n : ℝ) + 2)⁻¹ := by dsimp [f]; field_simp
        rw [h1]; exact inv_lt_one_of_one_lt₀ (by linarith)
    rw [← hP b, hP0, Polynomial.eval_zero]
  intro a b
  obtain ⟨Q, hQ⟩ := h_poly_a b
  have hQ0 : Q = 0 := poly_eq_zero_of_inj_roots (fun n : ℕ ↦ (n : ℝ) + 1)
    (fun m n hmn ↦ Nat.cast_injective (add_right_cancel hmn)) fun n ↦
    (hQ _).trans (h_pos_a ((n : ℝ) + 1) b (by positivity))
  rw [← hQ a, hQ0, Polynomial.eval_zero]

private lemma exists_poly_right_twoLayerWeight (q a : ℝ) {L : ℕ} (τ ξ : Config L) :
    ∃ P : ℝ[X], ∀ b : ℝ, P.eval b = twoLayerWeight q a b τ ξ := by
  refine ⟨Polynomial.C (a ^ (-rwPathMin (rwPath τ ξ)).toNat) *
    Polynomial.X ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat *
    (wPoly q (twoLayerComposition τ ξ)).comp (Polynomial.C a * Polynomial.X), fun b ↦ ?_⟩
  simp [twoLayerWeight_def]

private lemma exists_poly_left_twoLayerWeight (q b : ℝ) {L : ℕ} (τ ξ : Config L) :
    ∃ Q : ℝ[X], ∀ a : ℝ, Q.eval a = twoLayerWeight q a b τ ξ := by
  refine ⟨Polynomial.X ^ (-rwPathMin (rwPath τ ξ)).toNat *
    Polynomial.C (b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat) *
    (wPoly q (twoLayerComposition τ ξ)).comp (Polynomial.X * Polynomial.C b), fun a ↦ ?_⟩
  simp [twoLayerWeight_def, mul_comm b a]

private lemma weight_sub_of_tilde_sub {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) {L : ℕ} {w₁ w₂ w₃ c₁ c₂ : ℝ}
    (ht : (QAnalogue.qPochhammer (a * b) q 2 / QAnalogue.qPochhammer (a * b) q (L + 3)) * w₁ -
        c₁ * ((QAnalogue.qPochhammer (a * b) q 2 /
          QAnalogue.qPochhammer (a * b) q (L + 3)) * w₂) =
      c₂ * ((QAnalogue.qPochhammer (a * b) q 2 /
        QAnalogue.qPochhammer (a * b) q (L + 2)) * w₃)) :
    w₁ - c₁ * w₂ - c₂ * (1 - a * b * q ^ (L + 2)) * w₃ = 0 := by
  have hab_abs : |a * b| < 1 := abs_lt.mpr ⟨by nlinarith, hab⟩
  have hP2 := qPochhammer_ne_zero_of_abs_lt_one hq0 hq1 hab_abs 2
  have hP3 := qPochhammer_ne_zero_of_abs_lt_one hq0 hq1 hab_abs (L + 3)
  have hP2' := qPochhammer_ne_zero_of_succ hP3
  have hfac : 1 - a * b * q ^ (L + 2) ≠ 0 := by
    rw [QAnalogue.qPochhammer_succ_right] at hP3; exact right_ne_zero_of_mul hP3
  rw [QAnalogue.qPochhammer_succ_right (a * b) q (L + 2)] at ht
  field_simp at ht; linarith

private lemma tilde_sub_of_weight_sub {q a b : ℝ} {L : ℕ}
    (hP : QAnalogue.qPochhammer (a * b) q (L + 3) ≠ 0) {w₁ w₂ w₃ c₁ c₂ : ℝ}
    (hw : w₁ - c₁ * w₂ = c₂ * (1 - a * b * q ^ (L + 2)) * w₃) :
    (QAnalogue.qPochhammer (a * b) q 2 / QAnalogue.qPochhammer (a * b) q (L + 3)) * w₁ -
        c₁ * ((QAnalogue.qPochhammer (a * b) q 2 /
          QAnalogue.qPochhammer (a * b) q (L + 3)) * w₂) =
      c₂ * ((QAnalogue.qPochhammer (a * b) q 2 /
        QAnalogue.qPochhammer (a * b) q (L + 2)) * w₃) := by
  have hP2 := qPochhammer_ne_zero_of_succ hP
  have hfac : 1 - a * b * q ^ (L + 2) ≠ 0 := by
    rw [QAnalogue.qPochhammer_succ_right] at hP; exact right_ne_zero_of_mul hP
  rw [QAnalogue.qPochhammer_succ_right (a * b) q (L + 2)]
  field_simp
  linear_combination QAnalogue.qPochhammer (a * b) q 2 * hw

private lemma twoLayerWeight_poly_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {M N : ℕ}
    (hMN : M = N + 1) (τ₁ ξ₁ τ₂ ξ₂ : Config M) (τ₃ ξ₃ : Config N) (c₁ c₂ : ℝ → ℝ → ℝ)
    (hc1b : ∀ x : ℝ, ∃ P : ℝ[X], ∀ y : ℝ, P.eval y = c₁ x y)
    (hc1a : ∀ y : ℝ, ∃ Q : ℝ[X], ∀ x : ℝ, Q.eval x = c₁ x y)
    (hc2b : ∀ x : ℝ, ∃ P : ℝ[X], ∀ y : ℝ, P.eval y = c₂ x y)
    (hc2a : ∀ y : ℝ, ∃ Q : ℝ[X], ∀ x : ℝ, Q.eval x = c₂ x y)
    (hpos : ∀ x y : ℝ, 0 < x → 0 < y → x * y < 1 →
      twoLayerTildeWeight q x y τ₁ ξ₁ - c₁ x y * twoLayerTildeWeight q x y τ₂ ξ₂ =
        c₂ x y * twoLayerTildeWeight q x y τ₃ ξ₃) (a b : ℝ) :
    twoLayerWeight q a b τ₁ ξ₁ - c₁ a b * twoLayerWeight q a b τ₂ ξ₂ =
      c₂ a b * (1 - a * b * q ^ (N + 2)) * twoLayerWeight q a b τ₃ ξ₃ := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ twoLayerWeight q x y τ₁ ξ₁ -
    c₁ x y * twoLayerWeight q x y τ₂ ξ₂ -
    c₂ x y * (1 - x * y * q ^ (N + 2)) * twoLayerWeight q x y τ₃ ξ₃
  suffices hF : ∀ x y : ℝ, F x y = 0 from sub_eq_zero.mp (hF a b)
  refine poly_extend_two_vars F (fun x ↦ ?_) (fun y ↦ ?_) (fun x y hx hy hxy ↦ ?_)
  · obtain ⟨P₁, hP₁⟩ := exists_poly_right_twoLayerWeight q x τ₁ ξ₁
    obtain ⟨P₂, hP₂⟩ := exists_poly_right_twoLayerWeight q x τ₂ ξ₂
    obtain ⟨P₃, hP₃⟩ := exists_poly_right_twoLayerWeight q x τ₃ ξ₃
    obtain ⟨C₁, hC₁⟩ := hc1b x; obtain ⟨C₂, hC₂⟩ := hc2b x
    refine ⟨P₁ - C₁ * P₂ - C₂ * (1 - Polynomial.C (x * q ^ (N + 2)) * Polynomial.X) * P₃,
      fun y ↦ ?_⟩
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, hP₁ y, hP₂ y, hP₃ y, hC₁ y, hC₂ y]; ring
  · obtain ⟨Q₁, hQ₁⟩ := exists_poly_left_twoLayerWeight q y τ₁ ξ₁
    obtain ⟨Q₂, hQ₂⟩ := exists_poly_left_twoLayerWeight q y τ₂ ξ₂
    obtain ⟨Q₃, hQ₃⟩ := exists_poly_left_twoLayerWeight q y τ₃ ξ₃
    obtain ⟨C₁, hC₁⟩ := hc1a y; obtain ⟨C₂, hC₂⟩ := hc2a y
    refine ⟨Q₁ - C₁ * Q₂ - C₂ * (1 - Polynomial.C (y * q ^ (N + 2)) * Polynomial.X) * Q₃,
      fun x ↦ ?_⟩
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, hQ₁ x, hQ₂ x, hQ₃ x, hC₁ x, hC₂ x]; ring
  · have ht := hpos x y hx hy hxy
    have hM : M + 2 = N + 3 := by omega
    rw [twoLayerTildeWeight_def, twoLayerTildeWeight_def, twoLayerTildeWeight_def, hM] at ht
    exact weight_sub_of_tilde_sub hq0 hq1 hx hy hxy ht

end PolynomialContinuation

/-! ### 4. Left boundary identities (`Fin.cons`) -/

section LeftBoundary

/-- Left-prepended random walk path at index `0`. -/
theorem rwPath_cons_zero {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ) 0 = 0 := rwPath_zero _ _

/-- Left-prepended random walk path at successor index `k.succ`. -/
theorem rwPath_cons_succ {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) (k : Fin (L + 1)) :
    rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ) k.succ =
      (bitInt τ' - bitInt ξ') + rwPath τ ξ k := by
  rw [rwPath_apply, rwPath_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero,
    Fin.cons_succ, Nat.succ_lt_succ_iff]

/-- Full vector formula for the left-prepended random walk path. -/
theorem rwPath_cons {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ) =
      Fin.cons 0 (fun k ↦ (bitInt τ' - bitInt ξ') + rwPath τ ξ k) := by
  ext j; exact Fin.cases (by simp) (fun k ↦ by simp [rwPath_cons_succ]) j

/-- Minimum of a left-prepended random walk path. -/
theorem rwPathMin_cons {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPathMin (rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ)) =
      min 0 ((bitInt τ' - bitInt ξ') + rwPathMin (rwPath τ ξ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_rwPathMin (rwPath τ ξ)
    refine le_min ((rwPathMin_le _ 0).trans_eq (rwPath_zero _ _)) ?_
    rw [← hk, ← rwPath_cons_succ τ' ξ' τ ξ k]; exact rwPathMin_le _ k.succ
  · obtain ⟨j, hj⟩ := exists_rwPathMin (rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ))
    rw [← hj]; refine Fin.cases (by simp) (fun k ↦ ?_) j
    rw [rwPath_cons_succ]
    exact (min_le_right _ _).trans (Int.add_le_add_left (rwPathMin_le _ k) _)

/-- Maximum of a left-prepended random walk path. -/
theorem rwPathMax_cons {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPathMax (rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ)) =
      max 0 ((bitInt τ' - bitInt ξ') + rwPathMax (rwPath τ ξ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := exists_rwPathMax (rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ))
    rw [← hj]; refine Fin.cases (by simp) (fun k ↦ ?_) j
    rw [rwPath_cons_succ]
    exact (Int.add_le_add_left (le_rwPathMax _ k) _).trans (le_max_right _ _)
  · obtain ⟨k, hk⟩ := exists_rwPathMax (rwPath τ ξ)
    refine max_le ((rwPath_zero _ _).symm.trans_le (le_rwPathMax _ 0)) ?_
    rw [← hk, ← rwPath_cons_succ τ' ξ' τ ξ k]; exact le_rwPathMax _ k.succ

/-- Height-count recurrence under left prepending. -/
theorem heightCount_cons {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) (y : ℤ) :
    heightCount (rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ)) y =
      heightCount (rwPath τ ξ) (y - (bitInt τ' - bitInt ξ')) + if (0 : ℤ) = y then 1 else 0 := by
  rw [heightCount_def, heightCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ, rwPath_cons_zero]
  have hsum : ∑ k : Fin (L + 1),
      (if rwPath (Fin.cons τ' τ) (Fin.cons ξ' ξ) k.succ = y then 1 else 0) =
      ∑ k : Fin (L + 1), (if rwPath τ ξ k = y - (bitInt τ' - bitInt ξ') then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [rwPath_cons_succ]
      by_cases h : rwPath τ ξ k = y - (bitInt τ' - bitInt ξ')
      · simp [h]
      · simp [h, show bitInt τ' - bitInt ξ' + rwPath τ ξ k ≠ y by omega]
  rw [hsum, add_comm]

/-- Left-prepended boundary factor for `τ' = false`. -/
theorem twoLayerBoundaryFactor_cons_false (a b : ℝ) {L : ℕ} (ξ' : Bool) (τ ξ : Config L) :
    twoLayerBoundaryFactor a b (Fin.cons false τ) (Fin.cons ξ' ξ) =
      a ^ (if ξ' then 1 else 0) * twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_cons,
    show Fin.last (L + 1) = (Fin.last L).succ by rfl, rwPath_cons_succ]
  have hm := rwPathMin_nonpos τ ξ; have hme := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  cases ξ'
  · simp [min_eq_right hm]
  · simp only [bitInt_false, bitInt_true, zero_sub, ↓reduceIte, pow_one]
    have hmin : min 0 (-1 + rwPathMin (rwPath τ ξ)) = -1 + rwPathMin (rwPath τ ξ) := by omega
    rw [hmin, show (-(-1 + rwPathMin (rwPath τ ξ))).toNat = (-rwPathMin (rwPath τ ξ)).toNat + 1 by
      omega, show (-1 + rwPath τ ξ (Fin.last L) - (-1 + rwPathMin (rwPath τ ξ))).toNat =
      (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat by omega, pow_succ']; ring

/-- Left-prepended boundary factor for `τ' = true` and `ξ' = true`. -/
theorem twoLayerBoundaryFactor_cons_true_true (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerBoundaryFactor a b (Fin.cons true τ) (Fin.cons true ξ) =
      twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_cons,
    show Fin.last (L + 1) = (Fin.last L).succ by rfl, rwPath_cons_succ]
  simp [min_eq_right (rwPathMin_nonpos τ ξ)]

/-- Left-prepended boundary factor for `τ' = true` and `ξ' = false` when `min(γ) < 0`. -/
theorem twoLayerBoundaryFactor_cons_true_false_of_min_neg (a b : ℝ) {L : ℕ} (τ ξ : Config L)
    (hm : rwPathMin (rwPath τ ξ) < 0) :
    a * twoLayerBoundaryFactor a b (Fin.cons true τ) (Fin.cons false ξ) =
      twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_cons,
    show Fin.last (L + 1) = (Fin.last L).succ by rfl, rwPath_cons_succ]
  simp only [bitInt_true, bitInt_false, sub_zero]
  have hme := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  have hmin : min 0 (1 + rwPathMin (rwPath τ ξ)) = 1 + rwPathMin (rwPath τ ξ) := by omega
  rw [hmin, show (-rwPathMin (rwPath τ ξ)).toNat = (-(1 + rwPathMin (rwPath τ ξ))).toNat + 1 by
    omega, show (1 + rwPath τ ξ (Fin.last L) - (1 + rwPathMin (rwPath τ ξ))).toNat =
    (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat by omega, pow_succ']; ring

/-- Left-prepended boundary factor for `τ' = true` and `ξ' = false` when `min(γ) = 0`. -/
theorem twoLayerBoundaryFactor_cons_true_false_of_min_zero (a b : ℝ) {L : ℕ} (τ ξ : Config L)
    (hm : rwPathMin (rwPath τ ξ) = 0) :
    twoLayerBoundaryFactor a b (Fin.cons true τ) (Fin.cons false ξ) =
      b * twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_cons,
    show Fin.last (L + 1) = (Fin.last L).succ by rfl, rwPath_cons_succ]
  simp only [bitInt_true, bitInt_false, sub_zero, hm, add_zero]
  have he : 0 ≤ rwPath τ ξ (Fin.last L) := by
    simpa [hm] using rwPathMin_le (rwPath τ ξ) (Fin.last L)
  have hm0 : min (0 : ℤ) 1 = 0 := by decide
  rw [hm0, neg_zero, Int.toNat_zero, pow_zero, one_mul, sub_zero,
    show (1 + rwPath τ ξ (Fin.last L)).toNat = (rwPath τ ξ (Fin.last L)).toNat + 1 by omega,
    pow_succ']; ring

private lemma twoLayerTildeWeight_left_eq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {L : ℕ} (ξ' : Bool) (τ ξ : Config L) :
    twoLayerTildeWeight q a b (Fin.cons false τ) (Fin.cons ξ' ξ) -
        q * a * twoLayerTildeWeight q a b (Fin.cons true τ) (Fin.cons ξ' ξ) =
      a ^ (if ξ' then 1 else 0) * twoLayerTildeWeight q a b τ ξ := by
  have hz : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hP := qPochhammer_ne_zero_of_abs_lt_one hq0 hq1 (abs_lt.mpr ⟨by nlinarith, hab⟩) (L + 3)
  rw [twoLayerTildeWeight_eq_qPochhammer_mul, twoLayerTildeWeight_eq_qPochhammer_mul,
    twoLayerTildeWeight_eq_qPochhammer_mul]
  have hm0 := rwPathMin_nonpos τ ξ; have hM0 := rwPathMax_nonneg τ ξ
  cases ξ'
  · have hbf0 := twoLayerBoundaryFactor_cons_false a b false τ ξ
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul] at hbf0 ⊢
    rcases lt_or_eq_of_le hm0 with hm_neg | hm_zero
    · have hbf1 := twoLayerBoundaryFactor_cons_true_false_of_min_neg a b τ ξ hm_neg
      have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne τ ξ
        (Fin.cons false τ) (Fin.cons false ξ) (Fin.cons true τ) (Fin.cons false ξ)
        0 1 0 0 (by omega) (by omega) rfl
        (by rw [rwPathMin_cons, bitInt_false, sub_self, zero_add, min_eq_right hm0])
        (by rw [rwPathMax_cons, bitInt_false, sub_self, zero_add]; omega)
        (fun y ↦ by rw [heightCount_cons, bitInt_false, sub_self, sub_zero])
        (by rw [rwPathMin_cons, bitInt_true, bitInt_false, sub_zero]; omega)
        (by rw [rwPathMax_cons, bitInt_true, bitInt_false, sub_zero]; omega)
        (fun y ↦ by rw [heightCount_cons, bitInt_true, bitInt_false, sub_zero]) hz hP
      rw [hbf0]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 * twoLayerBoundaryFactor a b τ ξ) *
        hw - (QAnalogue.qPochhammer (a * b) q 2 * q *
          wTilde q (twoLayerComposition (Fin.cons true τ) (Fin.cons false ξ)) (a * b)) * hbf1
    · have hbf1 := twoLayerBoundaryFactor_cons_true_false_of_min_zero a b τ ξ hm_zero
      have hw := wTilde_sub_mul_twoLayer_min hq1.ne τ ξ
        (Fin.cons false τ) (Fin.cons false ξ) (Fin.cons true τ) (Fin.cons false ξ) 0 1 0 0
        (by rw [rwPathMin_cons, bitInt_false, sub_self, zero_add, min_eq_right hm0])
        (by rw [rwPathMax_cons, bitInt_false, sub_self, zero_add, max_eq_right hM0])
        (by omega) (fun y ↦ by rw [heightCount_cons, bitInt_false, sub_self, sub_zero])
        (by rw [rwPathMin_cons, bitInt_true, bitInt_false, sub_zero, hm_zero]; omega)
        (by rw [rwPathMax_cons, bitInt_true, bitInt_false, sub_zero]; omega)
        (by omega) (fun y ↦ by rw [heightCount_cons, bitInt_true, bitInt_false, sub_zero]) hz hP
      rw [hbf0, hbf1]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 * twoLayerBoundaryFactor a b τ ξ) * hw
  · have hbf0 := twoLayerBoundaryFactor_cons_false a b true τ ξ
    have hbf1 := twoLayerBoundaryFactor_cons_true_true a b τ ξ
    simp only [↓reduceIte, pow_one] at hbf0 ⊢
    have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne τ ξ
      (Fin.cons false τ) (Fin.cons true ξ) (Fin.cons true τ) (Fin.cons true ξ)
      (-1) 0 0 0 hm0 hM0 rfl
      (by rw [rwPathMin_cons, bitInt_false, bitInt_true, zero_sub]; omega)
      (by rw [rwPathMax_cons, bitInt_false, bitInt_true, zero_sub]; omega)
      (fun y ↦ by rw [heightCount_cons, bitInt_false, bitInt_true, zero_sub])
      (by rw [rwPathMin_cons, bitInt_true, sub_self, zero_add, min_eq_right hm0])
      (by rw [rwPathMax_cons, bitInt_true, sub_self, zero_add, max_eq_right hM0])
      (fun y ↦ by rw [heightCount_cons, bitInt_true, sub_self, sub_zero]) hz hP
    rw [hbf0, hbf1]
    linear_combination (a * QAnalogue.qPochhammer (a * b) q 2 *
      twoLayerBoundaryFactor a b τ ξ) * hw

/-- Polynomial left-boundary identity for `twoLayerWeight` valid for all real parameters
`a, b`. -/
theorem twoLayerWeight_left_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℝ) {L : ℕ}
    (ξ' : Bool) (τ ξ : Config L) :
    twoLayerWeight q a b (Fin.cons false τ) (Fin.cons ξ' ξ) -
        q * a * twoLayerWeight q a b (Fin.cons true τ) (Fin.cons ξ' ξ) =
      a ^ (if ξ' then 1 else 0) * (1 - a * b * q ^ (L + 2)) * twoLayerWeight q a b τ ξ :=
  twoLayerWeight_poly_step hq0 hq1 rfl (Fin.cons false τ) (Fin.cons ξ' ξ)
    (Fin.cons true τ) (Fin.cons ξ' ξ) τ ξ (fun x _ ↦ q * x) (fun x _ ↦ x ^ (if ξ' then 1 else 0))
    (fun x ↦ ⟨Polynomial.C (q * x), fun _ ↦ by simp⟩)
    (fun _ ↦ ⟨Polynomial.C q * Polynomial.X, fun _ ↦ by simp⟩)
    (fun x ↦ ⟨Polynomial.C (x ^ (if ξ' then 1 else 0)), fun _ ↦ by simp⟩)
    (fun _ ↦ ⟨Polynomial.X ^ (if ξ' then 1 else 0), fun _ ↦ by cases ξ' <;> simp⟩)
    (fun _ _ hx hy hxy ↦ twoLayerTildeWeight_left_eq_pos hq0 hq1 hx hy hxy ξ' τ ξ) a b

/-- Left-boundary recurrence equation for `twoLayerTildeWeight` away from poles. -/
theorem twoLayerTildeWeight_left_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} {L : ℕ} (hP : QAnalogue.qPochhammer (a * b) q (L + 3) ≠ 0)
    (ξ' : Bool) (τ ξ : Config L) :
    twoLayerTildeWeight q a b (Fin.cons false τ) (Fin.cons ξ' ξ) -
        q * a * twoLayerTildeWeight q a b (Fin.cons true τ) (Fin.cons ξ' ξ) =
      a ^ (if ξ' then 1 else 0) * twoLayerTildeWeight q a b τ ξ := by
  rw [twoLayerTildeWeight_def, twoLayerTildeWeight_def, twoLayerTildeWeight_def,
    show L + 1 + 2 = L + 3 by omega]
  exact tilde_sub_of_weight_sub hP (twoLayerWeight_left_eq hq0 hq1 a b ξ' τ ξ)

end LeftBoundary

/-! ### 5. Right boundary identities (`Fin.snoc`) -/

section RightBoundary

/-- Right-appended random walk path at embedded prefix indices `k.castSucc`. -/
theorem rwPath_snoc_castSucc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) (k : Fin (L + 1)) :
    rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ') k.castSucc = rwPath τ ξ k := by
  rw [rwPath_apply, rwPath_apply, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc]
  simp [Nat.not_lt.mpr (Nat.le_of_lt_succ k.isLt)]

/-- Right-appended random walk path at the final index `Fin.last (L + 1)`. -/
theorem rwPath_snoc_last {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ') (Fin.last (L + 1)) =
      rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ') := by
  rw [show Fin.last (L + 1) = (Fin.last L).succ by rfl, rwPath_succ,
    rwPath_snoc_castSucc, Fin.snoc_last, Fin.snoc_last]

/-- Full vector formula for the right-appended random walk path. -/
theorem rwPath_snoc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ') =
      Fin.snoc (rwPath τ ξ) (rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ')) := by
  ext j
  exact Fin.lastCases (by simp [rwPath_snoc_last]) (fun k ↦ by simp [rwPath_snoc_castSucc]) j

private lemma stats_snoc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    (∀ y : ℤ, heightCount (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) y =
        heightCount (rwPath τ ξ) y +
          if rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ') = y then 1 else 0) ∧
      rwPathMin (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) =
        min (rwPathMin (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ')) ∧
      rwPathMax (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) =
        max (rwPathMax (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ')) := by
  have h := stats_of_succAbove (γ' := rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ'))
    (γ := rwPath τ ξ) (Fin.last (L + 1)) fun k ↦ by rw [Fin.succAbove_last, rwPath_snoc_castSucc]
  simpa [rwPath_snoc_last] using h

/-- Height-count recurrence under right appending. -/
theorem heightCount_snoc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) (y : ℤ) :
    heightCount (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) y =
      heightCount (rwPath τ ξ) y +
        if rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ') = y then 1 else 0 :=
  (stats_snoc τ' ξ' τ ξ).1 y

/-- Minimum of a right-appended random walk path. -/
theorem rwPathMin_snoc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPathMin (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) =
      min (rwPathMin (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ')) :=
  (stats_snoc τ' ξ' τ ξ).2.1

/-- Maximum of a right-appended random walk path. -/
theorem rwPathMax_snoc {L : ℕ} (τ' ξ' : Bool) (τ ξ : Config L) :
    rwPathMax (rwPath (Fin.snoc τ τ') (Fin.snoc ξ ξ')) =
      max (rwPathMax (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + (bitInt τ' - bitInt ξ')) :=
  (stats_snoc τ' ξ' τ ξ).2.2

/-- Right-appended boundary factor for `τ' = true`. -/
theorem twoLayerBoundaryFactor_snoc_true (a b : ℝ) {L : ℕ} (ξ' : Bool) (τ ξ : Config L) :
    twoLayerBoundaryFactor a b (Fin.snoc τ true) (Fin.snoc ξ ξ') =
      b ^ (if ξ' then 0 else 1) * twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_snoc, rwPath_snoc_last]
  have hme := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  cases ξ'
  · simp only [bitInt_true, bitInt_false, sub_zero, Bool.false_eq_true, ↓reduceIte, pow_one]
    have hmin : min (rwPathMin (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + 1) =
        rwPathMin (rwPath τ ξ) := by omega
    rw [hmin, show (rwPath τ ξ (Fin.last L) + 1 - rwPathMin (rwPath τ ξ)).toNat =
      (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat + 1 by omega, pow_succ']; ring
  · simp [min_eq_left hme]

/-- Right-appended boundary factor for `τ' = false` and `ξ' = false`. -/
theorem twoLayerBoundaryFactor_snoc_false_false (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerBoundaryFactor a b (Fin.snoc τ false) (Fin.snoc ξ false) =
      twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_snoc, rwPath_snoc_last]
  simp [min_eq_left (rwPathMin_le (rwPath τ ξ) (Fin.last L))]

/-- Right-appended boundary factor for `τ' = false` and `ξ' = true` when `min(γ) < γ_L`. -/
theorem twoLayerBoundaryFactor_snoc_false_true_of_min_lt (a b : ℝ) {L : ℕ} (τ ξ : Config L)
    (hme : rwPathMin (rwPath τ ξ) < rwPath τ ξ (Fin.last L)) :
    b * twoLayerBoundaryFactor a b (Fin.snoc τ false) (Fin.snoc ξ true) =
      twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_snoc, rwPath_snoc_last]
  simp only [bitInt_false, bitInt_true, zero_sub]
  have hmin : min (rwPathMin (rwPath τ ξ)) (rwPath τ ξ (Fin.last L) + -1) =
      rwPathMin (rwPath τ ξ) := by omega
  rw [hmin, show (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat =
    (rwPath τ ξ (Fin.last L) + -1 - rwPathMin (rwPath τ ξ)).toNat + 1 by omega, pow_succ']; ring

/-- Right-appended boundary factor for `τ' = false` and `ξ' = true` when `min(γ) = γ_L`. -/
theorem twoLayerBoundaryFactor_snoc_false_true_of_min_eq (a b : ℝ) {L : ℕ} (τ ξ : Config L)
    (hme : rwPathMin (rwPath τ ξ) = rwPath τ ξ (Fin.last L)) :
    twoLayerBoundaryFactor a b (Fin.snoc τ false) (Fin.snoc ξ true) =
      a * twoLayerBoundaryFactor a b τ ξ := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, rwPathMin_snoc, rwPath_snoc_last]
  simp only [bitInt_false, bitInt_true, zero_sub, ← hme]
  have hmin : min (rwPathMin (rwPath τ ξ)) (rwPathMin (rwPath τ ξ) + -1) =
      rwPathMin (rwPath τ ξ) + -1 := by omega
  have hm0 := rwPathMin_nonpos τ ξ
  simp only [hmin, sub_self, Int.toNat_zero, pow_zero, mul_one]
  rw [show (-(rwPathMin (rwPath τ ξ) + -1)).toNat = (-rwPathMin (rwPath τ ξ)).toNat + 1 by omega,
    pow_succ']

private lemma twoLayerTildeWeight_right_eq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {L : ℕ} (ξ' : Bool) (τ ξ : Config L) :
    twoLayerTildeWeight q a b (Fin.snoc τ true) (Fin.snoc ξ ξ') -
        q * b * twoLayerTildeWeight q a b (Fin.snoc τ false) (Fin.snoc ξ ξ') =
      b ^ (if ξ' then 0 else 1) * twoLayerTildeWeight q a b τ ξ := by
  have hz : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hP := qPochhammer_ne_zero_of_abs_lt_one hq0 hq1 (abs_lt.mpr ⟨by nlinarith, hab⟩) (L + 3)
  rw [twoLayerTildeWeight_eq_qPochhammer_mul, twoLayerTildeWeight_eq_qPochhammer_mul,
    twoLayerTildeWeight_eq_qPochhammer_mul]
  have hme := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  have heM := le_rwPathMax (rwPath τ ξ) (Fin.last L)
  cases ξ'
  · have hbf1 := twoLayerBoundaryFactor_snoc_true a b false τ ξ
    have hbf0 := twoLayerBoundaryFactor_snoc_false_false a b τ ξ
    simp only [Bool.false_eq_true, ↓reduceIte, pow_one] at hbf1 ⊢
    have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne τ ξ
      (Fin.snoc τ true) (Fin.snoc ξ false) (Fin.snoc τ false) (Fin.snoc ξ false)
      0 0 (rwPath τ ξ (Fin.last L) + 1) (rwPath τ ξ (Fin.last L)) (by omega) (by omega) (by omega)
      (by rw [rwPathMin_snoc, bitInt_true, bitInt_false, sub_zero]; omega)
      (by rw [rwPathMax_snoc, bitInt_true, bitInt_false, sub_zero]; omega)
      (fun y ↦ by rw [heightCount_snoc, bitInt_true, bitInt_false, sub_zero, sub_zero])
      (by rw [rwPathMin_snoc, bitInt_false, sub_self, add_zero, zero_add, min_eq_left hme])
      (by rw [rwPathMax_snoc, bitInt_false, sub_self, add_zero, zero_add, max_eq_left heM])
      (fun y ↦ by rw [heightCount_snoc, bitInt_false, sub_self, add_zero, sub_zero]) hz hP
    rw [hbf1, hbf0]
    linear_combination (b * QAnalogue.qPochhammer (a * b) q 2 *
      twoLayerBoundaryFactor a b τ ξ) * hw
  · have hbf1 := twoLayerBoundaryFactor_snoc_true a b true τ ξ
    simp only [↓reduceIte, pow_zero, one_mul] at hbf1 ⊢
    rcases lt_or_eq_of_le hme with hm_lt | hm_eq
    · have hbf0 := twoLayerBoundaryFactor_snoc_false_true_of_min_lt a b τ ξ hm_lt
      have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne τ ξ
        (Fin.snoc τ true) (Fin.snoc ξ true) (Fin.snoc τ false) (Fin.snoc ξ true)
        0 0 (rwPath τ ξ (Fin.last L)) (rwPath τ ξ (Fin.last L) - 1) (by omega)
        (by omega) (by omega)
        (by rw [rwPathMin_snoc, bitInt_true, sub_self, add_zero, zero_add, min_eq_left hme])
        (by
          rw [rwPathMax_snoc, bitInt_true, sub_self, add_zero, zero_add, max_eq_left heM]
          omega)
        (fun y ↦ by rw [heightCount_snoc, bitInt_true, sub_self, add_zero, sub_zero])
        (by rw [rwPathMin_snoc, bitInt_false, bitInt_true, zero_sub]; omega)
        (by rw [rwPathMax_snoc, bitInt_false, bitInt_true, zero_sub]; omega)
        (fun y ↦ by rw [heightCount_snoc, bitInt_false, bitInt_true, zero_sub, sub_zero]; rfl)
        hz hP
      rw [hbf1]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 * twoLayerBoundaryFactor a b τ ξ) *
        hw - (QAnalogue.qPochhammer (a * b) q 2 * q *
          wTilde q (twoLayerComposition (Fin.snoc τ false) (Fin.snoc ξ true)) (a * b)) * hbf0
    · have hbf0 := twoLayerBoundaryFactor_snoc_false_true_of_min_eq a b τ ξ hm_eq
      have hw := wTilde_sub_mul_twoLayer_min hq1.ne τ ξ
        (Fin.snoc τ true) (Fin.snoc ξ true) (Fin.snoc τ false) (Fin.snoc ξ true)
        0 0 (rwPath τ ξ (Fin.last L)) (rwPath τ ξ (Fin.last L) - 1)
        (by rw [rwPathMin_snoc, bitInt_true, sub_self, add_zero, zero_add, min_eq_left hme])
        (by rw [rwPathMax_snoc, bitInt_true, sub_self, add_zero, zero_add, max_eq_left heM])
        (by omega) (fun y ↦ by rw [heightCount_snoc, bitInt_true, sub_self, add_zero, sub_zero])
        (by rw [rwPathMin_snoc, bitInt_false, bitInt_true, zero_sub, ← hm_eq]; omega)
        (by rw [rwPathMax_snoc, bitInt_false, bitInt_true, zero_sub]; omega)
        (by omega) (fun y ↦ by
          rw [heightCount_snoc, bitInt_false, bitInt_true, zero_sub, sub_zero]; rfl) hz hP
      rw [hbf1, hbf0]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 * twoLayerBoundaryFactor a b τ ξ) * hw

/-- Polynomial right-boundary identity for `twoLayerWeight` valid for all real parameters
`a, b`. -/
theorem twoLayerWeight_right_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℝ) {L : ℕ}
    (ξ' : Bool) (τ ξ : Config L) :
    twoLayerWeight q a b (Fin.snoc τ true) (Fin.snoc ξ ξ') -
        q * b * twoLayerWeight q a b (Fin.snoc τ false) (Fin.snoc ξ ξ') =
      b ^ (if ξ' then 0 else 1) * (1 - a * b * q ^ (L + 2)) * twoLayerWeight q a b τ ξ :=
  twoLayerWeight_poly_step hq0 hq1 rfl (Fin.snoc τ true) (Fin.snoc ξ ξ')
    (Fin.snoc τ false) (Fin.snoc ξ ξ') τ ξ (fun _ y ↦ q * y) (fun _ y ↦ y ^ (if ξ' then 0 else 1))
    (fun _ ↦ ⟨Polynomial.C q * Polynomial.X, fun _ ↦ by simp⟩)
    (fun y ↦ ⟨Polynomial.C (q * y), fun _ ↦ by simp⟩)
    (fun _ ↦ ⟨Polynomial.X ^ (if ξ' then 0 else 1), fun _ ↦ by cases ξ' <;> simp⟩)
    (fun y ↦ ⟨Polynomial.C (y ^ (if ξ' then 0 else 1)), fun _ ↦ by simp⟩)
    (fun _ _ hx hy hxy ↦ twoLayerTildeWeight_right_eq_pos hq0 hq1 hx hy hxy ξ' τ ξ) a b

/-- Right-boundary recurrence equation for `twoLayerTildeWeight` away from poles. -/
theorem twoLayerTildeWeight_right_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} {L : ℕ} (hP : QAnalogue.qPochhammer (a * b) q (L + 3) ≠ 0)
    (ξ' : Bool) (τ ξ : Config L) :
    twoLayerTildeWeight q a b (Fin.snoc τ true) (Fin.snoc ξ ξ') -
        q * b * twoLayerTildeWeight q a b (Fin.snoc τ false) (Fin.snoc ξ ξ') =
      b ^ (if ξ' then 0 else 1) * twoLayerTildeWeight q a b τ ξ := by
  rw [twoLayerTildeWeight_def, twoLayerTildeWeight_def, twoLayerTildeWeight_def,
    show L + 1 + 2 = L + 3 by omega]
  exact tilde_sub_of_weight_sub hP (twoLayerWeight_right_eq hq0 hq1 a b ξ' τ ξ)

end RightBoundary

/-! ### 6. Bulk splice identities (`Fin.append`) and Theorem 2 -/

section BulkSplice

/-- Random walk path of an appended configuration at prefix indices `≤ L₁`. -/
theorem rwPath_append_castLE {L₁ M : ℕ} (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config M)
    (i : Fin (L₁ + 1)) :
    rwPath (Fin.append τ₁ τ₂) (Fin.append ξ₁ ξ₂) (Fin.castLE (by omega) i) = rwPath τ₁ ξ₁ i := by
  rw [rwPath_apply, rwPath_apply, Fin.sum_univ_add,
    show (∑ j : Fin M, if ((Fin.natAdd L₁ j : Fin (L₁ + M)) : ℕ) <
        (Fin.castLE (by omega) i : Fin (L₁ + M + 1)) then
        bitInt (Fin.append τ₁ τ₂ (Fin.natAdd L₁ j)) -
          bitInt (Fin.append ξ₁ ξ₂ (Fin.natAdd L₁ j)) else 0) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [Fin.val_castLE, Fin.val_natAdd]; exact ite_eq_right_iff.mpr fun h ↦ by omega,
    add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_left]

/-- Random walk path of an appended configuration at suffix indices `L₁ + r`. -/
theorem rwPath_append_natAdd {L₁ M : ℕ} (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config M)
    (r : Fin (M + 1)) :
    rwPath (Fin.append τ₁ τ₂) (Fin.append ξ₁ ξ₂) ⟨L₁ + r, by omega⟩ =
      rwPath τ₁ ξ₁ (Fin.last L₁) + rwPath τ₂ ξ₂ r := by
  rw [rwPath_apply, rwPath_apply, rwPath_apply, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.append_left, j.isLt, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right L₁ r)]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]

private lemma bitInt_not (b : Bool) : bitInt (!b) = 1 - bitInt b := by cases b <;> simp

private lemma bulk_succAbove_eq {L₁ L₂ : ℕ} (τ' τ'' ξ' ξ'' : Bool)
    (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) (hτ : bitInt τ' + bitInt τ'' = 1) :
    ∀ k : Fin (L₁ + (L₂ + 1) + 1),
      rwPath (Fin.append τ₁ (Fin.cons τ' (Fin.cons τ'' τ₂)))
          (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))
          ((⟨L₁ + 1, by omega⟩ : Fin (L₁ + (L₂ + 2) + 1)).succAbove k) =
        rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) k := by
  intro k
  let p : Fin (L₁ + (L₂ + 2) + 1) := ⟨L₁ + 1, by omega⟩
  by_cases hlt : (k : ℕ) ≤ L₁
  · rw [Fin.succAbove_of_castSucc_lt p k (Fin.lt_def.mpr (by simp [p]; omega)),
      show k.castSucc = Fin.castLE (by omega) (⟨k, by omega⟩ : Fin (L₁ + 1)) from Fin.ext rfl,
      rwPath_append_castLE]
    conv_rhs => rw [show k = Fin.castLE (by omega) (⟨k, by omega⟩ : Fin (L₁ + 1)) from
      Fin.ext rfl, rwPath_append_castLE]
  · rw [Fin.succAbove_of_le_castSucc p k (Fin.le_def.mpr (by simp [p]; omega))]
    have hk := k.isLt
    let s : Fin (L₂ + 1) := ⟨(k : ℕ) - (L₁ + 1), by omega⟩
    have hs : (k : ℕ) = L₁ + 1 + s := by simp [s]; omega
    rw [← show (⟨L₁ + (s.succ.succ : ℕ), by omega⟩ : Fin (L₁ + (L₂ + 2) + 1)) = k.succ from
        Fin.ext (by simp [hs]; omega), rwPath_append_natAdd]
    conv_rhs => rw [← show (⟨L₁ + (s.succ : ℕ), by omega⟩ : Fin (L₁ + (L₂ + 1) + 1)) = k from
        Fin.ext (by simp [hs]; omega), rwPath_append_natAdd]
    congr 1; rw [rwPath_cons_succ, rwPath_cons_succ, rwPath_cons_succ, bitInt_not]; omega

private lemma bulk_mid {L₁ L₂ : ℕ} (τ' τ'' ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁)
    (τ₂ ξ₂ : Config L₂) :
    rwPath (Fin.append τ₁ (Fin.cons τ' (Fin.cons τ'' τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) ⟨L₁ + 1, by omega⟩ =
      rwPath τ₁ ξ₁ (Fin.last L₁) + (bitInt τ' - bitInt ξ') := by
  have h := rwPath_append_natAdd τ₁ ξ₁ (Fin.cons τ' (Fin.cons τ'' τ₂))
    (Fin.cons ξ' (Fin.cons ξ'' ξ₂)) (1 : Fin (L₂ + 3))
  rw [show (⟨L₁ + (1 : Fin (L₂ + 3)), by omega⟩ : Fin (L₁ + (L₂ + 2) + 1)) = ⟨L₁ + 1, by omega⟩
    from Fin.ext rfl] at h
  rw [h, show (1 : Fin (L₂ + 3)) = (0 : Fin (L₂ + 2)).succ by rfl, rwPath_cons_succ, rwPath_zero,
    add_zero]

private lemma bulk_last_eq {L₁ L₂ : ℕ} (τ' τ'' ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁)
    (τ₂ ξ₂ : Config L₂) (hτ : bitInt τ' + bitInt τ'' = 1) :
    rwPath (Fin.append τ₁ (Fin.cons τ' (Fin.cons τ'' τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) (Fin.last (L₁ + (L₂ + 2))) =
      rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) (Fin.last (L₁ + (L₂ + 1))) := by
  have hp : (⟨L₁ + 1, by omega⟩ : Fin (L₁ + (L₂ + 2) + 1)).succAbove (Fin.last (L₁ + (L₂ + 1))) =
      Fin.last (L₁ + (L₂ + 2)) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]; exact Fin.ext (by simp; omega)
  rw [← hp]; exact bulk_succAbove_eq τ' τ'' ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ hτ (Fin.last (L₁ + (L₂ + 1)))

private lemma stats_bulk {L₁ L₂ : ℕ} (τ' τ'' ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁)
    (τ₂ ξ₂ : Config L₂) (hτ : bitInt τ' + bitInt τ'' = 1) :
    let γ_b := rwPath (Fin.append τ₁ (Fin.cons τ' (Fin.cons τ'' τ₂)))
      (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))
    let γ_r := rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂))
    let c := rwPath τ₁ ξ₁ (Fin.last L₁) + (bitInt τ' - bitInt ξ')
    (∀ y : ℤ, heightCount γ_b y = heightCount γ_r y + if c = y then 1 else 0) ∧
      rwPathMin γ_b = min (rwPathMin γ_r) c ∧ rwPathMax γ_b = max (rwPathMax γ_r) c := by
  simpa [bulk_mid] using stats_of_succAbove (⟨L₁ + 1, by omega⟩ : Fin (L₁ + (L₂ + 2) + 1))
    (bulk_succAbove_eq τ' τ'' ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ hτ)

private lemma bulk_rwPath_eq {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    rwPath τ₁ ξ₁ (Fin.last L₁) =
      rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂))
        ⟨L₁, by omega⟩ := by
  rw [show (⟨L₁, by omega⟩ : Fin (L₁ + (L₂ + 1) + 1)) = Fin.castLE (by omega) (Fin.last L₁)
    from Fin.ext rfl, rwPath_append_castLE]

private lemma bulk_min_le {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    rwPathMin (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) ≤
      rwPath τ₁ ξ₁ (Fin.last L₁) := by
  rw [bulk_rwPath_eq ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂]; exact rwPathMin_le _ _

private lemma bulk_le_max {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    rwPath τ₁ ξ₁ (Fin.last L₁) ≤
      rwPathMax
        (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) := by
  rw [bulk_rwPath_eq ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂]; exact le_rwPathMax _ _

/-- Height-count recurrence for the `(1, 0)` bulk splice. -/
theorem heightCount_bulk_10 {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂)
    (y : ℤ) :
    heightCount (rwPath (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))) y =
      heightCount (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) y +
        if rwPath τ₁ ξ₁ (Fin.last L₁) + (1 - bitInt ξ') = y then 1 else 0 := by
  simpa [bitInt_true] using (stats_bulk true false ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)).1 y

/-- Height-count recurrence for the `(0, 1)` bulk splice. -/
theorem heightCount_bulk_01 {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂)
    (y : ℤ) :
    heightCount (rwPath (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))) y =
      heightCount (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) y +
        if rwPath τ₁ ξ₁ (Fin.last L₁) - bitInt ξ' = y then 1 else 0 := by
  simpa [bitInt_false, zero_sub, sub_eq_add_neg] using
    (stats_bulk false true ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)).1 y

/-- Bulk boundary factor for the `(1, 0)` splice (equals the target boundary factor in all
cases). -/
theorem twoLayerBoundaryFactor_bulk_10 (a b : ℝ) {L₁ L₂ : ℕ} (ξ' ξ'' : Bool)
    (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  have hmin : rwPathMin (rwPath (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
      (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))) =
      rwPathMin (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) := by
    rw [(stats_bulk true false ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)).2.1, bitInt_true]
    have := bulk_min_le ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂
    exact min_eq_left (by cases ξ' <;> simp <;> omega)
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, hmin,
    bulk_last_eq true false ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)]

/-- Bulk boundary factor for the `(0, 1)` splice in the generic regime (`min(γ_rhs) < γ_{L₁}` or
`ξ' = false`). -/
theorem twoLayerBoundaryFactor_bulk_01_generic (a b : ℝ) {L₁ L₂ : ℕ} (ξ' ξ'' : Bool)
    (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂)
    (hgen : rwPathMin (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) ≤
      rwPath τ₁ ξ₁ (Fin.last L₁) - bitInt ξ') :
    twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  have hmin : rwPathMin (rwPath (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
      (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))) =
      rwPathMin (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) := by
    rw [(stats_bulk false true ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)).2.1, bitInt_false, zero_sub]
    exact min_eq_left (by omega)
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def, hmin,
    bulk_last_eq false true ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)]

/-- Bulk boundary factor for the `(0, 1)` splice in the exceptional regime (`ξ' = true` and
`min(γ_rhs) = γ_{L₁}`). -/
theorem twoLayerBoundaryFactor_bulk_01_exceptional (a b : ℝ) {L₁ L₂ : ℕ} (ξ'' : Bool)
    (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂)
    (hexc : rwPathMin (rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons true ξ₂))) =
      rwPath τ₁ ξ₁ (Fin.last L₁)) :
    twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂))) =
      (a * b) * twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons true ξ₂)) := by
  rw [twoLayerBoundaryFactor_def, twoLayerBoundaryFactor_def,
    bulk_last_eq false true true ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)]
  set γ_rhs := rwPath (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons true ξ₂))
  have hmin : rwPathMin (rwPath (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
      (Fin.append ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂)))) = rwPathMin γ_rhs - 1 := by
    rw [(stats_bulk false true true ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)).2.1, bitInt_false, bitInt_true,
      zero_sub, hexc]; omega
  have hm0 : rwPathMin γ_rhs ≤ 0 := rwPathMin_nonpos _ _
  have hme := rwPathMin_le γ_rhs (Fin.last (L₁ + (L₂ + 1)))
  rw [hmin, show (-(rwPathMin γ_rhs - 1)).toNat = (-rwPathMin γ_rhs).toNat + 1 by omega,
    show (γ_rhs (Fin.last (L₁ + (L₂ + 1))) - (rwPathMin γ_rhs - 1)).toNat =
      (γ_rhs (Fin.last (L₁ + (L₂ + 1))) - rwPathMin γ_rhs).toNat + 1 by omega,
    pow_succ', pow_succ']; ring

private lemma twoLayerTildeWeight_bulk_eq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1)
    {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) -
      q * twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  have hz : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hP := qPochhammer_ne_zero_of_abs_lt_one hq0 hq1 (abs_lt.mpr ⟨by nlinarith, hab⟩)
    (L₁ + (L₂ + 1) + 3)
  have hm_le := bulk_min_le ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂; have hM_ge := bulk_le_max ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂
  have hs10 := stats_bulk true false ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)
  have hs01 := stats_bulk false true ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ (by simp)
  rw [twoLayerTildeWeight_eq_qPochhammer_mul, twoLayerTildeWeight_eq_qPochhammer_mul,
    twoLayerTildeWeight_eq_qPochhammer_mul]
  have hbf10 := twoLayerBoundaryFactor_bulk_10 a b ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂
  cases ξ'
  · have hbf01 := twoLayerBoundaryFactor_bulk_01_generic a b false ξ'' τ₁ ξ₁ τ₂ ξ₂
      (by simpa [bitInt_false] using hm_le)
    have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne
      (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons false ξ₂))
      (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons true (Fin.cons false τ₂)))
      (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons false (Fin.cons ξ'' ξ₂)))
      (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons false (Fin.cons true τ₂)))
      (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons false (Fin.cons ξ'' ξ₂)))
      0 0 (rwPath τ₁ ξ₁ (Fin.last L₁) + 1) (rwPath τ₁ ξ₁ (Fin.last L₁))
      (by omega) (by omega) (by omega)
      (by
        rw [hs10.2.1, bitInt_true, bitInt_false, sub_zero, zero_add]
        exact min_eq_left (by omega))
      (by rw [hs10.2.2, bitInt_true, bitInt_false, sub_zero, zero_add]; omega)
      (fun y ↦ by simpa [bitInt_true, bitInt_false, sub_zero] using hs10.1 y)
      (by rw [hs01.2.1, bitInt_false, sub_self, add_zero, zero_add]; exact min_eq_left hm_le)
      (by rw [hs01.2.2, bitInt_false, sub_self, add_zero, zero_add]; exact max_eq_left hM_ge)
      (fun y ↦ by simpa [bitInt_false, sub_self, add_zero, sub_zero] using hs01.1 y) hz hP
    rw [hbf10, hbf01]
    linear_combination (QAnalogue.qPochhammer (a * b) q 2 *
      twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons false ξ₂))) * hw
  · rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
    · have hbf01 := twoLayerBoundaryFactor_bulk_01_generic a b true ξ'' τ₁ ξ₁ τ₂ ξ₂
        (by simp only [bitInt_true]; omega)
      have hw := wTilde_sub_mul_twoLayer_ge_min hq1.ne
        (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons true ξ₂))
        (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂)))
        0 0 (rwPath τ₁ ξ₁ (Fin.last L₁)) (rwPath τ₁ ξ₁ (Fin.last L₁) - 1)
        (by omega) (by omega) (by omega)
        (by rw [hs10.2.1, bitInt_true, sub_self, add_zero, zero_add]; exact min_eq_left hm_le)
        (by rw [hs10.2.2, bitInt_true, sub_self, add_zero, zero_add]; omega)
        (fun y ↦ by simpa [bitInt_true, sub_self] using hs10.1 y)
        (by rw [hs01.2.1, bitInt_false, bitInt_true, zero_sub, zero_add]
            exact min_eq_left (by omega))
        (by rw [hs01.2.2, bitInt_false, bitInt_true, zero_sub, zero_add]
            exact max_eq_left (by omega))
        (fun y ↦ by
          simpa [bitInt_false, bitInt_true, zero_sub, ← sub_eq_add_neg] using hs01.1 y) hz hP
      rw [hbf10, hbf01]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 *
        twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
          (Fin.append ξ₁ (Fin.cons true ξ₂))) * hw
    · have hbf01 := twoLayerBoundaryFactor_bulk_01_exceptional a b ξ'' τ₁ ξ₁ τ₂ ξ₂ hm_eq
      have hw := wTilde_sub_mul_twoLayer_min hq1.ne
        (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons true ξ₂))
        (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append (m := L₁) (n := L₂ + 2) ξ₁ (Fin.cons true (Fin.cons ξ'' ξ₂)))
        0 0 (rwPath τ₁ ξ₁ (Fin.last L₁)) (rwPath τ₁ ξ₁ (Fin.last L₁) - 1)
        (by rw [hs10.2.1, bitInt_true, sub_self, add_zero, zero_add]; exact min_eq_left hm_le)
        (by rw [hs10.2.2, bitInt_true, sub_self, add_zero, zero_add]; exact max_eq_left hM_ge)
        (by omega) (fun y ↦ by simpa [bitInt_true, sub_self] using hs10.1 y)
        (by rw [hs01.2.1, bitInt_false, bitInt_true, zero_sub, zero_add, ← hm_eq]; omega)
        (by rw [hs01.2.2, bitInt_false, bitInt_true, zero_sub, zero_add]
            exact max_eq_left (by omega))
        (by omega) (fun y ↦ by
          simpa [bitInt_false, bitInt_true, zero_sub, ← sub_eq_add_neg] using hs01.1 y) hz hP
      rw [hbf10, hbf01]
      linear_combination (QAnalogue.qPochhammer (a * b) q 2 *
        twoLayerBoundaryFactor a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
          (Fin.append ξ₁ (Fin.cons true ξ₂))) * hw

/-- Polynomial bulk identity for `twoLayerWeight` valid for all real parameters `a, b`. -/
theorem twoLayerWeight_bulk_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℝ) {L₁ L₂ : ℕ}
    (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    twoLayerWeight q a b (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) -
      q * twoLayerWeight q a b (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      (1 - a * b * q ^ (L₁ + L₂ + 3)) *
        twoLayerWeight q a b (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
          (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  have h := twoLayerWeight_poly_step hq0 hq1 (by omega : L₁ + (L₂ + 2) = L₁ + (L₂ + 1) + 1)
    (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
    (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))
    (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
    (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂)))
    (Fin.append τ₁ (Fin.cons (!ξ'') τ₂)) (Fin.append ξ₁ (Fin.cons ξ' ξ₂))
    (fun _ _ ↦ q) (fun _ _ ↦ 1) (fun _ ↦ ⟨Polynomial.C q, fun _ ↦ by simp⟩)
    (fun _ ↦ ⟨Polynomial.C q, fun _ ↦ by simp⟩) (fun _ ↦ ⟨1, fun _ ↦ by simp⟩)
    (fun _ ↦ ⟨1, fun _ ↦ by simp⟩) (fun _ _ hx hy hxy ↦ by
      simpa only [one_mul] using
        twoLayerTildeWeight_bulk_eq_pos hq0 hq1 hx hy hxy ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂) a b
  simpa only [one_mul, show L₁ + (L₂ + 1) + 2 = L₁ + L₂ + 3 by omega] using h

/-- Bulk recurrence equation for `twoLayerTildeWeight` away from poles. -/
theorem twoLayerTildeWeight_bulk_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℝ} {L₁ L₂ : ℕ} (hP : QAnalogue.qPochhammer (a * b) q (L₁ + L₂ + 4) ≠ 0)
    (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂) :
    twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) -
      q * twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
        (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
      twoLayerTildeWeight q a b
        (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
        (Fin.append ξ₁ (Fin.cons ξ' ξ₂)) := by
  rw [twoLayerTildeWeight_def, twoLayerTildeWeight_def, twoLayerTildeWeight_def,
    show L₁ + (L₂ + 2) + 2 = (L₁ + L₂ + 1) + 3 by omega,
    show L₁ + (L₂ + 1) + 2 = (L₁ + L₂ + 1) + 2 by omega]
  have hw := twoLayerWeight_bulk_eq hq0 hq1 a b ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂
  rw [show L₁ + L₂ + 3 = (L₁ + L₂ + 1) + 2 by omega,
    ← one_mul (1 - a * b * q ^ (L₁ + L₂ + 1 + 2))] at hw
  simpa only [one_mul] using tilde_sub_of_weight_sub (L := L₁ + L₂ + 1)
    (by rwa [show L₁ + L₂ + 1 + 3 = L₁ + L₂ + 4 by omega]) hw

/-- Boundary and bulk recurrence equations for the rescaled two-layer weight `twoLayerTildeWeight`
for all `0 ≤ q < 1` and `a * b ∉ {1, 1/q, 1/q^2, ...}`. -/
theorem theorem2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {a b : ℝ}
    (hab : ∀ k : ℕ, a * b * q ^ k ≠ 1) :
    (∀ {L : ℕ} (ξ' : Bool) (τ ξ : Config L),
      twoLayerTildeWeight q a b (Fin.cons false τ) (Fin.cons ξ' ξ) -
          q * a * twoLayerTildeWeight q a b (Fin.cons true τ) (Fin.cons ξ' ξ) =
        a ^ (if ξ' then 1 else 0) * twoLayerTildeWeight q a b τ ξ) ∧
    (∀ {L : ℕ} (ξ' : Bool) (τ ξ : Config L),
      twoLayerTildeWeight q a b (Fin.snoc τ true) (Fin.snoc ξ ξ') -
          q * b * twoLayerTildeWeight q a b (Fin.snoc τ false) (Fin.snoc ξ ξ') =
        b ^ (if ξ' then 0 else 1) * twoLayerTildeWeight q a b τ ξ) ∧
    (∀ {L₁ L₂ : ℕ} (ξ' ξ'' : Bool) (τ₁ ξ₁ : Config L₁) (τ₂ ξ₂ : Config L₂),
      twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂)))
          (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) -
        q * twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂)))
          (Fin.append ξ₁ (Fin.cons ξ' (Fin.cons ξ'' ξ₂))) =
        twoLayerTildeWeight q a b
          (Fin.append τ₁ (Fin.cons (!ξ'') τ₂))
          (Fin.append ξ₁ (Fin.cons ξ' ξ₂))) := by
  have hP : ∀ n : ℕ, QAnalogue.qPochhammer (a * b) q n ≠ 0 := fun n ↦ by
    rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ sub_ne_zero.mpr (hab k).symm
  exact ⟨fun {L} ξ' τ ξ ↦ twoLayerTildeWeight_left_eq hq0 hq1 (hP (L + 3)) ξ' τ ξ,
    fun {L} ξ' τ ξ ↦ twoLayerTildeWeight_right_eq hq0 hq1 (hP (L + 3)) ξ' τ ξ,
    fun {L₁ L₂} ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂ ↦
      twoLayerTildeWeight_bulk_eq hq0 hq1 (hP (L₁ + L₂ + 4)) ξ' ξ'' τ₁ ξ₁ τ₂ ξ₂⟩

end BulkSplice

end Papers.arxiv_2408_06535
