module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2405_12435.FirstLevel112Rec

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12435.DescentTopSeries

/-!
# Generating Functions and Kernel Solution for Catalan Words Avoiding `11-2`

This module formalizes the generating-function equations, kernel-method solutions, and explicit
iterated generating function for `11-2`-avoiding Catalan words in Section 3.4 of Toufik Mansour
and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`),
proved under standard Lean axioms:

- **Generating functions and auxiliary functions** (`m112GF`, `p112GF`, `T112`, `a112`, `b112`):
  the bivariate generating function `M(t; v) = ∑_{n ≥ 1} ∑_{a=1}^n m_n(a) v^{a-1} t^n`, the
  trivariate generating function `P(t; v, u) = ∑_{n ≥ 1} ∑_{a ≥ 1} ∑_{b=1}^a p_n(a, b) v^{a-1}
  u^{b-1} t^n`, the Motzkin root `T(t) = (1 + t - √(1 - 2t - 3t^2)) / (2t)`, and the kernel
  iteration coefficients `a(v)` and `b(v)`.
- **Functional equations** (`m112GF_func_eq`, `p112GF_func_eq`): functional equations for
  `M(t; v)` and `P(t; v, u)` derived from the recurrences for `m_n(a)` and `p_n(a, b)`.
- **Explicit kernel solutions** (`m112GF_one_eq`, `m112GF_eq`, `hasSum_m112_column`,
  `tsum_m112_column`, `p112GF_zero_eq`, `p112GF_one_step`, `hasSum_p112GF_one`, `p112GF_one_eq`):
  closed algebraic formula for `M(t; v)`, column generating functions `∑_{n ≥ j} m_n(j) t^n`, and
  the iterated series expansion of `P(t; v, 1)`.
- **Main generating function for `c_n(11-2)`** (`hasSum_c21_112`, `tsum_c21_112_eq`): explicit
  convergent real generating function for `∑_{n ≥ 1} c_n(11-2) t^n` on `(0, 1 / 32)`.

## Main declarations

- `Papers.arxiv_2405_12435.m112GF`, `Papers.arxiv_2405_12435.p112GF`
- `Papers.arxiv_2405_12435.T112`, `Papers.arxiv_2405_12435.a112`,
  `Papers.arxiv_2405_12435.b112`
- `Papers.arxiv_2405_12435.m112GF_func_eq`, `Papers.arxiv_2405_12435.p112GF_func_eq`
- `Papers.arxiv_2405_12435.m112GF_eq`, `Papers.arxiv_2405_12435.hasSum_m112_column`,
  `Papers.arxiv_2405_12435.tsum_m112_column`
- `Papers.arxiv_2405_12435.p112GF_one_step`, `Papers.arxiv_2405_12435.hasSum_p112GF_one`,
  `Papers.arxiv_2405_12435.p112GF_one_eq`
- `Papers.arxiv_2405_12435.hasSum_c21_112`, `Papers.arxiv_2405_12435.tsum_c21_112_eq`

## Source correspondence

- `main.tex`, Section 3.4 (lines 835–950):
  - Definitions of `M(t; v)` and `P(t; v, u)` (lines 835–836): `m112GF`, `p112GF`.
  - Functional equations `\label{11-2lem3}`, `\eqref{11-2lem3e1}`, `\eqref{11-2lem3e2}` (lines
    839–864): `m112GF_func_eq`, `p112GF_func_eq`.
  - Explicit kernel solutions `\label{11-2lem4}`, `\eqref{11-2lem4e1}`, `\eqref{11-2lem4e2}`,
    `\eqref{11-2lem4e3}`, `\eqref{11-2lem4e5}` (lines 868–909): `T112`, `a112`, `b112`,
    `m112GF_eq`, `p112GF_zero_eq`, `p112GF_one_step`, `hasSum_p112GF_one`, `p112GF_one_eq`.
  - Main generating function `\label{11-2th}`, `\eqref{11-2the1}` (lines 913–950):
    `hasSum_m112_column`, `tsum_m112_column`, `hasSum_c21_112`, `tsum_c21_112_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Definitions of generating functions and auxiliary algebraic quantities -/

/-- Bivariate generating function `M(t; v) = ∑_{n ≥ 1} (∑_{a=1}^n m_n(a) v^{a-1}) t^n`. -/
noncomputable def m112GF (t v : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) * t ^ (n + 1)

theorem m112GF_def (t v : ℝ) :
    m112GF t v =
      ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) * t ^ (n + 1) := by
  unfold m112GF; rfl

/-- Trivariate generating function
`P(t; v, u) = ∑_{n ≥ 1} ∑_{a ≥ 1} (∑_{b=1}^a p_n(a, b) u^{b-1}) v^{a-1} t^n`. -/
noncomputable def p112GF (t v u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (∑' a : ℕ,
      (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a) *
      t ^ (n + 1)

theorem p112GF_def (t v u : ℝ) :
    p112GF t v u =
      ∑' n : ℕ,
        (∑' a : ℕ,
          (∑ b ∈ Finset.Icc 1 (a + 1),
            (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a) *
          t ^ (n + 1) := by
  unfold p112GF; rfl

/-- Motzkin kernel root `T(t) = (1 + t - √(1 - 2t - 3t^2)) / (2t)`. -/
noncomputable def T112 (t : ℝ) : ℝ :=
  (1 + t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) / (2 * t)

theorem T112_def (t : ℝ) :
    T112 t = (1 + t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) / (2 * t) := by
  unfold T112; rfl

/-- Multiplicative iteration factor `a(v)` in the functional equation for `P(t; v, 1)`. -/
noncomputable def a112 (t v : ℝ) : ℝ :=
  ((t - v) * t ^ 3 * T112 t ^ 8) / ((1 + t) ^ 3 * (1 + t - v * T112 t ^ 2))

theorem a112_def (t v : ℝ) :
    a112 t v =
      ((t - v) * t ^ 3 * T112 t ^ 8) / ((1 + t) ^ 3 * (1 + t - v * T112 t ^ 2)) := by
  unfold a112; rfl

/-- Inhomogeneous term `b(v)` in the functional equation for `P(t; v, 1)`. -/
noncomputable def b112 (t v : ℝ) : ℝ :=
  (t * T112 t ^ 3 * (2 - T112 t)) /
    ((1 - v) * (1 + v - v * T112 t) * (1 + t - v * T112 t ^ 2))

theorem b112_def (t v : ℝ) :
    b112 t v =
      (t * T112 t ^ 3 * (2 - T112 t)) /
        ((1 - v) * (1 + v - v * T112 t) * (1 + t - v * T112 t ^ 2)) := by
  unfold b112; rfl

/-! ### Elementary series helpers and algebraic properties of `T112` -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
      by omega⟩)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1])

private def antidiagEquiv : (Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ where
  toFun p := p.2.1
  invFun xy := ⟨xy.1 + xy.2, ⟨xy, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, hxy⟩⟩ ↦ by cases Finset.mem_antidiagonal.mp hxy; rfl
  right_inv _ := rfl

private lemma tsum_antidiag_eq (h : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑' x : {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}, h x.1.1 x.1.2) =
      ∑ k ∈ Finset.range (n + 1), h k (n - k) := by
  rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ h p.1 p.2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ h]

private lemma tsum_cauchy_product {f g : ℕ → ℝ}
    (hf : Summable fun i ↦ ‖f i‖) (hg : Summable fun j ↦ ‖g j‖) :
    (∑' i, f i) * (∑' j, g j) = ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
  have hsig : Summable fun p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} ↦
      f p.2.1.1 * g p.2.1.2 :=
    antidiagEquiv.summable_iff.mpr (summable_mul_of_summable_norm hf hg)
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← antidiagEquiv.tsum_eq]
  change ∑' p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n}, f p.2.1.1 * g p.2.1.2 = _
  rw [hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun n ↦ tsum_antidiag_eq (fun x y ↦ f x * g y) n

private lemma summable_norm_cauchy_product {f g : ℕ → ℝ}
    (hf : Summable fun i ↦ ‖f i‖) (hg : Summable fun j ↦ ‖g j‖) :
    Summable fun n ↦ ‖∑ k ∈ Finset.range (n + 1), f k * g (n - k)‖ := by
  have hsig : Summable fun p : Σ n : ℕ, {x : ℕ × ℕ // x ∈ Finset.antidiagonal n} ↦
      ‖f p.2.1.1‖ * ‖g p.2.1.2‖ :=
    antidiagEquiv.summable_iff.mpr
      (hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦
    (norm_sum_le _ _).trans (by simp_rw [norm_mul]; exact le_rfl))
    (hsig.sigma.congr fun n ↦ tsum_antidiag_eq (fun x y ↦ ‖f x‖ * ‖g y‖) n)

private lemma coeff_eq_of_tsum_pow_eq {a b : ℕ → ℝ}
    (ha : Summable fun k ↦ |a k|) (hb : Summable fun k ↦ |b k|)
    (heq : ∀ v : ℝ, 0 < v → v < 1 → ∑' k, a k * v ^ k = ∑' k, b k * v ^ k) :
    ∀ k : ℕ, a k = b k := by
  let d : ℕ → ℝ := fun k ↦ a k - b k
  have hle : ∀ (x : ℝ) {v : ℝ}, 0 < v → v < 1 → ∀ k : ℕ, ‖x * v ^ k‖ ≤ |x| :=
    fun x {_} hv0 hv1 k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hv0]
      exact mul_le_of_le_one_right (abs_nonneg x) (pow_le_one₀ hv0.le hv1.le)
  have hps : ∀ {f : ℕ → ℝ}, Summable (fun k ↦ |f k|) → ∀ {v : ℝ}, 0 < v → v < 1 →
      Summable fun k ↦ f k * v ^ k :=
    fun {f} hf {_} hv0 hv1 ↦ Summable.of_norm_bounded hf (fun k ↦ hle (f k) hv0 hv1 k)
  have hd_abs : Summable fun k ↦ |d k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ abs_sub (a k) (b k)) (ha.add hb)
  have hd_zero : ∀ v : ℝ, 0 < v → v < 1 → ∑' k, d k * v ^ k = 0 := fun v hv0 hv1 ↦ by
    simp_rw [d, sub_mul]; rw [(hps ha hv0 hv1).tsum_sub (hps hb hv0 hv1), heq v hv0 hv1, sub_self]
  refine fun k ↦ sub_eq_zero.mp (Nat.strongRecOn (motive := fun k ↦ d k = 0) k fun k ih ↦ ?_)
  have htail : Summable fun m ↦ |d (m + (k + 1))| := (summable_nat_add_iff (k + 1)).mpr hd_abs
  set M : ℝ := ∑' m, |d (m + (k + 1))|
  have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ abs_nonneg _
  have hbound : ∀ v : ℝ, 0 < v → v < 1 → |d k| ≤ v * M := fun v hv0 hv1 ↦ by
    have hsplit := (hps hd_abs hv0 hv1).sum_add_tsum_nat_add (k + 1)
    rw [hd_zero v hv0 hv1, Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
      zero_add] at hsplit
    have hts : ∑' m, d (m + (k + 1)) * v ^ (m + (k + 1)) =
        v ^ (k + 1) * ∑' m, d (m + (k + 1)) * v ^ m := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring
    rw [hts, pow_succ] at hsplit
    have hdk : d k = -(v * ∑' m, d (m + (k + 1)) * v ^ m) := by
      have h0 : v ^ k * (d k + v * ∑' m, d (m + (k + 1)) * v ^ m) = 0 := by linarith
      linarith [(mul_eq_zero.mp h0).resolve_left (pow_ne_zero k hv0.ne')]
    have htv : Summable fun m ↦ ‖d (m + (k + 1)) * v ^ m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hle _ hv0 hv1 m) htail
    rw [hdk, abs_neg, abs_mul, abs_of_pos hv0]
    exact mul_le_mul_of_nonneg_left
      ((by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htv :
        |∑' m, d (m + (k + 1)) * v ^ m| ≤ ∑' m, ‖d (m + (k + 1)) * v ^ m‖).trans
          (htv.tsum_le_tsum (fun m ↦ hle _ hv0 hv1 m) htail)) hv0.le
  by_contra hne
  let v : ℝ := min (1 / 2) (|d k| / (2 * (M + 1)))
  have h1 := hbound v (lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by linarith)))
    ((min_le_left _ _).trans_lt (by norm_num))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (|d k| / (2 * (M + 1)))) hM0
  have h3 : |d k| / (2 * (M + 1)) * M < |d k| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith [abs_pos.mpr hne]
  linarith

/-- Quadratic relation `t * T(t)^2 = (1 + t) * (T(t) - 1)` for `0 < t < 1 / 8`. -/
theorem T112_sq_eq {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) :
    t * T112 t ^ 2 = (1 + t) * (T112 t - 1) := by
  set S := Real.sqrt (1 - 2 * t - 3 * t ^ 2)
  have hsq : S ^ 2 = 1 - 2 * t - 3 * t ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [T112_def]
  change t * ((1 + t - S) / (2 * t)) ^ 2 = (1 + t) * ((1 + t - S) / (2 * t) - 1)
  field_simp [ht0.ne']; linear_combination hsq

/-- Lower bound `1 + t < T(t)` for `0 < t < 1 / 8`. -/
theorem one_add_lt_T112 {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) :
    1 + t < T112 t := by
  rw [T112_def, lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * t)]
  have hsq : Real.sqrt (1 - 2 * t - 3 * t ^ 2) < 1 - t - 2 * t ^ 2 := by
    rw [Real.sqrt_lt' (by nlinarith)]
    have : 0 < 4 * t ^ 3 * (1 + t) := by positivity
    nlinarith
  linarith

/-- Upper bound `T(t) < 1 + 3 / 2 * t` for `0 < t < 1 / 8`. -/
theorem T112_lt_one_add_three_halves {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) :
    T112 t < 1 + 3 / 2 * t := by
  rw [T112_def, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * t)]
  have hsq : 1 - t - 3 * t ^ 2 < Real.sqrt (1 - 2 * t - 3 * t ^ 2) := by
    rw [Real.lt_sqrt (by nlinarith)]
    have : 0 < t ^ 2 * (2 - 6 * t - 9 * t ^ 2) := mul_pos (sq_pos_of_pos ht0) (by nlinarith)
    nlinarith
  linarith

/-- Rational identity `2t / (1 + t + √(1 - 2t - 3t^2)) = t * T(t) / (1 + t)`. -/
theorem two_mul_div_add_sqrt_eq {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 8) :
    2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2)) = t * T112 t / (1 + t) := by
  set S := Real.sqrt (1 - 2 * t - 3 * t ^ 2)
  have hsq : S ^ 2 = 1 - 2 * t - 3 * t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden1 : 1 + t + S ≠ 0 := by linarith [Real.sqrt_nonneg (1 - 2 * t - 3 * t ^ 2)]
  rw [T112_def]
  change 2 * t / (1 + t + S) = t * ((1 + t - S) / (2 * t)) / (1 + t)
  field_simp [hden1, show 1 + t ≠ 0 by linarith, ht0.ne']; linear_combination hsq

/-! ### Convergence and functional equation for `M(t; v)` -/

/-- Absolute summability of `M(t; v)` for `|t| < 1 / 16` and `|v| ≤ 2`. -/
theorem summable_norm_m112GF {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    Summable fun n : ℕ ↦
      ‖(∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) * t ^ (n + 1)‖ := by
  have hgeom : Summable fun n : ℕ ↦ (6 * |t|) ^ n * |t| :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_right |t|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
  have hsum_le : |∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)| ≤ 6 ^ n := by
    calc |∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)|
        ≤ ∑ a ∈ Finset.Icc 1 (n + 1), |(m112 (n + 1) a : ℝ) * v ^ (a - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * 2 ^ n :=
          Finset.sum_le_sum fun a ha ↦ by
            rw [Finset.mem_Icc] at ha
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
            exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (abs_nonneg v) hv (a - 1)).trans
                (pow_le_pow_right₀ (by norm_num) (by omega))) (Nat.cast_nonneg _)
      _ = (Nat.motzkin n : ℝ) * 2 ^ n := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, sum_m112_eq_motzkin (by omega), Nat.add_sub_cancel]
      _ ≤ 3 ^ n * 2 ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.motzkin_le_three_pow n) (by positivity)
      _ = 6 ^ n := by rw [← mul_pow]; norm_num
  calc _ ≤ 6 ^ n * (|t| ^ n * |t|) := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = (6 * |t|) ^ n * |t| := by rw [mul_pow]; ring

private lemma sum_pow_Icc_mul_one_sub (v : ℝ) (k : ℕ) :
    (1 - v) * ∑ a ∈ Finset.Icc 1 k, v ^ (a - 1) = 1 - v ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), mul_add, ih, Nat.add_sub_cancel, pow_succ]
    ring

private lemma sum_triangular_swap {n : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc (a + 1) n, f a i =
      ∑ i ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (i - 1), f a i := by
  calc _ = ∑ a ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, if a + 1 ≤ i then f a i else 0 :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    _ = ∑ i ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 n, if a + 1 ≤ i then f a i else 0 :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext a; simp only [Finset.mem_Icc, Finset.mem_filter]; omega

private lemma m112_poly_rec (n : ℕ) (v : ℝ) :
    (1 - v) * ∑ a ∈ Finset.Icc 1 (n + 2), (m112 (n + 2) a : ℝ) * v ^ (a - 1) =
      (1 - v) * v * ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1) +
        ((∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ)) -
          ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) := by
  have hins : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdiag : m112 (n + 2) (n + 2) = m112 (n + 1) (n + 1) := by
    rw [m112_diag (by omega), m112_diag (by omega)]
  have hsplit : ∑ a ∈ Finset.Icc 1 (n + 2), (m112 (n + 2) a : ℝ) * v ^ (a - 1) =
      (m112 (n + 1) (n + 1) : ℝ) * v ^ (n + 1) +
        ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) (a - 1) : ℝ) * v ^ (a - 1) +
        ∑ a ∈ Finset.Icc 1 (n + 1),
          (∑ i ∈ Finset.Icc (a + 1) (n + 1), (m112 (n + 1) i : ℝ)) * v ^ (a - 1) := by
    rw [hins, Finset.sum_insert (by simp), hdiag, show n + 2 - 1 = n + 1 by omega, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    rw [m112_rec (n := n + 2) (by omega) ha.1 (by omega), show n + 2 - 1 = n + 1 by omega,
      Nat.cast_add, Nat.cast_sum, add_mul]
  have hshift : (m112 (n + 1) (n + 1) : ℝ) * v ^ (n + 1) +
      ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) (a - 1) : ℝ) * v ^ (a - 1) =
      v * ∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1) := by
    rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.sum_range_succ',
      Nat.add_sub_cancel, m112_zero_right, Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum,
      Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, show ∀ k, k + 1 + 1 - 1 = k + 1 by intro; omega]
    have hterm : ∑ x ∈ Finset.range n, v * ((m112 (n + 1) (x + 1) : ℝ) * v ^ x) =
        ∑ x ∈ Finset.range n, (m112 (n + 1) (x + 1) : ℝ) * v ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
    rw [hterm, pow_succ]; ring
  have hdouble : (1 - v) * ∑ a ∈ Finset.Icc 1 (n + 1),
      (∑ i ∈ Finset.Icc (a + 1) (n + 1), (m112 (n + 1) i : ℝ)) * v ^ (a - 1) =
      (∑ i ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) i : ℝ)) -
        ∑ i ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) i : ℝ) * v ^ (i - 1) := by
    simp_rw [Finset.sum_mul]
    rw [sum_triangular_swap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    linear_combination (m112 (n + 1) i : ℝ) * sum_pow_Icc_mul_one_sub v (i - 1)
  rw [hsplit, hshift, mul_add, hdouble]; ring

private lemma m112GF_func_eq_cleared {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) :
    (1 - v + (1 - v) * t + v ^ 2 * t) * m112GF t v = (1 - v) * t + t * m112GF t 1 := by
  have hMv := (summable_norm_m112GF ht hv).of_norm
  have hM1 := (summable_norm_m112GF ht (by norm_num : |(1 : ℝ)| ≤ 2)).of_norm
  have hsplit := hMv.tsum_eq_zero_add
  rw [← m112GF_def] at hsplit
  simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, m112_one_one, Nat.cast_one,
    Nat.sub_self, pow_zero, mul_one, pow_one, one_mul] at hsplit
  have hsub : m112GF t v - t =
      ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 2), (m112 (n + 2) a : ℝ) * v ^ (a - 1)) * t ^ (n + 2) := by
    linarith
  have hshift : (1 - v) * (m112GF t v - t) =
      (1 - v) * t * v * m112GF t v + t * (m112GF t 1 - m112GF t v) := by
    rw [hsub, ← tsum_mul_left]
    have hterm : ∀ n : ℕ,
        (1 - v) * ((∑ a ∈ Finset.Icc 1 (n + 2), (m112 (n + 2) a : ℝ) * v ^ (a - 1)) *
          t ^ (n + 2)) =
        ((1 - v) * t * v) *
            ((∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) * t ^ (n + 1)) +
          t * ((∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * (1 : ℝ) ^ (a - 1)) *
            t ^ (n + 1)) -
          t * ((∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) *
            t ^ (n + 1)) := fun n ↦ by
      simp only [one_pow, mul_one]; rw [pow_succ' t (n + 1)]
      linear_combination (t * t ^ (n + 1)) * m112_poly_rec n v
    simp_rw [hterm]
    rw [((hMv.mul_left _).add (hM1.mul_left t)).tsum_sub (hMv.mul_left t),
      (hMv.mul_left _).tsum_add (hM1.mul_left t), tsum_mul_left, tsum_mul_left, tsum_mul_left,
      ← m112GF_def, ← m112GF_def]
    ring
  linarith

/-- Functional equation for `M(t; v)` (`\label{11-2lem3}`, `\eqref{11-2lem3e1}`):
`(1 - t * v + t / (1 - v)) * M(t; v) = t + (t / (1 - v)) * M(t; 1)`. -/
theorem m112GF_func_eq {t v : ℝ} (ht : |t| < 1 / 16) (hv : |v| ≤ 2) (hv1 : v ≠ 1) :
    (1 - t * v + t / (1 - v)) * m112GF t v = t + t / (1 - v) * m112GF t 1 := by
  have hcl := m112GF_func_eq_cleared ht hv
  field_simp [sub_ne_zero.mpr hv1.symm]; linarith

/-! ### Explicit solution for `M(t; v)` and column generating functions -/

private lemma m112_den_ne_zero {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| ≤ 2)
    (hvT : v ≠ T112 t) : 1 - v + (1 - v) * t + v ^ 2 * t ≠ 0 := fun h0 ↦ by
  have ht8 : t < 1 / 8 := by linarith
  have hfact : (v - T112 t) * (t * (v + T112 t) - (1 + t)) = 0 := by
    linear_combination h0 - T112_sq_eq ht0 ht8
  rcases mul_eq_zero.mp hfact with h1 | h2
  · exact hvT (sub_eq_zero.mp h1)
  · have := T112_lt_one_add_three_halves ht0 ht8; have := (le_abs_self v).trans hv; nlinarith

/-- Evaluation at `v = 1`: `M(t; 1) = T(t) - 1 = (1 - t - √(1 - 2t - 3t^2)) / (2t)`. -/
theorem m112GF_one_eq {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) :
    m112GF t 1 = T112 t - 1 := by
  have ht8 : t < 1 / 8 := by linarith
  have hT_gt := one_add_lt_T112 ht0 ht8
  have hT_lt := T112_lt_one_add_three_halves ht0 ht8
  have hcl := m112GF_func_eq_cleared (t := t) (v := T112 t) (by rw [abs_of_pos ht0]; exact ht)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hker : 1 - T112 t + (1 - T112 t) * t + T112 t ^ 2 * t = 0 := by
    linarith [T112_sq_eq ht0 ht8]
  rw [hker, zero_mul] at hcl
  have h0 : t * (m112GF t 1 - (T112 t - 1)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht0.ne')

/-- Explicit closed form for `M(t; v)` (`\label{11-2lem4}`, `\eqref{11-2lem4e1}`). -/
theorem m112GF_eq {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| ≤ 2) (hvT : v ≠ T112 t) :
    m112GF t v =
      (1 + (1 - 2 * v) * t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) /
        (2 * (1 - v + (1 - v) * t + v ^ 2 * t)) := by
  have hcl := m112GF_func_eq_cleared (t := t) (v := v) (by rw [abs_of_pos ht0]; exact ht) hv
  rw [m112GF_one_eq ht0 ht] at hcl
  have hnum : 2 * ((1 - v) * t + t * (T112 t - 1)) =
      1 + (1 - 2 * v) * t - Real.sqrt (1 - 2 * t - 3 * t ^ 2) := by
    rw [T112_def]; field_simp [ht0.ne']; ring
  rw [eq_div_iff (mul_ne_zero two_ne_zero (m112_den_ne_zero ht0 ht hv hvT))]; linarith

private lemma m112GF_eq_geom {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| ≤ 1) :
    m112GF t v =
      (2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2))) /
        (1 - (2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2))) * v) := by
  have hvT : v ≠ T112 t := by
    have := one_add_lt_T112 ht0 (by linarith); have := (le_abs_self v).trans hv; linarith
  rw [m112GF_eq ht0 ht (hv.trans (by norm_num)) hvT]
  set S := Real.sqrt (1 - 2 * t - 3 * t ^ 2)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = 1 - 2 * t - 3 * t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden1 : 1 + t + S ≠ 0 := by linarith
  have hden2 : 1 - 2 * t / (1 + t + S) * v ≠ 0 := by
    have hq : 2 * t / (1 + t + S) < 1 / 8 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have : 0 ≤ 2 * t / (1 + t + S) := by positivity
    have := (le_abs_self v).trans hv; nlinarith
  rw [div_eq_div_iff
    (mul_ne_zero two_ne_zero (m112_den_ne_zero ht0 ht (hv.trans (by norm_num)) hvT)) hden2]
  refine mul_left_cancel₀ hden1 ?_
  have h1 : (1 + t + S) * (1 - 2 * t / (1 + t + S) * v) = 1 + t + S - 2 * t * v := by
    field_simp [hden1]
  have h2 : (1 + t + S) * (2 * t / (1 + t + S)) = 2 * t := mul_div_cancel₀ _ hden1
  calc (1 + t + S) * ((1 + (1 - 2 * v) * t - S) * (1 - 2 * t / (1 + t + S) * v))
      = (1 + (1 - 2 * v) * t - S) * (1 + t + S - 2 * t * v) := by
        rw [← h1]; ring
    _ = 2 * t * (2 * (1 - v + (1 - v) * t + v ^ 2 * t)) := by linear_combination -hS2
    _ = (1 + t + S) * (2 * t / (1 + t + S) * (2 * (1 - v + (1 - v) * t + v ^ 2 * t))) := by
        conv_rhs => rw [← mul_assoc, h2]

/-- Column generating function identity (Theorem 3.17 proof): for `0 < t < 1 / 16` and `j ≥ 1`,
`∑_{n ≥ j} m_n(j) t^n = (2t / (1 + t + √(1 - 2t - 3t^2)))^j`. -/
theorem hasSum_m112_column {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun n : ℕ ↦ (m112 (n + j) j : ℝ) * t ^ (n + j))
      ((2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2))) ^ j) := by
  set q : ℝ := 2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2))
  have hS0 : 0 ≤ Real.sqrt (1 - 2 * t - 3 * t ^ 2) := Real.sqrt_nonneg _
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 / 8 := by dsimp only [q]; rw [div_lt_iff₀ (by linarith)]; linarith
  let B : ℝ → ℕ → ℕ → ℝ := fun v n k ↦ (m112 (n + 1) (k + 1) : ℝ) * t ^ (n + 1) * v ^ k
  have hB_swap : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (∀ k, Summable fun n ↦ B v n k) ∧ (Summable fun k ↦ ∑' n, B v n k) ∧
        (∑' k, ∑' n, B v n k) = m112GF t v := fun v hv0 hv1 ↦ by
    have hzero : ∀ n k, k ∉ Finset.range (n + 1) → B v n k = 0 := fun n k hk ↦ by
      rw [Finset.mem_range] at hk
      simp only [B, m112_eq_zero_of_lt (show n + 1 < k + 1 by omega), Nat.cast_zero, zero_mul]
    have hrow : ∀ n, (∑' k, B v n k) =
        (∑ a ∈ Finset.Icc 1 (n + 1), (m112 (n + 1) a : ℝ) * v ^ (a - 1)) * t ^ (n + 1) := fun n ↦ by
      rw [tsum_eq_sum (hzero n), sum_Icc_one_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [B]; rw [Nat.add_sub_cancel]; ring
    have houter : Summable fun n ↦ ∑' k, B v n k := by
      simp_rw [hrow]
      exact (summable_norm_m112GF (by rw [abs_of_pos ht0]; exact ht)
        (by rw [abs_of_nonneg hv0]; linarith)).of_norm
    obtain ⟨h1, h2, h3⟩ := tsum_swap_nonneg
      (fun _ _ ↦ by dsimp only [B]; positivity)
      (fun n ↦ summable_of_ne_finset_zero (hzero n)) houter
    refine ⟨h1, h2, ?_⟩; rw [h3, m112GF_def]; exact tsum_congr hrow
  obtain ⟨hcol_sum, htsum_sum, _⟩ := hB_swap 1 zero_le_one le_rfl
  let c : ℕ → ℝ := fun k ↦ ∑' n, B 1 n k
  have hc_abs : Summable fun k ↦ |c k| :=
    htsum_sum.congr fun k ↦ (abs_of_nonneg (tsum_nonneg (g := fun n ↦ B 1 n k)
      fun _ ↦ by dsimp only [B]; positivity)).symm
  have hq_abs : Summable fun k ↦ |q ^ (k + 1)| :=
    ((summable_geometric_of_lt_one hq0.le (by linarith)).mul_left q).congr fun k ↦ by
      rw [abs_of_pos (pow_pos hq0 _), pow_succ']
  have hpow_eq : ∀ v : ℝ, 0 < v → v < 1 → ∑' k, c k * v ^ k = ∑' k, q ^ (k + 1) * v ^ k := by
    intro v hv0 hv1
    have hgeom : ∑' k, q ^ (k + 1) * v ^ k = q / (1 - q * v) := by
      have h1 : (fun k : ℕ ↦ q ^ (k + 1) * v ^ k) = fun k ↦ q * (q * v) ^ k := by
        ext k; rw [pow_succ', mul_pow]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by nlinarith),
        ← div_eq_mul_inv]
    rw [hgeom, ← m112GF_eq_geom ht0 ht (by rw [abs_of_pos hv0]; exact hv1.le),
      ← (hB_swap v hv0.le hv1.le).2.2]
    exact tsum_congr fun k ↦ by dsimp only [c, B]; simp only [one_pow, mul_one, ← tsum_mul_right]
  have hce : c (j - 1) = q ^ j := by
    have h1 := coeff_eq_of_tsum_pow_eq hc_abs hq_abs hpow_eq (j - 1)
    rwa [Nat.sub_add_cancel hj] at h1
  have hsum_full : HasSum (fun n : ℕ ↦ (m112 (n + 1) j : ℝ) * t ^ (n + 1)) (q ^ j) := by
    have h1 := (hcol_sum (j - 1)).hasSum
    rw [show ∑' n, B 1 n (j - 1) = c (j - 1) from rfl, hce] at h1
    simpa only [B, one_pow, mul_one, Nat.sub_add_cancel hj] using h1
  have hshift := (hasSum_nat_add_iff' (j - 1)).mpr hsum_full
  rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [m112_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul],
    sub_zero] at hshift
  exact hshift.congr_fun fun n ↦ by rw [show n + (j - 1) + 1 = n + j by omega]

/-- Column generating function `tsum` identity: for `0 < t < 1 / 16` and `j ≥ 1`,
`∑' n, m_{n+j}(j) t^{n+j} = (2t / (1 + t + √(1 - 2t - 3t^2)))^j`. -/
theorem tsum_m112_column {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) {j : ℕ} (hj : 1 ≤ j) :
    ∑' n : ℕ, (m112 (n + j) j : ℝ) * t ^ (n + j) =
      (2 * t / (1 + t + Real.sqrt (1 - 2 * t - 3 * t ^ 2))) ^ j :=
  (hasSum_m112_column ht0 ht hj).tsum_eq

/-! ### Convergence and functional equation for `P(t; v, u)` -/

private lemma sum_p112Start_one (n a : ℕ) :
    ∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * (1 : ℝ) ^ (b - 1) =
      (p112 (n + 1) (a + 1) : ℝ) := by
  simp only [one_pow, mul_one, ← Nat.cast_sum, p112_eq_sum_p112Start (Nat.succ_pos n)]

private lemma sum_four_pow_Icc_le (a : ℕ) :
    ∑ b ∈ Finset.Icc 1 (a + 1), (2 : ℝ) ^ b * 2 ^ (b - 1) ≤ 4 * 4 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hins : Finset.Icc 1 (a + 2) = insert (a + 2) (Finset.Icc 1 (a + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), show a + 2 - 1 = a + 1 by omega]
    have hpow : (2 : ℝ) ^ (a + 2) * 2 ^ (a + 1) = 8 * 4 ^ a := by
      calc (2 : ℝ) ^ (a + 2) * 2 ^ (a + 1) = 8 * (2 ^ a * 2 ^ a) := by ring
        _ = 8 * (2 * 2) ^ a := by rw [mul_pow]
        _ = 8 * 4 ^ a := by norm_num
    have : (0 : ℝ) ≤ 4 ^ a := by positivity
    rw [hpow, pow_succ]; linarith

private lemma inner_p112_term_le (n a : ℕ) {v u : ℝ} (hu : |u| ≤ 2) :
    ‖(∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a‖ ≤
      (4 * 4 ^ (n + 1)) * (4 * |v|) ^ a := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  have h1 : |∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)| ≤
      4 * 4 ^ (n + 1) * 4 ^ a := by
    calc _ ≤ ∑ b ∈ Finset.Icc 1 (a + 1), |(p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 (a + 1), (4 : ℝ) ^ (n + 1) * (2 ^ b * 2 ^ (b - 1)) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, ← mul_assoc]
            exact mul_le_mul (by exact_mod_cast p112Start_le (n + 1) (a + 1) b)
              (pow_le_pow_left₀ (abs_nonneg u) hu (b - 1)) (by positivity) (by positivity)
      _ = 4 ^ (n + 1) * ∑ b ∈ Finset.Icc 1 (a + 1), (2 : ℝ) ^ b * 2 ^ (b - 1) :=
          (Finset.mul_sum ..).symm
      _ ≤ 4 ^ (n + 1) * (4 * 4 ^ a) :=
          mul_le_mul_of_nonneg_left (sum_four_pow_Icc_le a) (by positivity)
      _ = 4 * 4 ^ (n + 1) * 4 ^ a := by ring
  calc _ ≤ (4 * 4 ^ (n + 1) * 4 ^ a) * |v| ^ a := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (4 * 4 ^ (n + 1)) * (4 ^ a * |v| ^ a) := by ring

/-- Absolute summability of the inner `a`-series in `P(t; v, u)` for `|v| < 1 / 4`, `|u| ≤ 2`. -/
theorem summable_norm_p112GF_inner (n : ℕ) {v u : ℝ} (hv : |v| < 1 / 4) (hu : |u| ≤ 2) :
    Summable fun a : ℕ ↦
      ‖(∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ inner_p112_term_le n a hu)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 4 * |v| < 1)).mul_left _)

private lemma outer_p112_term_le (n : ℕ) {t v u : ℝ} (hv : |v| < 1 / 4) (hu : |u| ≤ 2) :
    ‖(∑' a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1),
        (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a) * t ^ (n + 1)‖ ≤
      (16 * |t| / (1 - 4 * |v|)) * (4 * |t|) ^ n := by
  have hnorm := summable_norm_p112GF_inner n hv hu
  have hgeom : Summable fun a : ℕ ↦ (4 * 4 ^ (n + 1)) * (4 * |v|) ^ a :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hinner : |∑' a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1),
      (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a| ≤
      4 * 4 ^ (n + 1) / (1 - 4 * |v|) := by
    calc _ ≤ ∑' a : ℕ, ‖(∑ b ∈ Finset.Icc 1 (a + 1),
            (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a‖ := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' a : ℕ, (4 * 4 ^ (n + 1)) * (4 * |v|) ^ a :=
          hnorm.tsum_le_tsum (fun a ↦ inner_p112_term_le n a hu) hgeom
      _ = 4 * 4 ^ (n + 1) / (1 - 4 * |v|) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith),
            ← div_eq_mul_inv]
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc _ ≤ (4 * 4 ^ (n + 1) / (1 - 4 * |v|)) * |t| ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hinner (by positivity)
    _ = (16 * |t| / (1 - 4 * |v|)) * (4 * |t|) ^ n := by rw [pow_succ, pow_succ, mul_pow]; ring

/-- Absolute summability of the outer `n`-series in `P(t; v, u)` for
`|t| < 1 / 4`, `|v| < 1 / 4`, `|u| ≤ 2`. -/
theorem summable_norm_p112GF {t v u : ℝ} (ht : |t| < 1 / 4) (hv : |v| < 1 / 4) (hu : |u| ≤ 2) :
    Summable fun n : ℕ ↦
      ‖(∑' a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1),
          (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a) * t ^ (n + 1)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ outer_p112_term_le n hv hu)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 4 * |t| < 1)).mul_left _)

/-- Uniform bound `|P(t; v, u)| ≤ 8` on `|t| ≤ 1 / 8`, `|v| ≤ 1 / 8`, `|u| ≤ 2`. -/
theorem abs_p112GF_le {t v u : ℝ} (ht : |t| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) (hu : |u| ≤ 2) :
    |p112GF t v u| ≤ 8 := by
  have ht4 : |t| < 1 / 4 := by linarith
  have hv4 : |v| < 1 / 4 := by linarith
  have hnorm := summable_norm_p112GF ht4 hv4 hu
  have hgeom : Summable fun n : ℕ ↦ (16 * |t| / (1 - 4 * |v|)) * (4 * |t|) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  rw [p112GF_def]
  calc _ ≤ ∑' n : ℕ, ‖(∑' a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1),
          (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a) * t ^ (n + 1)‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (16 * |t| / (1 - 4 * |v|)) * (4 * |t|) ^ n :=
        hnorm.tsum_le_tsum (fun n ↦ outer_p112_term_le n hv4 hu) hgeom
    _ = 16 * |t| / ((1 - 4 * |v|) * (1 - 4 * |t|)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
        field_simp [show 1 - 4 * |v| ≠ 0 by linarith, show 1 - 4 * |t| ≠ 0 by linarith]
    _ ≤ 8 := by rw [div_le_iff₀ (by nlinarith)]; nlinarith

private lemma p112Start_rec_all {n a b : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b) (hba : b ≤ a + 1) :
    p112Start n (a + 1) b =
      p112Start (n - 1) (a + 1) (b + 1) + p112 (n - 2) b +
        ∑ i ∈ Finset.Icc 1 (b - 1), p112Start (n - 1) (a + 1) i := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rw [p112Start_diag (by omega) hb1, p112_eq_sum_p112Start (by omega),
      p112Start_eq_zero_of_outside (by omega), zero_add]
    have hins : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), p112Start_diag (by omega) (by omega),
      show n - 1 - 1 = n - 2 by omega, Nat.add_sub_cancel]
  · exact p112Start_rec hn hb1 (by omega)

private lemma hasSum_triangle_mul {c : ℕ → ℝ} {v u : ℝ} (hv : |v| < 1)
    (hc : Summable fun j : ℕ ↦ ‖c (j + 1) * (u * v) ^ j‖) :
    HasSum (fun a : ℕ ↦ (∑ b ∈ Finset.Icc 1 (a + 1), c b * u ^ (b - 1)) * v ^ a)
      ((∑' j : ℕ, c (j + 1) * (u * v) ^ j) / (1 - v)) := by
  have hf : Summable fun i : ℕ ↦ ‖v ^ i‖ := by
    simpa only [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg v) hv
  have hconv : ∀ a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1), c b * u ^ (b - 1)) * v ^ a =
      ∑ k ∈ Finset.range (a + 1), v ^ k * (c (a - k + 1) * (u * v) ^ (a - k)) := fun a ↦ by
    rw [Finset.sum_mul]; symm
    refine Finset.sum_bij (fun k _ ↦ a - k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun k₁ h₁ k₂ h₂ h ↦ by rw [Finset.mem_range] at h₁ h₂; omega)
      (fun b hb ↦ by rw [Finset.mem_Icc] at hb; exact ⟨a + 1 - b,
        Finset.mem_range.mpr (by omega), by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [Nat.add_sub_cancel, mul_pow]
        have hvpow : v ^ k * v ^ (a - k) = v ^ a := by
          rw [← pow_add, show k + (a - k) = a by omega]
        linear_combination c (a - k + 1) * u ^ (a - k) * hvpow)
  have hsum := (summable_norm_cauchy_product hf hc).of_norm.hasSum
  have hval := tsum_cauchy_product hf hc
  rw [tsum_geometric_of_abs_lt_one hv, inv_mul_eq_div] at hval
  rw [← hval] at hsum
  exact hsum.congr_fun fun a ↦ hconv a

private lemma hasSum_geom_triangle {v u : ℝ} (hv : |v| < 1) (huv : |u * v| < 1) :
    HasSum (fun a : ℕ ↦ (∑ b ∈ Finset.Icc 1 (a + 1), u ^ (b - 1)) * v ^ a)
      (1 / ((1 - v) * (1 - u * v))) := by
  have hc : Summable fun j : ℕ ↦ ‖(1 : ℝ) * (u * v) ^ j‖ := by
    simpa only [one_mul, Real.norm_eq_abs, abs_pow] using
      summable_geometric_of_lt_one (abs_nonneg (u * v)) huv
  have h := hasSum_triangle_mul (c := fun _ ↦ (1 : ℝ)) hv hc
  simp only [one_mul, tsum_geometric_of_abs_lt_one huv] at h
  rwa [show (1 - u * v)⁻¹ / (1 - v) = 1 / ((1 - v) * (1 - u * v)) by
    rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]] at h

private lemma sum_p112_term1 (n a : ℕ) (u : ℝ) :
    u * ∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) (b + 1) : ℝ) * u ^ (b - 1) =
      (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * u ^ (b - 1)) -
        (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * (0 : ℝ) ^ (b - 1)) := by
  have h0 : ∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * (0 : ℝ) ^ (b - 1) =
      (p112Start (n + 1) (a + 1) 1 : ℝ) := by
    rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, zero_add, pow_zero, mul_one]
  rw [h0, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, p112Start_eq_zero_of_outside (by omega), Nat.cast_zero, zero_mul,
    add_zero, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring

private lemma sum_p112_term3 (n a : ℕ) (u : ℝ) :
    (1 - u) * ∑ b ∈ Finset.Icc 1 (a + 1),
        (∑ i ∈ Finset.Icc 1 (b - 1), (p112Start (n + 1) (a + 1) i : ℝ)) * u ^ (b - 1) =
      u * ((∑ i ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) i : ℝ) * u ^ (i - 1)) -
        (∑ i ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) i : ℝ)) * u ^ a) := by
  simp_rw [Finset.sum_mul]
  rw [← sum_triangular_swap (n := a + 1)
    (fun i b ↦ (p112Start (n + 1) (a + 1) i : ℝ) * u ^ (b - 1)),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [← Finset.mul_sum]
  have hbij : ∑ b ∈ Finset.Icc (i + 1) (a + 1), u ^ (b - 1) =
      u ^ i * ∑ k ∈ Finset.Icc 1 (a + 1 - i), u ^ (k - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_bij (fun b _ ↦ b - i)
      (fun _ hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
      (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
      (fun k hk ↦ ⟨k + i, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun b hb ↦ by
        rw [Finset.mem_Icc] at hb; rw [← pow_add, show i + (b - i - 1) = b - 1 by omega])
  have hg : (1 - u) * ∑ b ∈ Finset.Icc (i + 1) (a + 1), u ^ (b - 1) =
      u * (u ^ (i - 1) - u ^ a) := by
    rw [hbij, ← mul_assoc, mul_comm (1 - u) (u ^ i), mul_assoc,
      sum_pow_Icc_mul_one_sub u (a + 1 - i), mul_sub, mul_one, ← pow_add,
      show i + (a + 1 - i) = a + 1 by omega, pow_succ]
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  linear_combination (p112Start (n + 1) (a + 1) i : ℝ) * hg

/-- Functional equation for `P(t; v, u)` (`\label{11-2lem3}`, `\eqref{11-2lem3e2}`):
`(1 - t / u - t * u / (1 - u)) * P(t; v, u) = t * (1 + t) / ((1 - v) * (1 - u * v))
  + (t ^ 2 / (1 - v) - t * u / (1 - u)) * P(t; u * v, 1) - (t / u) * P(t; v, 0)`. -/
theorem p112GF_func_eq {t v u : ℝ} (ht : |t| < 1 / 4) (hv : |v| < 1 / 8) (hu : |u| ≤ 2)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    (1 - t / u - t * u / (1 - u)) * p112GF t v u =
      t * (1 + t) / ((1 - v) * (1 - u * v)) +
        (t ^ 2 / (1 - v) - t * u / (1 - u)) * p112GF t (u * v) 1 -
        t / u * p112GF t v 0 := by
  have hv4 : |v| < 1 / 4 := by linarith
  have huv4 : |u * v| < 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg v, abs_nonneg u]
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  let Q : ℕ → ℝ → ℝ → ℝ := fun n x y ↦
    ∑' a : ℕ, (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (n + 1) (a + 1) b : ℝ) * y ^ (b - 1)) * x ^ a
  have hP_def : ∀ x y, p112GF t x y = ∑' n : ℕ, Q n x y * t ^ (n + 1) := fun _ _ ↦ p112GF_def ..
  have hQ_sum_vu : Summable fun n : ℕ ↦ Q n v u * t ^ (n + 1) :=
    (summable_norm_p112GF ht hv4 hu).of_norm
  have hQ_sum_v0 : Summable fun n : ℕ ↦ Q n v 0 * t ^ (n + 1) :=
    (summable_norm_p112GF ht hv4 (by norm_num : |(0 : ℝ)| ≤ 2)).of_norm
  have hQ_sum_uv1 : Summable fun n : ℕ ↦ Q n (u * v) 1 * t ^ (n + 1) :=
    (summable_norm_p112GF ht huv4 (by norm_num : |(1 : ℝ)| ≤ 2)).of_norm
  have hQ0 : Q 0 v u = 1 / ((1 - v) * (1 - u * v)) := by
    rw [← (hasSum_geom_triangle (v := v) (u := u) (by linarith) (by linarith)).tsum_eq]
    refine tsum_congr fun a ↦ congrArg (· * v ^ a) (Finset.sum_congr rfl fun b hb ↦ by
      rw [Finset.mem_Icc] at hb; rw [p112Start_one hb.1 hb.2, Nat.cast_one, one_mul])
  have hQ_rec : ∀ k : ℕ, Q (k + 1) v u =
      (Q k v u - Q k v 0) / u +
        (if k = 0 then 1 / ((1 - v) * (1 - u * v)) else Q (k - 1) (u * v) 1 / (1 - v)) +
        u / (1 - u) * (Q k v u - Q k (u * v) 1) := fun k ↦ by
    have hA_vu := (summable_norm_p112GF_inner k hv4 hu).of_norm
    have hA_v0 := (summable_norm_p112GF_inner k hv4 (by norm_num : |(0 : ℝ)| ≤ 2)).of_norm
    have hA_uv1 := (summable_norm_p112GF_inner k huv4 (by norm_num : |(1 : ℝ)| ≤ 2)).of_norm
    let f1 : ℕ → ℝ := fun a ↦
      (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (k + 1) (a + 1) (b + 1) : ℝ) * u ^ (b - 1)) * v ^ a
    let f2 : ℕ → ℝ := fun a ↦
      (∑ b ∈ Finset.Icc 1 (a + 1), (p112 k b : ℝ) * u ^ (b - 1)) * v ^ a
    let f3 : ℕ → ℝ := fun a ↦
      (∑ b ∈ Finset.Icc 1 (a + 1),
        (∑ i ∈ Finset.Icc 1 (b - 1), (p112Start (k + 1) (a + 1) i : ℝ)) * u ^ (b - 1)) * v ^ a
    have hf1_eq : ∀ a, f1 a =
        ((∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (k + 1) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a -
          (∑ b ∈ Finset.Icc 1 (a + 1),
            (p112Start (k + 1) (a + 1) b : ℝ) * (0 : ℝ) ^ (b - 1)) * v ^ a) / u := fun a ↦ by
      dsimp only [f1]; field_simp [hu0]; linear_combination v ^ a * sum_p112_term1 k a u
    have hf1_sum : Summable f1 := ((hA_vu.sub hA_v0).div_const u).congr fun a ↦ (hf1_eq a).symm
    have hf3_eq : ∀ a, f3 a =
        u / (1 - u) *
          ((∑ i ∈ Finset.Icc 1 (a + 1), (p112Start (k + 1) (a + 1) i : ℝ) * u ^ (i - 1)) * v ^ a -
            (∑ i ∈ Finset.Icc 1 (a + 1),
              (p112Start (k + 1) (a + 1) i : ℝ) * (1 : ℝ) ^ (i - 1)) * (u * v) ^ a) := fun a ↦ by
      dsimp only [f3]; simp only [one_pow, mul_one, mul_pow]
      field_simp [h1u]; linear_combination v ^ a * sum_p112_term3 k a u
    have hf3_sum : Summable f3 :=
      ((hA_vu.sub hA_uv1).mul_left (u / (1 - u))).congr fun a ↦ (hf3_eq a).symm
    have hf2_pair : Summable f2 ∧
        (∑' a, f2 a = if k = 0 then 1 / ((1 - v) * (1 - u * v))
          else Q (k - 1) (u * v) 1 / (1 - v)) := by
      cases k with
      | zero =>
        simp only [↓reduceIte, f2, p112_zero, Nat.cast_one, one_mul]
        have htri := hasSum_geom_triangle (v := v) (u := u) (by linarith) (by linarith)
        exact ⟨htri.summable, htri.tsum_eq⟩
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hg_g : Summable fun j : ℕ ↦ ‖(p112 (m + 1) (j + 1) : ℝ) * (u * v) ^ j‖ :=
          (summable_norm_p112GF_inner m huv4 (u := 1) (by norm_num)).congr fun j ↦ by
            rw [sum_p112Start_one]
        have htri := hasSum_triangle_mul (c := fun b ↦ (p112 (m + 1) b : ℝ)) (by linarith) hg_g
        rw [show ∑' j : ℕ, (p112 (m + 1) (j + 1) : ℝ) * (u * v) ^ j = Q m (u * v) 1 from
          tsum_congr fun j ↦ by rw [sum_p112Start_one]] at htri
        exact ⟨htri.summable, htri.tsum_eq⟩
    have hsplit_a : ∀ a : ℕ,
        (∑ b ∈ Finset.Icc 1 (a + 1), (p112Start (k + 2) (a + 1) b : ℝ) * u ^ (b - 1)) * v ^ a =
          f1 a + f2 a + f3 a := fun a ↦ by
      dsimp only [f1, f2, f3]
      rw [← add_mul, ← add_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine congrArg (· * v ^ a) (Finset.sum_congr rfl fun b hb ↦ ?_)
      rw [Finset.mem_Icc] at hb
      rw [p112Start_rec_all (n := k + 2) (by omega) hb.1 hb.2, show k + 2 - 1 = k + 1 by omega,
        show k + 2 - 2 = k by omega, Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_mul, add_mul]
    dsimp only [Q]; simp_rw [hsplit_a]
    rw [(hf1_sum.add hf2_pair.1).tsum_add hf3_sum, hf1_sum.tsum_add hf2_pair.1, hf2_pair.2]
    simp_rw [hf1_eq, hf3_eq]
    rw [tsum_div_const, hA_vu.tsum_sub hA_v0, tsum_mul_left, hA_vu.tsum_sub hA_uv1]
  have hterm_eq : ∀ k : ℕ, Q (k + 1) v u * t ^ (k + 2) =
      (t / u) * (Q k v u * t ^ (k + 1) - Q k v 0 * t ^ (k + 1)) +
        (if k = 0 then t ^ 2 / ((1 - v) * (1 - u * v))
          else (t ^ 2 / (1 - v)) * (Q (k - 1) (u * v) 1 * t ^ k)) +
        (t * u / (1 - u)) * (Q k v u * t ^ (k + 1) - Q k (u * v) 1 * t ^ (k + 1)) := fun k ↦ by
    rw [hQ_rec k]; split_ifs with hk <;> [subst hk; skip] <;> ring
  have hS1 := (hQ_sum_vu.sub hQ_sum_v0).mul_left (t / u)
  have hS3 := (hQ_sum_vu.sub hQ_sum_uv1).mul_left (t * u / (1 - u))
  have hS2 : Summable fun k : ℕ ↦
      if k = 0 then t ^ 2 / ((1 - v) * (1 - u * v))
      else (t ^ 2 / (1 - v)) * (Q (k - 1) (u * v) 1 * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] using
      hQ_sum_uv1.mul_left (t ^ 2 / (1 - v))
  have hP_eq : p112GF t v u =
      t * (1 + t) / ((1 - v) * (1 - u * v)) +
        t / u * (p112GF t v u - p112GF t v 0) +
        t ^ 2 / (1 - v) * p112GF t (u * v) 1 +
        t * u / (1 - u) * (p112GF t v u - p112GF t (u * v) 1) := by
    conv_lhs => rw [hP_def, hQ_sum_vu.tsum_eq_zero_add]
    simp only [Nat.zero_add, pow_one]; simp_rw [hterm_eq]
    rw [(hS1.add hS2).tsum_add hS3, hS1.tsum_add hS2, hS2.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, hQ_sum_vu.tsum_sub hQ_sum_v0,
      hQ_sum_vu.tsum_sub hQ_sum_uv1, ← hP_def, ← hP_def, ← hP_def, hQ0]
    ring
  linarith

/-! ### Kernel elimination, functional equation, and iterated solution for `P(t; v, 1)` -/

/-- Elimination of `P(t; v, 0)` (`\eqref{11-2lem4e3}`): substituting `u = 1 / T(t)` into the
trivariate functional equation. -/
theorem p112GF_zero_eq {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| < 1 / 8) :
    p112GF t v 0 =
      (1 / T112 t) * (t / (1 - v) - 1 / (T112 t - 1)) * p112GF t (v / T112 t) 1 +
        (1 + t) / ((1 - v) * (T112 t - v)) := by
  have ht8 : t < 1 / 8 := by linarith
  have hT_gt := one_add_lt_T112 ht0 ht8
  have hT_pos : 0 < T112 t := by linarith
  have hT1 : T112 t - 1 ≠ 0 := by linarith
  have hu_lt1 : 1 / T112 t < 1 := (div_lt_one hT_pos).mpr (by linarith)
  have hfe := p112GF_func_eq (t := t) (v := v) (u := 1 / T112 t)
    (by rw [abs_of_pos ht0]; linarith) hv
    (by rw [abs_of_pos (div_pos one_pos hT_pos)]; linarith)
    (div_ne_zero one_ne_zero hT_pos.ne') hu_lt1.ne
  have hker : 1 - t / (1 / T112 t) - t * (1 / T112 t) / (1 - 1 / T112 t) = 0 := by
    field_simp [hT_pos.ne', hT1]; linarith [T112_sq_eq ht0 ht8]
  rw [hker, zero_mul, show 1 / T112 t * v = v / T112 t by ring] at hfe
  have h1v : 1 - v ≠ 0 := by have := (le_abs_self v).trans hv.le; linarith
  have hTv : T112 t - v ≠ 0 := by have := (le_abs_self v).trans hv.le; linarith
  have hsolve : t * T112 t * p112GF t v 0 =
      t * (1 + t) / ((1 - v) * (1 - v / T112 t)) +
        (t ^ 2 / (1 - v) - t * (1 / T112 t) / (1 - 1 / T112 t)) * p112GF t (v / T112 t) 1 := by
    have : t / (1 / T112 t) = t * T112 t := by field_simp [hT_pos.ne']
    linarith
  refine mul_left_cancel₀ (mul_ne_zero ht0.ne' hT_pos.ne') ?_
  rw [hsolve]
  field_simp [ht0.ne', hT_pos.ne', hT1, h1v, hTv]
  ring

/-- Functional equation for `P(t; v, 1)` (`\eqref{11-2lem4e5}`):
`P(t; v, 1) = a(v) * P(t; v * t * T(t)^2 / (1 + t), 1) + b(v)`. -/
theorem p112GF_one_step {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| < 1 / 16) :
    p112GF t v 1 = a112 t v * p112GF t (v * t * T112 t ^ 2 / (1 + t)) 1 + b112 t v := by
  have ht8 : t < 1 / 8 := by linarith
  rw [a112_def, b112_def]
  set T := T112 t
  have hsq : t * T ^ 2 = (1 + t) * (T - 1) := T112_sq_eq ht0 ht8
  have hT_gt : 1 + t < T := one_add_lt_T112 ht0 ht8
  have hT_lt : T < 1 + 3 / 2 * t := T112_lt_one_add_three_halves ht0 ht8
  have hT_pos : 0 < T := by linarith
  have hT1 : T - 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have hv_le : v < 1 / 16 := (le_abs_self v).trans_lt hv
  have hv_ge : -(1 / 16) < v := by linarith [neg_le_abs v]
  have hvT_abs : |v * T| < 1 / 8 := by rw [abs_mul, abs_of_pos hT_pos]; nlinarith [abs_nonneg v]
  let u2 : ℝ := t * T / (1 + t)
  have hu2_pos : 0 < u2 := div_pos (mul_pos ht0 hT_pos) (by linarith)
  have hu2_lt1 : u2 < 1 := by dsimp only [u2]; rw [div_lt_one (by linarith)]; nlinarith
  have ht_u2 : t / u2 = (1 + t) / T := by dsimp only [u2]; field_simp [ht0.ne', hT_pos.ne', h1t]
  have hfe := p112GF_func_eq (t := t) (v := v * T) (u := u2)
    (by rw [abs_of_pos ht0]; linarith) hvT_abs
    (by rw [abs_of_pos hu2_pos]; linarith) hu2_pos.ne' hu2_lt1.ne
  have hker : 1 - t / u2 - t * u2 / (1 - u2) = 0 := by
    dsimp only [u2]; have hden : 1 + t - t * T ≠ 0 := by nlinarith
    field_simp [ht0.ne', hT_pos.ne', h1t, hden]; linear_combination -((1 + t) * hsq)
  have h0 : p112GF t (v * T) 0 =
      (1 / T) * (t / (1 - v * T) - 1 / (T - 1)) * p112GF t v 1 +
        (1 + t) / ((1 - v * T) * (T - v * T)) := by
    have h := p112GF_zero_eq ht0 ht hvT_abs; rwa [mul_div_cancel_right₀ v hT_pos.ne'] at h
  rw [hker, zero_mul, h0, show u2 * (v * T) = v * t * T ^ 2 / (1 + t) by dsimp only [u2]; ring]
    at hfe
  have h1v : 1 - v ≠ 0 := by linarith
  have h1vT : 1 - v * T ≠ 0 := by nlinarith
  have h1tvT2 : 1 + t - v * T ^ 2 ≠ 0 := by nlinarith [sq_nonneg T]
  have h1vvT : 1 + v - v * T ≠ 0 := by nlinarith
  let CL : ℝ := (1 + t) / T ^ 2 * (t / (1 - v * T) - 1 / (T - 1))
  have hCL_eq : CL = -(1 + t) ^ 2 * (1 + t - v * T ^ 2) / (t * T ^ 5 * (1 - v * T)) := by
    have hnum : t * (T - 1) - (1 - v * T) = -(1 + t - v * T ^ 2) / T := by
      field_simp [hT_pos.ne']; linear_combination hsq
    have hfac : (1 + t) / (T - 1) = (1 + t) ^ 2 / (t * T ^ 2) := by
      rw [div_eq_div_iff hT1 (mul_ne_zero ht0.ne' (pow_ne_zero 2 hT_pos.ne'))]
      linear_combination (1 + t) * hsq
    have hsplit : CL = ((1 + t) / (T - 1)) *
        ((t * (T - 1) - (1 - v * T)) / (T ^ 2 * (1 - v * T))) := by
      dsimp only [CL]; rw [div_sub_div _ _ h1vT hT1, mul_one, div_mul_div_comm, div_mul_div_comm]
      congr 1; ring
    rw [hsplit, hfac, hnum]; field_simp [ht0.ne', hT_pos.ne', h1vT]
  have hCL_ne : CL ≠ 0 := by
    rw [hCL_eq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h1t)) h1tvT2)
      (mul_ne_zero (mul_ne_zero ht0.ne' (pow_ne_zero 5 hT_pos.ne')) h1vT)
  have hCR_eq : CL * (((t - v) * t ^ 3 * T ^ 8) / ((1 + t) ^ 3 * (1 + t - v * T ^ 2))) =
      t ^ 2 / (1 - v * T) - t * u2 / (1 - u2) := by
    have h1 : 1 + t - t * T = (1 + t) / T := by field_simp [hT_pos.ne']; linear_combination -hsq
    have h2 : t * u2 / (1 - u2) = t ^ 2 * T ^ 2 / (1 + t) := by
      dsimp only [u2]
      rw [show 1 - t * T / (1 + t) = (1 + t - t * T) / (1 + t) by field_simp [h1t], h1]
      field_simp [h1t, hT_pos.ne']
    have h3 : 1 + t - T ^ 2 = -t * T ^ 3 := by linear_combination (T + 1) * hsq
    have hLHS : CL * (((t - v) * t ^ 3 * T ^ 8) / ((1 + t) ^ 3 * (1 + t - v * T ^ 2))) =
        -(t - v) * t ^ 2 * T ^ 3 / ((1 - v * T) * (1 + t)) := by
      rw [hCL_eq]; field_simp [ht0.ne', hT_pos.ne', h1t, h1vT, h1tvT2]
    rw [hLHS, h2, div_sub_div _ _ h1vT h1t, div_eq_div_iff (mul_ne_zero h1vT h1t)
      (mul_ne_zero h1vT h1t)]
    linear_combination -t ^ 2 * (1 - v * T) * (1 + t) * h3
  have hD_eq : CL * ((t * T ^ 3 * (2 - T)) / ((1 - v) * (1 + v - v * T) * (1 + t - v * T ^ 2))) =
      t * (1 + t) / ((1 - v * T) * (1 - v * t * T ^ 2 / (1 + t))) -
        t / u2 * ((1 + t) / ((1 - v * T) * (T - v * T))) := by
    have h1 : 1 - v * t * T ^ 2 / (1 + t) = 1 + v - v * T := by
      field_simp [h1t]; linear_combination -v * hsq
    have hDne : T ^ 2 * (1 - v * T) * (1 - v) * (1 + v - v * T) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT_pos.ne') h1vT) h1v) h1vvT
    have hLHS : CL * ((t * T ^ 3 * (2 - T)) /
        ((1 - v) * (1 + v - v * T) * (1 + t - v * T ^ 2))) =
        -(1 + t) ^ 2 * (2 - T) / (T ^ 2 * (1 - v * T) * (1 - v) * (1 + v - v * T)) := by
      rw [hCL_eq]; field_simp [ht0.ne', hT_pos.ne', h1v, h1vT, h1tvT2, h1vvT]
    have hR1 : t * (1 + t) / ((1 - v * T) * (1 + v - v * T)) =
        t * (1 + t) * T ^ 2 * (1 - v) / (T ^ 2 * (1 - v * T) * (1 - v) * (1 + v - v * T)) := by
      rw [div_eq_div_iff (mul_ne_zero h1vT h1vvT) hDne]; ring
    have hR2 : (1 + t) / T * ((1 + t) / ((1 - v * T) * (T * (1 - v)))) =
        (1 + t) ^ 2 * (1 + v - v * T) / (T ^ 2 * (1 - v * T) * (1 - v) * (1 + v - v * T)) := by
      rw [div_mul_div_comm, div_eq_div_iff
        (mul_ne_zero hT_pos.ne' (mul_ne_zero h1vT (mul_ne_zero hT_pos.ne' h1v))) hDne]; ring
    rw [hLHS, h1, ht_u2, show T - v * T = T * (1 - v) by ring, hR1, hR2, ← sub_div]
    congr 1; linear_combination -(1 + t) * (1 - v) * hsq
  have hCL_tu2 : t / u2 * (1 / T * (t / (1 - v * T) - 1 / (T - 1))) = CL := by
    rw [ht_u2]; dsimp only [CL]; ring
  refine mul_left_cancel₀ hCL_ne ?_
  rw [mul_add, ← mul_assoc, hCR_eq, hD_eq]
  linear_combination hfe - p112GF t v 1 * hCL_tu2

private lemma abs_a112_le_half {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| < 1 / 16) :
    |a112 t v| ≤ 1 / 2 := by
  have ht8 : t < 1 / 8 := by linarith
  set T := T112 t
  have hT_pos : 0 < T := by linarith [one_add_lt_T112 ht0 ht8]
  have hT_lt : T < 5 / 4 := by linarith [T112_lt_one_add_three_halves ht0 ht8]
  have hT2 : T ^ 2 < 25 / 16 := by nlinarith
  have hT8 : T ^ 8 < 7 := by
    have : T ^ 4 < 5 / 2 := by nlinarith [sq_nonneg T]
    nlinarith [sq_nonneg (T ^ 2)]
  have hden2 : 1 / 2 < 1 + t - v * T ^ 2 := by
    have := (le_abs_self v).trans_lt hv; nlinarith [sq_nonneg T]
  have hden1 : (1 : ℝ) < (1 + t) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
  have hnum : |(t - v) * t ^ 3 * T ^ 8| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ht0, abs_of_pos hT_pos]
    have h1 : |t - v| * t ^ 3 ≤ 1 / 8 * (1 / 4096) := mul_le_mul
      ((abs_sub t v).trans (by rw [abs_of_pos ht0]; linarith))
      ((pow_le_pow_left₀ ht0.le ht.le 3).trans (by norm_num)) (by positivity) (by positivity)
    nlinarith [pow_nonneg hT_pos.le 8]
  rw [a112_def]
  change |(t - v) * t ^ 3 * T ^ 8 / ((1 + t) ^ 3 * (1 + t - v * T ^ 2))| ≤ 1 / 2
  have hden_pos : 0 < (1 + t) ^ 3 * (1 + t - v * T ^ 2) := mul_pos (by linarith) (by linarith)
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith

/-- Iterated `HasSum` solution for `P(t; v, 1)` (`\label{11-2lem4}`, `\eqref{11-2lem4e2}`). -/
theorem hasSum_p112GF_one {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| < 1 / 16) :
    HasSum
      (fun j : ℕ ↦
        b112 t (t ^ j * T112 t ^ (2 * j) * v / (1 + t) ^ j) *
          ∏ i ∈ Finset.range j, a112 t (t ^ i * T112 t ^ (2 * i) * v / (1 + t) ^ i))
      (p112GF t v 1) := by
  have ht8 : t < 1 / 8 := by linarith
  set T := T112 t
  let rT : ℝ := t * T ^ 2 / (1 + t)
  have hrT_eq : rT = T - 1 := by
    dsimp only [rT]; field_simp [show 1 + t ≠ 0 by linarith]; exact T112_sq_eq ht0 ht8
  have hrT0 : 0 < rT := by rw [hrT_eq]; linarith [one_add_lt_T112 ht0 ht8]
  have hrT1 : rT < 1 := by rw [hrT_eq]; linarith [T112_lt_one_add_three_halves ht0 ht8]
  let vs : ℕ → ℝ := fun j ↦ t ^ j * T ^ (2 * j) * v / (1 + t) ^ j
  have hvs_eq : ∀ j : ℕ, vs j = v * rT ^ j := fun j ↦ by
    dsimp only [vs, rT]; rw [div_pow, mul_pow, ← pow_mul]; ring
  have hvs_abs : ∀ j : ℕ, |vs j| < 1 / 16 := fun j ↦ by
    rw [hvs_eq, abs_mul, abs_pow, abs_of_pos hrT0]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hrT0.le hrT1.le) (abs_nonneg v)).trans_lt
      (by rwa [mul_one])
  have hiter := hasSum_iterated_linear_eq
    (K := fun _ ↦ (1 : ℝ)) (A := fun j ↦ b112 t (vs j)) (B := fun j ↦ a112 t (vs j))
    (F := fun j ↦ p112GF t (vs j) 1) (C_F := 8) (r := 1 / 2)
    (by norm_num) (by norm_num)
    (fun j ↦ by
      rw [one_mul, show vs (j + 1) = vs j * t * T ^ 2 / (1 + t) by
        rw [hvs_eq, hvs_eq, pow_succ]; dsimp only [rT]; ring]
      linarith [p112GF_one_step ht0 ht (hvs_abs j)])
    (fun _ ↦ le_rfl) (fun j ↦ abs_a112_le_half ht0 ht (hvs_abs j))
    (fun j ↦ abs_p112GF_le (by rw [abs_of_pos ht0]; linarith) (by linarith [hvs_abs j])
      (by norm_num))
  simpa only [div_one, vs, pow_zero, mul_zero, one_mul] using hiter

/-- Explicit iterated `tsum` formula for `P(t; v, 1)` (`\label{11-2lem4}`, `\eqref{11-2lem4e2}`). -/
theorem p112GF_one_eq {t v : ℝ} (ht0 : 0 < t) (ht : t < 1 / 16) (hv : |v| < 1 / 16) :
    p112GF t v 1 =
      ∑' j : ℕ,
        b112 t (t ^ j * T112 t ^ (2 * j) * v / (1 + t) ^ j) *
          ∏ i ∈ Finset.range j, a112 t (t ^ i * T112 t ^ (2 * i) * v / (1 + t) ^ i) :=
  (hasSum_p112GF_one ht0 ht hv).tsum_eq.symm

/-! ### Main generating function for `c_n(11-2)` (Theorem 3.17) -/

private lemma hasSum_c21_112_eq_p112GF {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 32) :
    HasSum (fun n : ℕ ↦ (c21 1 1 2 (n + 1) : ℝ) * t ^ (n + 1))
      ((1 + t) * (1 - t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) / (2 * t) +
        (t ^ 2 * T112 t / (1 + t)) * p112GF t (t * T112 t / (1 + t)) 1) := by
  have ht16 : t < 1 / 16 := by linarith
  have ht8 : t < 1 / 8 := by linarith
  set S := Real.sqrt (1 - 2 * t - 3 * t ^ 2)
  set T := T112 t
  set q : ℝ := t * T / (1 + t)
  have hT_pos : 0 < T := by linarith [one_add_lt_T112 ht0 ht8]
  have hT_lt := T112_lt_one_add_three_halves ht0 ht8
  have h1t : 1 + t ≠ 0 := by linarith
  have hq0 : 0 < q := div_pos (mul_pos ht0 hT_pos) (by linarith)
  have hq_abs : |q| < 1 / 16 := by
    rw [abs_of_pos hq0]; dsimp only [q]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hmotz_sum : HasSum (fun n : ℕ ↦ (Nat.motzkin n : ℝ) * t ^ (n + 1)) (T - 1) := by
    have h1 := (summable_norm_m112GF (t := t) (v := 1) (by rw [abs_of_pos ht0]; exact ht16)
      (by norm_num)).of_norm.hasSum
    rw [← m112GF_def, m112GF_one_eq ht0 ht16] at h1
    exact h1.congr_fun fun n ↦ by
      simp only [one_pow, mul_one, ← Nat.cast_sum, sum_m112_eq_motzkin (n := n + 1) (by omega),
        Nat.add_sub_cancel]
  let D : ℕ → ℕ → ℝ := fun k d ↦
    (∑ i ∈ Finset.range (d + 1), (m112 (i + 1) (k + 1) : ℝ) * (p112 (d - i) (k + 1) : ℝ)) *
      t ^ (d + 2)
  have hD_col : ∀ k, HasSum (fun d ↦ D k d)
      (t * q ^ (k + 1) * (1 + ∑' r : ℕ, (p112 (r + 1) (k + 1) : ℝ) * t ^ (r + 1))) := fun k ↦ by
    have hm_sum : HasSum (fun i : ℕ ↦ (m112 (i + 1) (k + 1) : ℝ) * t ^ (i + 1)) (q ^ (k + 1)) := by
      have hcol := hasSum_m112_column ht0 ht16 (j := k + 1) (Nat.succ_pos k)
      rw [two_mul_div_add_sqrt_eq ht0 ht8] at hcol
      refine (hasSum_nat_add_iff'
        (f := fun i : ℕ ↦ (m112 (i + 1) (k + 1) : ℝ) * t ^ (i + 1)) k).mp ?_
      rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [m112_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul],
        sub_zero]
      exact hcol.congr_fun fun n ↦ by rw [show n + k + 1 = n + (k + 1) by omega]
    have hm_norm : Summable fun i : ℕ ↦ ‖(m112 (i + 1) (k + 1) : ℝ) * t ^ (i + 1)‖ :=
      hm_sum.summable.congr fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp_norm : Summable fun r : ℕ ↦ ‖(p112 r (k + 1) : ℝ) * t ^ r‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) (by linarith : 4 * t < 1)).mul_left
          ((2 : ℝ) ^ (k + 2)))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      have : (p112 r (k + 1) : ℝ) ≤ 4 ^ r * 2 ^ (k + 2) := by exact_mod_cast p112_le r (k + 1)
      nlinarith [pow_nonneg ht0.le r]
    have hcp := tsum_cauchy_product hm_norm hp_norm
    rw [hm_sum.tsum_eq, hp_norm.of_norm.tsum_eq_zero_add, p112_zero, Nat.cast_one, pow_zero,
      mul_one] at hcp
    have hsum := ((summable_norm_cauchy_product hm_norm hp_norm).of_norm.mul_left t).hasSum
    rw [tsum_mul_left, ← hcp, ← mul_assoc] at hsum
    refine hsum.congr_fun fun d ↦ ?_
    dsimp only [D]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : t ^ (i + 1) * t ^ (d - i) * t = t ^ (d + 2) := by
      rw [← pow_add, ← pow_succ, show i + 1 + (d - i) + 1 = d + 2 by omega]
    linear_combination -(m112 (i + 1) (k + 1) : ℝ) * (p112 (d - i) (k + 1) : ℝ) * hpow
  let E : ℕ → ℕ → ℝ := fun r k ↦ (p112 (r + 1) (k + 1) : ℝ) * q ^ k * t ^ (r + 1)
  have hE_row : ∀ r, (∑' k, E r k) =
      (∑' k, (∑ b ∈ Finset.Icc 1 (k + 1),
        (p112Start (r + 1) (k + 1) b : ℝ) * (1 : ℝ) ^ (b - 1)) * q ^ k) * t ^ (r + 1) := fun r ↦ by
    dsimp only [E]; rw [tsum_mul_right]
    exact congrArg (· * t ^ (r + 1)) (tsum_congr fun k ↦ by rw [sum_p112Start_one])
  have hE_col : ∀ r, Summable fun k ↦ E r k := fun r ↦
    ((summable_norm_p112GF_inner r (v := q) (u := 1) (by linarith) (by norm_num)).of_norm.mul_right
      (t ^ (r + 1))).congr fun k ↦ by dsimp only [E]; rw [sum_p112Start_one]
  have hE_outer : Summable fun r ↦ ∑' k, E r k :=
    ((summable_norm_p112GF (t := t) (v := q) (u := 1) (by rw [abs_of_pos ht0]; linarith)
      (by linarith) (by norm_num)).of_norm).congr fun r ↦ (hE_row r).symm
  obtain ⟨_, hE_tsum, hE_swap⟩ :=
    tsum_swap_nonneg (fun _ _ ↦ by dsimp only [E]; positivity) hE_col hE_outer
  have hE_total : ∑' k, ∑' r, E r k = p112GF t q 1 := by
    rw [hE_swap, p112GF_def]; exact tsum_congr hE_row
  have hD_outer_eq : (fun k ↦ ∑' d, D k d) = fun k ↦ t * q * q ^ k + t * q * (∑' r, E r k) := by
    ext k; rw [(hD_col k).tsum_eq]
    have hEk : ∑' r, E r k = (∑' r, (p112 (r + 1) (k + 1) : ℝ) * t ^ (r + 1)) * q ^ k := by
      dsimp only [E]; rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
    rw [hEk, pow_succ']; ring
  have hgeom_q : Summable fun k ↦ t * q * q ^ k :=
    (summable_geometric_of_lt_one hq0.le (by linarith [abs_of_pos hq0])).mul_left (t * q)
  obtain ⟨_, hD_row_sum, hD_swap⟩ := tsum_swap_nonneg
    (fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    (fun k ↦ (hD_col k).summable)
    (by rw [hD_outer_eq]; exact hgeom_q.add (hE_tsum.mul_left (t * q)))
  have hD_total : ∑' d, ∑' k, D k d = t * q / (1 - q) + t * q * p112GF t q 1 := by
    rw [hD_swap, hD_outer_eq, hgeom_q.tsum_add (hE_tsum.mul_left (t * q)),
      tsum_mul_left, tsum_geometric_of_lt_one hq0.le (by linarith [abs_of_pos hq0]),
      ← div_eq_mul_inv, tsum_mul_left, hE_total]
  let tail : ℕ → ℝ := fun n ↦
    (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 i,
      (m112 i j : ℝ) * (p112 (n - i) j : ℝ)) * t ^ (n + 1)
  have htail_sum : HasSum tail (t * q / (1 - q) + t * q * p112GF t q 1) := by
    refine (hasSum_nat_add_iff' (f := tail) 1).mp ?_
    rw [Finset.sum_range_one, show tail 0 = 0 by simp [tail], sub_zero]
    have h1 := hD_row_sum.hasSum; rw [hD_total] at h1
    refine h1.congr_fun fun d ↦ ?_
    change tail (d + 1) = ∑' k, D k d; symm
    rw [tsum_eq_sum (s := Finset.range (d + 1)) fun k hk ↦ by
      rw [Finset.mem_range] at hk; dsimp only [D]
      rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [m112_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul],
        zero_mul]]
    dsimp only [D, tail]; rw [← Finset.sum_mul, Finset.sum_comm, sum_Icc_one_eq_sum_range]
    refine congrArg (· * t ^ (d + 2)) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [sum_Icc_one_eq_sum_range, show d + 1 - (i + 1) = d - i by omega]
    exact (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
      rw [Finset.mem_range] at hk; rw [m112_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]).symm
  have htotal := hmotz_sum.add htail_sum
  have halg : (T - 1) + (t * q / (1 - q) + t * q * p112GF t q 1) =
      (1 + t) * (1 - t - S) / (2 * t) + (t ^ 2 * T / (1 + t)) * p112GF t q 1 := by
    have h1q : 1 - q = 1 / T := by
      dsimp only [q]; field_simp [h1t, hT_pos.ne']; linarith [T112_sq_eq ht0 ht8]
    have hterm1 : t * q / (1 - q) = t * (T - 1) := by
      rw [h1q]; dsimp only [q]; field_simp [h1t, hT_pos.ne']; exact T112_sq_eq ht0 ht8
    have hTsub : (1 + t) * (T - 1) = (1 + t) * (1 - t - S) / (2 * t) := by
      dsimp only [T, S]; rw [T112_def]; field_simp [ht0.ne']; ring
    rw [hterm1, show t * q = t ^ 2 * T / (1 + t) by dsimp only [q]; ring]; linear_combination hTsub
  rw [halg] at htotal
  refine htotal.congr_fun fun n ↦ ?_
  dsimp only [tail]
  rw [c21_112_eq_motzkin_add_sum (n := n + 1) (by omega), Nat.add_sub_cancel, Nat.cast_add,
    add_mul, Nat.cast_sum]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.cast_mul, show n + 1 - i - 1 = n - i by omega]

/-- Main generating function for `11-2`-avoiding Catalan words (`\label{11-2th}`,
`\eqref{11-2the1}`), `HasSum` form for `0 < t < 1 / 32`. -/
theorem hasSum_c21_112 {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 32) :
    HasSum (fun n : ℕ ↦ (c21 1 1 2 (n + 1) : ℝ) * t ^ (n + 1))
      ((1 + t) * (1 - t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) / (2 * t) +
        (t ^ 2 * T112 t / (1 + t)) *
          ∑' j : ℕ,
            b112 t (t ^ (j + 1) * T112 t ^ (2 * j + 1) / (1 + t) ^ (j + 1)) *
              ∏ i ∈ Finset.range j,
                a112 t (t ^ (i + 1) * T112 t ^ (2 * i + 1) / (1 + t) ^ (i + 1))) := by
  have ht8 : t < 1 / 8 := by linarith
  have hT_pos : 0 < T112 t := by linarith [one_add_lt_T112 ht0 ht8]
  have hT_lt := T112_lt_one_add_three_halves ht0 ht8
  have hq_abs : |t * T112 t / (1 + t)| < 1 / 16 := by
    rw [abs_of_pos (div_pos (mul_pos ht0 hT_pos) (by linarith)), div_lt_iff₀ (by linarith)]
    nlinarith
  have hmain := hasSum_c21_112_eq_p112GF ht0 ht
  rw [p112GF_one_eq ht0 (by linarith) hq_abs] at hmain
  have harg : ∀ k : ℕ,
      t ^ k * T112 t ^ (2 * k) * (t * T112 t / (1 + t)) / (1 + t) ^ k =
        t ^ (k + 1) * T112 t ^ (2 * k + 1) / (1 + t) ^ (k + 1) := fun k ↦ by
    rw [pow_succ t, pow_succ (T112 t), pow_succ (1 + t)]; field_simp [show 1 + t ≠ 0 by linarith]
  simpa only [harg] using hmain

/-- Main generating function for `11-2`-avoiding Catalan words (`\label{11-2th}`,
`\eqref{11-2the1}`), `tsum` form for `0 < t < 1 / 32`. -/
theorem tsum_c21_112_eq {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 32) :
    ∑' n : ℕ, (c21 1 1 2 (n + 1) : ℝ) * t ^ (n + 1) =
      (1 + t) * (1 - t - Real.sqrt (1 - 2 * t - 3 * t ^ 2)) / (2 * t) +
        (t ^ 2 * T112 t / (1 + t)) *
          ∑' j : ℕ,
            b112 t (t ^ (j + 1) * T112 t ^ (2 * j + 1) / (1 + t) ^ (j + 1)) *
              ∏ i ∈ Finset.range j,
                a112 t (t ^ (i + 1) * T112 t ^ (2 * i + 1) / (1 + t) ^ (i + 1)) :=
  (hasSum_c21_112 ht0 ht).tsum_eq

end Papers.arxiv_2405_12435
