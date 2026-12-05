module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2406_13328.CoeffBounds
import Papers.arxiv_2406_13328.LogDerivSubordination
import Papers.arxiv_2406_13328.QuotientSubordination
import Papers.arxiv_2406_13328.SubordinationBounds
import Papers.arxiv_2406_13328.TailAndSectionBounds

/-!
# Inequalities and Radii of Close-to-Convexity and Starlikeness for Sections

Formalization of Section 3.2 of *"Radii for sections of functions convex in one direction"*
(`arXiv:2406.13328`), proving Theorems 3.4, 3.5, and 3.6 for functions in the class
$\mathcal{G} = \mathcal{G}(1)$ (`InClassG`):

- Theorem 3.4 (`\label{Th2.5}`, `\eqref{2.16}`): sharp remainder estimate for
  `s_n(z; f) / f(z) - 1` on `Metric.ball (0 : ℂ) 1` (`n ≥ 2`), both in `dslope` form
  (`norm_dslope_sectionPoly_div_dslope_sub_one_le`) and away from `0`
  (`norm_sectionPoly_div_sub_one_le`).
- Theorem 3.5: positivity of `(deriv (sectionPoly n f) z).re` on
  `Metric.closedBall (0 : ℂ) (6321 / 10000)` for `n ≥ 17` (`re_deriv_sectionPoly_pos_of_le`),
  implying `IsCloseToConvexOn (sectionPoly n f) (6321 / 10000)`
  (`isCloseToConvexOn_sectionPoly_of_ge_seventeen`).
- Theorem 3.6: starlikeness of `sectionPoly n f` on
  `Metric.closedBall (0 : ℂ) (5698 / 10000)` and `Metric.ball (0 : ℂ) (5698 / 10000)` for `n ≥ 10`
  (`isStarlikeOnClosed_sectionPoly_of_ge_ten`, `isStarlikeOn_sectionPoly_of_ge_ten`).
- Joint non-vacuity instantiation on `extremalTwo 1 ∈ InClassG`
  (`extremalTwo_one_sectionInequalities_witness`).

## Main declarations

- `Papers.arxiv_2406_13328.norm_dslope_sectionPoly_div_dslope_sub_one_le`
- `Papers.arxiv_2406_13328.norm_sectionPoly_div_sub_one_le`
- `Papers.arxiv_2406_13328.re_deriv_sectionPoly_pos_of_le`
- `Papers.arxiv_2406_13328.isCloseToConvexOn_sectionPoly_of_ge_seventeen`
- `Papers.arxiv_2406_13328.isStarlikeOnClosed_sectionPoly_of_ge_ten`
- `Papers.arxiv_2406_13328.isStarlikeOn_sectionPoly_of_ge_ten`
- `Papers.arxiv_2406_13328.extremalTwo_one_sectionInequalities_witness`
- `Papers.arxiv_2406_13328.extremalTwo_half_quotient_coeff_counterexample`

## Source correspondence

In `maing.tex`:
- Section 3.2, Theorem 3.4 (`\label{Th2.5}`, `\eqref{2.16}`, `maing.tex:426-494`):
  `norm_dslope_sectionPoly_div_dslope_sub_one_le`, `norm_sectionPoly_div_sub_one_le`,
  `extremalTwo_half_quotient_coeff_counterexample`.
- Section 3.2, Theorem 3.5 (`\label{Th2.6}`, `maing.tex:511-531`):
  `re_deriv_sectionPoly_pos_of_le`, `isCloseToConvexOn_sectionPoly_of_ge_seventeen`.
- Section 3.2, Theorem 3.6 (`\label{Th2.7}`, `maing.tex:546-576`):
  `isStarlikeOnClosed_sectionPoly_of_ge_ten`, `isStarlikeOn_sectionPoly_of_ge_ten`.

## Formalization Notes

In `maing.tex` (`arXiv:2406.13328v1`, proof of Theorem 3.4):
- At `maing.tex:435`, the expansion of $z/f(z) = 1 + b_1 z + b_2 z^2 + \dots$ prints
  $b_2 = a_2^2 + a_3$ instead of $b_2 = a_2^2 - a_3$.
- At `maing.tex:461`, `\eqref{2.20}` prints $|e_n| = (n+1)|a_{n+1}|$ instead of
  $|e_n| = |a_{n+1}|$.
`extremalTwo_half_quotient_coeff_counterexample` refutes both printed identities on
`extremalTwo (1 / 2) ∈ InClassG` at `n = 2` (`5 / 48 ≠ 1 / 48` and `1 / 24 ≠ 1 / 8`).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Internal Taylor-series and Cauchy-product helpers -/

section Helpers

private lemma taylorCoeffZero_sub_on_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ f₁ z - f₂ z) m =
      Complex.taylorCoeffZero f₁ m - Complex.taylorCoeffZero f₂ m :=
  Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ f₁ z - f₂ z)
    (a := fun k ↦ Complex.taylorCoeffZero f₁ k - Complex.taylorCoeffZero f₂ k)
    (fun _ hz ↦ ((Complex.hasSum_taylorCoeffZero_mul_pow hf₁ hz).sub
      (Complex.hasSum_taylorCoeffZero_mul_pow hf₂ hz)).congr_fun fun _ ↦ by ring) m

private lemma taylorCoeffZero_const_one (m : ℕ) :
    Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m = if m = 0 then 1 else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) 1 := fun w _ ↦ by
    have h0 : (∑ k ∈ Finset.range 1, a k * w ^ k) = 1 := by simp [a]
    rw [← h0]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by rw [Finset.mem_range] at hk; omega
      simp [a, hk0]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum m

private lemma taylorCoeffZero_mul_eq_cauchy {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (m : ℕ) :
    Complex.taylorCoeffZero (fun w ↦ f w * g w) m =
      ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero f j * Complex.taylorCoeffZero g (m - j) := by
  have hS : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1),
        Complex.taylorCoeffZero f j * Complex.taylorCoeffZero g (k - j)) * w ^ k)
        (f w * g w) := by
    intro w hw
    have hw_lt : (‖w‖₊ : ENNReal) < 1 := ENNReal.coe_lt_one_iff.mpr (mem_ball_zero_iff.mp hw)
    have hfp_f := Complex.hasFPowerSeriesOnBall_taylorCoeffZero hf
    have hfp_g := Complex.hasFPowerSeriesOnBall_taylorCoeffZero hg
    have hf_norm : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f k * w ^ k‖) := by
      have hs := (FormalMultilinearSeries.ofScalars ℂ
        (Complex.taylorCoeffZero f)).summable_norm_apply
        (mem_eball_zero_iff.mpr (hw_lt.trans_le hfp_f.r_le))
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      exact hs.congr fun k ↦ by rw [norm_mul, norm_pow, mul_comm]
    have hg_norm : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero g k * w ^ k‖) := by
      have hs := (FormalMultilinearSeries.ofScalars ℂ
        (Complex.taylorCoeffZero g)).summable_norm_apply
        (mem_eball_zero_iff.mpr (hw_lt.trans_le hfp_g.r_le))
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
      exact hs.congr fun k ↦ by rw [norm_mul, norm_pow, mul_comm]
    have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [(Complex.hasSum_taylorCoeffZero_mul_pow hf hw).tsum_eq,
      (Complex.hasSum_taylorCoeffZero_mul_pow hg hw).tsum_eq] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjk]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hS m

private lemma hasSum_norm_le_tsum {α : Type*} {f : α → ℂ} {s : ℂ} {b : α → ℝ}
    (hs : HasSum f s) (hb : Summable b) (hle : ∀ a, ‖f a‖ ≤ b a) : ‖s‖ ≤ ∑' a, b a := by
  have hsn : Summable (fun a ↦ ‖f a‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hb
  rw [← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hb)

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : InClassG f) (k : ℕ) :
    Complex.taylorCoeffZero (dslope f 0) k = Complex.taylorCoeffZero f (k + 1) := by
  have hq : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | j + 1 => Complex.taylorCoeffZero (dslope f 0) j
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a, zero_mul, sub_zero]
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z]
    exact ((Complex.hasSum_taylorCoeffZero_mul_pow hq hz).mul_left z).congr_fun fun j ↦ by
      rw [pow_succ']; ring
  exact (Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)).symm

private lemma dslope_sectionPoly_eq_sum {f : ℂ → ℂ} (hdf0 : deriv f 0 = 1) {n : ℕ}
    (hn : 1 ≤ n) (z : ℂ) :
    dslope (sectionPoly n f) 0 z =
      ∑ j ∈ Finset.range n, Complex.taylorCoeffZero f (j + 1) * z ^ j := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, deriv_sectionPoly_zero hn hdf0]
    symm
    rw [Finset.sum_eq_single 0]
    · simp [Complex.taylorCoeffZero_one, hdf0]
    · intro j _ hj0; simp [zero_pow hj0]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  · rw [dslope_of_ne _ hz0, slope_def_field, sectionPoly_zero, sub_zero, sub_zero,
      sectionPoly_apply, Finset.sum_div]
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

private lemma taylorCoeffZero_dslope_sectionPoly {f : ℂ → ℂ} (hdf0 : deriv f 0 = 1) {n : ℕ}
    (hn : 1 ≤ n) (j : ℕ) :
    Complex.taylorCoeffZero (dslope (sectionPoly n f) 0) j =
      if j < n then Complex.taylorCoeffZero f (j + 1) else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k < n then Complex.taylorCoeffZero f (k + 1) else 0
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * w ^ k) (dslope (sectionPoly n f) 0 w) := fun w _ ↦ by
    have hfin : ∑ k ∈ Finset.range n, a k * w ^ k = dslope (sectionPoly n f) 0 w := by
      rw [dslope_sectionPoly_eq_sum hdf0 hn w]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [a, Finset.mem_range.mp hk]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hkn : ¬ k < n := by rw [Finset.mem_range] at hk; omega
      simp [a, hkn]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum j

private lemma dslope_extremalTwo_one_eq (w : ℂ) :
    dslope (extremalTwo 1) 0 w = 1 - w / 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dslope_same, deriv_extremalTwo (by norm_num : (1 : ℝ) ≠ -1) (mem_ball_self one_pos)]
    norm_num
  · rw [dslope_extremalTwo_of_ne_zero 1 hw]
    have hexp : (1 : ℂ) + (1 : ℝ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [hexp, Complex.cpow_natCast]
    field_simp [hw]
    ring

private lemma sum_Icc_one_fourth_le (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ j) ≤ 1 / 3 := by
  have heq : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ j = (1 - (1 / 4 : ℝ) ^ m) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      ring
  rw [heq k]
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  linarith

private lemma sum_Icc_two_inv_mul_sub_one (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm0, hm1]
    ring

end Helpers

/-! ### 2. Quotient section inequality (Theorem 3.4, `\eqref{2.16}`) -/

section Theorem34

/-- **Theorem 3.4 (`\label{Th2.5}`, `\eqref{2.16}`, `maing.tex:426-494`)**, difference-quotient
form on the entire open unit disk: for `f ∈ InClassG`, `2 ≤ n`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖dslope (sectionPoly n f) 0 z / dslope f 0 z - 1‖ ≤
  ‖z‖ ^ n * (1 / (n * (n + 1)) + 2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖)))`. -/
theorem norm_dslope_sectionPoly_div_dslope_sub_one_le {f : ℂ → ℂ} (hf : InClassG f)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖dslope (sectionPoly n f) 0 z / dslope f 0 z - 1‖ ≤
      ‖z‖ ^ n * (1 / ((n : ℝ) * ((n : ℝ) + 1)) +
        2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let q : ℂ → ℂ := dslope f 0
  let p : ℂ → ℂ := dslope (sectionPoly n f) 0
  let g : ℂ → ℂ := fun w ↦ (q w)⁻¹
  let h₀ : ℂ → ℂ := fun w ↦ (1 - w / 2)⁻¹
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := fun w hw ↦ hf.dslope_ne_zero le_rfl hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hq_diff.inv hq_ne
  have hg0 : Complex.taylorCoeffZero g 0 = 1 := by
    simp [Complex.taylorCoeffZero_zero, g, q, hf.isNormalizedAnalytic.deriv_zero]
  have hh₀_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w / 2 ≠ 0 := fun w hw h ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hw2 : w / 2 = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖w / 2‖ = 1 := by rw [hw2, norm_one]
    rw [norm_div, Complex.norm_ofNat] at hnorm
    linarith
  have hh₀_diff : DifferentiableOn ℂ h₀ (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub (differentiableOn_id.div_const 2)).inv hh₀_ne
  have hsub_g : Complex.IsSubordinate g h₀ := by
    obtain ⟨ω, hω, hω_eq⟩ :=
      Complex.isSubordinate_iff.mp
        (isSubordinate_dslope_extremalTwo hf (by norm_num : (1 : ℝ) ≤ 2))
    refine Complex.isSubordinate_iff.mpr ⟨ω, hω, fun w hw ↦ ?_⟩
    simp only [Function.comp_apply, g, h₀, q, hω_eq hw, dslope_extremalTwo_one_eq]
  have hh₀_coeff : ∀ k : ℕ, Complex.taylorCoeffZero h₀ k = (1 / 2 : ℂ) ^ k := fun k ↦ by
    refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ ?_) k
    have hw2 : ‖w / 2‖ < 1 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.mp hw]
    exact (hasSum_geometric_of_norm_lt_one hw2).congr_fun fun j ↦ by
      rw [← mul_pow]; ring_nf
  have hbk_bd : ∀ k : ℕ, 1 ≤ k → ‖Complex.taylorCoeffZero g k‖ ≤ 1 / Real.sqrt 3 := fun k hk ↦ by
    have hrog := rogosinski_sum_norm_taylorCoeffZero_sq_le hg_diff hh₀_diff hsub_g k
    have hsum_h₀ : (∑ j ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero h₀ j‖ ^ 2) ≤ 1 / 3 := by
      have heq : (∑ j ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero h₀ j‖ ^ 2) =
          ∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hh₀_coeff j, norm_pow, norm_div, norm_one, Complex.norm_ofNat, ← pow_mul,
          mul_comm j 2, pow_mul]
        norm_num
      rw [heq]
      exact sum_Icc_one_fourth_le k
    have hsingle : ‖Complex.taylorCoeffZero g k‖ ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 k, ‖Complex.taylorCoeffZero g j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖Complex.taylorCoeffZero g j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    have hsq : ‖Complex.taylorCoeffZero g k‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := by
    have hp_eq : p = fun w ↦ ∑ j ∈ Finset.range n, Complex.taylorCoeffZero f (j + 1) * w ^ j :=
      funext (dslope_sectionPoly_eq_sum hf.isNormalizedAnalytic.deriv_zero (by omega))
    rw [hp_eq]
    intro w _
    fun_prop
  let h : ℂ → ℂ := fun w ↦ p w * g w - 1
  have hpmul_diff : DifferentiableOn ℂ (fun w ↦ p w * g w) (Metric.ball 0 1) :=
    fun w hw ↦ (hp_diff w hw).mul (hg_diff w hw)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hpmul_diff.sub (differentiableOn_const 1)
  have hqg_id : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w * g w = 1 := fun w hw ↦
    mul_inv_cancel₀ (hq_ne w hw)
  have hqg_coeff : ∀ m : ℕ,
      Complex.taylorCoeffZero (fun w ↦ q w * g w) m =
        Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m := fun m ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ by
      rw [hqg_id w hw]
      exact Complex.hasSum_taylorCoeffZero_mul_pow (differentiableOn_const 1) hw) m
  have hh_lt : ∀ m : ℕ, m < n → Complex.taylorCoeffZero h m = 0 := fun m hm ↦ by
    have hsub := taylorCoeffZero_sub_on_ball hpmul_diff (differentiableOn_const 1) m
    have hcongr : ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero p j * Complex.taylorCoeffZero g (m - j) =
        ∑ j ∈ Finset.range (m + 1),
        Complex.taylorCoeffZero q j * Complex.taylorCoeffZero g (m - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hm
      rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) j,
        taylorCoeffZero_dslope_zero hf j]
      simp only [hjn, ↓reduceIte]
    change Complex.taylorCoeffZero (fun w ↦ p w * g w - 1) m = 0
    rw [hsub, taylorCoeffZero_mul_eq_cauchy hp_diff hg_diff m, hcongr,
      ← taylorCoeffZero_mul_eq_cauchy hq_diff hg_diff m, hqg_coeff m, sub_self]
  have hh_n : Complex.taylorCoeffZero h n = -Complex.taylorCoeffZero f (n + 1) := by
    have hsub := taylorCoeffZero_sub_on_ball hpmul_diff (differentiableOn_const 1) n
    have h1 : Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n =
        Complex.taylorCoeffZero (fun w ↦ q w * g w) n := (hqg_coeff n).symm
    change Complex.taylorCoeffZero (fun w ↦ p w * g w - 1) n = _
    rw [hsub, taylorCoeffZero_mul_eq_cauchy hp_diff hg_diff n, h1,
      taylorCoeffZero_mul_eq_cauchy hq_diff hg_diff n, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range n,
        Complex.taylorCoeffZero p j * Complex.taylorCoeffZero g (n - j) =
        ∑ j ∈ Finset.range n,
        Complex.taylorCoeffZero q j * Complex.taylorCoeffZero g (n - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn := Finset.mem_range.mp hj
      rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) j,
        taylorCoeffZero_dslope_zero hf j]
      simp only [hjn, ↓reduceIte]
    have hpn : Complex.taylorCoeffZero p n = 0 := by
      rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) n]
      simp
    rw [hhead, hpn, zero_mul, add_zero, Nat.sub_self, hg0, mul_one,
      taylorCoeffZero_dslope_zero hf n]
    ring
  have hh_n_bd : ‖Complex.taylorCoeffZero h n‖ ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    rw [hh_n, norm_neg]
    have hc := norm_taylorCoeffZero_le_inClassG hf (by omega : 2 ≤ n + 1)
    have hcast : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) * ((n : ℝ) + 1) := by
      push_cast; ring
    rwa [hcast] at hc
  have hh_tail_bd : ∀ m : ℕ, n + 1 ≤ m → ‖Complex.taylorCoeffZero h m‖ ≤ 2 / Real.sqrt 3 := by
    intro m hm
    have hsub := taylorCoeffZero_sub_on_ball hpmul_diff (differentiableOn_const 1) m
    have hm0 : m ≠ 0 := by omega
    have hc1 : Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m = 0 := by
      rw [taylorCoeffZero_const_one]
      simp only [hm0, ↓reduceIte]
    have hsum_m : Complex.taylorCoeffZero h m =
        ∑ j ∈ Finset.range n,
          Complex.taylorCoeffZero f (j + 1) * Complex.taylorCoeffZero g (m - j) := by
      change Complex.taylorCoeffZero (fun w ↦ p w * g w - 1) m = _
      rw [hsub, hc1, sub_zero, taylorCoeffZero_mul_eq_cauchy hp_diff hg_diff m]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n ≤ m + 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn := Finset.mem_range.mp hj
        rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) j]
        simp only [hjn, ↓reduceIte]
      · intro j _ hjn
        have hj_ge : ¬ j < n := fun hlt ↦ hjn (Finset.mem_range.mpr hlt)
        rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) j]
        simp only [hj_ge, ↓reduceIte, zero_mul]
    rw [hsum_m, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n)]
    have ha1 : Complex.taylorCoeffZero f (0 + 1) * Complex.taylorCoeffZero g (m - 0) =
        Complex.taylorCoeffZero g m := by
      simp [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
    rw [ha1]
    have hnorm_sum : ‖Complex.taylorCoeffZero g m + ∑ j ∈ Finset.Ico 1 n,
        Complex.taylorCoeffZero f (j + 1) * Complex.taylorCoeffZero g (m - j)‖ ≤
        ‖Complex.taylorCoeffZero g m‖ + ∑ j ∈ Finset.Ico 1 n,
          ‖Complex.taylorCoeffZero f (j + 1)‖ * ‖Complex.taylorCoeffZero g (m - j)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)))
    have hterm_le : ∑ j ∈ Finset.Ico 1 n,
        ‖Complex.taylorCoeffZero f (j + 1)‖ * ‖Complex.taylorCoeffZero g (m - j)‖ ≤
        (1 / Real.sqrt 3) * ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      have hbij : ∑ k ∈ Finset.Icc 2 n, (1 / Real.sqrt 3) * (1 / ((k : ℝ) * ((k : ℝ) - 1))) =
          ∑ j ∈ Finset.Ico 1 n, (1 / Real.sqrt 3) *
            (1 / (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1))) := by
        refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
      rw [hbij]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hc := norm_taylorCoeffZero_le_inClassG hf (by omega : 2 ≤ j + 1)
      have hb := hbk_bd (m - j) (by omega)
      rw [mul_comm (1 / Real.sqrt 3)]
      exact mul_le_mul hc hb (norm_nonneg _) ((norm_nonneg _).trans hc)
    have htele : ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
      rw [sum_Icc_two_inv_mul_sub_one n hn]
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    calc
      ‖Complex.taylorCoeffZero g m + ∑ j ∈ Finset.Ico 1 n,
          Complex.taylorCoeffZero f (j + 1) * Complex.taylorCoeffZero g (m - j)‖
          ≤ ‖Complex.taylorCoeffZero g m‖ + ∑ j ∈ Finset.Ico 1 n,
              ‖Complex.taylorCoeffZero f (j + 1)‖ * ‖Complex.taylorCoeffZero g (m - j)‖ :=
            hnorm_sum
      _ ≤ 1 / Real.sqrt 3 + (1 / Real.sqrt 3) *
            ∑ k ∈ Finset.Icc 2 n, 1 / ((k : ℝ) * ((k : ℝ) - 1)) :=
          add_le_add (hbk_bd m (by omega)) hterm_le
      _ ≤ 1 / Real.sqrt 3 + (1 / Real.sqrt 3) * 1 := by gcongr
      _ = 2 / Real.sqrt 3 := by ring
  have hsum_h := Complex.hasSum_taylorCoeffZero_mul_pow hh_diff hz
  have hshift_n := (hasSum_nat_add_iff' n).mpr hsum_h
  have hpart_zero : ∑ m ∈ Finset.range n, Complex.taylorCoeffZero h m * z ^ m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by rw [hh_lt m (Finset.mem_range.mp hm), zero_mul]
  rw [hpart_zero, sub_zero] at hshift_n
  have hshift_n1 := (hasSum_nat_add_iff' 1).mpr hshift_n
  simp only [Finset.sum_range_one, zero_add] at hshift_n1
  have hbound_tail : Summable (fun k : ℕ ↦ (2 / Real.sqrt 3) * ‖z‖ ^ (k + n + 1)) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz1).comp_injective
      (fun a b (hab : a + n + 1 = b + n + 1) ↦ by omega)).mul_left (2 / Real.sqrt 3)
  have hterm_tail : ∀ k : ℕ, ‖Complex.taylorCoeffZero h (k + 1 + n) * z ^ (k + 1 + n)‖ ≤
      (2 / Real.sqrt 3) * ‖z‖ ^ (k + n + 1) := fun k ↦ by
    rw [norm_mul, norm_pow, show k + 1 + n = k + n + 1 by omega]
    exact mul_le_mul_of_nonneg_right (hh_tail_bd (k + n + 1) (by omega))
      (pow_nonneg (norm_nonneg z) _)
  have hnorm_tail := hasSum_norm_le_tsum hshift_n1 hbound_tail hterm_tail
  have htail_val : (∑' k : ℕ, (2 / Real.sqrt 3) * ‖z‖ ^ (k + n + 1)) =
      ‖z‖ ^ n * (2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) := by
    rw [tsum_mul_left]
    have h1 : (∑' k : ℕ, ‖z‖ ^ (k + n + 1)) = ‖z‖ ^ (n + 1) * ∑' k : ℕ, ‖z‖ ^ k := by
      simp_rw [show ∀ k : ℕ, k + n + 1 = (n + 1) + k by intro k; omega, pow_add, tsum_mul_left]
    rw [h1, tsum_geometric_of_lt_one (norm_nonneg z) hz1, pow_succ]
    field_simp [(Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)), sub_ne_zero.mpr hz1.ne']
  have hh_eq : dslope (sectionPoly n f) 0 z / dslope f 0 z - 1 = h z := by
    simp only [h, p, g, q, div_eq_mul_inv]
  rw [hh_eq]
  calc
    ‖h z‖ = ‖Complex.taylorCoeffZero h n * z ^ n +
        (h z - Complex.taylorCoeffZero h n * z ^ n)‖ := by ring_nf
    _ ≤ ‖Complex.taylorCoeffZero h n * z ^ n‖ +
          ‖h z - Complex.taylorCoeffZero h n * z ^ n‖ := norm_add_le _ _
    _ ≤ (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ‖z‖ ^ n +
          ‖z‖ ^ n * (2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) := by
        refine add_le_add ?_ (hnorm_tail.trans_eq htail_val)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right hh_n_bd (pow_nonneg (norm_nonneg z) n)
    _ = ‖z‖ ^ n * (1 / ((n : ℝ) * ((n : ℝ) + 1)) +
          2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) := by ring

/-- **Theorem 3.4 (`\label{Th2.5}`, `\eqref{2.16}`, `maing.tex:426-494`)**, punctured-disk form:
for `f ∈ InClassG`, `2 ≤ n`, `z ∈ Metric.ball (0 : ℂ) 1` with `z ≠ 0`,
`‖sectionPoly n f z / f z - 1‖ ≤
  ‖z‖ ^ n * (1 / (n * (n + 1)) + 2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖)))`. -/
theorem norm_sectionPoly_div_sub_one_le {f : ℂ → ℂ} (hf : InClassG f)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖sectionPoly n f z / f z - 1‖ ≤
      ‖z‖ ^ n * (1 / ((n : ℝ) * ((n : ℝ) + 1)) +
        2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) := by
  have hdsl : dslope (sectionPoly n f) 0 z / dslope f 0 z = sectionPoly n f z / f z := by
    rw [dslope_of_ne _ hz0, slope_def_field, sectionPoly_zero, sub_zero, sub_zero,
      hf.isNormalizedAnalytic.dslope_eq_div hz0, div_div_div_cancel_right₀ hz0]
  rw [← hdsl]
  exact norm_dslope_sectionPoly_div_dslope_sub_one_le hf hn hz

end Theorem34

/-! ### 3. Elementary complex-disk real-part positivity lemmas -/

section DiskPositivity

private lemma norm_sub_one_le_im_re_bounds {u : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu : ‖u - 1‖ ≤ r) :
    u ≠ 0 ∧ 0 < u.re ∧ |u.im| ≤ r * ‖u‖ ∧ Real.sqrt (1 - r ^ 2) * ‖u‖ ≤ u.re := by
  have hsq_u : (u.re - 1) ^ 2 + u.im ^ 2 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simpa [← sq] using h
  have hre_sub_sq : (u.re - 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg u.im]
  have hre_ge : 1 - r ≤ u.re := by
    have hab : |u.re - 1| ≤ r := by
      have h := Real.sqrt_le_sqrt hre_sub_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr0] at h
    linarith [(abs_le.mp hab).1]
  have hre_pos : 0 < u.re := by linarith
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hre_pos
  have hnorm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have him_sq : u.im ^ 2 ≤ (r * ‖u‖) ^ 2 := by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hid : r ^ 2 * ‖u‖ ^ 2 - u.im ^ 2 =
        (u.re - (1 - r ^ 2)) ^ 2 + (1 - r ^ 2) * (r ^ 2 - (u.re - 1) ^ 2 - u.im ^ 2) := by
      rw [hnorm_sq]; ring
    have hnonneg : 0 ≤ (1 - r ^ 2) * (r ^ 2 - (u.re - 1) ^ 2 - u.im ^ 2) :=
      mul_nonneg h1r2.le (by linarith)
    nlinarith [sq_nonneg (u.re - (1 - r ^ 2))]
  have him_abs : |u.im| ≤ r * ‖u‖ := by
    have h := Real.sqrt_le_sqrt him_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hr0 (norm_nonneg u))] at h
  have hre_sq : (Real.sqrt (1 - r ^ 2) * ‖u‖) ^ 2 ≤ u.re ^ 2 := by
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt h1r2]
    nlinarith [hnorm_sq, him_sq]
  have hre_lower : Real.sqrt (1 - r ^ 2) * ‖u‖ ≤ u.re := by
    have h := Real.sqrt_le_sqrt hre_sq
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)),
      Real.sqrt_sq hre_pos.le] at h
  exact ⟨hu0, hre_pos, him_abs, hre_lower⟩

private lemma re_mul_pos_of_norm_sub_one_le {u v : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsum : r₁ ^ 2 + r₂ ^ 2 < 1) (hu : ‖u - 1‖ ≤ r₁) (hv : ‖v - 1‖ ≤ r₂) :
    0 < (u * v).re := by
  have hr₁1 : r₁ < 1 := by nlinarith [sq_nonneg r₂]
  have hr₂1 : r₂ < 1 := by nlinarith [sq_nonneg r₁]
  obtain ⟨hu0, _, hu_im, hu_re⟩ := norm_sub_one_le_im_re_bounds hr₁ hr₁1 hu
  obtain ⟨hv0, _, hv_im, hv_re⟩ := norm_sub_one_le_im_re_bounds hr₂ hr₂1 hv
  have him_mul : u.im * v.im ≤ (r₁ * r₂) * (‖u‖ * ‖v‖) := by
    calc
      u.im * v.im ≤ |u.im| * |v.im| := le_trans (le_abs_self _) (abs_mul u.im v.im ▸ le_rfl)
      _ ≤ (r₁ * ‖u‖) * (r₂ * ‖v‖) :=
          mul_le_mul hu_im hv_im (abs_nonneg _) (mul_nonneg hr₁ (norm_nonneg u))
      _ = (r₁ * r₂) * (‖u‖ * ‖v‖) := by ring
  have hre_mul : Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₂ ^ 2) * (‖u‖ * ‖v‖) ≤
      u.re * v.re := by
    calc
      Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₂ ^ 2) * (‖u‖ * ‖v‖)
          = (Real.sqrt (1 - r₁ ^ 2) * ‖u‖) * (Real.sqrt (1 - r₂ ^ 2) * ‖v‖) := by ring
      _ ≤ u.re * v.re := mul_le_mul hu_re hv_re (by positivity) (by positivity)
  have hsqrt_gt : r₁ * r₂ < Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₂ ^ 2) := by
    have hsq : (r₁ * r₂) ^ 2 < (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₂ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hnorm_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)
  rw [Complex.mul_re]
  nlinarith

private lemma abs_im_mul_conj_le {u w : ℂ} {r₁ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁1 : r₁ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃1 : r₃ < 1)
    (hprod : r₁ * r₃ ≤ Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2))
    (hu : ‖u - 1‖ ≤ r₁) (hw : ‖w - 1‖ ≤ r₃) :
    |(u * starRingEnd ℂ w).im| ≤
      (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * (‖u‖ * ‖w‖) := by
  obtain ⟨_, hu_pos, hu_im, hu_re⟩ := norm_sub_one_le_im_re_bounds hr₁ hr₁1 hu
  obtain ⟨_, hw_pos, hw_im, hw_re⟩ := norm_sub_one_le_im_re_bounds hr₃ hr₃1 hw
  set c₁ : ℝ := Real.sqrt (1 - r₁ ^ 2)
  set c₃ : ℝ := Real.sqrt (1 - r₃ ^ 2)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hc₃_pos : 0 < c₃ := Real.sqrt_pos.mpr (by nlinarith)
  have hnu : u.re ^ 2 + |u.im| ^ 2 = ‖u‖ ^ 2 := by
    rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hnw : w.re ^ 2 + |w.im| ^ 2 = ‖w‖ ^ 2 := by
    rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hc₁_sq : c₁ ^ 2 + r₁ ^ 2 = 1 := by
    dsimp only [c₁]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hc₃_sq : c₃ ^ 2 + r₃ ^ 2 = 1 := by
    dsimp only [c₃]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hstep1 : |u.im| * w.re + u.re * |w.im| ≤ r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im| := by
    have hden_pos : 0 < u.re + c₁ * ‖u‖ := by positivity
    have hdiff_id : (u.re - c₁ * ‖u‖) * (u.re + c₁ * ‖u‖) =
        (r₁ * ‖u‖ - |u.im|) * (r₁ * ‖u‖ + |u.im|) := by
      have h1 : (r₁ * ‖u‖) ^ 2 + (c₁ * ‖u‖) ^ 2 = ‖u‖ ^ 2 := by
        linear_combination (‖u‖ ^ 2) * hc₁_sq
      linarith [hnu]
    have hfac : 0 ≤ w.re * (u.re + c₁ * ‖u‖) - |w.im| * (r₁ * ‖u‖ + |u.im|) := by
      have h1 : c₃ * ‖w‖ * u.re ≥ |w.im| * |u.im| := by
        calc
          c₃ * ‖w‖ * u.re ≥ c₃ * ‖w‖ * (c₁ * ‖u‖) :=
              mul_le_mul_of_nonneg_left hu_re (by positivity)
          _ = (c₁ * c₃) * (‖u‖ * ‖w‖) := by ring
          _ ≥ (r₁ * r₃) * (‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (r₃ * ‖w‖) * (r₁ * ‖u‖) := by ring
          _ ≥ (r₃ * ‖w‖) * |u.im| := mul_le_mul_of_nonneg_left hu_im (by positivity)
          _ ≥ |w.im| * |u.im| := mul_le_mul_of_nonneg_right hw_im (abs_nonneg _)
      have h2 : w.re * u.re ≥ c₃ * ‖w‖ * u.re := mul_le_mul_of_nonneg_right hw_re hu_pos.le
      have h3 : w.re * (c₁ * ‖u‖) ≥ |w.im| * (r₁ * ‖u‖) := by
        calc
          w.re * (c₁ * ‖u‖) ≥ (c₃ * ‖w‖) * (c₁ * ‖u‖) :=
              mul_le_mul_of_nonneg_right hw_re (by positivity)
          _ = (c₁ * c₃) * (‖u‖ * ‖w‖) := by ring
          _ ≥ (r₁ * r₃) * (‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (r₃ * ‖w‖) * (r₁ * ‖u‖) := by ring
          _ ≥ |w.im| * (r₁ * ‖u‖) := mul_le_mul_of_nonneg_right hw_im (by positivity)
      linarith
    have hmul_nn : 0 ≤ (r₁ * ‖u‖ - |u.im|) *
        (w.re * (u.re + c₁ * ‖u‖) - |w.im| * (r₁ * ‖u‖ + |u.im|)) :=
      mul_nonneg (sub_nonneg.mpr hu_im) hfac
    have hid2 : ((r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im|) - (|u.im| * w.re + u.re * |w.im|)) *
        (u.re + c₁ * ‖u‖) =
        (r₁ * ‖u‖ - |u.im|) * (w.re * (u.re + c₁ * ‖u‖) - |w.im| * (r₁ * ‖u‖ + |u.im|)) := by
      linear_combination -|w.im| * hdiff_id
    have hnonneg : 0 ≤ (r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im|) - (|u.im| * w.re + u.re * |w.im|) :=
      nonneg_of_mul_nonneg_left (hid2 ▸ hmul_nn) hden_pos
    linarith
  have hstep2 : r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im| ≤
      (r₁ * c₃ + r₃ * c₁) * (‖u‖ * ‖w‖) := by
    have hden_pos : 0 < w.re + c₃ * ‖w‖ := by positivity
    have hdiff_id : (w.re - c₃ * ‖w‖) * (w.re + c₃ * ‖w‖) =
        (r₃ * ‖w‖ - |w.im|) * (r₃ * ‖w‖ + |w.im|) := by
      have h1 : (r₃ * ‖w‖) ^ 2 + (c₃ * ‖w‖) ^ 2 = ‖w‖ ^ 2 := by
        linear_combination (‖w‖ ^ 2) * hc₃_sq
      linarith [hnw]
    have hfac : 0 ≤ c₁ * (w.re + c₃ * ‖w‖) - r₁ * (r₃ * ‖w‖ + |w.im|) := by
      have h1 : c₁ * w.re ≥ r₁ * |w.im| := by
        calc
          c₁ * w.re ≥ c₁ * (c₃ * ‖w‖) := mul_le_mul_of_nonneg_left hw_re hc₁_pos.le
          _ = (c₁ * c₃) * ‖w‖ := by ring
          _ ≥ (r₁ * r₃) * ‖w‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg w)
          _ = r₁ * (r₃ * ‖w‖) := by ring
          _ ≥ r₁ * |w.im| := mul_le_mul_of_nonneg_left hw_im hr₁
      have h2 : c₁ * (c₃ * ‖w‖) ≥ r₁ * (r₃ * ‖w‖) := by
        calc
          c₁ * (c₃ * ‖w‖) = (c₁ * c₃) * ‖w‖ := by ring
          _ ≥ (r₁ * r₃) * ‖w‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg w)
          _ = r₁ * (r₃ * ‖w‖) := by ring
      linarith
    have hmul_nn : 0 ≤ ‖u‖ * ((r₃ * ‖w‖ - |w.im|) *
        (c₁ * (w.re + c₃ * ‖w‖) - r₁ * (r₃ * ‖w‖ + |w.im|))) :=
      mul_nonneg (norm_nonneg u) (mul_nonneg (sub_nonneg.mpr hw_im) hfac)
    have hid2 : (((r₁ * c₃ + r₃ * c₁) * (‖u‖ * ‖w‖)) - (r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im|)) *
        (w.re + c₃ * ‖w‖) =
        ‖u‖ * ((r₃ * ‖w‖ - |w.im|) * (c₁ * (w.re + c₃ * ‖w‖) - r₁ * (r₃ * ‖w‖ + |w.im|))) := by
      linear_combination -(r₁ * ‖u‖) * hdiff_id
    have hnonneg : 0 ≤ (r₁ * c₃ + r₃ * c₁) * (‖u‖ * ‖w‖) -
        (r₁ * ‖u‖ * w.re + c₁ * ‖u‖ * |w.im|) :=
      nonneg_of_mul_nonneg_left (hid2 ▸ hmul_nn) hden_pos
    linarith
  have him_tri : |(u * starRingEnd ℂ w).im| ≤ |u.im| * w.re + u.re * |w.im| := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    calc
      |u.re * -w.im + u.im * w.re| ≤ |u.re * -w.im| + |u.im * w.re| := abs_add_le _ _
      _ = u.re * |w.im| + |u.im| * w.re := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hu_pos, abs_of_pos hw_pos]
      _ = |u.im| * w.re + u.re * |w.im| := add_comm _ _
  exact him_tri.trans (hstep1.trans hstep2)

private lemma re_mul_div_pos_of_norm_sub_one_le {u v w : ℂ} {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂ : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃1 : r₃ < 1)
    (hineq : (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * r₂ <
      (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) * Real.sqrt (1 - r₂ ^ 2))
    (hu : ‖u - 1‖ ≤ r₁) (hv : ‖v - 1‖ ≤ r₂) (hw : ‖w - 1‖ ≤ r₃) :
    0 < (u * v / w).re := by
  obtain ⟨hu0, _, hu_im, hu_re⟩ := norm_sub_one_le_im_re_bounds hr₁ hr₁1 hu
  obtain ⟨hv0, _, hv_im, hv_re⟩ := norm_sub_one_le_im_re_bounds hr₂ hr₂1 hv
  obtain ⟨hw0, _, hw_im, hw_re⟩ := norm_sub_one_le_im_re_bounds hr₃ hr₃1 hw
  have hc₂_pos : 0 < Real.sqrt (1 - r₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hrhs_nn : 0 ≤ (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * r₂ := by
    positivity
  have hprod : r₁ * r₃ ≤ Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) := by
    have hmul_pos : 0 < (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) *
        Real.sqrt (1 - r₂ ^ 2) := hrhs_nn.trans_lt hineq
    have hsub_pos : 0 < Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃ :=
      pos_of_mul_pos_left hmul_pos hc₂_pos.le
    linarith
  set z : ℂ := u * starRingEnd ℂ w
  have hz_re : (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) * (‖u‖ * ‖w‖) ≤
      z.re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    have hre_mul : Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) * (‖u‖ * ‖w‖) ≤
        u.re * w.re := by
      calc
        Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) * (‖u‖ * ‖w‖)
            = (Real.sqrt (1 - r₁ ^ 2) * ‖u‖) * (Real.sqrt (1 - r₃ ^ 2) * ‖w‖) := by ring
        _ ≤ u.re * w.re := mul_le_mul hu_re hw_re (by positivity) (by positivity)
    have him_mul : -(u.im * w.im) ≤ (r₁ * r₃) * (‖u‖ * ‖w‖) := by
      calc
        -(u.im * w.im) ≤ |u.im * w.im| := neg_le_abs _
        _ = |u.im| * |w.im| := abs_mul _ _
        _ ≤ (r₁ * ‖u‖) * (r₃ * ‖w‖) :=
            mul_le_mul hu_im hw_im (abs_nonneg _) (mul_nonneg hr₁ (norm_nonneg u))
        _ = (r₁ * r₃) * (‖u‖ * ‖w‖) := by ring
    linarith
  have hz_im : |z.im| ≤ (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) *
      (‖u‖ * ‖w‖) := abs_im_mul_conj_le hr₁ hr₁1 hr₃ hr₃1 hprod hu hw
  have hzv_re : 0 < (z * v).re := by
    rw [Complex.mul_re]
    have h1 : (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) *
        Real.sqrt (1 - r₂ ^ 2) * (‖u‖ * ‖w‖ * ‖v‖) ≤ z.re * v.re := by
      calc
        (Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) *
            Real.sqrt (1 - r₂ ^ 2) * (‖u‖ * ‖w‖ * ‖v‖)
            = ((Real.sqrt (1 - r₁ ^ 2) * Real.sqrt (1 - r₃ ^ 2) - r₁ * r₃) * (‖u‖ * ‖w‖)) *
              (Real.sqrt (1 - r₂ ^ 2) * ‖v‖) := by ring
        _ ≤ z.re * v.re := mul_le_mul hz_re hv_re (by positivity)
            ((mul_nonneg (sub_nonneg.mpr hprod)
              (mul_nonneg (norm_nonneg u) (norm_nonneg w))).trans hz_re)
    have h2 : z.im * v.im ≤
        (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * r₂ *
          (‖u‖ * ‖w‖ * ‖v‖) := by
      calc
        z.im * v.im ≤ |z.im * v.im| := le_abs_self _
        _ = |z.im| * |v.im| := abs_mul _ _
        _ ≤ ((r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * (‖u‖ * ‖w‖)) *
              (r₂ * ‖v‖) := mul_le_mul hz_im hv_im (abs_nonneg _) (by positivity)
        _ = (r₁ * Real.sqrt (1 - r₃ ^ 2) + r₃ * Real.sqrt (1 - r₁ ^ 2)) * r₂ *
              (‖u‖ * ‖w‖ * ‖v‖) := by ring
    have hnorm_pos : 0 < ‖u‖ * ‖w‖ * ‖v‖ :=
      mul_pos (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0)) (norm_pos_iff.mpr hv0)
    nlinarith
  have hdiv_eq : (u * v / w).re = (z * v).re / Complex.normSq w := by
    have h1 : u * v / w = (z * v) / (Complex.normSq w : ℂ) := by
      have hnsq : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
      have hwnsq : (Complex.normSq w : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hw0).ne'
      rw [div_eq_div_iff hw0 hwnsq]
      dsimp only [z]
      rw [← hnsq]
      ring
    rw [h1, Complex.div_ofReal_re]
  rw [hdiv_eq]
  exact div_pos hzv_re (Complex.normSq_pos.mpr hw0)

end DiskPositivity

/-! ### 4. Antitonicity helper for the derivative-ratio estimate -/

section DerivRatioBound

private lemma norm_deriv_sectionPoly_div_deriv_sub_one_le_of_le {f : ℂ → ℂ} (hf : InClassG f)
    {N n : ℕ} (hN2 : 2 ≤ N) (hNn : N ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr45 : r < 4 / 5)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv (sectionPoly n f) z / deriv f z - 1‖ ≤
      r ^ N * (1 / (N : ℝ)) + (Real.pi / Real.sqrt 6 + 1) *
        ((r / (4 / 5)) ^ N * (r * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - r)))) := by
  have hz45 : ‖z‖ < 4 / 5 := hz.trans_lt hr45
  have hbase := norm_deriv_sectionPoly_div_deriv_sub_one_le hf (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (4 / 5 : ℝ) < 1) (by omega : 2 ≤ n) hz45
  have hrew : ‖z‖ ^ n * (1 / (n : ℝ) + (Real.pi / Real.sqrt 6 + 1) *
      (‖z‖ * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) / ((4 / 5 : ℝ) ^ n * (1 - 4 / 5) *
        (4 / 5 - ‖z‖)))) =
      ‖z‖ ^ n * (1 / (n : ℝ)) + (Real.pi / Real.sqrt 6 + 1) *
        ((‖z‖ / (4 / 5)) ^ n * (‖z‖ * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - ‖z‖)))) := by
    rw [div_pow ‖z‖ (4 / 5) n, div_mul_div_comm]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hrew] at hbase
  have hr1 : r ≤ 1 := by linarith
  have hpow_z : ‖z‖ ^ n ≤ r ^ N :=
    (pow_le_pow_left₀ (norm_nonneg z) hz n).trans (pow_le_pow_of_le_one hr0 hr1 hNn)
  have hinv_n : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    exact one_div_le_one_div_of_le hN0 hle
  have hterm1 : ‖z‖ ^ n * (1 / (n : ℝ)) ≤ r ^ N * (1 / (N : ℝ)) :=
    mul_le_mul hpow_z hinv_n (by positivity) (by positivity)
  have hrq1 : r / (4 / 5) ≤ 1 := (div_le_one (by norm_num)).mpr hr45.le
  have hpow_q : (‖z‖ / (4 / 5)) ^ n ≤ (r / (4 / 5)) ^ N :=
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz (by norm_num)) n).trans
      (pow_le_pow_of_le_one (by positivity) hrq1 hNn)
  have hfrac_z : ‖z‖ / (4 / 5 - ‖z‖) ≤ r / (4 / 5 - r) :=
    div_le_div₀ hr0 hz (by linarith) (by linarith)
  have htail_fac : ‖z‖ * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) / ((1 - 4 / 5) * (4 / 5 - ‖z‖)) ≤
      r * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) / ((1 - 4 / 5) * (4 / 5 - r)) := by
    have hsplit_eq : ∀ t : ℝ,
        t * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) / ((1 - 4 / 5) * (4 / 5 - t)) =
          (t / (4 / 5 - t)) * (Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) / (1 - 4 / 5)) :=
      fun t ↦ by rw [div_mul_div_comm, mul_comm (4 / 5 - t)]
    rw [hsplit_eq ‖z‖, hsplit_eq r]
    exact mul_le_mul_of_nonneg_right hfrac_z (by positivity)
  have hterm2 : (Real.pi / Real.sqrt 6 + 1) *
      ((‖z‖ / (4 / 5)) ^ n * (‖z‖ * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
        ((1 - 4 / 5) * (4 / 5 - ‖z‖)))) ≤
      (Real.pi / Real.sqrt 6 + 1) *
        ((r / (4 / 5)) ^ N * (r * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - r)))) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul hpow_q htail_fac (by positivity) (by positivity)) ?_
    positivity
  exact hbase.trans (add_le_add hterm1 hterm2)

end DerivRatioBound

/-! ### 5. Close-to-convexity radius for sections (`n ≥ 17`, Theorem 3.5) -/

section Theorem35

private lemma C17_bound_lt :
    (6321 / 10000 : ℝ) ^ 17 * (1 / (17 : ℝ)) + (Real.pi / Real.sqrt 6 + 1) *
      (((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
        ((6321 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - 6321 / 10000)))) < 7676 / 10000 := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hsq6 : (24494 / 10000 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq24 : Real.sqrt (2 * (4 / 5 : ℝ) - (4 / 5) ^ 2) < 9798 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpref : Real.pi / Real.sqrt 6 + 1 < (31416 / 10000 : ℝ) / (24494 / 10000) + 1 := by
    have hdiv : Real.pi / Real.sqrt 6 < (31416 / 10000 : ℝ) / (24494 / 10000) := by
      calc
        Real.pi / Real.sqrt 6 < (31416 / 10000 : ℝ) / Real.sqrt 6 :=
          div_lt_div_of_pos_right hpi (Real.sqrt_pos.mpr (by norm_num))
        _ < (31416 / 10000 : ℝ) / (24494 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq6
    linarith
  have hfac : ((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
      ((6321 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
        ((1 - 4 / 5) * (4 / 5 - 6321 / 10000))) <
      ((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
        ((6321 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 6321 / 10000))) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq24 (by norm_num)) (by norm_num)
  have hprod : (Real.pi / Real.sqrt 6 + 1) *
      (((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
        ((6321 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - 6321 / 10000)))) <
      ((31416 / 10000 : ℝ) / (24494 / 10000) + 1) *
        (((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
          ((6321 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 6321 / 10000)))) :=
    mul_lt_mul'' hpref hfac (by positivity) (by positivity)
  have hnum : (6321 / 10000 : ℝ) ^ 17 * (1 / 17) +
      ((31416 / 10000 : ℝ) / (24494 / 10000) + 1) *
        (((6321 / 10000 : ℝ) / (4 / 5)) ^ 17 *
          ((6321 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 6321 / 10000)))) <
      7676 / 10000 := by norm_num
  linarith

/-- **Theorem 3.5 (`\label{Th2.6}`, `maing.tex:511-531`)**: for `f ∈ InClassG` and `17 ≤ n`,
`(deriv (sectionPoly n f) z).re > 0` for all `z ∈ Metric.closedBall (0 : ℂ) (6321 / 10000)`. -/
theorem re_deriv_sectionPoly_pos_of_le {f : ℂ → ℂ} (hf : InClassG f)
    {n : ℕ} (hn : 17 ≤ n) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) (6321 / 10000)) :
    0 < (deriv (sectionPoly n f) z).re := by
  have hz_le : ‖z‖ ≤ 6321 / 10000 := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
  have hu : ‖deriv f z - 1‖ ≤ 6321 / 10000 := by
    obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_deriv_one_sub_cpow hf)
    have hdz : deriv f z = 1 - ω z := by simpa using heq hz_ball
    rw [hdz, sub_sub_cancel_left, norm_neg]
    exact (hω.norm_le_norm hz_ball).trans hz_le
  have hv : ‖deriv (sectionPoly n f) z / deriv f z - 1‖ ≤ 7676 / 10000 :=
    (norm_deriv_sectionPoly_div_deriv_sub_one_le_of_le hf (by norm_num) hn (by norm_num)
      (by norm_num) hz_le).trans C17_bound_lt.le
  have hmul_pos := re_mul_pos_of_norm_sub_one_le (by norm_num) (by norm_num) (by norm_num) hu hv
  have heq : deriv f z * (deriv (sectionPoly n f) z / deriv f z) = deriv (sectionPoly n f) z :=
    mul_div_cancel₀ _ (hf.deriv_ne_zero hz_ball)
  rwa [heq] at hmul_pos

/-- **Theorem 3.5 (`\label{Th2.6}`, `maing.tex:511-531`)**, close-to-convexity consequence:
for `f ∈ InClassG` and `17 ≤ n`, `IsCloseToConvexOn (sectionPoly n f) (6321 / 10000)`. -/
theorem isCloseToConvexOn_sectionPoly_of_ge_seventeen {f : ℂ → ℂ} (hf : InClassG f)
    {n : ℕ} (hn : 17 ≤ n) :
    IsCloseToConvexOn (sectionPoly n f) (6321 / 10000) :=
  isCloseToConvexOfOrderOn_of_re_deriv_gt (by norm_num)
    (differentiable_sectionPoly n f).differentiableOn (sectionPoly_zero n f)
    (deriv_sectionPoly_zero (by omega) hf.isNormalizedAnalytic.deriv_zero)
    fun _ hz ↦ re_deriv_sectionPoly_pos_of_le hf hn (Metric.ball_subset_closedBall hz)

end Theorem35

/-! ### 6. Starlikeness radius for sections (`n ≥ 10`, Theorem 3.6) -/

section Theorem36

private lemma norm_logDerivNormalized_div_sub_one_le {f : ℂ → ℂ} (hf : InClassG f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Complex.logDerivNormalized f z /
        ((2 * (2 - r ^ 2) / (4 - r ^ 2) : ℝ) : ℂ) - 1‖ ≤ r / (2 - r ^ 2) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr1)
  obtain ⟨ω, hω, heq⟩ := Complex.isSubordinate_iff.mp (isSubordinate_logDerivNormalized hf le_rfl)
  set w : ℂ := ω z
  have hw_le : ‖w‖ ≤ r := (hω.norm_le_norm hz_ball).trans hz
  have hw1 : ‖w‖ < 1 := hw_le.trans_lt hr1
  have h2w : (2 : ℂ) - w ≠ 0 := fun h ↦ by
    have hnorm : ‖w‖ = 2 := by rw [← sub_eq_zero.mp h]; norm_num
    linarith
  have hld : Complex.logDerivNormalized f z = 2 * (1 - w) / (2 - w) := by
    have h := heq hz_ball
    rw [Function.comp_apply] at h
    simpa [w, one_add_one_eq_two] using h
  have hden2 : 0 < 2 - r ^ 2 := by nlinarith
  have hden4 : 0 < 4 - r ^ 2 := by nlinarith
  have h2rc : (2 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden2.ne'
  have h4rc : (4 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden4.ne'
  have hident : Complex.logDerivNormalized f z /
      ((2 * (2 - r ^ 2) / (4 - r ^ 2) : ℝ) : ℂ) - 1 =
      (((r ^ 2 : ℝ) : ℂ) - 2 * w) / (((2 - r ^ 2 : ℝ) : ℂ) * (2 - w)) := by
    rw [hld]
    push_cast
    field_simp [h2w, h2rc, h4rc]
    ring
  rw [hident, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hden2.le]
  have hden_pos : 0 < (2 - r ^ 2) * ‖2 - w‖ := mul_pos hden2 (norm_pos_iff.mpr h2w)
  rw [div_le_div_iff₀ hden_pos hden2]
  have hkey : ‖((r ^ 2 : ℝ) : ℂ) - 2 * w‖ ≤ r * ‖2 - w‖ := by
    have hsq : ‖((r ^ 2 : ℝ) : ℂ) - 2 * w‖ ^ 2 ≤ (r * ‖2 - w‖) ^ 2 := by
      have hid : (r * ‖2 - w‖) ^ 2 - ‖((r ^ 2 : ℝ) : ℂ) - 2 * w‖ ^ 2 =
          (4 - r ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
        have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_im, Complex.ofReal_im,
          Complex.mul_im, add_zero, zero_sub]
        rw [hwsq]
        ring
      have hw_sq : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      nlinarith
    have h1 : 0 ≤ r * ‖2 - w‖ := mul_nonneg hr0.le (norm_nonneg _)
    nlinarith [norm_nonneg (((r ^ 2 : ℝ) : ℂ) - 2 * w)]
  calc
    ‖((r ^ 2 : ℝ) : ℂ) - 2 * w‖ * (2 - r ^ 2) ≤ (r * ‖2 - w‖) * (2 - r ^ 2) :=
      mul_le_mul_of_nonneg_right hkey hden2.le
    _ = r * ((2 - r ^ 2) * ‖2 - w‖) := by ring

private lemma E10_bound_lt :
    (5698 / 10000 : ℝ) ^ 10 * (1 / (10 : ℝ)) + (Real.pi / Real.sqrt 6 + 1) *
      (((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
        ((5698 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - 5698 / 10000)))) < 9304 / 10000 := by
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hsq6 : (24494 / 10000 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq24 : Real.sqrt (2 * (4 / 5 : ℝ) - (4 / 5) ^ 2) < 9798 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpref : Real.pi / Real.sqrt 6 + 1 < (31416 / 10000 : ℝ) / (24494 / 10000) + 1 := by
    have hdiv : Real.pi / Real.sqrt 6 < (31416 / 10000 : ℝ) / (24494 / 10000) := by
      calc
        Real.pi / Real.sqrt 6 < (31416 / 10000 : ℝ) / Real.sqrt 6 :=
          div_lt_div_of_pos_right hpi (Real.sqrt_pos.mpr (by norm_num))
        _ < (31416 / 10000 : ℝ) / (24494 / 10000) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq6
    linarith
  have hfac : ((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
      ((5698 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
        ((1 - 4 / 5) * (4 / 5 - 5698 / 10000))) <
      ((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
        ((5698 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 5698 / 10000))) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq24 (by norm_num)) (by norm_num)
  have hprod : (Real.pi / Real.sqrt 6 + 1) *
      (((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
        ((5698 / 10000 : ℝ) * Real.sqrt (2 * (4 / 5) - (4 / 5) ^ 2) /
          ((1 - 4 / 5) * (4 / 5 - 5698 / 10000)))) <
      ((31416 / 10000 : ℝ) / (24494 / 10000) + 1) *
        (((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
          ((5698 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 5698 / 10000)))) :=
    mul_lt_mul'' hpref hfac (by positivity) (by positivity)
  have hnum : (5698 / 10000 : ℝ) ^ 10 * (1 / 10) +
      ((31416 / 10000 : ℝ) / (24494 / 10000) + 1) *
        (((5698 / 10000 : ℝ) / (4 / 5)) ^ 10 *
          ((5698 / 10000 : ℝ) * (9798 / 10000) / ((1 - 4 / 5) * (4 / 5 - 5698 / 10000)))) <
      9304 / 10000 := by norm_num
  linarith

private lemma F10_bound_lt :
    (5698 / 10000 : ℝ) ^ 10 * (1 / ((10 : ℝ) * ((10 : ℝ) + 1)) +
      2 * (5698 / 10000) / (Real.sqrt 3 * (1 - 5698 / 10000))) < 56 / 10000 := by
  have hsq3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hfrac : 2 * (5698 / 10000 : ℝ) / (Real.sqrt 3 * (1 - 5698 / 10000)) <
      2 * (5698 / 10000 : ℝ) / ((1732 / 1000) * (1 - 5698 / 10000)) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num)
      (mul_lt_mul_of_pos_right hsq3 (by norm_num))
  have hnum : (5698 / 10000 : ℝ) ^ 10 * (1 / ((10 : ℝ) * ((10 : ℝ) + 1)) +
      2 * (5698 / 10000 : ℝ) / ((1732 / 1000) * (1 - 5698 / 10000))) < 56 / 10000 := by
    norm_num
  nlinarith [show (0 : ℝ) < (5698 / 10000 : ℝ) ^ 10 by positivity]

private lemma starlike_sqrt_num_ineq :
    ((3402 / 10000 : ℝ) * Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) +
        (56 / 10000 : ℝ) * Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2)) * (9304 / 10000 : ℝ) <
      (Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2) * Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) -
        (3402 / 10000 : ℝ) * (56 / 10000 : ℝ)) * Real.sqrt (1 - (9304 / 10000 : ℝ) ^ 2) := by
  have hc1_lo : (9403 / 10000 : ℝ) < Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc2_lo : (3665 / 10000 : ℝ) < Real.sqrt (1 - (9304 / 10000 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc3_lo : (9999 / 10000 : ℝ) < Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc1_hi : Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have hc3_hi : Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have hrhs_bound : ((3402 / 10000 : ℝ) * Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) +
        (56 / 10000 : ℝ) * Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2)) * (9304 / 10000 : ℝ) ≤
      ((3402 / 10000 : ℝ) * 1 + (56 / 10000 : ℝ) * 1) * (9304 / 10000 : ℝ) := by
    gcongr
  have hprod_lo : (9403 / 10000 : ℝ) * (9999 / 10000) <
      Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2) * Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) :=
    mul_lt_mul'' hc1_lo hc3_lo (by norm_num) (by norm_num)
  have hlhs_bound : ((9403 / 10000 : ℝ) * (9999 / 10000) -
        (3402 / 10000 : ℝ) * (56 / 10000 : ℝ)) * (3665 / 10000 : ℝ) <
      (Real.sqrt (1 - (3402 / 10000 : ℝ) ^ 2) * Real.sqrt (1 - (56 / 10000 : ℝ) ^ 2) -
        (3402 / 10000 : ℝ) * (56 / 10000 : ℝ)) * Real.sqrt (1 - (9304 / 10000 : ℝ) ^ 2) :=
    mul_lt_mul'' (by linarith) hc2_lo (by norm_num) (by norm_num)
  have hnum : ((3402 / 10000 : ℝ) * 1 + (56 / 10000 : ℝ) * 1) * (9304 / 10000 : ℝ) <
      ((9403 / 10000 : ℝ) * (9999 / 10000) -
        (3402 / 10000 : ℝ) * (56 / 10000 : ℝ)) * (3665 / 10000 : ℝ) := by norm_num
  linarith

/-- **Theorem 3.6 (`\label{Th2.7}`, `maing.tex:546-576`)**, closed-disk starlikeness:
for `f ∈ InClassG` and `10 ≤ n`, `IsStarlikeOnClosed (sectionPoly n f) (5698 / 10000)`. -/
theorem isStarlikeOnClosed_sectionPoly_of_ge_ten {f : ℂ → ℂ} (hf : InClassG f)
    {n : ℕ} (hn : 10 ≤ n) :
    IsStarlikeOnClosed (sectionPoly n f) (5698 / 10000) := by
  let r₁ : ℝ := 5698 / 10000
  let c : ℝ := 2 * (2 - r₁ ^ 2) / (4 - r₁ ^ 2)
  have hc_pos : 0 < c := by dsimp only [c, r₁]; norm_num
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, z ≠ 0 → sectionPoly n f z ≠ 0 := by
    intro z hz hz0
    have hz_le : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by dsimp only [r₁] at hz_le; linarith)
    have hdsl_f : dslope f 0 z ≠ 0 := hf.dslope_ne_zero le_rfl hz_ball
    have hw_bd : ‖dslope (sectionPoly n f) 0 z / dslope f 0 z - 1‖ ≤ 56 / 10000 := by
      have h34 := norm_dslope_sectionPoly_div_dslope_sub_one_le hf (by omega : 2 ≤ n) hz_ball
      have hpow : ‖z‖ ^ n ≤ r₁ ^ 10 :=
        (pow_le_pow_left₀ (norm_nonneg z) hz_le n).trans
          (pow_le_pow_of_le_one (by dsimp [r₁]; norm_num) (by dsimp [r₁]; norm_num) hn)
      have h1n : 1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((10 : ℝ) * ((10 : ℝ) + 1)) := by
        have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have hfrac : 2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖)) ≤
          2 * r₁ / (Real.sqrt 3 * (1 - r₁)) := by
        have h1 : ‖z‖ / (1 - ‖z‖) ≤ r₁ / (1 - r₁) :=
          div_le_div₀ (by dsimp [r₁]; norm_num) hz_le (by dsimp [r₁]; norm_num) (by linarith)
        have hsplit : ∀ t : ℝ, 2 * t / (Real.sqrt 3 * (1 - t)) =
            (2 / Real.sqrt 3) * (t / (1 - t)) := fun t ↦ by rw [div_mul_div_comm]
        rw [hsplit ‖z‖, hsplit r₁]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1mz : 0 ≤ 1 - ‖z‖ := by dsimp [r₁] at hz_le; linarith
      have hmono : ‖z‖ ^ n * (1 / ((n : ℝ) * ((n : ℝ) + 1)) +
          2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) ≤
          r₁ ^ 10 * (1 / ((10 : ℝ) * ((10 : ℝ) + 1)) + 2 * r₁ / (Real.sqrt 3 * (1 - r₁))) :=
        mul_le_mul hpow (add_le_add h1n hfrac) (by positivity) (by dsimp [r₁]; positivity)
      exact h34.trans (hmono.trans F10_bound_lt.le)
    have hq_ne : dslope (sectionPoly n f) 0 z / dslope f 0 z ≠ 0 :=
      (norm_sub_one_le_im_re_bounds (by norm_num) (by norm_num) hw_bd).1
    have hdsl_sn : dslope (sectionPoly n f) 0 z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hq_ne; exact hq_ne rfl
    have hsn_eq : sectionPoly n f z = z * dslope (sectionPoly n f) 0 z := by
      rw [dslope_of_ne _ hz0, slope_def_field, sectionPoly_zero, sub_zero, sub_zero,
        mul_div_cancel₀ _ hz0]
    rw [hsn_eq]
    exact mul_ne_zero hz0 hdsl_sn
  refine isStarlikeOnClosed_of_ne_zero (R := 1) (by norm_num) (by norm_num)
    (differentiable_sectionPoly n f).differentiableOn (sectionPoly_zero n f)
    (deriv_sectionPoly_zero (by omega) hf.isNormalizedAnalytic.deriv_zero) hne ?_
  intro z hz hz0
  have hz_le : ‖z‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (by dsimp only [r₁] at hz_le; linarith)
  have hf_ne : f z ≠ 0 := fun hf0 ↦ by
    have h0 := hf.dslope_ne_zero le_rfl hz_ball
    rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, hf0, zero_div] at h0
    exact h0 rfl
  have hsn_ne : sectionPoly n f z ≠ 0 := hne z hz hz0
  have hdf_ne : deriv f z ≠ 0 := hf.deriv_ne_zero hz_ball
  let u : ℂ := Complex.logDerivNormalized f z / (c : ℂ)
  let v : ℂ := deriv (sectionPoly n f) z / deriv f z
  let w : ℂ := dslope (sectionPoly n f) 0 z / dslope f 0 z
  have hu : ‖u - 1‖ ≤ 3402 / 10000 := by
    have h1 := norm_logDerivNormalized_div_sub_one_le hf (by dsimp [r₁]; norm_num)
      (by dsimp [r₁]; norm_num) hz_le
    have h2 : r₁ / (2 - r₁ ^ 2) ≤ 3402 / 10000 := by dsimp only [r₁]; norm_num
    exact h1.trans h2
  have hv : ‖v - 1‖ ≤ 9304 / 10000 :=
    (norm_deriv_sectionPoly_div_deriv_sub_one_le_of_le hf (by norm_num) hn (by norm_num)
      (by norm_num) hz_le).trans E10_bound_lt.le
  have hw : ‖w - 1‖ ≤ 56 / 10000 := by
    have h34 := norm_dslope_sectionPoly_div_dslope_sub_one_le hf (by omega : 2 ≤ n) hz_ball
    have hpow : ‖z‖ ^ n ≤ r₁ ^ 10 :=
      (pow_le_pow_left₀ (norm_nonneg z) hz_le n).trans
        (pow_le_pow_of_le_one (by dsimp [r₁]; norm_num) (by dsimp [r₁]; norm_num) hn)
    have h1n : 1 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((10 : ℝ) * ((10 : ℝ) + 1)) := by
      have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hfrac : 2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖)) ≤
        2 * r₁ / (Real.sqrt 3 * (1 - r₁)) := by
      have h1 : ‖z‖ / (1 - ‖z‖) ≤ r₁ / (1 - r₁) :=
        div_le_div₀ (by dsimp [r₁]; norm_num) hz_le (by dsimp [r₁]; norm_num) (by linarith)
      have hsplit : ∀ t : ℝ, 2 * t / (Real.sqrt 3 * (1 - t)) =
          (2 / Real.sqrt 3) * (t / (1 - t)) := fun t ↦ by rw [div_mul_div_comm]
      rw [hsplit ‖z‖, hsplit r₁]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h1mz : 0 ≤ 1 - ‖z‖ := by dsimp [r₁] at hz_le; linarith
    have hmono : ‖z‖ ^ n * (1 / ((n : ℝ) * ((n : ℝ) + 1)) +
        2 * ‖z‖ / (Real.sqrt 3 * (1 - ‖z‖))) ≤
        r₁ ^ 10 * (1 / ((10 : ℝ) * ((10 : ℝ) + 1)) + 2 * r₁ / (Real.sqrt 3 * (1 - r₁))) :=
      mul_le_mul hpow (add_le_add h1n hfrac) (by positivity) (by dsimp [r₁]; positivity)
    exact h34.trans (hmono.trans F10_bound_lt.le)
  have hre_pos : 0 < (u * v / w).re :=
    re_mul_div_pos_of_norm_sub_one_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) starlike_sqrt_num_ineq hu hv hw
  have hda : DifferentiableAt ℂ f z :=
    hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz_ball)
  have hw_eq : w = sectionPoly n f z / f z := by
    dsimp only [w]
    rw [dslope_of_ne _ hz0, slope_def_field, sectionPoly_zero, sub_zero, sub_zero,
      hf.isNormalizedAnalytic.dslope_eq_div hz0, div_div_div_cancel_right₀ hz0]
  have hprod_eq : z * deriv (sectionPoly n f) z / sectionPoly n f z = (c : ℂ) * (u * v / w) := by
    have hld : Complex.logDerivNormalized f z = z * deriv f z / f z :=
      Complex.logDerivNormalized_eq_mul_deriv_div hda hf.isNormalizedAnalytic.map_zero hz0 hf_ne
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    dsimp only [u, v]
    rw [hw_eq, hld]
    field_simp [hcc, hf_ne, hsn_ne, hdf_ne]
  rw [hprod_eq, Complex.re_ofReal_mul]
  exact mul_pos hc_pos hre_pos

/-- **Theorem 3.6 (`\label{Th2.7}`, `maing.tex:546-576`)**, open-disk starlikeness:
for `f ∈ InClassG` and `10 ≤ n`, `IsStarlikeOn (sectionPoly n f) (5698 / 10000)`. -/
theorem isStarlikeOn_sectionPoly_of_ge_ten {f : ℂ → ℂ} (hf : InClassG f) {n : ℕ} (hn : 10 ≤ n) :
    IsStarlikeOn (sectionPoly n f) (5698 / 10000) :=
  (isStarlikeOnClosed_sectionPoly_of_ge_ten hf hn).isStarlikeOn

end Theorem36

/-! ### 7. Joint non-vacuity check on `extremalTwo 1` -/

section NonVacuity

/-- Joint non-vacuity witness for Theorems 3.4, 3.5, and 3.6 instantiated on
`extremalTwo 1 ∈ InClassG` at `z = 1 / 2 ≠ 0` (`n = 10` and `n = 17`). -/
theorem extremalTwo_one_sectionInequalities_witness :
    InClassG (extremalTwo 1) ∧
      (‖sectionPoly 10 (extremalTwo 1) (1 / 2) / extremalTwo 1 (1 / 2) - 1‖ ≤
        ‖(1 / 2 : ℂ)‖ ^ 10 * (1 / ((10 : ℝ) * ((10 : ℝ) + 1)) +
          2 * ‖(1 / 2 : ℂ)‖ / (Real.sqrt 3 * (1 - ‖(1 / 2 : ℂ)‖)))) ∧
      0 < (deriv (sectionPoly 17 (extremalTwo 1)) (1 / 2)).re ∧
      IsCloseToConvexOn (sectionPoly 17 (extremalTwo 1)) (6321 / 10000) ∧
      IsStarlikeOnClosed (sectionPoly 10 (extremalTwo 1)) (5698 / 10000) ∧
      IsStarlikeOn (sectionPoly 10 (extremalTwo 1)) (5698 / 10000) := by
  have hf : InClassG (extremalTwo 1) := inClassGAlpha_extremalTwo one_pos
  have hz_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hz_cb : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) (6321 / 10000) := by
    rw [mem_closedBall_zero_iff]; norm_num
  have hz0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  exact ⟨hf,
    norm_sectionPoly_div_sub_one_le hf (by norm_num) hz_ball hz0,
    re_deriv_sectionPoly_pos_of_le hf (by norm_num) hz_cb,
    isCloseToConvexOn_sectionPoly_of_ge_seventeen hf (by norm_num),
    isStarlikeOnClosed_sectionPoly_of_ge_ten hf (by norm_num),
    isStarlikeOn_sectionPoly_of_ge_ten hf (by norm_num)⟩

end NonVacuity

/-! ### 8. Counterexample to Theorem 3.4 proof typographical errors (`maing.tex:435, 461`) -/

section Theorem34Errata

/-- Counterexample on `extremalTwo (1 / 2) ∈ InClassG` (`n = 2`) disproving the two printed
typographical errors in the proof of Theorem 3.4 (`maing.tex:435, 461`): `b_2 = a_2^2 + a_3`
(for `b_2 = a_2^2 - a_3`, giving `5 / 48 ≠ 1 / 48`) and `|e_n| = (n + 1)|a_{n+1}|` (for
`|e_n| = |a_{n+1}|`, giving `1 / 24 ≠ 1 / 8`). -/
theorem extremalTwo_half_quotient_coeff_counterexample :
    InClassG (extremalTwo (1 / 2)) ∧
      Complex.taylorCoeffZero (fun w ↦ (dslope (extremalTwo (1 / 2)) 0 w)⁻¹) 2 ≠
        (Complex.taylorCoeffZero (extremalTwo (1 / 2)) 2) ^ 2 +
          Complex.taylorCoeffZero (extremalTwo (1 / 2)) 3 ∧
      ‖Complex.taylorCoeffZero
          (fun w ↦ dslope (sectionPoly 2 (extremalTwo (1 / 2))) 0 w *
            (dslope (extremalTwo (1 / 2)) 0 w)⁻¹ - 1) 2‖ ≠
        (2 + 1 : ℝ) * ‖Complex.taylorCoeffZero (extremalTwo (1 / 2)) 3‖ := by
  let f : ℂ → ℂ := extremalTwo (1 / 2)
  have hf : InClassG f :=
    (inClassGAlpha_extremalTwo (by norm_num : (0 : ℝ) < 1 / 2)).mono (by norm_num)
  have ha1 : Complex.taylorCoeffZero f 1 = 1 := by
    simp [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have htaylor_deriv : ∀ m : ℕ, Complex.taylorCoeffZero (deriv f) m =
      ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 1) := by
    intro m
    have hm : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ', hm,
      ← mul_div_assoc, mul_div_mul_left _ _ hne]
  have hc0 : Complex.taylorCoeffZero (deriv f) 0 = 1 := by
    simp [Complex.taylorCoeffZero_zero, hf.isNormalizedAnalytic.deriv_zero]
  have hc1 : Complex.taylorCoeffZero (deriv f) 1 = -(1 / 2 : ℂ) := by
    rw [Complex.taylorCoeffZero_one,
      deriv_deriv_extremalTwo (by norm_num : (1 / 2 : ℝ) ≠ -1) (mem_ball_self one_pos)]
    simp
  have ha2 : Complex.taylorCoeffZero f 2 = -(1 / 4 : ℂ) := by
    have h := htaylor_deriv 1
    rw [hc1] at h
    push_cast at h
    linear_combination -h / 2
  have hc2 : Complex.taylorCoeffZero (deriv f) 2 = -(1 / 8 : ℂ) := by
    let lin : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
    have hsq_coeff : Complex.taylorCoeffZero (fun w ↦ deriv f w * deriv f w) 2 = 0 := by
      have hlin2 : lin 2 = 0 := by simp [lin]
      rw [← hlin2]
      refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball
        (f := fun w ↦ deriv f w * deriv f w) (a := lin) (fun w hw ↦ ?_) 2
      have h1w : 1 - w ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        simp at hw
      have hmul : deriv f w * deriv f w = 1 - w := by
        rw [deriv_extremalTwo (by norm_num : (1 / 2 : ℝ) ≠ -1) hw, ← Complex.cpow_add _ _ h1w]
        have hexp : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
        rw [hexp, Complex.cpow_one]
      rw [hmul]
      have hfin : ∑ k ∈ Finset.range 2, lin k * w ^ k = 1 - w := by
        simp [Finset.sum_range_succ, lin]
        ring
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk2 : 2 ≤ k := by rw [Finset.mem_range] at hk; omega
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        simp only [lin, hk0, hk1, ↓reduceIte, zero_mul]
    rw [taylorCoeffZero_mul_eq_cauchy hd1 hd1 2] at hsq_coeff
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1] at hsq_coeff
    linear_combination hsq_coeff / 2
  have ha3 : Complex.taylorCoeffZero f 3 = -(1 / 24 : ℂ) := by
    have h := htaylor_deriv 2
    rw [hc2] at h
    push_cast at h
    linear_combination -h / 3
  let q : ℂ → ℂ := dslope f 0
  let g : ℂ → ℂ := fun w ↦ (q w)⁻¹
  let p : ℂ → ℂ := dslope (sectionPoly 2 f) 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := fun w hw ↦ hf.dslope_ne_zero le_rfl hw
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hq_diff.inv hq_ne
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := by
    have hp_eq : p = fun w ↦ ∑ j ∈ Finset.range 2, Complex.taylorCoeffZero f (j + 1) * w ^ j :=
      funext (dslope_sectionPoly_eq_sum hf.isNormalizedAnalytic.deriv_zero (by omega))
    rw [hp_eq]
    intro w _
    fun_prop
  have hqg_coeff : ∀ m : ℕ,
      Complex.taylorCoeffZero (fun w ↦ q w * g w) m = if m = 0 then 1 else 0 := fun m ↦ by
    have h1 : Complex.taylorCoeffZero (fun w ↦ q w * g w) m =
        Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) m :=
      Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun w hw ↦ by
        rw [mul_inv_cancel₀ (hq_ne w hw)]
        exact Complex.hasSum_taylorCoeffZero_mul_pow (differentiableOn_const 1) hw) m
    rw [h1, taylorCoeffZero_const_one]
  have hq0 : Complex.taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_dslope_zero hf 0, ha1]
  have hq1 : Complex.taylorCoeffZero q 1 = -(1 / 4 : ℂ) := by
    rw [taylorCoeffZero_dslope_zero hf 1, ha2]
  have hq2 : Complex.taylorCoeffZero q 2 = -(1 / 24 : ℂ) := by
    rw [taylorCoeffZero_dslope_zero hf 2, ha3]
  have hb0 : Complex.taylorCoeffZero g 0 = 1 := by
    have h := hqg_coeff 0
    rw [taylorCoeffZero_mul_eq_cauchy hq_diff hg_diff 0] at h
    simpa [hq0] using h
  have hb1 : Complex.taylorCoeffZero g 1 = (1 / 4 : ℂ) := by
    have h := hqg_coeff 1
    rw [taylorCoeffZero_mul_eq_cauchy hq_diff hg_diff 1] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hq1, hb0,
      Nat.sub_zero, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte] at h
    linear_combination h
  have hb2 : Complex.taylorCoeffZero g 2 = (5 / 48 : ℂ) := by
    have h := hqg_coeff 2
    rw [taylorCoeffZero_mul_eq_cauchy hq_diff hg_diff 2] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hq1, hq2, hb0, hb1,
      Nat.sub_zero, (by decide : (2 : ℕ) ≠ 0), ↓reduceIte] at h
    linear_combination h
  have hp0 : Complex.taylorCoeffZero p 0 = 1 := by
    rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) 0]
    simp [ha1]
  have hp1 : Complex.taylorCoeffZero p 1 = -(1 / 4 : ℂ) := by
    rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) 1]
    simp [ha2]
  have hp2 : Complex.taylorCoeffZero p 2 = 0 := by
    rw [taylorCoeffZero_dslope_sectionPoly hf.isNormalizedAnalytic.deriv_zero (by omega) 2]
    simp
  have he2 : Complex.taylorCoeffZero (fun w ↦ p w * g w - 1) 2 = (1 / 24 : ℂ) := by
    have hpg_diff : DifferentiableOn ℂ (fun w ↦ p w * g w) (Metric.ball 0 1) :=
      fun w hw ↦ (hp_diff w hw).mul (hg_diff w hw)
    rw [taylorCoeffZero_sub_on_ball hpg_diff (differentiableOn_const 1) 2,
      taylorCoeffZero_const_one 2, taylorCoeffZero_mul_eq_cauchy hp_diff hg_diff 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp0, hp1, hp2, hb0, hb1,
      hb2, (by decide : (2 : ℕ) ≠ 0), ↓reduceIte]
    norm_num
  refine ⟨hf, ?_, ?_⟩
  · change Complex.taylorCoeffZero g 2 ≠
        (Complex.taylorCoeffZero f 2) ^ 2 + Complex.taylorCoeffZero f 3
    rw [hb2, ha2, ha3]
    norm_num
  · change ‖Complex.taylorCoeffZero (fun w ↦ p w * g w - 1) 2‖ ≠
        (2 + 1 : ℝ) * ‖Complex.taylorCoeffZero f 3‖
    rw [he2, ha3]
    norm_num

end Theorem34Errata

end Papers.arxiv_2406_13328
