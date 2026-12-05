module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_17952.Bell
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.Stirling

import PaperLib.NumberTheory.MultipleZeta.SeqHarmonicSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic Integrals and Shifted Harmonic Star Sums (Section 3.1, Lemmas 3.1–3.3)

This module formalizes Lemmas 3.1–3.3 and equation `\label{equ-emhn-Bell-Str}` of Section 3.1 of
Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums*
(`arXiv:2403.17952`):

- Lemmas 3.1 and 3.2: exact evaluations of
  $\int_0^x t^{n-1} \log^p(1 - t)\,dt$ for $x \in (-\infty, 1)$ and $x = 1$;
- Lemma 3.3: shifted multiple harmonic star sum decomposition and the
  harmonic-Bell / Stirling specialization.

## Main declarations

- `Papers.arxiv_2403_17952.intervalIntegrable_pow_mul_log_one_sub`
- `Papers.arxiv_2403_17952.integral_pow_mul_log_one_sub_eq_mhtss`
- `Papers.arxiv_2403_17952.integral_pow_mul_log_one_sub_eq`
- `Papers.arxiv_2403_17952.shifted_harmonic_star_eq_sum`
- `Papers.arxiv_2403_17952.shifted_replicate_one_harmonic_star_eq`

## Source correspondence

- Lemma 3.1: `integral_pow_mul_log_one_sub_eq`
- Lemma 3.2: `integral_pow_mul_log_one_sub_eq_mhtss`
- Lemma 3.3: `shifted_harmonic_star_eq_sum`
- Equation `\label{equ-emhn-Bell-Str}`: `shifted_replicate_one_harmonic_star_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Filter Finset MeasureTheory Set
open scoped Topology

section LogIntegrals

private lemma intervalIntegrable_neg_log_pow_zero_one (p : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (-Real.log u) ^ p) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have himg : (fun x : ℝ ↦ Real.exp (-x)) '' Ioi 0 = Set.Ioo 0 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
        by rw [neg_neg, Real.exp_log h0]⟩⟩
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) (Ioi 0) x :=
    fun x _ ↦ (((hasDerivAt_neg x).exp).congr_deriv (by ring)).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ p) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (p : ℝ) + 1) (by positivity)
  refine hgam.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-x)), Real.log_exp, neg_neg]

/-- Integrability of $t \mapsto t^n \log^p(1 - t)$ on $[0, 1]$ for all $n, p \in \mathbb{N}_0$. -/
theorem intervalIntegrable_pow_mul_log_one_sub (n p : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ n * Real.log (1 - t) ^ p) volume 0 1 := by
  have hlog : IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ p) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_neg_log_pow_zero_one p)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 - u) ^ n * Real.log u ^ p)
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioo
    have hu0 : u ≠ 0 := hu.1.ne'
    exact ((continuous_const.sub continuous_id).pow n).continuousWithinAt.mul
      (((Real.continuousAt_log hu0).pow p).continuousWithinAt)
  have hu_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ n * Real.log u ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine hlog.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    have hlog_neg : Real.log u ≤ 0 := (Real.log_neg hu0 hu1).le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - u),
      abs_of_nonpos hlog_neg]
    exact mul_le_of_le_one_left (pow_nonneg (by linarith) p)
      (pow_le_one₀ (by linarith) (by linarith))
  have hsub := hu_int.comp_sub_left (1 : ℝ)
  simpa only [sub_zero, sub_self, sub_sub_cancel] using hsub.symm

private lemma mhtss_replicate_one_hasDerivAt (n : ℕ) : ∀ (j : ℕ) {x : ℝ}, x < 1 →
    HasDerivAt (fun t : ℝ ↦ mhtss n (List.replicate (j + 1) 1) t)
      ((MultipleZeta.unsignedHarmonicStar n (List.replicate j 1) -
        mhtss n (List.replicate j 1) x) / (1 - x)) x := by
  intro j
  induction j generalizing n with
  | zero =>
    intro x hx
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
    have hfun : (fun t : ℝ ↦ mhtss n (List.replicate 1 1) t) =
        fun t : ℝ ↦ ∑ m ∈ Icc 1 n, t ^ m / (m : ℝ) := by
      ext t; rw [List.replicate_one, mhtss_singleton]
      exact sum_congr rfl fun _ _ ↦ by rw [pow_one]
    rw [List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, mhtss_nil, hfun]
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ m ∈ Icc 1 n, t ^ m / (m : ℝ))
        (∑ m ∈ Icc 1 n, x ^ (m - 1)) x := by
      refine HasDerivAt.fun_sum fun m hm ↦ ?_
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega)
      refine ((hasDerivAt_pow m x).div_const (m : ℝ)).congr_deriv ?_
      field_simp [hm0]
    refine hsum.congr_deriv ?_
    rw [eq_div_iff h1x]
    clear hsum hfun h1x hx
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos n), add_mul, ih, Nat.add_sub_cancel, pow_succ']
      ring
  | succ j ih =>
    intro x hx
    have hfun : (fun t : ℝ ↦ mhtss n (List.replicate (j + 2) 1) t) =
        fun t : ℝ ↦ ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) * mhtss m (List.replicate (j + 1) 1) t := by
      ext t; rw [List.replicate_succ, mhtss_cons]
    rw [hfun]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) * mhtss m (List.replicate (j + 1) 1) t)
        (∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) *
          ((MultipleZeta.unsignedHarmonicStar m (List.replicate j 1) -
            mhtss m (List.replicate j 1) x) / (1 - x))) x :=
      HasDerivAt.fun_sum fun m _ ↦ (ih m hx).const_mul (1 / (m : ℝ) ^ 1)
    refine hsum.congr_deriv ?_
    have hnum : (∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) *
          (MultipleZeta.unsignedHarmonicStar m (List.replicate j 1) -
            mhtss m (List.replicate j 1) x)) =
        MultipleZeta.unsignedHarmonicStar n (List.replicate (j + 1) 1) -
          mhtss n (List.replicate (j + 1) 1) x := by
      simp_rw [mul_sub, sum_sub_distrib]
      congr 1
      rw [← mhtss_one_right, List.replicate_succ, mhtss_cons]
      exact sum_congr rfl fun m _ ↦ by rw [mhtss_one_right]
    rw [← hnum, sum_div]
    refine sum_congr rfl fun m _ ↦ by ring

private lemma hasDerivAt_mhtss_antideriv (n p : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun y : ℝ ↦
      ∑ j ∈ range (p + 1), (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j).factorial : ℝ) *
        Real.log (1 - y) ^ (p - j) *
        (mhtss n (List.replicate j 1) y -
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)))
      ((n : ℝ) * t ^ (n - 1) * Real.log (1 - t) ^ p) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  let u : ℕ → ℝ → ℝ := fun j y ↦
    (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j).factorial : ℝ) * Real.log (1 - y) ^ (p - j)
  let u' : ℕ → ℝ := fun j ↦
    if j < p then
      -((-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j - 1).factorial : ℝ) *
        Real.log (1 - t) ^ (p - j - 1) / (1 - t))
    else 0
  let v : ℕ → ℝ → ℝ := fun j y ↦
    mhtss n (List.replicate j 1) y - MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)
  let v' : ℕ → ℝ := fun j ↦
    if j = 0 then (n : ℝ) * t ^ (n - 1) else -(v (j - 1) t) / (1 - t)
  have hu_deriv : ∀ j ∈ range (p + 1), HasDerivAt (u j) (u' j) t := fun j hj ↦ by
    have hj_le : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rcases eq_or_lt_of_le hj_le with rfl | hlt
    · simp only [u, u', Nat.sub_self, pow_zero, mul_one, lt_irrefl, ↓reduceIte]
      exact hasDerivAt_const t _
    · simp only [u, u', hlt, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, p - j = k + 1 := ⟨p - j - 1, by omega⟩
      have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - t)⁻¹) t := by
        refine ((Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
        ring
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      refine ((hd_log.pow (p - j)).const_mul _).congr_deriv ?_
      rw [show p - j - 1 = k by omega, hk, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk1, hfac, h1t.ne']
  have hv_deriv : ∀ j ∈ range (p + 1), HasDerivAt (v j) (v' j) t := fun j _ ↦ by
    cases j with
    | zero =>
      simp only [v, v', ↓reduceIte, List.replicate_zero, mhtss_nil,
        MultipleZeta.unsignedHarmonicStar_nil]
      exact (hasDerivAt_pow n t).sub_const 1
    | succ j =>
      simp only [v, v', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine ((mhtss_replicate_one_hasDerivAt n j ht).sub_const _).congr_deriv ?_
      ring
  have hsum_deriv := HasDerivAt.fun_sum fun j hj ↦ (hu_deriv j hj).mul (hv_deriv j hj)
  refine hsum_deriv.congr_deriv ?_
  have hadd :
      (∑ j ∈ range (p + 1), (u' j * v j t + u j t * v' j)) =
        (∑ j ∈ range (p + 1), u' j * v j t) + ∑ j ∈ range (p + 1), u j t * v' j :=
    sum_add_distrib
  have hfirst : (∑ j ∈ range (p + 1), u' j * v j t) =
      -∑ j ∈ range p, (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j - 1).factorial : ℝ) *
        Real.log (1 - t) ^ (p - j - 1) * v j t / (1 - t) := by
    rw [sum_range_succ, ← sum_neg_distrib]
    have hlast : u' p * v p t = 0 := by simp [u']
    rw [hlast, add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [u', mem_range.mp hj, ↓reduceIte]
    ring
  have hsecond : (∑ j ∈ range (p + 1), u j t * v' j) =
      (n : ℝ) * t ^ (n - 1) * Real.log (1 - t) ^ p +
        ∑ j ∈ range p, (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j - 1).factorial : ℝ) *
          Real.log (1 - t) ^ (p - j - 1) * v j t / (1 - t) := by
    rw [sum_range_succ']
    have h0 : u 0 t * v' 0 = (n : ℝ) * t ^ (n - 1) * Real.log (1 - t) ^ p := by
      have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      simp only [u, v', pow_zero, one_mul, Nat.sub_zero, ↓reduceIte, div_self hp0]
      ring
    rw [h0, add_comm]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hjp : j < p := mem_range.mp hj
    have hsub : p - (j + 1) = p - j - 1 := by omega
    simp only [u, v', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hsub, pow_succ']
    ring
  rw [hadd, hfirst, hsecond]
  ring

/-- Partial-interval logarithmic power integral evaluation in terms of `mhtss`:
for $n \ge 1$, $p \in \mathbb{N}_0$, and $x \in (-\infty, 1)$,
$\int_0^x t^{n-1} \log^p(1 - t)\,dt = p! \frac{(-1)^p}{n} \zeta_n^\star(\{1\}_p; x)
  + \frac{1}{n} \sum_{j=0}^{p-1} (-1)^j j! \binom{p}{j} \log^{p-j}(1 - x)
    \bigl(\zeta_n^\star(\{1\}_j; x) - \zeta_n^\star(\{1\}_j)\bigr)$. -/
theorem integral_pow_mul_log_one_sub_eq_mhtss {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {x : ℝ} (hx : x < 1) :
    (∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ p) =
      (p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) * mhtss n (List.replicate p 1) x +
        (1 / (n : ℝ)) * ∑ j ∈ range p, (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) *
          Real.log (1 - x) ^ (p - j) *
            (mhtss n (List.replicate j 1) x -
              MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun y ↦ (1 / (n : ℝ)) *
    (∑ j ∈ range (p + 1), (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j).factorial : ℝ) *
      Real.log (1 - y) ^ (p - j) *
      (mhtss n (List.replicate j 1) y -
        MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) +
    (-1 : ℝ) ^ p * (p.factorial : ℝ) / (n : ℝ) *
      MultipleZeta.unsignedHarmonicStar n (List.replicate p 1)
  have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (y ^ (n - 1) * Real.log (1 - y) ^ p) y := by
    intro y hy
    have hy1 : y < 1 := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at hy; exact hy.2.trans_lt hx
      · rw [uIcc_of_ge hx0.le] at hy; exact hy.2.trans_lt zero_lt_one
    refine (((hasDerivAt_mhtss_antideriv n p hy1).const_mul (1 / (n : ℝ))).add_const _).congr_deriv
      ?_
    field_simp [hn0]
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (n - 1) * Real.log (1 - y) ^ p) volume 0 x := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    have hy1 : y < 1 := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at hy; exact hy.2.trans_lt hx
      · rw [uIcc_of_ge hx0.le] at hy; exact hy.2.trans_lt zero_lt_one
    have h1y : 0 < 1 - y := sub_pos.mpr hy1
    exact ((continuous_pow (n - 1)).continuousWithinAt).mul
      (((Real.hasDerivAt_log h1y.ne').continuousAt.comp
        ((continuous_const.sub continuous_id).continuousAt)).pow p).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [sum_range_succ]
    have hprev : (∑ j ∈ range p, (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j).factorial : ℝ) *
        Real.log (1 - 0) ^ (p - j) *
        (mhtss n (List.replicate j 1) 0 -
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hne : p - j ≠ 0 := by have := mem_range.mp hj; omega
      simp [Real.log_one, zero_pow hne]
    rw [hprev, zero_add, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one]
    have hm0 : mhtss n (List.replicate p 1) 0 = 0 := by
      cases p with
      | zero => simp [zero_pow (by omega : n ≠ 0)]
      | succ p => rw [List.replicate_succ, mhtss_zero_right _ (List.cons_ne_nil _ _)]
    rw [hm0]
    ring
  rw [hF0, sub_zero] at hftc
  rw [hftc]
  dsimp only [F]
  rw [sum_range_succ]
  have hchoose : ∀ j ∈ range p, (p.factorial : ℝ) / ((p - j).factorial : ℝ) =
      (j.factorial : ℝ) * (p.choose j : ℝ) := fun j hj ↦ by
    have hj_le : j ≤ p := (mem_range.mp hj).le
    have hfac := Nat.choose_mul_factorial_mul_factorial hj_le
    have hden : ((p - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff hden, mul_comm (j.factorial : ℝ)]
    exact_mod_cast hfac.symm
  have hsum_eq : (∑ j ∈ range p, (-1 : ℝ) ^ j * (p.factorial : ℝ) / ((p - j).factorial : ℝ) *
        Real.log (1 - x) ^ (p - j) *
        (mhtss n (List.replicate j 1) x -
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) =
      ∑ j ∈ range p, (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) *
        Real.log (1 - x) ^ (p - j) *
        (mhtss n (List.replicate j 1) x -
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mul_div_assoc, hchoose j hj]
    ring
  rw [hsum_eq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  ring

private lemma mhtss_continuous (n : ℕ) (s : List ℕ) : Continuous (mhtss n s) := by
  induction s generalizing n with
  | nil => simpa [funext (mhtss_nil n)] using continuous_pow n
  | cons k ks ih =>
    have hfun : mhtss n (k :: ks) =
        fun x ↦ ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * mhtss m ks x := by
      ext x; rw [mhtss_cons]
    rw [hfun]
    fun_prop

private lemma mhtss_sub_one_abs_le (n : ℕ) (s : List ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |mhtss n s x - mhtss n s 1| ≤ C * (1 - x) := by
  induction s generalizing n with
  | nil =>
    refine ⟨(n : ℝ), Nat.cast_nonneg n, fun x hx ↦ ?_⟩
    simp only [mhtss_nil, one_pow]
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : x ^ (n + 1) - 1 = x * (x ^ n - 1) - (1 - x) := by ring
      rw [hsplit]
      have h1 : |x * (x ^ n - 1) - (1 - x)| ≤ |x| * |x ^ n - 1| + |1 - x| := by
        calc |x * (x ^ n - 1) - (1 - x)|
            ≤ |x * (x ^ n - 1)| + |1 - x| := abs_sub _ _
          _ = |x| * |x ^ n - 1| + |1 - x| := by rw [abs_mul]
      have hx_le : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
      have h1x : |1 - x| = 1 - x := abs_of_nonneg (sub_nonneg.mpr hx.2)
      calc |x * (x ^ n - 1) - (1 - x)|
          ≤ 1 * ((n : ℝ) * (1 - x)) + (1 - x) := by
            refine h1.trans (add_le_add ?_ (le_of_eq h1x))
            exact mul_le_mul hx_le ih (abs_nonneg _) zero_le_one
        _ = ((n + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring
  | cons k ks ih =>
    choose C hC0 hC using fun m : ℕ ↦ ih m
    refine ⟨∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ k) * C m,
      sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hC0 m), fun x hx ↦ ?_⟩
    rw [mhtss_cons, mhtss_cons, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ) ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC m x hx) (by positivity)

/-- Logarithmic power integral on $[0, 1]$: for $n \ge 1$ and $p \in \mathbb{N}_0$,
$\int_0^1 t^{n-1} \log^p(1 - t)\,dt = (-1)^p p! \frac{\zeta_n^\star(\{1\}_p)}{n}$. -/
theorem integral_pow_mul_log_one_sub_eq {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ p) =
      (-1 : ℝ) ^ p * (p.factorial : ℝ) *
        MultipleZeta.unsignedHarmonicStar n (List.replicate p 1) / (n : ℝ) := by
  have hint := intervalIntegrable_pow_mul_log_one_sub (n - 1) p
  have hprim := intervalIntegral.continuousWithinAt_primitive (μ := volume) (a := 0)
    (b₁ := 0) (b₂ := 1) (b₀ := 1) (by simp) (by simpa using hint)
  have hlhs : Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ p)
      (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ p)) := by
    refine hprim.tendsto.mono_left (le_inf nhdsWithin_le_nhds ?_)
    rw [Filter.le_principal_iff]
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
  have h1m : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx⟩
    have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h
  have hmain_lim : Tendsto (fun x : ℝ ↦
      (p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) * mhtss n (List.replicate p 1) x)
      (𝓝[<] 1)
      (𝓝 ((p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) *
        MultipleZeta.unsignedHarmonicStar n (List.replicate p 1))) := by
    have ht : Tendsto (mhtss n (List.replicate p 1)) (𝓝[<] 1)
        (𝓝 (mhtss n (List.replicate p 1) 1)) :=
      ((mhtss_continuous n (List.replicate p 1)).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [mhtss_one_right] at ht
    exact ht.const_mul _
  have hterm_zero : ∀ j ∈ range p, Tendsto (fun x : ℝ ↦
      (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) * Real.log (1 - x) ^ (p - j) *
        (mhtss n (List.replicate j 1) x -
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)))
      (𝓝[<] 1) (𝓝 0) := fun j hj ↦ by
    have hjp : j < p := mem_range.mp hj
    obtain ⟨C, hC0, hC⟩ := mhtss_sub_one_abs_le n (List.replicate j 1)
    let K : ℝ := |(-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ)| * C
    have hlog_lim : Tendsto (fun u : ℝ ↦ (-Real.log u) ^ (p - j) * u) (𝓝[>] 0) (𝓝 0) := by
      have hd : 0 < ((p - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase :=
        (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < 1 / ((p - j : ℕ) : ℝ))).neg
      rw [neg_zero] at hbase
      have hp := hbase.pow (p - j)
      rw [zero_pow (by omega : p - j ≠ 0)] at hp
      refine hp.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hu0 : 0 < u := hu
      rw [← neg_mul, mul_pow, ← Real.rpow_natCast (u ^ (1 / ((p - j : ℕ) : ℝ))) (p - j),
        ← Real.rpow_mul hu0.le, one_div_mul_cancel hd.ne', Real.rpow_one]
    have hlim_x : Tendsto (fun x : ℝ ↦ K * ((-Real.log (1 - x)) ^ (p - j) * (1 - x)))
        (𝓝[<] 1) (𝓝 0) := by
      have h := (hlog_lim.comp h1m).const_mul K
      simpa only [Function.comp_def, mul_zero] using h
    refine squeeze_zero_norm' ?_ hlim_x
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hbd := hC x ⟨hx.1.le, hx.2.le⟩
    rw [mhtss_one_right] at hbd
    have hlog_neg : Real.log (1 - x) ≤ 0 :=
      (Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])).le
    have hneg_nn : 0 ≤ -Real.log (1 - x) := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonpos hlog_neg]
    calc |(-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ)| * (-Real.log (1 - x)) ^ (p - j) *
          |mhtss n (List.replicate j 1) x -
            MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)|
        ≤ |(-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ)| * (-Real.log (1 - x)) ^ (p - j) *
            (C * (1 - x)) := by
              exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (abs_nonneg _) (pow_nonneg hneg_nn _))
      _ = K * ((-Real.log (1 - x)) ^ (p - j) * (1 - x)) := by dsimp only [K]; ring
  have hrhs_lim : Tendsto (fun x : ℝ ↦
      (p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) * mhtss n (List.replicate p 1) x +
        (1 / (n : ℝ)) * ∑ j ∈ range p, (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) *
          Real.log (1 - x) ^ (p - j) *
            (mhtss n (List.replicate j 1) x -
              MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)))
      (𝓝[<] 1)
      (𝓝 ((p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) *
        MultipleZeta.unsignedHarmonicStar n (List.replicate p 1))) := by
    have hsum_raw : ∀ S : Finset ℕ, (∀ j ∈ S, Tendsto (fun x : ℝ ↦
        (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) * Real.log (1 - x) ^ (p - j) *
          (mhtss n (List.replicate j 1) x -
            MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) (𝓝[<] 1) (𝓝 0)) →
        Tendsto (fun x : ℝ ↦ ∑ j ∈ S,
          (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) * Real.log (1 - x) ^ (p - j) *
            (mhtss n (List.replicate j 1) x -
              MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) (𝓝[<] 1) (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        simp_rw [sum_insert ha]
        simpa only [add_zero] using (hS a (mem_insert_self a s)).add
          (ih fun j hj ↦ hS j (mem_insert_of_mem hj))
    have hsum0 : Tendsto (fun x : ℝ ↦ (1 / (n : ℝ)) * ∑ j ∈ range p,
        (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) * Real.log (1 - x) ^ (p - j) *
          (mhtss n (List.replicate j 1) x -
            MultipleZeta.unsignedHarmonicStar n (List.replicate j 1))) (𝓝[<] 1) (𝓝 0) := by
      simpa only [mul_zero] using (hsum_raw (range p) hterm_zero).const_mul (1 / (n : ℝ))
    simpa only [add_zero] using hmain_lim.add hsum0
  have heq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.log (1 - t) ^ p) =ᶠ[𝓝[<] 1]
      fun x : ℝ ↦
        (p.factorial : ℝ) * ((-1 : ℝ) ^ p / (n : ℝ)) * mhtss n (List.replicate p 1) x +
          (1 / (n : ℝ)) * ∑ j ∈ range p, (-1 : ℝ) ^ j * (j.factorial : ℝ) * (p.choose j : ℝ) *
            Real.log (1 - x) ^ (p - j) *
              (mhtss n (List.replicate j 1) x -
                MultipleZeta.unsignedHarmonicStar n (List.replicate j 1)) :=
    eventually_nhdsWithin_of_forall fun _ hx ↦ integral_pow_mul_log_one_sub_eq_mhtss hn p hx
  have huniq := tendsto_nhds_unique (hlhs.congr' heq) hrhs_lim
  rw [huniq]
  ring

end LogIntegrals

section ShiftedSums

/-- Shifted multiple harmonic star sum decomposition: for any composition
$\mathbf{k} = (k_1, \dots, k_r)$ and $l, n \in \mathbb{N}_0$,
$\sum_{n \ge n_1 \ge \cdots \ge n_r > 0} \prod_{j=1}^r \frac{1}{(n_j + l)^{k_j}}
  = (-1)^r \sum_{j=0}^r (-1)^j \zeta_{n+l}^\star(\overrightarrow{\mathbf{k}}_j)
    \zeta_l(\overleftarrow{\mathbf{k}}_{j+1})$. -/
theorem shifted_harmonic_star_eq_sum (k : List ℕ) (l n : ℕ) :
    (∑ u : {u : Fin k.length → Fin n // Antitone u},
      ∏ j : Fin k.length, 1 / (((u.1 j : ℕ) + 1 + l : ℝ) ^ k[j])) =
      (-1 : ℝ) ^ k.length * ∑ j ∈ range (k.length + 1),
        (-1 : ℝ) ^ j * MultipleZeta.unsignedHarmonicStar (n + l) (k.take j) *
          unsignedHarmonic l (k.drop j).reverse := by
  let fs : List (ℕ → ℝ) := k.map fun kj (m : ℕ) ↦ 1 / (m : ℝ) ^ kj
  have hlen : fs.length = k.length := List.length_map _
  have hlen' : (fs.map fun f m ↦ f (m + l)).length = k.length := by simp [fs]
  have hlhs : MultipleZeta.seqHarmonicStarSum n (fs.map fun f m ↦ f (m + l)) =
      ∑ u : {u : Fin k.length → Fin n // Antitone u},
        ∏ j : Fin k.length, 1 / (((u.1 j : ℕ) + 1 + l : ℝ) ^ k[j]) := by
    rw [MultipleZeta.seqHarmonicStarSum_eq_sum_antitone]
    let e : {u : Fin k.length → Fin n // Antitone u} ≃
        {u : Fin (fs.map fun f m ↦ f (m + l)).length → Fin n // Antitone u} :=
      ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen'), fun _ _ h ↦ u.2 h⟩,
       fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen'.symm), fun _ _ h ↦ u.2 h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hlen'.symm).prod_comp]
    refine prod_congr rfl fun j _ ↦ ?_
    simp only [fs, e, Equiv.coe_fn_symm_mk, finCongr_apply, Fin.val_cast, List.getElem_map,
      Nat.cast_add, Nat.cast_one, Fin.getElem_fin]
  have hrhs : (-1 : ℝ) ^ fs.length * ∑ j ∈ range (fs.length + 1),
        (-1 : ℝ) ^ j * MultipleZeta.seqHarmonicStarSum (n + l) (fs.take j) *
          MultipleZeta.seqHarmonicSum l (fs.drop j).reverse =
      (-1 : ℝ) ^ k.length * ∑ j ∈ range (k.length + 1),
        (-1 : ℝ) ^ j * MultipleZeta.unsignedHarmonicStar (n + l) (k.take j) *
          unsignedHarmonic l (k.drop j).reverse := by
    rw [hlen]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have htake : fs.take j = (k.take j).map fun kj (m : ℕ) ↦ 1 / (m : ℝ) ^ kj := by
      simp [fs, List.map_take]
    have hdrop : (fs.drop j).reverse =
        (k.drop j).reverse.map fun kj (m : ℕ) ↦ 1 / (m : ℝ) ^ kj := by
      simp [fs, List.map_drop, List.map_reverse]
    rw [htake, hdrop, ← unsignedHarmonicStar_eq_seqHarmonicStarSum, ← unsignedHarmonic_def]
  rw [← hlhs, ← hrhs]
  exact MultipleZeta.seqHarmonicStarSum_shift n l fs

/-- Shifted repeated-ones multiple harmonic star sum in terms of harmonic Bell numbers and
unsigned Stirling numbers of the first kind: for $1 \le l \le j$ and $d \in \mathbb{N}_0$,
$\sum_{j - l + 1 \ge i_1 \ge \cdots \ge i_d \ge 1} \frac{1}{(i_1 + l - 1) \cdots (i_d + l - 1)}
  = (-1)^d \sum_{h=0}^d (-1)^h \frac{Y_h(j)}{h!} \frac{s(l, d + 1 - h)}{(l - 1)!}$. -/
theorem shifted_replicate_one_harmonic_star_eq {j l : ℕ} (hl : 1 ≤ l) (hlj : l ≤ j) (d : ℕ) :
    (∑ u : {u : Fin d → Fin (j - l + 1) // Antitone u},
      ∏ i : Fin d, 1 / (((u.1 i : ℕ) + l : ℝ))) =
      (-1 : ℝ) ^ d * ∑ h ∈ range (d + 1),
        (-1 : ℝ) ^ h * (bellHarmonic h j / (h.factorial : ℝ)) *
          ((Nat.stirlingFirst l (d + 1 - h) : ℝ) / ((l - 1).factorial : ℝ)) := by
  have hshift := shifted_harmonic_star_eq_sum (List.replicate d 1) (l - 1) (j - l + 1)
  have hlen : (List.replicate d 1).length = d := List.length_replicate
  have hjl : j - l + 1 + (l - 1) = j := by omega
  have hlhs_eq :
      (∑ u : {u : Fin d → Fin (j - l + 1) // Antitone u},
        ∏ i : Fin d, 1 / (((u.1 i : ℕ) + l : ℝ))) =
      ∑ u : {u : Fin (List.replicate d 1).length → Fin (j - l + 1) // Antitone u},
        ∏ i : Fin (List.replicate d 1).length,
          1 / (((u.1 i : ℕ) + 1 + ((l - 1 : ℕ) : ℝ)) ^ (List.replicate d 1)[i]) := by
    let e : {u : Fin (List.replicate d 1).length → Fin (j - l + 1) // Antitone u} ≃
        {u : Fin d → Fin (j - l + 1) // Antitone u} :=
      ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ h ↦ u.2 h⟩,
       fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ h ↦ u.2 h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr hlen).prod_comp]
    refine prod_congr rfl fun i _ ↦ ?_
    have hget : (List.replicate d 1)[i.1]'(by simpa using i.2) = 1 := List.getElem_replicate ..
    change 1 / (((u.1 (i.cast hlen) : ℕ) + l : ℝ)) =
      1 / ((((u.1 (i.cast hlen) : ℕ) + 1 + ((l - 1 : ℕ) : ℝ)) ^
        (List.replicate d 1)[i.1]'(by simpa using i.2)))
    rw [hget, pow_one]
    congr 1
    have hnat : (u.1 (i.cast hlen) : ℕ) + l = (u.1 (i.cast hlen) : ℕ) + 1 + (l - 1) := by omega
    have hcast : (((u.1 (i.cast hlen) : ℕ) + l : ℕ) : ℝ) =
        (((u.1 (i.cast hlen) : ℕ) + 1 + (l - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hcast
  rw [hlhs_eq, hshift, hlen, hjl]
  congr 1
  refine sum_congr rfl fun h hh ↦ ?_
  have hhd : h ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hh)
  rw [List.take_replicate, Nat.min_eq_left hhd, List.drop_replicate, List.reverse_replicate,
    unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial]
  have hst := stirlingFirst_eq_factorial_mul_unsignedHarmonic hl (by omega : 1 ≤ d + 1 - h)
  have hlfac : ((l - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show d + 1 - h - 1 = d - h by omega] at hst
  rw [hst, mul_div_cancel_left₀ _ hlfac]

end ShiftedSums

end Papers.arxiv_2403_17952
