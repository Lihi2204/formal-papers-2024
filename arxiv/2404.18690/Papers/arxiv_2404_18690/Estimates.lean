module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Mask Polynomial Estimates, Trigonometric Lower Bounds, and Dual-Tower Bounds

Formalizes Lemma 2.5, Lemma 2.6, and Proposition 2.7 of Yali Zheng and Yingqing Xiao, *"On the
spectrality of a class of Moran
measures"* (`arXiv:2404.18690`).

## Main declarations

* `counterexample_lem2_5_literal`: counterexample to the literal inequality $1 - x^2 / 6$ in
  Lemma 2.5(i) (`main.tex:289`), where the factor $(N_n \pi / P_n)^2$ from eq. `(2.3)` was omitted.
* `norm_maskPoly_consecutive_ge`, `norm_maskPoly_pair_eq_abs_cos`, `norm_maskPoly_pair_ge`,
  `norm_maskPoly_triple_ge`, `norm_maskPoly_triple_sq`: Lemma 2.5(i) (repaired eq. `(2.3)`),
  Lemma 2.5(ii)–(iii), and eq. `(2.2)`.
* `trigTriple`, `one_add_eight_trigTriple_eq_norm_sq`, `one_add_eight_trigTriple_nonneg`,
  `one_add_eight_trigTriple_pos`, `exists_pos_le_one_add_eight_trigTriple`,
  `sInf_one_add_eight_trigTriple_pos_sharp`, `sInf_one_add_eight_trigTriple_pos`: Lemma 2.6.
* `hBound`, `hBound_pos`, `abs_div_scaleProd_le_one_sub_pow`, `abs_div_scaleProd_le_one`,
  `abs_add_div_scaleProd_lt_hBound`, `abs_add_div_scaleProd_le_hBound`, `prop2_7_t1`,
  `prop2_7_t3`, `prop2_7_t2`: Proposition 2.7.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2404_18690

/-! ### 1. Elementary Trigonometric Inequalities and Lemma 2.5 -/

private lemma abs_sin_abs_eq (x : ℝ) : |Real.sin (|x|)| = |Real.sin x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sin_neg, abs_neg]

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cos_neg] using h (-x) (neg_nonneg.mpr hx)
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)
  have hderiv : ∀ s : ℝ, HasDerivAt g (-Real.sin s + s) s := fun s ↦ by
    have h1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (0 - 2 * s ^ (2 - 1) / 2) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hderiv s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        linarith [Real.sin_le hs0])
  have h0 : g 0 ≤ g t := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [g, Real.cos_zero] at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun s ↦ Real.sin s - (s - s ^ 3 / 6)
  have hderiv : ∀ s : ℝ, HasDerivAt f (Real.cos s - (1 - s ^ 2 / 2)) s := fun s ↦ by
    have h1 : HasDerivAt Real.sin (Real.cos s) s := Real.hasDerivAt_sin s
    have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - 3 * s ^ (3 - 1) / 6) s :=
      (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)
    convert h1.sub h2 using 1
    ring
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt) fun s ↦ by
      rw [(hderiv s).deriv]
      linarith [one_sub_sq_div_two_le_cos s]
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, Real.sin_zero] at h0
  linarith

private lemma norm_one_sub_exp_neg_two_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(2 * Complex.I * (θ : ℂ)))‖ = 2 * |Real.sin θ| := by
  have hfac :
      (1 : ℂ) - Complex.exp (-(2 * Complex.I * (θ : ℂ))) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · push_cast; ring_nf; exact Complex.exp_zero.symm
    · congr 1; push_cast; ring
  have hdiff :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma norm_maskPoly_consecutive_eq {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : Real.sin t ≠ 0) :
    ‖maskPoly ((Finset.range N).image Int.ofNat) (t / Real.pi)‖ =
      |Real.sin ((N : ℝ) * t)| / ((N : ℝ) * |Real.sin t|) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set z : ℂ := Complex.exp (-(2 * Complex.I * (t : ℂ)))
  have hcard : (((Finset.range N).image Int.ofNat).card : ℂ) = (N : ℂ) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
  have hsum :
      ∑ d ∈ (Finset.range N).image Int.ofNat,
          Complex.exp (-(2 * Real.pi * Complex.I) * ((d : ℝ) * (t / Real.pi) : ℝ)) =
        ∑ k ∈ Finset.range N, z ^ k := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    have hmul : (Real.pi : ℂ) * ((t : ℂ) / (Real.pi : ℂ)) = (t : ℂ) :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpi)
    push_cast
    calc -(2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * ((t : ℂ) / (Real.pi : ℂ)))
        = -(2 * Complex.I * (k : ℂ)) * ((Real.pi : ℂ) * ((t : ℂ) / (Real.pi : ℂ))) := by ring
      _ = -(2 * Complex.I * (k : ℂ)) * (t : ℂ) := by rw [hmul]
      _ = (k : ℂ) * -(2 * Complex.I * (t : ℂ)) := by ring
  have hz1 : z ≠ 1 := by
    intro h
    have hnorm : ‖(1 : ℂ) - z‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [norm_one_sub_exp_neg_two_I_mul] at hnorm
    have hsin : |Real.sin t| = 0 := by linarith
    exact ht (abs_eq_zero.mp hsin)
  have hgeom : ∑ k ∈ Finset.range N, z ^ k = (1 - z ^ N) / (1 - z) := by
    rw [geom_sum_eq hz1]
    have h1 : z - 1 = -(1 - z) := by ring
    have h2 : z ^ N - 1 = -(1 - z ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  have hzN : z ^ N = Complex.exp (-(2 * Complex.I * (((N : ℝ) * t : ℝ) : ℂ))) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [maskPoly_def, hcard, hsum, hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hzN,
    norm_one_sub_exp_neg_two_I_mul, norm_one_sub_exp_neg_two_I_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsin_pos : 0 < |Real.sin t| := abs_pos.mpr ht
  field_simp [hNpos.ne', hsin_pos.ne']

/-- Counterexample to the literal inequality $1 - x^2 / 6$ in Lemma 2.5(i) (`main.tex:289`):
with $N = 4$, $P = 8$ (satisfying **(T1)**) and $x = 2$, the mask polynomial vanishes while
$1 - 2^2 / 6 = 1/3 > 0$. -/
theorem counterexample_lem2_5_literal :
    SatisfiesT1 8 ((Finset.range 4).image Int.ofNat) ∧
      ‖maskPoly ((Finset.range 4).image Int.ofNat) ((2 : ℝ) / (8 : ℝ))‖ <
        1 - (2 : ℝ) ^ 2 / 6 := by
  refine ⟨satisfiesT1_iff.mpr ⟨4, by norm_num, rfl, by norm_num, by norm_num⟩, ?_⟩
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  have heq : (2 : ℝ) / (8 : ℝ) = (Real.pi / 4) / Real.pi := by
    have hpi := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  rw [heq, norm_maskPoly_consecutive_eq (by norm_num : 0 < 4) hsin]
  have h4 : ((4 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi := by norm_num; ring
  rw [h4, Real.sin_pi, abs_zero, zero_div]
  norm_num

/-- Sharp repair of Lemma 2.5(i) (equation `(2.3)`, `main.tex:308`): for any $N > 0$, $P \neq 0$,
and $x \in \mathbb{R}$,
$\|m_{\{0,\dots,N-1\}}(x / P)\| \ge 1 - \frac{1}{6}(N \pi x / P)^2$. -/
theorem norm_maskPoly_consecutive_ge {N : ℕ} (hN : 0 < N) {P : ℤ} (hP : P ≠ 0) (x : ℝ) :
    1 - (1 / 6 : ℝ) * ((N : ℝ) * Real.pi * x / (P : ℝ)) ^ 2 ≤
      ‖maskPoly ((Finset.range N).image Int.ofNat) (x / (P : ℝ))‖ := by
  have hP' : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  set t : ℝ := Real.pi * x / (P : ℝ)
  set u : ℝ := (N : ℝ) * t
  have hu : u = (N : ℝ) * Real.pi * x / (P : ℝ) := by simp only [u, t]; ring
  rw [← hu]
  by_cases h6 : 6 ≤ u ^ 2
  · have hle : 1 - (1 / 6 : ℝ) * u ^ 2 ≤ 0 := by linarith
    exact hle.trans (norm_nonneg _)
  · push Not at h6
    by_cases ht0 : t = 0
    · have hx0 : x / (P : ℝ) = 0 := by
        have hmul : Real.pi * (x / (P : ℝ)) = 0 := by
          simpa [t, mul_div_assoc] using ht0
        exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
      have hne : ((Finset.range N).image Int.ofNat).Nonempty :=
        (Finset.nonempty_range_iff.mpr hN.ne').image _
      rw [hx0, maskPoly_zero hne, norm_one]
      have hu0 : u = 0 := by simp [u, ht0]
      rw [hu0]; norm_num
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hu_abs_lt_pi : |u| < Real.pi := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsq : |u| ^ 2 < Real.pi ^ 2 := by
          rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg u, Real.pi_pos]
      have ht_le_u : |t| ≤ |u| := by
        rw [show |u| = (N : ℝ) * |t| by simp [u, abs_mul, abs_of_pos hNpos]]
        nlinarith [abs_nonneg t]
      have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
      have ht_abs_lt_pi : |t| < Real.pi := lt_of_le_of_lt ht_le_u hu_abs_lt_pi
      have hsin_abs_pos : 0 < |Real.sin t| := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi ht_abs_pos ht_abs_lt_pi
        rw [← abs_sin_abs_eq t]
        exact abs_pos.mpr hpos.ne'
      have hsin_ne : Real.sin t ≠ 0 := abs_pos.mp hsin_abs_pos
      have harg : x / (P : ℝ) = t / Real.pi := by
        simp only [t]; field_simp [Real.pi_ne_zero, hP']
      rw [harg, norm_maskPoly_consecutive_eq hN hsin_ne]
      have hden_pos : 0 < (N : ℝ) * |Real.sin t| := mul_pos hNpos hsin_abs_pos
      have hden_le : (N : ℝ) * |Real.sin t| ≤ |u| := by
        rw [show |u| = (N : ℝ) * |t| by simp [u, abs_mul, abs_of_pos hNpos]]
        exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hNpos.le
      have hu_pos : 0 < |u| := lt_of_lt_of_le hden_pos hden_le
      have hstep1 : |Real.sin u| / |u| ≤ |Real.sin u| / ((N : ℝ) * |Real.sin t|) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_le
      have hstep2 : 1 - (1 / 6 : ℝ) * u ^ 2 ≤ |Real.sin u| / |u| := by
        have hcube : |u| - |u| ^ 3 / 6 ≤ Real.sin |u| := sub_cube_div_six_le_sin (abs_nonneg u)
        have hsin_le : Real.sin |u| ≤ |Real.sin u| := by
          rw [← abs_sin_abs_eq u]; exact le_abs_self _
        rw [le_div_iff₀ hu_pos]
        have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [hcube, hsin_le, hsq]
      exact hstep2.trans hstep1

/-- Exact norm identity for a two-element digit set $\{0, d\}$:
$\|m_{\{0, d\}}(x / P)\| = |\cos(\pi d x / P)|$. -/
theorem norm_maskPoly_pair_eq_abs_cos {d : ℤ} (hd : d ≠ 0) {P : ℤ} (hP : P ≠ 0) (x : ℝ) :
    ‖maskPoly {0, d} (x / (P : ℝ))‖ = |Real.cos (Real.pi * (d : ℝ) * x / (P : ℝ))| := by
  have hP' : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  have h0d : (0 : ℤ) ≠ d := hd.symm
  set θ : ℝ := Real.pi * (d : ℝ) * x / (P : ℝ)
  have hcard : (({0, d} : Finset ℤ).card : ℂ) = 2 := by
    rw [Finset.card_pair h0d]; norm_num
  have hsum :
      ∑ k ∈ ({0, d} : Finset ℤ),
          Complex.exp (-(2 * Real.pi * Complex.I) * ((k : ℝ) * (x / (P : ℝ)) : ℝ)) =
        1 + Complex.exp (-(2 * Complex.I * (θ : ℂ))) := by
    rw [Finset.sum_pair h0d]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    congr 2
    simp only [θ]
    push_cast
    field_simp [hP']
  have hfac :
      (1 : ℂ) + Complex.exp (-(2 * Complex.I * (θ : ℂ))) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
    have hadd :
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [← hadd, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · push_cast; ring_nf; exact Complex.exp_zero.symm
    · congr 1; push_cast; ring
  rw [maskPoly_def, hcard, hsum, hfac, norm_mul, norm_mul, norm_inv,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num; ring

/-- Lemma 2.5(ii) (`main.tex:292`): for $d \neq 0$, $P \neq 0$, and $x \in \mathbb{R}$,
$\|m_{\{0, d\}}(x / P)\| \ge 1 - \frac{1}{2}(\pi d x / P)^2$. -/
theorem norm_maskPoly_pair_ge {d : ℤ} (hd : d ≠ 0) {P : ℤ} (hP : P ≠ 0) (x : ℝ) :
    1 - (1 / 2 : ℝ) * (Real.pi * (d : ℝ) * x / (P : ℝ)) ^ 2 ≤
      ‖maskPoly {0, d} (x / (P : ℝ))‖ := by
  rw [norm_maskPoly_pair_eq_abs_cos hd hP x]
  have hcos := one_sub_sq_div_two_le_cos (Real.pi * (d : ℝ) * x / (P : ℝ))
  have habs := le_abs_self (Real.cos (Real.pi * (d : ℝ) * x / (P : ℝ)))
  linarith

private lemma norm_one_add_two_exp_eq (u v : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(2 * Complex.I * (u : ℂ))) +
        Complex.exp (-(2 * Complex.I * (v : ℂ)))‖ =
      ‖Complex.exp ((((u + v : ℝ) : ℂ)) * Complex.I) + ((2 * Real.cos (u - v) : ℝ) : ℂ)‖ := by
  have hmul :
      Complex.exp ((((u + v : ℝ) : ℂ)) * Complex.I) *
          ((1 : ℂ) + Complex.exp (-(2 * Complex.I * (u : ℂ))) +
            Complex.exp (-(2 * Complex.I * (v : ℂ)))) =
        Complex.exp ((((u + v : ℝ) : ℂ)) * Complex.I) + ((2 * Real.cos (u - v) : ℝ) : ℂ) := by
    have hcos :
        Complex.exp ((((v - u : ℝ) : ℂ)) * Complex.I) +
            Complex.exp ((((u - v : ℝ) : ℂ)) * Complex.I) =
          ((2 * Real.cos (u - v) : ℝ) : ℂ) := by
      have hv : (((v - u : ℝ) : ℂ)) * Complex.I = -((((u - v : ℝ) : ℂ)) * Complex.I) := by
        push_cast; ring
      rw [hv, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [mul_add, mul_add, mul_one, ← Complex.exp_add, ← Complex.exp_add, add_assoc]
    congr 1
    rw [← hcos]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [← hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma maskPoly_triple_eq {a b : ℤ} (ha : 0 < a) (hab : a < b) {P : ℤ} (hP : P ≠ 0)
    (x : ℝ) :
    maskPoly {0, a, b} (x / (P : ℝ)) =
      (3 : ℂ)⁻¹ *
        ((1 : ℂ) + Complex.exp (-(2 * Complex.I * ((Real.pi * (a : ℝ) * x / (P : ℝ) : ℝ) : ℂ))) +
          Complex.exp (-(2 * Complex.I * ((Real.pi * (b : ℝ) * x / (P : ℝ) : ℝ) : ℂ)))) := by
  have hP' : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  have h0_not : (0 : ℤ) ∉ ({a, b} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  have hab_ne : a ≠ b := hab.ne
  have hcard : (({0, a, b} : Finset ℤ).card : ℂ) = 3 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair hab_ne]; norm_num
  rw [maskPoly_def, hcard, Finset.sum_insert h0_not, Finset.sum_pair hab_ne]
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  congr 1
  rw [add_assoc]
  congr 1
  congr 1
  · congr 1; push_cast; field_simp [hP']
  · congr 1; push_cast; field_simp [hP']

/-- Lemma 2.5(iii) (`main.tex:295`): for $0 < a < b$, $P \neq 0$, and $x \in \mathbb{R}$,
$\|m_{\{0, a, b\}}(x / P)\| \ge \frac{1}{3}|\cos(\pi(a+b)x/P) + 2\cos(\pi(a-b)x/P)|$. -/
theorem norm_maskPoly_triple_ge {a b : ℤ} (ha : 0 < a) (hab : a < b) {P : ℤ} (hP : P ≠ 0)
    (x : ℝ) :
    (1 / 3 : ℝ) *
        |Real.cos (Real.pi * ((a + b : ℤ) : ℝ) * x / (P : ℝ)) +
          2 * Real.cos (Real.pi * ((a - b : ℤ) : ℝ) * x / (P : ℝ))| ≤
      ‖maskPoly {0, a, b} (x / (P : ℝ))‖ := by
  have hP' : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  set u : ℝ := Real.pi * (a : ℝ) * x / (P : ℝ)
  set v : ℝ := Real.pi * (b : ℝ) * x / (P : ℝ)
  have huv_add : u + v = Real.pi * ((a + b : ℤ) : ℝ) * x / (P : ℝ) := by
    simp only [u, v]; push_cast; field_simp [hP']
  have huv_sub : u - v = Real.pi * ((a - b : ℤ) : ℝ) * x / (P : ℝ) := by
    simp only [u, v]; push_cast; field_simp [hP']
  rw [maskPoly_triple_eq ha hab hP x, norm_mul, norm_inv,
    show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num, norm_one_add_two_exp_eq u v, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hre :
      (Complex.exp ((((u + v : ℝ) : ℂ)) * Complex.I) + ((2 * Real.cos (u - v) : ℝ) : ℂ)).re =
        Real.cos (u + v) + 2 * Real.cos (u - v) := by
    rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  rw [← huv_add, ← huv_sub, ← hre]
  exact Complex.abs_re_le_norm _

/-! ### 2. Trigonometric Product Function and Lemma 2.6 -/

/-- The two-variable trigonometric function $f(x, y) = \cos x \cos y \cos(x - y)$ from
Lemma 2.6 (`\label{lem 2.1}`, `main.tex:341`). -/
def trigTriple (x y : ℝ) : ℝ := Real.cos x * Real.cos y * Real.cos (x - y)

lemma trigTriple_def (x y : ℝ) :
    trigTriple x y = Real.cos x * Real.cos y * Real.cos (x - y) := by rfl

/-- Exact norm-squared identity relating `1 + 8 * trigTriple x y` to the 3-term exponential sum. -/
theorem one_add_eight_trigTriple_eq_norm_sq (x y : ℝ) :
    1 + 8 * trigTriple x y =
      ‖(1 : ℂ) + Complex.exp (-(2 * Complex.I * (x : ℂ))) +
        Complex.exp (-(2 * Complex.I * (y : ℂ)))‖ ^ 2 := by
  rw [norm_one_add_two_exp_eq x y, Complex.sq_norm, Complex.normSq_apply]
  have hre :
      (Complex.exp ((((x + y : ℝ) : ℂ)) * Complex.I) + ((2 * Real.cos (x - y) : ℝ) : ℂ)).re =
        Real.cos (x + y) + 2 * Real.cos (x - y) := by
    rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have him :
      (Complex.exp ((((x + y : ℝ) : ℂ)) * Complex.I) + ((2 * Real.cos (x - y) : ℝ) : ℂ)).im =
        Real.sin (x + y) := by
    rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, add_zero]
  rw [hre, him, trigTriple_def]
  have hcs := Real.cos_sq_add_sin_sq (x + y)
  have hsum : Real.cos (x + y) + Real.cos (x - y) = 2 * Real.cos x * Real.cos y := by
    rw [Real.cos_add, Real.cos_sub]; ring
  calc 1 + 8 * (Real.cos x * Real.cos y * Real.cos (x - y))
      = (Real.cos (x + y) ^ 2 + Real.sin (x + y) ^ 2) +
          4 * Real.cos (x - y) * (2 * Real.cos x * Real.cos y) := by rw [hcs]; ring
    _ = (Real.cos (x + y) ^ 2 + Real.sin (x + y) ^ 2) +
          4 * Real.cos (x - y) * (Real.cos (x + y) + Real.cos (x - y)) := by rw [← hsum]
    _ = (Real.cos (x + y) + 2 * Real.cos (x - y)) * (Real.cos (x + y) + 2 * Real.cos (x - y)) +
          Real.sin (x + y) * Real.sin (x + y) := by ring

/-- Equation `(2.2)` (`main.tex:333`): exact formula for $\|m_{\{0, a, b\}}(x / P)\|^2$. -/
theorem norm_maskPoly_triple_sq {a b : ℤ} (ha : 0 < a) (hab : a < b) {P : ℤ} (hP : P ≠ 0)
    (x : ℝ) :
    ‖maskPoly {0, a, b} (x / (P : ℝ))‖ ^ 2 =
      (1 / 9 : ℝ) *
        (1 + 8 * Real.cos (Real.pi * (a : ℝ) * x / (P : ℝ)) *
          Real.cos (Real.pi * (b : ℝ) * x / (P : ℝ)) *
          Real.cos (Real.pi * ((a - b : ℤ) : ℝ) * x / (P : ℝ))) := by
  have hP' : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
  set u : ℝ := Real.pi * (a : ℝ) * x / (P : ℝ)
  set v : ℝ := Real.pi * (b : ℝ) * x / (P : ℝ)
  have huv_sub : u - v = Real.pi * ((a - b : ℤ) : ℝ) * x / (P : ℝ) := by
    simp only [u, v]; push_cast; field_simp [hP']
  rw [maskPoly_triple_eq ha hab hP x, norm_mul, norm_inv,
    show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num, mul_pow, inv_pow,
    ← one_add_eight_trigTriple_eq_norm_sq u v, trigTriple_def, ← huv_sub]
  ring

/-- Global nonnegativity $1 + 8 \cos x \cos y \cos(x - y) \ge 0$. -/
lemma one_add_eight_trigTriple_nonneg (x y : ℝ) : 0 ≤ 1 + 8 * trigTriple x y := by
  rw [one_add_eight_trigTriple_eq_norm_sq]
  exact sq_nonneg _

private lemma eq_two_pi_div_three_of_cos_eq_neg_half {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 4 * Real.pi / 3) (hcos : Real.cos t = -(1 / 2 : ℝ)) :
    t = 2 * Real.pi / 3 := by
  have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h23_mem : 2 * Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_cases hle : t ≤ Real.pi
  · exact Real.strictAntiOn_cos.injOn ⟨ht0, hle⟩ h23_mem (hcos.trans h23.symm)
  · exfalso
    push Not at hle
    set s : ℝ := 2 * Real.pi - t
    have hs_mem : s ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt : 2 * Real.pi / 3 < s := by simp only [s]; linarith
    have hcos_s : Real.cos s = -(1 / 2 : ℝ) := by
      simp only [s, Real.cos_two_pi_sub, hcos]
    have hstrict := Real.strictAntiOn_cos h23_mem hs_mem hlt
    linarith

/-- Strict positivity $1 + 8 f(x, y) > 0$ on the open same-sign square
$\{xy \ge 0,\ |x| < 2\pi/3,\ |y| < 2\pi/3\}$. -/
theorem one_add_eight_trigTriple_pos {x y : ℝ} (hxy : 0 ≤ x * y)
    (hx : |x| < 2 * Real.pi / 3) (hy : |y| < 2 * Real.pi / 3) :
    0 < 1 + 8 * trigTriple x y := by
  suffices h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u < 2 * Real.pi / 3 → v < 2 * Real.pi / 3 →
      0 < 1 + 8 * trigTriple u v by
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · have hy0 : y ≤ 0 := nonpos_of_mul_nonneg_right hxy hxneg
      have heven : trigTriple (-x) (-y) = trigTriple x y := by
        simp only [trigTriple_def, Real.cos_neg]
        have : -x - -y = -(x - y) := by ring
        rw [this, Real.cos_neg]
      rw [← heven]
      exact h (-x) (-y) (neg_nonneg.mpr hxneg.le) (neg_nonneg.mpr hy0)
        (by simpa [abs_of_neg hxneg] using hx) (by simpa [abs_of_nonpos hy0] using hy)
    · rcases le_total 0 y with hy0 | hy0
      · exact h 0 y le_rfl hy0 (by linarith [Real.pi_pos])
          (by simpa [abs_of_nonneg hy0] using hy)
      · have heven : trigTriple 0 (-y) = trigTriple 0 y := by
          simp [trigTriple_def, Real.cos_neg]
        rw [← heven]
        exact h 0 (-y) le_rfl (neg_nonneg.mpr hy0) (by linarith [Real.pi_pos])
          (by simpa [abs_of_nonpos hy0] using hy)
    · have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right hxy hxpos
      exact h x y hxpos.le hy0 (by simpa [abs_of_pos hxpos] using hx)
        (by simpa [abs_of_nonneg hy0] using hy)
  intro u v hu0 hv0 hu hv
  have hnn := one_add_eight_trigTriple_nonneg u v
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  have hsq :
      ‖(1 : ℂ) + Complex.exp (-(2 * Complex.I * (u : ℂ))) +
        Complex.exp (-(2 * Complex.I * (v : ℂ)))‖ ^ 2 = 0 := by
    rw [← one_add_eight_trigTriple_eq_norm_sq, ← heq]
  have hzero :
      (1 : ℂ) + Complex.exp (-(2 * Complex.I * (u : ℂ))) +
        Complex.exp (-(2 * Complex.I * (v : ℂ))) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hexp_re : ∀ t : ℝ, (Complex.exp (-(2 * Complex.I * (t : ℂ)))).re = Real.cos (2 * t) := by
    intro t
    have : -(2 * Complex.I * (t : ℂ)) = (((-(2 * t) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hexp_im : ∀ t : ℝ, (Complex.exp (-(2 * Complex.I * (t : ℂ)))).im = -Real.sin (2 * t) := by
    intro t
    have : -(2 * Complex.I * (t : ℂ)) = (((-(2 * t) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hre0 : 1 + Real.cos (2 * u) + Real.cos (2 * v) = 0 := by
    have h := congrArg Complex.re hzero
    simpa [Complex.add_re, hexp_re] using h
  have him0 : Real.sin (2 * u) + Real.sin (2 * v) = 0 := by
    have h := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.one_im, hexp_im, Complex.zero_im, zero_add] at h
    linarith
  have hsin_eq : Real.sin (2 * u) = -Real.sin (2 * v) := by linarith
  have hcos_sq : Real.cos (2 * u) ^ 2 = Real.cos (2 * v) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (2 * u)
    have h2 := Real.cos_sq_add_sin_sq (2 * v)
    rw [hsin_eq, neg_sq] at h1
    linarith
  have hcos_eq : Real.cos (2 * u) = Real.cos (2 * v) := by
    nlinarith [hcos_sq, hre0]
  have hcos_u : Real.cos (2 * u) = -(1 / 2 : ℝ) := by linarith
  have hcos_v : Real.cos (2 * v) = -(1 / 2 : ℝ) := by linarith
  have h2u : 2 * u = 2 * Real.pi / 3 :=
    eq_two_pi_div_three_of_cos_eq_neg_half (by linarith) (by linarith) hcos_u
  have h2v : 2 * v = 2 * Real.pi / 3 :=
    eq_two_pi_div_three_of_cos_eq_neg_half (by linarith) (by linarith) hcos_v
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [h2u, h2v] at him0
  linarith

/-- Uniform positive lower bound for $1 + 8 f(x, y)$ on any compact same-sign sub-square
$\{xy \ge 0,\ |x| \le \alpha,\ |y| \le \alpha\}$ with $\alpha < 2\pi / 3$. -/
theorem exists_pos_le_one_add_eight_trigTriple {α : ℝ} (hα : α < 2 * Real.pi / 3) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℝ, 0 ≤ x * y → |x| ≤ α → |y| ≤ α → c ≤ 1 + 8 * trigTriple x y := by
  set M : ℝ := max α 0
  have hM0 : 0 ≤ M := le_max_right α 0
  have hMlt : M < 2 * Real.pi / 3 := max_lt hα (by linarith [Real.pi_pos])
  let K : Set (ℝ × ℝ) := (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) ∩ {p : ℝ × ℝ | 0 ≤ p.1 * p.2}
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.mul continuous_snd))
  have hK_nonempty : K.Nonempty :=
    ⟨(0, 0), ⟨⟨⟨neg_nonpos.mpr hM0, hM0⟩, ⟨neg_nonpos.mpr hM0, hM0⟩⟩, by simp⟩⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ 1 + 8 * trigTriple p.1 p.2
  have hg_cont : Continuous g := by
    unfold g trigTriple
    fun_prop
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_compact.exists_isMinOn hK_nonempty hg_cont.continuousOn
  have hp₀_pos : 0 < g p₀ := by
    have hx : |p₀.1| < 2 * Real.pi / 3 := lt_of_le_of_lt (abs_le.mpr hp₀K.1.1) hMlt
    have hy : |p₀.2| < 2 * Real.pi / 3 := lt_of_le_of_lt (abs_le.mpr hp₀K.1.2) hMlt
    exact one_add_eight_trigTriple_pos hp₀K.2 hx hy
  refine ⟨g p₀, hp₀_pos, fun x y hxy hx hy ↦ ?_⟩
  have hxM : |x| ≤ M := hx.trans (le_max_left α 0)
  have hyM : |y| ≤ M := hy.trans (le_max_left α 0)
  have hmem : (x, y) ∈ K := ⟨⟨abs_le.mp hxM, abs_le.mp hyM⟩, hxy⟩
  exact hp₀min hmem

/-- Sharp sequence version of Lemma 2.6 (`\label{lem 2.1}`, `main.tex:339`): for sequences with
$x_n y_n \ge 0$, $|x_n|, |y_n| < 2\pi/3$, and eventual uniform bound $\le \alpha < 2\pi/3$,
$\inf_n (1 + 8 f(x_n, y_n)) > 0$. -/
theorem sInf_one_add_eight_trigTriple_pos_sharp {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 ≤ x n * y n)
    (hx : ∀ n, |x n| < 2 * Real.pi / 3)
    (hy : ∀ n, |y n| < 2 * Real.pi / 3)
    (hlim : ∃ α < 2 * Real.pi / 3, ∃ N : ℕ, ∀ n ≥ N, |x n| ≤ α ∧ |y n| ≤ α) :
    0 < sInf (Set.range fun n ↦ 1 + 8 * trigTriple (x n) (y n)) := by
  obtain ⟨α, hα, N, hN⟩ := hlim
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_pos_le_one_add_eight_trigTriple hα
  let S : Finset ℝ :=
    insert c₁ ((Finset.range N).image fun n ↦ 1 + 8 * trigTriple (x n) (y n))
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  set c : ℝ := S.min' hS_ne
  have hc_pos : 0 < c := by
    rw [Finset.lt_min'_iff]
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hr
    rcases hr with rfl | ⟨n, _, rfl⟩
    · exact hc₁_pos
    · exact one_add_eight_trigTriple_pos (hxy n) (hx n) (hy n)
  have hc_le : ∀ n : ℕ, c ≤ 1 + 8 * trigTriple (x n) (y n) := by
    intro n
    by_cases hn : n < N
    · exact Finset.min'_le S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · push Not at hn
      have h1 : c ≤ c₁ := Finset.min'_le S c₁ (Finset.mem_insert_self _ _)
      exact h1.trans (hc₁ (x n) (y n) (hxy n) (hN n hn).1 (hN n hn).2)
  have hinf : c ≤ sInf (Set.range fun n ↦ 1 + 8 * trigTriple (x n) (y n)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact hc_le n
  exact lt_of_lt_of_le hc_pos hinf

/-- Literal Lemma 2.6 (`\label{lem 2.1}`, `main.tex:339`): if $x_n y_n > 0$ and
$|x_n|, |y_n| < 2/3$ for all $n$, then $\inf_n (1 + 8 f(x_n, y_n)) > 0$. -/
theorem sInf_one_add_eight_trigTriple_pos {x y : ℕ → ℝ}
    (hxy : ∀ n, 0 < x n * y n)
    (hx : ∀ n, |x n| < 2 / 3)
    (hy : ∀ n, |y n| < 2 / 3) :
    0 < sInf (Set.range fun n ↦ 1 + 8 * trigTriple (x n) (y n)) := by
  have h23 : (2 / 3 : ℝ) < 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  exact sInf_one_add_eight_trigTriple_pos_sharp
    (fun n ↦ (hxy n).le)
    (fun n ↦ (hx n).trans h23)
    (fun n ↦ (hy n).trans h23)
    ⟨2 / 3, h23, 0, fun n _ ↦ ⟨(hx n).le, (hy n).le⟩⟩

/-! ### 3. Dual-Tower Bounds and Proposition 2.7 -/

/-- Auxiliary upper-bound function
$h(k, m) = \left(\prod_{i=k}^{m-1} (\#\mathcal{D}_i)^{-1}\right)
\left(\prod_{j=0}^{k-1} (\#\mathcal{D}_j)^{-1} + 1\right)$
from Proposition 2.7 (`\label{pro 2.4}`, `main.tex:402`, 0-indexed). -/
def hBound (D : ℕ → Finset ℤ) (k m : ℕ) : ℝ :=
  (∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹) *
    ((∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹) + 1)

lemma hBound_def (D : ℕ → Finset ℤ) (k m : ℕ) :
    hBound D k m =
      (∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹) *
        ((∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹) + 1) := by rfl

/-- Positivity of `hBound D k m` whenever every digit set is nonempty. -/
lemma hBound_pos {D : ℕ → Finset ℤ} (hD : ∀ i, (D i).Nonempty) (k m : ℕ) :
    0 < hBound D k m := by
  rw [hBound_def]
  have h1 : 0 < ∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹ :=
    Finset.prod_pos fun i _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (hD i).card_pos)
  have h2 : 0 ≤ ∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  exact mul_pos h1 (by linarith)

private lemma abs_mem_paperDual_div_p_le_half {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (k : ℕ) {l : ℤ}
    (hl : l ∈ paperDual p D σ k) :
    |(l : ℝ)| / (p k : ℝ) ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p k : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p k by linarith [hT.one_lt_p k])
  have hp_pos_int : (0 : ℤ) < p k := by linarith [hT.one_lt_p k]
  rw [div_le_iff₀ hp_pos]
  rcases hT.step k with h1 | h2 | h3
  · have hgt : 3 < (D k).card := h1.card_eq.1
    rw [paperDual_of_card_gt_three hgt, Finset.mem_image] at hl
    rcases hl with ⟨a, ha, rfl⟩
    have hcard_pos : (0 : ℝ) < ((D k).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdvd : ((D k).card : ℤ) ∣ p k := h1.card_eq.2.1
    have hdiv_cast : ((p k / ((D k).card : ℤ) : ℤ) : ℝ) = (p k : ℝ) / ((D k).card : ℝ) := by
      rcases hdvd with ⟨q, hq⟩
      have hne : ((D k).card : ℤ) ≠ 0 := by omega
      rw [hq, Int.mul_ediv_cancel_left q hne]
      push_cast
      field_simp [hcard_pos.ne']
    rw [Int.cast_mul, abs_mul, hdiv_cast, abs_of_pos (div_pos hp_pos hcard_pos)]
    have ha_le := abs_le_half_of_mem_centeredDigits ha
    calc |(a : ℝ)| * ((p k : ℝ) / ((D k).card : ℝ))
        ≤ (((D k).card : ℝ) / 2) * ((p k : ℝ) / ((D k).card : ℝ)) :=
          mul_le_mul_of_nonneg_right ha_le (div_pos hp_pos hcard_pos).le
      _ = 1 / 2 * (p k : ℝ) := by field_simp [hcard_pos.ne']
  · have hc3 : (D k).card = 3 := h2.card_eq.1
    rw [paperDual_of_card_three hc3] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    have hdvd : (3 : ℤ) ∣ p k := h2.card_eq.2
    have hdiv_cast : ((p k / (3 : ℤ) : ℤ) : ℝ) = (p k : ℝ) / 3 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left q (by norm_num)]
      push_cast; ring
    rcases hl with rfl | rfl | rfl
    · simp; linarith
    · rw [hdiv_cast, abs_of_pos (by linarith)]; linarith
    · rw [Int.cast_neg, abs_neg, hdiv_cast, abs_of_pos (by linarith)]; linarith
  · have hc2 : (D k).card = 2 := h3.card_eq.1
    rw [paperDual_of_card_two hc2] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · simp; linarith
    · have hσ_abs : |(σ k : ℝ)| = 1 := by
        rcases hσ k with h | h <;> simp [h]
      rw [Int.cast_mul, abs_mul, hσ_abs, one_mul]
      set q : ℤ := (2 : ℤ) ^ (1 + twoPowVal (D k))
      have hq2 : (2 : ℤ) ≤ q := by
        have h1 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (1 + twoPowVal (D k)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_right 1 _)
        simpa [q] using h1
      have hnonneg : (0 : ℤ) ≤ p k / q := Int.ediv_nonneg hp_pos_int.le (by omega)
      have h2mul : 2 * (p k / q) ≤ p k := by
        have h1 : 2 * (p k / q) ≤ q * (p k / q) :=
          mul_le_mul_of_nonneg_right hq2 hnonneg
        have h2 : q * (p k / q) ≤ p k := by
          linarith [Int.mul_ediv_add_emod (p k) q, Int.emod_nonneg (p k) (show q ≠ 0 by omega)]
        exact h1.trans h2
      have hnonneg_r : (0 : ℝ) ≤ ((p k / q : ℤ) : ℝ) := by exact_mod_cast hnonneg
      have h2mul_r : 2 * ((p k / q : ℤ) : ℝ) ≤ (p k : ℝ) := by exact_mod_cast h2mul
      rw [abs_of_nonneg hnonneg_r]
      linarith

/-- Sharp geometric bound $|\lambda| / P_k \le 1 - (1/2)^k$ for all
$\lambda \in \Lambda_k^{\sigma,\alpha}$ under **(T1)–(T3)**. -/
theorem abs_div_scaleProd_le_one_sub_pow {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (k : ℕ) {lam : ℤ}
    (hlam : lam ∈ paperLambdaFinset p D σ k) :
    |(lam : ℝ)| / (scaleProd p k : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by
  induction k generalizing lam with
  | zero =>
    rw [paperLambdaFinset_def, towerSpectrumFinset_zero, Finset.mem_singleton] at hlam
    subst hlam
    simp
  | succ k ih =>
    rw [paperLambdaFinset_def, towerSpectrumFinset_succ, Finset.mem_biUnion] at hlam
    rcases hlam with ⟨lam', hlam', hl⟩
    rw [← paperLambdaFinset_def] at hlam'
    rcases Finset.mem_image.mp hl with ⟨l, hlL, rfl⟩
    have hPk_pos : (0 : ℝ) < (scaleProd p k : ℝ) := by
      exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) k
    have hpk_ge2 : (2 : ℝ) ≤ (p k : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ p k by linarith [hT.one_lt_p k])
    have hpk_pos : (0 : ℝ) < (p k : ℝ) := by linarith
    have hih : |(lam' : ℝ)| / (scaleProd p k : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := ih hlam'
    have hl_bd : |(l : ℝ)| / (p k : ℝ) ≤ 1 / 2 := abs_mem_paperDual_div_p_le_half hT hσ k hlL
    have hsplit :
        |((lam' + scaleProd p k * l : ℤ) : ℝ)| / (scaleProd p (k + 1) : ℝ) ≤
          (|(lam' : ℝ)| / (scaleProd p k : ℝ)) / (p k : ℝ) + |(l : ℝ)| / (p k : ℝ) := by
      rw [scaleProd_succ, Int.cast_mul, Int.cast_add, Int.cast_mul]
      have htri :
          |(lam' : ℝ) + (scaleProd p k : ℝ) * (l : ℝ)| ≤
            |(lam' : ℝ)| + (scaleProd p k : ℝ) * |(l : ℝ)| := by
        calc |(lam' : ℝ) + (scaleProd p k : ℝ) * (l : ℝ)|
            ≤ |(lam' : ℝ)| + |(scaleProd p k : ℝ) * (l : ℝ)| := abs_add_le _ _
          _ = |(lam' : ℝ)| + (scaleProd p k : ℝ) * |(l : ℝ)| := by
              rw [abs_mul, abs_of_pos hPk_pos]
      calc |(lam' : ℝ) + (scaleProd p k : ℝ) * (l : ℝ)| / ((scaleProd p k : ℝ) * (p k : ℝ))
          ≤ (|(lam' : ℝ)| + (scaleProd p k : ℝ) * |(l : ℝ)|) /
              ((scaleProd p k : ℝ) * (p k : ℝ)) :=
            div_le_div_of_nonneg_right htri (mul_pos hPk_pos hpk_pos).le
        _ = (|(lam' : ℝ)| / (scaleProd p k : ℝ)) / (p k : ℝ) + |(l : ℝ)| / (p k : ℝ) := by
            field_simp [hPk_pos.ne', hpk_pos.ne']
    have hfirst :
        (|(lam' : ℝ)| / (scaleProd p k : ℝ)) / (p k : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) / 2 := by
      have h1 : (|(lam' : ℝ)| / (scaleProd p k : ℝ)) / (p k : ℝ) ≤
          (1 - (1 / 2 : ℝ) ^ k) / (p k : ℝ) :=
        div_le_div_of_nonneg_right hih hpk_pos.le
      have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
        (div_nonneg (abs_nonneg _) hPk_pos.le).trans hih
      have h2 : (1 - (1 / 2 : ℝ) ^ k) / (p k : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) / 2 :=
        div_le_div_of_nonneg_left hnn (by norm_num) hpk_ge2
      exact h1.trans h2
    calc |((lam' + scaleProd p k * l : ℤ) : ℝ)| / (scaleProd p (k + 1) : ℝ)
        ≤ (1 - (1 / 2 : ℝ) ^ k) / 2 + 1 / 2 := hsplit.trans (add_le_add hfirst hl_bd)
      _ = 1 - (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Corollary: $|\lambda| / P_k \le 1$ for all $\lambda \in \Lambda_k^{\sigma,\alpha}$
(claim inside the proof of Proposition 2.7, `main.tex:404`). -/
theorem abs_div_scaleProd_le_one {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (k : ℕ) {lam : ℤ}
    (hlam : lam ∈ paperLambdaFinset p D σ k) :
    |(lam : ℝ)| / (scaleProd p k : ℝ) ≤ 1 := by
  have h := abs_div_scaleProd_le_one_sub_pow hT hσ k hlam
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma prod_Ico_inv_p_le {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (hT : SatisfiesT123 p D)
    (a b : ℕ) :
    ∏ i ∈ Finset.Ico a b, (p i : ℝ)⁻¹ ≤ ∏ i ∈ Finset.Ico a b, ((D i).card : ℝ)⁻¹ := by
  refine Finset.prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr ?_) fun i _ ↦ ?_
  · exact_mod_cast (show (0 : ℤ) ≤ p i by linarith [hT.one_lt_p i])
  · exact inv_anti₀ (Nat.cast_pos.mpr (hT.nonempty i).card_pos)
      (by exact_mod_cast hT.card_le_p i)

/-- Strict upper bound $|\xi + \lambda| / P_m < h(k, m)$ for $k \le m$, $|\xi| \le 1$, and
$\lambda \in \Lambda_k^{\sigma,\alpha}$. -/
theorem abs_add_div_scaleProd_lt_hBound {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {k m : ℕ} (hkm : k ≤ m)
    {ξ : ℝ} (hξ : |ξ| ≤ 1) {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ k) :
    |ξ + (lam : ℝ)| / (scaleProd p m : ℝ) < hBound D k m := by
  have hp_pos : ∀ j, (0 : ℝ) < (p j : ℝ) := fun j ↦ by
    exact_mod_cast (show (0 : ℤ) < p j by linarith [hT.one_lt_p j])
  have hPm_pos : (0 : ℝ) < (scaleProd p m : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) m
  have hPk_pos : (0 : ℝ) < (scaleProd p k : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) k
  have hscale_split :
      (scaleProd p m : ℝ) = (scaleProd p k : ℝ) * ∏ i ∈ Finset.Ico k m, (p i : ℝ) := by
    rw [scaleProd_def, scaleProd_def, Int.cast_prod, Int.cast_prod]
    rw [← Finset.prod_range_mul_prod_Ico _ hkm]
  have hprod_p_pos : 0 < ∏ i ∈ Finset.Ico k m, (p i : ℝ) :=
    Finset.prod_pos fun i _ ↦ hp_pos i
  have htri :
      |ξ + (lam : ℝ)| / (scaleProd p m : ℝ) ≤
        |ξ| / (scaleProd p m : ℝ) + |(lam : ℝ)| / (scaleProd p m : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le ξ (lam : ℝ)) hPm_pos.le
  have hterm1 :
      |ξ| / (scaleProd p m : ℝ) ≤
        (∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹) *
          (∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹) := by
    have hle1 : |ξ| / (scaleProd p m : ℝ) ≤ (scaleProd p m : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right hξ (inv_nonneg.mpr hPm_pos.le)
    have hinv : (scaleProd p m : ℝ)⁻¹ = ∏ i ∈ Finset.Ico 0 m, (p i : ℝ)⁻¹ := by
      rw [scaleProd_def, Int.cast_prod, Finset.prod_inv_distrib, Nat.Ico_zero_eq_range]
    have hle2 : ∏ i ∈ Finset.Ico 0 m, (p i : ℝ)⁻¹ ≤ ∏ i ∈ Finset.Ico 0 m, ((D i).card : ℝ)⁻¹ :=
      prod_Ico_inv_p_le hT 0 m
    have hsplitD :
        ∏ i ∈ Finset.Ico 0 m, ((D i).card : ℝ)⁻¹ =
          (∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹) *
            (∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹) := by
      rw [Nat.Ico_zero_eq_range, ← Finset.prod_range_mul_prod_Ico _ hkm, mul_comm]
    exact hle1.trans (by rw [hinv, ← hsplitD]; exact hle2)
  have hterm2 :
      |(lam : ℝ)| / (scaleProd p m : ℝ) < ∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹ := by
    have hlam_lt : |(lam : ℝ)| / (scaleProd p k : ℝ) < 1 := by
      have h := abs_div_scaleProd_le_one_sub_pow hT hσ k hlam
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    have heq :
        |(lam : ℝ)| / (scaleProd p m : ℝ) =
          (|(lam : ℝ)| / (scaleProd p k : ℝ)) * (∏ i ∈ Finset.Ico k m, (p i : ℝ)⁻¹) := by
      rw [hscale_split, Finset.prod_inv_distrib]
      field_simp [hPk_pos.ne', hprod_p_pos.ne']
    have hinv_pos : 0 < ∏ i ∈ Finset.Ico k m, (p i : ℝ)⁻¹ :=
      Finset.prod_pos fun i _ ↦ inv_pos.mpr (hp_pos i)
    rw [heq]
    calc (|(lam : ℝ)| / (scaleProd p k : ℝ)) * (∏ i ∈ Finset.Ico k m, (p i : ℝ)⁻¹)
        < 1 * (∏ i ∈ Finset.Ico k m, (p i : ℝ)⁻¹) :=
          mul_lt_mul_of_pos_right hlam_lt hinv_pos
      _ = ∏ i ∈ Finset.Ico k m, (p i : ℝ)⁻¹ := one_mul _
      _ ≤ ∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹ := prod_Ico_inv_p_le hT k m
  have hsum_lt := add_lt_add_of_le_of_lt hterm1 hterm2
  calc |ξ + (lam : ℝ)| / (scaleProd p m : ℝ)
      ≤ |ξ| / (scaleProd p m : ℝ) + |(lam : ℝ)| / (scaleProd p m : ℝ) := htri
    _ < (∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹) *
          (∏ j ∈ Finset.range k, ((D j).card : ℝ)⁻¹) +
        ∏ i ∈ Finset.Ico k m, ((D i).card : ℝ)⁻¹ := hsum_lt
    _ = hBound D k m := by rw [hBound_def]; ring

/-- Non-strict upper bound $|\xi + \lambda| / P_m \le h(k, m)$ for $k \le m$, $|\xi| \le 1$, and
$\lambda \in \Lambda_k^{\sigma,\alpha}$. -/
theorem abs_add_div_scaleProd_le_hBound {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {k m : ℕ} (hkm : k ≤ m)
    {ξ : ℝ} (hξ : |ξ| ≤ 1) {lam : ℤ} (hlam : lam ∈ paperLambdaFinset p D σ k) :
    |ξ + (lam : ℝ)| / (scaleProd p m : ℝ) ≤ hBound D k m :=
  (abs_add_div_scaleProd_lt_hBound hT hσ hkm hξ hlam).le

/-- Proposition 2.7(i) (`\label{pro 2.4}`, `main.tex:397`): under **(T1)** at step $m$,
$(N_m / P_{m+1}) |\xi + \lambda| \le \frac{1}{2} h(k, m)$. -/
theorem prop2_7_t1 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k m : ℕ} {ξ : ℝ} {lam : ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hkm : k ≤ m)
    (hξ : |ξ| ≤ 1) (hlam : lam ∈ paperLambdaFinset p D σ k)
    (ht1 : SatisfiesT1 (p m) (D m)) :
    ((D m).card : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| ≤
      (1 / 2 : ℝ) * hBound D k m := by
  have hPm_pos : (0 : ℝ) < (scaleProd p m : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) m
  have hpm_pos : (0 : ℝ) < (p m : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p m by linarith [hT.one_lt_p m])
  have ⟨hcard_gt, hdvd, hlt⟩ := ht1.card_eq
  have h2N_le : 2 * ((D m).card : ℤ) ≤ p m := by
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by nlinarith
    nlinarith
  have hfrac : ((D m).card : ℝ) / (p m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpm_pos]
    have h2r : 2 * ((D m).card : ℝ) ≤ (p m : ℝ) := by exact_mod_cast h2N_le
    linarith
  have hrew :
      ((D m).card : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| =
        (((D m).card : ℝ) / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) := by
    rw [scaleProd_succ, Int.cast_mul]
    field_simp [hPm_pos.ne', hpm_pos.ne']
  rw [hrew]
  exact mul_le_mul hfrac (abs_add_div_scaleProd_le_hBound hT hσ hkm hξ hlam)
    (div_nonneg (abs_nonneg _) hPm_pos.le) (by norm_num)

/-- Proposition 2.7(ii) (`\label{pro 2.4}`, `main.tex:398`): under **(T3)** at step $m$ with
$\mathcal{D}_m = \{0, d\}$, $(d / P_{m+1}) |\xi + \lambda| < h(k, m)$. -/
theorem prop2_7_t3 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k m : ℕ} {ξ : ℝ} {lam : ℤ}
    {d : ℕ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hkm : k ≤ m)
    (hξ : |ξ| ≤ 1) (hlam : lam ∈ paperLambdaFinset p D σ k)
    (ht3 : SatisfiesT3 (p m) (D m)) (hDm : D m = {0, (d : ℤ)}) :
    (d : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| < hBound D k m := by
  have hPm_pos : (0 : ℝ) < (scaleProd p m : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) m
  have hpm_pos : (0 : ℝ) < (p m : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p m by linarith [hT.one_lt_p m])
  rcases satisfiesT3_iff.mp ht3 with ⟨d₀, _, _, hd₀, hd₀p, _, _, _, hDm₀⟩
  have hd_eq : d = d₀ := by
    have hmem : (d₀ : ℤ) ∈ ({0, (d : ℤ)} : Finset ℤ) := by
      rw [← hDm, hDm₀]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | hEq
    · omega
    · exact_mod_cast hEq.symm
  subst hd_eq
  have hfrac : (d : ℝ) / (p m : ℝ) ≤ 1 := by
    rw [div_le_one hpm_pos]
    exact_mod_cast hd₀p.le
  have hrew :
      (d : ℝ) / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| =
        ((d : ℝ) / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) := by
    rw [scaleProd_succ, Int.cast_mul]
    field_simp [hPm_pos.ne', hpm_pos.ne']
  rw [hrew]
  calc ((d : ℝ) / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ))
      ≤ 1 * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) :=
        mul_le_mul_of_nonneg_right hfrac (div_nonneg (abs_nonneg _) hPm_pos.le)
    _ = |ξ + (lam : ℝ)| / (scaleProd p m : ℝ) := one_mul _
    _ < hBound D k m := abs_add_div_scaleProd_lt_hBound hT hσ hkm hξ hlam

/-- Proposition 2.7(iii) (`\label{pro 2.4}`, `main.tex:399`): under **(T2)** at step $m$ with
$\mathcal{D}_m = \{0, a, b\}$ ($0 < a < b$),
$(|a \pm b| / P_{m+1}) |\xi + \lambda| < \frac{4}{3} h(k, m)$. -/
theorem prop2_7_t2 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} {σ : ℕ → ℤ} {k m : ℕ} {ξ : ℝ} {lam a b : ℤ}
    (hT : SatisfiesT123 p D) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hkm : k ≤ m)
    (hξ : |ξ| ≤ 1) (hlam : lam ∈ paperLambdaFinset p D σ k)
    (ha : 0 < a) (hab : a < b) (hDm : D m = {0, a, b}) :
    |(a + b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| <
        (4 / 3 : ℝ) * hBound D k m ∧
      |(a - b : ℝ)| / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| <
        (4 / 3 : ℝ) * hBound D k m := by
  have hPm_pos : (0 : ℝ) < (scaleProd p m : ℝ) := by
    exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hT.one_lt_p j]) m
  have hpm_pos : (0 : ℝ) < (p m : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < p m by linarith [hT.one_lt_p m])
  obtain ⟨r, hr, hbd⟩ := hT.t2_bound
  have hbp : (b : ℝ) / (p m : ℝ) < 2 / 3 := (hbd m a b ha hab hDm).trans_lt hr
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have habr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hadd_le : |(a + b : ℝ)| / (p m : ℝ) ≤ 4 / 3 := by
    rw [abs_of_pos (by linarith)]
    have hlt : ((a : ℝ) + (b : ℝ)) / (p m : ℝ) < 2 * ((b : ℝ) / (p m : ℝ)) := by
      rw [show 2 * ((b : ℝ) / (p m : ℝ)) = (2 * (b : ℝ)) / (p m : ℝ) by ring]
      exact div_lt_div_of_pos_right (by linarith) hpm_pos
    linarith
  have hsub_le : |(a - b : ℝ)| / (p m : ℝ) ≤ 4 / 3 := by
    rw [abs_of_neg (by linarith)]
    have hlt : (-((a : ℝ) - (b : ℝ))) / (p m : ℝ) < (b : ℝ) / (p m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hpm_pos
    linarith
  have hbound_lt := abs_add_div_scaleProd_lt_hBound hT hσ hkm hξ hlam
  have hrew : ∀ c : ℝ,
      c / (scaleProd p (m + 1) : ℝ) * |ξ + (lam : ℝ)| =
        (c / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) := fun c ↦ by
    rw [scaleProd_succ, Int.cast_mul]
    field_simp [hPm_pos.ne', hpm_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [hrew]
    calc (|(a + b : ℝ)| / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ))
        ≤ (4 / 3 : ℝ) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) :=
          mul_le_mul_of_nonneg_right hadd_le (div_nonneg (abs_nonneg _) hPm_pos.le)
      _ < (4 / 3 : ℝ) * hBound D k m := mul_lt_mul_of_pos_left hbound_lt (by norm_num)
  · rw [hrew]
    calc (|(a - b : ℝ)| / (p m : ℝ)) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ))
        ≤ (4 / 3 : ℝ) * (|ξ + (lam : ℝ)| / (scaleProd p m : ℝ)) :=
          mul_le_mul_of_nonneg_right hsub_le (div_nonneg (abs_nonneg _) hPm_pos.le)
      _ < (4 / 3 : ℝ) * hBound D k m := mul_lt_mul_of_pos_left hbound_lt (by norm_num)

end Papers.arxiv_2404_18690
