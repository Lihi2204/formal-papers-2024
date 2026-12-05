module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CothPotential
public import Papers.arxiv_2407_20349.TypeBRationalCoords

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Type $B_n$ Rational Legendre Transform and Theorem 3.3

Formalization of the second half of Section 3 of Feigin--Kaminski--Strachan
(`arXiv:2407.20349v1`): Lemma 3.2, the Legendre-transformed prepotential
`bnRatLegendrePotential` (`\eqref{eqn: Bn rat LT}`), target regularity domain `bnRatTargetDomain`,
Theorem 3.3 (`isLegendreTransformModQuadOn_bnRat`), and WDVV invariance
`satisfiesWDVVOn_bnRatLegendrePotential_of_bnRat`.

## Main declarations

* `Papers.arxiv_2407_20349.bnRatPotential_secondPartial_gamma`,
  `Papers.arxiv_2407_20349.bnRatPotential_secondPartial_diag_ne`,
  `Papers.arxiv_2407_20349.bnRatPotential_secondPartial_offdiag`
* `Papers.arxiv_2407_20349.bnRatLegendrePotential`,
  `Papers.arxiv_2407_20349.bnRatLegendrePotential_def`,
  `Papers.arxiv_2407_20349.bnRatTargetDomain`,
  `Papers.arxiv_2407_20349.bnRatTargetDomain_def`,
  `Papers.arxiv_2407_20349.isOpen_bnRatTargetDomain`,
  `Papers.arxiv_2407_20349.bnRatTransform_mapsTo`,
  `Papers.arxiv_2407_20349.contDiffOn_bnRatLegendrePotential`
* `Papers.arxiv_2407_20349.isLegendreTransformModQuadOn_bnRat`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_bnRatLegendrePotential_of_bnRat`

## Source correspondence

Corresponds to `main.tex` Section 3,
Lemma 3.2, `\eqref{eqn: Bn rat LT}`, and Theorem 3.3 (lines 405–505).

## Formalization notes

In the proof of Lemma 3.2 (`main.tex`, lines 444–486), the paper
writes $\coth$ where $(e^{2u} - 1)/(e^{2u} + 1) = \tanh(u)$ is used. All algebraic identities for
$\tanh$ (`1 - \tanh^2 u = 4 e^{2u}/(e^{2u}+1)^2`, `\tanh u + \tanh v`, `\tanh u - \tanh v`,
and `\tanh^2 u - \tanh^2 v`) and the resulting formulas in Lemma 3.2 and Theorem 3.3
(`\eqref{eqn: Bn rat LT}`) hold as stated.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section TypeBRationalTransform

variable {n : ℕ}

/-! ### Branch-Cut and Exponential Identities on `bnRatDomain` -/

private lemma abs_arg_lt_pi_div_four_of_abs_im_lt {z : ℂ} (hre : 0 < z.re)
    (him : |z.im| < z.re) : |z.arg| < Real.pi / 4 := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hre)
  have hsq_re : 0 < (z ^ 2).re := by
    rw [sq, Complex.mul_re, ← sq, ← sq]; nlinarith [abs_lt.mp him]
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hlog : Complex.log (z ^ 2) = 2 * Complex.log z := by
    rw [← show Complex.exp (2 * Complex.log z) = z ^ 2 by
      rw [two_mul, Complex.exp_add, Complex.exp_log hz0, sq]]
    refine Complex.log_exp ?_ ?_ <;> · simp [Complex.log_im]; linarith
  have h2lt : |2 * z.arg| < Real.pi / 2 := by
    rw [show 2 * z.arg = (z ^ 2).arg by
      simpa [Complex.log_im] using (congrArg Complex.im hlog).symm]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsq_re)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2lt; linarith

private lemma log_eq_of_exp_eq_of_im_sub_arg_lt {z w : ℂ} (hz : z ≠ 0)
    (hexp : Complex.exp w = z) (hlo : -(2 * Real.pi) < w.im - z.arg)
    (hhi : w.im - z.arg < 2 * Real.pi) : Complex.log z = w := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp.trans (Complex.exp_log hz).symm)
  have him : w.im - z.arg = (m : ℝ) * (2 * Real.pi) := by
    have hm' := congrArg Complex.im hm
    rw [Complex.add_im, Complex.log_im,
      show (m : ℂ) * (2 * ↑Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I
        by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hm'
    linarith
  have hm0 : m = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < m)
    have : m < (1 : ℤ) := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
    omega
  rw [hm, hm0]; simp

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz; exact hz.false
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h0 ↦ ?_
  have h := Complex.sin_arg z; rw [← h0, Real.sin_zero] at h
  exact (div_pos hz (norm_pos_iff.mpr hz0)).ne h

private lemma bnRatDomain_add_abs_arg {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (i j : Fin n) : |(x i + x j).arg| < Real.pi / 4 := by
  refine abs_arg_lt_pi_div_four_of_abs_im_lt (bnRatDomain_add_re_pos hx i j) ?_
  rw [bnRatDomain_def] at hx
  have hlt : ∀ u : Fin n, |(x u).im| < (x u).re := fun u ↦ by
    by_cases hu : u = γ
    · rw [hu]; exact hx.1.2
    · have h := (hx.2.1 u hu).2; rw [abs_of_pos h.1]; exact h.2.1
  rw [Complex.add_im, Complex.add_re]
  exact (abs_add_le _ _).trans_lt (add_lt_add (hlt i) (hlt j))

private lemma bnRatDomain_coord_arg_pos {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    {i : Fin n} (hi : i ≠ γ) : 0 < (x i).arg ∧ (x i).arg < Real.pi / 4 :=
  ⟨arg_pos_of_im_pos ((bnRatDomain_def γ x).mp hx |>.2.1 i hi).2.1,
    (abs_lt.mp (bnRatDomain_abs_arg_lt_pi_div_four hx i)).2⟩

private lemma bnRat_exp_two_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) =
      (x γ + x i) / (x γ - x i) := by
  rw [show 2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) =
      Complex.log ((x γ + x i) / (x γ - x i)) by
    simp only [bnRatTransform_apply, hi, ↓reduceIte]; field_simp [hk, hK]]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (bnRatDomain_div_slit hx hi))

private lemma bnRat_two_u_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) =
      Complex.log (x γ + x i) - Complex.log (x γ - x i) := by
  rw [show 2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) =
      Complex.log ((x γ + x i) / (x γ - x i)) by
    simp only [bnRatTransform_apply, hi, ↓reduceIte]; field_simp [hk, hK],
    bnRatDomain_log_gamma_sub_div hx hi]

private lemma bnRat_one_sub_exp_two_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) =
      (-2 * x i) / (x γ - x i) := by
  have hsub := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  rw [bnRat_exp_two_eq hk hK hi hx]; field_simp [hsub]; ring

private lemma bnRat_one_add_exp_two_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 + Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) =
      (2 * x γ) / (x γ - x i) := by
  have hsub := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  rw [bnRat_exp_two_eq hk hK hi hx]; field_simp [hsub]; ring

private lemma bnRat_one_sub_exp_four_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.exp (4 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) =
      (-4 * x γ * x i) / (x γ - x i) ^ 2 := by
  have hsub := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  rw [show Complex.exp (4 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) =
      Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) ^ 2 by
    rw [← Complex.exp_nat_mul]; congr 1; ring, bnRat_exp_two_eq hk hK hi hx]
  field_simp [hsub]; ring

private lemma bnRat_one_sub_exp_two_add_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) (hj : j ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i + bnRatTransform k0 k γ x j))) =
      (-2 * x γ * (x i + x j)) / ((x γ - x i) * (x γ - x j)) := by
  have hsi := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have hsj := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hj))
  rw [show 2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i + bnRatTransform k0 k γ x j)) =
      2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) +
      2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x j) by ring,
    Complex.exp_add, bnRat_exp_two_eq hk hK hi hx, bnRat_exp_two_eq hk hK hj hx]
  field_simp [hsi, hsj]; ring

private lemma bnRat_one_sub_exp_two_sub_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) (hj : j ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i - bnRatTransform k0 k γ x j))) =
      (-2 * x γ * (x i - x j)) / ((x γ - x i) * (x γ + x j)) := by
  have hsi := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have hsj := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hj))
  have haj := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ j)
  rw [show 2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i - bnRatTransform k0 k γ x j)) =
      2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i) -
      2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x j) by ring,
    Complex.exp_sub, bnRat_exp_two_eq hk hK hi hx, bnRat_exp_two_eq hk hK hj hx]
  field_simp [hsi, hsj, haj]; ring

private lemma bnRat_one_sub_exp_two_im_neg {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    (1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i))).im < 0 ∧
      Complex.log (1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        bnRatTransform k0 k γ x i))) =
        Complex.log 2 + Complex.log (x i) - Real.pi * Complex.I - Complex.log (x γ - x i) := by
  have hxi0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx i)
  have hsub0 := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have harg_i := bnRatDomain_coord_arg_pos hx hi
  have harg_sub := bnRatDomain_arg_gamma_sub hx hi
  let w : ℂ := Complex.log 2 + Complex.log (x i) - Real.pi * Complex.I - Complex.log (x γ - x i)
  have hw_exp : Complex.exp w =
      1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) := by
    rw [bnRat_one_sub_exp_two_eq hk hK hi hx]; dsimp only [w]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log (by norm_num),
      Complex.exp_log hxi0, Complex.exp_pi_mul_I, Complex.exp_log hsub0]; ring
  have hw_im : -Real.pi < w.im ∧ w.im < -(Real.pi / 2) := by
    have him : w.im = (x i).arg - Real.pi - (x γ - x i).arg := by simp [w, Complex.log_im]
    rw [him]; constructor <;> linarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [← hw_exp, Complex.exp_im]
    refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -w.im)
      (by linarith [Real.pi_pos] : -w.im < Real.pi)
    rw [Real.sin_neg] at this; linarith
  · rw [← hw_exp]; exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma bnRat_one_sub_exp_four_im_neg {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ}
    (hx : x ∈ bnRatDomain γ) :
    (1 - Complex.exp (4 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i))).im < 0 := by
  rw [bnRat_one_sub_exp_four_eq hk hK hi hx]
  exact ((bnRatDomain_def γ x).mp hx).2.1 i hi |>.2.2.2.2.2.2.2.2

private lemma bnRat_one_sub_exp_two_add_im_neg {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) (hj : j ≠ γ) (hij : i ≠ j)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    (1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i + bnRatTransform k0 k γ x j)))).im < 0 := by
  rw [bnRat_one_sub_exp_two_add_eq hk hK hi hj hx]
  rcases lt_or_gt_of_ne hij with h1 | h2
  · exact ((bnRatDomain_def γ x).mp hx).2.2 i j h1 hi hj |>.2.1
  · simpa [add_comm, mul_comm] using ((bnRatDomain_def γ x).mp hx).2.2 j i h2 hj hi |>.2.1

private lemma bnRat_one_sub_exp_two_sub_slit {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) (hj : j ≠ γ) (hij : i ≠ j)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    1 - Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        (bnRatTransform k0 k γ x i - bnRatTransform k0 k γ x j))) ∈ Complex.slitPlane := by
  rw [bnRat_one_sub_exp_two_sub_eq hk hK hi hj hx]
  rcases lt_or_gt_of_ne hij with h1 | h2
  · exact Or.inr (((bnRatDomain_def γ x).mp hx).2.2 i j h1 hi hj |>.2.2.1).ne
  · exact Or.inr (((bnRatDomain_def γ x).mp hx).2.2 j i h2 hj hi |>.2.2.2).ne'

private lemma bnRat_log_one_add_exp_two {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    Complex.log (1 + Complex.exp (2 * ((bnRatParamSum k0 k / k γ) *
        bnRatTransform k0 k γ x i))) =
      Complex.log 2 + Complex.log (x γ) - Complex.log (x γ - x i) := by
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hsub0 := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have hargγ := abs_lt.mp (bnRatDomain_abs_arg_lt_pi_div_four hx γ)
  have harg_sub := bnRatDomain_arg_gamma_sub hx hi
  let w : ℂ := Complex.log 2 + Complex.log (x γ) - Complex.log (x γ - x i)
  have hw_exp : Complex.exp w =
      1 + Complex.exp (2 * ((bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i)) := by
    rw [bnRat_one_add_exp_two_eq hk hK hi hx]; dsimp only [w]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (by norm_num),
      Complex.exp_log hxγ0, Complex.exp_log hsub0]
  have hw_im : w.im = (x γ).arg - (x γ - x i).arg := by simp [w, Complex.log_im]
  rw [← hw_exp]; exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma bnRat_log_one_add_eq_sub {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    Complex.log (1 + Complex.exp (2 * u)) =
      Complex.log (1 - Complex.exp (4 * u)) - Complex.log (1 - Complex.exp (2 * u)) := by
  intro u
  obtain ⟨h2im, h2log⟩ := bnRat_one_sub_exp_two_im_neg hk hK hi hx
  have h4im := bnRat_one_sub_exp_four_im_neg hk hK hi hx
  have h2ne : 1 - Complex.exp (2 * u) ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_im] at h2im; exact h2im.false
  have h4ne : 1 - Complex.exp (4 * u) ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_im] at h4im; exact h4im.false
  have h4a1 : -Real.pi < (1 - Complex.exp (4 * u)).arg := Complex.neg_pi_lt_arg _
  have h4a2 : (1 - Complex.exp (4 * u)).arg < 0 := Complex.arg_neg_iff.mpr h4im
  have h2a1 : -Real.pi < (1 - Complex.exp (2 * u)).arg := Complex.neg_pi_lt_arg _
  have h2a2 : (1 - Complex.exp (2 * u)).arg < -(Real.pi / 2) := by
    have him := congrArg Complex.im h2log
    have := bnRatDomain_coord_arg_pos hx hi; have := bnRatDomain_arg_gamma_sub hx hi
    simp only [Complex.log_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
    rw [show (2 : ℂ).arg = 0 by simp] at him; linarith
  rw [← show Complex.exp (Complex.log (1 - Complex.exp (4 * u)) -
      Complex.log (1 - Complex.exp (2 * u))) = 1 + Complex.exp (2 * u) by
    rw [Complex.exp_sub, Complex.exp_log h4ne, Complex.exp_log h2ne,
      show 1 - Complex.exp (4 * u) = (1 - Complex.exp (2 * u)) * (1 + Complex.exp (2 * u)) by
        rw [show (4 * u) = 2 * u + 2 * u by ring, Complex.exp_add]; ring,
      mul_div_cancel_left₀ _ h2ne]]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith [Real.pi_pos])
    (by simp [Complex.log_im]; linarith)

private lemma bnRat_log_coord_ne {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    Complex.log (x i) = Complex.log (x γ) + Complex.log (1 - Complex.exp (2 * u)) -
      Complex.log (1 + Complex.exp (2 * u)) + Real.pi * Complex.I := by
  intro u
  rw [(bnRat_one_sub_exp_two_im_neg hk hK hi hx).2, bnRat_log_one_add_exp_two hk hK hi hx]; ring

private lemma bnRat_log_one_sub_tanh_sq {k0 : ℂ} {k : Fin n → ℂ} {γ i : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let u := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    Complex.log (1 - Complex.tanh u ^ 2) =
      2 * u + Complex.log 4 - 2 * Complex.log (1 + Complex.exp (2 * u)) := by
  intro u
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have htanh : Complex.tanh u = x i / x γ := by
    rw [bnRat_coord_inv hk hK hi hx, mul_comm (x γ), mul_div_cancel_right₀ _ hxγ0]
  have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log 2 := by
    rw [← show Complex.exp (2 * Complex.log 2) = (4 : ℂ) by
      rw [two_mul, Complex.exp_add, Complex.exp_log (by norm_num)]; norm_num]
    exact Complex.log_exp (by simp [Complex.log_im]; linarith [Real.pi_pos])
      (by simp [Complex.log_im]; linarith [Real.pi_pos])
  rw [htanh, bnRat_log_one_add_exp_two hk hK hi hx, bnRat_two_u_eq hk hK hi hx, hlog4]
  linear_combination bnRatDomain_log_sq_sub_sq hx hi - bnRatDomain_log_one_sub_sq_div_eq hx hi

private lemma log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + Real.pi * Complex.I := by
  have hne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz; exact hz.false
  have := Complex.neg_pi_lt_arg z; have := Complex.arg_neg_iff.mpr hz
  rw [← show Complex.exp (Complex.log z + Real.pi * Complex.I) = -z by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log hne]; ring]
  exact Complex.log_exp (by simp [Complex.log_im]; linarith [Real.pi_pos])
    (by simp [Complex.log_im]; linarith)

private lemma bnRat_log_add_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hi : i ≠ γ) (hj : j ≠ γ) (hij : i ≠ j)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let ui := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    let uj := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x j
    Complex.log (x i + x j) = Complex.log (x γ) + Complex.log 2 + Real.pi * Complex.I +
      Complex.log (1 - Complex.exp (2 * (ui + uj))) -
      Complex.log (1 + Complex.exp (2 * ui)) - Complex.log (1 + Complex.exp (2 * uj)) := by
  intro ui uj
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hadd0 := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx i j)
  have hsi0 := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have hsj0 := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hj))
  let z1 : ℂ := 1 - Complex.exp (2 * (ui + uj))
  let z2 : ℂ := (2 * x γ * (x i + x j)) / ((x γ - x i) * (x γ - x j))
  have hz1_neg : z1.im < 0 := by
    simpa only [z1, ui, uj, ← mul_add] using bnRat_one_sub_exp_two_add_im_neg hk hK hi hj hij hx
  have hz1_eq : -z1 = z2 := by
    dsimp only [z1, z2, ui, uj]; rw [← mul_add, bnRat_one_sub_exp_two_add_eq hk hK hi hj hx]; ring
  have hz2_log : Complex.log z2 = Complex.log z1 + Real.pi * Complex.I := by
    rw [← hz1_eq]; exact log_neg_of_im_neg hz1_neg
  have := abs_lt.mp (bnRatDomain_abs_arg_lt_pi_div_four hx γ)
  have := abs_lt.mp (bnRatDomain_add_abs_arg hx i j)
  have := bnRatDomain_arg_gamma_sub hx hi; have := bnRatDomain_arg_gamma_sub hx hj
  let w : ℂ := Complex.log 2 + Complex.log (x γ) + Complex.log (x i + x j) -
    Complex.log (x γ - x i) - Complex.log (x γ - x j)
  have hz2_split : Complex.log z2 = w := by
    rw [← show Complex.exp w = z2 by
      dsimp only [w, z2]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
        Complex.exp_log (by norm_num), Complex.exp_log hxγ0, Complex.exp_log hadd0,
        Complex.exp_log hsi0, Complex.exp_log hsj0]; field_simp [hsi0, hsj0]]
    exact Complex.log_exp (by simp [w, Complex.log_im]; linarith [Real.pi_pos])
      (by simp [w, Complex.log_im]; linarith)
  dsimp only [z1, ui, uj] at hz2_log ⊢
  linear_combination -hz2_split + hz2_log + bnRat_log_one_add_exp_two hk hK hi hx +
    bnRat_log_one_add_exp_two hk hK hj hx

private lemma bnRat_log_sub_lt_eq {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let ui := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    let uj := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x j
    Complex.log (x i - x j) = Complex.log (x γ) + Complex.log 2 + Real.pi * Complex.I + 2 * uj +
      Complex.log (1 - Complex.exp (2 * (ui - uj))) -
      Complex.log (1 + Complex.exp (2 * ui)) - Complex.log (1 + Complex.exp (2 * uj)) := by
  intro ui uj
  have hxγ0 := Complex.slitPlane_ne_zero (bnRatDomain_slit hx γ)
  have hsub0 := Complex.slitPlane_ne_zero (bnRatDomain_sub_slit hx hij.ne)
  have hsi0 := Complex.slitPlane_ne_zero (Or.inl (bnRatDomain_gamma_sub_re_pos hx hi))
  have haj0 := Complex.slitPlane_ne_zero (bnRatDomain_add_slit hx γ j)
  let z1 : ℂ := 1 - Complex.exp (2 * (ui - uj))
  let z2 : ℂ := (2 * x γ * (x i - x j)) / ((x γ - x i) * (x γ + x j))
  have hz1_neg : z1.im < 0 := by
    dsimp only [z1, ui, uj]; rw [← mul_sub, bnRat_one_sub_exp_two_sub_eq hk hK hi hj hx]
    exact ((bnRatDomain_def γ x).mp hx).2.2 i j hij hi hj |>.2.2.1
  have hz1_eq : -z1 = z2 := by
    dsimp only [z1, z2, ui, uj]; rw [← mul_sub, bnRat_one_sub_exp_two_sub_eq hk hK hi hj hx]; ring
  have hz2_pos : 0 < z2.im := by
    have h := hz1_neg; rw [show z1 = -z2 by rw [← hz1_eq]; ring, Complex.neg_im] at h; linarith
  have hz2_ne : z2 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz2_pos; exact hz2_pos.false
  have hz2_log : Complex.log z2 = Complex.log z1 + Real.pi * Complex.I := by
    rw [← hz1_eq]; exact log_neg_of_im_neg hz1_neg
  have him_sub := (((bnRatDomain_def γ x).mp hx).2.2 i j hij hi hj).1
  have := arg_pos_of_im_pos him_sub
  have := Complex.arg_lt_pi_iff.mpr (Or.inr him_sub.ne')
  have := arg_pos_of_im_pos hz2_pos; have := Complex.arg_lt_pi_iff.mpr (Or.inr hz2_pos.ne')
  have := abs_lt.mp (bnRatDomain_abs_arg_lt_pi_div_four hx γ)
  have := abs_lt.mp (bnRatDomain_add_abs_arg hx γ j); have := bnRatDomain_arg_gamma_sub hx hi
  let w : ℂ := Complex.log 2 + Complex.log (x γ) + Complex.log (x i - x j) -
    Complex.log (x γ - x i) - Complex.log (x γ + x j)
  have hw_exp : Complex.exp w = z2 := by
    dsimp only [w, z2]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
      Complex.exp_log (by norm_num), Complex.exp_log hxγ0, Complex.exp_log hsub0,
      Complex.exp_log hsi0, Complex.exp_log haj0]; field_simp [hsi0, haj0]
  have hw_im : w.im = (x γ).arg + (x i - x j).arg - (x γ - x i).arg - (x γ + x j).arg := by
    simp [w, Complex.log_im]
  have hz2_split := log_eq_of_exp_eq_of_im_sub_arg_lt hz2_ne hw_exp (by linarith) (by linarith)
  dsimp only [z1, ui, uj] at hz2_log ⊢
  linear_combination -hz2_split + hz2_log + bnRat_log_one_add_exp_two hk hK hi hx +
    bnRat_log_one_add_exp_two hk hK hj hx - bnRat_two_u_eq hk hK hj hx

private lemma bnRat_log_flip {k0 : ℂ} {k : Fin n → ℂ} {γ i j : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (hij : i < j) (hi : i ≠ γ) (hj : j ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let ui := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x i
    let uj := (bnRatParamSum k0 k / k γ) * bnRatTransform k0 k γ x j
    Complex.log (1 - Complex.exp (2 * (ui - uj))) =
      Complex.log (1 - Complex.exp (2 * (uj - ui))) + 2 * (ui - uj) - Real.pi * Complex.I := by
  intro ui uj
  let v : ℂ := 1 - Complex.exp (2 * (ui - uj)); let w : ℂ := 1 - Complex.exp (2 * (uj - ui))
  have hv_neg : v.im < 0 := by
    simpa only [v, ui, uj, ← mul_sub, bnRat_one_sub_exp_two_sub_eq hk hK hi hj hx] using
      ((bnRatDomain_def γ x).mp hx).2.2 i j hij hi hj |>.2.2.1
  have hw_pos : 0 < w.im := by
    simpa only [w, ui, uj, ← mul_sub, bnRat_one_sub_exp_two_sub_eq hk hK hj hi hx] using
      ((bnRatDomain_def γ x).mp hx).2.2 i j hij hi hj |>.2.2.2
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hv_neg; exact hv_neg.false
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hw_pos; exact hw_pos.false
  have := Complex.neg_pi_lt_arg v; have := Complex.arg_neg_iff.mpr hv_neg
  have := arg_pos_of_im_pos hw_pos; have := Complex.arg_lt_pi_iff.mpr (Or.inr hw_pos.ne')
  have := abs_lt.mp (bnRatDomain_add_abs_arg hx γ i)
  have := abs_lt.mp (bnRatDomain_add_abs_arg hx γ j)
  have := bnRatDomain_arg_gamma_sub hx hi; have := bnRatDomain_arg_gamma_sub hx hj
  have hui_im : (2 * ui).im = (x γ + x i).arg - (x γ - x i).arg := by
    have h := congrArg Complex.im (bnRat_two_u_eq hk hK hi hx)
    rw [Complex.sub_im, Complex.log_im, Complex.log_im] at h; exact h
  have huj_im : (2 * uj).im = (x γ + x j).arg - (x γ - x j).arg := by
    have h := congrArg Complex.im (bnRat_two_u_eq hk hK hj hx)
    rw [Complex.sub_im, Complex.log_im, Complex.log_im] at h; exact h
  let z : ℂ := Complex.log w + 2 * (ui - uj) - Real.pi * Complex.I
  have hz_exp : Complex.exp z = v := by
    dsimp only [z]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_pi_mul_I]
    dsimp only [w, v]
    rw [sub_mul, one_mul, ← Complex.exp_add,
      show 2 * (uj - ui) + 2 * (ui - uj) = 0 by ring, Complex.exp_zero]; field_simp; ring
  have hz_im : z.im = w.arg + ((2 * ui).im - (2 * uj).im) - Real.pi := by
    dsimp only [z]; rw [Complex.sub_im, Complex.add_im, Complex.log_im, mul_sub, Complex.sub_im,
      show (Real.pi * Complex.I).im = Real.pi by simp]
  exact log_eq_of_exp_eq_of_im_sub_arg_lt hv_ne hz_exp (by linarith) (by linarith)

/-! ### Lemma 3.2: Second-Order Derivatives of $F$ in Contravariant Coordinates -/

private noncomputable def bnRatHessianShift (k0 : ℂ) (k : Fin n → ℂ) (γ α β : Fin n) : ℂ :=
  if α = γ ∧ β = γ then
    -(6 * k γ * (k0 + k γ) +
      ∑ i : Fin n, if i = γ then 0 else
        k γ * k i * (6 + if i < γ then 2 * Real.pi * Complex.I else 0))
  else if α = γ then
    if β < γ then 2 * k β * k γ * Real.pi * Complex.I else 0
  else if β = γ then
    if α < γ then 2 * k α * k γ * Real.pi * Complex.I else 0
  else if α = β then
    -(6 * k α * (k0 + k α) +
      ∑ i : Fin n, if i = α then 0 else
        6 * k α * k i +
          if i = γ then (if α < γ then 2 * k α * k γ * Real.pi * Complex.I else 0) else 0) -
      4 * k α * (k0 + k α) * Real.pi * Complex.I +
      2 * k α * (bnRatParamSum k0 k - k0 - 2 * k γ) * Complex.log 4 -
      2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else
        k i * (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
          if α < i then -Real.pi * Complex.I else 0)
  else 0

private lemma bnRatHessianShift_symm (k0 : ℂ) (k : Fin n → ℂ) (γ α β : Fin n) :
    bnRatHessianShift k0 k γ α β = bnRatHessianShift k0 k γ β α := by
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · subst hα hβ; rfl
  · simp [bnRatHessianShift, hα, hβ]
  · simp [bnRatHessianShift, hα, hβ]
  · by_cases hαβ : α = β
    · subst hαβ; rfl
    · simp [bnRatHessianShift, hα, hβ, hαβ, Ne.symm hαβ]

private lemma bnRatMetric_mulVec_bnRatTransform {k0 : ℂ} {k : Fin n → ℂ}
    (hK : bnRatParamSum k0 k ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (α : Fin n) :
    (bnRatMetric k0 k *ᵥ bnRatTransform k0 k γ x) α =
      secondPartial α γ (bnRatPotential k0 k) x + bnRatHessianShift k0 k γ α γ := by
  have hmul : (bnRatMetric k0 k *ᵥ bnRatTransform k0 k γ x) α =
      4 * k α * bnRatParamSum k0 k * bnRatTransform k0 k γ x α := by
    simp only [Matrix.mulVec, dotProduct, bnRatMetric_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul]; by_cases hα : α = γ
  · subst hα
    rw [bnRatTransform_apply, bnRatPotential_secondPartial_diag k0 k hx α, bnRatHessianShift]
    simp only [↓reduceIte, and_self]
    have hsplit : ∀ i : Fin n, (if i = α then (0 : ℂ) else
        k α * k i * (2 * Complex.log (x i + x α) +
          2 * Complex.log (if α < i then x α - x i else x i - x α) + 6)) =
        (if i = α then 0 else 2 * k α * k i * Complex.log (x α ^ 2 - x i ^ 2)) +
        (if i = α then 0 else
          k α * k i * (6 + if i < α then 2 * Real.pi * Complex.I else 0)) := fun i ↦ by
      by_cases hi : i = α
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        rw [add_comm (x i) (x α), bnRatDomain_log_sq_sub_sq hx hi]
        rcases lt_or_gt_of_ne hi with h1 | h2
        · simp only [h1.not_gt, h1, ↓reduceIte]
          rw [bnRatDomain_log_sub_gamma_eq hx hi]; ring
        · simp only [h2, h2.not_gt, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    have h4 : 4 * k α * bnRatParamSum k0 k *
        (((k0 + k α) / bnRatParamSum k0 k) * Complex.log (x α) +
        ∑ i : Fin n, if i = α then 0 else
          (k i / (2 * bnRatParamSum k0 k)) * Complex.log (x α ^ 2 - x i ^ 2)) =
        4 * k α * (k0 + k α) * Complex.log (x α) +
          ∑ i : Fin n, if i = α then 0 else
            2 * k α * k i * Complex.log (x α ^ 2 - x i ^ 2) := by
      rw [mul_add, Finset.mul_sum]; congr 1
      · field_simp [hK]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = α
        · simp [hi]
        · simp only [hi, ↓reduceIte]; field_simp [hK]; ring
    rw [h4]; ring
  · rw [bnRatTransform_apply, bnRatPotential_secondPartial_ne k0 k hx hα, bnRatHessianShift]
    simp only [hα, ↓reduceIte, false_and]
    have hterm : 4 * k α * bnRatParamSum k0 k *
        ((k γ / (2 * bnRatParamSum k0 k)) * Complex.log ((x γ + x α) / (x γ - x α))) =
        2 * k α * k γ * (Complex.log (x γ + x α) - Complex.log (x γ - x α)) := by
      rw [bnRatDomain_log_gamma_sub_div hx hα]; field_simp [hK]; ring
    rw [hterm]
    rcases lt_or_gt_of_ne hα with h1 | h2
    · simp only [h1, ↓reduceIte, add_comm (x α) (x γ)]
      rw [bnRatDomain_log_sub_gamma_eq hx hα]; ring
    · simp only [h2.not_gt, ↓reduceIte]; ring

private lemma bnRatPotential_secondPartial_gamma_exact {k0 : ℂ} {k : Fin n → ℂ}
    (hK : bnRatParamSum k0 k ≠ 0) {γ : Fin n} {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (β : Fin n) :
    secondPartial γ β (bnRatPotential k0 k) x + bnRatHessianShift k0 k γ γ β =
      4 * k β * bnRatParamSum k0 k * bnRatTransform k0 k γ x β := by
  have hcomm : secondPartial γ β (bnRatPotential k0 k) x =
      secondPartial β γ (bnRatPotential k0 k) x :=
    secondPartial_comm ((contDiffOn_bnRatPotential (k0 := k0) (k := k) (γ := γ)).contDiffAt
      ((isOpen_bnRatDomain γ).mem_nhds hx)) γ β
  rw [hcomm, bnRatHessianShift_symm, ← bnRatMetric_mulVec_bnRatTransform hK hx β]
  simp only [Matrix.mulVec, dotProduct, bnRatMetric_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Second partial derivative $\partial_\gamma \partial_\beta F(x)$ in contravariant coordinates
(`\label{thm: Bn rat Fab}`, $\alpha = \gamma$):
$\partial_\gamma \partial_\beta F(x) = 4 k_\beta K \hat{x}^\beta + C$. -/
theorem bnRatPotential_secondPartial_gamma {k0 : ℂ} {k : Fin n → ℂ}
    (hK : bnRatParamSum k0 k ≠ 0) {γ : Fin n} (β : Fin n) :
    ∃ C : ℂ, ∀ x ∈ bnRatDomain γ,
      secondPartial γ β (bnRatPotential k0 k) x =
        4 * k β * bnRatParamSum k0 k * bnRatTransform k0 k γ x β + C :=
  ⟨-bnRatHessianShift k0 k γ γ β, fun _ hx ↦ by
    linear_combination bnRatPotential_secondPartial_gamma_exact hK hx β⟩

private lemma bnRatPotential_secondPartial_diag_ne_exact {k0 : ℂ} {k : Fin n → ℂ}
    {γ α : Fin n} (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hα : α ≠ γ)
    {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let hx_hat := bnRatTransform k0 k γ x
    let K := bnRatParamSum k0 k
    secondPartial α α (bnRatPotential k0 k) x + bnRatHessianShift k0 k γ α α =
      4 * k α * K * hx_hat γ +
        4 * k α * K / k γ * (K - k0 - 2 * k α) * hx_hat α +
        4 * k α * (k0 + K) * Complex.log (1 - Complex.exp (2 * K * hx_hat α / k γ)) +
        4 * k α * (k α - K) * Complex.log (1 - Complex.exp (4 * K * hx_hat α / k γ)) +
        2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else
          k i * (Complex.log (1 - Complex.exp (2 * K * (hx_hat i - hx_hat α) / k γ)) +
            Complex.log (1 - Complex.exp (2 * K * (hx_hat i + hx_hat α) / k γ)) -
            2 * K / k γ * hx_hat i) := by
  intro hx_hat K
  set u : Fin n → ℂ := fun i ↦ (K / k γ) * hx_hat i
  set g : Fin n → ℂ := fun i ↦
    2 * u i + Complex.log 4 - 2 * Complex.log (1 + Complex.exp (2 * u i))
  have hlog_xγ : Complex.log (x γ) =
      hx_hat γ - ∑ i : Fin n, if i = γ then 0 else (k i / (2 * K)) * g i := by
    rw [bnRat_log_coord_gamma hk hK hx]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = γ
    · simp [hi]
    · simp only [hi, ↓reduceIte]; exact congrArg _ (bnRat_log_one_sub_tanh_sq hk hK hi hx)
  have hlog_xα := bnRat_log_coord_ne hk hK hα hx
  have hsum_tail : (∑ i : Fin n, if i = α then (0 : ℂ) else
      k α * k i * (2 * Complex.log (x i + x α) +
        2 * Complex.log (if α < i then x α - x i else x i - x α) + 6)) =
      4 * k α * (∑ i : Fin n, if i = α then 0 else k i) * Complex.log (x γ) +
        2 * k α * k γ * g α +
        2 * k α * (∑ i : Fin n, if i = α ∨ i = γ then 0 else
          k i * (2 * u α + Complex.log (1 - Complex.exp (2 * (u i + u α))) +
            Complex.log (1 - Complex.exp (2 * (u i - u α))) -
            2 * Complex.log (1 + Complex.exp (2 * u i)) -
            2 * Complex.log (1 + Complex.exp (2 * u α)) +
            (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
              if α < i then -Real.pi * Complex.I else 0))) +
        ∑ i : Fin n, if i = α then 0 else
          6 * k α * k i +
            if i = γ then (if α < γ then 2 * k α * k γ * Real.pi * Complex.I else 0) else 0 := by
    have hterm : ∀ i : Fin n, (if i = α then (0 : ℂ) else
        k α * k i * (2 * Complex.log (x i + x α) +
          2 * Complex.log (if α < i then x α - x i else x i - x α) + 6)) =
        4 * k α * (if i = α then 0 else k i) * Complex.log (x γ) +
          (if i = γ then 2 * k α * k γ * g α else 0) +
          2 * k α * (if i = α ∨ i = γ then 0 else
            k i * (2 * u α + Complex.log (1 - Complex.exp (2 * (u i + u α))) +
              Complex.log (1 - Complex.exp (2 * (u i - u α))) -
              2 * Complex.log (1 + Complex.exp (2 * u i)) -
              2 * Complex.log (1 + Complex.exp (2 * u α)) +
              (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
                if α < i then -Real.pi * Complex.I else 0))) +
          (if i = α then 0 else 6 * k α * k i +
            if i = γ then (if α < γ then 2 * k α * k γ * Real.pi * Complex.I else 0)
            else 0) := fun i ↦ by
      by_cases hiα : i = α
      · subst hiα; simp [hα]
      · by_cases hiγ : i = γ
        · subst hiγ; simp only [hiα, or_true, ↓reduceIte, mul_zero, add_zero]
          have hsq : Complex.log (x i + x α) + Complex.log (x i - x α) =
              2 * Complex.log (x i) + g α := by
            rw [← bnRatDomain_log_sq_sub_sq hx hα, bnRatDomain_log_one_sub_sq_div_eq hx hα,
              show Complex.log (1 - (x α / x i) ^ 2) = Complex.log (1 - Complex.tanh (u α) ^ 2) by
                rw [bnRat_coord_inv hk hK hα hx, mul_comm (x i),
                  mul_div_cancel_right₀ _ (Complex.slitPlane_ne_zero (bnRatDomain_slit hx i))],
              bnRat_log_one_sub_tanh_sq hk hK hα hx]
          rcases lt_or_gt_of_ne hα with h1 | h2
          · simp only [h1, ↓reduceIte]; rw [bnRatDomain_log_sub_gamma_eq hx hα]
            linear_combination 2 * k α * k i * hsq
          · simp only [h2.not_gt, ↓reduceIte]; linear_combination 2 * k α * k i * hsq
        · simp only [hiα, hiγ, or_self, ↓reduceIte]
          have hadd := bnRat_log_add_eq hk hK hiγ hα hiα hx
          rcases lt_or_gt_of_ne hiα with h1 | h2
          · simp only [h1.not_gt, ↓reduceIte]
            have hsub := bnRat_log_sub_lt_eq hk hK h1 hiγ hα hx; dsimp only at hadd hsub
            linear_combination 2 * k α * k i * (hadd + hsub)
          · simp only [h2, ↓reduceIte]
            have hsub := bnRat_log_sub_lt_eq hk hK h2 hα hiγ hx
            have hfl := bnRat_log_flip hk hK h2 hα hiγ hx
            dsimp only at hadd hsub hfl; dsimp only [K, hx_hat, u]
            linear_combination 2 * k α * k i * (hadd + hsub + hfl)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_k_α : (∑ i : Fin n, if i = α then 0 else k i) = K - k0 - k α := by
    have hs : (∑ i : Fin n, ((if i = α then k α else 0) + (if i = α then 0 else k i))) =
        ∑ i : Fin n, k i := Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = α <;> simp [hi]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    dsimp only [K]; rw [bnRatParamSum_def]; linear_combination hs
  have hsum_k_αγ : (∑ i : Fin n, if i = α ∨ i = γ then 0 else k i) = K - k0 - k α - k γ := by
    have hs : (∑ i : Fin n, ((if i = α then k α else 0) + (if i = γ then k γ else 0) +
        (if i = α ∨ i = γ then 0 else k i))) = ∑ i : Fin n, k i :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h1 : i = α <;> by_cases h2 : i = γ <;> simp [h1, h2, hα, hα.symm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
    dsimp only [K]; rw [bnRatParamSum_def]; linear_combination hs
  have hSγ : 4 * k α * K * Complex.log (x γ) = 4 * k α * K * hx_hat γ -
      2 * k α * k α * g α - 2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * g i := by
    have hsp : (∑ i : Fin n, if i = γ then (0 : ℂ) else (k i / (2 * K)) * g i) =
        (k α / (2 * K)) * g α +
          (1 / (2 * K)) * ∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * g i := by
      rw [show (k α / (2 * K)) * g α = ∑ i : Fin n, if i = α then (k i / (2 * K)) * g i else 0
          by simp, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i = α
      · subst h1; simp [hα]
      · by_cases h2 : i = γ
        · subst h2; simp [h1]
        · simp only [h1, h2, or_self, ↓reduceIte]; ring
    rw [hlog_xγ, hsp]
    generalize (∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * g i) = S
    dsimp only [K]; field_simp [hK]; ring
  have hdiff : (∑ i : Fin n, if i = α ∨ i = γ then 0 else
        k i * (2 * u α + Complex.log (1 - Complex.exp (2 * (u i + u α))) +
          Complex.log (1 - Complex.exp (2 * (u i - u α))) -
          2 * Complex.log (1 + Complex.exp (2 * u i)) -
          2 * Complex.log (1 + Complex.exp (2 * u α)) +
          (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
            if α < i then -Real.pi * Complex.I else 0))) -
      (∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * g i) =
      (2 * u α - 2 * Complex.log (1 + Complex.exp (2 * u α)) - Complex.log 4) *
          (K - k0 - k α - k γ) +
        (∑ i : Fin n, if i = α ∨ i = γ then 0 else
          k i * (Complex.log (1 - Complex.exp (2 * K * (hx_hat i - hx_hat α) / k γ)) +
            Complex.log (1 - Complex.exp (2 * K * (hx_hat i + hx_hat α) / k γ)) -
            2 * K / k γ * hx_hat i)) +
        ∑ i : Fin n, if i = α ∨ i = γ then 0 else
          k i * (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
            if α < i then -Real.pi * Complex.I else 0) := by
    rw [← Finset.sum_sub_distrib, ← hsum_k_αγ, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = α ∨ i = γ
    · simp [hi]
    · simp only [hi, ↓reduceIte, g,
        show 2 * K * (hx_hat i - hx_hat α) / k γ = 2 * (u i - u α) by dsimp only [u]; ring,
        show 2 * K * (hx_hat i + hx_hat α) / k γ = 2 * (u i + u α) by dsimp only [u]; ring,
        show 2 * K / k γ * hx_hat i = 2 * u i by dsimp only [u]; ring]; ring
  rw [bnRatPotential_secondPartial_diag k0 k hx α, hsum_tail, hsum_k_α, hlog_xα]
  simp only [bnRatHessianShift, hα, and_self, ↓reduceIte]
  rw [eq_add_of_sub_eq hdiff]
  generalize (∑ i : Fin n, if i = α ∨ i = γ then 0 else k i * g i) = S1 at hSγ ⊢
  generalize (∑ i : Fin n, if i = α ∨ i = γ then 0 else
    k i * (Complex.log (1 - Complex.exp (2 * K * (hx_hat i - hx_hat α) / k γ)) +
      Complex.log (1 - Complex.exp (2 * K * (hx_hat i + hx_hat α) / k γ)) -
      2 * K / k γ * hx_hat i)) = S2
  generalize (∑ i : Fin n, if i = α ∨ i = γ then 0 else
    k i * (2 * Complex.log 2 + 2 * Real.pi * Complex.I +
      if α < i then -Real.pi * Complex.I else 0)) = S3
  generalize (∑ i : Fin n, if i = α then 0 else
    6 * k α * k i +
      if i = γ then (if α < γ then 2 * k α * k γ * Real.pi * Complex.I else 0) else 0) = S4
  dsimp only [g] at hSγ ⊢
  rw [bnRat_log_one_add_eq_sub hk hK hα hx] at hSγ ⊢
  rw [show 2 * K * hx_hat α / k γ = 2 * u α by dsimp only [u]; ring,
    show 4 * K * hx_hat α / k γ = 4 * u α by dsimp only [u]; ring,
    show 4 * k α * K / k γ * (K - k0 - 2 * k α) * hx_hat α =
      4 * k α * (K - k0 - 2 * k α) * u α by dsimp only [u]; field_simp [hk]]
  dsimp only [K] at hSγ ⊢; linear_combination hSγ

/-- Diagonal second partial derivative $\partial_\alpha^2 F(x)$ in contravariant coordinates
(`\label{thm: Bn rat Fab}`, $\alpha = \beta \ne \gamma$). -/
theorem bnRatPotential_secondPartial_diag_ne {k0 : ℂ} {k : Fin n → ℂ} {γ α : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (hα : α ≠ γ) :
    ∃ C : ℂ, ∀ x ∈ bnRatDomain γ,
      let hx := bnRatTransform k0 k γ x
      let K := bnRatParamSum k0 k
      secondPartial α α (bnRatPotential k0 k) x =
        4 * k α * K * hx γ +
          4 * k α * K / k γ * (K - k0 - 2 * k α) * hx α +
          4 * k α * (k0 + K) * Complex.log (1 - Complex.exp (2 * K * hx α / k γ)) +
          4 * k α * (k α - K) * Complex.log (1 - Complex.exp (4 * K * hx α / k γ)) +
          (2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else
            k i * (Complex.log (1 - Complex.exp (2 * K * (hx i - hx α) / k γ)) +
              Complex.log (1 - Complex.exp (2 * K * (hx i + hx α) / k γ)) -
              2 * K / k γ * hx i)) + C :=
  ⟨-bnRatHessianShift k0 k γ α α, fun _ hx ↦ by
    have h := bnRatPotential_secondPartial_diag_ne_exact hk hK hα hx
    dsimp only at h ⊢; linear_combination h⟩

private lemma bnRatPotential_secondPartial_offdiag_exact {k0 : ℂ} {k : Fin n → ℂ}
    {γ α β : Fin n} (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0)
    (hα : α ≠ γ) (hβ : β ≠ γ) (hαβ : α ≠ β) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ) :
    let hx_hat := bnRatTransform k0 k γ x
    let K := bnRatParamSum k0 k
    secondPartial α β (bnRatPotential k0 k) x =
      2 * k α * k β *
        (Complex.log (1 - Complex.exp (2 * K * (hx_hat α + hx_hat β) / k γ)) -
          Complex.log (1 - Complex.exp (2 * K * (hx_hat α - hx_hat β) / k γ)) -
          2 * K / k γ * hx_hat β) +
        (if β < α then 2 * k α * k β * Real.pi * Complex.I else 0) := by
  intro hx_hat K
  set u : Fin n → ℂ := fun i ↦ (K / k γ) * hx_hat i
  have hadd := bnRat_log_add_eq hk hK hα hβ hαβ hx; dsimp only at hadd
  rw [bnRatPotential_secondPartial_ne k0 k hx hαβ]
  rcases lt_or_gt_of_ne hαβ with h1 | h2
  · simp only [h1, h1.not_gt, ↓reduceIte, add_zero]
    have hsub := bnRat_log_sub_lt_eq hk hK h1 hα hβ hx; dsimp only at hsub
    rw [show 2 * K * (hx_hat α + hx_hat β) / k γ = 2 * (u α + u β) by dsimp only [u]; ring,
      show 2 * K * (hx_hat α - hx_hat β) / k γ = 2 * (u α - u β) by dsimp only [u]; ring,
      show 2 * K / k γ * hx_hat β = 2 * u β by dsimp only [u]; ring]
    linear_combination 2 * k α * k β * (hadd - hsub)
  · simp only [h2, h2.not_gt, ↓reduceIte]
    have hsub := bnRat_log_sub_lt_eq hk hK h2 hβ hα hx
    have hfl := bnRat_log_flip hk hK h2 hβ hα hx; dsimp only at hsub hfl
    rw [show 2 * K * (hx_hat α + hx_hat β) / k γ = 2 * (u α + u β) by dsimp only [u]; ring,
      show 2 * K * (hx_hat α - hx_hat β) / k γ = 2 * (u α - u β) by dsimp only [u]; ring,
      show 2 * K / k γ * hx_hat β = 2 * u β by dsimp only [u]; ring, add_comm (x β) (x α)]
    linear_combination 2 * k α * k β * (hadd - hsub - hfl)

/-- Off-diagonal second partial derivative $\partial_\alpha \partial_\beta F(x)$ in contravariant
coordinates (`\label{thm: Bn rat Fab}`, $\alpha, \beta, \gamma$ distinct). -/
theorem bnRatPotential_secondPartial_offdiag {k0 : ℂ} {k : Fin n → ℂ} {γ α β : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0)
    (hα : α ≠ γ) (hβ : β ≠ γ) (hαβ : α ≠ β) :
    ∃ C : ℂ, ∀ x ∈ bnRatDomain γ,
      let hx := bnRatTransform k0 k γ x
      let K := bnRatParamSum k0 k
      secondPartial α β (bnRatPotential k0 k) x =
        2 * k α * k β *
          (Complex.log (1 - Complex.exp (2 * K * (hx α + hx β) / k γ)) -
            Complex.log (1 - Complex.exp (2 * K * (hx α - hx β) / k γ)) -
            2 * K / k γ * hx β) + C :=
  ⟨if β < α then 2 * k α * k β * Real.pi * Complex.I else 0, fun _ hx ↦
    bnRatPotential_secondPartial_offdiag_exact hk hK hα hβ hαβ hx⟩

/-! ### Legendre-Transformed Prepotential $\widehat{F}$ and Target Domain -/

/-- The Legendre-transformed $B_n$ rational prepotential $\widehat{F}(\hat{x})$
(`\eqref{eqn: Bn rat LT}`). -/
noncomputable def bnRatLegendrePotential (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n)
    (hx : Fin n → ℂ) : ℂ :=
  let η := bnRatMetric k0 k; let K := bnRatParamSum k0 k
  η γ γ / 6 * hx γ ^ 3 + ∑ i : Fin n, (if i = γ then 0 else η i i / 2 * hx γ * hx i ^ 2) +
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
      (2 * k i * k j * k γ ^ 2 / K ^ 2) *
        (Complex.cothPotential (-(K / k γ) * (hx i + hx j)) +
          Complex.cothPotential (-(K / k γ) * (hx i - hx j))) else 0) +
    ∑ i : Fin n, if i = γ then 0 else
      (4 * k i * k γ ^ 2 * (k0 + K) / K ^ 2) * Complex.cothPotential (-(K / k γ) * hx i) +
        (k i * k γ ^ 2 * (k i - K) / K ^ 2) * Complex.cothPotential (-(2 * K / k γ) * hx i)

/-- Definitional unfolding of `bnRatLegendrePotential`. -/
theorem bnRatLegendrePotential_def (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    bnRatLegendrePotential k0 k γ hx =
      let η := bnRatMetric k0 k; let K := bnRatParamSum k0 k
      η γ γ / 6 * hx γ ^ 3 + ∑ i : Fin n, (if i = γ then 0 else η i i / 2 * hx γ * hx i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
          (2 * k i * k j * k γ ^ 2 / K ^ 2) *
            (Complex.cothPotential (-(K / k γ) * (hx i + hx j)) +
              Complex.cothPotential (-(K / k γ) * (hx i - hx j))) else 0) +
        ∑ i : Fin n, if i = γ then 0 else
          (4 * k i * k γ ^ 2 * (k0 + K) / K ^ 2) * Complex.cothPotential (-(K / k γ) * hx i) +
            (k i * k γ ^ 2 * (k i - K) / K ^ 2) *
              Complex.cothPotential (-(2 * K / k γ) * hx i) := by
  rfl

/-- Target regularity domain for `bnRatLegendrePotential k0 k γ`. -/
def bnRatTargetDomain (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) : Set (Fin n → ℂ) :=
  let K := bnRatParamSum k0 k
  {hx | (∀ i : Fin n, i ≠ γ →
      1 - Complex.exp (2 * (K / k γ) * hx i) ∈ Complex.slitPlane ∧
      1 - Complex.exp (4 * (K / k γ) * hx i) ∈ Complex.slitPlane) ∧
    (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
      1 - Complex.exp (2 * (K / k γ) * (hx i + hx j)) ∈ Complex.slitPlane ∧
      1 - Complex.exp (2 * (K / k γ) * (hx i - hx j)) ∈ Complex.slitPlane)}

/-- Membership characterization of `bnRatTargetDomain`. -/
theorem bnRatTargetDomain_def (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    hx ∈ bnRatTargetDomain k0 k γ ↔
      (∀ i : Fin n, i ≠ γ →
        1 - Complex.exp (2 * (bnRatParamSum k0 k / k γ) * hx i) ∈ Complex.slitPlane ∧
        1 - Complex.exp (4 * (bnRatParamSum k0 k / k γ) * hx i) ∈ Complex.slitPlane) ∧
      (∀ i j : Fin n, i < j → i ≠ γ → j ≠ γ →
        1 - Complex.exp (2 * (bnRatParamSum k0 k / k γ) * (hx i + hx j)) ∈ Complex.slitPlane ∧
        1 - Complex.exp (2 * (bnRatParamSum k0 k / k γ) * (hx i - hx j)) ∈
          Complex.slitPlane) := by
  rfl

/-- `bnRatTargetDomain k0 k γ` is open in `Fin n → ℂ`. -/
theorem isOpen_bnRatTargetDomain (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) :
    IsOpen (bnRatTargetDomain k0 k γ) := by
  let c := bnRatParamSum k0 k / k γ
  have hopen : ∀ (a : ℂ) (L : (Fin n → ℂ) → ℂ), Continuous L →
      IsOpen {hx : Fin n → ℂ | 1 - Complex.exp (a * L hx) ∈ Complex.slitPlane} := fun a L hL ↦
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul hL)))
  rw [show bnRatTargetDomain k0 k γ =
      (⋂ i : Fin n, ⋂ (_ : i ≠ γ),
        {hx | 1 - Complex.exp (2 * c * hx i) ∈ Complex.slitPlane} ∩
        {hx | 1 - Complex.exp (4 * c * hx i) ∈ Complex.slitPlane}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), ⋂ (_ : i ≠ γ), ⋂ (_ : j ≠ γ),
        {hx | 1 - Complex.exp (2 * c * (hx i + hx j)) ∈ Complex.slitPlane} ∩
        {hx | 1 - Complex.exp (2 * c * (hx i - hx j)) ∈ Complex.slitPlane}) by
    ext hx; simp [bnRatTargetDomain_def, c]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
    (hopen _ _ (continuous_apply i)).inter (hopen _ _ (continuous_apply i))).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦
          (hopen _ _ ((continuous_apply i).add (continuous_apply j))).inter
            (hopen _ _ ((continuous_apply i).sub (continuous_apply j))))

/-- `bnRatTransform k0 k γ` maps `bnRatDomain γ` into `bnRatTargetDomain k0 k γ`. -/
theorem bnRatTransform_mapsTo {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) :
    Set.MapsTo (bnRatTransform k0 k γ) (bnRatDomain γ) (bnRatTargetDomain k0 k γ) :=
  fun _ hx ↦ by
    refine (bnRatTargetDomain_def k0 k γ _).mpr
      ⟨fun i hi ↦ ⟨?_, ?_⟩, fun i j hij hi hj ↦ ⟨?_, ?_⟩⟩
    · rw [mul_assoc 2]; exact Or.inr (bnRat_one_sub_exp_two_im_neg hk hK hi hx).1.ne
    · rw [mul_assoc 4]; exact Or.inr (bnRat_one_sub_exp_four_im_neg hk hK hi hx).ne
    · rw [mul_assoc 2]; exact Or.inr (bnRat_one_sub_exp_two_add_im_neg hk hK hi hj hij.ne hx).ne
    · rw [mul_assoc 2]; exact bnRat_one_sub_exp_two_sub_slit hk hK hi hj hij.ne hx

/-! ### Piece-Wise Decomposition, Regularity, and Second Partials of $\widehat{F}$ -/

private noncomputable def bnRatPoly1 (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  (bnRatMetric k0 k γ γ / 6) * (hx γ * hx γ * hx γ)

private noncomputable def bnRatPoly2 (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then (bnRatMetric k0 k i i / 2) * (hx i * hx i * hx γ) else 0

private noncomputable def bnL1 (i : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
private noncomputable def bnLAdd (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := bnL1 i + bnL1 j
private noncomputable def bnLSub (i j : Fin n) : (Fin n → ℂ) →ₗ[ℂ] ℂ := bnL1 i - bnL1 j

private noncomputable def bnRatCothPair (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n)
    (hx : Fin n → ℂ) : ℂ :=
  let κ := -(2 * bnRatParamSum k0 k / k γ)
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
    (k i * k j * k γ ^ 2 / (4 * bnRatParamSum k0 k ^ 2)) *
      (8 * Complex.cothPotential (κ * (bnLAdd i j hx + 0) / 2) +
        8 * Complex.cothPotential (κ * (bnLSub i j hx + 0) / 2)) else 0

private noncomputable def bnRatCothDiag (κ : ℂ) (c : Fin n → ℂ) (γ : Fin n)
    (hx : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i ≠ γ then c i * (8 * Complex.cothPotential (κ * (bnL1 i hx + 0) / 2)) else 0

private noncomputable def bnRatC1 (k0 : ℂ) (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  k i * k γ ^ 2 * (k0 + bnRatParamSum k0 k) / (2 * bnRatParamSum k0 k ^ 2)

private noncomputable def bnRatC2 (k0 : ℂ) (k : Fin n → ℂ) (γ i : Fin n) : ℂ :=
  k i * k γ ^ 2 * (k i - bnRatParamSum k0 k) / (8 * bnRatParamSum k0 k ^ 2)

private lemma bnRatLegendrePotential_eq_split (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) :
    bnRatLegendrePotential k0 k γ = fun hx ↦
      (bnRatPoly1 k0 k γ hx + bnRatPoly2 k0 k γ hx) +
        (bnRatCothPair k0 k γ hx +
          (bnRatCothDiag (-(2 * bnRatParamSum k0 k / k γ)) (bnRatC1 k0 k γ) γ hx +
            bnRatCothDiag (-(4 * bnRatParamSum k0 k / k γ)) (bnRatC2 k0 k γ) γ hx)) := by
  funext hx; rw [bnRatLegendrePotential_def]
  have h1 : bnRatMetric k0 k γ γ / 6 * hx γ ^ 3 = bnRatPoly1 k0 k γ hx := by rw [bnRatPoly1]; ring
  have h2 : (∑ i : Fin n, if i = γ then 0 else bnRatMetric k0 k i i / 2 * hx γ * hx i ^ 2) =
      bnRatPoly2 k0 k γ hx :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = γ <;> simp [hi]; ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        2 * k i * k j * k γ ^ 2 / bnRatParamSum k0 k ^ 2 *
          (Complex.cothPotential (-(bnRatParamSum k0 k / k γ) * (hx i + hx j)) +
            Complex.cothPotential (-(bnRatParamSum k0 k / k γ) * (hx i - hx j))) else 0) =
      bnRatCothPair k0 k γ hx := by
    dsimp only [bnRatCothPair, bnLAdd, bnLSub, bnL1, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [add_zero, add_zero, show -(2 * bnRatParamSum k0 k / k γ) * (hx i + hx j) / 2 =
          -(bnRatParamSum k0 k / k γ) * (hx i + hx j) by ring,
        show -(2 * bnRatParamSum k0 k / k γ) * (hx i - hx j) / 2 =
          -(bnRatParamSum k0 k / k γ) * (hx i - hx j) by ring]; ring
    · rfl
  have h4 : (∑ i : Fin n, if i = γ then 0 else
        4 * k i * k γ ^ 2 * (k0 + bnRatParamSum k0 k) / bnRatParamSum k0 k ^ 2 *
            Complex.cothPotential (-(bnRatParamSum k0 k / k γ) * hx i) +
          k i * k γ ^ 2 * (k i - bnRatParamSum k0 k) / bnRatParamSum k0 k ^ 2 *
            Complex.cothPotential (-(2 * bnRatParamSum k0 k / k γ) * hx i)) =
      bnRatCothDiag (-(2 * bnRatParamSum k0 k / k γ)) (bnRatC1 k0 k γ) γ hx +
        bnRatCothDiag (-(4 * bnRatParamSum k0 k / k γ)) (bnRatC2 k0 k γ) γ hx := by
    rw [bnRatCothDiag, bnRatCothDiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = γ
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, bnRatC1, bnRatC2, bnL1,
        LinearMap.proj_apply, add_zero,
        show -(2 * bnRatParamSum k0 k / k γ) * hx i / 2 =
          -(bnRatParamSum k0 k / k γ) * hx i by ring,
        show -(4 * bnRatParamSum k0 k / k γ) * hx i / 2 =
          -(2 * bnRatParamSum k0 k / k γ) * hx i by ring]; ring
  dsimp only; rw [h1, h2, h3, h4]; ring

private lemma ite_const_cd {P : Prop} [Decidable P] {f : (Fin n → ℂ) → ℂ} {hx : Fin n → ℂ}
    {m : ℕ∞ω} (hf : P → ContDiffAt ℂ m f hx) :
    ContDiffAt ℂ m (fun y ↦ if P then f y else 0) hx := by
  by_cases hP : P
  · exact (hf hP).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hP h)
  · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hP)

private lemma bnCubic_cd (c : ℂ) (i j l : Fin n) (hx : Fin n → ℂ) (m : ℕ∞ω) :
    ContDiffAt ℂ m (fun y : Fin n → ℂ ↦ c * (y i * y j * y l)) hx :=
  (contDiffAt_const (c := c)).mul
    (((contDiffAt_apply ℂ _ i hx).mul (contDiffAt_apply ℂ _ j hx)).mul
      (contDiffAt_apply ℂ _ l hx))

private lemma scaled_coth_cd (κ : ℂ) {w : ℂ} (hw : 1 - Complex.exp (-κ * w) ∈ Complex.slitPlane)
    (m : ℕ∞ω) : ContDiffAt ℂ m (fun z ↦ 8 * Complex.cothPotential (κ * z / 2)) w :=
  contDiffAt_const.mul ((Complex.contDiffAt_cothPotential (by
    rwa [show -2 * (κ * w / 2) = -κ * w by ring])).comp w
    (((contDiffAt_const (c := κ)).mul contDiffAt_id).div_const 2))

private lemma cothPair_term_cd {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ bnRatTargetDomain k0 k γ) (m : ℕ∞ω) (i j : Fin n) :
    ContDiffAt ℂ m (fun y ↦ if i < j ∧ i ≠ γ ∧ j ≠ γ then
      (k i * k j * k γ ^ 2 / (4 * bnRatParamSum k0 k ^ 2)) *
        (8 * Complex.cothPotential (-(2 * bnRatParamSum k0 k / k γ) * (bnLAdd i j y + 0) / 2) +
          8 * Complex.cothPotential (-(2 * bnRatParamSum k0 k / k γ) * (bnLSub i j y + 0) / 2))
      else 0) hx :=
  ite_const_cd fun h ↦ by
    have hw := ((bnRatTargetDomain_def k0 k γ hx).mp hhx).2 i j h.1 h.2.1 h.2.2
    have hwa : 1 - Complex.exp (- -(2 * bnRatParamSum k0 k / k γ) * (bnLAdd i j hx + 0)) ∈
        Complex.slitPlane := by
      simp only [bnLAdd, bnL1, LinearMap.add_apply, LinearMap.proj_apply, add_zero]
      rw [show - -(2 * bnRatParamSum k0 k / k γ) * (hx i + hx j) =
        2 * (bnRatParamSum k0 k / k γ) * (hx i + hx j) by ring]; exact hw.1
    have hws : 1 - Complex.exp (- -(2 * bnRatParamSum k0 k / k γ) * (bnLSub i j hx + 0)) ∈
        Complex.slitPlane := by
      simp only [bnLSub, bnL1, LinearMap.sub_apply, LinearMap.proj_apply, add_zero]
      rw [show - -(2 * bnRatParamSum k0 k / k γ) * (hx i - hx j) =
        2 * (bnRatParamSum k0 k / k γ) * (hx i - hx j) by ring]; exact hw.2
    exact contDiffAt_const.mul
      ((contDiffAt_comp_linear (bnLAdd i j) 0 (scaled_coth_cd _ hwa m)).add
        (contDiffAt_comp_linear (bnLSub i j) 0 (scaled_coth_cd _ hws m)))

private lemma cothDiag_term_cd (κ : ℂ) (c : Fin n → ℂ) {γ : Fin n} {hx : Fin n → ℂ}
    (hw : ∀ i : Fin n, i ≠ γ → 1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane) (m : ℕ∞ω)
    (i : Fin n) : ContDiffAt ℂ m (fun y ↦ if i ≠ γ then
      c i * (8 * Complex.cothPotential (κ * (bnL1 i y + 0) / 2)) else 0) hx :=
  ite_const_cd fun hi ↦ contDiffAt_const.mul (contDiffAt_comp_linear (bnL1 i) 0
    (scaled_coth_cd _ (by rw [show bnL1 i hx + 0 = hx i by simp [bnL1]]; exact hw i hi) m))

private lemma bnTarget_hw1 {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ bnRatTargetDomain k0 k γ) (i : Fin n) (hi : i ≠ γ) :
    1 - Complex.exp (- -(2 * bnRatParamSum k0 k / k γ) * hx i) ∈ Complex.slitPlane := by
  rw [show - -(2 * bnRatParamSum k0 k / k γ) * hx i =
    2 * (bnRatParamSum k0 k / k γ) * hx i by ring]
  exact (((bnRatTargetDomain_def k0 k γ hx).mp hhx).1 i hi).1

private lemma bnTarget_hw2 {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ bnRatTargetDomain k0 k γ) (i : Fin n) (hi : i ≠ γ) :
    1 - Complex.exp (- -(4 * bnRatParamSum k0 k / k γ) * hx i) ∈ Complex.slitPlane := by
  rw [show - -(4 * bnRatParamSum k0 k / k γ) * hx i =
    4 * (bnRatParamSum k0 k / k γ) * hx i by ring]
  exact (((bnRatTargetDomain_def k0 k γ hx).mp hhx).1 i hi).2

/-- `bnRatLegendrePotential k0 k γ` is $C^m$ (for any $m$) on `bnRatTargetDomain k0 k γ`. -/
theorem contDiffOn_bnRatLegendrePotential (k0 : ℂ) (k : Fin n → ℂ) (γ : Fin n) {m : ℕ∞ω} :
    ContDiffOn ℂ m (bnRatLegendrePotential k0 k γ) (bnRatTargetDomain k0 k γ) := fun hx hhx ↦ by
  rw [bnRatLegendrePotential_eq_split k0 k γ]
  exact (((bnCubic_cd (bnRatMetric k0 k γ γ / 6) γ γ γ hx m).add
    (ContDiffAt.sum fun i _ ↦ ite_const_cd fun _ ↦ bnCubic_cd _ i i γ hx m)).add
    ((ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ cothPair_term_cd hhx m i j).add
      ((ContDiffAt.sum fun i _ ↦ cothDiag_term_cd _ _ (bnTarget_hw1 hhx) m i).add
        (ContDiffAt.sum fun i _ ↦ cothDiag_term_cd _ _ (bnTarget_hw2 hhx) m i)))).contDiffWithinAt

private lemma secondPartial_ite_const (P : Prop) [Decidable P] (α β : Fin n)
    (f : (Fin n → ℂ) → ℂ) (hx : Fin n → ℂ) :
    secondPartial α β (fun y ↦ if P then f y else 0) hx =
      if P then secondPartial α β f hx else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h]
    exact congrArg (fun g ↦ secondPartial α β g hx)
      (funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hP h)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      show (fun y : Fin n → ℂ ↦ if P then f y else 0) = fun _ ↦ (0 : ℂ) from
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hP, secondPartial_const]

private lemma secondPartial_bnPoly1 (k0 : ℂ) (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (bnRatPoly1 k0 k γ) hx =
      if α = γ ∧ β = γ then bnRatMetric k0 k γ γ * hx γ else 0 := by
  rw [show bnRatPoly1 k0 k γ = fun y ↦ (bnRatMetric k0 k γ γ / 6) * (y γ * y γ * y γ) from rfl,
    secondPartial_const_mul, secondPartial_cubic_term]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · subst hα hβ; simp; ring
  · simp [hα, hβ, Ne.symm hβ]
  · simp [hα, hβ, Ne.symm hα]
  · simp [hα, hβ, Ne.symm hα, Ne.symm hβ]

private lemma secondPartial_bnPoly2 (k0 : ℂ) (k : Fin n → ℂ) (γ α β : Fin n) (hx : Fin n → ℂ) :
    secondPartial α β (bnRatPoly2 k0 k γ) hx =
      if α = γ ∧ β = γ then 0
      else if α = γ then bnRatMetric k0 k β β * hx β
      else if β = γ then bnRatMetric k0 k α α * hx α
      else if α = β then bnRatMetric k0 k α α * hx γ
      else 0 := by
  rw [show bnRatPoly2 k0 k γ = fun y ↦
      ∑ i : Fin n, if i ≠ γ then (bnRatMetric k0 k i i / 2) * (y i * y i * y γ) else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ ite_const_cd fun _ ↦ bnCubic_cd _ i i γ hx 2]
  simp_rw [secondPartial_ite_const, secondPartial_const_mul, secondPartial_cubic_term]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · rw [hα, hβ]; simp only [and_self, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = γ <;> simp [hi]
  · rw [hα]; simp only [hβ, and_false, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      by_cases hi : i = β
      · rw [hi]; simp [hβ, Ne.symm hβ]; ring
      · by_cases hig : i = γ
        · rw [hig, ite_eq_right_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hβ]
        · simp [hi, hig] : _ = if i = β then bnRatMetric k0 k β β * hx β else 0)]; simp
  · rw [hβ]; simp only [hα, false_and, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      by_cases hi : i = α
      · rw [hi]; simp [hα, Ne.symm hα]; ring
      · by_cases hig : i = γ
        · rw [hig, ite_eq_right_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hα]
        · simp [hi, hig] : _ = if i = α then bnRatMetric k0 k α α * hx α else 0)]; simp
  · simp only [hα, hβ, false_and, ↓reduceIte]
    by_cases hαβ : α = β
    · rw [hαβ]; simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun i _ ↦ (by
        by_cases hi : i = β
        · rw [hi]; simp [hβ, Ne.symm hβ]; ring
        · by_cases hig : i = γ
          · rw [hig, ite_eq_right_iff.mpr fun h ↦ absurd rfl h,
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hβ]
          · simp [hi, hig] : _ = if i = β then bnRatMetric k0 k β β * hx γ else 0)]; simp
    · simp only [hαβ, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hig : i = γ
        · rw [hig, ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
        · by_cases hiα : i = α
          · rw [hiα]; simp [hα, Ne.symm hβ, hαβ]
          · by_cases hiβ : i = β
            · rw [hiβ]; simp [Ne.symm hα, hβ, Ne.symm hαβ]
            · simp [hig, hiα, hiβ]

private lemma secondPartial_scaled_coth (κ : ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) {hx : Fin n → ℂ}
    (hw : 1 - Complex.exp (-κ * L hx) ∈ Complex.slitPlane) (α β : Fin n) :
    secondPartial α β (fun y ↦ 8 * Complex.cothPotential (κ * (L y + 0) / 2)) hx =
      L (Pi.single α 1) * L (Pi.single β 1) *
        (κ ^ 3 * L hx + 2 * κ ^ 2 * Complex.log (1 - Complex.exp (-κ * L hx))) := by
  have hcd : ContDiffAt ℂ 2 (fun z ↦ 8 * Complex.cothPotential (κ * z / 2)) (L hx + 0) :=
    scaled_coth_cd κ (by simpa using hw) 2
  rw [secondPartial_comp_linear L 0 hcd α β, show L hx + 0 = L hx from add_zero _,
    (Complex.hasDerivAt_scaled_cothPotential_second hw).deriv]

private lemma secondPartial_bnCothDiag (κ : ℂ) (c : Fin n → ℂ) {γ : Fin n} {hx : Fin n → ℂ}
    (hw : ∀ i : Fin n, i ≠ γ → 1 - Complex.exp (-κ * hx i) ∈ Complex.slitPlane) (α β : Fin n) :
    secondPartial α β (bnRatCothDiag κ c γ) hx =
      if α = β ∧ α ≠ γ then
        c α * (κ ^ 3 * hx α + 2 * κ ^ 2 * Complex.log (1 - Complex.exp (-κ * hx α)))
      else 0 := by
  rw [show bnRatCothDiag κ c γ = fun y ↦ ∑ i : Fin n, if i ≠ γ then
      c i * (8 * Complex.cothPotential (κ * (bnL1 i y + 0) / 2)) else 0 from rfl,
    secondPartial_sum Finset.univ _ fun i _ ↦ cothDiag_term_cd κ c hw 2 i]
  have hterm : ∀ i : Fin n, secondPartial α β (fun y ↦ if i ≠ γ then
      c i * (8 * Complex.cothPotential (κ * (bnL1 i y + 0) / 2)) else 0) hx =
      if i = α then (if α = β ∧ α ≠ γ then
        c α * (κ ^ 3 * hx α + 2 * κ ^ 2 * Complex.log (1 - Complex.exp (-κ * hx α))) else 0)
      else 0 := fun i ↦ by
    rw [secondPartial_ite_const]
    by_cases hi : i ≠ γ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, secondPartial_const_mul,
        secondPartial_scaled_coth κ (bnL1 i) (hw i hi) α β]
      simp only [bnL1, LinearMap.proj_apply, Pi.single_apply]
      by_cases hia : i = α
      · rw [hia]; simp only [↓reduceIte]
        by_cases hαβ : α = β
        · have hbγ : β ≠ γ := hαβ ▸ hia ▸ hi
          rw [hαβ]; simp [hbγ]
        · simp [hαβ]
      · simp [hia]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      by_cases hia : i = α
      · rw [← hia]; simp [hi]
      · simp [hia]
  simp_rw [hterm]; simp

private lemma secondPartial_bnCothPair {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) {hx : Fin n → ℂ}
    (hhx : hx ∈ bnRatTargetDomain k0 k γ) (α β : Fin n) :
    let K := bnRatParamSum k0 k
    let P : Fin n → Fin n → ℂ := fun i j ↦ 2 * k i * k j *
      (-(K / k γ) * (hx i + hx j) + Complex.log (1 - Complex.exp (2 * K * (hx i + hx j) / k γ)))
    let M : Fin n → Fin n → ℂ := fun i j ↦ 2 * k i * k j *
      (-(K / k γ) * (hx i - hx j) + Complex.log (1 - Complex.exp (2 * K * (hx i - hx j) / k γ)))
    secondPartial α β (bnRatCothPair k0 k γ) hx =
      if α = γ ∨ β = γ then 0
      else if α = β then
        (∑ j : Fin n, if α < j ∧ j ≠ γ then P α j + M α j else 0) +
          ∑ i : Fin n, if i < α ∧ i ≠ γ then P i α + M i α else 0
      else if α < β then P α β - M α β
      else P β α - M β α := by
  intro K P M
  let term : Fin n → Fin n → (Fin n → ℂ) → ℂ := fun i j y ↦
    if i < j ∧ i ≠ γ ∧ j ≠ γ then (k i * k j * k γ ^ 2 / (4 * K ^ 2)) *
      (8 * Complex.cothPotential (-(2 * K / k γ) * (bnLAdd i j y + 0) / 2) +
        8 * Complex.cothPotential (-(2 * K / k γ) * (bnLSub i j y + 0) / 2)) else 0
  have hcd : ContDiffAt ℂ 2 (bnRatCothPair k0 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ cothPair_term_cd hhx 2 i j
  have hterm : ∀ r s i j : Fin n, secondPartial r s (term i j) hx =
      if i < j ∧ i ≠ γ ∧ j ≠ γ then
        bnLAdd i j (Pi.single r 1) * bnLAdd i j (Pi.single s 1) * P i j +
          bnLSub i j (Pi.single r 1) * bnLSub i j (Pi.single s 1) * M i j else 0 :=
    fun r s i j ↦ by
      dsimp only [term]; rw [secondPartial_ite_const]
      split_ifs with h
      · have hw := ((bnRatTargetDomain_def k0 k γ hx).mp hhx).2 i j h.1 h.2.1 h.2.2
        have hwa : 1 - Complex.exp (- -(2 * K / k γ) * bnLAdd i j hx) ∈ Complex.slitPlane := by
          simp only [bnLAdd, bnL1, LinearMap.add_apply, LinearMap.proj_apply]
          rw [show - -(2 * K / k γ) * (hx i + hx j) = 2 * (K / k γ) * (hx i + hx j) by ring]
          exact hw.1
        have hws : 1 - Complex.exp (- -(2 * K / k γ) * bnLSub i j hx) ∈ Complex.slitPlane := by
          simp only [bnLSub, bnL1, LinearMap.sub_apply, LinearMap.proj_apply]
          rw [show - -(2 * K / k γ) * (hx i - hx j) = 2 * (K / k γ) * (hx i - hx j) by ring]
          exact hw.2
        rw [secondPartial_const_mul,
          secondPartial_add (contDiffAt_comp_linear (bnLAdd i j) 0
              (scaled_coth_cd _ (by rw [add_zero]; exact hwa) 2))
            (contDiffAt_comp_linear (bnLSub i j) 0
              (scaled_coth_cd _ (by rw [add_zero]; exact hws) 2)),
          secondPartial_scaled_coth _ (bnLAdd i j) hwa r s,
          secondPartial_scaled_coth _ (bnLSub i j) hws r s]
        dsimp only [P, M, bnLAdd, bnLSub, bnL1, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.proj_apply]
        rw [show - -(2 * K / k γ) * (hx i + hx j) = 2 * K * (hx i + hx j) / k γ by ring,
          show - -(2 * K / k γ) * (hx i - hx j) = 2 * K * (hx i - hx j) / k γ by ring]
        dsimp only [K]; field_simp [hk, hK]; ring
      · rfl
  have hsum_eq : ∀ r s : Fin n, secondPartial r s (bnRatCothPair k0 k γ) hx =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ i ≠ γ ∧ j ≠ γ then
        bnLAdd i j (Pi.single r 1) * bnLAdd i j (Pi.single s 1) * P i j +
          bnLSub i j (Pi.single r 1) * bnLSub i j (Pi.single s 1) * M i j else 0 :=
    fun r s ↦ by
      rw [show bnRatCothPair k0 k γ = fun y ↦ ∑ i : Fin n, ∑ j : Fin n, term i j y from rfl,
        secondPartial_sum Finset.univ _ fun i _ ↦
          ContDiffAt.sum fun j _ ↦ cothPair_term_cd hhx 2 i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (secondPartial_sum Finset.univ _ (fun j _ ↦ cothPair_term_cd hhx 2 i j) r s).trans
          (Finset.sum_congr rfl fun j _ ↦ hterm r s i j)
  have ha : ∀ i j r : Fin n, bnLAdd i j (Pi.single r 1) =
      (if r = i then (1 : ℂ) else 0) + (if r = j then 1 else 0) := fun _ _ _ ↦ by
    simp [bnLAdd, bnL1, Pi.single_apply, eq_comm]
  have hs : ∀ i j r : Fin n, bnLSub i j (Pi.single r 1) =
      (if r = i then (1 : ℂ) else 0) - (if r = j then 1 else 0) := fun _ _ _ ↦ by
    simp [bnLSub, bnL1, Pi.single_apply, eq_comm]
  by_cases hγ : α = γ ∨ β = γ
  · simp only [hγ, ↓reduceIte, hsum_eq]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h
      · rw [ha, ha, hs, hs]; rcases hγ with rfl | rfl <;> simp [h.2.1.symm, h.2.2.symm]
      · rfl
  · simp only [hγ, ↓reduceIte]; push Not at hγ
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, hsum_eq]
      have hsplit : ∀ i j : Fin n,
          (if i < j ∧ i ≠ γ ∧ j ≠ γ then
            bnLAdd i j (Pi.single α 1) * bnLAdd i j (Pi.single α 1) * P i j +
              bnLSub i j (Pi.single α 1) * bnLSub i j (Pi.single α 1) * M i j else 0) =
          (if i = α then (if α < j ∧ j ≠ γ then P α j + M α j else 0) else 0) +
          (if j = α then (if i < α ∧ i ≠ γ then P i α + M i α else 0) else 0) := fun i j ↦ by
        by_cases hi : i = α
        · rw [hi]; by_cases h : α < j ∧ j ≠ γ
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, hγ.1, h.2⟩ hc,
              ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
              ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
              ite_eq_right_iff.mpr fun hc ↦ absurd hc h.1.ne', ha, hs]; simp [h.1.ne]
          · have hn : ¬(α < j ∧ α ≠ γ ∧ j ≠ γ) := fun hc ↦ h ⟨hc.1, hc.2.2⟩
            simp [h, hn]
        · by_cases hj : j = α
          · rw [hj]; by_cases h : i < α ∧ i ≠ γ
            · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨h.1, h.2, hγ.1⟩ hc,
                ite_eq_right_iff.mpr fun hc ↦ absurd hc hi,
                ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
                ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ha, hs]; simp [h.1.ne']
            · have hn : ¬(i < α ∧ i ≠ γ ∧ α ≠ γ) := fun hc ↦ h ⟨hc.1, hc.2.1⟩
              simp [h, hn]
          · simp only [hi, hj, ↓reduceIte, add_zero]
            split_ifs with h
            · simp [Ne.symm hi, Ne.symm hj, ha, hs]
            · rfl
      simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
      · simp
      · rw [Finset.sum_comm]; simp
    · simp only [hαβ, ↓reduceIte]
      have hpair_lt : ∀ {a b : Fin n}, a < b → a ≠ γ → b ≠ γ →
          secondPartial a b (bnRatCothPair k0 k γ) hx = P a b - M a b :=
        fun {a b} hab haγ hbγ ↦ by
        rw [hsum_eq]
        have hsng : ∀ i j : Fin n,
            (if i < j ∧ i ≠ γ ∧ j ≠ γ then
              bnLAdd i j (Pi.single a 1) * bnLAdd i j (Pi.single b 1) * P i j +
                bnLSub i j (Pi.single a 1) * bnLSub i j (Pi.single b 1) * M i j else 0) =
            if i = a then (if j = b then P a b - M a b else 0) else 0 := fun i j ↦ by
          by_cases hi : i = a
          · rw [hi]; simp only [↓reduceIte]
            by_cases hj : j = b
            · rw [hj, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hab, haγ, hbγ⟩ hc,
                ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, ha, ha, hs, hs]
              simp [hab.ne, hab.ne']; ring
            · simp only [hj, ↓reduceIte]
              split_ifs with h
              · rw [ha, ha, hs, hs]; simp [hab.ne', Ne.symm hj]
              · rfl
          · simp only [hi, ↓reduceIte]
            split_ifs with h
            · rw [ha, ha, hs, hs]
              by_cases haj : a = j
              · rw [haj] at hab; simp [haj, (lt_trans h.1 hab).ne', hab.ne']
              · simp [Ne.symm hi, haj]
            · rfl
        simp_rw [hsng]; simp
      rcases lt_or_gt_of_ne hαβ with hlt | hgt
      · simp only [hlt, ↓reduceIte]; exact hpair_lt hlt hγ.1 hγ.2
      · simp only [hgt.not_gt, ↓reduceIte, secondPartial_comm hcd α β]
        exact hpair_lt hgt hγ.2 hγ.1

private lemma bnRatLegendrePotential_secondPartial_split {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n}
    {hx : Fin n → ℂ} (hhx : hx ∈ bnRatTargetDomain k0 k γ) (α β : Fin n) :
    secondPartial α β (bnRatLegendrePotential k0 k γ) hx =
      (secondPartial α β (bnRatPoly1 k0 k γ) hx + secondPartial α β (bnRatPoly2 k0 k γ) hx) +
        (secondPartial α β (bnRatCothPair k0 k γ) hx +
          (secondPartial α β (bnRatCothDiag (-(2 * bnRatParamSum k0 k / k γ)) (bnRatC1 k0 k γ) γ)
              hx +
            secondPartial α β (bnRatCothDiag (-(4 * bnRatParamSum k0 k / k γ)) (bnRatC2 k0 k γ) γ)
              hx)) := by
  rw [bnRatLegendrePotential_eq_split k0 k γ]
  have h1 : ContDiffAt ℂ 2 (bnRatPoly1 k0 k γ) hx :=
    bnCubic_cd (bnRatMetric k0 k γ γ / 6) γ γ γ hx 2
  have h2 : ContDiffAt ℂ 2 (bnRatPoly2 k0 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ ite_const_cd fun _ ↦ bnCubic_cd (bnRatMetric k0 k i i / 2) i i γ hx 2
  have h3 : ContDiffAt ℂ 2 (bnRatCothPair k0 k γ) hx :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ cothPair_term_cd hhx 2 i j
  have h4 : ContDiffAt ℂ 2
      (bnRatCothDiag (-(2 * bnRatParamSum k0 k / k γ)) (bnRatC1 k0 k γ) γ) hx :=
    ContDiffAt.sum fun i _ ↦ cothDiag_term_cd _ (bnRatC1 k0 k γ) (bnTarget_hw1 hhx) 2 i
  have h5 : ContDiffAt ℂ 2
      (bnRatCothDiag (-(4 * bnRatParamSum k0 k / k γ)) (bnRatC2 k0 k γ) γ) hx :=
    ContDiffAt.sum fun i _ ↦ cothDiag_term_cd _ (bnRatC2 k0 k γ) (bnTarget_hw2 hhx) 2 i
  rw [secondPartial_add (h1.add h2) (h3.add (h4.add h5)),
    secondPartial_add h1 h2, secondPartial_add h3 (h4.add h5), secondPartial_add h4 h5]

/-! ### Theorem 3.3: Legendre Transform Identity and WDVV Invariance -/

private noncomputable def bnRatLTShift (k0 : ℂ) (k : Fin n → ℂ) (γ α β : Fin n) : ℂ :=
  if α = γ ∧ β = γ then bnRatHessianShift k0 k γ γ γ
  else if α = γ then bnRatHessianShift k0 k γ γ β
  else if β = γ then bnRatHessianShift k0 k γ α γ
  else if α = β then
    bnRatHessianShift k0 k γ α α -
      ∑ j : Fin n, if α < j ∧ j ≠ γ then 2 * k α * k j * Real.pi * Complex.I else 0
  else 0

private lemma bnRatLTShift_gamma_right (k0 : ℂ) (k : Fin n → ℂ) (γ α : Fin n) :
    bnRatLTShift k0 k γ α γ = bnRatHessianShift k0 k γ α γ := by
  by_cases hα : α = γ <;> simp [bnRatLTShift, hα]

private lemma bnRatLegendrePotential_secondPartial_gamma_case {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (β : Fin n) :
    secondPartial γ β (bnRatLegendrePotential k0 k γ) (bnRatTransform k0 k γ x) =
      secondPartial γ β (bnRatPotential k0 k) x + bnRatLTShift k0 k γ γ β := by
  have hhx := bnRatTransform_mapsTo hk hK hx
  rw [bnRatLegendrePotential_secondPartial_split hhx γ β, secondPartial_bnPoly1,
    secondPartial_bnPoly2, secondPartial_bnCothPair hk hK hhx,
    secondPartial_bnCothDiag _ _ (bnTarget_hw1 hhx),
    secondPartial_bnCothDiag _ _ (bnTarget_hw2 hhx), bnRatLTShift]
  by_cases hβ : β = γ
  · rw [hβ]; simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false, or_self,
      bnRatMetric_apply, add_zero]
    linear_combination -bnRatPotential_secondPartial_gamma_exact hK hx γ
  · simp only [hβ, and_false, ↓reduceIte, true_or, ne_eq, not_true_eq_false,
      bnRatMetric_apply, add_zero, zero_add]
    linear_combination -bnRatPotential_secondPartial_gamma_exact hK hx β

private lemma bnRatLegendrePotential_secondPartial_eq {k0 : ℂ} {k : Fin n → ℂ} {γ : Fin n}
    (hk : k γ ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) {x : Fin n → ℂ} (hx : x ∈ bnRatDomain γ)
    (α β : Fin n) :
    secondPartial α β (bnRatLegendrePotential k0 k γ) (bnRatTransform k0 k γ x) =
      secondPartial α β (bnRatPotential k0 k) x + bnRatLTShift k0 k γ α β := by
  have hhx := bnRatTransform_mapsTo hk hK hx
  by_cases hα : α = γ
  · subst hα; exact bnRatLegendrePotential_secondPartial_gamma_case hk hK hx β
  · by_cases hβ : β = γ
    · rw [hβ, secondPartial_comm ((contDiffOn_bnRatLegendrePotential k0 k γ (m := 2) _
            hhx).contDiffAt ((isOpen_bnRatTargetDomain k0 k γ).mem_nhds hhx)) α γ,
        secondPartial_comm ((contDiffOn_bnRatPotential (k0 := k0) (k := k) (γ := γ)).contDiffAt
            ((isOpen_bnRatDomain γ).mem_nhds hx)) α γ,
        bnRatLTShift_gamma_right, bnRatHessianShift_symm,
        ← show bnRatLTShift k0 k γ γ α = bnRatHessianShift k0 k γ γ α by simp [bnRatLTShift, hα]]
      exact bnRatLegendrePotential_secondPartial_gamma_case hk hK hx α
    · by_cases hαβ : α = β
      · subst hαβ
        have hlem := bnRatPotential_secondPartial_diag_ne_exact hk hK hα hx
        dsimp only at hlem
        rw [bnRatLegendrePotential_secondPartial_split hhx α α, secondPartial_bnPoly1,
          secondPartial_bnPoly2, secondPartial_bnCothPair hk hK hhx,
          secondPartial_bnCothDiag _ _ (bnTarget_hw1 hhx),
          secondPartial_bnCothDiag _ _ (bnTarget_hw2 hhx)]
        simp only [hα, and_self, ↓reduceIte, ne_eq, not_false_eq_true, or_self,
          bnRatMetric_apply, zero_add, bnRatLTShift]
        set hx_hat := bnRatTransform k0 k γ x
        set K := bnRatParamSum k0 k
        have hdiag_coth :
            bnRatC1 k0 k γ α * ((-(2 * K / k γ)) ^ 3 * hx_hat α +
                2 * (-(2 * K / k γ)) ^ 2 *
                  Complex.log (1 - Complex.exp (- -(2 * K / k γ) * hx_hat α))) +
              bnRatC2 k0 k γ α * ((-(4 * K / k γ)) ^ 3 * hx_hat α +
                2 * (-(4 * K / k γ)) ^ 2 *
                  Complex.log (1 - Complex.exp (- -(4 * K / k γ) * hx_hat α))) =
            4 * k α * K / k γ * (K - k0 - 2 * k α) * hx_hat α +
              4 * k α * (k0 + K) * Complex.log (1 - Complex.exp (2 * K * hx_hat α / k γ)) +
              4 * k α * (k α - K) * Complex.log (1 - Complex.exp (4 * K * hx_hat α / k γ)) := by
          simp only [bnRatC1, bnRatC2]
          rw [show - -(2 * K / k γ) * hx_hat α = 2 * K * hx_hat α / k γ by ring,
            show - -(4 * K / k γ) * hx_hat α = 4 * K * hx_hat α / k γ by ring,
            show bnRatParamSum k0 k = K from rfl]
          generalize Complex.log (1 - Complex.exp (2 * K * hx_hat α / k γ)) = L2
          generalize Complex.log (1 - Complex.exp (4 * K * hx_hat α / k γ)) = L4
          have hK_ne : K ≠ 0 := hK
          field_simp [hk, hK_ne]; ring
        have hflip : ∀ j : Fin n, (if α < j ∧ j ≠ γ then
            2 * k α * k j * (-(K / k γ) * (hx_hat α + hx_hat j) +
              Complex.log (1 - Complex.exp (2 * K * (hx_hat α + hx_hat j) / k γ))) +
            2 * k α * k j * (-(K / k γ) * (hx_hat α - hx_hat j) +
              Complex.log (1 - Complex.exp (2 * K * (hx_hat α - hx_hat j) / k γ))) else 0) =
            (if α < j ∧ j ≠ γ then 2 * k α * k j *
              (Complex.log (1 - Complex.exp (2 * K * (hx_hat j - hx_hat α) / k γ)) +
                Complex.log (1 - Complex.exp (2 * K * (hx_hat j + hx_hat α) / k γ)) -
                2 * K / k γ * hx_hat j) else 0) -
              if α < j ∧ j ≠ γ then 2 * k α * k j * Real.pi * Complex.I else 0 := fun j ↦ by
          split_ifs with hj
          · have hfl := bnRat_log_flip hk hK hj.1 hα hj.2 hx; dsimp only at hfl
            rw [show 2 * K * (hx_hat α - hx_hat j) / k γ =
                2 * (K / k γ * hx_hat α - K / k γ * hx_hat j) by ring,
              show 2 * K * (hx_hat j - hx_hat α) / k γ =
                2 * (K / k γ * hx_hat j - K / k γ * hx_hat α) by ring]
            dsimp only [K, hx_hat] at hfl ⊢
            rw [add_comm (bnRatTransform k0 k γ x α) (bnRatTransform k0 k γ x j)]
            linear_combination 2 * k α * k j * hfl
          · ring
        have hmerge : (∑ j : Fin n, if α < j ∧ j ≠ γ then 2 * k α * k j *
              (Complex.log (1 - Complex.exp (2 * K * (hx_hat j - hx_hat α) / k γ)) +
                Complex.log (1 - Complex.exp (2 * K * (hx_hat j + hx_hat α) / k γ)) -
                2 * K / k γ * hx_hat j) else 0) +
            (∑ i : Fin n, if i < α ∧ i ≠ γ then
              2 * k i * k α * (-(K / k γ) * (hx_hat i + hx_hat α) +
                Complex.log (1 - Complex.exp (2 * K * (hx_hat i + hx_hat α) / k γ))) +
              2 * k i * k α * (-(K / k γ) * (hx_hat i - hx_hat α) +
                Complex.log (1 - Complex.exp (2 * K * (hx_hat i - hx_hat α) / k γ))) else 0) =
            2 * k α * ∑ i : Fin n, if i = α ∨ i = γ then 0 else
              k i * (Complex.log (1 - Complex.exp (2 * K * (hx_hat i - hx_hat α) / k γ)) +
                Complex.log (1 - Complex.exp (2 * K * (hx_hat i + hx_hat α) / k γ)) -
                2 * K / k γ * hx_hat i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = α ∨ i = γ
          · rcases hi with rfl | rfl <;> simp [hα]
          · push Not at hi; rcases lt_or_gt_of_ne hi.1 with hlt | hgt
            · simp [hlt, hlt.not_gt, hi.1, hi.2]; ring
            · simp [hgt, hgt.not_gt, hi.1, hi.2]; ring
        simp_rw [hflip]
        rw [Finset.sum_sub_distrib, sub_add_eq_add_sub, hmerge, hdiag_coth, eq_sub_of_add_eq hlem]
        ring
      · have hlem := bnRatPotential_secondPartial_offdiag_exact hk hK hα hβ hαβ hx
        dsimp only at hlem
        rw [bnRatLegendrePotential_secondPartial_split hhx α β, secondPartial_bnPoly1,
          secondPartial_bnPoly2, secondPartial_bnCothPair hk hK hhx,
          secondPartial_bnCothDiag _ _ (bnTarget_hw1 hhx),
          secondPartial_bnCothDiag _ _ (bnTarget_hw2 hhx)]
        simp only [hα, hβ, hαβ, and_self, false_and, or_self, ↓reduceIte,
          bnRatLTShift, add_zero, zero_add]
        rcases lt_or_gt_of_ne hαβ with h1 | h2
        · simp only [h1, h1.not_gt, ↓reduceIte] at hlem ⊢; rw [hlem]; ring
        · simp only [h2.not_gt, h2, ↓reduceIte] at hlem ⊢
          set hx_hat := bnRatTransform k0 k γ x; set K := bnRatParamSum k0 k
          have hfl := bnRat_log_flip hk hK h2 hβ hα hx; dsimp only at hfl
          rw [show 2 * K * (hx_hat β - hx_hat α) / k γ =
              2 * (K / k γ * hx_hat β - K / k γ * hx_hat α) by ring,
            add_comm (hx_hat β) (hx_hat α)]
          rw [show 2 * K * (hx_hat α - hx_hat β) / k γ =
              2 * (K / k γ * hx_hat α - K / k γ * hx_hat β) by ring] at hlem
          linear_combination -hlem - 2 * k α * k β * hfl

/-- Legendre transform identity for the $B_n$ rational prepotential:
`bnRatLegendrePotential k0 k γ` is the Legendre transform of `bnRatPotential k0 k` under
`bnRatTransform k0 k γ` modulo quadratic terms and coordinate shifts. -/
theorem isLegendreTransformModQuadOn_bnRat {k0 : ℂ} {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : bnRatParamSum k0 k ≠ 0) (γ : Fin n) :
    IsLegendreTransformModQuadOn γ (bnRatMetric k0 k) (bnRatPotential k0 k)
      (bnRatLegendrePotential k0 k γ) (bnRatTransform k0 k γ)
      (bnRatDomain γ) (bnRatTargetDomain k0 k γ) := by
  refine (isLegendreTransformModQuadOn_def _ _ _ _ _ _ _).mpr
    ⟨isOpen_bnRatDomain γ, isOpen_bnRatTargetDomain k0 k γ,
      contDiffOn_bnRatPotential (k0 := k0) (k := k) (γ := γ) (m := 3),
      contDiffOn_bnRatLegendrePotential k0 k γ (m := 3),
      isUnit_bnRatMetric_det hk hK, bnRatTransform_mapsTo (hk γ) hK,
      differentiableOn_bnRatTransform,
      fun _ hx ↦ isUnit_fderiv_bnRatTransform_det hk hK hx,
      fun α ↦ bnRatLTShift k0 k γ α γ, Matrix.of (bnRatLTShift k0 k γ),
      fun _ hx α ↦ by
        dsimp only; rw [bnRatLTShift_gamma_right]
        exact bnRatMetric_mulVec_bnRatTransform hK hx α,
      fun _ hx α β ↦ bnRatLegendrePotential_secondPartial_eq (hk γ) hK hx α β⟩

/-- WDVV invariance for the $B_n$ rational Legendre transform: if `bnRatPotential k0 k` satisfies
the generalized WDVV equations on `bnRatDomain γ`, then `bnRatLegendrePotential k0 k γ` satisfies
them on the transformed image `bnRatTransform k0 k γ '' bnRatDomain γ`. -/
theorem satisfiesWDVVOn_bnRatLegendrePotential_of_bnRat {k0 : ℂ} {k : Fin n → ℂ}
    (hk : ∀ i, k i ≠ 0) (hK : bnRatParamSum k0 k ≠ 0) (γ : Fin n)
    (hWDVV : SatisfiesWDVVOn (bnRatPotential k0 k) (bnRatMetric k0 k) (bnRatDomain γ)) :
    SatisfiesWDVVOn (bnRatLegendrePotential k0 k γ) (bnRatMetric k0 k)
      (bnRatTransform k0 k γ '' bnRatDomain γ) :=
  satisfiesWDVVOn_of_isLegendreTransformModQuadOn (isLegendreTransformModQuadOn_bnRat hk hK γ)
    (Set.surjOn_image _ _) hWDVV

end TypeBRationalTransform

end Papers.arxiv_2407_20349
