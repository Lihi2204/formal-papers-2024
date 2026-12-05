module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Lagrangian
public import Papers.arxiv_2410_24109.TwoQBall

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Small-Amplitude Asymptotics of the Two-$Q$-Ball Solution

Small-amplitude ($\lambda_1 = \varepsilon c_1$, $\lambda_2 = \varepsilon c_2$, $\varepsilon \to 0$)
asymptotics for `twoQBall`, its first partial derivatives and Lorentzian gradient defects, and the
bridge `rgResidual_isBigO_of_csgResidual` from complex sine-Gordon solutions to
$\mathcal{O}(\varepsilon^4)$ residuals of the universal RG $Q$-ball PDE in `arXiv:2410.24109v1`,
under standard Lean axioms.

## Main declarations

* `twoQBall_contDiff_eventually`, `twoQBall_contDiffAt_eventually`: smoothness near
  $\varepsilon = 0$ for $c_1 \neq c_2$.
* `twoQBall_isBigO`, `twoQBall_leading_asymptotic`: $\mathcal{O}(\varepsilon)$ bound and leading
  expansion
  $-\mathrm{i}(c_1 + c_2)\varepsilon\,\mathrm{e}^{\mathrm{i}t} + \mathcal{O}(\varepsilon^3)$
  for $c_1 \neq c_2$.
* `partialFst_twoQBall_sub_I_mul_isBigO`, `partialSnd_twoQBall_isBigO`:
  $(\partial_t - \mathrm{i})\Psi_{12} = \mathcal{O}(\varepsilon^3)$ and
  $\partial_x \Psi_{12} = \mathcal{O}(\varepsilon^3)$ for $c_1 \neq c_2$.
* `minkowskiGradSq_add_sq_twoQBall_isBigO`, `minkowskiNormGradSq_sub_normSq_twoQBall_isBigO`:
  $\mathcal{O}(\varepsilon^4)$ Lorentzian gradient defects for `twoQBall` when $c_1 \neq c_2$.
* `rgResidual_isBigO_of_csgResidual`: algebraic bridge yielding `rgResidual = O(ε^4)` from
  `csgResidual = 0` and the complex Lorentzian gradient defect.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section IV (`\label{sec:IV}`, lines 372–395).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### 1. General Asymptotic and Elementary Function Helpers -/

section Helpers

private lemma isBigO_const_one {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    (c : E) : (fun _ : α ↦ c) =O[l] fun _ : α ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_const c one_ne_zero l

private lemma isBigO_pow_le {k n : ℕ} (hkn : n ≤ k) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg ε) hε.le hkn

private lemma isBigO_pow_one (k : ℕ) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
  simpa using isBigO_pow_le (Nat.zero_le k)

private lemma isBigO_pow_to_id {k : ℕ} (hk : 1 ≤ k) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := by
  simpa using isBigO_pow_le hk

private lemma isBigO_ofReal {α : Type*} {l : Filter α} {f g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x : ℂ)) =O[l] g :=
  (Asymptotics.isBigO_of_le l fun x ↦ by simp).trans h

private lemma isBigO_conj {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ starRingEnd ℂ (f x)) =O[l] g :=
  (Asymptotics.isBigO_of_le l fun x ↦ by simp).trans h

private lemma isBigO_mul_const_left {E : Type*} [NormedRing E] {l : Filter ℝ}
    {f : ℝ → E} {g : ℝ → ℝ} (h : f =O[l] g) (c : E) : (fun ε ↦ f ε * c) =O[l] g :=
  (h.mul (isBigO_const_one c)).congr_right fun _ ↦ mul_one _

private lemma isBigO_eps_mul (c : ℝ) :
    (fun ε : ℝ ↦ ε * c) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
  isBigO_mul_const_left (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)) c

private lemma isBigO_eps_mul_eps (c₁ c₂ : ℝ) :
    (fun ε : ℝ ↦ (ε * c₁) * (ε * c₂)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
  ((isBigO_pow_le (k := 2) le_rfl).const_mul_left (c₁ * c₂)).congr_left fun _ ↦ by ring

private lemma isBigO_sinh_mul (a : ℝ) :
    (fun ε : ℝ ↦ Real.sinh (ε * a)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := by
  simpa using (((Real.hasDerivAt_sinh (0 * a)).comp 0
    ((hasDerivAt_id 0).mul_const a)).differentiableAt).isBigO_sub

private lemma isBigO_sinh_mul' (c x : ℝ) :
    (fun ε : ℝ ↦ Real.sinh (ε * c * x)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε := by
  simpa [mul_assoc] using isBigO_sinh_mul (c * x)

private lemma isBigO_cosh_sub_one' (c x : ℝ) :
    (fun ε : ℝ ↦ Real.cosh (ε * c * x) - 1) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  refine (((isBigO_sinh_mul (c * x / 2)).pow 2).const_mul_left 2).congr_left fun ε ↦ ?_
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
    show ε * c * x = ε * (c * x / 2) + ε * (c * x / 2) by ring, Real.exp_add,
    show -(ε * (c * x / 2) + ε * (c * x / 2)) = -(ε * (c * x / 2)) + -(ε * (c * x / 2)) by ring,
    Real.exp_add, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne']; ring

private lemma isBigO_cosh_one' (c x : ℝ) :
    (fun ε : ℝ ↦ Real.cosh (ε * c * x)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
  simpa using (isBigO_const_one (1 : ℝ)).add ((isBigO_cosh_sub_one' c x).trans (isBigO_pow_one 2))

private lemma isBigO_exp_I_freq (c t : ℝ) :
    (fun ε : ℝ ↦ Complex.exp (Complex.I * (qBallFreq (ε * c) : ℂ) * (t : ℂ))) =O[𝓝 (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) :=
  Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by
    rw [show Complex.I * (qBallFreq (ε * c) : ℂ) * (t : ℂ) =
        ((qBallFreq (ε * c) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]; simp

private lemma isBigO_cos_sub_one_comp {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] g) (hg0 : Tendsto g (𝓝 (0 : ℝ)) (𝓝 0)) :
    (fun ε : ℝ ↦ Real.cos (f ε) - 1) =O[𝓝 (0 : ℝ)] g := by
  have h0 : (fun u : ℝ ↦ Real.cos u - 1) =O[𝓝 (0 : ℝ)] fun u ↦ u := by
    simpa using (Real.hasDerivAt_cos 0).differentiableAt.isBigO_sub
  exact (h0.comp_tendsto (by simpa using hf.trans_tendsto hg0)).trans hf

private lemma isBigO_cexp_I_sub_one_comp {f g : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] g) (hg0 : Tendsto g (𝓝 (0 : ℝ)) (𝓝 0)) :
    (fun ε : ℝ ↦ Complex.exp (Complex.I * (f ε : ℂ)) - 1) =O[𝓝 (0 : ℝ)] g := by
  have hd : DifferentiableAt ℝ (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ))) 0 :=
    ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul Complex.I).cexp).differentiableAt
  have h0 : (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)) - 1) =O[𝓝 (0 : ℝ)] fun u ↦ u := by
    simpa using hd.isBigO_sub
  exact (h0.comp_tendsto (by simpa using hf.trans_tendsto hg0)).trans hf

private lemma isBigO_mul_approx {E : Type*} [NormedRing E] {l : Filter ℝ}
    {A A₀ B B₀ : ℝ → E} {gA rA gB rB r : ℝ → ℝ}
    (hAdiff : (fun ε ↦ A ε - A₀ ε) =O[l] gA) (hA₀ : A₀ =O[l] rA)
    (hBdiff : (fun ε ↦ B ε - B₀ ε) =O[l] gB) (hB : B =O[l] rB)
    (hg1 : (fun ε ↦ gA ε * rB ε) =O[l] r) (hg2 : (fun ε ↦ rA ε * gB ε) =O[l] r) :
    (fun ε ↦ A ε * B ε - A₀ ε * B₀ ε) =O[l] r :=
  (((hAdiff.mul hB).trans hg1).add ((hA₀.mul hBdiff).trans hg2)).congr_left fun _ ↦ by noncomm_ring

private lemma isBigO_div_of_sq_lower {f : ℝ → ℂ} {d : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hc : 0 < c) (hf : f =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ (k + 2))
    (hd : ∀ᶠ ε in 𝓝 (0 : ℝ), c * ε ^ 2 ≤ d ε) :
    (fun ε ↦ f ε / (d ε : ℂ)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ k := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound (max C 0 / c) ?_
  filter_upwards [hC, hd] with ε hε hdε
  rw [Real.norm_eq_abs, abs_pow] at hε
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  by_cases h0 : ε = 0
  · subst h0; simp only [abs_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, norm_le_zero_iff] at hε
    simp only [hε, norm_zero, zero_div, abs_zero]; positivity
  · have hd_pos : 0 < d ε := lt_of_lt_of_le (mul_pos hc (sq_pos_of_ne_zero h0)) hdε
    rw [abs_of_pos hd_pos]
    have hnum : ‖f ε‖ ≤ max C 0 * |ε| ^ (k + 2) :=
      hε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (abs_nonneg ε) _))
    refine (div_le_div₀ (by positivity) hnum (mul_pos hc (sq_pos_of_ne_zero h0)) hdε).trans_eq ?_
    rw [pow_add, ← sq_abs ε]; field_simp [hc.ne', abs_ne_zero.mpr h0]

end Helpers

/-! ### 2. Small-Amplitude Expansions of `qBallFreq`, `ClearedNum`, and `ClearedDen` -/

section ClearedAsymptotics

private lemma eventually_abs_mul_lt_one (c : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε * c| < 1 :=
  (by simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const c).abs :
    Tendsto (fun ε : ℝ ↦ |ε * c|) (𝓝 (0 : ℝ)) (𝓝 0)).eventually (Iio_mem_nhds one_pos)

private lemma sq_le_one_of_abs_lt_one {x : ℝ} (h : |x| < 1) : x ^ 2 ≤ 1 := by
  nlinarith [abs_lt.mp h]

private lemma qBallFreq_sub_one_isBigO (c : ℝ) :
    (fun ε : ℝ ↦ qBallFreq (ε * c) - 1) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (c ^ 2) ?_
  filter_upwards [eventually_abs_mul_lt_one c] with ε hε
  have hpos : 0 < 1 + qBallFreq (ε * c) := by linarith [qBallFreq_nonneg (ε * c)]
  have heq : qBallFreq (ε * c) - 1 = -((ε * c) ^ 2) / (1 + qBallFreq (ε * c)) := by
    rw [eq_div_iff hpos.ne']; linear_combination qBallFreq_sq (sq_le_one_of_abs_lt_one hε)
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
    abs_of_pos hpos, abs_of_nonneg (sq_nonneg ε)]
  exact (div_le_self (sq_nonneg _) (by linarith [qBallFreq_nonneg (ε * c)])).trans_eq (by ring)

private lemma qBallFreq_sub_quad_isBigO (c : ℝ) :
    (fun ε : ℝ ↦ qBallFreq (ε * c) - (1 - c ^ 2 / 2 * ε ^ 2)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (c ^ 4 / 2) ?_
  filter_upwards [eventually_abs_mul_lt_one c] with ε hε
  have hpos : 0 < 1 + qBallFreq (ε * c) := by linarith [qBallFreq_nonneg (ε * c)]
  have hden_pos : 0 < 2 * (1 + qBallFreq (ε * c)) ^ 2 := mul_pos two_pos (sq_pos_of_pos hpos)
  have hquad : qBallFreq (ε * c) - (1 - c ^ 2 / 2 * ε ^ 2) =
      -((ε * c) ^ 4) / (2 * (1 + qBallFreq (ε * c)) ^ 2) := by
    rw [eq_div_iff hden_pos.ne']
    linear_combination (2 * (1 + qBallFreq (ε * c)) + (ε * c) ^ 2) *
      qBallFreq_sq (sq_le_one_of_abs_lt_one hε)
  have hpow4 : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
    simpa [show x ^ 4 = (x ^ 2) ^ 2 by ring] using sq_nonneg (x ^ 2)
  rw [hquad, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (hpow4 _),
    abs_of_pos hden_pos, abs_of_nonneg (hpow4 ε)]
  have hle : 2 ≤ 2 * (1 + qBallFreq (ε * c)) ^ 2 := by
    have : 1 ≤ 1 + qBallFreq (ε * c) := by linarith [qBallFreq_nonneg (ε * c)]
    nlinarith
  exact (div_le_div_of_nonneg_left (hpow4 _) two_pos hle).trans_eq (by ring)

private lemma qBallFreq_sub_isBigO (c₁ c₂ : ℝ) :
    (fun ε : ℝ ↦ qBallFreq (ε * c₁) - qBallFreq (ε * c₂)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
  ((qBallFreq_sub_one_isBigO c₁).sub (qBallFreq_sub_one_isBigO c₂)).congr_left fun _ ↦ by ring

private lemma qBallFreq_sub_leading_isBigO (c₁ c₂ : ℝ) :
    (fun ε : ℝ ↦ (qBallFreq (ε * c₁) - qBallFreq (ε * c₂)) -
      (-(c₁ ^ 2 - c₂ ^ 2) / 2 * ε ^ 2)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
  ((qBallFreq_sub_quad_isBigO c₁).sub (qBallFreq_sub_quad_isBigO c₂)).congr_left fun _ ↦ by ring

private lemma one_sub_qBallFreq_mul_isBigO (c₁ c₂ : ℝ) :
    (fun ε : ℝ ↦ 1 - qBallFreq (ε * c₁) * qBallFreq (ε * c₂)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 2 := by
  have h2 : (fun ε ↦ 1 + (qBallFreq (ε * c₁) - 1)) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    (isBigO_const_one (1 : ℝ)).add ((qBallFreq_sub_one_isBigO c₁).trans (isBigO_pow_one 2))
  exact ((qBallFreq_sub_one_isBigO c₁).neg_left.sub
    ((h2.mul (qBallFreq_sub_one_isBigO c₂)).congr_right fun _ ↦ one_mul _)).congr_left
    fun _ ↦ by ring

private lemma one_sub_qBallFreq_mul_leading_isBigO (c₁ c₂ : ℝ) :
    (fun ε : ℝ ↦ (1 - qBallFreq (ε * c₁) * qBallFreq (ε * c₂)) -
      (c₁ ^ 2 + c₂ ^ 2) / 2 * ε ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
  (((qBallFreq_sub_quad_isBigO c₁).neg_left.sub (qBallFreq_sub_quad_isBigO c₂)).sub
    (((qBallFreq_sub_one_isBigO c₁).mul (qBallFreq_sub_one_isBigO c₂)).congr_right
      fun _ ↦ by ring)).congr_left fun _ ↦ by ring

private lemma twoQBallClearedDen_leading_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ twoQBallClearedDen (ε * c₁) (ε * c₂) p -
      (c₁ - c₂) ^ 2 / 2 * ε ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 := by
  have hcc : (fun ε : ℝ ↦ Real.cosh (ε * c₁ * p.2) * Real.cosh (ε * c₂ * p.2) - 1) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 2 :=
    (isBigO_mul_approx (isBigO_cosh_sub_one' c₁ p.2) (isBigO_const_one (1 : ℝ))
      (isBigO_cosh_sub_one' c₂ p.2) (isBigO_cosh_one' c₂ p.2)
      (by simpa using isBigO_pow_le (k := 2) le_rfl)
      (by simpa using isBigO_pow_le (k := 2) le_rfl)).congr_left fun _ ↦ by ring
  have hcc1 : (fun ε : ℝ ↦ Real.cosh (ε * c₁ * p.2) * Real.cosh (ε * c₂ * p.2)) =O[𝓝 (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) :=
    ((isBigO_cosh_one' c₁ p.2).mul (isBigO_cosh_one' c₂ p.2)).congr_right fun _ ↦ one_mul _
  have hterm1 : (fun ε : ℝ ↦ (1 - qBallFreq (ε * c₁) * qBallFreq (ε * c₂)) *
        Real.cosh (ε * c₁ * p.2) * Real.cosh (ε * c₂ * p.2) -
      (c₁ ^ 2 + c₂ ^ 2) / 2 * ε ^ 2) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
    (isBigO_mul_approx (one_sub_qBallFreq_mul_leading_isBigO c₁ c₂)
      ((isBigO_pow_le (k := 2) le_rfl).const_mul_left ((c₁ ^ 2 + c₂ ^ 2) / 2)) hcc hcc1
      (by simpa using isBigO_pow_le (k := 4) le_rfl)
      (by simpa [show ∀ ε : ℝ, ε ^ 2 * ε ^ 2 = ε ^ 4 from fun ε ↦ by ring] using
        isBigO_pow_le (k := 4) le_rfl)).congr_left fun _ ↦ by ring
  have hss : (fun ε : ℝ ↦ Real.sinh (ε * c₁ * p.2) * Real.sinh (ε * c₂ * p.2)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 2 := by
    simpa [sq] using (isBigO_sinh_mul' c₁ p.2).mul (isBigO_sinh_mul' c₂ p.2)
  have hcos : (fun ε : ℝ ↦ Real.cos (p.1 * (qBallFreq (ε * c₁) - qBallFreq (ε * c₂))) - 1) =O[𝓝 0]
      fun ε : ℝ ↦ ε ^ 2 :=
    isBigO_cos_sub_one_comp ((qBallFreq_sub_isBigO c₁ c₂).const_mul_left p.1)
      (by simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).pow 2)
  have hterm2 : (fun ε : ℝ ↦ (ε * c₁) * (ε * c₂) *
      (Real.sinh (ε * c₁ * p.2) * Real.sinh (ε * c₂ * p.2) +
        (Real.cos (p.1 * (qBallFreq (ε * c₁) - qBallFreq (ε * c₂))) - 1))) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
    simpa [show ∀ ε : ℝ, ε ^ 2 * ε ^ 2 = ε ^ 4 from fun ε ↦ by ring] using
      (isBigO_eps_mul_eps c₁ c₂).mul (hss.add hcos)
  exact (hterm1.sub hterm2).congr_left fun ε ↦ by rw [twoQBallClearedDen_def]; ring

private lemma twoQBallClearedDen_eventually_ge {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), (c₁ - c₂) ^ 2 / 4 * ε ^ 2 ≤ twoQBallClearedDen (ε * c₁) (ε * c₂) p := by
  obtain ⟨C, hC⟩ := (twoQBallClearedDen_leading_isBigO c₁ c₂ p).bound
  have ha : 0 < (c₁ - c₂) ^ 2 / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
  have hlim : Tendsto (fun ε : ℝ ↦ max C 0 * ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).pow 2).const_mul (max C 0)
  filter_upwards [hC, hlim.eventually (Iic_mem_nhds ha)] with ε hε hs
  have hpow4 : 0 ≤ ε ^ 4 := by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]; exact sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow4] at hε
  have hbound := (abs_le.mp (hε.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow4))).1
  have hmul : max C 0 * ε ^ 4 ≤ (c₁ - c₂) ^ 2 / 4 * ε ^ 2 :=
    (show max C 0 * ε ^ 4 = (max C 0 * ε ^ 2) * ε ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right hs (sq_nonneg ε))
  linarith

private lemma isBigO_clearedTerm (c₁ c₂ t x : ℝ) :
    (fun ε : ℝ ↦ ((ε * c₁ * Real.cosh (ε * c₂ * x) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (qBallFreq (ε * c₁) : ℂ) * (t : ℂ))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
  ((isBigO_ofReal (((isBigO_eps_mul c₁).mul (isBigO_cosh_one' c₂ x)).congr_right
    fun _ ↦ mul_one _)).mul (isBigO_exp_I_freq c₁ t)).congr_right fun _ ↦ mul_one _

private lemma isBigO_clearedTerm_leading (c₁ c₂ t x : ℝ) :
    (fun ε : ℝ ↦ ((ε * c₁ * Real.cosh (ε * c₂ * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (qBallFreq (ε * c₁) : ℂ) * (t : ℂ)) -
      (c₁ : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (t : ℂ))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 := by
  have hexp_diff := isBigO_cexp_I_sub_one_comp
    (isBigO_mul_const_left (qBallFreq_sub_one_isBigO c₁) t)
    (by simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).pow 2)
  have hexp1 : (fun ε : ℝ ↦ Complex.exp (Complex.I * (((qBallFreq (ε * c₁) - 1) * t : ℝ) : ℂ)))
      =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]; simp
  have hinner : (fun ε : ℝ ↦ (Real.cosh (ε * c₂ * x) : ℂ) *
      Complex.exp (Complex.I * (((qBallFreq (ε * c₁) - 1) * t : ℝ) : ℂ)) - 1) =O[𝓝 0]
      fun ε ↦ ε ^ 2 :=
    ((((isBigO_ofReal (isBigO_cosh_sub_one' c₂ x)).mul hexp1).congr_right
      fun _ ↦ mul_one _).add hexp_diff).congr_left
      fun _ ↦ by simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hpre := isBigO_mul_const_left ((isBigO_ofReal
    (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0))).const_mul_left (c₁ : ℂ))
    (Complex.exp (Complex.I * (t : ℂ)))
  refine ((hpre.mul hinner).congr_right fun _ ↦ by ring).congr_left fun ε ↦ ?_
  have hs : Complex.exp (Complex.I * (qBallFreq (ε * c₁) : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * (((qBallFreq (ε * c₁) - 1) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hs]; simp only [Complex.ofReal_mul]; ring

private lemma twoQBallClearedNum_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ twoQBallClearedNum (ε * c₁) (ε * c₂) p) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 :=
  ((((isBigO_ofReal (qBallFreq_sub_isBigO c₁ c₂)).const_mul_left Complex.I).mul
    ((isBigO_clearedTerm c₁ c₂ p.1 p.2).sub (isBigO_clearedTerm c₂ c₁ p.1 p.2))).congr_right
    fun _ ↦ by ring).congr_left fun ε ↦ (twoQBallClearedNum_def (ε * c₁) (ε * c₂) p).symm

private lemma twoQBallClearedNum_leading_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ twoQBallClearedNum (ε * c₁) (ε * c₂) p -
      (-Complex.I * ((c₁ + c₂ : ℝ) : ℂ) * (((c₁ - c₂) ^ 2 / 2 : ℝ) : ℂ) *
        (ε : ℂ) ^ 3 * Complex.exp (Complex.I * (p.1 : ℂ)))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 5 := by
  let A : ℝ → ℂ := fun ε ↦ Complex.I * ((qBallFreq (ε * c₁) - qBallFreq (ε * c₂) : ℝ) : ℂ)
  let A₀ : ℝ → ℂ := fun ε ↦ Complex.I * ((-(c₁ ^ 2 - c₂ ^ 2) / 2 * ε ^ 2 : ℝ) : ℂ)
  let B : ℝ → ℂ := fun ε ↦
    ((ε * c₁ * Real.cosh (ε * c₂ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (qBallFreq (ε * c₁) : ℂ) * (p.1 : ℂ)) -
      ((ε * c₂ * Real.cosh (ε * c₁ * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (qBallFreq (ε * c₂) : ℂ) * (p.1 : ℂ))
  let B₀ : ℝ → ℂ := fun ε ↦ ((c₁ - c₂ : ℝ) : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))
  have hAdiff : (fun ε ↦ A ε - A₀ ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 4 :=
    ((isBigO_ofReal (qBallFreq_sub_leading_isBigO c₁ c₂)).const_mul_left Complex.I).congr_left
      fun _ ↦ by simp only [A, A₀]; push_cast; ring
  have hA₀ : A₀ =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
    ((isBigO_ofReal (isBigO_pow_le (k := 2) le_rfl)).const_mul_left
      (Complex.I * ((-(c₁ ^ 2 - c₂ ^ 2) / 2 : ℝ) : ℂ))).congr_left
      fun _ ↦ by simp only [A₀]; push_cast; ring
  have hBdiff : (fun ε ↦ B ε - B₀ ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 3 :=
    ((isBigO_clearedTerm_leading c₁ c₂ p.1 p.2).sub
      (isBigO_clearedTerm_leading c₂ c₁ p.1 p.2)).congr_left
      fun _ ↦ by simp only [B, B₀, Complex.ofReal_sub]; ring
  refine (isBigO_mul_approx hAdiff hA₀ hBdiff
    ((isBigO_clearedTerm c₁ c₂ p.1 p.2).sub (isBigO_clearedTerm c₂ c₁ p.1 p.2))
    (by simpa [show ∀ ε : ℝ, ε ^ 4 * ε = ε ^ 5 from fun ε ↦ by ring] using
      isBigO_pow_le (k := 5) le_rfl)
    (by simpa [show ∀ ε : ℝ, ε ^ 2 * ε ^ 3 = ε ^ 5 from fun ε ↦ by ring] using
      isBigO_pow_le (k := 5) le_rfl)).congr_left fun ε ↦ ?_
  rw [twoQBallClearedNum_def]
  simp only [A, A₀, B, B₀, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

end ClearedAsymptotics

/-! ### 3. Partial Derivative Identities and Derivative Asymptotics -/

section DerivativeAsymptotics

private lemma hasDerivAt_cosh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cosh (a * y)) (Real.sinh (a * x) * a) x := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cosh (a * x)).comp x ((hasDerivAt_id' x).const_mul a)

private lemma hasDerivAt_sinh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (a * y)) (Real.cosh (a * x) * a) x := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sinh (a * x)).comp x ((hasDerivAt_id' x).const_mul a)

private lemma hasDerivAt_cexp_I_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * w * (s : ℂ)))
      (Complex.I * w * Complex.exp (Complex.I * w * (t : ℂ))) t := by
  simpa [mul_comm, mul_assoc] using
    ((hasDerivAt_id' t).ofReal_comp.const_mul (Complex.I * w)).cexp

private lemma partialFst_twoQBallClearedNum_sub_I_mul (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialFst (twoQBallClearedNum lam₁ lam₂) p - Complex.I * twoQBallClearedNum lam₁ lam₂ p =
      -((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) *
        (((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ) * ((qBallFreq lam₁ - 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ) * ((qBallFreq lam₂ - 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  let ω₁ : ℂ := (qBallFreq lam₁ : ℂ); let ω₂ : ℂ := (qBallFreq lam₂ : ℂ)
  let k : ℂ := Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ)
  let a₁ : ℂ := ((lam₁ * Real.cosh (lam₂ * p.2) : ℝ) : ℂ)
  let a₂ : ℂ := ((lam₂ * Real.cosh (lam₁ * p.2) : ℝ) : ℂ)
  let e₁ : ℂ := Complex.exp (Complex.I * ω₁ * (p.1 : ℂ))
  let e₂ : ℂ := Complex.exp (Complex.I * ω₂ * (p.1 : ℂ))
  have htot : HasDerivAt (fun t : ℝ ↦ twoQBallClearedNum lam₁ lam₂ (t, p.2))
      (k * (a₁ * (Complex.I * ω₁ * e₁) - a₂ * (Complex.I * ω₂ * e₂))) p.1 := by
    rw [show (fun t : ℝ ↦ twoQBallClearedNum lam₁ lam₂ (t, p.2)) = fun t : ℝ ↦ k *
        (a₁ * Complex.exp (Complex.I * ω₁ * (t : ℂ)) -
          a₂ * Complex.exp (Complex.I * ω₂ * (t : ℂ))) from
      funext fun t ↦ twoQBallClearedNum_apply lam₁ lam₂ t p.2]
    exact (((hasDerivAt_cexp_I_mul ω₁ p.1).const_mul a₁).sub
      ((hasDerivAt_cexp_I_mul ω₂ p.1).const_mul a₂)).const_mul k
  rw [partialFst_def, htot.deriv, twoQBallClearedNum_def]
  change k * (a₁ * (Complex.I * ω₁ * e₁) - a₂ * (Complex.I * ω₂ * e₂)) -
    Complex.I * (k * (a₁ * e₁ - a₂ * e₂)) = _
  simp only [k, ω₁, ω₂, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination ((qBallFreq lam₁ : ℂ) - (qBallFreq lam₂ : ℂ)) *
    (a₁ * ((qBallFreq lam₁ : ℂ) - 1) * e₁ - a₂ * ((qBallFreq lam₂ : ℂ) - 1) * e₂) * Complex.I_sq

private lemma partialSnd_twoQBallClearedNum_eq (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialSnd (twoQBallClearedNum lam₁ lam₂) p =
      Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ) * ((lam₁ * lam₂ : ℝ) : ℂ) *
        ((Real.sinh (lam₂ * p.2) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ)) -
          (Real.sinh (lam₁ * p.2) : ℂ) *
            Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))) := by
  let k : ℂ := Complex.I * ((qBallFreq lam₁ - qBallFreq lam₂ : ℝ) : ℂ)
  let e₁ : ℂ := Complex.exp (Complex.I * (qBallFreq lam₁ : ℂ) * (p.1 : ℂ))
  let e₂ : ℂ := Complex.exp (Complex.I * (qBallFreq lam₂ : ℂ) * (p.1 : ℂ))
  have htot : HasDerivAt (fun y : ℝ ↦ twoQBallClearedNum lam₁ lam₂ (p.1, y))
      (k * (((lam₁ * (Real.sinh (lam₂ * p.2) * lam₂) : ℝ) : ℂ) * e₁ -
        ((lam₂ * (Real.sinh (lam₁ * p.2) * lam₁) : ℝ) : ℂ) * e₂)) p.2 := by
    rw [show (fun y : ℝ ↦ twoQBallClearedNum lam₁ lam₂ (p.1, y)) = fun y : ℝ ↦ k *
        (((lam₁ * Real.cosh (lam₂ * y) : ℝ) : ℂ) * e₁ -
          ((lam₂ * Real.cosh (lam₁ * y) : ℝ) : ℂ) * e₂) from
      funext fun y ↦ twoQBallClearedNum_apply lam₁ lam₂ p.1 y]
    exact ((((hasDerivAt_cosh_mul lam₂ p.2).const_mul lam₁).ofReal_comp.mul_const e₁).sub
      (((hasDerivAt_cosh_mul lam₁ p.2).const_mul lam₂).ofReal_comp.mul_const e₂)).const_mul k
  rw [partialSnd_def, htot.deriv]; simp only [k, e₁, e₂, Complex.ofReal_mul]; ring

private lemma partialFst_twoQBallClearedDen_eq (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialFst (twoQBallClearedDen lam₁ lam₂) p =
      lam₁ * lam₂ * (qBallFreq lam₁ - qBallFreq lam₂) *
        Real.sin (p.1 * (qBallFreq lam₁ - qBallFreq lam₂)) := by
  let d : ℝ := qBallFreq lam₁ - qBallFreq lam₂
  let C₀ : ℝ := (1 - qBallFreq lam₁ * qBallFreq lam₂) *
      Real.cosh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) -
    lam₁ * lam₂ * (Real.sinh (lam₁ * p.2) * Real.sinh (lam₂ * p.2))
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * d)) (-Real.sin (p.1 * d) * d) p.1 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (p.1 * d)).comp p.1 ((hasDerivAt_id' p.1).mul_const d)
  have htot : HasDerivAt (fun t : ℝ ↦ twoQBallClearedDen lam₁ lam₂ (t, p.2))
      (lam₁ * lam₂ * d * Real.sin (p.1 * d)) p.1 := by
    rw [show (fun t : ℝ ↦ twoQBallClearedDen lam₁ lam₂ (t, p.2)) =
        fun t : ℝ ↦ C₀ - lam₁ * lam₂ * Real.cos (t * d) from
      funext fun t ↦ by rw [twoQBallClearedDen_apply]; simp only [C₀, d]; ring]
    exact ((hasDerivAt_const p.1 C₀).sub (hcos.const_mul (lam₁ * lam₂))).congr_deriv (by ring)
  rw [partialFst_def, htot.deriv]

private lemma partialSnd_twoQBallClearedDen_eq (lam₁ lam₂ : ℝ) (p : ℝ × ℝ) :
    partialSnd (twoQBallClearedDen lam₁ lam₂) p =
      (1 - qBallFreq lam₁ * qBallFreq lam₂) *
          (lam₁ * Real.sinh (lam₁ * p.2) * Real.cosh (lam₂ * p.2) +
            lam₂ * Real.cosh (lam₁ * p.2) * Real.sinh (lam₂ * p.2)) -
        lam₁ * lam₂ * (lam₁ * Real.cosh (lam₁ * p.2) * Real.sinh (lam₂ * p.2) +
          lam₂ * Real.sinh (lam₁ * p.2) * Real.cosh (lam₂ * p.2)) := by
  let c₀ := Real.cos (p.1 * (qBallFreq lam₁ - qBallFreq lam₂))
  let dval := (1 - qBallFreq lam₁ * qBallFreq lam₂) *
      (Real.sinh (lam₁ * p.2) * lam₁ * Real.cosh (lam₂ * p.2) +
        Real.cosh (lam₁ * p.2) * (Real.sinh (lam₂ * p.2) * lam₂)) -
    lam₁ * lam₂ * (Real.cosh (lam₁ * p.2) * lam₁ * Real.sinh (lam₂ * p.2) +
      Real.sinh (lam₁ * p.2) * (Real.cosh (lam₂ * p.2) * lam₂) + 0)
  have htot : HasDerivAt (fun y : ℝ ↦ twoQBallClearedDen lam₁ lam₂ (p.1, y)) dval p.2 := by
    rw [show (fun y : ℝ ↦ twoQBallClearedDen lam₁ lam₂ (p.1, y)) = fun y : ℝ ↦
        (1 - qBallFreq lam₁ * qBallFreq lam₂) * (Real.cosh (lam₁ * y) * Real.cosh (lam₂ * y)) -
          lam₁ * lam₂ * (Real.sinh (lam₁ * y) * Real.sinh (lam₂ * y) + c₀) from
      funext fun y ↦ by rw [twoQBallClearedDen_apply]; dsimp only [c₀]; ring]
    exact (((hasDerivAt_cosh_mul lam₁ p.2).mul (hasDerivAt_cosh_mul lam₂ p.2)).const_mul
      (1 - qBallFreq lam₁ * qBallFreq lam₂)).sub
      ((((hasDerivAt_sinh_mul lam₁ p.2).mul (hasDerivAt_sinh_mul lam₂ p.2)).add
        (hasDerivAt_const p.2 c₀)).const_mul (lam₁ * lam₂))
  rw [partialSnd_def, htot.deriv]; dsimp only [dval]; ring

private lemma partialFst_twoQBall_eq_div {lam₁ lam₂ : ℝ} {p : ℝ × ℝ}
    (hD : twoQBallClearedDen lam₁ lam₂ p ≠ 0) :
    partialFst (twoQBall lam₁ lam₂) p =
      (partialFst (twoQBallClearedNum lam₁ lam₂) p * (twoQBallClearedDen lam₁ lam₂ p : ℂ) -
        twoQBallClearedNum lam₁ lam₂ p * ((partialFst (twoQBallClearedDen lam₁ lam₂) p : ℝ) : ℂ)) /
        (twoQBallClearedDen lam₁ lam₂ p : ℂ) ^ 2 := by
  have hN := (contDiff_twoQBallClearedNum lam₁ lam₂ (n := 1)).contDiffOn.differentiableAt_fst
    isOpen_univ le_rfl (mem_univ p)
  have hDh := ((contDiff_twoQBallClearedDen lam₁ lam₂ (n := 1)).contDiffOn.differentiableAt_fst
    isOpen_univ le_rfl (mem_univ p)).hasDerivAt.ofReal_comp
  rw [partialFst_def, show (fun t ↦ twoQBall lam₁ lam₂ (t, p.2)) = fun t ↦
      twoQBallClearedNum lam₁ lam₂ (t, p.2) / (twoQBallClearedDen lam₁ lam₂ (t, p.2) : ℂ) from
      funext fun t ↦ twoQBall_eq_cleared lam₁ lam₂ (t, p.2),
    deriv_fun_div hN hDh.differentiableAt (Complex.ofReal_ne_zero.mpr hD), hDh.deriv]
  simp only [partialFst_def]

private lemma partialSnd_twoQBall_eq_div {lam₁ lam₂ : ℝ} {p : ℝ × ℝ}
    (hD : twoQBallClearedDen lam₁ lam₂ p ≠ 0) :
    partialSnd (twoQBall lam₁ lam₂) p =
      (partialSnd (twoQBallClearedNum lam₁ lam₂) p * (twoQBallClearedDen lam₁ lam₂ p : ℂ) -
        twoQBallClearedNum lam₁ lam₂ p * ((partialSnd (twoQBallClearedDen lam₁ lam₂) p : ℝ) : ℂ)) /
        (twoQBallClearedDen lam₁ lam₂ p : ℂ) ^ 2 := by
  have hN := (contDiff_twoQBallClearedNum lam₁ lam₂ (n := 1)).contDiffOn.differentiableAt_snd
    isOpen_univ le_rfl (mem_univ p)
  have hDh := ((contDiff_twoQBallClearedDen lam₁ lam₂ (n := 1)).contDiffOn.differentiableAt_snd
    isOpen_univ le_rfl (mem_univ p)).hasDerivAt.ofReal_comp
  rw [partialSnd_def, show (fun y ↦ twoQBall lam₁ lam₂ (p.1, y)) = fun y ↦
      twoQBallClearedNum lam₁ lam₂ (p.1, y) / (twoQBallClearedDen lam₁ lam₂ (p.1, y) : ℂ) from
      funext fun y ↦ twoQBall_eq_cleared lam₁ lam₂ (p.1, y),
    deriv_fun_div hN hDh.differentiableAt (Complex.ofReal_ne_zero.mpr hD), hDh.deriv]
  simp only [partialSnd_def]

private lemma partialFst_twoQBallClearedNum_sub_I_mul_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ partialFst (twoQBallClearedNum (ε * c₁) (ε * c₂)) p -
      Complex.I * twoQBallClearedNum (ε * c₁) (ε * c₂) p) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 5 := by
  have ht1 := (isBigO_clearedTerm c₁ c₂ p.1 p.2).mul (isBigO_ofReal (qBallFreq_sub_one_isBigO c₁))
  have ht2 := (isBigO_clearedTerm c₂ c₁ p.1 p.2).mul (isBigO_ofReal (qBallFreq_sub_one_isBigO c₂))
  exact (((isBigO_ofReal (qBallFreq_sub_isBigO c₁ c₂)).neg_left.mul (ht1.sub ht2)).congr_right
    fun _ ↦ by ring).congr_left fun ε ↦ by rw [partialFst_twoQBallClearedNum_sub_I_mul]; ring

private lemma partialSnd_twoQBallClearedNum_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ partialSnd (twoQBallClearedNum (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 5 := by
  have hw := (isBigO_ofReal (qBallFreq_sub_isBigO c₁ c₂)).const_mul_left Complex.I
  have ht1 := ((isBigO_ofReal (isBigO_sinh_mul' c₂ p.2)).mul
    (isBigO_exp_I_freq c₁ p.1)).congr_right fun _ ↦ mul_one _
  have ht2 := ((isBigO_ofReal (isBigO_sinh_mul' c₁ p.2)).mul
    (isBigO_exp_I_freq c₂ p.1)).congr_right fun _ ↦ mul_one _
  exact (((hw.mul (isBigO_ofReal (isBigO_eps_mul_eps c₁ c₂))).mul (ht1.sub ht2)).congr_right
    fun _ ↦ by ring).congr_left fun ε ↦ (partialSnd_twoQBallClearedNum_eq (ε * c₁) (ε * c₂) p).symm

private lemma partialFst_twoQBallClearedDen_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ partialFst (twoQBallClearedDen (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
  have hsin : (fun ε : ℝ ↦ Real.sin (p.1 * (qBallFreq (ε * c₁) - qBallFreq (ε * c₂)))) =O[𝓝 0]
      fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _
  exact ((((isBigO_eps_mul_eps c₁ c₂).mul (qBallFreq_sub_isBigO c₁ c₂)).mul hsin).congr_right
    fun _ ↦ by ring).congr_left fun ε ↦ (partialFst_twoQBallClearedDen_eq (ε * c₁) (ε * c₂) p).symm

private lemma isBigO_mul_sinh_cosh (a b c x : ℝ) :
    (fun ε : ℝ ↦ (ε * a) * Real.sinh (ε * b * x) * Real.cosh (ε * c * x)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 2 := by
  simpa [sq] using (((isBigO_eps_mul a).mul (isBigO_sinh_mul' b x)).mul
    (isBigO_cosh_one' c x)).congr_right fun _ ↦ mul_one _

private lemma partialSnd_twoQBallClearedDen_isBigO (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    (fun ε : ℝ ↦ partialSnd (twoQBallClearedDen (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 4 := by
  have hp2 : (fun ε : ℝ ↦ (ε * c₂) * Real.cosh (ε * c₁ * p.2) * Real.sinh (ε * c₂ * p.2)) =O[𝓝 0]
      fun ε ↦ ε ^ 2 := (isBigO_mul_sinh_cosh c₂ c₂ c₁ p.2).congr_left fun _ ↦ by ring
  have hq1 : (fun ε : ℝ ↦ (ε * c₁) * Real.cosh (ε * c₁ * p.2) * Real.sinh (ε * c₂ * p.2)) =O[𝓝 0]
      fun ε ↦ ε ^ 2 := (isBigO_mul_sinh_cosh c₁ c₂ c₁ p.2).congr_left fun _ ↦ by ring
  have h1 := (one_sub_qBallFreq_mul_isBigO c₁ c₂).mul ((isBigO_mul_sinh_cosh c₁ c₁ c₂ p.2).add hp2)
  have h2 := (isBigO_eps_mul_eps c₁ c₂).mul (hq1.add (isBigO_mul_sinh_cosh c₂ c₁ c₂ p.2))
  exact ((h1.sub h2).congr_right fun _ ↦ by ring).congr_left
    fun ε ↦ (partialSnd_twoQBallClearedDen_eq (ε * c₁) (ε * c₂) p).symm

end DerivativeAsymptotics

/-! ### 4. Public Two-$Q$-Ball Asymptotics and Complex Sine-Gordon Bridge -/

section PublicTheorems

private lemma twoQBall_zero_zero (p : ℝ × ℝ) : twoQBall 0 0 p = 0 := by
  rw [twoQBall_eq_cleared, twoQBallClearedNum_def]
  simp

/-- For any distinct `c₁ ≠ c₂`, `twoQBall (ε * c₁) (ε * c₂)` is globally `C^∞` on `ℝ × ℝ` for
all `ε` sufficiently close to `0` (at `ε = 0`, `twoQBall 0 0 = 0` matches the `ε → 0` limit). -/
theorem twoQBall_contDiff_eventually {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiff ℝ ⊤ (twoQBall (ε * c₁) (ε * c₂)) := by
  filter_upwards [eventually_abs_mul_lt_one c₁, eventually_abs_mul_lt_one c₂] with ε h₁ h₂
  by_cases h0 : ε = 0
  · subst h0
    rw [show twoQBall (0 * c₁) (0 * c₂) = fun _ ↦ (0 : ℂ) from funext fun p ↦ by
      simpa using twoQBall_zero_zero p]
    exact contDiff_const
  · exact contDiff_twoQBall h₁ h₂ fun h ↦ hc (mul_left_cancel₀ h0 h)

/-- For any distinct `c₁ ≠ c₂` and `p : ℝ × ℝ`, `twoQBall (ε * c₁) (ε * c₂)` is `C^n` at `p` for
all `ε` sufficiently close to `0`. -/
theorem twoQBall_contDiffAt_eventually {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ)
    {n : WithTop ℕ∞} :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ n (twoQBall (ε * c₁) (ε * c₂)) p := by
  filter_upwards [twoQBall_contDiff_eventually hc] with ε h
  exact (h.of_le le_top).contDiffAt

/-- Small-amplitude `O(ε)` amplitude bound for `twoQBall (ε * c₁) (ε * c₂) p` as `ε → 0`
for `c₁ ≠ c₂`. -/
theorem twoQBall_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ twoQBall (ε * c₁) (ε * c₂) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε :=
  (isBigO_div_of_sq_lower (k := 1)
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)])
    (twoQBallClearedNum_isBigO c₁ c₂ p) (twoQBallClearedDen_eventually_ge hc p)).congr
    (fun ε ↦ (twoQBall_eq_cleared (ε * c₁) (ε * c₂) p).symm) (fun _ ↦ pow_one _)

/-- Leading small-amplitude asymptotic expansion of `twoQBall (ε * c₁) (ε * c₂) p` for
`c₁ ≠ c₂`:
`twoQBall (ε * c₁) (ε * c₂) p = -I * (c₁ + c₂) * ε * exp (I * p.1) + O(ε ^ 3)` as `ε → 0`. -/
theorem twoQBall_leading_asymptotic {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ twoQBall (ε * c₁) (ε * c₂) p -
      (-Complex.I * ((c₁ + c₂ : ℝ) : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)))) =O[𝓝 0]
      fun ε ↦ ε ^ 3 := by
  let L : ℝ → ℂ := fun ε ↦
    -Complex.I * ((c₁ + c₂ : ℝ) : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))
  have hL : L =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
    ((isBigO_ofReal (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0))).const_mul_left
      (-Complex.I * ((c₁ + c₂ : ℝ) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)))).congr_left
      fun ε ↦ by simp only [L]; ring
  have hnum_rem : (fun ε : ℝ ↦ twoQBallClearedNum (ε * c₁) (ε * c₂) p -
      L ε * (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 5 :=
    ((twoQBallClearedNum_leading_isBigO c₁ c₂ p).sub
      ((hL.mul (isBigO_ofReal (twoQBallClearedDen_leading_isBigO c₁ c₂ p))).congr_right
        fun _ ↦ by ring)).congr_left fun _ ↦ by simp only [L]; push_cast; ring
  have hc4 : 0 < (c₁ - c₂) ^ 2 / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
  refine (isBigO_div_of_sq_lower (k := 3) hc4 hnum_rem
    (twoQBallClearedDen_eventually_ge hc p)).congr' ?_ EventuallyEq.rfl
  filter_upwards [twoQBallClearedDen_eventually_ge hc p] with ε hε
  by_cases h0 : ε = 0
  · subst h0; simp [L, twoQBall_zero_zero]
  · have hdc : (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (lt_of_lt_of_le (mul_pos hc4 (sq_pos_of_ne_zero h0)) hε).ne'
    rw [twoQBall_eq_cleared]; simp only [L]; field_simp [hdc]

private lemma isBigO_quot_deriv_pattern {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ)
    {L A : ℝ → ℂ} {B : ℝ → ℝ}
    (hA : A =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 5) (hB : B =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4)
    (hL0 : L 0 = 0) (hL : ∀ {ε : ℝ}, twoQBallClearedDen (ε * c₁) (ε * c₂) p ≠ 0 →
      L ε = A ε / (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ) -
        twoQBall (ε * c₁) (ε * c₂) p * ((B ε : ℂ) / (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ))) :
    L =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
  have hc4 : 0 < (c₁ - c₂) ^ 2 / 4 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc)]
  have hden := twoQBallClearedDen_eventually_ge hc p
  have hterm2 := ((twoQBall_isBigO hc p).mul
    (isBigO_div_of_sq_lower (k := 2) hc4 (isBigO_ofReal hB) hden)).congr_right
    fun ε ↦ show ε * ε ^ 2 = ε ^ 3 by ring
  refine ((isBigO_div_of_sq_lower (k := 3) hc4 hA hden).sub hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hden] with ε hε
  by_cases h0 : ε = 0
  · subst h0
    have hA0 : A 0 = 0 := by obtain ⟨C, hC⟩ := hA.bound; simpa using hC.self_of_nhds
    have hB0 : B 0 = 0 := by obtain ⟨C, hC⟩ := hB.bound; simpa using hC.self_of_nhds
    simp [hL0, hA0, hB0, twoQBall_zero_zero]
  · exact (hL (lt_of_lt_of_le (mul_pos hc4 (sq_pos_of_ne_zero h0)) hε).ne').symm

/-- First time-derivative defect `∂_t (twoQBall (ε * c₁) (ε * c₂)) p - I * twoQBall (...) p` is
`O(ε ^ 3)` as `ε → 0` for `c₁ ≠ c₂`. -/
theorem partialFst_twoQBall_sub_I_mul_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ partialFst (twoQBall (ε * c₁) (ε * c₂)) p -
      Complex.I * twoQBall (ε * c₁) (ε * c₂) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
  refine isBigO_quot_deriv_pattern hc p (partialFst_twoQBallClearedNum_sub_I_mul_isBigO c₁ c₂ p)
    (partialFst_twoQBallClearedDen_isBigO c₁ c₂ p) ?_ fun {ε} hD ↦ ?_
  · rw [show twoQBall (0 * c₁) (0 * c₂) = fun _ ↦ (0 : ℂ) from funext fun q ↦ by
        simpa using twoQBall_zero_zero q, partialFst_def]
    simp
  · have hdc : (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    rw [partialFst_twoQBall_eq_div hD, twoQBall_eq_cleared]; field_simp [hdc]; ring

/-- Spatial partial derivative `∂_x (twoQBall (ε * c₁) (ε * c₂)) p` is `O(ε ^ 3)` as
`ε → 0` for `c₁ ≠ c₂`. -/
theorem partialSnd_twoQBall_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ partialSnd (twoQBall (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
  refine isBigO_quot_deriv_pattern hc p (partialSnd_twoQBallClearedNum_isBigO c₁ c₂ p)
    (partialSnd_twoQBallClearedDen_isBigO c₁ c₂ p) ?_ fun {ε} hD ↦ ?_
  · rw [show twoQBall (0 * c₁) (0 * c₂) = fun _ ↦ (0 : ℂ) from funext fun q ↦ by
        simpa using twoQBall_zero_zero q, partialSnd_def]
    simp
  · have hdc : (twoQBallClearedDen (ε * c₁) (ε * c₂) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    rw [partialSnd_twoQBall_eq_div hD, twoQBall_eq_cleared]; field_simp [hdc]

/-- Complex Lorentzian gradient defect
`minkowskiGradSq (twoQBall (ε * c₁) (ε * c₂)) p + twoQBall (ε * c₁) (ε * c₂) p ^ 2 = O(ε ^ 4)`
as `ε → 0` for `c₁ ≠ c₂`. -/
theorem minkowskiGradSq_add_sq_twoQBall_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ minkowskiGradSq (twoQBall (ε * c₁) (ε * c₂)) p +
      twoQBall (ε * c₁) (ε * c₂) p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  have hsub := partialFst_twoQBall_sub_I_mul_isBigO hc p
  have hadd : (fun ε ↦ partialFst (twoQBall (ε * c₁) (ε * c₂)) p +
      Complex.I * twoQBall (ε * c₁) (ε * c₂) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε :=
    ((hsub.trans (isBigO_pow_to_id (show 1 ≤ 3 by norm_num))).add
      ((twoQBall_isBigO hc p).const_mul_left (2 * Complex.I))).congr_left fun _ ↦ by ring
  have h1 : (fun ε ↦ partialFst (twoQBall (ε * c₁) (ε * c₂)) p ^ 2 +
      twoQBall (ε * c₁) (ε * c₂) p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    ((hsub.mul hadd).congr_right fun _ ↦ by ring).congr_left
      fun ε ↦ by linear_combination -twoQBall (ε * c₁) (ε * c₂) p ^ 2 * Complex.I_sq
  have h2 : (fun ε ↦ partialSnd (twoQBall (ε * c₁) (ε * c₂)) p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    (((partialSnd_twoQBall_isBigO hc p).pow 2).congr_right fun _ ↦ by ring).trans
      (isBigO_pow_le (show 4 ≤ 6 by norm_num))
  exact (h1.sub h2).congr_left fun ε ↦ by rw [minkowskiGradSq_def]; ring

/-- Real Lorentzian kinetic defect
`minkowskiNormGradSq (twoQBall (ε * c₁) (ε * c₂)) p - ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2 = O(ε ^ 4)`
as `ε → 0` for `c₁ ≠ c₂`. -/
theorem minkowskiNormGradSq_sub_normSq_twoQBall_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ minkowskiNormGradSq (twoQBall (ε * c₁) (ε * c₂)) p -
      ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  have hdiff : (fun ε ↦ ‖partialFst (twoQBall (ε * c₁) (ε * c₂)) p‖ -
      ‖twoQBall (ε * c₁) (ε * c₂) p‖) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 :=
    (Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by
      rw [Real.norm_eq_abs]; simpa using abs_norm_sub_norm_le
        (partialFst (twoQBall (ε * c₁) (ε * c₂)) p) (Complex.I * twoQBall (ε * c₁) (ε * c₂) p)
      ).trans (partialFst_twoQBall_sub_I_mul_isBigO hc p)
  have hsum : (fun ε ↦ ‖partialFst (twoQBall (ε * c₁) (ε * c₂)) p‖ +
      ‖twoQBall (ε * c₁) (ε * c₂) p‖) =O[𝓝 (0 : ℝ)] fun ε ↦ ε :=
    ((hdiff.trans (isBigO_pow_to_id (show 1 ≤ 3 by norm_num))).add
      ((twoQBall_isBigO hc p).norm_left.const_mul_left 2)).congr_left fun _ ↦ by ring
  have h1 : (fun ε ↦ ‖partialFst (twoQBall (ε * c₁) (ε * c₂)) p‖ ^ 2 -
      ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    ((hdiff.mul hsum).congr_right fun _ ↦ by ring).congr_left fun _ ↦ by ring
  have h2 : (fun ε ↦ ‖partialSnd (twoQBall (ε * c₁) (ε * c₂)) p‖ ^ 2) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    (((partialSnd_twoQBall_isBigO hc p).norm_left.pow 2).congr_right fun _ ↦ by ring).trans
      (isBigO_pow_le (show 4 ≤ 6 by norm_num))
  exact (h1.sub h2).congr_left fun ε ↦ by rw [minkowskiNormGradSq_def]; ring

/-- **Algebraic bridge from complex sine-Gordon to the universal RG $Q$-ball PDE**: if a family
`Ψ : ℝ → ℝ × ℝ → ℂ` satisfies `Ψ ε p = O(ε)`, `minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2 = O(ε ^ 4)`,
and solves the complex sine-Gordon PDE `csgResidual (Ψ ε) p = 0` near `ε = 0`, then
`rgResidual (Ψ ε) p = O(ε ^ 4)` as `ε → 0`. -/
theorem rgResidual_isBigO_of_csgResidual {Ψ : ℝ → ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hΨ_amp : (fun ε ↦ Ψ ε p) =O[𝓝 (0 : ℝ)] id)
    (hΨ_grad : (fun ε ↦ minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4)
    (hΨ_csg : ∀ᶠ ε in 𝓝 (0 : ℝ), csgResidual (Ψ ε) p = 0) :
    (fun ε ↦ rgResidual (Ψ ε) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  have hΨ_tend : Tendsto (fun ε ↦ Ψ ε p) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using hΨ_amp.trans_tendsto (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hev_half : ∀ᶠ ε in 𝓝 (0 : ℝ), ‖Ψ ε p‖ ^ 2 ≤ 1 / 2 :=
    (by simpa using hΨ_tend.norm.pow 2 :
      Tendsto (fun ε ↦ ‖Ψ ε p‖ ^ 2) (𝓝 (0 : ℝ)) (𝓝 0)).eventually (Iic_mem_nhds (by norm_num))
  have hΨ_one : (fun ε ↦ Ψ ε p) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    hΨ_amp.trans (by simpa using isBigO_pow_one 1)
  have ht1 : (fun ε ↦ Ψ ε p * ((‖Ψ ε p‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
    (hΨ_one.mul (isBigO_ofReal (by simpa using hΨ_amp.norm_left.pow 4))).congr_right
      fun _ ↦ one_mul _
  have ht2 : (fun ε ↦ starRingEnd ℂ (Ψ ε p) * (minkowskiGradSq (Ψ ε) p + Ψ ε p ^ 2)) =O[𝓝 0]
      fun ε ↦ ε ^ 4 :=
    ((isBigO_conj hΨ_one).mul hΨ_grad).congr_right fun _ ↦ one_mul _
  have hinv : (fun ε ↦ (1 - ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ))⁻¹) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hev_half] with ε hε
    have hpos : 0 < 1 - ‖Ψ ε p‖ ^ 2 := by linarith
    have hnorm : ‖(1 : ℂ) - ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖Ψ ε p‖ ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]
    rw [norm_inv, norm_one, mul_one, hnorm, inv_le_comm₀ hpos (by norm_num)]; linarith
  refine (((ht1.sub ht2).mul hinv).congr_right fun _ ↦ mul_one _).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_half, hΨ_csg] with ε hε hcsg
  have hden_ne : (1 : ℂ) - ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith : 0 < 1 - ‖Ψ ε p‖ ^ 2).ne'
  have hconj : starRingEnd ℂ (Ψ ε p) * Ψ ε p = ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [csgResidual_def] at hcsg
  have hkg : kleinGordonOp (Ψ ε) p = Ψ ε p * ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ) -
      starRingEnd ℂ (Ψ ε p) * minkowskiGradSq (Ψ ε) p / (1 - ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ)) := by
    linear_combination hcsg
  rw [rgResidual_def, hkg, ← div_eq_mul_inv]; symm; field_simp [hden_ne]
  rw [show ((‖Ψ ε p‖ ^ 4 : ℝ) : ℂ) = ((‖Ψ ε p‖ ^ 2 : ℝ) : ℂ) ^ 2 by push_cast; ring, ← hconj]; ring

end PublicTheorems

end Papers.arxiv_2410_24109
