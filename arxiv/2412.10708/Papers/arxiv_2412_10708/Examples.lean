module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama, Masatomo Takahashi,
   "Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space", arXiv:2412.10708,
   https://arxiv.org/abs/2412.10708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10708.SpacelikeMates
public import Papers.arxiv_2412_10708.SpecialMates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 3: Concrete Examples of Bertrand Lightcone Framed Curves

This module formalizes Section 3 (`Example 1` and `Example 2`) of Nakatsuyama–Takahashi,
*Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`):

1. **Example 1 (`n ≠ m` and `n = m`)**: `example1GammaNe`, `example1GammaEq`, `example1Lp`,
   `example1Lm`, their lightcone framed curve properties and exact curvatures
   `(0, -n/2, n/2, (p+q)/2 sin mt, (p-q)/2 sin mt)`, and verification of all 13 Bertrand types
   (`example1Ne_bertrand_types`, `example1Eq_bertrand_types`, `example1_all_bertrand_concrete`).
2. **Example 2 (general integral family, `sin` mixed-type specialization, `sinh` spacelike
   specialization)**: `example2Gamma`, `example2Lp`, `example2Lm`, `example2SinGamma`,
   `example2SinLp`, `example2SinLm`, `example2SinhGamma`, `example2SinhLp`, `example2SinhLm`,
   causal type classification at regular and singular points, and all Bertrand specializations.

## Source correspondence

- Section 3 (`Example 1`): `example1GammaNe`, `example1GammaEq`, `example1Lp`, `example1Lm`,
  `example1Ne_isLightconeFramedCurve`, `example1Eq_isLightconeFramedCurve`,
  `example1Ne_bertrand_types`, `example1Eq_bertrand_types`, `example1_all_bertrand_concrete`.
- Section 3 (`Example 2`): `example2K`, `example2Gamma`, `example2Lp`, `example2Lm`,
  `example2_isLightconeFramedCurve`, `example2_isBertrandCurve_lm_lp`, `example2SinGamma`,
  `example2SinLp`, `example2SinLm`, `example2Sin_isLightconeFramedCurve`,
  `example2Sin_causal_types`, `example2Sin_bertrand`, `example2SinhGamma`, `example2SinhLp`,
  `example2SinhLm`, `example2Sinh_isLightconeFramedCurve`, `example2Sinh_causal_types`,
  `example2Sinh_bertrand`.

## Formalization Notes

- In `Example 1` (`n ≠ m`), the third coordinate of `γ` is printed with a leading minus sign
  (`-q/2 (...)`); the true antiderivative matching `(α, β)` has a positive sign (`example1GammaNe`).
  In the Bertrand parameter choices of `Example 1`, `λ` for `(ℓ̃^-, ℓ̄^+)` / `(ℓ̃^-, ℓ̄^-)` has a
  spurious minus sign (true value `+((k p - q) / n) sin mt`), and `λ` for `(n, n̄^S)` has the
  opposite sign (true value `((q - p tanh θ) / n) sin mt`).
- In `Example 2`, the `sin` specialization cites `Remark lightlike-mate-1-re` (2) (whose true
  parameter is `k = κ₃ = sin t`, not printed `κ₂ = 0`) and prints `λ = -2 cos t` instead of
  `λ = +2 cos t` for `(ℓ̃^+, ℓ̄^+)` / `(ℓ̃^+, ℓ̄^-)`. The `sinh` specialization prints
  `λ = -tanh θ (cosh t - 1)` instead of `λ = +tanh θ (cosh t - 1)` for `(n^S, n̄^S)`.
-/

@[expose] public section

open scoped BigOperators ContDiff Real Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Dense Non-Vanishing Helpers for Concrete Trigonometric and Hyperbolic Functions -/

private lemma exists_sin_mul_ne_zero_in_ball {x δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ Metric.ball x δ, Real.sin ((m : ℝ) * t) ≠ 0 := by
  by_cases hx : Real.sin ((m : ℝ) * x) ≠ 0
  · exact ⟨x, Metric.mem_ball_self hδ, hx⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let h := min (δ / 2) (Real.pi / (2 * (m : ℝ)))
    have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
    have hmh_pos : 0 < (m : ℝ) * h := mul_pos hm_pos hh_pos
    have hmh_lt : (m : ℝ) * h < Real.pi := by
      have h1 : h ≤ Real.pi / (2 * (m : ℝ)) := min_le_right _ _
      calc (m : ℝ) * h ≤ (m : ℝ) * (Real.pi / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = Real.pi / 2 := by field_simp [hm_pos.ne']
        _ < Real.pi := half_lt_self Real.pi_pos
    have hs0 : Real.sin ((m : ℝ) * x) = 0 := not_not.mp hx
    have hc0 : Real.cos ((m : ℝ) * x) ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq ((m : ℝ) * x)
      rw [hs0, hc] at this
      norm_num at this
    refine ⟨x + h, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    · rw [mul_add, Real.sin_add, hs0, zero_mul, zero_add]
      exact mul_ne_zero hc0 (Real.sin_pos_of_pos_of_lt_pi hmh_pos hmh_lt).ne'

private lemma exists_cos_mul_ne_zero_in_ball {x δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ Metric.ball x δ, Real.cos ((m : ℝ) * t) ≠ 0 := by
  by_cases hx : Real.cos ((m : ℝ) * x) ≠ 0
  · exact ⟨x, Metric.mem_ball_self hδ, hx⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let h := min (δ / 2) (Real.pi / (2 * (m : ℝ)))
    have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
    have hmh_pos : 0 < (m : ℝ) * h := mul_pos hm_pos hh_pos
    have hmh_lt : (m : ℝ) * h < Real.pi := by
      have h1 : h ≤ Real.pi / (2 * (m : ℝ)) := min_le_right _ _
      calc (m : ℝ) * h ≤ (m : ℝ) * (Real.pi / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = Real.pi / 2 := by field_simp [hm_pos.ne']
        _ < Real.pi := half_lt_self Real.pi_pos
    have hc0 : Real.cos ((m : ℝ) * x) = 0 := not_not.mp hx
    have hs0 : Real.sin ((m : ℝ) * x) ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq ((m : ℝ) * x)
      rw [hs, hc0] at this
      norm_num at this
    refine ⟨x + h, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    · rw [mul_add, Real.cos_add, hc0, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hs0 (Real.sin_pos_of_pos_of_lt_pi hmh_pos hmh_lt).ne')

private lemma real_tanh_eq_zero (x : ℝ) : Real.tanh x = 0 ↔ x = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero]
  exact or_iff_left (Real.cosh_pos x).ne'

private lemma denseNonzeroOn_mul_sin_mul {I : Set ℝ} (hI : IsOpen I) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I) (hg_dnz : DenseNonzeroOn I g) {m : ℕ} (hm : 1 ≤ m) :
    DenseNonzeroOn I (fun t ↦ g t * Real.sin ((m : ℝ) * t)) := by
  intro x hxI
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hxI
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr_pos
  have hball_sub : Metric.ball x δ ⊆ I :=
    fun y hy ↦ hr_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy)
      (min_le_right _ _)))
  obtain ⟨s, hs_ball, hgs⟩ := hg_dnz.exists_ne_zero_of_isOpen_nonempty
    hball_sub Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  have hs_cont : ContinuousAt g s :=
    (hg_cont s (hball_sub hs_ball)).continuousAt (hI.mem_nhds (hball_sub hs_ball))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball s hs_ball
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ := Metric.mem_nhds_iff.mp (hs_cont.eventually_ne hgs)
  obtain ⟨t, ht_ball, hsin⟩ := exists_sin_mul_ne_zero_in_ball (lt_min hr₁_pos hr₂_pos) hm
  have ht_r1 : t ∈ Metric.ball s r₁ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) (min_le_left _ _))
  have ht_r2 : t ∈ Metric.ball s r₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) (min_le_right _ _))
  have ht_delta : t ∈ Metric.ball x δ := hr₁_sub ht_r1
  refine ⟨t, ⟨hball_sub ht_delta, mul_ne_zero (hr₂_ne ht_r2) hsin⟩, ?_⟩
  rw [dist_comm]
  exact lt_of_lt_of_le ht_delta (min_le_left _ _)

private lemma denseNonzeroOn_const_mul_cos_mul {I : Set ℝ} (hI : IsOpen I) {c : ℝ} (hc : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    DenseNonzeroOn I (fun t ↦ c * Real.cos ((m : ℝ) * t)) := by
  intro x hxI
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hxI
  obtain ⟨t, ht_ball, hcos⟩ := exists_cos_mul_ne_zero_in_ball (lt_min hε hr_pos) hm
  refine ⟨t, ⟨hr_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball)
    (min_le_right _ _))), mul_ne_zero hc hcos⟩, ?_⟩
  rw [dist_comm]
  exact lt_of_lt_of_le ht_ball (min_le_left _ _)

private lemma denseNonzeroOn_sin_sub_one : DenseNonzeroOn Set.univ (fun t ↦ Real.sin t - 1) := by
  intro x _
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx : Real.sin x - 1 ≠ 0
  · exact ⟨x, ⟨trivial, hx⟩, by simpa⟩
  · have hsx : Real.sin x = 1 := sub_eq_zero.mp (not_not.mp hx)
    have hcx : Real.cos x = 0 := by
      have := Real.sin_sq_add_cos_sq x; rw [hsx] at this; nlinarith
    let h := min (ε / 2) 1
    have hh_pos : 0 < h := lt_min (half_pos hε) one_pos
    have hh_pi : h < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
    have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hh_pi
    have hcosh : Real.cos h < 1 := by nlinarith [Real.sin_sq_add_cos_sq h]
    refine ⟨x + h, ⟨trivial, ?_⟩, ?_⟩
    · dsimp only
      rw [Real.sin_add, hsx, hcx, one_mul, zero_mul, add_zero]
      exact sub_ne_zero.mpr hcosh.ne
    · rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

private lemma denseNonzeroOn_tanh_mul_cosh_sub_one {I : Set ℝ} (hI : IsOpen I) {θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ I) (hθ_dnz : DenseNonzeroOn I θ) :
    DenseNonzeroOn I (fun t ↦ Real.tanh (θ t) * (Real.cosh t - 1)) := by
  intro x hxI
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hxI
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr_pos
  have hball_sub : Metric.ball x δ ⊆ I :=
    fun y hy ↦ hr_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy)
      (min_le_right _ _)))
  obtain ⟨s, hs_ball, hθs⟩ := hθ_dnz.exists_ne_zero_of_isOpen_nonempty
    hball_sub Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  have hs_cont : ContinuousAt θ s :=
    (hθ_cont s (hball_sub hs_ball)).continuousAt (hI.mem_nhds (hball_sub hs_ball))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball s hs_ball
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ := Metric.mem_nhds_iff.mp (hs_cont.eventually_ne hθs)
  let r' := min r₁ r₂
  have hr' : 0 < r' := lt_min hr₁_pos hr₂_pos
  let t := if s = 0 then r' / 2 else s
  have ht_ball : t ∈ Metric.ball s r' := by
    by_cases hs0 : s = 0
    · simp only [t, hs0, ↓reduceIte, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (half_pos hr').le]
      exact half_lt_self hr'
    · simp only [t, hs0, ↓reduceIte, Metric.mem_ball_self hr']
  have ht0 : t ≠ 0 := by
    by_cases hs0 : s = 0
    · simp only [t, hs0, ↓reduceIte]; exact (half_pos hr').ne'
    · simp only [t, hs0, ↓reduceIte]; exact hs0
  have ht_delta : t ∈ Metric.ball x δ :=
    hr₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) (min_le_left _ _)))
  have hθt : θ t ≠ 0 :=
    hr₂_ne (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ht_ball) (min_le_right _ _)))
  have hcosh_ne : Real.cosh t - 1 ≠ 0 := by
    have hs_ne : Real.sinh t ≠ 0 := by simpa [Real.sinh_eq_zero] using ht0
    have hsq := Real.cosh_sq_sub_sinh_sq t
    have hpos : 0 < Real.cosh t := Real.cosh_pos t
    nlinarith [sq_pos_iff.mpr hs_ne]
  refine ⟨t, ⟨hball_sub ht_delta,
    mul_ne_zero (mt (real_tanh_eq_zero (θ t)).mp hθt) hcosh_ne⟩, ?_⟩
  rw [dist_comm]
  exact lt_of_lt_of_le ht_delta (min_le_left _ _)

private lemma contDiffOn_lightconeCircle {I : Set ℝ} (n : ℕ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ ![1, Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)]) I ∧
      ContDiffOn ℝ ∞ (fun t : ℝ ↦ ![1, -Real.cos ((n : ℝ) * t), -Real.sin ((n : ℝ) * t)]) I := by
  have hlin : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (n : ℝ) * t) I := contDiffOn_const.mul contDiffOn_id
  have hcos := Real.contDiff_cos.contDiffOn.comp hlin (Set.mapsTo_univ _ _)
  have hsin := Real.contDiff_sin.contDiffOn.comp hlin (Set.mapsTo_univ _ _)
  refine ⟨?_, ?_⟩ <;> rw [contDiffOn_pi] <;> intro i <;> fin_cases i
  · exact contDiffOn_const
  · exact hcos
  · exact hsin
  · exact contDiffOn_const
  · exact hcos.neg
  · exact hsin.neg

private lemma lightconeCircle_mem_Delta4 (n : ℕ) (t : ℝ) :
    (![1, Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)],
      ![1, -Real.cos ((n : ℝ) * t), -Real.sin ((n : ℝ) * t)]) ∈ Delta4 := by
  refine ⟨⟨fun hz ↦ by have := congr_fun hz 0; norm_num at this, ?_⟩,
    ⟨fun hz ↦ by have := congr_fun hz 0; norm_num at this, ?_⟩, ?_⟩ <;>
    simp [minkowskiInner_apply] <;> nlinarith [Real.cos_sq_add_sin_sq ((n : ℝ) * t)]

/-! ### 2. Example 1 (`n ≠ m` and `n = m`) -/

/-- Repaired base curve `γ` in Section 3 (`Example 1`, case `n ≠ m`): the third coordinate
carries `+ (q / 2)` (repaired from printed `- (q / 2)` so `γ'(t) = α(t) ℓ^+(t) + β(t) ℓ^-(t)`). -/
def example1GammaNe (p q : ℝ) (n m : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  ![-(p / m) * Real.cos (m * t),
    -(q / 2) * (Real.cos (((m : ℝ) - n) * t) / ((m : ℝ) - n) +
      Real.cos (((m : ℝ) + n) * t) / ((m : ℝ) + n)),
    (q / 2) * (Real.sin (((m : ℝ) - n) * t) / ((m : ℝ) - n) -
      Real.sin (((m : ℝ) + n) * t) / ((m : ℝ) + n))]

/-- Base curve `γ` in Section 3 (`Example 1`, case `n = m`). -/
def example1GammaEq (p q : ℝ) (m : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  ![-(p / m) * Real.cos (m * t), -(q / (4 * m)) * Real.cos (2 * m * t),
    (q / 2) * t - (q / (4 * m)) * Real.sin (2 * m * t)]

/-- Lightlike vector `ℓ^+(t) = (1, cos nt, sin nt)` of `Example 1`. -/
def example1Lp (n : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  ![1, Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)]

/-- Lightlike vector `ℓ^-(t) = (1, -cos nt, -sin nt)` of `Example 1`. -/
def example1Lm (n : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  ![1, -Real.cos ((n : ℝ) * t), -Real.sin ((n : ℝ) * t)]

theorem example1GammaNe_def (p q : ℝ) (n m : ℕ) (t : ℝ) :
    example1GammaNe p q n m t =
      ![-(p / m) * Real.cos (m * t),
        -(q / 2) * (Real.cos (((m : ℝ) - n) * t) / ((m : ℝ) - n) +
          Real.cos (((m : ℝ) + n) * t) / ((m : ℝ) + n)),
        (q / 2) * (Real.sin (((m : ℝ) - n) * t) / ((m : ℝ) - n) -
          Real.sin (((m : ℝ) + n) * t) / ((m : ℝ) + n))] := rfl

theorem example1GammaEq_def (p q : ℝ) (m : ℕ) (t : ℝ) :
    example1GammaEq p q m t =
      ![-(p / m) * Real.cos (m * t), -(q / (4 * m)) * Real.cos (2 * m * t),
        (q / 2) * t - (q / (4 * m)) * Real.sin (2 * m * t)] := rfl

theorem example1Lp_def (n : ℕ) (t : ℝ) :
    example1Lp n t = ![1, Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)] := rfl

theorem example1Lm_def (n : ℕ) (t : ℝ) :
    example1Lm n t = ![1, -Real.cos ((n : ℝ) * t), -Real.sin ((n : ℝ) * t)] := rfl

private lemma hasDerivAt_example1GammaNe (p q : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hnm : n ≠ m) (t : ℝ) :
    HasDerivAt (example1GammaNe p q n m)
      (((p + q) / 2 * Real.sin (m * t)) • example1Lp n t +
        ((p - q) / 2 * Real.sin (m * t)) • example1Lm n t) t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm.symm)
  have hmpn : (m : ℝ) + n ≠ 0 := by positivity
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 =>
      have hd : HasDerivAt (fun s ↦ -(p / m) * Real.cos (m * s)) (p * Real.sin (m * t)) t := by
        have h1 := ((hasDerivAt_id t).const_mul (m : ℝ)).cos.const_mul (-(p / m))
        refine h1.congr_deriv ?_
        simp only [id_eq]
        field_simp [hm0]
      refine hd.congr_deriv ?_
      simp [example1Lp, example1Lm]
      ring
  | 1 =>
      have hd1 : HasDerivAt (fun s ↦ Real.cos (((m : ℝ) - n) * s) / ((m : ℝ) - n))
          (-Real.sin (((m : ℝ) - n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) - n)).cos.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmn]
      have hd2 : HasDerivAt (fun s ↦ Real.cos (((m : ℝ) + n) * s) / ((m : ℝ) + n))
          (-Real.sin (((m : ℝ) + n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) + n)).cos.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmpn]
      refine ((hd1.add hd2).const_mul (-(q / 2))).congr_deriv ?_
      have htrig : Real.sin (((m : ℝ) - n) * t) + Real.sin (((m : ℝ) + n) * t) =
          2 * Real.sin ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) := by
        rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
      change -(q / 2) * (-Real.sin (((m : ℝ) - n) * t) + -Real.sin (((m : ℝ) + n) * t)) = _
      simp only [example1Lp, example1Lm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (q / 2) * htrig
  | 2 =>
      have hd1 : HasDerivAt (fun s ↦ Real.sin (((m : ℝ) - n) * s) / ((m : ℝ) - n))
          (Real.cos (((m : ℝ) - n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) - n)).sin.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmn]
      have hd2 : HasDerivAt (fun s ↦ Real.sin (((m : ℝ) + n) * s) / ((m : ℝ) + n))
          (Real.cos (((m : ℝ) + n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) + n)).sin.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmpn]
      refine ((hd1.sub hd2).const_mul (q / 2)).congr_deriv ?_
      have htrig : Real.cos (((m : ℝ) - n) * t) - Real.cos (((m : ℝ) + n) * t) =
          2 * Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) := by
        rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
      change (q / 2) * (Real.cos (((m : ℝ) - n) * t) - Real.cos (((m : ℝ) + n) * t)) = _
      simp [example1Lp, example1Lm]
      linear_combination (q / 2) * htrig

private lemma hasDerivAt_example1GammaEq (p q : ℝ) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (example1GammaEq p q m)
      (((p + q) / 2 * Real.sin (m * t)) • example1Lp m t +
        ((p - q) / 2 * Real.sin (m * t)) • example1Lm m t) t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 =>
      have hd : HasDerivAt (fun s ↦ -(p / m) * Real.cos (m * s)) (p * Real.sin (m * t)) t := by
        refine (((hasDerivAt_id t).const_mul (m : ℝ)).cos.const_mul (-(p / m))).congr_deriv ?_
        simp only [id_eq]
        field_simp [hm0]
      refine hd.congr_deriv ?_
      simp [example1Lp, example1Lm]; ring
  | 1 =>
      have hd : HasDerivAt (fun s ↦ -(q / (4 * m)) * Real.cos (2 * m * s))
          ((q / 2) * Real.sin (2 * m * t)) t := by
        refine (((hasDerivAt_id t).const_mul (2 * (m : ℝ))).cos.const_mul
          (-(q / (4 * m)))).congr_deriv ?_
        simp only [id_eq, mul_assoc]
        field_simp [hm0]
        ring
      refine hd.congr_deriv ?_
      have hsin2 : Real.sin (2 * (m : ℝ) * t) = 2 * Real.sin (m * t) * Real.cos (m * t) := by
        rw [mul_assoc (2 : ℝ), Real.sin_two_mul]
      simp only [example1Lp, example1Lm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination (q / 2) * hsin2
  | 2 =>
      have hd1 : HasDerivAt (fun s ↦ (q / 2) * s) (q / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (q / 2)
      have hd2 : HasDerivAt (fun s ↦ (q / (4 * m)) * Real.sin (2 * m * s))
          ((q / 2) * Real.cos (2 * m * t)) t := by
        refine (((hasDerivAt_id t).const_mul (2 * (m : ℝ))).sin.const_mul
          (q / (4 * m))).congr_deriv ?_
        simp only [id_eq, mul_assoc]
        field_simp [hm0]
        ring
      refine (hd1.sub hd2).congr_deriv ?_
      have hcos2 : 1 - Real.cos (2 * (m : ℝ) * t) = 2 * Real.sin (m * t) ^ 2 := by
        rw [mul_assoc (2 : ℝ), Real.cos_two_mul']
        linear_combination -Real.cos_sq_add_sin_sq ((m : ℝ) * t)
      simp [example1Lp, example1Lm]
      linear_combination (q / 2) * hcos2

/-- **Section 3 (`Example 1`, `n ≠ m`)**: `(example1GammaNe p q n m, example1Lp n, example1Lm n)`
is a lightcone framed curve on any open interval `I`, with exact curvatures
`(0, -n/2, n/2, (p+q)/2 sin mt, (p-q)/2 sin mt)` and `(κ^T, κ^S, a, b) = (0, -n, p sin mt,
q sin mt)`. -/
theorem example1Ne_isLightconeFramedCurve {I : Set ℝ} (hI : IsOpen I) (p q : ℝ) {n m : ℕ}
    (hm : 1 ≤ m) (hnm : n ≠ m) :
    let γ := example1GammaNe p q n m
    let lp := example1Lp n
    let lm := example1Lm n
    IsLightconeFramedCurve I γ lp lm ∧
      ∀ t ∈ I, kappa1 lp lm t = 0 ∧ kappa2 lp lm t = -(n : ℝ) / 2 ∧
        kappa3 lp lm t = (n : ℝ) / 2 ∧
        alphaCoeff γ lm t = (p + q) / 2 * Real.sin (m * t) ∧
        betaCoeff γ lp t = (p - q) / 2 * Real.sin (m * t) ∧
        kappaT lp lm t = 0 ∧ kappaS lp lm t = -(n : ℝ) ∧
        aCoeff γ lp lm t = p * Real.sin (m * t) ∧ bCoeff γ lp lm t = q * Real.sin (m * t) := by
  intro γ lp lm
  have hfr := contDiffOn_lightconeCircle (I := I) n
  have hα_cd : ContDiffOn ℝ ∞ (fun t ↦ (p + q) / 2 * Real.sin (m * t)) I :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
  have hβ_cd : ContDiffOn ℝ ∞ (fun t ↦ (p - q) / 2 * Real.sin (m * t)) I :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
  have hγ_cd : ContDiffOn ℝ ∞ γ I := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_const.mul
        (Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
    · exact contDiffOn_const.mul
        (((Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).div_const
            ((m : ℝ) - n)).add
          ((Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).div_const
            ((m : ℝ) + n)))
    · exact contDiffOn_const.mul
        (((Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).div_const
            ((m : ℝ) - n)).sub
          ((Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).div_const
            ((m : ℝ) + n)))
  have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := fun t _ ↦ lightconeCircle_mem_Delta4 n t
  refine ⟨⟨hγ_cd, hfr.1, hfr.2, h4, _, _, hα_cd, hβ_cd,
      fun t _ ↦ hasDerivAt_example1GammaNe p q hm hnm t⟩, fun t ht ↦ ?_⟩
  have hcirc := curvatures_of_lightconeCircleFrame hI (lp := lp) (lm := lm)
    (θ := fun s ↦ (n : ℝ) * s) (contDiffOn_const.mul contDiffOn_id)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) t ht
  have hd_mul : deriv (fun s : ℝ ↦ (n : ℝ) * s) t = (n : ℝ) := by
    have hd : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact hd.deriv
  have hk1 : kappa1 lp lm t = 0 := hcirc.2.1
  have hk2 : kappa2 lp lm t = -(n : ℝ) / 2 := by rw [hcirc.2.2.1, hd_mul]
  have hk3 : kappa3 lp lm t = (n : ℝ) / 2 := by rw [hcirc.2.2.2, hd_mul]
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4 t ht) (hasDerivAt_example1GammaNe p q hm hnm t)
  refine ⟨hk1, hk2, hk3, hαβ.1.symm, hαβ.2.symm, ?_, ?_, ?_, ?_⟩
  · rw [kappaT_def, hk2, hk3]; ring
  · rw [kappaS_def, hk2, hk3]; ring
  · rw [aCoeff_def, ← hαβ.1, ← hαβ.2]; ring
  · rw [bCoeff_def, ← hαβ.1, ← hαβ.2]; ring

/-- **Section 3 (`Example 1`, `n = m`)**: `(example1GammaEq p q m, example1Lp m, example1Lm m)`
is a lightcone framed curve on any open interval `I`, with the exact same curvature formulas as the
`n ≠ m` case (`n = m`). -/
theorem example1Eq_isLightconeFramedCurve {I : Set ℝ} (hI : IsOpen I) (p q : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    let γ := example1GammaEq p q m
    let lp := example1Lp m
    let lm := example1Lm m
    IsLightconeFramedCurve I γ lp lm ∧
      ∀ t ∈ I, kappa1 lp lm t = 0 ∧ kappa2 lp lm t = -(m : ℝ) / 2 ∧
        kappa3 lp lm t = (m : ℝ) / 2 ∧
        alphaCoeff γ lm t = (p + q) / 2 * Real.sin (m * t) ∧
        betaCoeff γ lp t = (p - q) / 2 * Real.sin (m * t) ∧
        kappaT lp lm t = 0 ∧ kappaS lp lm t = -(m : ℝ) ∧
        aCoeff γ lp lm t = p * Real.sin (m * t) ∧ bCoeff γ lp lm t = q * Real.sin (m * t) := by
  intro γ lp lm
  have hfr := contDiffOn_lightconeCircle (I := I) m
  have hα_cd : ContDiffOn ℝ ∞ (fun t ↦ (p + q) / 2 * Real.sin (m * t)) I :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
  have hβ_cd : ContDiffOn ℝ ∞ (fun t ↦ (p - q) / 2 * Real.sin (m * t)) I :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
  have hγ_cd : ContDiffOn ℝ ∞ γ I := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_const.mul
        (Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
    · exact contDiffOn_const.mul
        (Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id))
    · exact (contDiffOn_const.mul contDiffOn_id).sub (contDiffOn_const.mul
        (Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)))
  have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := fun t _ ↦ lightconeCircle_mem_Delta4 m t
  refine ⟨⟨hγ_cd, hfr.1, hfr.2, h4, _, _, hα_cd, hβ_cd,
      fun t _ ↦ hasDerivAt_example1GammaEq p q hm t⟩, fun t ht ↦ ?_⟩
  have hcirc := curvatures_of_lightconeCircleFrame hI (lp := lp) (lm := lm)
    (θ := fun s ↦ (m : ℝ) * s) (contDiffOn_const.mul contDiffOn_id)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) t ht
  have hd_mul : deriv (fun s : ℝ ↦ (m : ℝ) * s) t = (m : ℝ) := by
    have hd : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    exact hd.deriv
  have hk1 : kappa1 lp lm t = 0 := hcirc.2.1
  have hk2 : kappa2 lp lm t = -(m : ℝ) / 2 := by rw [hcirc.2.2.1, hd_mul]
  have hk3 : kappa3 lp lm t = (m : ℝ) / 2 := by rw [hcirc.2.2.2, hd_mul]
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4 t ht) (hasDerivAt_example1GammaEq p q hm t)
  refine ⟨hk1, hk2, hk3, hαβ.1.symm, hαβ.2.symm, ?_, ?_, ?_, ?_⟩
  · rw [kappaT_def, hk2, hk3]; ring
  · rw [kappaS_def, hk2, hk3]; ring
  · rw [aCoeff_def, ← hαβ.1, ← hαβ.2]; ring
  · rw [bCoeff_def, ← hαβ.1, ← hαβ.2]; ring

private theorem example1_bertrand_of_curvatures {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (p q : ℝ) {n m : ℕ} (hn : 1 ≤ n)
    (hcurv : ∀ t ∈ I, kappa1 lp lm t = 0 ∧ kappa2 lp lm t = -(n : ℝ) / 2 ∧
      kappa3 lp lm t = (n : ℝ) / 2 ∧
      alphaCoeff γ lm t = (p + q) / 2 * Real.sin (m * t) ∧
      betaCoeff γ lp t = (p - q) / 2 * Real.sin (m * t)) :
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ k t / n * (p - q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ -(k t / n) * (p + q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p + q) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p - q) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    IsBertrandCurve I γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ p * Real.tanh (θ t) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ (q - p * Real.tanh (θ t)) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) ∧
    IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_cd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.sin ((m : ℝ) * t)) I :=
    Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk lam hdnz
    have hlam : ContDiffOn ℝ ∞ lam I := (((hk.div_const _).mul contDiffOn_const).mul hsin_cd)
    have h1 : IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) := by
      rw [isBertrandCurve_lp_lp_iff hI h]
      refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
      obtain ⟨_, _, hk3, _, hβ⟩ := hcurv t ht
      dsimp only [lam]
      rw [hk3, hβ]
      field_simp [hn0]
    exact ⟨h1, isBertrandCurve_lp_lp_iff_lp_lm.mp h1⟩
  · intro k hk lam hdnz
    have hlam : ContDiffOn ℝ ∞ lam I :=
      ((((hk.div_const _).neg).mul contDiffOn_const).mul hsin_cd)
    have h1 : IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) := by
      rw [isBertrandCurve_lm_lp_iff hI h]
      refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
      obtain ⟨_, hk2, _, hα, _⟩ := hcurv t ht
      dsimp only [lam]
      rw [hk2, hα]
      field_simp [hn0]
    exact ⟨h1, isBertrandCurve_lm_lp_iff_lm_lm.mp h1⟩
  · intro k hk lam hdnz
    have hlam : ContDiffOn ℝ ∞ lam I :=
      ((((hk.mul contDiffOn_const).add contDiffOn_const).div_const _).mul hsin_cd)
    have h1 : IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) := by
      rw [isBertrandCurve_tildeLp_lp_iff hI h]
      refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
      obtain ⟨hk1, hk2, hk3, hα, hβ⟩ := hcurv t ht
      dsimp only [lam]
      rw [hk1, hk2, hk3, hα, hβ]
      field_simp [hn0]
      ring
    exact ⟨h1, isBertrandCurve_tildeLp_lp_iff_tildeLp_lm.mp h1⟩
  · intro k hk lam hdnz
    have hlam : ContDiffOn ℝ ∞ lam I :=
      ((((hk.mul contDiffOn_const).sub contDiffOn_const).div_const _).mul hsin_cd)
    have h1 : IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
      rw [isBertrandCurve_tildeLm_lp_iff hI h]
      refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
      obtain ⟨hk1, hk2, hk3, hα, hβ⟩ := hcurv t ht
      dsimp only [lam]
      rw [hk1, hk2, hk3, hα, hβ]
      field_simp [hn0]
      ring
    exact ⟨h1, isBertrandCurve_tildeLm_lp_iff_tildeLm_lm.mp h1⟩
  · rw [isBertrandCurve_nT_iff hI h]
    refine ⟨fun _ ↦ 1, fun _ ↦ (n : ℝ) * Real.pi, contDiffOn_const, contDiffOn_const,
      denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero), fun t ht ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, _, _⟩ := hcurv t ht
    rw [hk1, hk2, hk3, Real.sin_nat_mul_pi]
    ring
  · intro θ hθ lam hdnz
    have htanh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.tanh (θ t)) I :=
      ((Real.contDiff_sinh.comp_contDiffOn hθ).div (Real.contDiff_cosh.comp_contDiffOn hθ)
        fun t _ ↦ (Real.cosh_pos _).ne').congr fun t _ ↦ Real.tanh_eq_sinh_div_cosh (θ t)
    have hlam : ContDiffOn ℝ ∞ lam I :=
      (((contDiffOn_const.mul htanh_cd).div_const _).mul hsin_cd)
    rw [isBertrandCurve_nS_iff hI h]
    refine ⟨lam, θ, hlam, hθ, hdnz, fun t ht ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, hα, hβ⟩ := hcurv t ht
    dsimp only [lam]
    rw [hk1, hk2, hk3, hα, hβ, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (θ t) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hn0, hch]
    ring
  · intro θ hθ lam hdnz
    have htanh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.tanh (θ t)) I :=
      ((Real.contDiff_sinh.comp_contDiffOn hθ).div (Real.contDiff_cosh.comp_contDiffOn hθ)
        fun t _ ↦ (Real.cosh_pos _).ne').congr fun t _ ↦ Real.tanh_eq_sinh_div_cosh (θ t)
    have hlam : ContDiffOn ℝ ∞ lam I :=
      (((contDiffOn_const.sub (contDiffOn_const.mul htanh_cd)).div_const _).mul hsin_cd)
    rw [isBertrandCurve_nVec_nS_iff hI h]
    refine ⟨lam, θ, hlam, hθ, hdnz, fun t ht ↦ ?_⟩
    obtain ⟨_, hk2, hk3, hα, hβ⟩ := hcurv t ht
    dsimp only [lam]
    rw [hk2, hk3, hα, hβ, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (θ t) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hn0, hch]
    ring
  · exact isBertrandCurve_nS_nVec hI h
  · exact isBertrandCurve_nVec hI h

/-- **Section 3 (`Example 1`, `n ≠ m`)**: all 13 Bertrand mate characterizations for
`(example1GammaNe p q n m, example1Lp n, example1Lm n)` on any open interval `I`. -/
theorem example1Ne_bertrand_types {I : Set ℝ} (hI : IsOpenInterval I) (p q : ℝ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) :
    let γ := example1GammaNe p q n m
    let lp := example1Lp n
    let lm := example1Lm n
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ k t / n * (p - q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ -(k t / n) * (p + q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p + q) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p - q) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    IsBertrandCurve I γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ p * Real.tanh (θ t) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ (q - p * Real.tanh (θ t)) / n * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) ∧
    IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  have hc := example1Ne_isLightconeFramedCurve hI.isOpen p q hm hnm
  exact example1_bertrand_of_curvatures hI hc.1 p q hn
    fun t ht ↦ ⟨(hc.2 t ht).1, (hc.2 t ht).2.1, (hc.2 t ht).2.2.1,
      (hc.2 t ht).2.2.2.1, (hc.2 t ht).2.2.2.2.1⟩

/-- **Section 3 (`Example 1`, `n = m`)**: all 13 Bertrand mate characterizations for
`(example1GammaEq p q m, example1Lp m, example1Lm m)` on any open interval `I`. -/
theorem example1Eq_bertrand_types {I : Set ℝ} (hI : IsOpenInterval I) (p q : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    let γ := example1GammaEq p q m
    let lp := example1Lp m
    let lm := example1Lm m
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ k t / m * (p - q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ -(k t / m) * (p + q) * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p + q) / m * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    (∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k I →
      let lam : ℝ → ℝ := fun t ↦ (k t * p - q) / m * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ∧
        IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar)) ∧
    IsBertrandCurve I γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ p * Real.tanh (θ t) / m * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ I →
      let lam : ℝ → ℝ := fun t ↦ (q - p * Real.tanh (θ t)) / m * Real.sin (m * t)
      DenseNonzeroOn I lam →
      IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) ∧
    IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  have hc := example1Eq_isLightconeFramedCurve hI.isOpen p q hm
  exact example1_bertrand_of_curvatures hI hc.1 p q hm
    fun t ht ↦ ⟨(hc.2 t ht).1, (hc.2 t ht).2.1, (hc.2 t ht).2.2.1,
      (hc.2 t ht).2.2.2.1, (hc.2 t ht).2.2.2.2.1⟩

/-- Concrete parameter witness (`p = 3, q = 1, n = 1, m = 2`) showing that all 13 Bertrand
characterizations hold jointly and unconditionally on `ℝ` for `example1GammaNe`. -/
theorem example1_all_bertrand_concrete :
    let γ := example1GammaNe 3 1 1 2
    let lp := example1Lp 1
    let lm := example1Lm 1
    IsBertrandCurve Set.univ γ lp lm lp (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm lp (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm lm (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  have hb := example1Ne_bertrand_types isOpenInterval_univ 3 1 (n := 1) (m := 2)
    (by decide) (by decide) (by decide)
  have hdnz : ∀ c : ℝ, c ≠ 0 → DenseNonzeroOn Set.univ (fun t ↦ c * Real.sin ((2 : ℕ) * t)) :=
    fun c hc ↦ denseNonzeroOn_mul_sin_mul isOpen_univ continuousOn_const
      (denseNonzeroOn_of_ne_zero (fun _ _ ↦ hc)) (by decide)
  obtain ⟨h1, h2⟩ := hb.1 (contDiffOn_const (c := (1 : ℝ))) (by
    rw [show (fun t ↦ (1 : ℝ) / (1 : ℕ) * (3 - 1) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ 2 * Real.sin ((2 : ℕ) * t) from by ext t; norm_num]
    exact hdnz 2 (by norm_num))
  obtain ⟨h3, h4⟩ := hb.2.1 (contDiffOn_const (c := (1 : ℝ))) (by
    rw [show (fun t ↦ -((1 : ℝ) / (1 : ℕ)) * (3 + 1) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ (-4) * Real.sin ((2 : ℕ) * t) from by ext t; norm_num]
    exact hdnz (-4) (by norm_num))
  obtain ⟨h5, h6⟩ := hb.2.2.1 (contDiffOn_const (c := (1 : ℝ))) (by
    rw [show (fun t ↦ ((1 : ℝ) * 3 + 1) / (1 : ℕ) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ 4 * Real.sin ((2 : ℕ) * t) from by ext t; norm_num]
    exact hdnz 4 (by norm_num))
  obtain ⟨h7, h8⟩ := hb.2.2.2.1 (contDiffOn_const (c := (1 : ℝ))) (by
    rw [show (fun t ↦ ((1 : ℝ) * 3 - 1) / (1 : ℕ) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ 2 * Real.sin ((2 : ℕ) * t) from by ext t; norm_num]
    exact hdnz 2 (by norm_num))
  have h9 := hb.2.2.2.2.1
  have h10 := hb.2.2.2.2.2.1 (contDiffOn_const (c := (1 : ℝ))) (by
    rw [show (fun t ↦ (3 : ℝ) * Real.tanh 1 / (1 : ℕ) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ (3 * Real.tanh 1) * Real.sin ((2 : ℕ) * t) from by ext t; norm_num]
    exact hdnz (3 * Real.tanh 1)
      (mul_ne_zero (by norm_num) (mt (real_tanh_eq_zero 1).mp one_ne_zero)))
  have h11 := hb.2.2.2.2.2.2.1 (contDiffOn_const (c := (0 : ℝ))) (by
    rw [show (fun t ↦ (1 - 3 * Real.tanh (0 : ℝ)) / (1 : ℕ) * Real.sin ((2 : ℕ) * t)) =
      fun t ↦ 1 * Real.sin ((2 : ℕ) * t) from by ext t; norm_num [Real.tanh_zero]]
    exact hdnz 1 one_ne_zero)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2⟩

/-! ### 3. Example 2: General Integral Family, `sin` Curve, and `sinh` Curve -/

/-- Auxiliary antiderivative `K(t) = ∫_{t₀}^t κ₃(s) ds` for the general integral curve in
Section 3 (`Example 2`). -/
def example2K (k3 : ℝ → ℝ) (t₀ t : ℝ) : ℝ := ∫ s in t₀..t, k3 s

/-- Base curve `γ` for the general integral family in Section 3 (`Example 2`). -/
def example2Gamma (k3 α β : ℝ → ℝ) (t₀ t : ℝ) : Fin 3 → ℝ :=
  ![∫ s in t₀..t, (α s * example2K k3 t₀ s ^ 2 + α s + β s),
    ∫ s in t₀..t, (-(α s * example2K k3 t₀ s ^ 2) + α s - β s),
    2 * ∫ s in t₀..t, (α s * example2K k3 t₀ s)]

/-- Lightlike vector `ℓ^+(t) = (K² + 1, -K² + 1, 2 K)` for `Example 2`. -/
def example2Lp (k3 : ℝ → ℝ) (t₀ t : ℝ) : Fin 3 → ℝ :=
  ![example2K k3 t₀ t ^ 2 + 1, -(example2K k3 t₀ t ^ 2) + 1, 2 * example2K k3 t₀ t]

/-- Constant lightlike vector `ℓ^-(t) = (1, -1, 0)` for `Example 2`. -/
def example2Lm (_ : ℝ) : Fin 3 → ℝ := ![1, -1, 0]

theorem example2K_def (k3 : ℝ → ℝ) (t₀ t : ℝ) : example2K k3 t₀ t = ∫ s in t₀..t, k3 s := rfl

theorem example2Gamma_def (k3 α β : ℝ → ℝ) (t₀ t : ℝ) :
    example2Gamma k3 α β t₀ t =
      ![∫ s in t₀..t, (α s * example2K k3 t₀ s ^ 2 + α s + β s),
        ∫ s in t₀..t, (-(α s * example2K k3 t₀ s ^ 2) + α s - β s),
        2 * ∫ s in t₀..t, (α s * example2K k3 t₀ s)] := rfl

theorem example2Lp_def (k3 : ℝ → ℝ) (t₀ t : ℝ) :
    example2Lp k3 t₀ t =
      ![example2K k3 t₀ t ^ 2 + 1, -(example2K k3 t₀ t ^ 2) + 1, 2 * example2K k3 t₀ t] := rfl

theorem example2Lm_def (t : ℝ) : example2Lm t = ![1, -1, 0] := rfl

/-- **Section 3 (`Example 2`, general integral family)**: `(example2Gamma, example2Lp, example2Lm)`
is a lightcone framed curve on any open interval `I` containing `t₀` with exact curvatures
`(0, 0, κ₃, α, β)` and `(κ^T, κ^S, a, b) = (κ₃, -κ₃, α + β, α - β)`. -/
theorem example2_isLightconeFramedCurve {I : Set ℝ} (hI : IsOpenInterval I) {k3 α β : ℝ → ℝ}
    (hk3 : ContDiffOn ℝ ∞ k3 I) (hα : ContDiffOn ℝ ∞ α I) (hβ : ContDiffOn ℝ ∞ β I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let γ := example2Gamma k3 α β t₀
    let lp := example2Lp k3 t₀
    let lm := example2Lm
    IsLightconeFramedCurve I γ lp lm ∧
      ∀ t ∈ I, nVec lp lm t = ![example2K k3 t₀ t, -example2K k3 t₀ t, 1] ∧
        kappa1 lp lm t = 0 ∧ kappa2 lp lm t = 0 ∧ kappa3 lp lm t = k3 t ∧
        alphaCoeff γ lm t = α t ∧ betaCoeff γ lp t = β t ∧
        kappaT lp lm t = k3 t ∧ kappaS lp lm t = -k3 t ∧
        aCoeff γ lp lm t = α t + β t ∧ bCoeff γ lp lm t = α t - β t := by
  intro γ lp lm
  let K := example2K k3 t₀
  have hK_cd : ContDiffOn ℝ ∞ K I := hI.contDiffOn_intervalIntegral hk3 ht₀
  have hf0_cd : ContDiffOn ℝ ∞ (fun s ↦ α s * K s ^ 2 + α s + β s) I :=
    ((hα.mul (hK_cd.pow 2)).add hα).add hβ
  have hf1_cd : ContDiffOn ℝ ∞ (fun s ↦ -(α s * K s ^ 2) + α s - β s) I :=
    (((hα.mul (hK_cd.pow 2)).neg).add hα).sub hβ
  have hf2_cd : ContDiffOn ℝ ∞ (fun s ↦ α s * K s) I := hα.mul hK_cd
  have hγ_cd : ContDiffOn ℝ ∞ γ I := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact hI.contDiffOn_intervalIntegral hf0_cd ht₀
    · exact hI.contDiffOn_intervalIntegral hf1_cd ht₀
    · exact contDiffOn_const.mul (hI.contDiffOn_intervalIntegral hf2_cd ht₀)
  have hlp_cd : ContDiffOn ℝ ∞ lp I := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (hK_cd.pow 2).add contDiffOn_const
    · exact ((hK_cd.pow 2).neg).add contDiffOn_const
    · exact contDiffOn_const.mul hK_cd
  have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := by
    intro t _
    refine ⟨⟨fun hz ↦ by
        have := congr_fun hz 0
        simp only [lp, example2Lp, Pi.zero_apply, Matrix.cons_val_zero] at this
        nlinarith [sq_nonneg (K t)], ?_⟩,
      ⟨fun hz ↦ by have := congr_fun hz 0; norm_num [lm, example2Lm] at this, ?_⟩, ?_⟩
    · simp only [lp, example2Lp, minkowskiInner_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [lm, example2Lm, minkowskiInner_apply]; norm_num
    · simp only [lp, example2Lp, lm, example2Lm, minkowskiInner_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hγ_deriv : ∀ t ∈ I, HasDerivAt γ (α t • lp t + β t • lm t) t := by
    intro t ht
    have hd0 := hI.hasDerivAt_intervalIntegral hf0_cd.continuousOn ht₀ ht
    have hd1 := hI.hasDerivAt_intervalIntegral hf1_cd.continuousOn ht₀ ht
    have hd2 := (hI.hasDerivAt_intervalIntegral hf2_cd.continuousOn ht₀ ht).const_mul 2
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · refine hd0.congr_deriv ?_; simp [lp, example2Lp, lm, example2Lm, K]; ring
    · refine hd1.congr_deriv ?_; simp [lp, example2Lp, lm, example2Lm, K]; ring
    · refine hd2.congr_deriv ?_; simp [lp, example2Lp, lm, example2Lm, K]; ring
  have hcurve : IsLightconeFramedCurve I γ lp lm :=
    ⟨hγ_cd, hlp_cd, contDiffOn_const, h4, α, β, hα, hβ, hγ_deriv⟩
  refine ⟨hcurve, fun t ht ↦ ?_⟩
  have hn : nVec lp lm t = ![K t, -K t, 1] := by
    rw [nVec_def]
    ext i; fin_cases i <;> simp [lp, example2Lp, lm, example2Lm, K]; ring
  have hdK : HasDerivAt K (k3 t) t :=
    hI.hasDerivAt_intervalIntegral hk3.continuousOn ht₀ ht
  have hdlp : HasDerivAt lp ((0 : ℝ) • lp t + (2 * k3 t) • nVec lp lm t) t := by
    rw [hn, hasDerivAt_pi]
    intro i; fin_cases i
    · exact ((hdK.pow 2).add_const 1).congr_deriv (by simp; ring)
    · exact ((hdK.pow 2).fun_neg.add_const 1).congr_deriv (by simp; ring)
    · exact (hdK.const_mul 2).congr_deriv (by simp)
  have hdlm : HasDerivAt lm ((-0 : ℝ) • lm t + (2 * (0 : ℝ)) • nVec lp lm t) t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> simpa [lm, example2Lm] using hasDerivAt_const t _
  have hk := eq_kappa_of_hasDerivAt (h4 t ht) hdlp hdlm
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4 t ht) (hγ_deriv t ht)
  refine ⟨hn, hk.1.symm, hk.2.1.symm, hk.2.2.symm, hαβ.1.symm, hαβ.2.symm, ?_, ?_, ?_, ?_⟩
  · rw [kappaT_def, ← hk.2.1, ← hk.2.2, zero_add]
  · rw [kappaS_def, ← hk.2.1, ← hk.2.2, zero_sub]
  · rw [aCoeff_def, ← hαβ.1, ← hαβ.2]
  · rw [bCoeff_def, ← hαβ.1, ← hαβ.2]

/-- **Section 3 (`Example 2`)**: every curve in the general integral family has `κ₂ = 0`, so it
is always an `(ℓ^-, ℓ̄^+)`- and `(ℓ^-, ℓ̄^-)`-Bertrand lightcone framed curve. -/
theorem example2_isBertrandCurve_lm_lp {I : Set ℝ} (hI : IsOpenInterval I) {k3 α β : ℝ → ℝ}
    (hk3 : ContDiffOn ℝ ∞ k3 I) (hα : ContDiffOn ℝ ∞ α I) (hβ : ContDiffOn ℝ ∞ β I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let γ := example2Gamma k3 α β t₀
    let lp := example2Lp k3 t₀
    let lm := example2Lm
    IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar) := by
  intro γ lp lm
  have hc := example2_isLightconeFramedCurve hI hk3 hα hβ ht₀
  have h1 : IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) := by
    rw [isBertrandCurve_lm_lp_iff hI hc.1]
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, contDiffOn_const, contDiffOn_const,
      denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero), fun t ht ↦ ?_⟩
    rw [(hc.2 t ht).2.2.1, zero_mul, mul_zero]
  exact ⟨h1, isBertrandCurve_lm_lp_iff_lm_lm.mp h1⟩

/-- Base curve `γ` for the mixed-type `sin` specialization in Section 3 (`Example 2`). -/
def example2SinGamma (t : ℝ) : Fin 3 → ℝ :=
  ![-(1 / 4 : ℝ) * Real.cos t ^ 4 - (1 / 2 : ℝ) * Real.cos t ^ 2 + Real.sin t,
    (1 / 4 : ℝ) * Real.cos t ^ 4 - (1 / 2 : ℝ) * Real.cos t ^ 2 - Real.sin t,
    (2 / 3 : ℝ) * Real.cos t ^ 3]

/-- Lightlike vector `ℓ^+(t) = (cos² t + 1, -cos² t + 1, -2 cos t)` of the `sin` curve. -/
def example2SinLp (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cos t ^ 2 + 1, -(Real.cos t ^ 2) + 1, -2 * Real.cos t]

/-- Constant lightlike vector `ℓ^-(t) = (1, -1, 0)` of the `sin` curve. -/
def example2SinLm (_ : ℝ) : Fin 3 → ℝ := ![1, -1, 0]

theorem example2SinGamma_def (t : ℝ) :
    example2SinGamma t =
      ![-(1 / 4 : ℝ) * Real.cos t ^ 4 - (1 / 2 : ℝ) * Real.cos t ^ 2 + Real.sin t,
        (1 / 4 : ℝ) * Real.cos t ^ 4 - (1 / 2 : ℝ) * Real.cos t ^ 2 - Real.sin t,
        (2 / 3 : ℝ) * Real.cos t ^ 3] := rfl

theorem example2SinLp_def (t : ℝ) :
    example2SinLp t = ![Real.cos t ^ 2 + 1, -(Real.cos t ^ 2) + 1, -2 * Real.cos t] := rfl

theorem example2SinLm_def (t : ℝ) : example2SinLm t = ![1, -1, 0] := rfl

private lemma hasDerivAt_example2SinGamma (t : ℝ) :
    HasDerivAt example2SinGamma
      ((Real.sin t * Real.cos t) • example2SinLp t + Real.cos t • example2SinLm t) t := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · have h1 := ((Real.hasDerivAt_cos t).fun_pow 4).const_mul (-(1 / 4 : ℝ))
    have h2 := ((Real.hasDerivAt_cos t).fun_pow 2).const_mul (1 / 2 : ℝ)
    refine ((h1.fun_sub h2).fun_add (Real.hasDerivAt_sin t)).congr_deriv ?_
    simp [example2SinLp, example2SinLm]; ring
  · have h1 := ((Real.hasDerivAt_cos t).fun_pow 4).const_mul (1 / 4 : ℝ)
    have h2 := ((Real.hasDerivAt_cos t).fun_pow 2).const_mul (1 / 2 : ℝ)
    refine ((h1.fun_sub h2).fun_sub (Real.hasDerivAt_sin t)).congr_deriv ?_
    simp [example2SinLp, example2SinLm]; ring
  · have h1 := ((Real.hasDerivAt_cos t).fun_pow 3).const_mul (2 / 3 : ℝ)
    refine h1.congr_deriv ?_
    simp [example2SinLp, example2SinLm]; ring

/-- **Section 3 (`Example 2`, `sin` curve)**: `(example2SinGamma, example2SinLp, example2SinLm)`
is a lightcone framed curve on `ℝ` with curvatures `(0, 0, sin t, sin t cos t, cos t)` and
`(κ^T, κ^S, a, b) = (sin t, -sin t, cos t (sin t + 1), cos t (sin t - 1))`. -/
theorem example2Sin_isLightconeFramedCurve :
    IsLightconeFramedCurve Set.univ example2SinGamma example2SinLp example2SinLm ∧
      ∀ t : ℝ, kappa1 example2SinLp example2SinLm t = 0 ∧
        kappa2 example2SinLp example2SinLm t = 0 ∧
        kappa3 example2SinLp example2SinLm t = Real.sin t ∧
        alphaCoeff example2SinGamma example2SinLm t = Real.sin t * Real.cos t ∧
        betaCoeff example2SinGamma example2SinLp t = Real.cos t ∧
        kappaT example2SinLp example2SinLm t = Real.sin t ∧
        kappaS example2SinLp example2SinLm t = -Real.sin t ∧
        aCoeff example2SinGamma example2SinLp example2SinLm t = Real.cos t * (Real.sin t + 1) ∧
        bCoeff example2SinGamma example2SinLp example2SinLm t = Real.cos t * (Real.sin t - 1) := by
  have hcos_cd : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
  have hsin_cd : ContDiff ℝ ∞ Real.sin := Real.contDiff_sin
  have hγ_cd : ContDiffOn ℝ ∞ example2SinGamma Set.univ := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (((contDiffOn_const.mul (hcos_cd.contDiffOn.pow 4)).sub
        (contDiffOn_const.mul (hcos_cd.contDiffOn.pow 2))).add hsin_cd.contDiffOn)
    · exact (((contDiffOn_const.mul (hcos_cd.contDiffOn.pow 4)).sub
        (contDiffOn_const.mul (hcos_cd.contDiffOn.pow 2))).sub hsin_cd.contDiffOn)
    · exact contDiffOn_const.mul (hcos_cd.contDiffOn.pow 3)
  have hlp_cd : ContDiffOn ℝ ∞ example2SinLp Set.univ := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (hcos_cd.contDiffOn.pow 2).add contDiffOn_const
    · exact ((hcos_cd.contDiffOn.pow 2).neg).add contDiffOn_const
    · exact contDiffOn_const.mul hcos_cd.contDiffOn
  have h4 : ∀ t ∈ (Set.univ : Set ℝ), (example2SinLp t, example2SinLm t) ∈ Delta4 := by
    intro t _
    refine ⟨⟨fun hz ↦ by
        have := congr_fun hz 0
        simp only [example2SinLp, Pi.zero_apply, Matrix.cons_val_zero] at this
        nlinarith [sq_nonneg (Real.cos t)], ?_⟩,
      ⟨fun hz ↦ by have := congr_fun hz 0; norm_num [example2SinLm] at this, ?_⟩, ?_⟩
    · simp only [example2SinLp, minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [example2SinLm, minkowskiInner_apply]; norm_num
    · simp only [example2SinLp, example2SinLm, minkowskiInner_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hcurve : IsLightconeFramedCurve Set.univ example2SinGamma example2SinLp example2SinLm :=
    ⟨hγ_cd, hlp_cd, contDiffOn_const, h4,
      fun t ↦ Real.sin t * Real.cos t, Real.cos,
      hsin_cd.contDiffOn.mul hcos_cd.contDiffOn, hcos_cd.contDiffOn,
      fun t _ ↦ hasDerivAt_example2SinGamma t⟩
  refine ⟨hcurve, fun t ↦ ?_⟩
  have hn : nVec example2SinLp example2SinLm t = ![-Real.cos t, Real.cos t, 1] := by
    rw [nVec_def]
    ext i; fin_cases i <;> simp [example2SinLp, example2SinLm]; ring
  have hdlp : HasDerivAt example2SinLp
      ((0 : ℝ) • example2SinLp t + (2 * Real.sin t) • nVec example2SinLp example2SinLm t) t := by
    rw [hn, hasDerivAt_pi]
    intro i; fin_cases i
    · exact (((Real.hasDerivAt_cos t).pow 2).add_const 1).congr_deriv (by simp; ring)
    · exact (((Real.hasDerivAt_cos t).pow 2).fun_neg.add_const 1).congr_deriv (by simp; ring)
    · exact ((Real.hasDerivAt_cos t).const_mul (-2 : ℝ)).congr_deriv (by simp)
  have hdlm : HasDerivAt example2SinLm
      ((-0 : ℝ) • example2SinLm t + (2 * (0 : ℝ)) • nVec example2SinLp example2SinLm t) t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> simpa [example2SinLm] using hasDerivAt_const t _
  have hk := eq_kappa_of_hasDerivAt (h4 t trivial) hdlp hdlm
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4 t trivial) (hasDerivAt_example2SinGamma t)
  refine ⟨hk.1.symm, hk.2.1.symm, hk.2.2.symm, hαβ.1.symm, hαβ.2.symm, ?_, ?_, ?_, ?_⟩
  · rw [kappaT_def, ← hk.2.1, ← hk.2.2, zero_add]
  · rw [kappaS_def, ← hk.2.1, ← hk.2.2, zero_sub]
  · rw [aCoeff_def, ← hαβ.1, ← hαβ.2]; ring
  · rw [bCoeff_def, ← hαβ.1, ← hαβ.2]; ring

/-- **Section 3 (`Example 2`, `sin` curve causal classification)**: `example2SinGamma` is a
mixed-type curve (spacelike at `-π/4`, lightlike at `0`, timelike at `π/4`) with singular points
at `π/2` and `3π/2`. -/
theorem example2Sin_causal_types :
    deriv example2SinGamma (Real.pi / 2) = 0 ∧
      deriv example2SinGamma (3 * Real.pi / 2) = 0 ∧
      IsSpacelikeVec (deriv example2SinGamma (-(Real.pi / 4))) ∧
      IsLightlikeVec (deriv example2SinGamma 0) ∧
      IsTimelikeVec (deriv example2SinGamma (Real.pi / 4)) := by
  have hc := example2Sin_isLightconeFramedCurve
  have hd0 : ∀ t, alphaCoeff example2SinGamma example2SinLm t = Real.sin t * Real.cos t :=
    fun t ↦ (hc.2 t).2.2.2.1
  have hb0 : ∀ t, betaCoeff example2SinGamma example2SinLp t = Real.cos t :=
    fun t ↦ (hc.2 t).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [deriv_gamma_eq_zero_iff hc.1 (Set.mem_univ _), hd0, hb0, Real.cos_pi_div_two]
    simp
  · rw [deriv_gamma_eq_zero_iff hc.1 (Set.mem_univ _), hd0, hb0]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hcos3]; simp
  · rw [isSpacelikeVec_deriv_gamma_iff hc.1 (Set.mem_univ _), hd0, hb0,
      Real.sin_neg, Real.cos_neg]
    have hs : 0 < Real.sin (Real.pi / 4) := by simp [Real.sin_pi_div_four]
    have hc4 : 0 < Real.cos (Real.pi / 4) := by simp [Real.cos_pi_div_four]
    nlinarith [mul_pos hs (sq_pos_of_pos hc4)]
  · rw [isLightlikeVec_deriv_gamma_iff hc.1 (Set.mem_univ _), hd0, hb0, Real.sin_zero,
      Real.cos_zero]
    norm_num
  · rw [isTimelikeVec_deriv_gamma_iff hc.1 (Set.mem_univ _), hd0, hb0]
    have hs : 0 < Real.sin (Real.pi / 4) := by simp [Real.sin_pi_div_four]
    have hc4 : 0 < Real.cos (Real.pi / 4) := by simp [Real.cos_pi_div_four]
    exact mul_pos (mul_pos hs hc4) hc4

/-- **Section 3 (`Example 2`, `sin` curve Bertrand specializations)**: the `sin` curve is
`(ℓ^+, ℓ̄^+)`-Bertrand (via repaired `Remark lightlike-mate-1-re` (2) with `k = κ₃ = sin t`,
`λ = β = cos t`), `(ℓ^-, ℓ̄^+)`-Bertrand, `(ℓ̃^+, ℓ̄^+)`- and `(ℓ̃^+, ℓ̄^-)`-Bertrand (via repaired
`k = 1, λ = 2 cos t`), `(ℓ̃^-, ℓ̄^+)`- and `(ℓ̃^-, ℓ̄^-)`-Bertrand (`k = -1, λ = -2 cos t`), and
`(n^T, n̄^T)`-Bertrand (`θ = t, λ = sin t - 1`). -/
theorem example2Sin_bertrand :
    let γ := example2SinGamma
    let lp := example2SinLp
    let lm := example2SinLm
    IsBertrandCurve Set.univ γ lp lm lp (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm lp (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm lm (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ∧
      IsBertrandCurve Set.univ γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar) ∧
      IsBertrandCurve Set.univ γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) := by
  intro γ lp lm
  have hc := example2Sin_isLightconeFramedCurve
  have hcos_dnz : DenseNonzeroOn Set.univ Real.cos := by
    simpa using denseNonzeroOn_const_mul_cos_mul isOpen_univ (c := (1 : ℝ)) one_ne_zero (m := 1)
      (by decide)
  have hβ_dnz : DenseNonzeroOn Set.univ (betaCoeff γ lp) := by
    have heq : {s ∈ Set.univ | betaCoeff γ lp s ≠ 0} = {s ∈ Set.univ | Real.cos s ≠ 0} := by
      ext s
      simp only [γ, lp, Set.mem_ofPred_eq, ne_eq, (hc.2 s).2.2.2.2.1]
    intro t ht
    change t ∈ closure {s ∈ Set.univ | betaCoeff γ lp s ≠ 0}
    rw [heq]; exact hcos_dnz ht
  have h1 := (evolute_lp_lp_of_beta_ne_zero isOpenInterval_univ hc.1 hβ_dnz).2
  have h2 := isBertrandCurve_lp_lp_iff_lp_lm.mp h1
  have h3 : IsBertrandCurve Set.univ γ lp lm lm (fun lpBar _ ↦ lpBar) := by
    rw [isBertrandCurve_lm_lp_iff isOpenInterval_univ hc.1]
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, contDiffOn_const, contDiffOn_const,
      denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero), fun t _ ↦ ?_⟩
    rw [(hc.2 t).2.1, zero_mul, mul_zero]
  have h2cos_dnz : DenseNonzeroOn Set.univ (fun t ↦ 2 * Real.cos t) := by
    simpa using denseNonzeroOn_const_mul_cos_mul isOpen_univ (c := (2 : ℝ)) two_ne_zero (m := 1)
      (by decide)
  have h2cos_neg_dnz : DenseNonzeroOn Set.univ (fun t ↦ -(2 * Real.cos t)) := by
    simpa [neg_mul] using denseNonzeroOn_const_mul_cos_mul isOpen_univ (c := (-2 : ℝ))
      (by norm_num) (m := 1) (by decide)
  have h5 : IsBertrandCurve Set.univ γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) := by
    rw [isBertrandCurve_tildeLp_lp_iff isOpenInterval_univ hc.1]
    refine ⟨fun t ↦ 2 * Real.cos t, fun _ ↦ 1,
      contDiffOn_const.mul Real.contDiff_cos.contDiffOn, contDiffOn_const, h2cos_dnz, fun t _ ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 t
    rw [hk1, hk2, hk3, hα, hβ]
    ring
  have h7 : IsBertrandCurve Set.univ γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
    rw [isBertrandCurve_tildeLm_lp_iff isOpenInterval_univ hc.1]
    refine ⟨fun t ↦ -(2 * Real.cos t), fun _ ↦ -1,
      (contDiffOn_const.mul Real.contDiff_cos.contDiffOn).neg, contDiffOn_const,
      h2cos_neg_dnz, fun t _ ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 t
    rw [hk1, hk2, hk3, hα, hβ]
    ring
  have hT : IsBertrandCurve Set.univ γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) := by
    rw [isBertrandCurve_nT_iff isOpenInterval_univ hc.1]
    refine ⟨fun t ↦ Real.sin t - 1, id, Real.contDiff_sin.contDiffOn.sub contDiffOn_const,
      contDiffOn_id, denseNonzeroOn_sin_sub_one, fun t _ ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 t
    rw [hk1, hk2, hk3, hα, hβ, id_eq]
    ring
  exact ⟨h1, h2, h3, h5, isBertrandCurve_tildeLp_lp_iff_tildeLp_lm.mp h5,
    h7, isBertrandCurve_tildeLm_lp_iff_tildeLm_lm.mp h7, hT⟩

/-- Base curve `γ` for the spacelike `sinh` specialization in Section 3 (`Example 2`). -/
def example2SinhGamma (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cosh t ^ 4 / 4 + Real.cosh t ^ 2 / 2 - Real.cosh t,
    -(Real.cosh t ^ 4 / 4) + Real.cosh t ^ 2 / 2 + Real.cosh t,
    (2 / 3 : ℝ) * Real.cosh t ^ 3]

/-- Lightlike vector `ℓ^+(t) = (cosh² t + 1, -cosh² t + 1, 2 cosh t)` of the `sinh` curve. -/
def example2SinhLp (t : ℝ) : Fin 3 → ℝ :=
  ![Real.cosh t ^ 2 + 1, -(Real.cosh t ^ 2) + 1, 2 * Real.cosh t]

/-- Constant lightlike vector `ℓ^-(t) = (1, -1, 0)` of the `sinh` curve. -/
def example2SinhLm (_ : ℝ) : Fin 3 → ℝ := ![1, -1, 0]

theorem example2SinhGamma_def (t : ℝ) :
    example2SinhGamma t =
      ![Real.cosh t ^ 4 / 4 + Real.cosh t ^ 2 / 2 - Real.cosh t,
        -(Real.cosh t ^ 4 / 4) + Real.cosh t ^ 2 / 2 + Real.cosh t,
        (2 / 3 : ℝ) * Real.cosh t ^ 3] := rfl

theorem example2SinhLp_def (t : ℝ) :
    example2SinhLp t = ![Real.cosh t ^ 2 + 1, -(Real.cosh t ^ 2) + 1, 2 * Real.cosh t] := rfl

theorem example2SinhLm_def (t : ℝ) : example2SinhLm t = ![1, -1, 0] := rfl

private lemma hasDerivAt_example2SinhGamma (t : ℝ) :
    HasDerivAt example2SinhGamma
      ((Real.sinh t * Real.cosh t) • example2SinhLp t +
        (-Real.sinh t) • example2SinhLm t) t := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · have h1 := ((Real.hasDerivAt_cosh t).pow 4).div_const 4
    have h2 := ((Real.hasDerivAt_cosh t).pow 2).div_const 2
    refine ((h1.add h2).sub (Real.hasDerivAt_cosh t)).congr_deriv ?_
    simp [example2SinhLp, example2SinhLm]; ring
  · have h1 := (((Real.hasDerivAt_cosh t).pow 4).div_const 4).fun_neg
    have h2 := ((Real.hasDerivAt_cosh t).pow 2).div_const 2
    refine ((h1.add h2).add (Real.hasDerivAt_cosh t)).congr_deriv ?_
    simp [example2SinhLp, example2SinhLm]; ring
  · have h1 := ((Real.hasDerivAt_cosh t).pow 3).const_mul (2 / 3 : ℝ)
    refine h1.congr_deriv ?_
    simp [example2SinhLp, example2SinhLm]; ring

/-- **Section 3 (`Example 2`, `sinh` curve)**:
`(example2SinhGamma, example2SinhLp, example2SinhLm)` is a lightcone framed curve on `ℝ` with
curvatures `(0, 0, sinh t, sinh t cosh t, -sinh t)` and
`(κ^T, κ^S, a, b) = (sinh t, -sinh t, sinh t (cosh t - 1), sinh t (cosh t + 1))`. -/
theorem example2Sinh_isLightconeFramedCurve :
    IsLightconeFramedCurve Set.univ example2SinhGamma example2SinhLp example2SinhLm ∧
      ∀ t : ℝ, kappa1 example2SinhLp example2SinhLm t = 0 ∧
        kappa2 example2SinhLp example2SinhLm t = 0 ∧
        kappa3 example2SinhLp example2SinhLm t = Real.sinh t ∧
        alphaCoeff example2SinhGamma example2SinhLm t = Real.sinh t * Real.cosh t ∧
        betaCoeff example2SinhGamma example2SinhLp t = -Real.sinh t ∧
        kappaT example2SinhLp example2SinhLm t = Real.sinh t ∧
        kappaS example2SinhLp example2SinhLm t = -Real.sinh t ∧
        aCoeff example2SinhGamma example2SinhLp example2SinhLm t =
          Real.sinh t * (Real.cosh t - 1) ∧
        bCoeff example2SinhGamma example2SinhLp example2SinhLm t =
          Real.sinh t * (Real.cosh t + 1) := by
  have hch_cd : ContDiff ℝ ∞ Real.cosh := Real.contDiff_cosh
  have hsh_cd : ContDiff ℝ ∞ Real.sinh := Real.contDiff_sinh
  have hγ_cd : ContDiffOn ℝ ∞ example2SinhGamma Set.univ := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (((hch_cd.contDiffOn.pow 4).div_const 4).add
        ((hch_cd.contDiffOn.pow 2).div_const 2)).sub hch_cd.contDiffOn
    · exact ((((hch_cd.contDiffOn.pow 4).div_const 4).neg).add
        ((hch_cd.contDiffOn.pow 2).div_const 2)).add hch_cd.contDiffOn
    · exact contDiffOn_const.mul (hch_cd.contDiffOn.pow 3)
  have hlp_cd : ContDiffOn ℝ ∞ example2SinhLp Set.univ := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact (hch_cd.contDiffOn.pow 2).add contDiffOn_const
    · exact ((hch_cd.contDiffOn.pow 2).neg).add contDiffOn_const
    · exact contDiffOn_const.mul hch_cd.contDiffOn
  have h4 : ∀ t ∈ (Set.univ : Set ℝ), (example2SinhLp t, example2SinhLm t) ∈ Delta4 := by
    intro t _
    refine ⟨⟨fun hz ↦ by
        have := congr_fun hz 0
        simp only [example2SinhLp, Pi.zero_apply, Matrix.cons_val_zero] at this
        nlinarith [sq_nonneg (Real.cosh t)], ?_⟩,
      ⟨fun hz ↦ by have := congr_fun hz 0; norm_num [example2SinhLm] at this, ?_⟩, ?_⟩
    · simp only [example2SinhLp, minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · simp only [example2SinhLm, minkowskiInner_apply]; norm_num
    · simp only [example2SinhLp, example2SinhLm, minkowskiInner_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hcurve : IsLightconeFramedCurve Set.univ example2SinhGamma example2SinhLp example2SinhLm :=
    ⟨hγ_cd, hlp_cd, contDiffOn_const, h4,
      fun t ↦ Real.sinh t * Real.cosh t, fun t ↦ -Real.sinh t,
      hsh_cd.contDiffOn.mul hch_cd.contDiffOn, hsh_cd.contDiffOn.neg,
      fun t _ ↦ hasDerivAt_example2SinhGamma t⟩
  refine ⟨hcurve, fun t ↦ ?_⟩
  have hn : nVec example2SinhLp example2SinhLm t = ![Real.cosh t, -Real.cosh t, 1] := by
    rw [nVec_def]
    ext i; fin_cases i <;> simp [example2SinhLp, example2SinhLm]; ring
  have hdlp : HasDerivAt example2SinhLp
      ((0 : ℝ) • example2SinhLp t +
        (2 * Real.sinh t) • nVec example2SinhLp example2SinhLm t) t := by
    rw [hn, hasDerivAt_pi]
    intro i; fin_cases i
    · exact (((Real.hasDerivAt_cosh t).pow 2).add_const 1).congr_deriv (by simp; ring)
    · exact (((Real.hasDerivAt_cosh t).pow 2).fun_neg.add_const 1).congr_deriv (by simp; ring)
    · exact ((Real.hasDerivAt_cosh t).const_mul (2 : ℝ)).congr_deriv (by simp)
  have hdlm : HasDerivAt example2SinhLm
      ((-0 : ℝ) • example2SinhLm t +
        (2 * (0 : ℝ)) • nVec example2SinhLp example2SinhLm t) t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> simpa [example2SinhLm] using hasDerivAt_const t _
  have hk := eq_kappa_of_hasDerivAt (h4 t trivial) hdlp hdlm
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4 t trivial) (hasDerivAt_example2SinhGamma t)
  refine ⟨hk.1.symm, hk.2.1.symm, hk.2.2.symm, hαβ.1.symm, hαβ.2.symm, ?_, ?_, ?_, ?_⟩
  · rw [kappaT_def, ← hk.2.1, ← hk.2.2, zero_add]
  · rw [kappaS_def, ← hk.2.1, ← hk.2.2, zero_sub]
  · rw [aCoeff_def, ← hαβ.1, ← hαβ.2]; ring
  · rw [bCoeff_def, ← hαβ.1, ← hαβ.2]; ring

/-- **Section 3 (`Example 2`, `sinh` curve causal classification)**: `example2SinhGamma` is
singular at `t = 0` and spacelike for every `t ≠ 0`. -/
theorem example2Sinh_causal_types :
    deriv example2SinhGamma 0 = 0 ∧
      ∀ t : ℝ, t ≠ 0 → IsSpacelikeVec (deriv example2SinhGamma t) := by
  have hc := example2Sinh_isLightconeFramedCurve
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [deriv_gamma_eq_zero_iff hc.1 (Set.mem_univ _), (hc.2 0).2.2.2.1, (hc.2 0).2.2.2.2.1,
      Real.sinh_zero]
    norm_num
  · rw [isSpacelikeVec_deriv_gamma_iff hc.1 (Set.mem_univ _), (hc.2 t).2.2.2.1,
      (hc.2 t).2.2.2.2.1]
    have hsh : Real.sinh t ≠ 0 := by simpa [Real.sinh_eq_zero] using ht
    have hch : 0 < Real.cosh t := Real.cosh_pos t
    nlinarith [sq_pos_iff.mpr hsh]

/-- **Section 3 (`Example 2`, `sinh` curve Bertrand specializations)**: for any smooth `θ` on `ℝ`,
`λ(t) = exp(-2 θ(t)) cosh t + 1` satisfies `Theorem spacelike-mate3` so the `sinh` curve is
`(n, n̄^S)`-Bertrand; and for any smooth `θ` with `DenseNonzeroOn Set.univ θ`, the repaired
`λ(t) = +tanh θ(t) (cosh t - 1)` satisfies `Theorem spacelike-mate2` so it is `(n^S, n̄^S)`-Bertrand
(with concrete unconditional witnesses taking `θ ≡ 1`). -/
theorem example2Sinh_bertrand :
    let γ := example2SinhGamma
    let lp := example2SinhLp
    let lm := example2SinhLm
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ Set.univ →
      IsBertrandCurve Set.univ γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar)) ∧
    (∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ Set.univ → DenseNonzeroOn Set.univ θ →
      let lam : ℝ → ℝ := fun t ↦ Real.tanh (θ t) * (Real.cosh t - 1)
      DenseNonzeroOn Set.univ lam ∧
        ∀ t : ℝ, lam t * (kappa2 lp lm t - kappa3 lp lm t) * Real.cosh (θ t) +
          (alphaCoeff γ lm t + betaCoeff γ lp t + lam t * kappa1 lp lm t) *
            Real.sinh (θ t) = 0) ∧
    IsBertrandCurve Set.univ γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) := by
  intro γ lp lm
  have hc := example2Sinh_isLightconeFramedCurve
  have h1 : ∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ Set.univ →
      IsBertrandCurve Set.univ γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) := by
    intro θ hθ
    rw [isBertrandCurve_nVec_nS_iff isOpenInterval_univ hc.1]
    let lam : ℝ → ℝ := fun t ↦ Real.exp (-2 * θ t) * Real.cosh t + 1
    have hlam_cd : ContDiffOn ℝ ∞ lam Set.univ :=
      ((Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hθ)).mul
        Real.contDiff_cosh.contDiffOn).add contDiffOn_const
    have hdnz : DenseNonzeroOn Set.univ lam := denseNonzeroOn_of_ne_zero fun t _ ↦ by
      dsimp only [lam]
      have hpos : 0 < Real.exp (-2 * θ t) * Real.cosh t :=
        mul_pos (Real.exp_pos _) (Real.cosh_pos _)
      linarith
    refine ⟨lam, θ, hlam_cd, hθ, hdnz, fun t _ ↦ ?_⟩
    obtain ⟨_, hk2, hk3, hα, hβ, _⟩ := hc.2 t
    dsimp only [lam]
    rw [hk2, hk3, hα, hβ]
    have hch : Real.cosh (θ t) + Real.sinh (θ t) = Real.exp (θ t) :=
      Real.cosh_add_sinh (θ t)
    have hdiff : Real.cosh (θ t) - Real.sinh (θ t) = Real.exp (-θ t) :=
      Real.cosh_sub_sinh (θ t)
    have hexp : Real.exp (-2 * θ t) * Real.exp (θ t) = Real.exp (-θ t) := by
      rw [← Real.exp_add]; ring_nf
    linear_combination Real.sinh t * Real.cosh t * (Real.exp (-2 * θ t) * hch - hdiff + hexp)
  have h2 : ∀ {θ : ℝ → ℝ}, ContDiffOn ℝ ∞ θ Set.univ → DenseNonzeroOn Set.univ θ →
      let lam : ℝ → ℝ := fun t ↦ Real.tanh (θ t) * (Real.cosh t - 1)
      DenseNonzeroOn Set.univ lam ∧
        ∀ t : ℝ, lam t * (kappa2 lp lm t - kappa3 lp lm t) * Real.cosh (θ t) +
          (alphaCoeff γ lm t + betaCoeff γ lp t + lam t * kappa1 lp lm t) *
            Real.sinh (θ t) = 0 := by
    intro θ hθ hθ_dnz lam
    refine ⟨denseNonzeroOn_tanh_mul_cosh_sub_one isOpen_univ hθ.continuousOn hθ_dnz, fun t ↦ ?_⟩
    obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 t
    dsimp only [lam]
    rw [hk1, hk2, hk3, hα, hβ, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (θ t) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hch]
    ring
  have h3 : IsBertrandCurve Set.univ γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) := by
    rw [isBertrandCurve_nS_iff isOpenInterval_univ hc.1]
    obtain ⟨hdnz, hrel⟩ := h2 (contDiffOn_const (c := (1 : ℝ)))
      (denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero))
    have hlam_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.tanh (1 : ℝ) * (Real.cosh t - 1)) Set.univ :=
      contDiffOn_const.mul (Real.contDiff_cosh.contDiffOn.sub contDiffOn_const)
    exact ⟨_, _, hlam_cd, contDiffOn_const, hdnz, fun t _ ↦ hrel t⟩
  exact ⟨h1, h2, h3⟩

end

end Papers.arxiv_2412_10708
