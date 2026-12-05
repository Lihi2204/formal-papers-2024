module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16571.Model4D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Past Exclusion `I⁻(q) ⊈ I⁻(p)` (`lem:IminusExclusion`, `lem:IminusExclusionB8`)

Formalizes the past-exclusion lemmas `lem:IminusExclusion` (`main.tex`, l. 744) and
`lem:IminusExclusionB8` (`main.tex`, l. 1029) simultaneously for all `b ≥ 8` on `ℝ⁴` and
`FlatClosedBall 3`, together with the explicit `b = 8` counterexample showing
`I⁻(q) ∩ I⁻(p) ≠ ∅` in `ℝ⁴` (`main.tex`, l. 748).

## Main declarations

* `Papers.arxiv_2402_16571.lyapPhi`, `Papers.arxiv_2402_16571.lyapInvarSet`: global `C¹`
  homogeneous quadratic Lyapunov barrier and its future-invariant region `{0} ∪ {0 < lyapPhi b}`.
* `Papers.arxiv_2402_16571.pastWitness4D`, `Papers.arxiv_2402_16571.pastWitnessBall`: explicit
  witness `r = (3, 0, 1, 0)` (rescaled by `1 / 4` on `FlatClosedBall 3`) lying in `I⁻(q)` for all
  `b : ℝ` and outside `closure (I⁻(p))` for all `b ≥ 8`.
* `Papers.arxiv_2402_16571.lem_IminusExclusion_ge_eight`,
  `Papers.arxiv_2402_16571.lem_IminusExclusion`,
  `Papers.arxiv_2402_16571.lem_IminusExclusionB8`: `I⁻(q) ⊈ I⁻(p)` on `ℝ⁴` and `FlatClosedBall 3`.
* `Papers.arxiv_2402_16571.erratum_morsePast_q_inter_morsePast_p_nonempty_eight`: explicit
  piecewise future-timelike trajectories from `(0, 100, 0, 0)` to both `p` and `q` at `b = 8`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

open Lorentzian TauCeti TauCeti.Manifold

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem norm_sq_e4 (v : E4) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem inner_e4 (u v : E4) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem e4_eq_sum_single (x₀ x₁ x₂ x₃ : ℝ) : (!₂[x₀, x₁, x₂, x₃] : E4) =
    x₀ • EuclideanSpace.single 0 1 + x₁ • EuclideanSpace.single 1 1 +
      x₂ • EuclideanSpace.single 2 1 + x₃ • EuclideanSpace.single 3 1 := by
  ext i; fin_cases i <;> simp only [Fin.isValue] <;> simp

private theorem contDiff_e4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t, f₃ t] : E4)) := by
  simp only [e4_eq_sum_single]
  exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)

private theorem hasDerivAt_e4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {v₀ v₁ v₂ v₃ t : ℝ}
    (h₀ : HasDerivAt f₀ v₀ t) (h₁ : HasDerivAt f₁ v₁ t)
    (h₂ : HasDerivAt f₂ v₂ t) (h₃ : HasDerivAt f₃ v₃ t) :
    HasDerivAt (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r, f₃ r] : E4)) !₂[v₀, v₁, v₂, v₃] t := by
  simp only [e4_eq_sum_single]
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)

private def gradVec4D (b : ℝ) (z : E4) : E4 := !₂[-z 0, -b * z 1, z 2, z 3]

private def isInCone (v g : E4) : Prop :=
  ‖g‖ ^ 2 * ‖v‖ ^ 2 < 2 * inner ℝ g v ^ 2 ∧ 0 < inner ℝ g v

private theorem isInCone_gradVec4D_iff (b : ℝ) (z w : E4) : isInCone w (gradVec4D b z) ↔
    (z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) *
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) <
      2 * (-(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3) ^ 2 ∧
    0 < -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 := by
  rw [isInCone, norm_sq_e4, norm_sq_e4, inner_e4]
  simp only [gradVec4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show (-z 0) ^ 2 + (-b * z 1) ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 by ring,
    show -z 0 * w 0 + -b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 =
      -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 by ring]

private theorem isMorseFutureTimelikeVector_iff_isInCone (b : ℝ) (z : E4)
    (v : TangentSpace 𝓘(ℝ, E4) z) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, E4) (morseFun4D b) 2 z v ↔
      isInCone (NormedSpace.fromTangentSpace z v) (gradVec4D b z) := by
  have hg : ‖mgradient 𝓘(ℝ, E4) (morseFun4D b) z‖ ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, mgradient_morseFun4D,
      PiLp.inner_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
    change (-z 0) * (-z 0) + (-b * z 1) * (-b * z 1) + z 2 * z 2 + z 3 * z 3 = _; ring
  have hv : ‖v‖ ^ 2 = ‖NormedSpace.fromTangentSpace z v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, real_inner_self_eq_norm_sq]
  rw [isMorseFutureTimelikeVector_iff, ← isMorseTimelikeVector_iff,
    isMorseTimelikeVector_iff_inner_sq_gt, inner_mgradient, mvfderiv_morseFun4D_apply, hg, hv,
    norm_sq_e4, isInCone_gradVec4D_iff]

private theorem isMorseFutureArcOn_of_contDiff {b a c : ℝ} (hac : a < c) {γ : ℝ → E4}
    (hsm : ContDiff ℝ ∞ γ)
    (htim : ∀ t ∈ Icc a c, ∃ v, HasDerivAt γ v t ∧ isInCone v (gradVec4D b (γ t))) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ a c := by
  refine IsMorseFutureArcOn.of_contMDiffOn hac hsm.contMDiff.contMDiffOn fun t ht ↦ ?_
  rcases htim t ht with ⟨v, hd, hv⟩
  rw [isMorseFutureTimelikeVector_iff_isInCone, NormedSpace.fromTangentSpace_apply,
    curveVelocityWithin_eq_derivWithin, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hac t ht)]
  exact hv

private theorem sqrt2_bounds_pe :
    (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 :=
  ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)⟩

private theorem sqrt2_pows :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 ∧
      Real.sqrt 2 ^ 4 = 4 ∧ Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by rw [pow_succ, h4]
  exact ⟨h2, h3, h4, h5⟩

private theorem inner_pos_of_dual_cone {n g v : E4} (hng : 0 < inner ℝ n g)
    (hdual : ‖n‖ ^ 2 * ‖g‖ ^ 2 ≤ 2 * inner ℝ n g ^ 2) (hv : isInCone v g) :
    0 < inner ℝ n v := by
  rcases hv with ⟨hgv, hgv_pos⟩
  have hg_ne : g ≠ 0 := fun hg0 ↦ by rw [hg0, inner_zero_right] at hng; exact hng.false
  have hg2_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  set w₁ : E4 := ‖g‖ ^ 2 • n - inner ℝ n g • g
  set w₂ : E4 := ‖g‖ ^ 2 • v - inner ℝ g v • g
  have hw₁ : ‖w₁‖ ^ 2 = ‖g‖ ^ 2 * (‖n‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ n g ^ 2) := by
    dsimp only [w₁]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hw₂ : ‖w₂‖ ^ 2 = ‖g‖ ^ 2 * (‖v‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g v ^ 2) := by
    dsimp only [w₂]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v g]
    ring
  have hw₁₂ : inner ℝ w₁ w₂ = ‖g‖ ^ 2 * (‖g‖ ^ 2 * inner ℝ n v - inner ℝ n g * inner ℝ g v) := by
    dsimp only [w₁, w₂]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hcs : inner ℝ w₁ w₂ ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w₁ w₂) 2
  rw [hw₁₂, hw₁, hw₂] at hcs
  have hcs' : (‖g‖ ^ 2 * inner ℝ n v - inner ℝ n g * inner ℝ g v) ^ 2 ≤
      (‖n‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ n g ^ 2) * (‖v‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g v ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hg2_pos 2)
    nlinarith [hcs]
  have h1_nn : 0 ≤ ‖n‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ n g ^ 2 := by
    have hle : inner ℝ n g ^ 2 ≤ ‖n‖ ^ 2 * ‖g‖ ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm n g) 2
    linarith
  have h2_nn : 0 ≤ ‖v‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g v ^ 2 := by
    have hle : inner ℝ g v ^ 2 ≤ ‖g‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa only [sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g v) 2
    linarith
  have hprod : (‖n‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ n g ^ 2) * (‖v‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g v ^ 2) <
      inner ℝ n g ^ 2 * inner ℝ g v ^ 2 := by
    have ha : ‖n‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ n g ^ 2 ≤ inner ℝ n g ^ 2 := by linarith
    have hb : ‖v‖ ^ 2 * ‖g‖ ^ 2 - inner ℝ g v ^ 2 < inner ℝ g v ^ 2 := by linarith
    rcases eq_or_lt_of_le h1_nn with h10 | h1pos
    · rw [← h10, zero_mul]; exact mul_pos (sq_pos_of_pos hng) (sq_pos_of_pos hgv_pos)
    · exact mul_lt_mul' ha hb h2_nn (sq_pos_of_pos hng)
  by_contra hle; rw [not_lt] at hle
  have hge : inner ℝ n g * inner ℝ g v ≤ inner ℝ n g * inner ℝ g v - ‖g‖ ^ 2 * inner ℝ n v := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hg2_pos.le hle]
  have hsq_ge : (inner ℝ n g * inner ℝ g v) ^ 2 ≤
      (‖g‖ ^ 2 * inner ℝ n v - inner ℝ n g * inner ℝ g v) ^ 2 := by
    have hneg : ‖g‖ ^ 2 * inner ℝ n v - inner ℝ n g * inner ℝ g v =
        -(inner ℝ n g * inner ℝ g v - ‖g‖ ^ 2 * inner ℝ n v) := by ring
    rw [hneg, neg_sq]
    exact pow_le_pow_left₀ (mul_pos hng hgv_pos).le hge 2
  linarith [hcs', hprod, hsq_ge]

/-! ### 1. Global `C¹` Quadratic Lyapunov Barrier and Forward Invariance (`b ≥ 8`) -/

/-- Rescaled coefficient `x₀² = 4 (√2 - 1) / (3 b)` in the global Lyapunov barrier `lyapPhi`. -/
def lyapAlpha (b : ℝ) : ℝ := 4 * (Real.sqrt 2 - 1) / (3 * b)

theorem lyapAlpha_def (b : ℝ) : lyapAlpha b = 4 * (Real.sqrt 2 - 1) / (3 * b) := rfl

/-- `C¹` piecewise quadratic term in `z₀`: `-(3 + 2√2) t²` for `t ≤ 0` and `2 t²` for `t ≥ 0`. -/
def lyapPiece (t : ℝ) : ℝ :=
  if t ≤ 0 then -(3 + 2 * Real.sqrt 2) * t ^ 2 else 2 * t ^ 2

theorem lyapPiece_def (t : ℝ) :
    lyapPiece t = if t ≤ 0 then -(3 + 2 * Real.sqrt 2) * t ^ 2 else 2 * t ^ 2 := rfl

/-- Derivative of `lyapPiece`. -/
def lyapPieceDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then -2 * (3 + 2 * Real.sqrt 2) * t else 4 * t

theorem lyapPieceDeriv_def (t : ℝ) :
    lyapPieceDeriv t = if t ≤ 0 then -2 * (3 + 2 * Real.sqrt 2) * t else 4 * t := rfl

private theorem lyapPiece_of_le {t : ℝ} (ht : t ≤ 0) :
    lyapPiece t = -(3 + 2 * Real.sqrt 2) * t ^ 2 := by
  rw [lyapPiece_def]; simp only [ht, ↓reduceIte]

private theorem lyapPiece_of_gt {t : ℝ} (ht : 0 < t) : lyapPiece t = 2 * t ^ 2 := by
  rw [lyapPiece_def]; simp only [not_le.mpr ht, ↓reduceIte]

private theorem lyapPiece_of_nonneg {t : ℝ} (ht : 0 ≤ t) : lyapPiece t = 2 * t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | h
  · simp [lyapPiece_of_le le_rfl]
  · exact lyapPiece_of_gt h

private theorem lyapPieceDeriv_of_le {t : ℝ} (ht : t ≤ 0) :
    lyapPieceDeriv t = -2 * (3 + 2 * Real.sqrt 2) * t := by
  rw [lyapPieceDeriv_def]; simp only [ht, ↓reduceIte]

private theorem lyapPieceDeriv_of_gt {t : ℝ} (ht : 0 < t) : lyapPieceDeriv t = 4 * t := by
  rw [lyapPieceDeriv_def]; simp only [not_le.mpr ht, ↓reduceIte]

private theorem lyapPieceDeriv_of_nonneg {t : ℝ} (ht : 0 ≤ t) : lyapPieceDeriv t = 4 * t := by
  rcases eq_or_lt_of_le ht with rfl | h
  · simp [lyapPieceDeriv_of_le le_rfl]
  · exact lyapPieceDeriv_of_gt h

theorem hasDerivAt_lyapPiece (t : ℝ) : HasDerivAt lyapPiece (lyapPieceDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : HasDerivAt (fun r : ℝ ↦ -(3 + 2 * Real.sqrt 2) * r ^ 2) (lyapPieceDeriv t) t := by
      rw [lyapPieceDeriv_of_le ht.le]
      exact ((hasDerivAt_pow 2 t).const_mul (-(3 + 2 * Real.sqrt 2))).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds ht) fun r (hr : r < 0) ↦
      lyapPiece_of_le hr.le)
  · rw [lyapPieceDeriv_of_le le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : lyapPiece 0 = 0 := by rw [lyapPiece_of_le le_rfl]; norm_num
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ 6 * ‖r‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        Real.norm_eq_abs]
      have hs2 := sqrt2_bounds_pe.2
      have hpiece : |lyapPiece r| ≤ 6 * |r| ^ 2 := by
        rcases le_or_gt r 0 with hr0 | hr0
        · rw [lyapPiece_of_le hr0, abs_mul, abs_neg, abs_of_nonneg (by positivity),
            abs_of_nonneg (sq_nonneg r), sq_abs]
          nlinarith [sq_nonneg r]
        · rw [lyapPiece_of_gt hr0, abs_mul, abs_of_nonneg (by norm_num),
            abs_of_nonneg (sq_nonneg r), sq_abs]
          nlinarith [sq_nonneg r]
      calc |r|⁻¹ * |lyapPiece r| ≤ |r|⁻¹ * (6 * |r| ^ 2) :=
            mul_le_mul_of_nonneg_left hpiece (inv_nonneg.mpr (abs_nonneg r))
        _ = 6 * |r| := by field_simp [abs_ne_zero.mpr hr]
    · exact ((continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
  · have hd : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (lyapPieceDeriv t) t := by
      rw [lyapPieceDeriv_of_gt ht]
      exact ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht) fun r (hr : 0 < r) ↦
      lyapPiece_of_gt hr)

/-- Global `C¹` homogeneous quadratic Lyapunov barrier `Φ(b, z)` on `ℝ⁴`. -/
def lyapPhi (b : ℝ) (z : E4) : ℝ :=
  lyapAlpha b * (z 2 ^ 2 + z 3 ^ 2 + lyapPiece (z 0)) - z 1 ^ 2

theorem lyapPhi_def (b : ℝ) (z : E4) :
    lyapPhi b z = lyapAlpha b * (z 2 ^ 2 + z 3 ^ 2 + lyapPiece (z 0)) - z 1 ^ 2 := rfl

/-- Gradient vector `∇Φ(b, z)` in `ℝ⁴`. -/
def lyapGrad (b : ℝ) (z : E4) : E4 :=
  !₂[lyapAlpha b * lyapPieceDeriv (z 0), -2 * z 1, 2 * lyapAlpha b * z 2, 2 * lyapAlpha b * z 3]

theorem lyapGrad_def (b : ℝ) (z : E4) : lyapGrad b z =
    !₂[lyapAlpha b * lyapPieceDeriv (z 0), -2 * z 1,
      2 * lyapAlpha b * z 2, 2 * lyapAlpha b * z 3] := rfl

theorem lyapPhi_zero (b : ℝ) : lyapPhi b 0 = 0 := by
  simp [lyapPhi_def, lyapPiece_of_le le_rfl]

theorem lyapPhi_pPoint4D (b : ℝ) : lyapPhi b pPoint4D = 0 := by
  have hs := sqrt2_bounds_pe.1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hp0 : pPoint4D 0 ≤ 0 := by simp [pPoint4D_def]
  rw [lyapPhi_def, lyapPiece_of_le hp0, pPoint4D_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (1 : ℝ) ^ 2 + 0 ^ 2 + -(3 + 2 * Real.sqrt 2) * (-(Real.sqrt 2 - 1)) ^ 2 = 0 := by
    linear_combination (-2 * Real.sqrt 2 + 1) * hsq
  rw [h1]; ring

theorem hasDerivAt_lyapPhi_comp {b : ℝ} {γ : ℝ → E4} {v : E4} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun r ↦ lyapPhi b (γ r)) (inner ℝ (lyapGrad b (γ t)) v) s t := by
  have hc (i : Fin 4) : HasDerivWithinAt (fun r ↦ γ r i) (v i) s t :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h0 : HasDerivWithinAt (lyapPiece ∘ fun r ↦ γ r 0)
      (lyapPieceDeriv (γ t 0) * v 0) s t :=
    (hasDerivAt_lyapPiece (γ t 0)).comp_hasDerivWithinAt t (hc 0)
  have h0' : HasDerivWithinAt (fun r ↦ lyapPiece (γ r 0))
      (lyapPieceDeriv (γ t 0) * v 0) s t := h0
  have hcomb : HasDerivWithinAt
      (fun r ↦ lyapAlpha b * (γ r 2 ^ 2 + γ r 3 ^ 2 + lyapPiece (γ r 0)) - γ r 1 ^ 2)
      (lyapAlpha b * (2 * γ t 2 * v 2 + 2 * γ t 3 * v 3 + lyapPieceDeriv (γ t 0) * v 0) -
        2 * γ t 1 * v 1) s t := by
    have h2 : HasDerivWithinAt (fun r ↦ γ r 2 ^ 2) (2 * γ t 2 * v 2) s t := by
      simpa using (hc 2).fun_pow 2
    have h3 : HasDerivWithinAt (fun r ↦ γ r 3 ^ 2) (2 * γ t 3 * v 3) s t := by
      simpa using (hc 3).fun_pow 2
    have h1 : HasDerivWithinAt (fun r ↦ γ r 1 ^ 2) (2 * γ t 1 * v 1) s t := by
      simpa using (hc 1).fun_pow 2
    exact (((h2.fun_add h3).fun_add h0').const_mul (lyapAlpha b)).fun_sub h1
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (lyapPhi_def b (γ r)).symm)
    (lyapPhi_def b (γ t)).symm).congr_deriv ?_
  rw [inner_e4, lyapGrad_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem continuous_lyapPhi (b : ℝ) : Continuous (lyapPhi b) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hc (i : Fin 4) : ContinuousAt (fun w : E4 ↦ w i) z :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).continuous.continuousAt
  have h0 : ContinuousAt (fun w : E4 ↦ lyapPiece (w 0)) z :=
    ContinuousAt.comp (f := fun w : E4 ↦ w 0) (hasDerivAt_lyapPiece (z 0)).continuousAt (hc 0)
  exact ((continuousAt_const.mul
    (((hc 2).pow 2).add ((hc 3).pow 2) |>.add h0)).sub ((hc 1).pow 2)).congr
      (Eventually.of_forall fun w ↦ (lyapPhi_def b w).symm)

private theorem e4_sq_sum_pos {z : E4} (hz : z ≠ 0) :
    0 < z 0 ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2) := by
  by_contra hle; rw [not_lt] at hle
  have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h2 : z 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
  have h3 : z 3 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  exact hz (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])

private theorem lyap_dual_hyp {b : ℝ} (hb : 8 ≤ b) {z : E4} (hz0 : 0 ≤ z 0)
    (hphi : lyapPhi b z ≤ 0) (hz : z ≠ 0) :
    0 < inner ℝ (lyapGrad b z) (gradVec4D b z) ∧
      ‖lyapGrad b z‖ ^ 2 * ‖gradVec4D b z‖ ^ 2 ≤
        2 * inner ℝ (lyapGrad b z) (gradVec4D b z) ^ 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hs_lo, hs_hi⟩ := sqrt2_bounds_pe
  obtain ⟨hs2, hs3, -, -⟩ := sqrt2_pows
  set X₁ := z 0 ^ 2; set X₂ := z 1 ^ 2; set Y₂ := z 2 ^ 2 + z 3 ^ 2
  set x02 := lyapAlpha b
  have hX1_nn : 0 ≤ X₁ := sq_nonneg _
  have hX2_nn : 0 ≤ X₂ := sq_nonneg _
  have hY2_nn : 0 ≤ Y₂ := by positivity
  have hsum_pos : 0 < X₁ + X₂ + Y₂ := e4_sq_sum_pos hz
  have hpiece : lyapPiece (z 0) = 2 * z 0 ^ 2 ∧ lyapPieceDeriv (z 0) = 4 * z 0 :=
    ⟨lyapPiece_of_nonneg hz0, lyapPieceDeriv_of_nonneg hz0⟩
  set d := X₂ - x02 * (Y₂ + 2 * X₁)
  have hd_nn : 0 ≤ d := by
    have hphi' : lyapPhi b z = x02 * (Y₂ + 2 * X₁) - X₂ := by
      rw [lyapPhi_def, hpiece.1]
    linarith
  have hdot_id : inner ℝ (lyapGrad b z) (gradVec4D b z) =
      2 * b * d + 16 * (Real.sqrt 2 - 1) * (b - 1) / (3 * b) * X₁ +
        8 * (Real.sqrt 2 - 1) * (b + 1) / (3 * b) * Y₂ := by
    rw [inner_e4, lyapGrad_def, gradVec4D, hpiece.2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [d, x02, lyapAlpha, X₁, X₂, Y₂]
    field_simp [hb0.ne']; ring
  have hx02_pos : 0 < x02 := div_pos (by nlinarith) (by linarith)
  have hdot_pos : 0 < inner ℝ (lyapGrad b z) (gradVec4D b z) := by
    rw [hdot_id]
    have hc1 : 0 < 16 * (Real.sqrt 2 - 1) * (b - 1) / (3 * b) := by apply div_pos <;> nlinarith
    have hc2 : 0 < 8 * (Real.sqrt 2 - 1) * (b + 1) / (3 * b) := by apply div_pos <;> nlinarith
    have hX2_eq : X₂ = d + x02 * (Y₂ + 2 * X₁) := by dsimp only [d]; ring
    have hpos_one : 0 < d ∨ 0 < X₁ ∨ 0 < Y₂ := by
      by_contra hnone; push Not at hnone
      have hd0 : d = 0 := le_antisymm hnone.1 hd_nn
      have hx10 : X₁ = 0 := le_antisymm hnone.2.1 hX1_nn
      have hy20 : Y₂ = 0 := le_antisymm hnone.2.2 hY2_nn
      rw [hd0, hx10, hy20] at hX2_eq; norm_num at hX2_eq; linarith
    rcases hpos_one with hd_pos | hX1_pos | hY2_pos
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hd_pos)
        (mul_nonneg hc1.le hX1_nn)) (mul_nonneg hc2.le hY2_nn)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hd_nn)
        (mul_pos hc1 hX1_pos)) (mul_nonneg hc2.le hY2_nn)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by linarith) hd_nn)
        (mul_nonneg hc1.le hX1_nn)) (mul_pos hc2 hY2_pos)
  refine ⟨hdot_pos, ?_⟩
  set t := b - 8
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have hb_eq : b = t + 8 := by dsimp only [t]; ring
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℝ) < 27 * b ^ 2)
  have hgrad2 : ‖gradVec4D b z‖ ^ 2 = X₁ + b ^ 2 * X₂ + Y₂ := by
    rw [norm_sq_e4, gradVec4D]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [X₁, X₂, Y₂]; ring
  have hn2 : ‖lyapGrad b z‖ ^ 2 = 16 * x02 ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂ := by
    rw [norm_sq_e4, lyapGrad_def, hpiece.2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [x02, X₁, X₂, Y₂]; ring
  have hng : inner ℝ (lyapGrad b z) (gradVec4D b z) =
      -4 * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂ := by
    rw [inner_e4, lyapGrad_def, gradVec4D, hpiece.2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [x02, X₁, X₂, Y₂]; ring
  rw [hgrad2, hn2, hng]
  have hbx2 : 3 * b * X₂ = 3 * b * d + 4 * (Real.sqrt 2 - 1) * (Y₂ + 2 * X₁) := by
    dsimp only [d, x02, lyapAlpha]; field_simp [hb0.ne']; ring
  have h3b_ng : 3 * b * (-4 * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) =
      -16 * (Real.sqrt 2 - 1) * X₁ + 2 * b * (3 * b * X₂) + 8 * (Real.sqrt 2 - 1) * Y₂ := by
    dsimp only [x02, lyapAlpha]; field_simp [hb0.ne']; ring
  have h9b2_n2 : 9 * b ^ 2 * (16 * x02 ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂) =
      256 * (Real.sqrt 2 - 1) ^ 2 * X₁ + 12 * b * (3 * b * X₂) +
        64 * (Real.sqrt 2 - 1) ^ 2 * Y₂ := by
    dsimp only [x02, lyapAlpha]; field_simp [hb0.ne']; ring
  have h_poly :
      6 * (-16 * (Real.sqrt 2 - 1) * X₁ + 2 * (t + 8) * (3 * (t + 8) * d +
          4 * (Real.sqrt 2 - 1) * (Y₂ + 2 * X₁)) + 8 * (Real.sqrt 2 - 1) * Y₂) ^ 2 -
        (256 * (Real.sqrt 2 - 1) ^ 2 * X₁ + 12 * (t + 8) * (3 * (t + 8) * d +
            4 * (Real.sqrt 2 - 1) * (Y₂ + 2 * X₁)) + 64 * (Real.sqrt 2 - 1) ^ 2 * Y₂) *
          (3 * X₁ + (t + 8) * (3 * (t + 8) * d + 4 * (Real.sqrt 2 - 1) * (Y₂ + 2 * X₁)) +
            3 * Y₂) =
      3 * ((36 * t ^ 4 + 1152 * t ^ 3 + 13824 * t ^ 2 + 73728 * t + 147456) * d ^ 2 +
        ((192 * Real.sqrt 2 - 192) * t ^ 3 + (4736 * Real.sqrt 2 - 5028) * t ^ 2 +
          (38912 * Real.sqrt 2 - 43584) * t + (106496 * Real.sqrt 2 - 125184)) * d * X₁ +
        ((96 * Real.sqrt 2 - 96) * t ^ 3 + (2624 * Real.sqrt 2 - 2724) * t ^ 2 +
          (23552 * Real.sqrt 2 - 25152) * t + (69632 * Real.sqrt 2 - 76032)) * d * Y₂ +
        ((768 - 512 * Real.sqrt 2) * t ^ 2 + (42272 / 3 - 28960 * Real.sqrt 2 / 3) * t +
          (193024 / 3 - 134912 * Real.sqrt 2 / 3)) * X₁ ^ 2 +
        ((768 - 512 * Real.sqrt 2) * t ^ 2 + (16016 - 10896 * Real.sqrt 2) * t +
          (76480 - 52736 * Real.sqrt 2)) * X₁ * Y₂ +
        ((192 - 128 * Real.sqrt 2) * t ^ 2 + (13456 / 3 - 9104 * Real.sqrt 2 / 3) * t +
          (71360 / 3 - 48640 * Real.sqrt 2 / 3)) * Y₂ ^ 2) := by
    rw [← sub_eq_zero]; ring_nf; simp only [hs2, hs3]; ring
  have h_eq : 27 * b ^ 2 * (2 * (-4 * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) ^ 2 -
      (16 * x02 ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂) * (X₁ + b ^ 2 * X₂ + Y₂)) =
      6 * (3 * b * (-4 * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂)) ^ 2 -
        (9 * b ^ 2 * (16 * x02 ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂)) *
          (3 * X₁ + b * (3 * b * X₂) + 3 * Y₂) := by ring
  rw [h_eq, h3b_ng, h9b2_n2, hbx2, hb_eq, h_poly]
  have hc0 : 0 ≤ 36 * t ^ 4 + 1152 * t ^ 3 + 13824 * t ^ 2 + 73728 * t + 147456 := by positivity
  have hc1 : 0 ≤ (192 * Real.sqrt 2 - 192) * t ^ 3 + (4736 * Real.sqrt 2 - 5028) * t ^ 2 +
      (38912 * Real.sqrt 2 - 43584) * t + (106496 * Real.sqrt 2 - 125184) := by
    have ha3 : 0 ≤ 192 * Real.sqrt 2 - 192 := by linarith only [hs_lo]
    have ha2 : 0 ≤ 4736 * Real.sqrt 2 - 5028 := by linarith only [hs_lo]
    have ha1 : 0 ≤ 38912 * Real.sqrt 2 - 43584 := by linarith only [hs_lo]
    have ha0 : 0 ≤ 106496 * Real.sqrt 2 - 125184 := by linarith only [hs_lo]
    positivity
  have hc2 : 0 ≤ (96 * Real.sqrt 2 - 96) * t ^ 3 + (2624 * Real.sqrt 2 - 2724) * t ^ 2 +
      (23552 * Real.sqrt 2 - 25152) * t + (69632 * Real.sqrt 2 - 76032) := by
    have hb3 : 0 ≤ 96 * Real.sqrt 2 - 96 := by linarith only [hs_lo]
    have hb2 : 0 ≤ 2624 * Real.sqrt 2 - 2724 := by linarith only [hs_lo]
    have hb1 : 0 ≤ 23552 * Real.sqrt 2 - 25152 := by linarith only [hs_lo]
    have hb0 : 0 ≤ 69632 * Real.sqrt 2 - 76032 := by linarith only [hs_lo]
    positivity
  have hc3 : 0 ≤ (768 - 512 * Real.sqrt 2) * t ^ 2 + (42272 / 3 - 28960 * Real.sqrt 2 / 3) * t +
      (193024 / 3 - 134912 * Real.sqrt 2 / 3) := by
    have hd2 : 0 ≤ 768 - 512 * Real.sqrt 2 := by linarith only [hs_hi]
    have hd1 : 0 ≤ 42272 / 3 - 28960 * Real.sqrt 2 / 3 := by linarith only [hs_hi]
    have hd0 : 0 ≤ 193024 / 3 - 134912 * Real.sqrt 2 / 3 := by linarith only [hs_hi]
    positivity
  have hc4 : 0 ≤ (768 - 512 * Real.sqrt 2) * t ^ 2 + (16016 - 10896 * Real.sqrt 2) * t +
      (76480 - 52736 * Real.sqrt 2) := by
    have he2 : 0 ≤ 768 - 512 * Real.sqrt 2 := by linarith only [hs_hi]
    have he1 : 0 ≤ 16016 - 10896 * Real.sqrt 2 := by linarith only [hs_hi]
    have he0 : 0 ≤ 76480 - 52736 * Real.sqrt 2 := by linarith only [hs_hi]
    positivity
  have hc5 : 0 ≤ (192 - 128 * Real.sqrt 2) * t ^ 2 + (13456 / 3 - 9104 * Real.sqrt 2 / 3) * t +
      (71360 / 3 - 48640 * Real.sqrt 2 / 3) := by
    have hf2 : 0 ≤ 192 - 128 * Real.sqrt 2 := by linarith only [hs_hi]
    have hf1 : 0 ≤ 13456 / 3 - 9104 * Real.sqrt 2 / 3 := by linarith only [hs_hi]
    have hf0 : 0 ≤ 71360 / 3 - 48640 * Real.sqrt 2 / 3 := by linarith only [hs_hi]
    positivity
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hc0 (sq_nonneg d)) (mul_nonneg (mul_nonneg hc1 hd_nn) hX1_nn))
    (mul_nonneg (mul_nonneg hc2 hd_nn) hY2_nn)) (mul_nonneg hc3 (sq_nonneg X₁)))
    (mul_nonneg (mul_nonneg hc4 hX1_nn) hY2_nn)) (mul_nonneg hc5 (sq_nonneg Y₂)))

private theorem lyap_dual_ell {b : ℝ} (hb : 8 ≤ b) {z : E4} (hz0 : z 0 ≤ 0)
    (hphi : lyapPhi b z ≤ 0) (hz : z ≠ 0)
    (hf : 0 ≤ z 2 ^ 2 + z 3 ^ 2 - z 0 ^ 2 - b * z 1 ^ 2 ∨ lyapPhi b z = 0) :
    0 < inner ℝ (lyapGrad b z) (gradVec4D b z) ∧
      ‖lyapGrad b z‖ ^ 2 * ‖gradVec4D b z‖ ^ 2 ≤
        2 * inner ℝ (lyapGrad b z) (gradVec4D b z) ^ 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hs_lo, hs_hi⟩ := sqrt2_bounds_pe
  obtain ⟨hs2, hs3, hs4, -⟩ := sqrt2_pows
  set X₁ := z 0 ^ 2; set X₂ := z 1 ^ 2; set Y₂ := z 2 ^ 2 + z 3 ^ 2
  set x02 := lyapAlpha b
  have hX1_nn : 0 ≤ X₁ := sq_nonneg _
  have hX2_nn : 0 ≤ X₂ := sq_nonneg _
  have hY2_nn : 0 ≤ Y₂ := by positivity
  have hsum_pos : 0 < X₁ + X₂ + Y₂ := e4_sq_sum_pos hz
  have hpiece : lyapPiece (z 0) = -(3 + 2 * Real.sqrt 2) * z 0 ^ 2 ∧
      lyapPieceDeriv (z 0) = -2 * (3 + 2 * Real.sqrt 2) * z 0 :=
    ⟨lyapPiece_of_le hz0, lyapPieceDeriv_of_le hz0⟩
  have hx02_pos : 0 < x02 := div_pos (by nlinarith) (by linarith)
  have hng : inner ℝ (lyapGrad b z) (gradVec4D b z) =
      2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂ := by
    rw [inner_e4, lyapGrad_def, gradVec4D, hpiece.2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [x02, X₁, X₂, Y₂]; ring
  have hdot_pos : 0 < inner ℝ (lyapGrad b z) (gradVec4D b z) := by
    rw [hng]
    have ha : 0 < 2 * (3 + 2 * Real.sqrt 2) * x02 := by positivity
    have hpos_one : 0 < X₁ ∨ 0 < X₂ ∨ 0 < Y₂ := by
      by_contra hnone; push Not at hnone
      have hx10 : X₁ = 0 := le_antisymm hnone.1 hX1_nn
      have hx20 : X₂ = 0 := le_antisymm hnone.2.1 hX2_nn
      have hy20 : Y₂ = 0 := le_antisymm hnone.2.2 hY2_nn
      linarith [hsum_pos]
    rcases hpos_one with hX1_pos | hX2_pos | hY2_pos
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha hX1_pos)
        (mul_nonneg (by linarith) hX2_nn)) (mul_nonneg (by positivity) hY2_nn)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg ha.le hX1_nn)
        (mul_pos (by linarith) hX2_pos)) (mul_nonneg (by positivity) hY2_nn)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ha.le hX1_nn)
        (mul_nonneg (by linarith) hX2_nn)) (mul_pos (by positivity) hY2_pos)
  refine ⟨hdot_pos, ?_⟩
  set t := b - 8
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have hb_eq : b = t + 8 := by dsimp only [t]; ring
  rw [← sub_nonneg]
  have hgrad2 : ‖gradVec4D b z‖ ^ 2 = X₁ + b ^ 2 * X₂ + Y₂ := by
    rw [norm_sq_e4, gradVec4D]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [X₁, X₂, Y₂]; ring
  have hn2 : ‖lyapGrad b z‖ ^ 2 =
      4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂ := by
    rw [norm_sq_e4, lyapGrad_def, hpiece.2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [x02, X₁, X₂, Y₂]; ring
  rw [hgrad2, hn2, hng]
  have hphi' : lyapPhi b z = x02 * (Y₂ - (3 + 2 * Real.sqrt 2) * X₁) - X₂ := by
    rw [lyapPhi_def, hpiece.1]; dsimp only [x02, Y₂, X₁, X₂]; ring
  by_cases hu : 0 ≤ Y₂ - (3 + 2 * Real.sqrt 2) * X₁
  · refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℝ) < 27 * b ^ 2)
    set u := Y₂ - (3 + 2 * Real.sqrt 2) * X₁
    set d := X₂ - x02 * u
    have hd_nn : 0 ≤ d := by dsimp only [d, u]; linarith
    have hY2_eq : Y₂ = u + (3 + 2 * Real.sqrt 2) * X₁ := by dsimp only [u]; ring
    have h3bx : 3 * b * x02 = 4 * (Real.sqrt 2 - 1) := by
      dsimp only [x02, lyapAlpha]; rw [mul_div_cancel₀ _ (by positivity)]
    have hbx2 : 3 * b * X₂ = 3 * b * d + 4 * (Real.sqrt 2 - 1) * u := by
      rw [← h3bx]; dsimp only [d]; ring
    have h3b_ng : 3 * b * (2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) =
        8 * (Real.sqrt 2 + 1) * X₁ + 2 * b * (3 * b * X₂) + 8 * (Real.sqrt 2 - 1) * Y₂ := by
      rw [show 3 * b * (2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) =
          2 * (3 + 2 * Real.sqrt 2) * (3 * b * x02) * X₁ + 2 * b * (3 * b * X₂) +
            2 * (3 * b * x02) * Y₂ by ring, h3bx]
      rw [← sub_eq_zero]; ring_nf; simp only [hs2]; ring
    have h9b2_n2 : 9 * b ^ 2 * (4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ +
          4 * X₂ + 4 * x02 ^ 2 * Y₂) =
        64 * (3 + 2 * Real.sqrt 2) * X₁ + 12 * b * (3 * b * X₂) +
          64 * (Real.sqrt 2 - 1) ^ 2 * Y₂ := by
      rw [show 9 * b ^ 2 * (4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ +
            4 * X₂ + 4 * x02 ^ 2 * Y₂) =
          4 * (3 * b * x02) ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ + 12 * b * (3 * b * X₂) +
            4 * (3 * b * x02) ^ 2 * Y₂ by ring, h3bx]
      rw [← sub_eq_zero]; ring_nf; simp only [hs2, hs3, hs4]; ring
    have h_eq : 27 * b ^ 2 *
          (2 * (2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) ^ 2 -
            (4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂) *
              (X₁ + b ^ 2 * X₂ + Y₂)) =
        6 * (3 * b * (2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂)) ^ 2 -
          (9 * b ^ 2 * (4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ + 4 * X₂ +
              4 * x02 ^ 2 * Y₂)) *
            (3 * X₁ + b * (3 * b * X₂) + 3 * Y₂) := by ring
    have h_poly :
        6 * (8 * (Real.sqrt 2 + 1) * X₁ + 2 * (t + 8) * (3 * (t + 8) * d +
              4 * (Real.sqrt 2 - 1) * u) +
            8 * (Real.sqrt 2 - 1) * (u + (3 + 2 * Real.sqrt 2) * X₁)) ^ 2 -
          (64 * (3 + 2 * Real.sqrt 2) * X₁ + 12 * (t + 8) * (3 * (t + 8) * d +
              4 * (Real.sqrt 2 - 1) * u) +
            64 * (Real.sqrt 2 - 1) ^ 2 * (u + (3 + 2 * Real.sqrt 2) * X₁)) *
            (3 * X₁ + (t + 8) * (3 * (t + 8) * d + 4 * (Real.sqrt 2 - 1) * u) +
              3 * (u + (3 + 2 * Real.sqrt 2) * X₁)) =
        ((1536 - 800 * Real.sqrt 2) * t + (12288 - 6400 * Real.sqrt 2)) * X₁ * u +
          ((-48 + 552 * Real.sqrt 2) * t ^ 2 + (-768 + 8832 * Real.sqrt 2) * t +
            (-3072 + 35328 * Real.sqrt 2)) * X₁ * d +
          ((576 - 384 * Real.sqrt 2) * t ^ 2 + (13456 - 9104 * Real.sqrt 2) * t +
            (71360 - 48640 * Real.sqrt 2)) * u ^ 2 +
          ((-288 + 288 * Real.sqrt 2) * t ^ 3 + (-8172 + 7872 * Real.sqrt 2) * t ^ 2 +
            (-75456 + 70656 * Real.sqrt 2) * t + (-228096 + 208896 * Real.sqrt 2)) * u * d +
          (108 * t ^ 4 + 3456 * t ^ 3 + 41472 * t ^ 2 + 221184 * t + 442368) * d ^ 2 := by
      rw [← sub_eq_zero]; ring_nf; simp only [hs2, hs3, hs4]; ring
    rw [h_eq, h3b_ng, h9b2_n2, hbx2, hY2_eq, hb_eq, h_poly]
    have hc1 : 0 ≤ (1536 - 800 * Real.sqrt 2) * t + (12288 - 6400 * Real.sqrt 2) := by
      have ha1 : 0 ≤ 1536 - 800 * Real.sqrt 2 := by linarith only [hs_hi]
      have ha0 : 0 ≤ 12288 - 6400 * Real.sqrt 2 := by linarith only [hs_hi]
      positivity
    have hc2 : 0 ≤ (-48 + 552 * Real.sqrt 2) * t ^ 2 + (-768 + 8832 * Real.sqrt 2) * t +
        (-3072 + 35328 * Real.sqrt 2) := by
      have hb2 : 0 ≤ -48 + 552 * Real.sqrt 2 := by linarith only [hs_lo]
      have hb1 : 0 ≤ -768 + 8832 * Real.sqrt 2 := by linarith only [hs_lo]
      have hb0 : 0 ≤ -3072 + 35328 * Real.sqrt 2 := by linarith only [hs_lo]
      positivity
    have hc3 : 0 ≤ (576 - 384 * Real.sqrt 2) * t ^ 2 + (13456 - 9104 * Real.sqrt 2) * t +
        (71360 - 48640 * Real.sqrt 2) := by
      have hd2 : 0 ≤ 576 - 384 * Real.sqrt 2 := by linarith only [hs_hi]
      have hd1 : 0 ≤ 13456 - 9104 * Real.sqrt 2 := by linarith only [hs_hi]
      have hd0 : 0 ≤ 71360 - 48640 * Real.sqrt 2 := by linarith only [hs_hi]
      positivity
    have hc4 : 0 ≤ (-288 + 288 * Real.sqrt 2) * t ^ 3 + (-8172 + 7872 * Real.sqrt 2) * t ^ 2 +
        (-75456 + 70656 * Real.sqrt 2) * t + (-228096 + 208896 * Real.sqrt 2) := by
      have he3 : 0 ≤ -288 + 288 * Real.sqrt 2 := by linarith only [hs_lo]
      have he2 : 0 ≤ -8172 + 7872 * Real.sqrt 2 := by linarith only [hs_lo]
      have he1 : 0 ≤ -75456 + 70656 * Real.sqrt 2 := by linarith only [hs_lo]
      have he0 : 0 ≤ -228096 + 208896 * Real.sqrt 2 := by linarith only [hs_lo]
      positivity
    have hc5 : 0 ≤ 108 * t ^ 4 + 3456 * t ^ 3 + 41472 * t ^ 2 + 221184 * t + 442368 := by
      positivity
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg hc1 hX1_nn) hu) (mul_nonneg (mul_nonneg hc2 hX1_nn) hd_nn))
      (mul_nonneg hc3 (sq_nonneg u))) (mul_nonneg (mul_nonneg hc4 hu) hd_nn))
      (mul_nonneg hc5 (sq_nonneg d))
  · rw [not_le] at hu
    have hphi_lt : lyapPhi b z < 0 := by rw [hphi']; nlinarith
    have hf_nn : 0 ≤ Y₂ - X₁ - b * X₂ := hf.resolve_right hphi_lt.ne
    refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℝ) < 36 * b ^ 2)
    have h3m_pos : 0 < 3 - 2 * Real.sqrt 2 := by linarith
    set w := Y₂ - X₁ - b * X₂
    set s := X₁ - (3 - 2 * Real.sqrt 2) * Y₂
    have hw_nn : 0 ≤ w := hf_nn
    have hs_ident : (3 - 2 * Real.sqrt 2) * ((3 + 2 * Real.sqrt 2) * X₁ - Y₂) = s := by
      dsimp only [s]; rw [← sub_eq_zero]; ring_nf; simp only [hs2]; ring
    have hs_pos : 0 < s := by
      rw [← hs_ident]; exact mul_pos h3m_pos (by linarith)
    have h2Y2 : 2 * Y₂ = (Real.sqrt 2 + 1) * (s + w + b * X₂) := by
      dsimp only [s, w]; rw [← sub_eq_zero]; ring_nf; simp only [hs2]; ring
    have h2X1 : 2 * X₁ = 2 * s + (Real.sqrt 2 - 1) * (s + w + b * X₂) := by
      dsimp only [s, w]; rw [← sub_eq_zero]; ring_nf; simp only [hs2]; ring
    have h3bx : 3 * b * x02 = 4 * (Real.sqrt 2 - 1) := by
      dsimp only [x02, lyapAlpha]; rw [mul_div_cancel₀ _ (by positivity)]
    have h3bx_plus : 3 * b * ((3 + 2 * Real.sqrt 2) * x02) = 4 * (Real.sqrt 2 + 1) := by
      rw [show 3 * b * ((3 + 2 * Real.sqrt 2) * x02) = (3 + 2 * Real.sqrt 2) * (3 * b * x02) by
        ring, h3bx, ← sub_eq_zero]
      ring_nf; simp only [hs2]; ring
    have h_eq : 36 * b ^ 2 *
          (2 * (2 * (3 + 2 * Real.sqrt 2) * x02 * X₁ + 2 * b * X₂ + 2 * x02 * Y₂) ^ 2 -
            (4 * x02 ^ 2 * (3 + 2 * Real.sqrt 2) ^ 2 * X₁ + 4 * X₂ + 4 * x02 ^ 2 * Y₂) *
              (X₁ + b ^ 2 * X₂ + Y₂)) =
        2 * (2 * (3 * b * ((3 + 2 * Real.sqrt 2) * x02)) * (2 * X₁) + 12 * b ^ 2 * X₂ +
            2 * (3 * b * x02) * (2 * Y₂)) ^ 2 -
          (4 * (3 * b * ((3 + 2 * Real.sqrt 2) * x02)) ^ 2 * (2 * X₁) + 72 * b ^ 2 * X₂ +
            4 * (3 * b * x02) ^ 2 * (2 * Y₂)) * (2 * X₁ + 2 * b ^ 2 * X₂ + 2 * Y₂) := by
      ring
    have h_poly :
        2 * (2 * (4 * (Real.sqrt 2 + 1)) * (2 * s + (Real.sqrt 2 - 1) * (s + w + (t + 8) * X₂)) +
              12 * (t + 8) ^ 2 * X₂ +
              2 * (4 * (Real.sqrt 2 - 1)) * ((Real.sqrt 2 + 1) * (s + w + (t + 8) * X₂))) ^ 2 -
          (4 * (4 * (Real.sqrt 2 + 1)) ^ 2 *
                (2 * s + (Real.sqrt 2 - 1) * (s + w + (t + 8) * X₂)) +
              72 * (t + 8) ^ 2 * X₂ +
              4 * (4 * (Real.sqrt 2 - 1)) ^ 2 * ((Real.sqrt 2 + 1) * (s + w + (t + 8) * X₂))) *
            ((2 * s + (Real.sqrt 2 - 1) * (s + w + (t + 8) * X₂)) +
              2 * (t + 8) ^ 2 * X₂ + (Real.sqrt 2 + 1) * (s + w + (t + 8) * X₂)) =
        4 * ((36 * t ^ 4 + (1344 - 100 * Real.sqrt 2) * t ^ 3 +
                (18432 - 2400 * Real.sqrt 2) * t ^ 2 +
                (110592 - 19200 * Real.sqrt 2) * t + (245760 - 51200 * Real.sqrt 2)) * X₂ ^ 2 +
              ((192 - 100 * Real.sqrt 2) * t ^ 2 + (3072 - 1600 * Real.sqrt 2) * t +
                (12288 - 6400 * Real.sqrt 2)) * X₂ * w +
              ((156 - 36 * Real.sqrt 2) * t ^ 2 + (2496 - 576 * Real.sqrt 2) * t +
                (9984 - 2304 * Real.sqrt 2)) * X₂ * s +
              (128 * Real.sqrt 2 + 192) * s ^ 2) := by
      rw [← sub_eq_zero]; ring_nf; simp only [hs2, hs3, hs4]; ring
    rw [h_eq, h3bx, h3bx_plus, h2Y2, h2X1, hb_eq, h_poly]
    have hc1 : 0 ≤ 36 * t ^ 4 + (1344 - 100 * Real.sqrt 2) * t ^ 3 +
        (18432 - 2400 * Real.sqrt 2) * t ^ 2 + (110592 - 19200 * Real.sqrt 2) * t +
        (245760 - 51200 * Real.sqrt 2) := by
      have ha3 : 0 ≤ 1344 - 100 * Real.sqrt 2 := by linarith only [hs_hi]
      have ha2 : 0 ≤ 18432 - 2400 * Real.sqrt 2 := by linarith only [hs_hi]
      have ha1 : 0 ≤ 110592 - 19200 * Real.sqrt 2 := by linarith only [hs_hi]
      have ha0 : 0 ≤ 245760 - 51200 * Real.sqrt 2 := by linarith only [hs_hi]
      positivity
    have hc2 : 0 ≤ (192 - 100 * Real.sqrt 2) * t ^ 2 + (3072 - 1600 * Real.sqrt 2) * t +
        (12288 - 6400 * Real.sqrt 2) := by
      have hb2 : 0 ≤ 192 - 100 * Real.sqrt 2 := by linarith only [hs_hi]
      have hb1 : 0 ≤ 3072 - 1600 * Real.sqrt 2 := by linarith only [hs_hi]
      have hb0 : 0 ≤ 12288 - 6400 * Real.sqrt 2 := by linarith only [hs_hi]
      positivity
    have hc3 : 0 ≤ (156 - 36 * Real.sqrt 2) * t ^ 2 + (2496 - 576 * Real.sqrt 2) * t +
        (9984 - 2304 * Real.sqrt 2) := by
      have hd2 : 0 ≤ 156 - 36 * Real.sqrt 2 := by linarith only [hs_hi]
      have hd1 : 0 ≤ 2496 - 576 * Real.sqrt 2 := by linarith only [hs_hi]
      have hd0 : 0 ≤ 9984 - 2304 * Real.sqrt 2 := by linarith only [hs_hi]
      positivity
    have hc4 : 0 ≤ 128 * Real.sqrt 2 + 192 := by positivity
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hc1 (sq_nonneg X₂)) (mul_nonneg (mul_nonneg hc2 hX2_nn) hw_nn))
      (mul_nonneg (mul_nonneg hc3 hX2_nn) hs_pos.le)) (mul_nonneg hc4 (sq_nonneg s)))

private theorem lyap_dual_pair {b : ℝ} (hb : 8 ≤ b) {z : E4} (hphi : lyapPhi b z ≤ 0)
    (hz : z ≠ 0) (hf : 0 ≤ morseFun4D b z ∨ lyapPhi b z = 0) :
    0 < inner ℝ (lyapGrad b z) (gradVec4D b z) ∧
      ‖lyapGrad b z‖ ^ 2 * ‖gradVec4D b z‖ ^ 2 ≤
        2 * inner ℝ (lyapGrad b z) (gradVec4D b z) ^ 2 := by
  have hf' : 0 ≤ z 2 ^ 2 + z 3 ^ 2 - z 0 ^ 2 - b * z 1 ^ 2 ∨ lyapPhi b z = 0 :=
    hf.imp (fun h ↦ by rw [morseFun4D_apply] at h; linarith) id
  rcases le_or_gt 0 (z 0) with hz0 | hz0
  · exact lyap_dual_hyp hb hz0 hphi hz
  · exact lyap_dual_ell hb hz0.le hphi hz hf'

/-- Future-invariant region `{0} ∪ {0 < lyapPhi b}` in `ℝ⁴`. -/
def lyapInvarSet (b : ℝ) : Set E4 := {z | z = 0 ∨ 0 < lyapPhi b z}

theorem mem_lyapInvarSet_iff (b : ℝ) (z : E4) :
    z ∈ lyapInvarSet b ↔ z = 0 ∨ 0 < lyapPhi b z := Iff.rfl

theorem zero_mem_lyapInvarSet (b : ℝ) : (0 : E4) ∈ lyapInvarSet b := Or.inl rfl

private theorem mvfderiv_morseFun4D_ne_zero_of_ne_zero {b : ℝ} (hb : b ≠ 0) {z : E4}
    (hz : z ≠ 0) : mvfderiv 𝓘(ℝ, E4) (morseFun4D b) z ≠ 0 := fun h0 ↦ by
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, E4) z →L[ℝ] ℝ ↦
    L ((NormedSpace.fromTangentSpace z).symm (gradVec4D b z))) h0
  rw [mvfderiv_morseFun4D_apply, ContinuousLinearEquiv.apply_symm_apply, zero_apply] at hv
  simp only [gradVec4D, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hv
  have hsum : z 0 ^ 2 + (b * z 1) ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by linarith
  have h0' : z 0 = 0 := by nlinarith [sq_nonneg (b * z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h1' : b * z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg (z 3)]
  have h2' : z 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (b * z 1), sq_nonneg (z 3)]
  have h3' : z 3 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (b * z 1), sq_nonneg (z 2)]
  have h1'' : z 1 = 0 := (mul_eq_zero.1 h1').resolve_left hb
  exact hz (by ext i; fin_cases i <;> simp [h0', h1'', h2', h3'])

private theorem hasDerivWithinAt_Iic_of_isMorseFutureArcOn {b a c t : ℝ} (hb : b ≠ 0)
    {γ : ℝ → E4} (harc : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ a c)
    (ht : t ∈ Ioc a c) (hz : γ t ≠ 0) :
    ∃ v : E4, HasDerivWithinAt γ v (Iic t) t ∧ isInCone v (gradVec4D b (γ t)) := by
  rcases ht.2.lt_or_eq with htc | rfl
  · have hmd := (harc.contMDiffOn.contMDiffAt
      (isOpen_Ioo.mem_nhds ⟨ht.1, htc⟩)).mdifferentiableAt (by simp)
    have hdv : (curveVelocity 𝓘(ℝ, E4) γ t : E4) = deriv γ t := by rw [curveVelocity_eq_deriv]
    have hd : HasDerivAt γ (NormedSpace.fromTangentSpace (γ t)
        (curveVelocity 𝓘(ℝ, E4) γ t)) t := by
      change HasDerivAt γ (curveVelocity 𝓘(ℝ, E4) γ t : E4) t
      rw [hdv]; exact hmd.differentiableAt.hasFDerivAt.hasDerivAt
    exact ⟨_, hd.hasDerivWithinAt,
      (isMorseFutureTimelikeVector_iff_isInCone b (γ t) _).1 (harc.vel_Ioo ⟨ht.1, htc⟩)⟩
  · rcases (isMorseFutureArcOn_iff _ _ _ _ _).1 harc with ⟨-, -, -, -, -, hcb_end⟩
    obtain ⟨hcm, hvm⟩ := hcb_end (mvfderiv_morseFun4D_ne_zero_of_ne_zero hb hz)
    have hdw := (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      (hcm.mdifferentiableWithinAt (by simp))).hasDerivWithinAt
    have hdv : NormedSpace.fromTangentSpace (γ t) (curveVelocityWithin 𝓘(ℝ, E4) γ (Iic t) t) =
        derivWithin γ (Iic t) t := by
      rw [NormedSpace.fromTangentSpace_apply, curveVelocityWithin_eq_derivWithin]
    exact ⟨_, hdv ▸ hdw, (isMorseFutureTimelikeVector_iff_isInCone b (γ t) _).1 hvm⟩

private theorem lyap_pos_preserved_no_zero {b a t₁ c : ℝ} (hb : 8 ≤ b) {γ : ℝ → E4}
    (harc : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ a c)
    (hat₁ : a ≤ t₁) (ht₁c : t₁ < c) (hne : ∀ t ∈ Icc t₁ c, γ t ≠ 0)
    (hpos : 0 < lyapPhi b (γ t₁)) : 0 < lyapPhi b (γ c) := by
  by_contra hcle; rw [not_lt] at hcle
  let φ : ℝ → ℝ := lyapPhi b ∘ γ
  have hcont : ContinuousOn φ (Icc t₁ c) :=
    (continuous_lyapPhi b).comp_continuousOn (harc.continuousOn.mono (Icc_subset_Icc_left hat₁))
  let S : Set ℝ := Icc t₁ c ∩ φ ⁻¹' Iic 0
  have hS_bdd : BddBelow S := ⟨t₁, fun _ hr ↦ hr.1.1⟩
  let t₂ := sInf S
  have ht₂_mem : t₂ ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨c, right_mem_Icc.mpr ht₁c.le, hcle⟩ hS_bdd
  have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ by
    have h0 : φ t₁ ≤ 0 := h ▸ ht₂_mem.2
    exact (not_le.mpr hpos) h0
  have hgt : ∀ r ∈ Ico t₁ t₂, 0 < φ r := fun r hr ↦ by
    by_contra hnr; rw [not_lt] at hnr
    exact (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans ht₂_mem.1.2⟩, hnr⟩).not_gt hr.2
  have hphi0 : φ t₂ = 0 := by
    have htend : Tendsto φ (𝓝[<] t₂) (𝓝 (φ t₂)) :=
      (hcont.continuousWithinAt ht₂_mem.1).tendsto.mono_left <| le_inf nhdsWithin_le_nhds <|
        le_principal_iff.mpr <| mem_of_superset (Ico_mem_nhdsLT ht₁₂) fun r hr ↦
          ⟨hr.1, hr.2.le.trans ht₂_mem.1.2⟩
    have hge : (0 : ℝ) ≤ φ t₂ :=
      ge_of_tendsto htend <| mem_of_superset (Ico_mem_nhdsLT ht₁₂) fun r hr ↦ (hgt r hr).le
    exact le_antisymm ht₂_mem.2 hge
  have ht₂_oc : t₂ ∈ Ioc a c := ⟨hat₁.trans_lt ht₁₂, ht₂_mem.1.2⟩
  obtain ⟨v, hdv, hcone⟩ :=
    hasDerivWithinAt_Iic_of_isMorseFutureArcOn (by linarith) harc ht₂_oc (hne t₂ ht₂_mem.1)
  obtain ⟨hng, hdual⟩ :=
    lyap_dual_pair hb hphi0.le (hne t₂ ht₂_mem.1) (Or.inr hphi0)
  have hderiv_pos : 0 < inner ℝ (lyapGrad b (γ t₂)) v :=
    inner_pos_of_dual_cone hng hdual hcone
  have hφ_d := hasDerivAt_lyapPhi_comp (b := b) hdv
  obtain ⟨r, hr_sl, hr_co⟩ := ((((hasDerivWithinAt_iff_tendsto_slope.mp hφ_d).eventually
    (Ioi_mem_nhds hderiv_pos)).filter_mono (nhdsWithin_mono t₂
      (show Iio t₂ ⊆ Iic t₂ \ {t₂} from fun _ hx ↦ ⟨hx.le, hx.ne⟩))).and
    (Ico_mem_nhdsLT ht₁₂)).exists
  rw [slope_def_field, show lyapPhi b (γ t₂) = 0 from hphi0, sub_zero] at hr_sl
  have hneg : lyapPhi b (γ r) < 0 := by
    simpa [div_mul_cancel₀ _ (sub_neg.mpr hr_co.2).ne] using
      mul_neg_of_pos_of_neg hr_sl (sub_neg.mpr hr_co.2)
  exact (hgt r hr_co).not_gt hneg

/-- Forward invariance of `lyapInvarSet b` along every Morse future-timelike arc (`b ≥ 8`). -/
theorem lyapInvarSet_invariant_of_isMorseFutureArcOn {b a c : ℝ} (hb : 8 ≤ b) {γ : ℝ → E4}
    (harc : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ a c)
    (ha : γ a ∈ lyapInvarSet b) : γ c ∈ lyapInvarSet b := by
  by_cases hzc : γ c = 0
  · exact Or.inl hzc
  right
  by_contra hcle; rw [not_lt] at hcle
  by_cases hex : ∃ t ∈ Icc a c, γ t = 0
  · let Z : Set ℝ := Icc a c ∩ γ ⁻¹' {0}
    have hZ_bdd : BddAbove Z := ⟨c, fun _ ht ↦ ht.1.2⟩
    let t₀ := sSup Z
    have ht₀_mem : t₀ ∈ Z :=
      (harc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
        hex hZ_bdd
    have ht₀_lt : t₀ < c := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ hzc (h ▸ ht₀_mem.2)
    have hne : ∀ t ∈ Ioc t₀ c, γ t ≠ 0 := fun t ht ht0 ↦
      (le_csSup hZ_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, ht0⟩).not_gt ht.1
    have hf_pos : ∀ t ∈ Ioc t₀ c, 0 < morseFun4D b (γ t) := fun t ht ↦ by
      have hsm := strictMonoOn_comp_of_isMorseFutureArcOn (contDiff_morseFun4D b).contMDiff harc
      have hf0 : morseFun4D b (γ t₀) = 0 := by
        rw [ht₀_mem.2]; simp [morseFun4D_apply]
      simpa only [Function.comp_apply, hf0] using
        hsm ht₀_mem.1 ⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩ ht.1
    by_cases hpos : ∃ t₁ ∈ Ioc t₀ c, 0 < lyapPhi b (γ t₁)
    · rcases hpos with ⟨t₁, ht₁, hphi₁⟩
      rcases ht₁.2.lt_or_eq with ht₁c | rfl
      · exact hcle.not_gt (lyap_pos_preserved_no_zero hb harc
          (ht₀_mem.1.1.trans ht₁.1.le) ht₁c (fun t ht ↦ hne t ⟨ht₁.1.trans_le ht.1, ht.2⟩) hphi₁)
      · exact hcle.not_gt hphi₁
    · push Not at hpos
      have hderiv_pos : ∀ t ∈ interior (Icc t₀ c), 0 < deriv (lyapPhi b ∘ γ) t := fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo a c := ⟨ht₀_mem.1.1.trans_lt ht.1, ht.2⟩
        have hmd := (harc.contMDiffOn.contMDiffAt
          (isOpen_Ioo.mem_nhds ht_oo)).mdifferentiableAt (by simp)
        have hdv : (curveVelocity 𝓘(ℝ, E4) γ t : E4) = deriv γ t := by
          rw [curveVelocity_eq_deriv]
        have hd : HasDerivAt γ (NormedSpace.fromTangentSpace (γ t)
            (curveVelocity 𝓘(ℝ, E4) γ t)) t := by
          change HasDerivAt γ (curveVelocity 𝓘(ℝ, E4) γ t : E4) t
          rw [hdv]; exact hmd.differentiableAt.hasFDerivAt.hasDerivAt
        have hcone := (isMorseFutureTimelikeVector_iff_isInCone b (γ t) _).1 (harc.vel_Ioo ht_oo)
        obtain ⟨hng, hdual⟩ := lyap_dual_pair hb (hpos t ⟨ht.1, ht.2.le⟩)
          (hne t ⟨ht.1, ht.2.le⟩) (Or.inl (hf_pos t ⟨ht.1, ht.2.le⟩).le)
        have hφd : HasDerivAt (lyapPhi b ∘ γ) (inner ℝ (lyapGrad b (γ t))
            (NormedSpace.fromTangentSpace (γ t) (curveVelocity 𝓘(ℝ, E4) γ t))) t :=
          hasDerivWithinAt_univ.mp (hasDerivAt_lyapPhi_comp (b := b) hd.hasDerivWithinAt)
        rw [hφd.deriv]
        exact inner_pos_of_dual_cone hng hdual hcone
      have hsm_lyap := strictMonoOn_of_deriv_pos (convex_Icc t₀ c)
        ((continuous_lyapPhi b).comp_continuousOn
          (harc.continuousOn.mono (Icc_subset_Icc_left ht₀_mem.1.1))) hderiv_pos
      have hlt := hsm_lyap (left_mem_Icc.mpr ht₀_lt.le) (right_mem_Icc.mpr ht₀_lt.le) ht₀_lt
      change lyapPhi b (γ t₀) < lyapPhi b (γ c) at hlt
      rw [ht₀_mem.2, lyapPhi_zero] at hlt
      linarith
  · push Not at hex
    have hpos_a : 0 < lyapPhi b (γ a) :=
      ha.resolve_left (hex a (left_mem_Icc.mpr harc.lt.le))
    exact hcle.not_gt (lyap_pos_preserved_no_zero hb harc le_rfl harc.lt hex hpos_a)

/-- Transitive invariance of `lyapInvarSet b` under `morseFuture` (`b ≥ 8`). -/
theorem lyapInvarSet_invariant_of_mem_morseFuture {b : ℝ} (hb : 8 ≤ b) {x y : E4}
    (hx : x ∈ lyapInvarSet b) (hy : y ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 x) :
    y ∈ lyapInvarSet b := by
  rw [mem_morseFuture_iff] at hy
  induction hy with
  | single h1 =>
    rcases h1 with ⟨γ, a, c, harc, rfl, rfl⟩
    exact lyapInvarSet_invariant_of_isMorseFutureArcOn hb harc hx
  | tail _ h2 ih =>
    rcases h2 with ⟨γ, a, c, harc, rfl, rfl⟩
    exact lyapInvarSet_invariant_of_isMorseFutureArcOn hb harc ih

theorem morsePast_pPoint4D_subset_lyapPhi_nonpos {b : ℝ} (hb : 8 ≤ b) :
    morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D ⊆ {z : E4 | lyapPhi b z ≤ 0} := by
  intro z hz
  by_contra hlt; rw [Set.mem_ofPred_eq, not_le] at hlt
  have hp_inv : pPoint4D ∈ lyapInvarSet b :=
    lyapInvarSet_invariant_of_mem_morseFuture hb (Or.inr hlt)
      ((mem_morsePast_iff_mem_morseFuture _ _ pPoint4D z).1 hz)
  rcases hp_inv with hp0 | hp_pos
  · have h2 := congrArg (fun w : E4 ↦ w 2) hp0
    simp [pPoint4D_def] at h2
  · linarith [lyapPhi_pPoint4D b]

theorem notMem_closure_morsePast_pPoint4D_of_lyapPhi_pos {b : ℝ} (hb : 8 ≤ b) {r : E4}
    (hr : 0 < lyapPhi b r) :
    r ∉ closure (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) := by
  have hcl : closure (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) ⊆ {z : E4 | lyapPhi b z ≤ 0} :=
    closure_minimal (morsePast_pPoint4D_subset_lyapPhi_nonpos hb)
      (isClosed_le (continuous_lyapPhi b) continuous_const)
  intro hmem; exact (not_le.mpr hr) (hcl hmem)

theorem notMem_closure_morsePast_pPointBall_of_lyapPhi_pos {b : ℝ} (hb : 8 ≤ b)
    {r : FlatClosedBall 3} (hr : 0 < lyapPhi b ((4 : ℝ) • flatClosedBallVal 3 r)) :
    r ∉ closure (morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall) := by
  intro hmem
  let Φ : FlatClosedBall 3 → E4 := fun x ↦ (4 : ℝ) • flatClosedBallVal 3 x
  have hcont : Continuous Φ :=
    (contMDiff_flatClosedBallVal 3 (k := 1)).continuous.const_smul (4 : ℝ)
  have himg : Φ '' morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D := by
    rintro _ ⟨x, hx, rfl⟩
    have hm := mem_morsePast_morseFun4DBall_to_morseFun4D hx
    rwa [pPointBall_val, smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul] at hm
  have hcl := (image_closure_subset_closure_image hcont).trans (closure_mono himg)
  exact notMem_closure_morsePast_pPoint4D_of_lyapPhi_pos hb hr (hcl ⟨r, hmem, rfl⟩)

/-! ### 2. Explicit Past Witness, `lem:IminusExclusion`, and `lem:IminusExclusionB8` -/

private theorem isMorseFutureArcOn_segment {b : ℝ} (u w : E4)
    (h1 : 0 < inner ℝ (gradVec4D b u) (w - u))
    (h2 : 0 < inner ℝ (gradVec4D b w) (w - u))
    (hq1 : ‖gradVec4D b u‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b u) (w - u) ^ 2)
    (hq2 : ‖gradVec4D b w‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b w) (w - u) ^ 2)
    (hqm : inner ℝ (gradVec4D b u) (gradVec4D b w) * ‖w - u‖ ^ 2 <
      2 * inner ℝ (gradVec4D b u) (w - u) * inner ℝ (gradVec4D b w) (w - u)) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 (fun t ↦ u + t • (w - u)) 0 1 := by
  set v : E4 := w - u
  set gu := gradVec4D b u; set gw := gradVec4D b w
  refine isMorseFutureArcOn_of_contDiff zero_lt_one
    (contDiff_const.add (contDiff_id.smul contDiff_const)) fun t ht ↦ ⟨v, ?_, ?_⟩
  · refine ((hasDerivAt_const t u).fun_add ((hasDerivAt_id t).smul_const v)).congr_deriv ?_
    simp
  · have hgrad : gradVec4D b (u + t • v) = (1 - t) • gu + t • gw := by
      ext i; fin_cases i <;> simp [gradVec4D, v, gu, gw] <;> ring
    have hin : inner ℝ (gradVec4D b (u + t • v)) v =
        (1 - t) * inner ℝ gu v + t * inner ℝ gw v := by
      rw [hgrad, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hdot_pos : 0 < inner ℝ (gradVec4D b (u + t • v)) v := by
      rw [hin]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h1.le) (mul_pos ht0 h2)
    have hgn : ‖gradVec4D b (u + t • v)‖ ^ 2 =
        (1 - t) ^ 2 * ‖gu‖ ^ 2 + 2 * t * (1 - t) * inner ℝ gu gw + t ^ 2 * ‖gw‖ ^ 2 := by
      rw [hgrad, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hdiff_eq : 2 * inner ℝ (gradVec4D b (u + t • v)) v ^ 2 -
          ‖gradVec4D b (u + t • v)‖ ^ 2 * ‖v‖ ^ 2 =
        (1 - t) ^ 2 * (2 * inner ℝ gu v ^ 2 - ‖gu‖ ^ 2 * ‖v‖ ^ 2) +
          2 * t * (1 - t) * (2 * inner ℝ gu v * inner ℝ gw v - inner ℝ gu gw * ‖v‖ ^ 2) +
          t ^ 2 * (2 * inner ℝ gw v ^ 2 - ‖gw‖ ^ 2 * ‖v‖ ^ 2) := by
      rw [hin, hgn]; ring
    have htim : ‖gradVec4D b (u + t • v)‖ ^ 2 * ‖v‖ ^ 2 <
        2 * inner ℝ (gradVec4D b (u + t • v)) v ^ 2 := by
      rw [← sub_pos, hdiff_eq]
      have hmid : 0 ≤ 2 * t * (1 - t) *
          (2 * inner ℝ gu v * inner ℝ gw v - inner ℝ gu gw * ‖v‖ ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.mpr ht.2)) (by linarith)
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp only [sub_zero, one_pow, one_mul, mul_zero, zero_mul, zero_pow two_ne_zero,
          add_zero]; linarith
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hmid)
          (mul_pos (sq_pos_of_pos ht0) (by linarith))
    exact ⟨htim, hdot_pos⟩

/-- Explicit witness `r = (3, 0, 1, 0)` lying in `I⁻(q)` for all `b : ℝ` and outside
`closure (I⁻(p))` for all `b ≥ 8`. -/
def pastWitness4D : E4 := !₂[3, 0, 1, 0]

theorem pastWitness4D_def : pastWitness4D = !₂[3, 0, 1, 0] := rfl

theorem norm_pastWitness4D_lt_four : ‖pastWitness4D‖ < 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_sq_e4, pastWitness4D_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Rescaled witness `(1 / 4) • pastWitness4D` inside `FlatClosedBall 3`. -/
def pastWitnessBall : FlatClosedBall 3 := WithMetric.toWithMetric (flatClosedBallMetric 3)
  ⟨(1 / 4 : ℝ) • pastWitness4D, mem_closedBall_zero_iff.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_pastWitness4D_lt_four]⟩

@[simp] theorem pastWitnessBall_val :
    flatClosedBallVal 3 pastWitnessBall = (1 / 4 : ℝ) • pastWitness4D :=
  flatClosedBallVal_toWithMetric 3 _

private theorem isMorseFutureArcOn_pastWitness_to_qPoint4D (b : ℝ) :
    IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2
      (fun t ↦ pastWitness4D + t • (qPoint4D - pastWitness4D)) 0 1 := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt2_bounds_pe
  obtain ⟨hs2, -, -, -⟩ := sqrt2_pows
  refine isMorseFutureArcOn_segment pastWitness4D qPoint4D ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [norm_sq_e4, inner_e4, gradVec4D, pastWitness4D_def, qPoint4D_def, PiLp.sub_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [hs2]

theorem pastWitness4D_mem_morsePast_qPoint4D (b : ℝ) :
    pastWitness4D ∈ morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D := by
  rw [mem_morsePast_iff_mem_morseFuture]
  simpa using morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_pastWitness_to_qPoint4D b)

theorem pastWitnessBall_mem_morsePast_qPointBall (b : ℝ) :
    pastWitnessBall ∈ morsePast (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall := by
  rw [mem_morsePast_iff_mem_morseFuture]
  let δ : ℝ → E4 := fun t ↦ pastWitness4D + t • (qPoint4D - pastWitness4D)
  have hδ_arc : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 δ 0 1 :=
    isMorseFutureArcOn_pastWitness_to_qPoint4D b
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ ≤ 4 := fun t ht ↦ by
    have heq : δ t = (1 - t) • pastWitness4D + t • qPoint4D := by
      ext i; simp [δ]; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1]
    nlinarith [norm_pastWitness4D_lt_four, norm_qPoint4D_lt_four, ht.1, ht.2]
  have hm := morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_liftScaleFourCurve hδ_arc hbound)
  have h0 : liftScaleFourCurve δ 0 = pastWitnessBall :=
    flatClosedBallVal_injective 3 (by
      rw [liftScaleFourCurve_val_of_norm_le (hbound 0 ⟨le_rfl, zero_le_one⟩), pastWitnessBall_val]
      simp [δ])
  have h1 : liftScaleFourCurve δ 1 = qPointBall :=
    flatClosedBallVal_injective 3 (by
      rw [liftScaleFourCurve_val_of_norm_le (hbound 1 ⟨zero_le_one, le_rfl⟩), qPointBall_val]
      simp [δ])
  rwa [h0, h1] at hm

theorem lyapPhi_pastWitness4D_pos {b : ℝ} (hb : 0 < b) : 0 < lyapPhi b pastWitness4D := by
  obtain ⟨hs_lo, _⟩ := sqrt2_bounds_pe
  have hpw0 : (0 : ℝ) < pastWitness4D 0 := by simp [pastWitness4D_def]
  rw [lyapPhi_def, lyapPiece_of_gt hpw0, pastWitness4D_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have ha : 0 < lyapAlpha b := div_pos (by linarith) (by linarith)
  linarith [mul_pos ha (by norm_num : (0 : ℝ) < 1 ^ 2 + 0 ^ 2 + 2 * 3 ^ 2)]

/-- Sharp past exclusion for all `b ≥ 8` on `ℝ⁴` (`lem:IminusExclusion`). -/
theorem lem_IminusExclusion_ge_eight {b : ℝ} (hb : 8 ≤ b) :
    ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) := fun hsub ↦
  notMem_closure_morsePast_pPoint4D_of_lyapPhi_pos hb (lyapPhi_pastWitness4D_pos (by linarith))
    (subset_closure (hsub (pastWitness4D_mem_morsePast_qPoint4D b)))

/-- `lem:IminusExclusion` (`main.tex`, l. 744): `∃ b₀, ∀ b > b₀, I⁻(q) ⊈ I⁻(p)` on `ℝ⁴`. -/
theorem lem_IminusExclusion : ∃ b₀ : ℝ, ∀ b > b₀,
    ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ⊆
      morsePast 𝓘(ℝ, E4) (morseFun4D b) 2 pPoint4D) :=
  ⟨8, fun _ hb ↦ lem_IminusExclusion_ge_eight hb.le⟩

/-- `lem:IminusExclusion` on `FlatClosedBall 3`: `I⁻(q) ⊈ closure (I⁻(p))` for all `b ≥ 8`. -/
theorem lem_IminusExclusion_flatClosedBall {b : ℝ} (hb : 8 ≤ b) :
    pastWitnessBall ∈ morsePast (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall ∧
      pastWitnessBall ∉ closure (morsePast (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall) :=
  ⟨pastWitnessBall_mem_morsePast_qPointBall b,
    notMem_closure_morsePast_pPointBall_of_lyapPhi_pos hb (by
      rw [pastWitnessBall_val, smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
      exact lyapPhi_pastWitness4D_pos (by linarith))⟩

/-- `lem:IminusExclusionB8` (`main.tex`, l. 1029) on `ℝ⁴`: at `b = 8`,
`pastWitness4D ∈ I⁻(q) \ closure (I⁻(p))`, so `I⁻(q) ⊈ I⁻(p)`. -/
theorem lem_IminusExclusionB8 :
    pastWitness4D ∈ morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 qPoint4D ∧
      pastWitness4D ∉ closure (morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D) ∧
      ¬ (morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 qPoint4D ⊆
        morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D) :=
  ⟨pastWitness4D_mem_morsePast_qPoint4D 8,
    notMem_closure_morsePast_pPoint4D_of_lyapPhi_pos le_rfl
      (lyapPhi_pastWitness4D_pos (by norm_num)),
    lem_IminusExclusion_ge_eight le_rfl⟩

/-- `lem:IminusExclusionB8` on `FlatClosedBall 3`. -/
theorem lem_IminusExclusionB8_flatClosedBall :
    ¬ (morsePast (𝓡∂ 4) (morseFun4DBall 8) 2 qPointBall ⊆
      morsePast (𝓡∂ 4) (morseFun4DBall 8) 2 pPointBall) := fun hsub ↦
  (lem_IminusExclusion_flatClosedBall le_rfl).2
    (subset_closure (hsub (lem_IminusExclusion_flatClosedBall le_rfl).1))

/-! ### 3. Counterexample at `b = 8` to `I⁻(q) ∩ I⁻(p) = ∅` (`main.tex`, l. 748) -/

private theorem morseFuture_seg_step {b : ℝ} (u w : E4)
    (h1 : 0 < inner ℝ (gradVec4D b u) (w - u))
    (h2 : 0 < inner ℝ (gradVec4D b w) (w - u))
    (hq1 : ‖gradVec4D b u‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b u) (w - u) ^ 2)
    (hq2 : ‖gradVec4D b w‖ ^ 2 * ‖w - u‖ ^ 2 < 2 * inner ℝ (gradVec4D b w) (w - u) ^ 2)
    (hqm : inner ℝ (gradVec4D b u) (gradVec4D b w) * ‖w - u‖ ^ 2 <
      2 * inner ℝ (gradVec4D b u) (w - u) * inner ℝ (gradVec4D b w) (w - u)) :
    w ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 u := by
  simpa using morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_segment u w h1 h2 hq1 hq2 hqm)

/-- Counterexample at `b = 8` showing `I⁻(q) ∩ I⁻(p) ≠ ∅` (`main.tex`, l. 748):
`!₂[0, 100, 0, 0]` connects forward-timelikely by 4 segments to `pPoint4D` and `qPoint4D`. -/
theorem erratum_morsePast_q_inter_morsePast_p_nonempty_eight :
    ((morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 qPoint4D) ∩
      (morsePast 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D)).Nonempty := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt2_bounds_pe
  obtain ⟨hs2, -, -, -⟩ := sqrt2_pows
  let r₀ : E4 := !₂[0, 100, 0, 0]
  let p₁ : E4 := !₂[-2, 10, 1 / 4, 0]
  let p₂ : E4 := !₂[-1, 2, 1 / 2, 0]
  let p₃ : E4 := !₂[-3 / 5, 1 / 5, 4 / 5, 0]
  let q₁ : E4 := !₂[12, 10, 1 / 4, 0]
  let q₂ : E4 := !₂[6, 2, 1 / 2, 0]
  let q₃ : E4 := !₂[3, 1 / 5, 4 / 5, 0]
  have hp01 : p₁ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 r₀ := by
    refine morseFuture_seg_step r₀ p₁ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, r₀, p₁, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hp12 : p₂ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 p₁ := by
    refine morseFuture_seg_step p₁ p₂ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, p₁, p₂, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hp23 : p₃ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 p₂ := by
    refine morseFuture_seg_step p₂ p₃ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, p₂, p₃, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hp34 : pPoint4D ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 p₃ := by
    refine morseFuture_seg_step p₃ pPoint4D ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, p₃, pPoint4D_def, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hs2]
  have hq01 : q₁ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 r₀ := by
    refine morseFuture_seg_step r₀ q₁ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, r₀, q₁, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hq12 : q₂ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 q₁ := by
    refine morseFuture_seg_step q₁ q₂ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, q₁, q₂, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hq23 : q₃ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 q₂ := by
    refine morseFuture_seg_step q₂ q₃ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, q₂, q₃, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hq34 : qPoint4D ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 q₃ := by
    refine morseFuture_seg_step q₃ qPoint4D ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [norm_sq_e4, inner_e4, gradVec4D, q₃, qPoint4D_def, PiLp.sub_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [hs2]
  refine ⟨r₀, ?_, ?_⟩
  · rw [mem_morsePast_iff_mem_morseFuture]
    exact mem_morseFuture_trans (mem_morseFuture_trans hq01 hq12) (mem_morseFuture_trans hq23 hq34)
  · rw [mem_morsePast_iff_mem_morseFuture]
    exact mem_morseFuture_trans (mem_morseFuture_trans hp01 hp12) (mem_morseFuture_trans hp23 hp34)

end Papers.arxiv_2402_16571

end
