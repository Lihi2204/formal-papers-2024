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

public import PaperLib.Geometry.Lorentzian.MorseSpacetime.Causality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# 4D Morse Spacetime Model, Compact Ball Bridge, and Radial Quotient

Formalizes the four-dimensional Morse spacetime model (`eq:ex-mf`, l. 233) on `ℝ⁴` and on the
compact manifold with boundary `FlatClosedBall 3`, the `1/4`-scale inclusion and lifting bridges
between `FlatClosedBall 3` and `ℝ⁴`, rotational symmetry in the `(y₁, y₂)`-plane, and the radial
quotient `ϱ` and isometric slice `ι` (`subsec:PlaneProjection`, ll. 486--515) of
`main.tex` (`arXiv:2402.16571v1`).
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

open Lorentzian TauCeti TauCeti.Manifold

/-! ### 1. 4D Morse Model on `ℝ⁴` and `FlatClosedBall 3` -/

section Model4D

/-- Four-dimensional Morse function `f(x₁, x₂, y₁, y₂) = ½(-x₁² - b x₂² + y₁² + y₂²)`
(`eq:ex-mf`). -/
def morseFun4D (b : ℝ) : EuclideanSpace ℝ (Fin 4) → ℝ :=
  Lorentzian.quadraticMorseFun ![-1, -b, 1, 1]

@[simp] theorem morseFun4D_apply (b : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    morseFun4D b z = (1 / 2 : ℝ) * (-(z 0) ^ 2 - b * (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2) := by
  simp [morseFun4D, Lorentzian.quadraticMorseFun_apply, Fin.sum_univ_four]; ring

theorem contDiff_morseFun4D (b : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (morseFun4D b) :=
  Lorentzian.contDiff_quadraticMorseFun _

@[simp] theorem mgradient_morseFun4D (b : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) z = !₂[-z 0, -b * z 1, z 2, z 3] := by
  rw [morseFun4D, Lorentzian.mgradient_quadraticMorseFun]
  refine (NormedSpace.fromTangentSpace z).injective ?_
  change WithLp.toLp 2 (fun i : Fin 4 ↦ ![-1, -b, 1, 1] i * z i) = !₂[-z 0, -b * z 1, z 2, z 3]
  ext i; fin_cases i <;> simp

theorem mvfderiv_morseFun4D_apply (b : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) z v =
      -(z 0 * (NormedSpace.fromTangentSpace z v) 0) -
        b * z 1 * (NormedSpace.fromTangentSpace z v) 1 +
        z 2 * (NormedSpace.fromTangentSpace z v) 2 +
        z 3 * (NormedSpace.fromTangentSpace z v) 3 := by
  rw [← inner_mgradient, inner_tangentSpace_vectorSpace, mgradient_morseFun4D, PiLp.inner_apply,
    Fin.sum_univ_four]; simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
  change (NormedSpace.fromTangentSpace z v) 0 * (-z 0) + (NormedSpace.fromTangentSpace z v) 1 *
      (-b * z 1) + (NormedSpace.fromTangentSpace z v) 2 * z 2 +
      (NormedSpace.fromTangentSpace z v) 3 * z 3 = _; ring

theorem isBoundaryFreeMorse_morseFun4D {b : ℝ} (hb : b ≠ 0) :
    IsBoundaryFreeMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) :=
  Lorentzian.isBoundaryFreeMorse_quadraticMorseFun fun i ↦ by fin_cases i <;> simp [hb]

private theorem fin4_neg_pos_ncard {b : ℝ} (hb : 0 < b) :
    {i : Fin 4 | ![-1, -b, 1, 1] i < 0}.ncard = 2 ∧
      {i : Fin 4 | 0 < ![-1, -b, 1, 1] i}.ncard = 2 := by
  rw [show {i : Fin 4 | ![-1, -b, 1, 1] i < 0} = ({0, 1} : Finset (Fin 4)) from by
      ext i; fin_cases i <;> simp [hb],
    show {i : Fin 4 | 0 < ![-1, -b, 1, 1] i} = ({2, 3} : Finset (Fin 4)) from by
      ext i; fin_cases i <;> simp [hb.le],
    Set.ncard_coe_finset, Set.ncard_coe_finset]; decide

theorem manifoldMorseIndex_morseFun4D_zero {b : ℝ} (hb : 0 < b) :
    manifoldMorseIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 0 = 2 := by
  rw [morseFun4D, Lorentzian.manifoldMorseIndex_quadraticMorseFun_zero]
  exact (fin4_neg_pos_ncard hb).1

theorem morseCoindex_morseFun4D_zero {b : ℝ} (hb : 0 < b) :
    morseCoindex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 0 = 2 := by
  rw [morseFun4D, Lorentzian.morseCoindex_quadraticMorseFun_zero]; exact (fin4_neg_pos_ncard hb).2

/-- Compact closed-ball model of `morseFun4D b` on `FlatClosedBall 3`. -/
def morseFun4DBall (b : ℝ) : FlatClosedBall 3 → ℝ :=
  Lorentzian.flatClosedBallQuadraticMorseFun ![-1, -b, 1, 1]

@[simp] theorem morseFun4DBall_apply (b : ℝ) (x : FlatClosedBall 3) :
    morseFun4DBall b x = morseFun4D b (flatClosedBallVal 3 x) :=
  Lorentzian.flatClosedBallQuadraticMorseFun_apply _ x

theorem isBoundaryFreeMorse_morseFun4DBall {b : ℝ} (hb : b ≠ 0) :
    IsBoundaryFreeMorse (𝓡∂ 4) (morseFun4DBall b) :=
  Lorentzian.isBoundaryFreeMorse_flatClosedBallQuadraticMorseFun fun i ↦ by
    fin_cases i <;> simp [hb]

theorem manifoldMorseIndex_morseFun4DBall_zero {b : ℝ} (hb : 0 < b) :
    manifoldMorseIndex (𝓡∂ 4) (morseFun4DBall b)
      (WithMetric.toWithMetric (flatClosedBallMetric 3)
        ⟨0, mem_closedBall_self zero_le_one⟩) = 2 := by
  rw [morseFun4DBall, Lorentzian.manifoldMorseIndex_flatClosedBallQuadraticMorseFun_zero]
  exact (fin4_neg_pos_ncard hb).1

theorem morseCoindex_morseFun4DBall_zero {b : ℝ} (hb : 0 < b) :
    morseCoindex (𝓡∂ 4) (morseFun4DBall b)
      (WithMetric.toWithMetric (flatClosedBallMetric 3)
        ⟨0, mem_closedBall_self zero_le_one⟩) = 2 := by
  rw [morseFun4DBall, Lorentzian.morseCoindex_flatClosedBallQuadraticMorseFun_zero]
  exact (fin4_neg_pos_ncard hb).2

/-- Distinguished upper-boundary point `q = (√2 + 1, 0, 1, 0)` in `ℝ⁴`. -/
def qPoint4D : EuclideanSpace ℝ (Fin 4) := !₂[Real.sqrt 2 + 1, 0, 1, 0]

theorem qPoint4D_def : qPoint4D = !₂[Real.sqrt 2 + 1, 0, 1, 0] := rfl

/-- Distinguished lower-boundary point `p = (-(√2 - 1), 0, 1, 0)` in `ℝ⁴`. -/
def pPoint4D : EuclideanSpace ℝ (Fin 4) := !₂[-(Real.sqrt 2 - 1), 0, 1, 0]

theorem pPoint4D_def : pPoint4D = !₂[-(Real.sqrt 2 - 1), 0, 1, 0] := rfl

private theorem norm_x_one_lt_four {x : ℝ} (hx : x ^ 2 < 15) :
    ‖(!₂[x, 0, 1, 0] : EuclideanSpace ℝ (Fin 4))‖ < 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp [Real.norm_eq_abs]; linarith

theorem norm_qPoint4D_lt_four : ‖qPoint4D‖ < 4 := norm_x_one_lt_four <| by
  have hs : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  nlinarith [Real.sq_sqrt zero_le_two]

theorem norm_pPoint4D_lt_four : ‖pPoint4D‖ < 4 := norm_x_one_lt_four <| by
  have hs0 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Rescaled point `(1 / 4) • qPoint4D` inside `FlatClosedBall 3`. -/
def qPointBall : FlatClosedBall 3 := WithMetric.toWithMetric (flatClosedBallMetric 3)
  ⟨(1 / 4 : ℝ) • qPoint4D, mem_closedBall_zero_iff.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_qPoint4D_lt_four]⟩

/-- Rescaled point `(1 / 4) • pPoint4D` inside `FlatClosedBall 3`. -/
def pPointBall : FlatClosedBall 3 := WithMetric.toWithMetric (flatClosedBallMetric 3)
  ⟨(1 / 4 : ℝ) • pPoint4D, mem_closedBall_zero_iff.2 <| by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_pPoint4D_lt_four]⟩

@[simp] theorem qPointBall_val : flatClosedBallVal 3 qPointBall = (1 / 4 : ℝ) • qPoint4D :=
  flatClosedBallVal_toWithMetric 3 _

@[simp] theorem pPointBall_val : flatClosedBallVal 3 pPointBall = (1 / 4 : ℝ) • pPoint4D :=
  flatClosedBallVal_toWithMetric 3 _

theorem isInteriorPoint_qPointBall : (𝓡∂ 4).IsInteriorPoint qPointBall :=
  (mem_interior_flatClosedBall_iff 3 qPointBall).2 <| by
    rw [qPointBall_val, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_qPoint4D_lt_four]

theorem isInteriorPoint_pPointBall : (𝓡∂ 4).IsInteriorPoint pPointBall :=
  (mem_interior_flatClosedBall_iff 3 pPointBall).2 <| by
    rw [pPointBall_val, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_pPoint4D_lt_four]

private theorem mvfderiv_morseFun4D_ne_zero_of_two {b : ℝ} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z 2 ≠ 0) : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) z ≠ 0 := fun h0 ↦ by
  have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z →L[ℝ] ℝ ↦
    L ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single 2 1))) h0
  rw [mvfderiv_morseFun4D_apply, ContinuousLinearEquiv.apply_symm_apply, zero_apply] at hv
  simp [hz] at hv

theorem mvfderiv_morseFun4D_qPoint4D_ne_zero (b : ℝ) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) qPoint4D ≠ 0 :=
  mvfderiv_morseFun4D_ne_zero_of_two (by simp [qPoint4D])

theorem mvfderiv_morseFun4D_pPoint4D_ne_zero (b : ℝ) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) pPoint4D ≠ 0 :=
  mvfderiv_morseFun4D_ne_zero_of_two (by simp [pPoint4D])

private theorem isMorseTimelikeVector_morseFun4D_iff (b ζ : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z) :
    IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v ↔
      (z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) *
          ((NormedSpace.fromTangentSpace z v) 0 ^ 2 + (NormedSpace.fromTangentSpace z v) 1 ^ 2 +
            (NormedSpace.fromTangentSpace z v) 2 ^ 2 + (NormedSpace.fromTangentSpace z v) 3 ^ 2) <
        ζ * (-(z 0 * (NormedSpace.fromTangentSpace z v) 0) -
          b * z 1 * (NormedSpace.fromTangentSpace z v) 1 +
          z 2 * (NormedSpace.fromTangentSpace z v) 2 +
          z 3 * (NormedSpace.fromTangentSpace z v) 3) ^ 2 := by
  have hg : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) z‖ ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, mgradient_morseFun4D,
      PiLp.inner_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
    change (-z 0) * (-z 0) + (-b * z 1) * (-b * z 1) + z 2 * z 2 + z 3 * z 3 = _; ring
  have hv : ‖v‖ ^ 2 = (NormedSpace.fromTangentSpace z v) 0 ^ 2 +
      (NormedSpace.fromTangentSpace z v) 1 ^ 2 + (NormedSpace.fromTangentSpace z v) 2 ^ 2 +
      (NormedSpace.fromTangentSpace z v) 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, PiLp.inner_apply,
      Fin.sum_univ_four]; simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]; ring
  rw [isMorseTimelikeVector_iff_inner_sq_gt, inner_mgradient, mvfderiv_morseFun4D_apply, hg, hv]

private theorem isMorseFutureTimelikeVector_morseFun4D_iff (b ζ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v ↔
      IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v ∧
        0 < -(z 0 * (NormedSpace.fromTangentSpace z v) 0) -
          b * z 1 * (NormedSpace.fromTangentSpace z v) 1 +
          z 2 * (NormedSpace.fromTangentSpace z v) 2 +
          z 3 * (NormedSpace.fromTangentSpace z v) 3 := by
  rw [isMorseFutureTimelikeVector_iff, ← isMorseTimelikeVector_iff, mvfderiv_morseFun4D_apply]

private theorem isMorseFutureTimelikeVector_morseFun4D_smul_iff {b ζ c : ℝ} (hc : 0 < c)
    (z v : EuclideanSpace ℝ (Fin 4)) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (c • z) ((NormedSpace.fromTangentSpace (c • z)).symm (c • v)) ↔
      IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        z ((NormedSpace.fromTangentSpace z).symm v) := by
  rw [isMorseFutureTimelikeVector_morseFun4D_iff, isMorseFutureTimelikeVector_morseFun4D_iff,
    isMorseTimelikeVector_morseFun4D_iff, isMorseTimelikeVector_morseFun4D_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show ((c * z 0) ^ 2 + b ^ 2 * (c * z 1) ^ 2 + (c * z 2) ^ 2 + (c * z 3) ^ 2) *
      ((c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 + (c * v 3) ^ 2) = c ^ 4 *
      ((z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2))
      by ring,
    show -(c * z 0 * (c * v 0)) - b * (c * z 1) * (c * v 1) + c * z 2 * (c * v 2) +
      c * z 3 * (c * v 3) = c ^ 2 * (-(z 0 * v 0) - b * z 1 * v 1 + z 2 * v 2 + z 3 * v 3) by ring,
    show ζ * (c ^ 2 * (-(z 0 * v 0) - b * z 1 * v 1 + z 2 * v 2 + z 3 * v 3)) ^ 2 =
      c ^ 4 * (ζ * (-(z 0 * v 0) - b * z 1 * v 1 + z 2 * v 2 + z 3 * v 3) ^ 2) by ring]
  exact and_congr (mul_lt_mul_iff_right₀ (pow_pos hc 4))
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hc))

private theorem mgradient_morseFun4DBall (b : ℝ) (x : FlatClosedBall 3) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (flatClosedBallVal 3) x
        (mgradient (𝓡∂ 4) (morseFun4DBall b) x) =
      mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) (flatClosedBallVal 3 x) := by
  have hloc := isLocalRiemannianIsometry_flatClosedBallVal 3
  apply ext_inner_right ℝ; intro w; obtain ⟨u, rfl⟩ := hloc.mfderiv_surjective x w
  rw [hloc.inner_mfderiv, inner_mgradient, inner_mgradient, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply, show morseFun4DBall b = morseFun4D b ∘ flatClosedBallVal 3 from
      funext fun y ↦ morseFun4DBall_apply b y,
    mfderiv_comp x ((contDiff_morseFun4D b (k := 1)).differentiable one_ne_zero _).mdifferentiableAt
      (hloc.mdifferentiableAt x)]; rfl

private theorem mvfderiv_morseFun4DBall_ne_zero_iff (b : ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : FlatClosedBall 3) :
    mvfderiv (𝓡∂ 4) (morseFun4DBall b) x ≠ 0 ↔
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) (c • flatClosedBallVal 3 x) ≠ 0 := by
  rw [ne_eq, ne_eq, not_iff_not, ← mgradient_eq_zero_iff (I := 𝓡∂ 4) (f := morseFun4DBall b),
    ← mgradient_eq_zero_iff (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (f := morseFun4D b)]
  have hloc := isLocalRiemannianIsometry_flatClosedBallVal 3
  rw [← (hloc.mfderiv_injective x).eq_iff, map_zero, mgradient_morseFun4DBall,
    ← (NormedSpace.fromTangentSpace (flatClosedBallVal 3 x)).injective.eq_iff,
    ← (NormedSpace.fromTangentSpace (c • flatClosedBallVal 3 x)).injective.eq_iff,
    map_zero, map_zero]
  have heq : ∀ y : EuclideanSpace ℝ (Fin 4),
      NormedSpace.fromTangentSpace y (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) y) =
        !₂[-y 0, -b * y 1, y 2, y 3] := fun y ↦ by rw [mgradient_morseFun4D]; rfl
  rw [heq, heq, PiLp.ext_iff, PiLp.ext_iff]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]; simp [hc]

theorem mvfderiv_morseFun4DBall_qPointBall_ne_zero (b : ℝ) :
    mvfderiv (𝓡∂ 4) (morseFun4DBall b) qPointBall ≠ 0 := by
  rw [mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num), qPointBall_val, smul_smul,
    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
  exact mvfderiv_morseFun4D_qPoint4D_ne_zero b

theorem mvfderiv_morseFun4DBall_pPointBall_ne_zero (b : ℝ) :
    mvfderiv (𝓡∂ 4) (morseFun4DBall b) pPointBall ≠ 0 := by
  rw [mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num), pPointBall_val, smul_smul,
    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
  exact mvfderiv_morseFun4D_pPoint4D_ne_zero b

private theorem isMorseFutureTimelikeVector_scaleFourBallMap_iff {b ζ : ℝ} (x : FlatClosedBall 3)
    (v : TangentSpace (𝓡∂ 4) x) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        ((4 : ℝ) • flatClosedBallVal 3 x)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun y ↦ (4 : ℝ) • flatClosedBallVal 3 y) x v) ↔
      IsMorseFutureTimelikeVector (𝓡∂ 4) (morseFun4DBall b) ζ x v := by
  have hloc := isLocalRiemannianIsometry_flatClosedBallVal 3
  have hsm4 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ (4 : ℝ) • z)
      ((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) (flatClosedBallVal 3 x) :=
    (hasFDerivAt_id (flatClosedBallVal 3 x)).const_smul (4 : ℝ)
  have hmf : mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y ↦ (4 : ℝ) • flatClosedBallVal 3 y) x v =
      (NormedSpace.fromTangentSpace ((4 : ℝ) • flatClosedBallVal 3 x)).symm
        ((4 : ℝ) • NormedSpace.fromTangentSpace (flatClosedBallVal 3 x)
          (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (flatClosedBallVal 3) x v)) := by
    change mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((fun z : EuclideanSpace ℝ (Fin 4) ↦ (4 : ℝ) • z) ∘ flatClosedBallVal 3) x v = _
    rw [mfderiv_comp x hsm4.differentiableAt.mdifferentiableAt (hloc.mdifferentiableAt x),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hsm4.fderiv]; rfl
  rw [hmf, isMorseFutureTimelikeVector_morseFun4D_smul_iff (by norm_num : (0 : ℝ) < 4)]
  have hdv : mvfderiv (𝓡∂ 4) (morseFun4DBall b) x v =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) (flatClosedBallVal 3 x)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (flatClosedBallVal 3) x v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      show morseFun4DBall b = morseFun4D b ∘ flatClosedBallVal 3 from
        funext fun y ↦ morseFun4DBall_apply b y,
      mfderiv_comp x
        ((contDiff_morseFun4D b (k := 1)).differentiable one_ne_zero _).mdifferentiableAt
        (hloc.mdifferentiableAt x)]; rfl
  have hgnorm : ‖mgradient (𝓡∂ 4) (morseFun4DBall b) x‖ =
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) (flatClosedBallVal 3 x)‖ := by
    rw [← mgradient_morseFun4DBall, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      hloc.inner_mfderiv]
  rw [ContinuousLinearEquiv.symm_apply_apply, isMorseFutureTimelikeVector_iff,
    isMorseFutureTimelikeVector_iff, morseLorentzianBilin_apply, morseLorentzianBilin_apply,
    hloc.inner_mfderiv, hgnorm, hdv]

theorem isMorseFutureArcOn_map_scale_four {b ζ : ℝ} {γ : ℝ → FlatClosedBall 3} {s₀ s₁ : ℝ}
    (hγ : IsMorseFutureArcOn (𝓡∂ 4) (morseFun4DBall b) ζ γ s₀ s₁) :
    IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
      (fun t ↦ (4 : ℝ) • flatClosedBallVal 3 (γ t)) s₀ s₁ := by
  have hΦ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x ↦ (4 : ℝ) • flatClosedBallVal 3 x) :=
    ((contDiff_const_smul (4 : ℝ)).contMDiff).comp (contMDiff_flatClosedBallVal 3)
  have hstep : ∀ s t, UniqueDiffWithinAt ℝ s t → MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) γ s t →
      IsMorseFutureTimelikeVector (𝓡∂ 4) (morseFun4DBall b) ζ (γ t)
        (curveVelocityWithin (𝓡∂ 4) γ s t) →
      IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        ((4 : ℝ) • flatClosedBallVal 3 (γ t)) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun r ↦ (4 : ℝ) • flatClosedBallVal 3 (γ r)) s t) := fun s t hu hm ht ↦ by
    change IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ _
      (curveVelocityWithin _ ((fun x ↦ (4 : ℝ) • flatClosedBallVal 3 x) ∘ γ) s t)
    rw [curveVelocityWithin_map (hΦ.mdifferentiableAt (by simp)) hu hm]
    dsimp only [Function.comp_apply]; rwa [isMorseFutureTimelikeVector_scaleFourBallMap_iff]
  rw [isMorseFutureArcOn_iff] at hγ ⊢; rcases hγ with ⟨hs, hcont, hsm, hvel, ha, hb⟩
  refine ⟨hs, hΦ.continuous.comp_continuousOn hcont, hΦ.comp_contMDiffOn hsm, fun t ht ↦ ?_,
    fun hfa ↦ ?_, fun hfb ↦ ?_⟩
  · simpa only [curveVelocityWithin_univ] using hstep Set.univ t uniqueDiffWithinAt_univ
      ((hsm.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
        |>.mdifferentiableWithinAt) (by simpa only [curveVelocityWithin_univ] using hvel t ht)
  · obtain ⟨hca, hva⟩ :=
      ha ((mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num) (γ s₀)).2 hfa)
    exact ⟨hΦ.contMDiffAt.comp_contMDiffWithinAt s₀ hca,
      hstep (Ici s₀) s₀ (uniqueDiffWithinAt_Ici s₀) (hca.mdifferentiableWithinAt (by simp)) hva⟩
  · obtain ⟨hcb, hvb⟩ :=
      hb ((mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num) (γ s₁)).2 hfb)
    exact ⟨hΦ.contMDiffAt.comp_contMDiffWithinAt s₁ hcb,
      hstep (Iic s₁) s₁ (uniqueDiffWithinAt_Iic s₁) (hcb.mdifferentiableWithinAt (by simp)) hvb⟩

theorem mem_morseFuture_morseFun4DBall_to_morseFun4D {b ζ : ℝ} {x y : FlatClosedBall 3}
    (h : y ∈ morseFuture (𝓡∂ 4) (morseFun4DBall b) ζ x) :
    (4 : ℝ) • flatClosedBallVal 3 y ∈
      morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        ((4 : ℝ) • flatClosedBallVal 3 x) := by
  rw [mem_morseFuture_iff] at h ⊢
  induction h with
  | single h1 => rcases h1 with ⟨γ, a, c, harc, rfl, rfl⟩
                 exact .single ⟨_, a, c, isMorseFutureArcOn_map_scale_four harc, rfl, rfl⟩
  | tail _ h2 ih => rcases h2 with ⟨γ, a, c, harc, rfl, rfl⟩
                    exact ih.tail ⟨_, a, c, isMorseFutureArcOn_map_scale_four harc, rfl, rfl⟩

theorem mem_morsePast_morseFun4DBall_to_morseFun4D {b ζ : ℝ} {x y : FlatClosedBall 3}
    (h : y ∈ morsePast (𝓡∂ 4) (morseFun4DBall b) ζ x) :
    (4 : ℝ) • flatClosedBallVal 3 y ∈
      morsePast 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        ((4 : ℝ) • flatClosedBallVal 3 x) := by
  rw [mem_morsePast_iff_mem_morseFuture] at h ⊢
  exact mem_morseFuture_morseFun4DBall_to_morseFun4D h

/-- Lifting `δ : ℝ → ℝ⁴` into `FlatClosedBall 3` at `1 / 4` scale (clamped to `0` outside). -/
def liftScaleFourCurve (δ : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) : FlatClosedBall 3 :=
  WithMetric.toWithMetric (flatClosedBallMetric 3) <| by
    classical
    exact if h : ‖(1 / 4 : ℝ) • δ t‖ ≤ 1 then ⟨(1 / 4 : ℝ) • δ t, mem_closedBall_zero_iff.2 h⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩

@[simp] theorem liftScaleFourCurve_val_of_norm_le {δ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (ht : ‖δ t‖ ≤ 4) : flatClosedBallVal 3 (liftScaleFourCurve δ t) = (1 / 4 : ℝ) • δ t := by
  classical
  have hle : ‖(1 / 4 : ℝ) • δ t‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  rw [flatClosedBallVal_def, liftScaleFourCurve, WithMetric.ofWithMetric_toWithMetric]
  simp only [hle, ↓reduceDIte]

theorem isMorseFutureArcOn_liftScaleFourCurve {b ζ : ℝ} {δ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {s₀ s₁ : ℝ} (hδ : IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ δ s₀ s₁)
    (hbound : ∀ t ∈ Icc s₀ s₁, ‖δ t‖ ≤ 4) :
    IsMorseFutureArcOn (𝓡∂ 4) (morseFun4DBall b) ζ (liftScaleFourCurve δ) s₀ s₁ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  let γ := liftScaleFourCurve δ
  let γ₀ : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t ↦ (γ t).ofWithMetric
  let Φ : FlatClosedBall 3 → EuclideanSpace ℝ (Fin 4) := fun x ↦ (4 : ℝ) • flatClosedBallVal 3 x
  have hΦ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Φ :=
    ((contDiff_const_smul (4 : ℝ)).contMDiff).comp (contMDiff_flatClosedBallVal 3)
  have hval_eq : EqOn (Subtype.val ∘ γ₀) (fun t ↦ (1 / 4 : ℝ) • δ t) (Icc s₀ s₁) := fun t ht ↦ by
    simpa only [Function.comp_apply, γ₀, ← flatClosedBallVal_def] using
      liftScaleFourCurve_val_of_norm_le (hbound t ht)
  have hΦ_eq : EqOn (Φ ∘ γ) δ (Icc s₀ s₁) := fun t ht ↦ by
    simp only [Function.comp_apply, Φ, γ, liftScaleFourCurve_val_of_norm_le (hbound t ht),
      smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
  have hcont_sm : ∀ s t, t ∈ Icc s₀ s₁ → Icc s₀ s₁ ∈ 𝓝[s] t →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ δ s t →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ s t := fun s t ht_cc hs_nhds hsm_t ↦ by
    refine (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric 3) (k := ∞)).contMDiffAt
      |>.comp_contMDiffWithinAt t ((contMDiffWithinAt_iff_comp_subtypeVal_closedBall).2 ?_)
    exact (((contDiff_const_smul (1 / 4 : ℝ) : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ (1 / 4 : ℝ) • z)).contMDiff.contMDiffAt
      (x := δ t)).comp_contMDiffWithinAt t hsm_t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hs_nhds hval_eq) (hval_eq ht_cc)
  have hvel_lift : ∀ s t, t ∈ Icc s₀ s₁ → Icc s₀ s₁ ∈ 𝓝[s] t → UniqueDiffWithinAt ℝ s t →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) γ s t →
      IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (δ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) δ s t) →
      IsMorseFutureTimelikeVector (𝓡∂ 4) (morseFun4DBall b) ζ
        (γ t) (curveVelocityWithin (𝓡∂ 4) γ s t) := fun s t ht_cc hs_nhds hus hmd htim ↦ by
    rw [← isMorseFutureTimelikeVector_scaleFourBallMap_iff (γ t),
      ← curveVelocityWithin_map (hΦ.mdifferentiableAt (by simp)) hus hmd]
    have hl := Filter.EventuallyEq.curveVelocityLiftWithin_eq
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (Filter.eventuallyEq_of_mem hs_nhds hΦ_eq)
      (hΦ_eq ht_cc)
    have hp : ∀ {p q : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))},
        p = q → IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ p.1 p.2
        → IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ q.1 q.2 := by
      rintro p _ rfl h'; exact h'
    have h' : IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (curveVelocityLiftWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) δ s t).proj
        (curveVelocityLiftWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) δ s t).snd := by
      rw [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd]; exact htim
    have h'' := hp hl.symm h'
    rwa [curveVelocityLiftWithin_proj, curveVelocityLiftWithin_snd] at h''
  rw [isMorseFutureArcOn_iff] at hδ ⊢; rcases hδ with ⟨hs, hcont, hsm, hvel, ha, hb⟩
  have hcont_γ₀ : ContinuousOn γ₀ (Icc s₀ s₁) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((continuous_const_smul (1 / 4 : ℝ)).continuousOn.comp hcont
      (mapsTo_univ _ _)).congr fun t ht ↦ hval_eq ht
  have hsm_oo : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Ioo s₀ s₁) := fun t ht ↦ hcont_sm (Ioo s₀ s₁) t
    (Ioo_subset_Icc_self ht) (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) (hsm t ht)
  refine ⟨hs, WithMetric.continuous_toWithMetric.comp_continuousOn hcont_γ₀, hsm_oo, fun t ht ↦ ?_,
    fun hfa ↦ ?_, fun hfb ↦ ?_⟩
  · simpa only [curveVelocityWithin_univ] using hvel_lift Set.univ t (Ioo_subset_Icc_self ht)
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) uniqueDiffWithinAt_univ
      ((hsm_oo.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
        |>.mdifferentiableWithinAt) (by simpa only [curveVelocityWithin_univ] using hvel t ht)
  · obtain ⟨hca, hva⟩ := ha (by
      have h0 := (mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num) (γ s₀)).1 hfa
      rwa [show (4 : ℝ) • flatClosedBallVal 3 (γ s₀) = δ s₀ from
        hΦ_eq (left_mem_Icc.mpr hs.le)] at h0)
    have hmem := mem_of_superset (Ico_mem_nhdsGE hs) Ico_subset_Icc_self
    have hca' := hcont_sm (Ici s₀) s₀ (left_mem_Icc.mpr hs.le) hmem hca
    exact ⟨hca', hvel_lift (Ici s₀) s₀ (left_mem_Icc.mpr hs.le) hmem (uniqueDiffWithinAt_Ici s₀)
      (hca'.mdifferentiableWithinAt (by simp)) hva⟩
  · obtain ⟨hcb, hvb⟩ := hb (by
      have h1 := (mvfderiv_morseFun4DBall_ne_zero_iff b (c := 4) (by norm_num) (γ s₁)).1 hfb
      rwa [show (4 : ℝ) • flatClosedBallVal 3 (γ s₁) = δ s₁ from
        hΦ_eq (right_mem_Icc.mpr hs.le)] at h1)
    have hmem := mem_of_superset (Ioc_mem_nhdsLE hs) Ioc_subset_Icc_self
    have hcb' := hcont_sm (Iic s₁) s₁ (right_mem_Icc.mpr hs.le) hmem hcb
    exact ⟨hcb', hvel_lift (Iic s₁) s₁ (right_mem_Icc.mpr hs.le) hmem (uniqueDiffWithinAt_Iic s₁)
      (hcb'.mdifferentiableWithinAt (by simp)) hvb⟩

end Model4D

/-! ### 2. Rotational Symmetry and Radial Quotient (`subsec:PlaneProjection`) -/

section RadialQuotient

private theorem rotY4D_inner_pair (φ a b c d : ℝ) :
    (Real.cos φ * a - Real.sin φ * b) * (Real.cos φ * c - Real.sin φ * d) +
        (Real.sin φ * a + Real.cos φ * b) * (Real.sin φ * c + Real.cos φ * d) =
      a * c + b * d := by
  linear_combination (a * c + b * d) * Real.cos_sq_add_sin_sq φ

/-- Rotation by angle `φ` in the `(y₁, y₂)`-plane on `ℝ⁴`. -/
def rotY4D (φ : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.isometryOfInner
    { toFun := fun z ↦
        !₂[z 0, z 1, Real.cos φ * z 2 - Real.sin φ * z 3, Real.sin φ * z 2 + Real.cos φ * z 3]
      invFun := fun z ↦
        !₂[z 0, z 1, Real.cos φ * z 2 + Real.sin φ * z 3, -Real.sin φ * z 2 + Real.cos φ * z 3]
      left_inv := fun z ↦ by
        ext i; fin_cases i <;> simp only [Fin.isValue] <;> simp
        · linear_combination (z 2) * Real.cos_sq_add_sin_sq φ
        · linear_combination (z 3) * Real.cos_sq_add_sin_sq φ
      right_inv := fun z ↦ by
        ext i; fin_cases i <;> simp only [Fin.isValue] <;> simp
        · linear_combination (z 2) * Real.cos_sq_add_sin_sq φ
        · linear_combination (z 3) * Real.cos_sq_add_sin_sq φ
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp <;> ring }
    (fun z w ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        LinearEquiv.coe_mk, Fin.isValue]; simp
      linear_combination (z 2 * w 2 + z 3 * w 3) * Real.cos_sq_add_sin_sq φ)

@[simp] theorem rotY4D_apply (φ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    rotY4D φ z =
      !₂[z 0, z 1, Real.cos φ * z 2 - Real.sin φ * z 3, Real.sin φ * z 2 + Real.cos φ * z 3] := rfl

theorem morseFun4D_rotY4D (b φ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    morseFun4D b (rotY4D φ z) = morseFun4D b z := by
  simp only [morseFun4D_apply, rotY4D_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (1 / 2 : ℝ) * (z 2 ^ 2 + z 3 ^ 2) * Real.cos_sq_add_sin_sq φ

theorem isMorseFutureTimelikeVector_rotY4D_iff (b ζ φ : ℝ) (z v : EuclideanSpace ℝ (Fin 4)) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (rotY4D φ z) (rotY4D φ v) ↔
      IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v := by
  let vr : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (rotY4D φ z) :=
    (NormedSpace.fromTangentSpace (rotY4D φ z)).symm (rotY4D φ v)
  let vz : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z := (NormedSpace.fromTangentSpace z).symm v
  change IsMorseFutureTimelikeVector _ _ _ _ vr ↔ IsMorseFutureTimelikeVector _ _ _ _ vz
  rw [isMorseFutureTimelikeVector_morseFun4D_iff, isMorseFutureTimelikeVector_morseFun4D_iff,
    isMorseTimelikeVector_morseFun4D_iff, isMorseTimelikeVector_morseFun4D_iff]
  dsimp only [vr, vz]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h1 := rotY4D_inner_pair φ (z 2) (z 3) (z 2) (z 3)
  have h2 := rotY4D_inner_pair φ (v 2) (v 3) (v 2) (v 3)
  have h3 := rotY4D_inner_pair φ (z 2) (z 3) (v 2) (v 3)
  simp only [← sq] at h1 h2
  simp only [rotY4D_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [add_assoc (z 0 ^ 2 + _), add_assoc (v 0 ^ 2 + _), add_assoc (-(z 0 * v 0) - _), h1, h2, h3,
    ← add_assoc (z 0 ^ 2 + _), ← add_assoc (v 0 ^ 2 + _), ← add_assoc (-(z 0 * v 0) - _)]

/-- Radial quotient map `ϱ(x₁, x₂, y₁, y₂) = (x₁, x₂, √(y₁² + y₂²))`. -/
def radialQuotient (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z 0, z 1, Real.sqrt (z 2 ^ 2 + z 3 ^ 2)]

theorem radialQuotient_def (z : EuclideanSpace ℝ (Fin 4)) :
    radialQuotient z = !₂[z 0, z 1, Real.sqrt (z 2 ^ 2 + z 3 ^ 2)] := rfl

/-- Isometric slice inclusion `ι(x₁, x₂, y) = (x₁, x₂, y, 0)`. -/
def radialLift (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) := !₂[p 0, p 1, p 2, 0]

theorem radialLift_def (p : EuclideanSpace ℝ (Fin 3)) :
    radialLift p = !₂[p 0, p 1, p 2, 0] := rfl

/-- Gradient vector field `∇(ι* f)(x₁, x₂, y) = (-x₁, -b x₂, y)` on `ℝ³`. -/
def grad3D (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 0, -b * p 1, p 2]

theorem grad3D_def (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    grad3D b p = !₂[-p 0, -b * p 1, p 2] := rfl

/-- Differential of `radialQuotient` at `z` applied to `v` (`(y₁, y₂) ≠ 0`). -/
def projQuotVel (z v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, (z 2 * v 2 + z 3 * v 3) / Real.sqrt (z 2 ^ 2 + z 3 ^ 2)]

theorem projQuotVel_def (z v : EuclideanSpace ℝ (Fin 4)) :
    projQuotVel z v = !₂[v 0, v 1, (z 2 * v 2 + z 3 * v 3) / Real.sqrt (z 2 ^ 2 + z 3 ^ 2)] := rfl

@[simp] theorem radialQuotient_radialLift {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ p 2) :
    radialQuotient (radialLift p) = p := by
  ext i; fin_cases i <;> simp [radialQuotient, radialLift, Real.sqrt_sq hp]

/-- Quotient cone timelike predicate `C_ϱ` on `ℝ² × ℝ` (`subsec:PlaneProjection`). -/
def IsQuotientTimelike (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2 < ζ * inner ℝ (grad3D b p) v ^ 2

/-- Quotient future-timelike predicate `C⁺_ϱ` on `ℝ² × ℝ`. -/
def IsQuotientFutureTimelike (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsQuotientTimelike b ζ p v ∧ 0 < inner ℝ (grad3D b p) v

/-- Quotient past-timelike predicate `C⁻_ϱ` on `ℝ² × ℝ`. -/
def IsQuotientPastTimelike (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsQuotientTimelike b ζ p v ∧ inner ℝ (grad3D b p) v < 0

/-- Quotient lightlike predicate `∂C_ϱ` on `ℝ² × ℝ`. -/
def IsQuotientLightlike (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  v ≠ 0 ∧ grad3D b p ≠ 0 ∧ ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2 = ζ * inner ℝ (grad3D b p) v ^ 2

/-- Quotient spacelike predicate on `ℝ² × ℝ`. -/
def IsQuotientSpacelike (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ζ * inner ℝ (grad3D b p) v ^ 2 < ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2

@[simp, grind =] theorem isQuotientTimelike_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsQuotientTimelike b ζ p v ↔ ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2 < ζ * inner ℝ (grad3D b p) v ^ 2 :=
  Iff.rfl

@[simp, grind =] theorem isQuotientFutureTimelike_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsQuotientFutureTimelike b ζ p v ↔ IsQuotientTimelike b ζ p v ∧ 0 < inner ℝ (grad3D b p) v :=
  Iff.rfl

@[simp, grind =] theorem isQuotientPastTimelike_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsQuotientPastTimelike b ζ p v ↔ IsQuotientTimelike b ζ p v ∧ inner ℝ (grad3D b p) v < 0 :=
  Iff.rfl

@[simp, grind =] theorem isQuotientLightlike_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsQuotientLightlike b ζ p v ↔
      v ≠ 0 ∧ grad3D b p ≠ 0 ∧ ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2 = ζ * inner ℝ (grad3D b p) v ^ 2 :=
  Iff.rfl

@[simp, grind =] theorem isQuotientSpacelike_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsQuotientSpacelike b ζ p v ↔ ζ * inner ℝ (grad3D b p) v ^ 2 < ‖grad3D b p‖ ^ 2 * ‖v‖ ^ 2 :=
  Iff.rfl

theorem norm_sq_grad3D (b : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖grad3D b p‖ ^ 2 = p 0 ^ 2 + b ^ 2 * p 1 ^ 2 + p 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [grad3D, Fin.isValue, RCLike.inner_apply, conj_trivial]; simp; ring

theorem inner_grad3D (b : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (grad3D b p) v = -(p 0 * v 0) - b * p 1 * v 1 + p 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [grad3D, Fin.isValue, RCLike.inner_apply, conj_trivial]; simp; ring

private theorem norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem isMorseTimelikeVector_radialLift_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (radialLift p) (radialLift v) ↔ IsQuotientTimelike b ζ p v := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (radialLift p) :=
    (NormedSpace.fromTangentSpace (radialLift p)).symm (radialLift v)
  change IsMorseTimelikeVector _ _ _ _ vt ↔ _
  rw [isMorseTimelikeVector_morseFun4D_iff, isQuotientTimelike_iff, norm_sq_grad3D, norm_sq_e3,
    inner_grad3D]
  dsimp only [vt]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [radialLift]

theorem isMorseFutureTimelikeVector_radialLift_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (radialLift p) (radialLift v) ↔ IsQuotientFutureTimelike b ζ p v := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (radialLift p) :=
    (NormedSpace.fromTangentSpace (radialLift p)).symm (radialLift v)
  change IsMorseFutureTimelikeVector _ _ _ _ vt ↔ _
  rw [isMorseFutureTimelikeVector_morseFun4D_iff, isQuotientFutureTimelike_iff,
    show IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ (radialLift p) vt ↔
      IsQuotientTimelike b ζ p v from isMorseTimelikeVector_radialLift_iff b ζ p v, inner_grad3D]
  dsimp only [vt]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [radialLift]

theorem isMorsePastTimelikeVector_radialLift_iff (b ζ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    IsMorsePastTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ
        (radialLift p) (radialLift v) ↔ IsQuotientPastTimelike b ζ p v := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (radialLift p) :=
    (NormedSpace.fromTangentSpace (radialLift p)).symm (radialLift v)
  change IsMorsePastTimelikeVector _ _ _ _ vt ↔ _
  rw [isMorsePastTimelikeVector_iff, ← isMorseTimelikeVector_iff, mvfderiv_morseFun4D_apply,
    isQuotientPastTimelike_iff,
    show IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ (radialLift p) vt ↔
      IsQuotientTimelike b ζ p v from isMorseTimelikeVector_radialLift_iff b ζ p v, inner_grad3D]
  dsimp only [vt]; rw [ContinuousLinearEquiv.apply_symm_apply]; simp [radialLift]

private theorem projQuotVel_bounds {b : ℝ} {z v : EuclideanSpace ℝ (Fin 4)}
    (hz : z 2 ^ 2 + z 3 ^ 2 ≠ 0) :
    ‖grad3D b (radialQuotient z)‖ ^ 2 = z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ∧
      inner ℝ (grad3D b (radialQuotient z)) (projQuotVel z v) =
        -(z 0 * v 0) - b * z 1 * v 1 + z 2 * v 2 + z 3 * v 3 ∧
      ‖projQuotVel z v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  have hpos : 0 < z 2 ^ 2 + z 3 ^ 2 := lt_of_le_of_ne (by positivity) hz.symm
  have hsq : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) ^ 2 = z 2 ^ 2 + z 3 ^ 2 := Real.sq_sqrt hpos.le
  have hy_ne : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sq_grad3D]; simp [radialQuotient, hsq]; ring
  · rw [inner_grad3D]; simp [radialQuotient, projQuotVel]; field_simp [hy_ne]; ring
  · rw [norm_sq_e3]
    change v 0 ^ 2 + v 1 ^ 2 + ((z 2 * v 2 + z 3 * v 3) / Real.sqrt (z 2 ^ 2 + z 3 ^ 2)) ^ 2 ≤ _
    rw [div_pow, hsq]
    have hcs : (z 2 * v 2 + z 3 * v 3) ^ 2 / (z 2 ^ 2 + z 3 ^ 2) ≤ v 2 ^ 2 + v 3 ^ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (z 2 * v 3 - z 3 * v 2)]
    linarith

theorem isQuotientTimelike_projQuotVel {b ζ : ℝ} {z v : EuclideanSpace ℝ (Fin 4)}
    (hz : z 2 ^ 2 + z 3 ^ 2 ≠ 0)
    (hv : IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v) :
    IsQuotientTimelike b ζ (radialQuotient z) (projQuotVel z v) := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z := (NormedSpace.fromTangentSpace z).symm v
  have hv' : IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z vt := hv
  rw [isMorseTimelikeVector_morseFun4D_iff, ContinuousLinearEquiv.apply_symm_apply] at hv'
  obtain ⟨hg, hi, hn⟩ := projQuotVel_bounds (b := b) (v := v) hz
  rw [isQuotientTimelike_iff, hg, hi]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by rw [← hg]; exact sq_nonneg _)) hv'

theorem isQuotientFutureTimelike_projQuotVel {b ζ : ℝ} {z v : EuclideanSpace ℝ (Fin 4)}
    (hz : z 2 ^ 2 + z 3 ^ 2 ≠ 0)
    (hv : IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v) :
    IsQuotientFutureTimelike b ζ (radialQuotient z) (projQuotVel z v) := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z := (NormedSpace.fromTangentSpace z).symm v
  have hv' : IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z vt := hv
  rw [isMorseFutureTimelikeVector_morseFun4D_iff, ContinuousLinearEquiv.apply_symm_apply] at hv'
  exact ⟨isQuotientTimelike_projQuotVel hz hv'.1, (projQuotVel_bounds hz).2.1 ▸ hv'.2⟩

theorem isQuotientPastTimelike_projQuotVel {b ζ : ℝ} {z v : EuclideanSpace ℝ (Fin 4)}
    (hz : z 2 ^ 2 + z 3 ^ 2 ≠ 0)
    (hv : IsMorsePastTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z v) :
    IsQuotientPastTimelike b ζ (radialQuotient z) (projQuotVel z v) := by
  let vt : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) z := (NormedSpace.fromTangentSpace z).symm v
  have hv' : IsMorsePastTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z vt := hv
  rw [isMorsePastTimelikeVector_iff, ← isMorseTimelikeVector_iff, mvfderiv_morseFun4D_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hv'
  exact ⟨isQuotientTimelike_projQuotVel hz hv'.1, (projQuotVel_bounds hz).2.1 ▸ hv'.2⟩

theorem not_isMorseTimelikeVector_of_not_isQuotientTimelike {b ζ : ℝ}
    {z w : EuclideanSpace ℝ (Fin 4)} {v₀ v₁ v_y : ℝ} (hz : z 2 ^ 2 + z 3 ^ 2 ≠ 0)
    (hw0 : w 0 = v₀) (hw1 : w 1 = v₁)
    (hwy : z 2 * w 2 + z 3 * w 3 = Real.sqrt (z 2 ^ 2 + z 3 ^ 2) * v_y)
    (hnot : ¬ IsQuotientTimelike b ζ (radialQuotient z) !₂[v₀, v₁, v_y]) :
    ¬ IsMorseTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ z w := by
  intro htim
  have hy_ne : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hz.symm)).ne'
  have heq : projQuotVel z w = !₂[v₀, v₁, v_y] := by
    ext i; fin_cases i <;> simp [projQuotVel, hw0, hw1, hwy, hy_ne]
  exact hnot (heq ▸ isQuotientTimelike_projQuotVel hz htim)

theorem hasDerivWithinAt_radialQuotient_comp {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ v s t) (hz : (γ t) 2 ^ 2 + (γ t) 3 ^ 2 ≠ 0) :
    HasDerivWithinAt (radialQuotient ∘ γ) (projQuotVel (γ t) v) s t := by
  have hc : ∀ i : Fin 4, HasDerivWithinAt (fun r ↦ γ r i) (v i) s t := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt t hγ
  have hsq : HasDerivWithinAt (fun r ↦ Real.sqrt (γ r 2 ^ 2 + γ r 3 ^ 2))
      ((γ t 2 * v 2 + γ t 3 * v 3) / Real.sqrt (γ t 2 ^ 2 + γ t 3 ^ 2)) s t := by
    have hsr : Real.sqrt (γ t 2 ^ 2 + γ t 3 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hz.symm)).ne'
    refine ((hc 2).fun_pow 2 |>.fun_add ((hc 3).fun_pow 2)).sqrt hz |>.congr_deriv ?_
    change (2 * γ t 2 ^ 1 * v 2 + 2 * γ t 3 ^ 1 * v 3) / (2 * Real.sqrt _) = _; field_simp [hsr]
  have hcomb : (fun r ↦ radialQuotient (γ r)) = fun r ↦ γ r 0 • EuclideanSpace.single 0 1 +
      γ r 1 • EuclideanSpace.single 1 1 +
      Real.sqrt (γ r 2 ^ 2 + γ r 3 ^ 2) • EuclideanSpace.single 2 1 := by
    ext r i; fin_cases i <;> simp [radialQuotient]
  have hw : projQuotVel (γ t) v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1
      + ((γ t 2 * v 2 + γ t 3 * v 3) / Real.sqrt (γ t 2 ^ 2 + γ t 3 ^ 2)) •
        EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [projQuotVel]
  change HasDerivWithinAt (fun r ↦ radialQuotient (γ r)) (projQuotVel (γ t) v) s t
  rw [hcomb, hw]; exact (((hc 0).smul_const _).add ((hc 1).smul_const _)).add (hsq.smul_const _)

theorem isQuotientFutureTimelike_deriv_radialQuotient_of_isMorseFutureArcOn {b ζ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {s₀ s₁ t : ℝ}
    (hγ : IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) ζ γ s₀ s₁)
    (ht : t ∈ Ioo s₀ s₁) (hz : (γ t) 2 ^ 2 + (γ t) 3 ^ 2 ≠ 0) :
    HasDerivAt (radialQuotient ∘ γ)
        (projQuotVel (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t)) t ∧
      IsQuotientFutureTimelike b ζ (radialQuotient (γ t))
        (projQuotVel (γ t) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t)) := by
  have hmd := (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  have hdv : (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t : EuclideanSpace ℝ (Fin 4)) =
      deriv γ t := by rw [curveVelocity_eq_deriv]
  have hd : HasDerivAt γ (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ t :
      EuclideanSpace ℝ (Fin 4)) t := hdv ▸ hmd.differentiableAt.hasFDerivAt.hasDerivAt
  exact ⟨hasDerivWithinAt_univ.1 (hasDerivWithinAt_radialQuotient_comp hd.hasDerivWithinAt hz),
    isQuotientFutureTimelike_projQuotVel hz (hγ.vel_Ioo ht)⟩

end RadialQuotient

end Papers.arxiv_2402_16571

end
