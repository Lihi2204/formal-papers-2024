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

public import Papers.arxiv_2402_16571.OmegaRegions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Future Chronological Inclusion `I⁺(p) ⊆ I⁺(q)` (`lem:IplusInclusion`)

Formalizes `Ω̂⁺(b)`, the planar push-off and three-piece chronological relaxation from `q` into
`Ω̂⁺(b)`, the unconditional inclusion `I⁺(p) ⊆ I⁺(q)` for all `b : ℝ` on `ℝ⁴` and `FlatClosedBall 3`
(`lem:IplusInclusion`, ll. 700--742, `IplusInc1.png`--`IplusInc3.png`), and a counterexample at
`b = 8` showing `I⁺(p) ⊈ Ω̂⁺(8)` (l. 710) of `main.tex`
(`arXiv:2402.16571v1`).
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
private theorem e4_eq_sum_single (x₀ x₁ x₂ x₃ : ℝ) : (!₂[x₀, x₁, x₂, x₃] : E4) =
    x₀ • EuclideanSpace.single 0 1 + x₁ • EuclideanSpace.single 1 1 +
      x₂ • EuclideanSpace.single 2 1 + x₃ • EuclideanSpace.single 3 1 := by
  ext i; fin_cases i <;> simp only [Fin.isValue] <;> simp
private theorem contDiff_e4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (h₃ : ContDiff ℝ ∞ f₃) :
    ContDiff ℝ ∞ (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t, f₃ t] : E4)) := by
  simp only [e4_eq_sum_single]; exact (((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add
    (h₂.smul contDiff_const)).add (h₃.smul contDiff_const)
private theorem hasDerivAt_e4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {v₀ v₁ v₂ v₃ t : ℝ} (h₀ : HasDerivAt f₀ v₀ t)
    (h₁ : HasDerivAt f₁ v₁ t) (h₂ : HasDerivAt f₂ v₂ t) (h₃ : HasDerivAt f₃ v₃ t) :
    HasDerivAt (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r, f₃ r] : E4)) !₂[v₀, v₁, v₂, v₃] t := by
  simp only [e4_eq_sum_single]; exact (((h₀.smul_const _).add (h₁.smul_const _)).add
    (h₂.smul_const _)).add (h₃.smul_const _)
private def gradVec4D (b : ℝ) (z : E4) : E4 := !₂[-z 0, -b * z 1, z 2, z 3]
private def isInCone (v g : E4) : Prop := ‖g‖ ^ 2 * ‖v‖ ^ 2 < 2 * inner ℝ g v ^ 2 ∧ 0 < inner ℝ g v
private theorem isInCone_gradVec4D_iff (b : ℝ) (z w : E4) : isInCone w (gradVec4D b z) ↔
    (z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) <
      2 * (-(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3) ^ 2 ∧
    0 < -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 := by
  rw [isInCone, norm_sq_e4, norm_sq_e4, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [gradVec4D, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [show (-z 0) ^ 2 + (-b * z 1) ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
      z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 by ring,
    show w 0 * -z 0 + w 1 * (-b * z 1) + w 2 * z 2 + w 3 * z 3 =
      -(z 0 * w 0) - b * z 1 * w 1 + z 2 * w 2 + z 3 * w 3 by ring]
private theorem isMorseFutureTimelikeVector_iff_isInCone (b : ℝ) (z : E4)
    (v : TangentSpace 𝓘(ℝ, E4) z) : IsMorseFutureTimelikeVector 𝓘(ℝ, E4) (morseFun4D b) 2 z v ↔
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
  rcases htim t ht with ⟨v, hd, hv⟩; rw [isMorseFutureTimelikeVector_iff_isInCone,
    NormedSpace.fromTangentSpace_apply, curveVelocityWithin_eq_derivWithin,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hac t ht)]; exact hv

/-- Preimage in `ℝ⁴ \ (ℝ² × {0})` of `Ω⁺(b)` under `π ∘ ϱ` (`lem:IplusInclusion`). -/
def omegaHatPlusSet (b : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {z | 0 < z 2 ^ 2 + z 3 ^ 2 ∧ projAffine (radialQuotient z) ∈ omegaPlusSet b}
theorem omegaHatPlusSet_def (b : ℝ) : omegaHatPlusSet b =
    {z | 0 < z 2 ^ 2 + z 3 ^ 2 ∧ projAffine (radialQuotient z) ∈ omegaPlusSet b} := rfl
/-- Explicit polynomial characterization of `omegaHatPlusSet b` (`lem:IplusInclusion`). -/
theorem mem_omegaHatPlusSet_iff (b : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ omegaHatPlusSet b ↔ 0 < z 2 ^ 2 + z 3 ^ 2 ∧
      (z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) <
        2 * (-z 0 ^ 2 - b * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ^ 2 ∧
      0 < -z 0 ^ 2 - b * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [omegaHatPlusSet_def, mem_ofPred_eq, radialQuotient_def, projAffine_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mem_omegaPlusSet_iff, rhoOnConePoly_def]; refine and_congr_right fun hy ↦ ?_
  set r := Real.sqrt (z 2 ^ 2 + z 3 ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hy
  have hr_sq : r ^ 2 = z 2 ^ 2 + z 3 ^ 2 := Real.sq_sqrt hy.le
  rw [show ((z 0 / r) ^ 2 + b ^ 2 * (z 1 / r) ^ 2 + 1) * ((z 0 / r) ^ 2 + (z 1 / r) ^ 2 + 1) -
      2 * (-(z 0 / r) ^ 2 - b * (z 1 / r) ^ 2 + 1) ^ 2 =
      ((z 0 ^ 2 + b ^ 2 * z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)) *
        (z 0 ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)) -
        2 * (-z 0 ^ 2 - b * z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)) ^ 2) / r ^ 4 by
      rw [← hr_sq]; field_simp [hr_pos.ne'],
    show -(z 0 / r) ^ 2 - b * (z 1 / r) ^ 2 + 1 =
      (-z 0 ^ 2 - b * z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)) / r ^ 2 by
      rw [← hr_sq]; field_simp [hr_pos.ne'],
    div_lt_iff₀ (pow_pos hr_pos 4), zero_mul, sub_lt_zero,
    div_pos_iff_of_pos_right (sq_pos_of_pos hr_pos)]; simp only [← add_assoc]
/-- Radial future-timelike characterization of `omegaHatPlusSet b` (`lem:IplusInclusion`). -/
theorem mem_omegaHatPlusSet_iff_timelike (b : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ omegaHatPlusSet b ↔ 0 < z 2 ^ 2 + z 3 ^ 2 ∧
      IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 z
        ((NormedSpace.fromTangentSpace z).symm z) := by
  rw [mem_omegaHatPlusSet_iff, isMorseFutureTimelikeVector_iff_isInCone,
    ContinuousLinearEquiv.apply_symm_apply, isInCone_gradVec4D_iff]; simp only [← sq]
  rw [show -(z 0 ^ 2) - b * z 1 * z 1 + z 2 ^ 2 + z 3 ^ 2 =
    -z 0 ^ 2 - b * z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 by ring]

/-- Planar `π/4`-rotated gradient `V(x, y) = \mathrm{Rot}_{π/4}(-x, y)` (`main.tex`, l. 721). -/
def lightlikePlanarVec (x y : ℝ) : Fin 2 → ℝ :=
  (1 / Real.sqrt 2) • (Matrix.of ![![(1 : ℝ), -1], ![1, 1]]).mulVec ![-x, y]
theorem lightlikePlanarVec_def (x y : ℝ) : lightlikePlanarVec x y =
    (1 / Real.sqrt 2) • (Matrix.of ![![(1 : ℝ), -1], ![1, 1]]).mulVec ![-x, y] := rfl
/-- At `(√2 + 1, 1)`, `V(√2 + 1, 1) = -(√2 + 1, 1)` (`lem:IplusInclusion`, ll. 722--727). -/
theorem lightlikePlanarVec_q :
    lightlikePlanarVec (Real.sqrt 2 + 1) 1 = -![Real.sqrt 2 + 1, 1] := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, lightlikePlanarVec_def, Pi.smul_apply,
      Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
    field_simp [hs2] <;> linarith [hsq]

/-- Clockwise planar push-off `W_ϵ(x, y) = \mathrm{Rot}_{π/4 - ϵ}(-x, y)` (`main.tex`, l. 730). -/
def pushedPlanarVec (ϵ x y : ℝ) : Fin 2 → ℝ :=
  (Matrix.of ![![Real.cos (Real.pi / 4 - ϵ), -Real.sin (Real.pi / 4 - ϵ)],
    ![Real.sin (Real.pi / 4 - ϵ), Real.cos (Real.pi / 4 - ϵ)]]).mulVec ![-x, y]
theorem pushedPlanarVec_def (ϵ x y : ℝ) : pushedPlanarVec ϵ x y =
    (Matrix.of ![![Real.cos (Real.pi / 4 - ϵ), -Real.sin (Real.pi / 4 - ϵ)],
      ![Real.sin (Real.pi / 4 - ϵ), Real.cos (Real.pi / 4 - ϵ)]]).mulVec ![-x, y] := rfl
theorem pushedPlanarVec_zero (x y : ℝ) : pushedPlanarVec 0 x y = lightlikePlanarVec x y := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, pushedPlanarVec_def, lightlikePlanarVec_def,
      sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four, Pi.smul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] <;>
    field_simp [hs2] <;> [linear_combination (-x - y) * hsq; linear_combination (-x + y) * hsq]
/-- For `ϵ ∈ (0, π / 4)`, `pushedPlanarVec ϵ` at `qPoint4D` is future-timelike (ll. 728--731). -/
theorem isMorseFutureTimelikeVector_pushedPlanarVec_qPoint4D (b : ℝ) {ϵ : ℝ}
    (hϵ : ϵ ∈ Ioo 0 (Real.pi / 4)) :
    IsMorseFutureTimelikeVector 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 qPoint4D
      ((NormedSpace.fromTangentSpace qPoint4D).symm !₂[pushedPlanarVec ϵ (Real.sqrt 2 + 1) 1 0, 0,
        pushedPlanarVec ϵ (Real.sqrt 2 + 1) 1 1, 0]) := by
  rw [isMorseFutureTimelikeVector_iff_isInCone, ContinuousLinearEquiv.apply_symm_apply,
    isInCone_gradVec4D_iff, qPoint4D_def]
  set α := Real.pi / 4 - ϵ with hα; set x := Real.sqrt 2 + 1
  have hc_gt : Real.sqrt 2 / 2 < Real.cos α := Real.cos_pi_div_four ▸ Real.strictAntiOn_cos
    (⟨by linarith [hϵ.2], by linarith [hϵ.1, Real.pi_pos]⟩ : α ∈ Icc 0 Real.pi)
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : Real.pi / 4 ∈ Icc 0 Real.pi)
    (by linarith [hϵ.1])
  have hc_pos : 0 < Real.cos α := by linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hc_sq : 1 < 2 * Real.cos α ^ 2 := by
    have h1 := pow_lt_pow_left₀ hc_gt (by positivity) two_ne_zero
    rw [div_pow, Real.sq_sqrt zero_le_two] at h1; linarith
  have hx_pos : 0 < x ^ 2 + 1 := by positivity
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pushedPlanarVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ← hα]
  rw [show (Real.cos α * -x + -Real.sin α * 1) ^ 2 + 0 ^ 2 +
      (Real.sin α * -x + Real.cos α * 1) ^ 2 + 0 ^ 2 = x ^ 2 + 1 by
      linear_combination (x ^ 2 + 1) * Real.cos_sq_add_sin_sq α,
    show -(x * (Real.cos α * -x + -Real.sin α * 1)) - b * 0 * 0 +
      1 * (Real.sin α * -x + Real.cos α * 1) + 0 * 0 = Real.cos α * (x ^ 2 + 1) by ring,
    show x ^ 2 + b ^ 2 * 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = x ^ 2 + 1 by ring]
  exact ⟨by nlinarith [sq_pos_of_pos hx_pos], mul_pos hc_pos hx_pos⟩

/-- Globally `C^∞` hyperbolic curve from `qPoint4D` to `!₂[0, 0, δ, 0]` (`IplusInc1.png`). -/
def qToYAxisCurve (δ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let u := (1 - t) * (Real.sqrt 2 + 1); let w := (1 - t) * -(Real.sqrt 2 + 1) + t * (δ ^ 2 / 2)
  let y₁ := Real.sqrt (w + Real.sqrt (w ^ 2 + u ^ 2)); !₂[u / y₁, 0, y₁, 0]
theorem qToYAxisCurve_def (δ t : ℝ) : qToYAxisCurve δ t =
    let u := (1 - t) * (Real.sqrt 2 + 1); let w := (1 - t) * -(Real.sqrt 2 + 1) + t * (δ ^ 2 / 2)
    let y₁ := Real.sqrt (w + Real.sqrt (w ^ 2 + u ^ 2)); !₂[u / y₁, 0, y₁, 0] := rfl
private theorem qToYAxisCurve_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    let u := (1 - t) * (Real.sqrt 2 + 1); let w := (1 - t) * -(Real.sqrt 2 + 1) + t * (δ ^ 2 / 2)
    0 < w ^ 2 + u ^ 2 ∧ 0 < w + Real.sqrt (w ^ 2 + u ^ 2) := by
  intro u w; have hs : 0 < Real.sqrt 2 + 1 := add_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_one
  have hwu : 0 < w ^ 2 + u ^ 2 := by
    by_contra hle; rw [not_lt] at hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg w, sq_nonneg u]
    have hw0 : w = 0 := by nlinarith [sq_nonneg w, sq_nonneg u]
    have ht1 : t = 1 := by dsimp [u] at hu0; nlinarith [mul_eq_zero.1 hu0]
    dsimp [w] at hw0; rw [ht1] at hw0; nlinarith [sq_pos_of_pos hδ]
  have hR : 0 < Real.sqrt (w ^ 2 + u ^ 2) := Real.sqrt_pos.mpr hwu
  refine ⟨hwu, by_contra fun hle ↦ ?_⟩; rw [not_lt] at hle
  have hge : -w ≤ Real.sqrt (w ^ 2 + u ^ 2) :=
    le_of_pow_le_pow_left₀ two_ne_zero hR.le (by rw [Real.sq_sqrt hwu.le]; nlinarith [sq_nonneg u])
  have hu0 : u = 0 := by nlinarith [sq_nonneg u, Real.sq_sqrt hwu.le]
  have ht1 : t = 1 := by dsimp [u] at hu0; nlinarith [mul_eq_zero.1 hu0]
  linarith [show 0 < w by dsimp [w]; rw [ht1]; nlinarith [sq_pos_of_pos hδ]]
theorem qToYAxisCurve_zero (δ : ℝ) : qToYAxisCurve δ 0 = qPoint4D := by
  rw [qToYAxisCurve_def, qPoint4D_def]; dsimp only
  have hR : Real.sqrt (((1 - 0) * -(Real.sqrt 2 + 1) + 0 * (δ ^ 2 / 2)) ^ 2 +
      ((1 - 0) * (Real.sqrt 2 + 1)) ^ 2) = 2 + Real.sqrt 2 := by
    rw [show ((1 - 0) * -(Real.sqrt 2 + 1) + 0 * (δ ^ 2 / 2)) ^ 2 +
      ((1 - 0) * (Real.sqrt 2 + 1)) ^ 2 = (2 + Real.sqrt 2) ^ 2 by
      linear_combination Real.sq_sqrt zero_le_two]
    exact Real.sqrt_sq (add_nonneg zero_le_two (Real.sqrt_nonneg 2))
  rw [hR, show (1 - 0) * -(Real.sqrt 2 + 1) + 0 * (δ ^ 2 / 2) + (2 + Real.sqrt 2) = 1 by ring,
    Real.sqrt_one, sub_zero, one_mul, div_one]
theorem qToYAxisCurve_one {δ : ℝ} (hδ : 0 < δ) : qToYAxisCurve δ 1 = !₂[0, 0, δ, 0] := by
  rw [qToYAxisCurve_def]; dsimp only
  have hR : Real.sqrt (((1 - 1) * -(Real.sqrt 2 + 1) + 1 * (δ ^ 2 / 2)) ^ 2 +
      ((1 - 1) * (Real.sqrt 2 + 1)) ^ 2) = δ ^ 2 / 2 := by
    rw [show ((1 - 1) * -(Real.sqrt 2 + 1) + 1 * (δ ^ 2 / 2)) ^ 2 +
      ((1 - 1) * (Real.sqrt 2 + 1)) ^ 2 = (δ ^ 2 / 2) ^ 2 by ring]
    exact Real.sqrt_sq (div_nonneg (sq_nonneg δ) zero_le_two)
  rw [hR, show (1 - 1) * -(Real.sqrt 2 + 1) + 1 * (δ ^ 2 / 2) + δ ^ 2 / 2 = δ ^ 2 by ring,
    Real.sqrt_sq hδ.le, sub_self, zero_mul, zero_div]
theorem norm_qToYAxisCurve_le_three {δ t : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (ht : t ∈ Icc 0 1) :
    ‖qToYAxisCurve δ t‖ ≤ 3 := by
  obtain ⟨hwu, hwR⟩ := qToYAxisCurve_pos hδ₀ t; set u := (1 - t) * (Real.sqrt 2 + 1)
  set w := (1 - t) * -(Real.sqrt 2 + 1) + t * (δ ^ 2 / 2)
  set R := Real.sqrt (w ^ 2 + u ^ 2); set y₁ := Real.sqrt (w + R)
  have hy₁_sq : y₁ ^ 2 = w + R := Real.sq_sqrt hwR.le
  have hR_sq : R ^ 2 = w ^ 2 + u ^ 2 := Real.sq_sqrt hwu.le
  have hx₁_sq : (u / y₁) ^ 2 = R - w := by
    rw [div_pow, hy₁_sq, div_eq_iff hwR.ne']; linear_combination hR_sq.symm
  have hs2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hu_le : u ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith : 0 ≤ Real.sqrt 2 + 1),
      show u ≤ 5 / 2 by dsimp [u]; nlinarith [ht.1]]
  have hw_le : w ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [show -(5 / 2 : ℝ) ≤ w by dsimp [w]; nlinarith [ht.1, ht.2, sq_nonneg δ],
      show w ≤ 5 / 2 by dsimp [w]; nlinarith [ht.1, ht.2]]
  have hR_lt : R < 4 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hR_sq]; linarith)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_; rw [norm_sq_e4, qToYAxisCurve_def]
  dsimp only; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hx₁_sq, hy₁_sq]; linarith
/-- Piece 1 (`lem:IplusInclusion`, `IplusInc1.png`): `qToYAxisCurve δ` is future-timelike. -/
theorem isMorseFutureArcOn_qToYAxisCurve (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 (qToYAxisCurve δ) 0 1 := by
  let u : ℝ → ℝ := fun t ↦ (1 - t) * (Real.sqrt 2 + 1)
  let w : ℝ → ℝ := fun t ↦ (1 - t) * -(Real.sqrt 2 + 1) + t * (δ ^ 2 / 2)
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (w t ^ 2 + u t ^ 2)
  let y₁ : ℝ → ℝ := fun t ↦ Real.sqrt (w t + R t); let x₁ : ℝ → ℝ := fun t ↦ u t / y₁ t
  have hpos := fun t ↦ qToYAxisCurve_pos hδ t
  have hu_sm : ContDiff ℝ ∞ u := (contDiff_const.sub contDiff_id).mul contDiff_const
  have hw_sm : ContDiff ℝ ∞ w :=
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have hy₁_sm : ContDiff ℝ ∞ y₁ :=
    (hw_sm.add (((hw_sm.pow 2).add (hu_sm.pow 2)).sqrt fun t ↦ (hpos t).1.ne')).sqrt
      fun t ↦ (hpos t).2.ne'
  have hx₁_sm : ContDiff ℝ ∞ x₁ := hu_sm.div hy₁_sm fun t ↦ (Real.sqrt_pos.mpr (hpos t).2).ne'
  change IsMorseFutureArcOn _ _ _ (fun t ↦ !₂[x₁ t, 0, y₁ t, 0]) 0 1
  refine isMorseFutureArcOn_of_contDiff zero_lt_one
    (contDiff_e4 hx₁_sm contDiff_const hy₁_sm contDiff_const) fun t _ ↦ ?_
  set du : ℝ := -(Real.sqrt 2 + 1); set dw : ℝ := Real.sqrt 2 + 1 + δ ^ 2 / 2
  have hu_d : HasDerivAt u du t := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
    (Real.sqrt 2 + 1)).congr_deriv (by dsimp [du]; ring)
  have hw_d : HasDerivAt w dw t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (-(Real.sqrt 2 + 1))).add
      ((hasDerivAt_id t).mul_const (δ ^ 2 / 2))).congr_deriv (by dsimp [dw]; ring)
  obtain ⟨y₁', hy₁_d⟩ : ∃ y₁', HasDerivAt y₁ y₁' t := ⟨_, (hw_d.fun_add
    (((hw_d.fun_pow 2).fun_add (hu_d.fun_pow 2)).sqrt (hpos t).1.ne')).sqrt (hpos t).2.ne'⟩
  obtain ⟨x₁', hx₁_d⟩ : ∃ x₁', HasDerivAt x₁ x₁' t :=
    ⟨_, hu_d.div hy₁_d (Real.sqrt_pos.mpr (hpos t).2).ne'⟩
  refine ⟨!₂[x₁', 0, y₁', 0], hasDerivAt_e4 hx₁_d (hasDerivAt_const t 0) hy₁_d
    (hasDerivAt_const t 0), ?_⟩
  have hprod_eq : (fun r ↦ x₁ r * y₁ r) = u :=
    funext fun r ↦ div_mul_cancel₀ (u r) (Real.sqrt_pos.mpr (hpos r).2).ne'
  have hdiff_eq : (fun r ↦ (1 / 2 : ℝ) * (y₁ r ^ 2 - x₁ r ^ 2)) = w := funext fun r ↦ by
    have hy2 : y₁ r ^ 2 = w r + R r := Real.sq_sqrt (hpos r).2.le
    have hx2 : x₁ r ^ 2 = R r - w r := by
      dsimp [x₁]; rw [div_pow, hy2, div_eq_iff (hpos r).2.ne']
      linear_combination (Real.sq_sqrt (hpos r).1.le).symm
    rw [hy2, hx2]; ring
  have hprod_d : x₁' * y₁ t + x₁ t * y₁' = du := (hx₁_d.fun_mul hy₁_d).unique (hprod_eq.symm ▸ hu_d)
  have hdiff_d : -(x₁ t * x₁') + y₁ t * y₁' = dw :=
    ((((hy₁_d.fun_pow 2).fun_sub (hx₁_d.fun_pow 2)).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)).unique (hdiff_eq.symm ▸ hw_d)
  rw [isInCone_gradVec4D_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hlags : (x₁ t ^ 2 + b ^ 2 * 0 ^ 2 + y₁ t ^ 2 + 0 ^ 2) * (x₁' ^ 2 + 0 ^ 2 + y₁' ^ 2 + 0 ^ 2) -
      2 * (-(x₁ t * x₁') - b * 0 * 0 + y₁ t * y₁' + 0 * 0) ^ 2 =
      (x₁' * y₁ t + x₁ t * y₁') ^ 2 - (-(x₁ t * x₁') + y₁ t * y₁') ^ 2 := by ring
  have hdw : 0 < dw := by dsimp [dw]; linarith [Real.sqrt_nonneg 2, sq_pos_of_pos hδ]
  have hduw : du ^ 2 < dw ^ 2 := by dsimp [du, dw]; nlinarith [sq_pos_of_pos hδ, Real.sqrt_nonneg 2]
  exact ⟨by linarith [hlags, show (x₁' * y₁ t + x₁ t * y₁') ^ 2 -
    (-(x₁ t * x₁') + y₁ t * y₁') ^ 2 = du ^ 2 - dw ^ 2 by rw [hprod_d, hdiff_d]],
    by linarith [hdiff_d, hdw]⟩

/-- Logarithmic spiral from `!₂[0, 0, ε^2, 0]` to `!₂[0, 0, ε cos σ, ε sin σ]` (`IplusInc2.png`). -/
def yPlaneSpiralCurve (ε σ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let r := Real.exp ((2 - t) * Real.log ε); !₂[0, 0, r * Real.cos (t * σ), r * Real.sin (t * σ)]
theorem yPlaneSpiralCurve_def (ε σ t : ℝ) : yPlaneSpiralCurve ε σ t =
    let r := Real.exp ((2 - t) * Real.log ε)
    !₂[0, 0, r * Real.cos (t * σ), r * Real.sin (t * σ)] := rfl
theorem yPlaneSpiralCurve_zero {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    yPlaneSpiralCurve ε σ 0 = !₂[0, 0, ε ^ 2, 0] := by
  rw [yPlaneSpiralCurve_def]; dsimp only
  rw [sub_zero, show (2 : ℝ) * Real.log ε = (2 : ℕ) * Real.log ε by norm_num, Real.exp_nat_mul,
    Real.exp_log hε, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
theorem yPlaneSpiralCurve_one {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    yPlaneSpiralCurve ε σ 1 = !₂[0, 0, ε * Real.cos σ, ε * Real.sin σ] := by
  rw [yPlaneSpiralCurve_def]; dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, one_mul,
    Real.exp_log hε]
theorem norm_yPlaneSpiralCurve_le {ε σ t : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (ht : t ∈ Icc 0 1) :
    ‖yPlaneSpiralCurve ε σ t‖ ≤ ε := by
  set r := Real.exp ((2 - t) * Real.log ε); have hr_le : r ≤ ε := by
    rw [← Real.exp_log hε₀]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_nonpos hε₀.le hε₁, ht.2])
  refine le_of_pow_le_pow_left₀ two_ne_zero hε₀.le ?_; rw [norm_sq_e4, yPlaneSpiralCurve_def]
  dsimp only; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [show (r * Real.cos (t * σ)) ^ 2 + (r * Real.sin (t * σ)) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (t * σ), Real.exp_pos ((2 - t) * Real.log ε)]
/-- Piece 2 (`lem:IplusInclusion`, `IplusInc2.png`): `yPlaneSpiralCurve ε σ` is future-timelike. -/
theorem isMorseFutureArcOn_yPlaneSpiralCurve (b : ℝ) {ε σ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < Real.exp (-3 * Real.pi)) (hσ : |σ| ≤ 2 * Real.pi) :
    IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2
      (yPlaneSpiralCurve ε σ) 0 1 := by
  set k := -Real.log ε; have hk_gt : 3 * Real.pi < k := by
    linarith [Real.log_exp (-3 * Real.pi) ▸ Real.log_lt_log hε₀ hε₁]
  have hk_pos : 0 < k := by linarith [Real.pi_pos]
  have hσ_sq : σ ^ 2 < k ^ 2 := sq_abs σ ▸
    pow_lt_pow_left₀ (by linarith [Real.pi_pos]) (abs_nonneg σ) two_ne_zero
  let r : ℝ → ℝ := fun t ↦ Real.exp ((2 - t) * Real.log ε)
  have hr_sm : ContDiff ℝ ∞ r :=
    Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
  change IsMorseFutureArcOn _ _ _
    (fun t ↦ !₂[0, 0, r t * Real.cos (t * σ), r t * Real.sin (t * σ)]) 0 1
  refine isMorseFutureArcOn_of_contDiff zero_lt_one (contDiff_e4 contDiff_const contDiff_const
    (hr_sm.mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)))
    (hr_sm.mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)))) fun t _ ↦ ?_
  set v₂ := k * r t * Real.cos (t * σ) - r t * σ * Real.sin (t * σ)
  set v₃ := k * r t * Real.sin (t * σ) + r t * σ * Real.cos (t * σ)
  have hr_d : HasDerivAt r (k * r t) t := ((((hasDerivAt_const t (2 : ℝ)).sub
    (hasDerivAt_id t)).mul_const (Real.log ε)).exp).congr_deriv (by dsimp [r, k]; ring)
  refine ⟨!₂[0, 0, v₂, v₃], hasDerivAt_e4 (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    ((hr_d.fun_mul (by simpa using ((hasDerivAt_id t).mul_const σ).cos)).congr_deriv
      (by dsimp [v₂]; ring))
    ((hr_d.fun_mul (by simpa using ((hasDerivAt_id t).mul_const σ).sin)).congr_deriv
      (by dsimp [v₃]; ring)), ?_⟩
  rw [isInCone_gradVec4D_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr_pos : 0 < r t := Real.exp_pos _
  rw [show 0 ^ 2 + b ^ 2 * 0 ^ 2 + (r t * Real.cos (t * σ)) ^ 2 +
      (r t * Real.sin (t * σ)) ^ 2 = r t ^ 2 by
      linear_combination r t ^ 2 * Real.cos_sq_add_sin_sq (t * σ),
    show 0 ^ 2 + 0 ^ 2 + v₂ ^ 2 + v₃ ^ 2 = r t ^ 2 * (k ^ 2 + σ ^ 2) by
      dsimp [v₂, v₃]; linear_combination r t ^ 2 * (k ^ 2 + σ ^ 2) * Real.cos_sq_add_sin_sq (t * σ),
    show -(0 * (0 : ℝ)) - b * 0 * 0 + r t * Real.cos (t * σ) * v₂ +
      r t * Real.sin (t * σ) * v₃ = k * r t ^ 2 by
      dsimp [v₂, v₃]; linear_combination k * r t ^ 2 * Real.cos_sq_add_sin_sq (t * σ)]
  exact ⟨by nlinarith [pow_pos hr_pos 4], mul_pos hk_pos (sq_pos_of_pos hr_pos)⟩

private theorem exists_polar_angle {y₁ y₂ : ℝ} (hy : 0 < y₁ ^ 2 + y₂ ^ 2) :
    ∃ σ : ℝ, |σ| ≤ 2 * Real.pi ∧ y₁ = Real.sqrt (y₁ ^ 2 + y₂ ^ 2) * Real.cos σ ∧
      y₂ = Real.sqrt (y₁ ^ 2 + y₂ ^ 2) * Real.sin σ := by
  set r := Real.sqrt (y₁ ^ 2 + y₂ ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr hy
  have hr_sq : r ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt hy.le
  have hy₁_abs : |y₁| ≤ r := le_of_pow_le_pow_left₀ two_ne_zero hr_pos.le
    (by rw [sq_abs, hr_sq]; nlinarith [sq_nonneg y₂])
  have hlo : -1 ≤ y₁ / r := (le_div_iff₀ hr_pos).2 (by linarith [(abs_le.1 hy₁_abs).1])
  have hhi : y₁ / r ≤ 1 := (div_le_iff₀ hr_pos).2 (by linarith [(abs_le.1 hy₁_abs).2])
  set θ := Real.arccos (y₁ / r); have hsin_θ : Real.sin θ = |y₂| / r := by
    rw [Real.sin_arccos, show 1 - (y₁ / r) ^ 2 = (|y₂| / r) ^ 2 by
      rw [div_pow, div_pow, sq_abs]; field_simp [hr_pos.ne']; linarith [hr_sq]]
    exact Real.sqrt_sq (div_nonneg (abs_nonneg y₂) hr_pos.le)
  refine ⟨if 0 ≤ y₂ then θ else -θ, ?_, ?_, ?_⟩
  · split_ifs <;> [rw [abs_of_nonneg (Real.arccos_nonneg _)];
      rw [abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]] <;>
      linarith [Real.arccos_le_pi (y₁ / r), Real.pi_pos]
  · split_ifs <;> simp only [Real.cos_neg, θ, Real.cos_arccos hlo hhi, mul_div_cancel₀ _ hr_pos.ne']
  · split_ifs with h2
    · rw [hsin_θ, abs_of_nonneg h2, mul_div_cancel₀ _ hr_pos.ne']
    · rw [Real.sin_neg, hsin_θ, abs_of_neg (not_le.1 h2)]; field_simp [hr_pos.ne']
private theorem isInCone_iff_norm_sub {v g : E4} (hv : v ≠ 0) :
    isInCone v g ↔ ‖‖v‖ ^ 2 • g - inner ℝ g v • v‖ < inner ℝ g v * ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : ‖‖v‖ ^ 2 • g - inner ℝ g v • v‖ ^ 2 =
      ‖v‖ ^ 2 * (‖g‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ g v ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  refine ⟨fun ⟨hlt, hpos⟩ ↦ lt_of_pow_lt_pow_left₀ 2 (mul_pos hpos hv_pos).le
    (by rw [hsq, mul_pow]; nlinarith [sq_pos_of_pos hv_pos]), fun hlt ↦ ?_⟩
  have hpos : 0 < inner ℝ g v := pos_of_mul_pos_left (lt_of_le_of_lt (norm_nonneg _) hlt) hv_pos.le
  have hpow := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
  rw [hsq, mul_pow] at hpow; exact ⟨by nlinarith [sq_pos_of_pos hv_pos], hpos⟩
private theorem isInCone_comb {v g₁ g₂ : E4} (hv : v ≠ 0) (hg₁ : isInCone v g₁)
    (hg₂ : isInCone v g₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) :
    isInCone v (α • g₁ + β • g₂) := by
  rw [isInCone_iff_norm_sub hv] at hg₁ hg₂ ⊢
  have hlin : ‖v‖ ^ 2 • (α • g₁ + β • g₂) - inner ℝ (α • g₁ + β • g₂) v • v =
      α • (‖v‖ ^ 2 • g₁ - inner ℝ g₁ v • v) + β • (‖v‖ ^ 2 • g₂ - inner ℝ g₂ v • v) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlin, show inner ℝ (α • g₁ + β • g₂) v * ‖v‖ =
      α * (inner ℝ g₁ v * ‖v‖) + β * (inner ℝ g₂ v * ‖v‖) by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [zero_mul, zero_add] at hαβ ⊢; exact mul_lt_mul_of_pos_left hg₂ hαβ
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hg₁ hα_pos)
      (mul_le_mul_of_nonneg_left hg₂.le hβ)
private theorem liftScaleFourCurve_eq {γ₁ γ₂ : ℝ → E4} {t₁ t₂ : ℝ} (h₁ : ‖γ₁ t₁‖ ≤ 4)
    (h₂ : ‖γ₂ t₂‖ ≤ 4) (heq : γ₁ t₁ = γ₂ t₂) :
    liftScaleFourCurve γ₁ t₁ = liftScaleFourCurve γ₂ t₂ := flatClosedBallVal_injective 3 <| by
  rw [liftScaleFourCurve_val_of_norm_le h₁, liftScaleFourCurve_val_of_norm_le h₂, heq]
private theorem mem_morseFuture_qPoint_both {b : ℝ} {z₀ : E4} (hz₀ : z₀ ∈ omegaHatPlusSet b)
    (hxy : z₀ 0 ^ 2 + z₀ 1 ^ 2 < z₀ 2 ^ 2 + z₀ 3 ^ 2) :
    z₀ ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D b) 2 qPoint4D ∧
      ∀ x₀ : FlatClosedBall 3, (4 : ℝ) • flatClosedBallVal 3 x₀ = z₀ →
        x₀ ∈ morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall := by
  obtain ⟨hy₀, htim₀⟩ := (mem_omegaHatPlusSet_iff_timelike b z₀).1 hz₀
  rw [isMorseFutureTimelikeVector_iff_isInCone, ContinuousLinearEquiv.apply_symm_apply] at htim₀
  obtain ⟨σ, hσ, hy₁_eq, hy₂_eq⟩ := exists_polar_angle hy₀
  set r₀ := Real.sqrt (z₀ 2 ^ 2 + z₀ 3 ^ 2)
  have hρ_lt : Real.sqrt (z₀ 0 ^ 2 + z₀ 1 ^ 2) < r₀ := Real.sqrt_lt_sqrt (by positivity) hxy
  let e_r : E4 := !₂[0, 0, Real.cos σ, Real.sin σ]; let vf : ℝ → E4 := fun ε ↦ z₀ - ε • e_r
  have hv_cont : Continuous vf := continuous_const.sub (continuous_id.smul continuous_const)
  have hg₀_0 : 0 < 2 * inner ℝ (gradVec4D b z₀) (vf 0) ^ 2 - ‖gradVec4D b z₀‖ ^ 2 * ‖vf 0‖ ^ 2 ∧
      0 < inner ℝ (gradVec4D b z₀) (vf 0) := by
    rw [show vf 0 = z₀ by simp [vf]]; exact ⟨sub_pos.mpr htim₀.1, htim₀.2⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 <|
    ((((continuous_const.mul ((continuous_const.inner hv_cont).pow 2)).sub
      (continuous_const.mul (hv_cont.norm.pow 2))).tendsto 0).eventually
        (Ioi_mem_nhds hg₀_0.1)).and
      (((continuous_const.inner hv_cont).tendsto 0).eventually (Ioi_mem_nhds hg₀_0.2))
  obtain ⟨ε, hε_pos, hε_exp, hε_r₀, hε_δ₁⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < Real.exp (-3 * Real.pi) ∧
      ε < r₀ - Real.sqrt (z₀ 0 ^ 2 + z₀ 1 ^ 2) ∧ ε < δ₁ :=
    ⟨min (Real.exp (-3 * Real.pi) / 2)
      (min ((r₀ - Real.sqrt (z₀ 0 ^ 2 + z₀ 1 ^ 2)) / 2) (δ₁ / 2)),
      lt_min (half_pos (Real.exp_pos _)) (lt_min (half_pos (sub_pos.mpr hρ_lt)) (half_pos hδ₁_pos)),
      (min_le_left _ _).trans_lt (half_lt_self (Real.exp_pos _)),
      (min_le_right _ _).trans (min_le_left _ _) |>.trans_lt (half_lt_self (sub_pos.mpr hρ_lt)),
      (min_le_right _ _).trans (min_le_right _ _) |>.trans_lt (half_lt_self hδ₁_pos)⟩
  have hε_lt : ε < 1 := hε_exp.trans (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  obtain ⟨hg₀_tim, hg₀_pos⟩ :=
    hδ₁ (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_δ₁)
  dsimp [vf] at hg₀_tim hg₀_pos
  have hr_sub : 0 < r₀ - ε := by linarith [Real.sqrt_nonneg (z₀ 0 ^ 2 + z₀ 1 ^ 2)]
  have hxy_sub : z₀ 0 ^ 2 + z₀ 1 ^ 2 < (r₀ - ε) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ z₀ 0 ^ 2 + z₀ 1 ^ 2)]
    exact pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero
  let w_ε : E4 := !₂[0, 0, ε * Real.cos σ, ε * Real.sin σ]; let v : E4 := z₀ - ε • e_r
  have hw_eq : w_ε = ε • e_r := by ext i; fin_cases i <;> simp [w_ε, e_r]
  have hv_norm_sq : ‖v‖ ^ 2 = z₀ 0 ^ 2 + z₀ 1 ^ 2 + (r₀ - ε) ^ 2 := by
    rw [norm_sq_e4]; simp only [v, e_r, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero, hy₁_eq,
      hy₂_eq]; linear_combination (r₀ - ε) ^ 2 * Real.cos_sq_add_sin_sq σ
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hv_norm_sq; nlinarith [sq_pos_of_pos hr_sub]
  have her_norm_sq : ‖e_r‖ ^ 2 = 1 := by
    rw [norm_sq_e4]; simp only [e_r, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linear_combination Real.cos_sq_add_sin_sq σ
  have her_cone : isInCone v e_r := by
    have her_in : inner ℝ e_r v = r₀ - ε := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [v, e_r, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hy₁_eq, hy₂_eq]
      linear_combination (r₀ - ε) * Real.cos_sq_add_sin_sq σ
    exact ⟨by rw [her_norm_sq, hv_norm_sq, her_in]; linarith, her_in ▸ hr_sub⟩
  let γ₃ : ℝ → E4 := fun t ↦ (1 - t) • w_ε + t • z₀
  have harc₃ : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D b) 2 γ₃ 0 1 := by
    refine isMorseFutureArcOn_of_contDiff zero_lt_one
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)) fun t ht ↦ ⟨v, ?_, ?_⟩
    · refine (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const w_ε).fun_add
        ((hasDerivAt_id t).smul_const z₀))).congr_deriv ?_
      rw [hw_eq]; ext i; simp only [v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · have hgrad : gradVec4D b (γ₃ t) = ((1 - t) * ε) • e_r + t • gradVec4D b z₀ := by
        dsimp [γ₃]; rw [hw_eq]; ext i; fin_cases i <;>
          simp [gradVec4D, e_r, mul_assoc, mul_left_comm]
      rw [hgrad]; exact isInCone_comb hv_ne her_cone ⟨sub_pos.mp hg₀_tim, hg₀_pos⟩
        (mul_nonneg (sub_nonneg.mpr ht.2) hε_pos.le) ht.1
        (by rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.2])
  have harc₁ := isMorseFutureArcOn_qToYAxisCurve b (sq_pos_of_pos hε_pos)
  have harc₂ := isMorseFutureArcOn_yPlaneSpiralCurve b hε_pos hε_exp hσ
  have hγ₃0 : γ₃ 0 = w_ε := by simp [γ₃]
  have hγ₃1 : γ₃ 1 = z₀ := by simp [γ₃]
  refine ⟨?_, fun x₀ hx₀ ↦ ?_⟩
  · have h1 := morseFuture_of_isMorseFutureArcOn harc₁
    rw [qToYAxisCurve_zero (ε ^ 2), qToYAxisCurve_one (sq_pos_of_pos hε_pos)] at h1
    have h2 := morseFuture_of_isMorseFutureArcOn harc₂
    rw [yPlaneSpiralCurve_zero hε_pos, yPlaneSpiralCurve_one hε_pos] at h2
    have h3 := morseFuture_of_isMorseFutureArcOn harc₃; rw [hγ₃0, hγ₃1] at h3
    exact mem_morseFuture_trans (mem_morseFuture_trans h1 h2) h3
  · have hz₀_norm : ‖z₀‖ ≤ 4 := by
      rw [← hx₀, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_flatClosedBallVal_le 3 x₀]
    have her1 : ‖e_r‖ = 1 :=
      (sq_eq_one_iff.1 her_norm_sq).resolve_right (by linarith [norm_nonneg e_r])
    have hn₁ : ∀ t ∈ Icc (0 : ℝ) 1, ‖qToYAxisCurve (ε ^ 2) t‖ ≤ 4 := fun t ht ↦
      (norm_qToYAxisCurve_le_three (sq_pos_of_pos hε_pos) (by nlinarith) ht).trans (by norm_num)
    have hn₂ : ∀ t ∈ Icc (0 : ℝ) 1, ‖yPlaneSpiralCurve ε σ t‖ ≤ 4 := fun t ht ↦
      (norm_yPlaneSpiralCurve_le hε_pos hε_lt.le ht).trans (by linarith)
    have hn₃ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₃ t‖ ≤ 4 := fun t ht ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [hw_eq, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg hε_pos.le, Real.norm_of_nonneg ht.1, her1, mul_one]
      nlinarith [ht.1, ht.2]
    have hm₁ := morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_liftScaleFourCurve harc₁ hn₁)
    have hm₂ := morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_liftScaleFourCurve harc₂ hn₂)
    have hm₃ := morseFuture_of_isMorseFutureArcOn (isMorseFutureArcOn_liftScaleFourCurve harc₃ hn₃)
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [show liftScaleFourCurve (qToYAxisCurve (ε ^ 2)) 0 = qPointBall from
      flatClosedBallVal_injective 3 (by rw [liftScaleFourCurve_val_of_norm_le (hn₁ 0 h01),
        qToYAxisCurve_zero, qPointBall_val]),
      liftScaleFourCurve_eq (hn₁ 1 h11) (hn₂ 0 h01)
        ((qToYAxisCurve_one (sq_pos_of_pos hε_pos)).trans (yPlaneSpiralCurve_zero hε_pos σ).symm)]
      at hm₁
    rw [liftScaleFourCurve_eq (hn₂ 1 h11) (hn₃ 0 h01)
      ((yPlaneSpiralCurve_one hε_pos σ).trans hγ₃0.symm)] at hm₂
    rw [show liftScaleFourCurve γ₃ 1 = x₀ from flatClosedBallVal_injective 3 (by
      rw [liftScaleFourCurve_val_of_norm_le (hn₃ 1 h11), hγ₃1, ← hx₀, smul_smul,
        show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul])] at hm₃
    exact mem_morseFuture_trans (mem_morseFuture_trans hm₁ hm₂) hm₃

/-- Any `z₀ ∈ omegaHatPlusSet b` with `z₀ 0^2 + z₀ 1^2 < z₀ 2^2 + z₀ 3^2` lies in `I⁺(qPoint4D)`. -/
theorem mem_morseFuture_qPoint4D_of_omegaHatPlusSet {b : ℝ} {z₀ : EuclideanSpace ℝ (Fin 4)}
    (hz₀ : z₀ ∈ omegaHatPlusSet b) (hxy : z₀ 0 ^ 2 + z₀ 1 ^ 2 < z₀ 2 ^ 2 + z₀ 3 ^ 2) :
    z₀ ∈ morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 qPoint4D :=
  (mem_morseFuture_qPoint_both hz₀ hxy).1
/-- Exhaustion of `Ω̂⁺(b)` from `qPoint4D` for `1 ≤ b` (`lem:IplusInclusion`, ll. 710, 736). -/
theorem omegaHatPlusSet_subset_morseFuture_qPoint4D {b : ℝ} (hb : 1 ≤ b) :
    omegaHatPlusSet b ⊆
      morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 qPoint4D := fun z₀ hz₀ ↦
  mem_morseFuture_qPoint4D_of_omegaHatPlusSet hz₀
    (by nlinarith [((mem_omegaHatPlusSet_iff b z₀).1 hz₀).2.2, sq_nonneg (z₀ 1)])

/-- Every Morse future arc from `pPoint4D` enters `omegaHatPlusSet b` (`lem:IplusInclusion`). -/
theorem exists_mem_omegaHatPlusSet_of_isMorseFutureArcOn_pPoint4D {b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {s₀ s₁ : ℝ}
    (hγ : IsMorseFutureArcOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 γ s₀ s₁)
    (h0 : γ s₀ = pPoint4D) : ∃ t₁ ∈ Ioo s₀ s₁, γ t₁ ∈ omegaHatPlusSet b ∧
      (γ t₁) 0 ^ 2 + (γ t₁) 1 ^ 2 < (γ t₁) 2 ^ 2 + (γ t₁) 3 ^ 2 ∧ ‖γ t₁‖ < 4 := by
  rcases (isMorseFutureArcOn_iff _ _ _ _ _).1 hγ with ⟨hs, _, _, _, ha, _⟩
  obtain ⟨hca, hva⟩ := ha (h0 ▸ mvfderiv_morseFun4D_pPoint4D_ne_zero b)
  set v₀ : E4 := derivWithin γ (Ici s₀) s₀; have hdγ : HasDerivWithinAt γ v₀ (Ici s₀) s₀ :=
    (hca.mdifferentiableWithinAt (by simp)).differentiableWithinAt.hasDerivWithinAt
  rw [isMorseFutureTimelikeVector_iff_isInCone, NormedSpace.fromTangentSpace_apply,
    curveVelocityWithin_eq_derivWithin, isInCone_gradVec4D_iff, h0, pPoint4D_def] at hva
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hva
  set a := Real.sqrt 2 - 1; have hs1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hsum_pos : 0 < (a * v₀ 0 + v₀ 2) + (v₀ 0 - a * v₀ 2) := by
    have ha1 : 0 < a ^ 2 + 1 := by positivity
    have h1 : (a ^ 2 + 1) * (v₀ 0 ^ 2 + v₀ 2 ^ 2) < 2 * (a * v₀ 0 + v₀ 2) ^ 2 := by
      dsimp [a] at hva ⊢
      nlinarith [hva.1, mul_nonneg ha1.le (sq_nonneg (v₀ 1)), mul_nonneg ha1.le (sq_nonneg (v₀ 3))]
    nlinarith [show (a ^ 2 + 1) * (v₀ 0 ^ 2 + v₀ 2 ^ 2) =
      (a * v₀ 0 + v₀ 2) ^ 2 + (v₀ 0 - a * v₀ 2) ^ 2 by ring,
      show 0 < a * v₀ 0 + v₀ 2 by dsimp [a]; linarith [hva.2]]
  let Φ : ℝ → ℝ := fun t ↦ 2 * (-(γ t) 0 ^ 2 - b * (γ t) 1 ^ 2 + (γ t) 2 ^ 2 + (γ t) 3 ^ 2) ^ 2 -
    ((γ t) 0 ^ 2 + b ^ 2 * (γ t) 1 ^ 2 + (γ t) 2 ^ 2 + (γ t) 3 ^ 2) *
      ((γ t) 0 ^ 2 + (γ t) 1 ^ 2 + (γ t) 2 ^ 2 + (γ t) 3 ^ 2)
  have hp1 : -(-(Real.sqrt 2 - 1)) ^ 2 - b * 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = 2 * a := by
    dsimp [a]; linear_combination -hsq
  have hΦ0 : Φ s₀ = 0 := by
    dsimp [Φ]; rw [h0, pPoint4D_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp1, show (-(Real.sqrt 2 - 1)) ^ 2 + b ^ 2 * 0 ^ 2 + 1 ^ 2 + 0 ^ 2 = 4 - 2 * Real.sqrt 2 by
      linear_combination hsq, show (-(Real.sqrt 2 - 1)) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2 =
      4 - 2 * Real.sqrt 2 by linear_combination hsq]; dsimp [a]; linear_combination 4 * hsq
  have hc (i : Fin 4) : HasDerivWithinAt (fun t ↦ γ t i) (v₀ i) (Ici s₀) s₀ :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt s₀ hdγ
  have hf1 := (((((hc 0).fun_pow 2).fun_neg).fun_sub
    (((hc 1).fun_pow 2).const_mul b)).fun_add ((hc 2).fun_pow 2)).fun_add ((hc 3).fun_pow 2)
  have hf2 := (((((hc 0).fun_pow 2).fun_add (((hc 1).fun_pow 2).const_mul
    (b ^ 2))).fun_add ((hc 2).fun_pow 2)).fun_add ((hc 3).fun_pow 2))
  have hf3 := (((((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).fun_add
    ((hc 2).fun_pow 2)).fun_add ((hc 3).fun_pow 2))
  set Φ' := 8 * a * ((a * v₀ 0 + v₀ 2) + (v₀ 0 - a * v₀ 2))
  have hΦ_d : HasDerivWithinAt Φ Φ' (Ici s₀) s₀ := by
    refine (((hf1.fun_pow 2).const_mul 2).fun_sub (hf2.fun_mul hf3)).congr_deriv ?_
    rw [h0, pPoint4D_def]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; dsimp [Φ', a]
    linear_combination (-4 * Real.sqrt 2 * v₀ 0 + 4 * v₀ 0 - 4 * v₀ 2) * hsq
  have hsl : Tendsto (slope Φ s₀) (𝓝[Ioi s₀] s₀) (𝓝 Φ') :=
    (show Ici s₀ \ {s₀} = Ioi s₀ by ext t; simp [lt_iff_le_and_ne]) ▸
      hasDerivWithinAt_iff_tendsto_slope.1 hΦ_d
  have _ : (𝓝[Ioi s₀] s₀).NeBot := nhdsGT_neBot s₀
  have hIoo_ev : ∀ᶠ t in 𝓝[Ioi s₀] s₀, t ∈ Ioo s₀ s₁ := Ioo_mem_nhdsGT hs
  obtain ⟨t₁, ht₁_oo, hst, hdf₁, hxy₁, hn₁⟩ := (hIoo_ev.and <|
    (hsl.eventually (Ioi_mem_nhds (a := (0 : ℝ))
      (mul_pos (mul_pos (by norm_num) ha_pos) hsum_pos))).and <|
    ((hf1.continuousWithinAt.mono Ioi_subset_Ici_self).eventually <| Ioi_mem_nhds (a := (0 : ℝ)) <|
      by dsimp only; rw [h0, pPoint4D_def]; simp only [Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; rw [hp1]; positivity).and <|
    ((((((hc 2).fun_pow 2).fun_add ((hc 3).fun_pow 2)).fun_sub
      (((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2))).continuousWithinAt.mono
        Ioi_subset_Ici_self).eventually <| Ioi_mem_nhds (a := (0 : ℝ)) <|
      by dsimp only; rw [h0, pPoint4D_def]; simp only [Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; nlinarith).and <|
    (hdγ.continuousWithinAt.mono Ioi_subset_Ici_self).norm.eventually
      (Iio_mem_nhds (h0.symm ▸ norm_pPoint4D_lt_four))).exists
  rw [slope_def_field, hΦ0, sub_zero] at hst
  have hΦ₁ : 0 < Φ t₁ := (div_pos_iff_of_pos_right (sub_pos.mpr ht₁_oo.1)).1 hst
  exact ⟨t₁, ht₁_oo, (mem_omegaHatPlusSet_iff b (γ t₁)).2
    ⟨by nlinarith [sq_nonneg ((γ t₁) 0), sq_nonneg ((γ t₁) 1)],
      by dsimp [Φ] at hΦ₁; linarith, hdf₁⟩, by linarith, hn₁⟩
/-- `lem:IplusInclusion` on `ℝ⁴`: `I⁺(p) ⊆ I⁺(q)` unconditionally for all `b : ℝ`. -/
theorem iplus_inclusion_all_b (b : ℝ) :
    morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 pPoint4D ⊆
      morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D b) 2 qPoint4D := by
  intro z hz; rw [mem_morseFuture_iff] at hz; induction hz with
  | single h1 =>
    rcases h1 with ⟨γ, s₀, s₁, harc, h0, rfl⟩; obtain ⟨t₁, ht₁, hω₁, hxy₁, _⟩ :=
      exists_mem_omegaHatPlusSet_of_isMorseFutureArcOn_pPoint4D harc h0
    exact mem_morseFuture_trans (mem_morseFuture_qPoint4D_of_omegaHatPlusSet hω₁ hxy₁)
      (morseFuture_of_isMorseFutureArcOn (harc.mono ht₁.1.le ht₁.2 le_rfl))
  | tail _ h2 ih =>
    rcases h2 with ⟨γ, s₀, s₁, harc, rfl, rfl⟩
    exact mem_morseFuture_trans ih (morseFuture_of_isMorseFutureArcOn harc)
/-- `lem:IplusInclusion` on `FlatClosedBall 3`: `I⁺(p) ⊆ I⁺(q)` unconditionally for all `b : ℝ`. -/
theorem iplus_inclusion_flatClosedBall (b : ℝ) :
    morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 pPointBall ⊆
      morseFuture (𝓡∂ 4) (morseFun4DBall b) 2 qPointBall := by
  intro x hx; rw [mem_morseFuture_iff] at hx; induction hx with
  | single h1 =>
    rcases h1 with ⟨γ, s₀, s₁, harc, h0, rfl⟩
    have h04 : (4 : ℝ) • flatClosedBallVal 3 (γ s₀) = pPoint4D := by
      rw [h0, pPointBall_val, smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul]
    obtain ⟨t₁, ht₁, hω₁, hxy₁, _⟩ := exists_mem_omegaHatPlusSet_of_isMorseFutureArcOn_pPoint4D
      (isMorseFutureArcOn_map_scale_four harc) h04
    exact mem_morseFuture_trans ((mem_morseFuture_qPoint_both hω₁ hxy₁).2 (γ t₁) rfl)
      (morseFuture_of_isMorseFutureArcOn (harc.mono ht₁.1.le ht₁.2 le_rfl))
  | tail _ h2 ih =>
    rcases h2 with ⟨γ, s₀, s₁, harc, rfl, rfl⟩
    exact mem_morseFuture_trans ih (morseFuture_of_isMorseFutureArcOn harc)
/-- Counterexample at `b = 8` to `I⁺(p) ⊆ Ω⁺` (`main.tex`, l. 710): the straight segment
`t ↦ pPoint4D + t • !₂[-1/5, 3/20, 11/10, 0]` on `[0, 1]` exits `omegaHatPlusSet 8`. -/
theorem erratum_morseFuture_not_subset_omegaHatPlusSet :
    ¬ (morseFuture 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (morseFun4D 8) 2 pPoint4D ⊆
      omegaHatPlusSet 8) := by
  intro hsub
  let v : E4 := !₂[-1 / 5, 3 / 20, 11 / 10, 0]
  let γ : ℝ → E4 := fun t ↦ pPoint4D + t • v
  have hs_lo : (1414 : ℝ) / 1000 < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs_hi : Real.sqrt 2 < (1415 : ℝ) / 1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have harc : IsMorseFutureArcOn 𝓘(ℝ, E4) (morseFun4D 8) 2 γ 0 1 := by
    refine isMorseFutureArcOn_of_contDiff zero_lt_one
      (contDiff_const.add (contDiff_id.smul contDiff_const)) fun t ht ↦ ⟨v,
        (((hasDerivAt_const t pPoint4D).fun_add ((hasDerivAt_id t).smul_const v))).congr_deriv
          (by simp), ?_⟩
    rw [isInCone_gradVec4D_iff]; simp only [γ, v, pPoint4D_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, zero_add]
    set p₀ := -(Real.sqrt 2 - 1)
    let Q : ℝ → ℝ := fun r ↦ 2 * (-((p₀ + r * (-1 / 5)) * (-1 / 5)) -
        8 * (r * (3 / 20)) * (3 / 20) + (1 + r * (11 / 10)) * (11 / 10)) ^ 2 -
      ((p₀ + r * (-1 / 5)) ^ 2 + 8 ^ 2 * (r * (3 / 20)) ^ 2 + (1 + r * (11 / 10)) ^ 2 + 0 ^ 2) *
        ((-1 / 5 : ℝ) ^ 2 + (3 / 20) ^ 2 + (11 / 10) ^ 2 + 0 ^ 2)
    have hQ_eq : Q t = (1 - t) * Q 0 + t * Q 1 + (58513 / 40000 : ℝ) * t * (1 - t) := by
      dsimp [Q, p₀]; ring
    have hQ0 : 0 < Q 0 := by
      have h0eq : Q 0 = (301 / 200 : ℝ) * Real.sqrt 2 - 31 / 20 := by
        dsimp [Q, p₀]; linear_combination (-477 / 400 : ℝ) * hsq
      linarith
    have hQ1 : 0 < Q 1 := by
      have h1eq : Q 1 = (51 / 250 : ℝ) * Real.sqrt 2 - 6213 / 40000 := by
        dsimp [Q, p₀]; linear_combination (-477 / 400 : ℝ) * hsq
      linarith
    have hQt_pos : 0 < Q t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa only [sub_zero, one_mul, zero_mul, add_zero] using hQ0
      · linarith [hQ_eq, mul_nonneg (sub_nonneg.mpr ht.2) hQ0.le, mul_pos ht0 hQ1,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 58513 / 40000) ht.1)
            (sub_nonneg.mpr ht.2)]
    exact ⟨by dsimp [Q] at hQt_pos; linarith, by dsimp [p₀]; linarith [ht.1, ht.2, hs_lo]⟩
  have hmem : γ 1 ∈ morseFuture 𝓘(ℝ, E4) (morseFun4D 8) 2 pPoint4D := by
    simpa only [γ, zero_smul, add_zero] using morseFuture_of_isMorseFutureArcOn harc
  have hω := (mem_omegaHatPlusSet_iff 8 (γ 1)).1 (hsub hmem)
  simp only [γ, v, pPoint4D_def, one_smul, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hω
  set x₁ : ℝ := -(Real.sqrt 2 - 1) + -1 / 5
  have heq : 2 * (-x₁ ^ 2 - 8 * (0 + 3 / 20) ^ 2 + (1 + 11 / 10) ^ 2 + (0 + 0) ^ 2) ^ 2 -
      (x₁ ^ 2 + 8 ^ 2 * (0 + 3 / 20) ^ 2 + (1 + 11 / 10) ^ 2 + (0 + 0) ^ 2) *
      (x₁ ^ 2 + (0 + 3 / 20) ^ 2 + (1 + 11 / 10) ^ 2 + (0 + 0) ^ 2) =
      (8769 / 250 : ℝ) * Real.sqrt 2 - 1994773 / 40000 := by
    dsimp [x₁]; linear_combination (Real.sqrt 2 ^ 2 - 16 / 5 * Real.sqrt 2 - 1709 / 80) * hsq
  linarith [hω.2.1, heq, hs_hi]

end Papers.arxiv_2402_16571
end
