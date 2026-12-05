module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Mielnik, Jesús Fuentes, "Conceptual
   Problems in Quantum Squeezing", arXiv:2406.06529 (v1), https://arxiv.org/abs/2406.06529v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06529.PaulTrapSqueezing

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Certified Propagator Bounds for the Paul-Trap Parameter Approximation in `arXiv:2406.06529v1`

This module proves certified ODE interval bounds for the Paul-trap monodromy matrix
`paulPropagator (4π / 13) (11π / 41)` corresponding to the rational parameter pair reported for
`u_s` in `manuscript.tex` (`arXiv:2406.06529v1`, line 158,
accompanying `\eqref{eq:9}`), verified under standard Lean axioms.

Using symmetry decomposition of `[π / 2, 5π / 2]` into four subintervals of length `π / 4` together
with degree-10 Taylor polynomial approximations and an energy-Grönwall ODE error bound, we certify
that `U = paulPropagator (4π / 13) (11π / 41)` satisfies `U 0 0 < -1 / 4`, `U 0 1 < -9 / 5`,
`19 / 20 < U 1 0`, and `79 / 20 < U 1 1`. Consequently `(4π / 13, 11π / 41)` lies off both
off-diagonal vanishing curves (`paulUpperOffDiagZeroSet` and `paulLowerOffDiagZeroSet`) and does
not generate the diagonal squeezing matrix `diag(0.227, 4.394)`.

## Main declarations

* `Papers.arxiv_2406_06529.erratum3b_paul_eq9_parameter_discrepancy`: certified entrywise
  enclosure of `paulPropagator (4π / 13) (11π / 41)` and non-membership in
  `paulUpperOffDiagZeroSet`, `paulLowerOffDiagZeroSet`, and `paulPureSqueezingSet`.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06529v1`), Section 4
  (`\label{sec:mathieu}`, `\eqref{eq:9}` and unnumbered parameter display at line 158).

## Formalization Notes

* Formalizes the certified numerical parameter discrepancy documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_06529

noncomputable section

open Filter Matrix Set TauCeti
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### 1. Quarter-Period Symmetry Decomposition of the Paul-Trap Propagator -/

section PaulTrapCert

private def swapDiag (Y : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Y 1 1 else Y 0 1)
    else (if j = 0 then Y 1 0 else Y 0 0)

private def signMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)

private theorem hasDerivAt_matrix_entry_cert {R : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {R' : Matrix (Fin 2) (Fin 2) ℝ} {s₀ : ℝ} (hR : HasDerivAt R R' s₀) (i j : Fin 2) :
    HasDerivAt (fun s ↦ R s i j) (R' i j) s₀ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm A i j
  exact L.hasFDerivAt.comp_hasDerivAt s₀ hR

private theorem linearPropagator_shift {β : ℝ → ℝ} (hβ : Continuous β) (a t s : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix β) (a + t) (a + s) =
      linearPropagator (Matrix.hillCompanionMatrix (fun r ↦ β (a + r))) t s := by
  have hA : Continuous (Matrix.hillCompanionMatrix β) := Matrix.continuous_hillCompanionMatrix hβ
  have hA' : Continuous (Matrix.hillCompanionMatrix (fun r ↦ β (a + r))) :=
    Matrix.continuous_hillCompanionMatrix (hβ.comp (continuous_const.add continuous_id))
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun r ↦ linearPropagator (Matrix.hillCompanionMatrix β) (a + r) (a + s)
  have hFd : ∀ r, HasDerivAt F
      (Matrix.hillCompanionMatrix (fun u ↦ β (a + u)) r * F r) r := fun r ↦ by
    have hadd : HasDerivAt (fun u : ℝ ↦ a + u) 1 r := (hasDerivAt_id r).const_add a
    have hc := HasDerivAt.scomp (𝕜 := ℝ) r (hasDerivAt_linearPropagator_left hA (a + r) (a + s))
      hadd
    have hmat : Matrix.hillCompanionMatrix β (a + r) =
        Matrix.hillCompanionMatrix (fun u ↦ β (a + u)) r := by
      ext i j; simp [Matrix.hillCompanionMatrix_apply]
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [one_smul, hmat]
  have hG := eq_dysonSeriesLeft_mul hA' hFd
  have h1 := hG t
  have h2 := hG s
  rw [show F s = 1 from linearPropagator_self hA (a + s)] at h2
  have hF0 : F 0 = dysonSeries (-Matrix.hillCompanionMatrix (fun r ↦ β (a + r))) s := by
    have hstep := congrArg
      (fun X ↦ dysonSeries (-Matrix.hillCompanionMatrix (fun r ↦ β (a + r))) s * X) h2
    rw [mul_one, ← Matrix.mul_assoc, dysonSeries_neg_mul_dysonSeriesLeft hA' s, one_mul] at hstep
    exact hstep.symm
  change F t = _
  rw [h1, hF0, linearPropagator_def]

private theorem linearPropagator_hill_rev {β : ℝ → ℝ} (hβ : Continuous β) (t₁ r : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix β) t₁ (t₁ - r) =
      swapDiag (dysonSeriesLeft (Matrix.hillCompanionMatrix (fun u ↦ β (t₁ - u))) r) := by
  have hA : Continuous (Matrix.hillCompanionMatrix β) := Matrix.continuous_hillCompanionMatrix hβ
  have hAr : Continuous (Matrix.hillCompanionMatrix (fun u ↦ β (t₁ - u))) :=
    Matrix.continuous_hillCompanionMatrix (hβ.comp (continuous_const.sub continuous_id))
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ signMat * linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - u) t₁ * signMat
  have hSsq : signMat * signMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [signMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hSconj (x : ℝ) : -signMat * Matrix.hillCompanionMatrix β x * signMat =
      Matrix.hillCompanionMatrix β x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [signMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply]
  have hFd : ∀ u, HasDerivAt F
      (Matrix.hillCompanionMatrix (fun v ↦ β (t₁ - v)) u * F u) u := fun u ↦ by
    have hsub : HasDerivAt (fun v : ℝ ↦ t₁ - v) (-1) u :=
      (((hasDerivAt_const u t₁).sub (hasDerivAt_id u)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) u
      (hasDerivAt_linearPropagator_left hA (t₁ - u) t₁) hsub
    have hm2 := ((hasDerivAt_const u signMat).mul hcomp).mul (hasDerivAt_const u signMat)
    refine hm2.congr_deriv ?_
    simp only [F, zero_mul, zero_add, mul_zero, add_zero, neg_smul, one_smul, mul_neg, neg_mul]
    have hmat : Matrix.hillCompanionMatrix β (t₁ - u) =
        Matrix.hillCompanionMatrix (fun v ↦ β (t₁ - v)) u := by
      ext i j; simp [Matrix.hillCompanionMatrix_apply]
    calc -(signMat * (Matrix.hillCompanionMatrix β (t₁ - u) *
            linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - u) t₁) * signMat)
        = (-signMat * Matrix.hillCompanionMatrix β (t₁ - u) * signMat) *
            (signMat * linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - u) t₁ * signMat) := by
          simp only [Matrix.mul_assoc, neg_mul]
          rw [← Matrix.mul_assoc signMat signMat, hSsq, one_mul]
      _ = Matrix.hillCompanionMatrix (fun v ↦ β (t₁ - v)) u *
            (signMat * linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - u) t₁ * signMat) := by
          rw [hSconj, hmat]
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [sub_zero, linearPropagator_self hA t₁, Matrix.mul_one, hSsq]
  have hFeq : F r = dysonSeriesLeft (Matrix.hillCompanionMatrix (fun u ↦ β (t₁ - u))) r := by
    have h := eq_dysonSeriesLeft_mul hAr hFd r
    rw [hF0, mul_one] at h; exact h
  set Y := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun u ↦ β (t₁ - u))) r
  have hdetY : Y.det = 1 :=
    TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hAr (by simp)
  have hback : linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - r) t₁ =
      signMat * Y * signMat := by
    calc linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - r) t₁
        = (signMat * signMat) * linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - r) t₁ *
            (signMat * signMat) := by rw [hSsq, one_mul, mul_one]
      _ = signMat * F r * signMat := by simp only [F, Matrix.mul_assoc]
      _ = signMat * Y * signMat := by rw [hFeq]
  have hcomm : (signMat * Y * signMat) * swapDiag Y = 1 := by
    have hdet' : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetY
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapDiag, signMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hswap := linearPropagator_mul_swap hA t₁ (t₁ - r)
  calc linearPropagator (Matrix.hillCompanionMatrix β) t₁ (t₁ - r)
      = linearPropagator (Matrix.hillCompanionMatrix β) t₁ (t₁ - r) *
          ((signMat * Y * signMat) * swapDiag Y) := by rw [hcomm, mul_one]
    _ = (linearPropagator (Matrix.hillCompanionMatrix β) t₁ (t₁ - r) *
          linearPropagator (Matrix.hillCompanionMatrix β) (t₁ - r) t₁) * swapDiag Y := by
            rw [← hback, Matrix.mul_assoc]
    _ = swapDiag Y := by rw [hswap, one_mul]

private theorem paul_propagator_decomposition (b0 b1 : ℝ) :
    let YBc := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 + 2 * b1 * Real.cos r))
      (Real.pi / 4)
    let YBs := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 + 2 * b1 * Real.sin r))
      (Real.pi / 4)
    let YAc := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 - 2 * b1 * Real.cos r))
      (Real.pi / 4)
    let YAs := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 - 2 * b1 * Real.sin r))
      (Real.pi / 4)
    let B := swapDiag YBs * YBc
    let A := swapDiag YAs * YAc
    paulPropagator b0 b1 = (B * swapDiag B) * (A * swapDiag A) := by
  intro YBc YBs YAc YAs B A
  rw [paulPropagator_def]
  let β := paulPotential b0 b1
  have hβ : Continuous β := continuous_paulPotential b0 b1
  have hA_cont : Continuous (Matrix.hillCompanionMatrix β) :=
    Matrix.continuous_hillCompanionMatrix hβ
  have hsplit1 : linearPropagator (Matrix.hillCompanionMatrix β) (5 * Real.pi / 2) (Real.pi / 2) =
      linearPropagator (Matrix.hillCompanionMatrix β) (5 * Real.pi / 2) (3 * Real.pi / 2) *
      linearPropagator (Matrix.hillCompanionMatrix β) (3 * Real.pi / 2) (Real.pi / 2) :=
    (linearPropagator_mul_linearPropagator hA_cont _ _ _).symm
  have hU2_shift : linearPropagator (Matrix.hillCompanionMatrix β) (5 * Real.pi / 2)
      (3 * Real.pi / 2) =
      linearPropagator (Matrix.hillCompanionMatrix β) (Real.pi / 2) (-(Real.pi / 2)) := by
    have hper : Function.Periodic (Matrix.hillCompanionMatrix β) (2 * Real.pi) :=
      Matrix.periodic_hillCompanionMatrix (periodic_paulPotential b0 b1)
    have h := linearPropagator_add_period hA_cont hper (Real.pi / 2) (-(Real.pi / 2))
    rw [show Real.pi / 2 + 2 * Real.pi = 5 * Real.pi / 2 by ring,
      show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] at h
    exact h
  have hU2_eq : linearPropagator (Matrix.hillCompanionMatrix β) (Real.pi / 2) (-(Real.pi / 2)) =
      B * swapDiag B := by
    rw [← linearPropagator_mul_linearPropagator hA_cont (Real.pi / 2) 0 (-(Real.pi / 2))]
    have hB_left : linearPropagator (Matrix.hillCompanionMatrix β) (Real.pi / 2) 0 = B := by
      rw [← linearPropagator_mul_linearPropagator hA_cont (Real.pi / 2) (Real.pi / 4) 0]
      have h1 : linearPropagator (Matrix.hillCompanionMatrix β) (Real.pi / 4) 0 = YBc := by
        rw [linearPropagator_zero_right, show β = fun r ↦ b0 + 2 * b1 * Real.cos r from
          paulPotential_def b0 b1]
      have h2 : linearPropagator (Matrix.hillCompanionMatrix β) (Real.pi / 2) (Real.pi / 4) =
          swapDiag YBs := by
        rw [show Real.pi / 4 = Real.pi / 2 - Real.pi / 4 by ring,
          linearPropagator_hill_rev hβ (Real.pi / 2) (Real.pi / 4)]
        have hfn : (fun u ↦ β (Real.pi / 2 - u)) = fun r ↦ b0 + 2 * b1 * Real.sin r :=
          funext fun u ↦ by simp only [β, paulPotential_apply, Real.cos_pi_div_two_sub]
        rw [hfn]
      rw [h1, h2]
    have hB_right : linearPropagator (Matrix.hillCompanionMatrix β) 0 (-(Real.pi / 2)) =
        swapDiag B := by
      rw [show -(Real.pi / 2) = 0 - Real.pi / 2 by ring,
        linearPropagator_hill_rev hβ 0 (Real.pi / 2)]
      have hev : (fun u ↦ β (0 - u)) = β :=
        funext fun u ↦ by simp [β, paulPotential_apply, Real.cos_neg]
      rw [hev, ← linearPropagator_zero_right, hB_left]
    rw [hB_left, hB_right]
  have hU1_eq : linearPropagator (Matrix.hillCompanionMatrix β) (3 * Real.pi / 2) (Real.pi / 2) =
      A * swapDiag A := by
    rw [← linearPropagator_mul_linearPropagator hA_cont (3 * Real.pi / 2) Real.pi (Real.pi / 2)]
    have hshift_fn : (fun r ↦ β (Real.pi + r)) = fun r ↦ b0 - 2 * b1 * Real.cos r :=
      funext fun r ↦ by
        simp only [β, paulPotential_apply, show Real.pi + r = r + Real.pi by ring,
          Real.cos_add_pi]
        ring
    have hA_left :
        linearPropagator (Matrix.hillCompanionMatrix β) (3 * Real.pi / 2) Real.pi = A := by
      rw [← linearPropagator_mul_linearPropagator hA_cont (3 * Real.pi / 2)
        (5 * Real.pi / 4) Real.pi]
      have h1 :
          linearPropagator (Matrix.hillCompanionMatrix β) (5 * Real.pi / 4) Real.pi = YAc := by
        have hsh := linearPropagator_shift hβ Real.pi (Real.pi / 4) 0
        rw [show Real.pi + Real.pi / 4 = 5 * Real.pi / 4 by ring, add_zero, hshift_fn,
          linearPropagator_zero_right] at hsh
        exact hsh
      have h2 : linearPropagator (Matrix.hillCompanionMatrix β) (3 * Real.pi / 2)
          (5 * Real.pi / 4) = swapDiag YAs := by
        rw [show 5 * Real.pi / 4 = 3 * Real.pi / 2 - Real.pi / 4 by ring,
          linearPropagator_hill_rev hβ (3 * Real.pi / 2) (Real.pi / 4)]
        have hfn : (fun u ↦ β (3 * Real.pi / 2 - u)) = fun r ↦ b0 - 2 * b1 * Real.sin r :=
          funext fun u ↦ by
            simp only [β, paulPotential_apply]
            have hcos : Real.cos (3 * Real.pi / 2 - u) = -Real.sin u := by
              rw [show 3 * Real.pi / 2 - u = (Real.pi / 2 - u) + Real.pi by ring,
                Real.cos_add_pi, Real.cos_pi_div_two_sub]
            rw [hcos]; ring
        rw [hfn]
      rw [h1, h2]
    have hA_right : linearPropagator (Matrix.hillCompanionMatrix β) Real.pi (Real.pi / 2) =
        swapDiag A := by
      rw [show Real.pi / 2 = Real.pi - Real.pi / 2 by ring,
        linearPropagator_hill_rev hβ Real.pi (Real.pi / 2)]
      have hrev_fn : (fun u ↦ β (Real.pi - u)) = fun u ↦ b0 - 2 * b1 * Real.cos u :=
        funext fun u ↦ by simp only [β, paulPotential_apply, Real.cos_pi_sub]; ring
      have hsh := linearPropagator_shift hβ Real.pi (Real.pi / 2) 0
      rw [show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring, add_zero, hshift_fn,
        linearPropagator_zero_right] at hsh
      rw [hrev_fn, ← hsh, hA_left]
    rw [hA_left, hA_right]
  rw [hsplit1, hU2_shift, hU2_eq, hU1_eq]

/-! ### 2. Trigonometric Taylor Remainder and Energy-Grönwall ODE Enclosure -/

private theorem sin_cos_taylor5_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 ∧
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ x ^ 6 / 720 := by
  have nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
      (hfd : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y ≥ 0, 0 ≤ f' y) : ∀ y ≥ 0, 0 ≤ f y := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact hf0
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f f' hy_pos
        (fun z _ ↦ (hfd z).continuousAt.continuousWithinAt) (fun z _ ↦ hfd z)
      have hnonneg : 0 ≤ f' c := hf' c hc_mem.1.le
      rw [eq_div_iff (by linarith)] at hc
      nlinarith
  have f1 : ∀ y ≥ 0, 0 ≤ y - Real.sin y := nonneg_of_deriv_nonneg (by simp)
    (fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
    (fun y _ ↦ sub_nonneg.2 (Real.cos_le_one y))
  have f2 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2) := nonneg_of_deriv_nonneg (by simp)
    (fun y ↦ ((Real.hasDerivAt_cos y).sub ((hasDerivAt_const y 1).sub
      (((hasDerivAt_id y).pow 2).div_const 2))).congr_deriv (by simp; ring))
    (fun y hy ↦ f1 y hy)
  have f3 : ∀ y ≥ 0, 0 ≤ Real.sin y - (y - y ^ 3 / 6) := nonneg_of_deriv_nonneg (by simp)
    (fun y ↦ ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub
      (((hasDerivAt_id y).pow 3).div_const 6))).congr_deriv (by simp; ring))
    (fun y hy ↦ f2 y hy)
  have f4 : ∀ y ≥ 0, 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y := nonneg_of_deriv_nonneg
    (by simp)
    (fun y ↦ ((((hasDerivAt_const y 1).sub (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)).congr_deriv
      (by simp; ring))
    (fun y hy ↦ f3 y hy)
  have f5 : ∀ y ≥ 0, 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y := nonneg_of_deriv_nonneg
    (by simp)
    (fun y ↦ ((((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
      (((hasDerivAt_id y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)).congr_deriv
      (by simp; ring))
    (fun y hy ↦ f4 y hy)
  have f6 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (by simp)
      (fun y ↦ ((Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y 1).sub
        (((hasDerivAt_id y).pow 2).div_const 2)).add
        (((hasDerivAt_id y).pow 4).div_const 24)).sub
        (((hasDerivAt_id y).pow 6).div_const 720))).congr_deriv (by simp; ring))
      (fun y hy ↦ f5 y hy)
  have f7 : ∀ y ≥ 0, 0 ≤ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (by simp)
      (fun y ↦ ((Real.hasDerivAt_sin y).sub ((((hasDerivAt_id y).sub
        (((hasDerivAt_id y).pow 3).div_const 6)).add
        (((hasDerivAt_id y).pow 5).div_const 120)).sub
        (((hasDerivAt_id y).pow 7).div_const 5040))).congr_deriv (by simp; ring))
      (fun y hy ↦ f6 y hy)
  have hx7 : x ^ 7 / 5040 ≤ x ^ 6 / 720 := by
    have hp : x ^ 7 ≤ x ^ 6 := by rw [pow_succ]; nlinarith [pow_nonneg hx0 6]
    linarith [pow_nonneg hx0 6]
  refine ⟨abs_le.2 ⟨by linarith [f6 x hx0], by linarith [f4 x hx0, pow_nonneg hx0 6]⟩,
    abs_le.2 ⟨by linarith [f7 x hx0], by linarith [f5 x hx0, pow_nonneg hx0 6]⟩⟩

private theorem energy_gronwall_const {β y z : ℝ → ℝ} {b : ℝ} (hb0 : 0 ≤ b)
    {q p : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-β t * q t) t)
    (hy : ∀ t ∈ Icc 0 b, HasDerivAt y (z t) t)
    {r : ℝ → ℝ} (hz : ∀ t ∈ Icc 0 b, HasDerivAt z (-β t * y t + r t) t)
    {R : ℝ} (hR : ∀ t ∈ Icc 0 b, |r t| ≤ R) (hR0 : 0 ≤ R)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t ∈ Icc 0 b, |1 - β t| / 2 ≤ K)
    (hq0 : q 0 = y 0) (hp0 : p 0 = z 0) :
    Real.sqrt ((q b - y b) ^ 2 + (p b - z b) ^ 2) ≤ Real.exp (K * b) * (b * R) := by
  have hstep (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt ((q b - y b) ^ 2 + (p b - z b) ^ 2 + ε ^ 2) ≤
        Real.exp (K * b) * (ε + b * R) := by
    let e₁ : ℝ → ℝ := fun t ↦ q t - y t
    let e₂ : ℝ → ℝ := fun t ↦ p t - z t
    let N : ℝ → ℝ := fun t ↦ Real.sqrt (e₁ t ^ 2 + e₂ t ^ 2 + ε ^ 2)
    let W : ℝ → ℝ := fun t ↦ Real.exp (-(K * t)) * N t
    have hN_pos : ∀ t, 0 < N t := fun t ↦ Real.sqrt_pos.2 (by positivity)
    have hN_deriv : ∀ t ∈ Icc 0 b,
        HasDerivAt N (((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) t := fun t ht ↦ by
      have he₁ : HasDerivAt e₁ (e₂ t) t := (hq t).sub (hy t ht)
      have he₂ : HasDerivAt e₂ (-β t * e₁ t - r t) t :=
        ((hp t).sub (hz t ht)).congr_deriv (by simp only [e₁]; ring)
      have hsq : HasDerivAt (fun s ↦ e₁ s ^ 2 + e₂ s ^ 2 + ε ^ 2)
          (2 * e₁ t * e₂ t + 2 * e₂ t * (-β t * e₁ t - r t)) t :=
        (((he₁.pow 2).add (he₂.pow 2)).add (hasDerivAt_const t (ε ^ 2))).congr_deriv
          (by simp)
      have hrad : HasDerivAt N
          ((2 * e₁ t * e₂ t + 2 * e₂ t * (-β t * e₁ t - r t)) / (2 * N t)) t :=
        hsq.sqrt (by positivity)
      refine hrad.congr_deriv ?_
      have hNne : N t ≠ 0 := (hN_pos t).ne'
      field_simp; ring
    have hW_deriv : ∀ t ∈ Icc 0 b,
        HasDerivAt W (Real.exp (-(K * t)) *
          ((((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t)) t := fun t ht ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-(K * s))) (-(K * Real.exp (-(K * t)))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (-K) * s) (-K) t := by
          simpa using (hasDerivAt_id t).const_mul (-K)
        have hlin' : HasDerivAt (fun s : ℝ ↦ -(K * s)) (-K) t :=
          hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
        exact hlin'.exp.congr_deriv (by ring)
      exact (hexp.mul (hN_deriv t ht)).congr_deriv (by ring)
    have hW_le : ∀ t ∈ Icc 0 b,
        Real.exp (-(K * t)) * ((((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t) ≤ R :=
      fun t ht ↦ by
      have hNt : 0 < N t := hN_pos t
      have h1 : |2 * e₁ t * e₂ t| ≤ N t ^ 2 := by
        have hsq : e₁ t ^ 2 + e₂ t ^ 2 ≤ N t ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ε]
        rcases abs_cases (2 * e₁ t * e₂ t) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          [nlinarith [sq_nonneg (e₁ t - e₂ t)]; nlinarith [sq_nonneg (e₁ t + e₂ t)]]
      have h2 : |e₂ t| ≤ N t := by
        have hsq : e₂ t ^ 2 ≤ N t ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (e₁ t), sq_nonneg ε]
        exact (Real.abs_le_sqrt hsq).trans_eq (Real.sqrt_sq hNt.le)
      have hterm1 : (1 - β t) * e₁ t * e₂ t / N t ≤ K * N t := by
        have hsub : (1 - β t) * e₁ t * e₂ t ≤ (|1 - β t| / 2) * N t ^ 2 := by
          calc (1 - β t) * e₁ t * e₂ t
              ≤ |(1 - β t) * (2 * e₁ t * e₂ t)| / 2 := by
                have := le_abs_self ((1 - β t) * (2 * e₁ t * e₂ t)); linarith
            _ = (|1 - β t| * |2 * e₁ t * e₂ t|) / 2 := by rw [abs_mul]
            _ ≤ (|1 - β t| * N t ^ 2) / 2 := by gcongr
            _ = (|1 - β t| / 2) * N t ^ 2 := by ring
        have hsub2 := hsub.trans (mul_le_mul_of_nonneg_right (hK t ht) (sq_nonneg (N t)))
        rw [div_le_iff₀ hNt]
        linarith [show K * N t * N t = K * N t ^ 2 by ring]
      have hterm2 : -(r t * e₂ t) / N t ≤ R := by
        have hrt : -(r t * e₂ t) ≤ R * N t := by
          calc -(r t * e₂ t) ≤ |r t * e₂ t| := neg_le_abs _
            _ = |r t| * |e₂ t| := abs_mul _ _
            _ ≤ R * N t := mul_le_mul (hR t ht) h2 (abs_nonneg _) hR0
        rw [div_le_iff₀ hNt]; exact hrt
      have hdiff : (((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t ≤ R := by
        have heq : (((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t =
            ((1 - β t) * e₁ t * e₂ t / N t - K * N t) + -(r t * e₂ t) / N t := by ring
        rw [heq]; linarith
      have hexp_le : Real.exp (-(K * t)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [ht.1])
      calc Real.exp (-(K * t)) * ((((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t)
          ≤ Real.exp (-(K * t)) * R := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
        _ ≤ 1 * R := mul_le_mul_of_nonneg_right hexp_le hR0
        _ = R := one_mul R
    have hdiff_W : W b - W 0 ≤ b * R := by
      rcases eq_or_lt_of_le hb0 with rfl | hlt
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W
          (fun t ↦ Real.exp (-(K * t)) *
            ((((1 - β t) * e₁ t * e₂ t - r t * e₂ t) / N t) - K * N t))
          hlt (fun z hz ↦ (hW_deriv z ⟨hz.1, hz.2⟩).continuousAt.continuousWithinAt)
          (fun z hz ↦ hW_deriv z ⟨hz.1.le, hz.2.le⟩)
        have hW_c := hW_le c ⟨hc.1.le, hc.2.le⟩
        rw [eq_div_iff (by linarith)] at hslope
        nlinarith
    have hW0 : W 0 = ε := by
      simp only [W, N, e₁, e₂, hq0, hp0, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
      exact Real.sqrt_sq hε.le
    have hmul := mul_le_mul_of_nonneg_left (show W b ≤ ε + b * R by linarith)
      (Real.exp_pos (K * b)).le
    have hWb : Real.exp (K * b) * W b = N b := by
      dsimp only [W]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hWb] at hmul
  have htend_lhs : Tendsto (fun n : ℕ ↦
      Real.sqrt ((q b - y b) ^ 2 + (p b - z b) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop
      (𝓝 (Real.sqrt ((q b - y b) ^ 2 + (p b - z b) ^ 2))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa using (tendsto_const_nhds.add h0).sqrt
  have htend_rhs : Tendsto (fun n : ℕ ↦
      Real.exp (K * b) * (1 / ((n : ℝ) + 1) + b * R)) atTop
      (𝓝 (Real.exp (K * b) * (b * R))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using tendsto_const_nhds.mul (h0.add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Eventually.of_forall fun n ↦ hstep (1 / ((n : ℝ) + 1)) (by positivity))

/-! ### 3. Integer-Scaled Polynomial Residual Certificate on `[0, π / 4]` -/

private def scaleInt : ℤ := 10000

private def evalPoly10 (c : Fin 11 → ℤ) (r : ℝ) : ℝ :=
  ∑ m : Fin 11, ((c m : ℝ) / (scaleInt : ℝ)) * r ^ m.1

private def evalPoly10Deriv (c : Fin 11 → ℤ) (r : ℝ) : ℝ :=
  ∑ m : Fin 10, (((m.1 + 1 : ℕ) : ℝ) * ((c m.succ : ℝ) / (scaleInt : ℝ))) * r ^ m.1

private def evalPoly10Deriv2 (c : Fin 11 → ℤ) (r : ℝ) : ℝ :=
  ∑ m : Fin 9,
    ((((m.1 + 1) * (m.1 + 2) : ℕ) : ℝ) * ((c m.succ.succ : ℝ) / (scaleInt : ℝ))) * r ^ m.1

private def evalPoly5 (p : Fin 6 → ℤ) (r : ℝ) : ℝ :=
  ∑ j : Fin 6, ((p j : ℝ) / (scaleInt : ℝ)) * r ^ j.1

private def resCoeffInt (p : Fin 6 → ℤ) (c : Fin 11 → ℤ) (m : Fin 16) : ℤ :=
  let dd : ℤ := if h : m.1 + 2 < 11 then
    scaleInt * (((m.1 + 1) * (m.1 + 2) : ℕ) : ℤ) * c ⟨m.1 + 2, h⟩ else 0
  let prod : ℤ := ∑ j : Fin 6,
    if h : j.1 ≤ m.1 ∧ m.1 - j.1 < 11 then p j * c ⟨m.1 - j.1, h.2⟩ else 0
  dd + prod

private def resIntNum (p : Fin 6 → ℤ) (c : Fin 11 → ℤ) : ℤ :=
  (∑ m : Fin 16, |(resCoeffInt p c m)| * (4 : ℤ) ^ m.1 * (5 : ℤ) ^ (15 - m.1)) +
    31250 * (∑ m : Fin 11, |c m| * (4 : ℤ) ^ m.1 * (5 : ℤ) ^ (10 - m.1))

private def yLoInt (c : Fin 11 → ℤ) : ℤ :=
  ∑ m : Fin 11,
    min (c m * (7853 : ℤ) ^ m.1 * (10000 : ℤ) ^ (10 - m.1))
        (c m * (7854 : ℤ) ^ m.1 * (10000 : ℤ) ^ (10 - m.1))

private def yHiInt (c : Fin 11 → ℤ) : ℤ :=
  ∑ m : Fin 11,
    max (c m * (7853 : ℤ) ^ m.1 * (10000 : ℤ) ^ (10 - m.1))
        (c m * (7854 : ℤ) ^ m.1 * (10000 : ℤ) ^ (10 - m.1))

private def zLoInt (c : Fin 11 → ℤ) : ℤ :=
  ∑ m : Fin 10,
    min (((m.1 + 1 : ℕ) : ℤ) * c m.succ * (7853 : ℤ) ^ m.1 * (10000 : ℤ) ^ (9 - m.1))
        (((m.1 + 1 : ℕ) : ℤ) * c m.succ * (7854 : ℤ) ^ m.1 * (10000 : ℤ) ^ (9 - m.1))

private def zHiInt (c : Fin 11 → ℤ) : ℤ :=
  ∑ m : Fin 10,
    max (((m.1 + 1 : ℕ) : ℤ) * c m.succ * (7853 : ℤ) ^ m.1 * (10000 : ℤ) ^ (9 - m.1))
        (((m.1 + 1 : ℕ) : ℤ) * c m.succ * (7854 : ℤ) ^ m.1 * (10000 : ℤ) ^ (9 - m.1))

private theorem hasDerivAt_evalPoly10 (c : Fin 11 → ℤ) (r : ℝ) :
    HasDerivAt (evalPoly10 c) (evalPoly10Deriv c r) r := by
  have hd : HasDerivAt (fun x ↦ ∑ m : Fin 11, ((c m : ℝ) / (scaleInt : ℝ)) * x ^ m.1)
      (∑ m : Fin 11, ((c m : ℝ) / (scaleInt : ℝ)) * ((m.1 : ℝ) * r ^ (m.1 - 1))) r :=
    HasDerivAt.fun_sum fun m _ ↦ by
      simpa using ((hasDerivAt_id r).pow m.1).const_mul ((c m : ℝ) / (scaleInt : ℝ))
  refine hd.congr_deriv ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, evalPoly10Deriv,
    Fin.val_succ, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast; ring

private theorem hasDerivAt_evalPoly10Deriv (c : Fin 11 → ℤ) (r : ℝ) :
    HasDerivAt (evalPoly10Deriv c) (evalPoly10Deriv2 c r) r := by
  have hd : HasDerivAt (fun x ↦ ∑ m : Fin 10,
        (((m.1 + 1 : ℕ) : ℝ) * ((c m.succ : ℝ) / (scaleInt : ℝ))) * x ^ m.1)
      (∑ m : Fin 10, (((m.1 + 1 : ℕ) : ℝ) * ((c m.succ : ℝ) / (scaleInt : ℝ))) *
        ((m.1 : ℝ) * r ^ (m.1 - 1))) r :=
    HasDerivAt.fun_sum fun m _ ↦ by
      simpa using ((hasDerivAt_id r).pow m.1).const_mul
        (((m.1 + 1 : ℕ) : ℝ) * ((c m.succ : ℝ) / (scaleInt : ℝ)))
  refine hd.congr_deriv ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, evalPoly10Deriv2,
    Fin.val_succ, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast; ring

private theorem evalPoly10_residual_eq (p : Fin 6 → ℤ) (c : Fin 11 → ℤ) (r : ℝ) :
    evalPoly10Deriv2 c r + evalPoly5 p r * evalPoly10 c r =
      ∑ m : Fin 16, ((resCoeffInt p c m : ℝ) / ((scaleInt : ℝ) ^ 2)) * r ^ m.1 := by
  have hdd : evalPoly10Deriv2 c r =
      ∑ m : Fin 16, ((if h : m.1 + 2 < 11 then
          ((scaleInt : ℝ) * (((m.1 + 1) * (m.1 + 2) : ℕ) : ℝ) * (c ⟨m.1 + 2, h⟩ : ℝ))
          else 0) / (scaleInt : ℝ) ^ 2) * r ^ m.1 := by
    let f : Fin 16 → ℝ := fun m ↦ ((if h : m.1 + 2 < 11 then
      ((scaleInt : ℝ) * (((m.1 + 1) * (m.1 + 2) : ℕ) : ℝ) * (c ⟨m.1 + 2, h⟩ : ℝ))
      else 0) / (scaleInt : ℝ) ^ 2) * r ^ m.1
    change evalPoly10Deriv2 c r = ∑ m : Fin 16, f m
    have hfilt : ∑ m : Fin 16, f m = ∑ m ∈ Finset.univ.filter (fun m : Fin 16 ↦ m.1 + 2 < 11),
        f m := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin 16 ↦ m.1 + 2 < 11)]
      have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin 16 ↦ ¬m.1 + 2 < 11), f m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hnot : ¬m.1 + 2 < 11 := (Finset.mem_filter.1 hm).2
          simp [f, hnot]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun (k : Fin 9) _ ↦ (⟨k.1, by have := k.2; omega⟩ : Fin 16))
      (fun k _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; have := k.2; omega⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun m hm ↦ ⟨⟨m.1, by have := (Finset.mem_filter.1 hm).2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ ?_)
    have hk2 := k.2
    dsimp only [f]
    split_ifs with hlt
    · have hidx : (⟨k.1 + 2, hlt⟩ : Fin 11) = k.succ.succ := by ext; simp
      rw [hidx]
      simp only [scaleInt]
      push_cast; field_simp
    · omega
  have hmul : evalPoly5 p r * evalPoly10 c r =
      ∑ m : Fin 16,
        ((∑ j : Fin 6, if h : j.1 ≤ m.1 ∧ m.1 - j.1 < 11 then
          ((p j : ℝ) * (c ⟨m.1 - j.1, h.2⟩ : ℝ)) else 0) / (scaleInt : ℝ) ^ 2) * r ^ m.1 := by
    have hcomm : (∑ m : Fin 16,
        ((∑ j : Fin 6, if h : j.1 ≤ m.1 ∧ m.1 - j.1 < 11 then
          ((p j : ℝ) * (c ⟨m.1 - j.1, h.2⟩ : ℝ)) else 0) / (scaleInt : ℝ) ^ 2) * r ^ m.1) =
        ∑ j : Fin 6, ∑ m : Fin 16,
          if h : j.1 ≤ m.1 ∧ m.1 - j.1 < 11 then
            ((p j : ℝ) / scaleInt * r ^ j.1) * ((c ⟨m.1 - j.1, h.2⟩ : ℝ) / scaleInt *
              r ^ (m.1 - j.1))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · have hexp : r ^ j.1 * r ^ (m.1 - j.1) = r ^ m.1 := by
          rw [← pow_add, Nat.add_sub_of_le h.1]
        calc (p j : ℝ) * (c ⟨m.1 - j.1, h.2⟩ : ℝ) / (scaleInt : ℝ) ^ 2 * r ^ m.1
            = ((p j : ℝ) / scaleInt) * ((c ⟨m.1 - j.1, h.2⟩ : ℝ) / scaleInt) *
                (r ^ j.1 * r ^ (m.1 - j.1)) := by rw [hexp]; ring
          _ = ((p j : ℝ) / scaleInt * r ^ j.1) *
                ((c ⟨m.1 - j.1, h.2⟩ : ℝ) / scaleInt * r ^ (m.1 - j.1)) := by ring
      · simp
    rw [hcomm, evalPoly5, evalPoly10, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.2
    let g : Fin 16 → ℝ := fun m ↦ if h : j.1 ≤ m.1 ∧ m.1 - j.1 < 11 then
      ((p j : ℝ) / scaleInt * r ^ j.1) * ((c ⟨m.1 - j.1, h.2⟩ : ℝ) / scaleInt * r ^ (m.1 - j.1))
      else 0
    change ∑ k : Fin 11, _ = ∑ m : Fin 16, g m
    have hfilt : ∑ m : Fin 16, g m =
        ∑ m ∈ Finset.univ.filter (fun m : Fin 16 ↦ j.1 ≤ m.1 ∧ m.1 - j.1 < 11), g m := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin 16 ↦ j.1 ≤ m.1 ∧ m.1 - j.1 < 11)]
      have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin 16 ↦ ¬(j.1 ≤ m.1 ∧ m.1 - j.1 < 11)),
          g m = 0 := Finset.sum_eq_zero fun m hm ↦ by
        simp [g, (Finset.mem_filter.1 hm).2]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun (k : Fin 11) _ ↦ (⟨j.1 + k.1, by have := k.2; omega⟩ : Fin 16))
      (fun k _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; have := k.2; omega⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨m.1 - j.1, (Finset.mem_filter.1 hm).2.2⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; have := (Finset.mem_filter.1 hm).2.1; omega)⟩)
      (fun k _ ↦ ?_)
    have hk2 := k.2
    dsimp only [g]
    split_ifs with hcond
    · have hk : (⟨j.1 + k.1 - j.1, hcond.2⟩ : Fin 11) = k := Fin.ext (by simp)
      rw [hk, Nat.add_sub_cancel_left]
    · omega
  rw [hdd, hmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [resCoeffInt, Int.cast_add, Int.cast_sum]
  rw [← add_mul, ← add_div]
  congr 2; congr 1
  · split_ifs with h <;> push_cast <;> rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h <;> push_cast <;> rfl

private theorem abs_evalPoly10_residual_le {p : Fin 6 → ℤ} {c : Fin 11 → ℤ} {β : ℝ → ℝ}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 4 / 5)
    (hβ : |β r - evalPoly5 p r| ≤ 1 / 1000) :
    |evalPoly10Deriv2 c r + β r * evalPoly10 c r| ≤
      (resIntNum p c : ℝ) / ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by
  have hSpos : (0 : ℝ) < (scaleInt : ℝ) := by norm_num [scaleInt]
  have hsplit : evalPoly10Deriv2 c r + β r * evalPoly10 c r =
      (evalPoly10Deriv2 c r + evalPoly5 p r * evalPoly10 c r) +
        (β r - evalPoly5 p r) * evalPoly10 c r := by ring
  rw [hsplit]
  have h1 : |evalPoly10Deriv2 c r + evalPoly5 p r * evalPoly10 c r| ≤
      (∑ m : Fin 16, (|resCoeffInt p c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1)) /
        ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by
    rw [evalPoly10_residual_eq]
    calc |∑ m : Fin 16, ((resCoeffInt p c m : ℝ) / (scaleInt : ℝ) ^ 2) * r ^ m.1|
        ≤ ∑ m : Fin 16, |((resCoeffInt p c m : ℝ) / (scaleInt : ℝ) ^ 2) * r ^ m.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 16, (|resCoeffInt p c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1) /
            ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm2 := m.2
          rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hSpos),
            abs_of_nonneg (pow_nonneg hr0 m.1)]
          have hrp : r ^ m.1 ≤ (4 / 5 : ℝ) ^ m.1 := pow_le_pow_left₀ hr0 hr1 m.1
          have hpow :
              (4 / 5 : ℝ) ^ m.1 = (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1) / (5 : ℝ) ^ 15 := by
            have hadd : (5 : ℝ) ^ 15 = (5 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1) := by
              rw [← pow_add, show m.1 + (15 - m.1) = 15 by omega]
            rw [div_pow, hadd]
            have h5ne : (5 : ℝ) ^ (15 - m.1) ≠ 0 := by positivity
            have h5m : (5 : ℝ) ^ m.1 ≠ 0 := by positivity
            field_simp
          have hcast : |(resCoeffInt p c m : ℝ)| = (|resCoeffInt p c m| : ℝ) := by
            rw [← Int.cast_abs]
          rw [hcast]
          calc (|resCoeffInt p c m| : ℝ) / (scaleInt : ℝ) ^ 2 * r ^ m.1
              ≤ (|resCoeffInt p c m| : ℝ) / (scaleInt : ℝ) ^ 2 * (4 / 5 : ℝ) ^ m.1 :=
                mul_le_mul_of_nonneg_left hrp (div_nonneg (by exact_mod_cast abs_nonneg _)
                  (sq_nonneg _))
            _ = (|resCoeffInt p c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1) /
                  ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by rw [hpow]; ring
      _ = (∑ m : Fin 16, (|resCoeffInt p c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1)) /
            ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := (Finset.sum_div _ _ _).symm
  have h2 : |evalPoly10 c r| ≤
      (∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
        ((scaleInt : ℝ) * (5 : ℝ) ^ 10) := by
    calc |evalPoly10 c r|
        ≤ ∑ m : Fin 11, |((c m : ℝ) / (scaleInt : ℝ)) * r ^ m.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1) /
            ((scaleInt : ℝ) * (5 : ℝ) ^ 10) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm2 := m.2
          rw [abs_mul, abs_div, abs_of_pos hSpos, abs_of_nonneg (pow_nonneg hr0 m.1)]
          have hrp : r ^ m.1 ≤ (4 / 5 : ℝ) ^ m.1 := pow_le_pow_left₀ hr0 hr1 m.1
          have hpow :
              (4 / 5 : ℝ) ^ m.1 = (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1) / (5 : ℝ) ^ 10 := by
            have hadd : (5 : ℝ) ^ 10 = (5 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1) := by
              rw [← pow_add, show m.1 + (10 - m.1) = 10 by omega]
            rw [div_pow, hadd]
            have h5ne : (5 : ℝ) ^ (10 - m.1) ≠ 0 := by positivity
            have h5m : (5 : ℝ) ^ m.1 ≠ 0 := by positivity
            field_simp
          have hcast : |(c m : ℝ)| = (|c m| : ℝ) := by rw [← Int.cast_abs]
          rw [hcast]
          calc (|c m| : ℝ) / (scaleInt : ℝ) * r ^ m.1
              ≤ (|c m| : ℝ) / (scaleInt : ℝ) * (4 / 5 : ℝ) ^ m.1 :=
                mul_le_mul_of_nonneg_left hrp (div_nonneg (by exact_mod_cast abs_nonneg _) hSpos.le)
            _ = (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1) /
                  ((scaleInt : ℝ) * (5 : ℝ) ^ 10) := by rw [hpow]; ring
      _ = (∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
            ((scaleInt : ℝ) * (5 : ℝ) ^ 10) := (Finset.sum_div _ _ _).symm
  have h3 : |(β r - evalPoly5 p r) * evalPoly10 c r| ≤
      (31250 * ∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
        ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by
    rw [abs_mul]
    calc |β r - evalPoly5 p r| * |evalPoly10 c r|
        ≤ (1 / 1000) *
            ((∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
              ((scaleInt : ℝ) * (5 : ℝ) ^ 10)) :=
          mul_le_mul hβ h2 (abs_nonneg _) (by norm_num)
      _ = (31250 * ∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
            ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by norm_num [scaleInt]; ring
  calc |(evalPoly10Deriv2 c r + evalPoly5 p r * evalPoly10 c r) +
          (β r - evalPoly5 p r) * evalPoly10 c r|
      ≤ |evalPoly10Deriv2 c r + evalPoly5 p r * evalPoly10 c r| +
          |(β r - evalPoly5 p r) * evalPoly10 c r| := abs_add_le _ _
    _ ≤ (∑ m : Fin 16, (|resCoeffInt p c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (15 - m.1)) /
          ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) +
        (31250 * ∑ m : Fin 11, (|c m| : ℝ) * (4 : ℝ) ^ m.1 * (5 : ℝ) ^ (10 - m.1)) /
          ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := add_le_add h1 h3
    _ = (resIntNum p c : ℝ) / ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by
        simp only [resIntNum]; push_cast; ring

private theorem evalPoly10_bounds_at_pi_div_four (c : Fin 11 → ℤ) :
    (yLoInt c : ℝ) / ((10000 : ℝ) ^ 11) ≤ evalPoly10 c (Real.pi / 4) ∧
    evalPoly10 c (Real.pi / 4) ≤ (yHiInt c : ℝ) / ((10000 : ℝ) ^ 11) ∧
    (zLoInt c : ℝ) / ((10000 : ℝ) ^ 10) ≤ evalPoly10Deriv c (Real.pi / 4) ∧
    evalPoly10Deriv c (Real.pi / 4) ≤ (zHiInt c : ℝ) / ((10000 : ℝ) ^ 10) := by
  have hlo : (7853 / 10000 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_d6]
  have hhi : Real.pi / 4 ≤ (7854 / 10000 : ℝ) := by linarith [Real.pi_lt_d6]
  have h0 : (0 : ℝ) ≤ 7853 / 10000 := by norm_num
  have hterm_le (a : ℝ) (n : ℕ) :
      min (a * (7853 / 10000 : ℝ) ^ n) (a * (7854 / 10000 : ℝ) ^ n) ≤ a * (Real.pi / 4) ^ n ∧
      a * (Real.pi / 4) ^ n ≤ max (a * (7853 / 10000 : ℝ) ^ n) (a * (7854 / 10000 : ℝ) ^ n) := by
    have hp1 : (7853 / 10000 : ℝ) ^ n ≤ (Real.pi / 4) ^ n := pow_le_pow_left₀ h0 hlo n
    have hp2 : (Real.pi / 4) ^ n ≤ (7854 / 10000 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith) hhi n
    rcases le_total 0 a with ha | ha
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hp1 ha),
        le_trans (mul_le_mul_of_nonneg_left hp2 ha) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hp2 ha),
        le_trans (mul_le_mul_of_nonpos_left hp1 ha) (le_max_left _ _)⟩
  have hmin_div (a b d : ℝ) (hd : 0 < d) : min a b / d = min (a / d) (b / d) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hd.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hd.le)]
  have hmax_div (a b d : ℝ) (hd : 0 < d) : max a b / d = max (a / d) (b / d) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hd.le)]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hd.le)]
  have hscale_y (m : Fin 11) (x : ℝ) :
      ((c m : ℝ) / (scaleInt : ℝ)) * (x / 10000) ^ m.1 =
        ((c m : ℝ) * x ^ m.1 * (10000 : ℝ) ^ (10 - m.1)) / (10000 : ℝ) ^ 11 := by
    have hm2 := m.2
    have hadd : (10000 : ℝ) ^ 10 = (10000 : ℝ) ^ m.1 * (10000 : ℝ) ^ (10 - m.1) := by
      rw [← pow_add, show m.1 + (10 - m.1) = 10 by omega]
    rw [div_pow, show (scaleInt : ℝ) = 10000 by norm_num [scaleInt],
      show (10000 : ℝ) ^ 11 = (10000 : ℝ) ^ 10 * 10000 by ring, hadd]
    have hne1 : (10000 : ℝ) ^ m.1 ≠ 0 := by positivity
    have hne2 : (10000 : ℝ) ^ (10 - m.1) ≠ 0 := by positivity
    field_simp
  have hscale_z (m : Fin 10) (x : ℝ) :
      (((m.1 : ℝ) + 1) * ((c m.succ : ℝ) / (scaleInt : ℝ))) * (x / 10000) ^ m.1 =
        ((((m.1 : ℝ) + 1) * (c m.succ : ℝ)) * x ^ m.1 * (10000 : ℝ) ^ (9 - m.1)) /
          (10000 : ℝ) ^ 10 := by
    have hm2 := m.2
    have hadd : (10000 : ℝ) ^ 9 = (10000 : ℝ) ^ m.1 * (10000 : ℝ) ^ (9 - m.1) := by
      rw [← pow_add, show m.1 + (9 - m.1) = 9 by omega]
    rw [div_pow, show (scaleInt : ℝ) = 10000 by norm_num [scaleInt],
      show (10000 : ℝ) ^ 10 = (10000 : ℝ) ^ 9 * 10000 by ring, hadd]
    have hne1 : (10000 : ℝ) ^ m.1 ≠ 0 := by positivity
    have hne2 : (10000 : ℝ) ^ (9 - m.1) ≠ 0 := by positivity
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [yLoInt, evalPoly10, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Int.cast_min, hmin_div _ _ _ (by positivity)]
    push_cast
    rw [← hscale_y m 7853, ← hscale_y m 7854]
    exact (hterm_le ((c m : ℝ) / (scaleInt : ℝ)) m.1).1
  · simp only [yHiInt, evalPoly10, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Int.cast_max, hmax_div _ _ _ (by positivity)]
    push_cast
    rw [← hscale_y m 7853, ← hscale_y m 7854]
    exact (hterm_le ((c m : ℝ) / (scaleInt : ℝ)) m.1).2
  · simp only [zLoInt, evalPoly10Deriv, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Int.cast_min, hmin_div _ _ _ (by positivity)]
    push_cast
    rw [← hscale_z m 7853, ← hscale_z m 7854]
    exact (hterm_le (((m.1 : ℝ) + 1) * ((c m.succ : ℝ) / (scaleInt : ℝ))) m.1).1
  · simp only [zHiInt, evalPoly10Deriv, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Int.cast_max, hmax_div _ _ _ (by positivity)]
    push_cast
    rw [← hscale_z m 7853, ← hscale_z m 7854]
    exact (hterm_le (((m.1 : ℝ) + 1) * ((c m.succ : ℝ) / (scaleInt : ℝ))) m.1).2

private theorem exp_gronwall_le_two : Real.exp ((43 / 50 : ℝ) * (Real.pi / 4)) ≤ 2 := by
  have h1 : (43 / 50 : ℝ) * (Real.pi / 4) ≤ 11 / 16 := by linarith [Real.pi_lt_d6]
  have h2 : Real.exp (11 / 16 : ℝ) ≤ 2 := by
    have hpow : Real.exp (11 / 16 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 16 := by
      rw [← Real.exp_nat_mul]
      have heq : ((16 : ℕ) : ℝ) * (11 / 16 : ℝ) = (11 : ℕ) * (1 : ℝ) := by norm_num
      rw [heq, Real.exp_nat_mul]
      have he : Real.exp 1 ≤ 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 1 ^ 11 ≤ (27182818286 / 10000000000 : ℝ) ^ 11 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le he 11
        _ ≤ (2 : ℝ) ^ 16 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) (by norm_num) hpow
  exact (Real.exp_le_exp.2 h1).trans h2

private theorem hill_col_cert_int {β : ℝ → ℝ} (hβ : Continuous β)
    (hβ_bd : ∀ r ∈ Icc (0 : ℝ) (Real.pi / 4), |1 - β r| / 2 ≤ 43 / 50)
    (p : Fin 6 → ℤ)
    (hβ_approx : ∀ r ∈ Icc (0 : ℝ) (Real.pi / 4), |β r - evalPoly5 p r| ≤ 1 / 1000)
    (c : Fin 11 → ℤ) (j : Fin 2)
    (hc0 : c 0 = if j = 0 then scaleInt else 0)
    (hc1 : c 1 = if j = 0 then 0 else scaleInt)
    (Rnum qLoN qHiN pLoN pHiN : ℤ) (hR0 : 0 ≤ Rnum)
    (hR_cert : resIntNum p c ≤ Rnum * 10000 * (5 : ℤ) ^ 15)
    (hqLo : qLoN * (10000 : ℤ) ^ 11 ≤ 500 * yLoInt c - 800 * Rnum * (10000 : ℤ) ^ 10)
    (hqHi : 500 * yHiInt c + 800 * Rnum * (10000 : ℤ) ^ 10 ≤ qHiN * (10000 : ℤ) ^ 11)
    (hpLo : pLoN * (10000 : ℤ) ^ 10 ≤ 500 * zLoInt c - 800 * Rnum * (10000 : ℤ) ^ 9)
    (hpHi : 500 * zHiInt c + 800 * Rnum * (10000 : ℤ) ^ 9 ≤ pHiN * (10000 : ℤ) ^ 10) :
    let Y := dysonSeriesLeft (Matrix.hillCompanionMatrix β) (Real.pi / 4)
    (qLoN : ℝ) / 500 ≤ Y 0 j ∧ Y 0 j ≤ (qHiN : ℝ) / 500 ∧
    (pLoN : ℝ) / 500 ≤ Y 1 j ∧ Y 1 j ≤ (pHiN : ℝ) / 500 := by
  intro Y
  have hA : Continuous (Matrix.hillCompanionMatrix β) := Matrix.continuous_hillCompanionMatrix hβ
  let q : ℝ → ℝ := fun t ↦ dysonSeriesLeft (Matrix.hillCompanionMatrix β) t 0 j
  let pv : ℝ → ℝ := fun t ↦ dysonSeriesLeft (Matrix.hillCompanionMatrix β) t 1 j
  have hqd : ∀ t, HasDerivAt q (pv t) t := fun t ↦ by
    refine (hasDerivAt_matrix_entry_cert (hasDerivAt_dysonSeriesLeft hA t) 0 j).congr_deriv ?_
    simp [pv, Matrix.mul_apply, Matrix.hillCompanionMatrix_apply]
  have hpd : ∀ t, HasDerivAt pv (-β t * q t) t := fun t ↦ by
    refine (hasDerivAt_matrix_entry_cert (hasDerivAt_dysonSeriesLeft hA t) 1 j).congr_deriv ?_
    simp [q, Matrix.mul_apply, Matrix.hillCompanionMatrix_apply]
  have hq0 : q 0 = evalPoly10 c 0 := by
    simp only [q, dysonSeriesLeft_zero, evalPoly10, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      add_zero, hc0, Matrix.one_apply]
    fin_cases j <;> norm_num [scaleInt]
  have hp0 : pv 0 = evalPoly10Deriv c 0 := by
    simp only [pv, dysonSeriesLeft_zero, evalPoly10Deriv, Fin.sum_univ_succ, Fin.val_zero,
      pow_zero, mul_one, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, add_zero, Fin.succ_zero_eq_one, hc1, Matrix.one_apply]
    fin_cases j <;> norm_num [scaleInt]
  have hpi4_le : Real.pi / 4 ≤ 4 / 5 := by linarith [Real.pi_lt_d6]
  have hR_bound : (resIntNum p c : ℝ) / ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) ≤
      (Rnum : ℝ) / 10000 := by
    have hcast : (resIntNum p c : ℝ) ≤ (Rnum : ℝ) * 10000 * (5 : ℝ) ^ 15 := by
      exact_mod_cast hR_cert
    rw [div_le_div_iff₀ (by norm_num [scaleInt]) (by norm_num)]
    calc (resIntNum p c : ℝ) * 10000 ≤ ((Rnum : ℝ) * 10000 * (5 : ℝ) ^ 15) * 10000 := by gcongr
      _ = (Rnum : ℝ) * ((scaleInt : ℝ) ^ 2 * (5 : ℝ) ^ 15) := by norm_num [scaleInt]; ring
  have hgron := energy_gronwall_const (b := Real.pi / 4) (by linarith [Real.pi_pos]) hqd hpd
    (fun t _ ↦ hasDerivAt_evalPoly10 c t)
    (r := fun t ↦ evalPoly10Deriv2 c t + β t * evalPoly10 c t)
    (fun t _ ↦ (hasDerivAt_evalPoly10Deriv c t).congr_deriv (by ring))
    (R := (Rnum : ℝ) / 10000)
    (fun t ht ↦ (abs_evalPoly10_residual_le ht.1 (ht.2.trans hpi4_le) (hβ_approx t ht)).trans
      hR_bound)
    (by positivity) (K := 43 / 50) (by norm_num) hβ_bd hq0 hp0
  have herr : Real.sqrt ((Y 0 j - evalPoly10 c (Real.pi / 4)) ^ 2 +
      (Y 1 j - evalPoly10Deriv c (Real.pi / 4)) ^ 2) ≤ (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) := by
    calc _ ≤ Real.exp ((43 / 50 : ℝ) * (Real.pi / 4)) * (Real.pi / 4 * ((Rnum : ℝ) / 10000)) :=
            hgron
      _ ≤ 2 * ((4 / 5 : ℝ) * ((Rnum : ℝ) / 10000)) := by gcongr; exact exp_gronwall_le_two
      _ = (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) := by ring
  have hq_err : |Y 0 j - evalPoly10 c (Real.pi / 4)| ≤ (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) :=
    (Real.abs_le_sqrt (by linarith [sq_nonneg (Y 1 j - evalPoly10Deriv c (Real.pi / 4))])).trans
      herr
  have hp_err : |Y 1 j - evalPoly10Deriv c (Real.pi / 4)| ≤ (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) :=
    (Real.abs_le_sqrt (by linarith [sq_nonneg (Y 0 j - evalPoly10 c (Real.pi / 4))])).trans herr
  obtain ⟨hy1, hy2, hz1, hz2⟩ := evalPoly10_bounds_at_pi_div_four c
  rw [abs_le] at hq_err hp_err
  have hqLoR : (qLoN : ℝ) * (10000 : ℝ) ^ 11 ≤
      500 * (yLoInt c : ℝ) - 800 * (Rnum : ℝ) * (10000 : ℝ) ^ 10 := by exact_mod_cast hqLo
  have hqHiR : 500 * (yHiInt c : ℝ) + 800 * (Rnum : ℝ) * (10000 : ℝ) ^ 10 ≤
      (qHiN : ℝ) * (10000 : ℝ) ^ 11 := by exact_mod_cast hqHi
  have hpLoR : (pLoN : ℝ) * (10000 : ℝ) ^ 10 ≤
      500 * (zLoInt c : ℝ) - 800 * (Rnum : ℝ) * (10000 : ℝ) ^ 9 := by exact_mod_cast hpLo
  have hpHiR : 500 * (zHiInt c : ℝ) + 800 * (Rnum : ℝ) * (10000 : ℝ) ^ 9 ≤
      (pHiN : ℝ) * (10000 : ℝ) ^ 10 := by exact_mod_cast hpHi
  have h10 : (0 : ℝ) < 500 * (10000 : ℝ) ^ 11 := by positivity
  have h9 : (0 : ℝ) < 500 * (10000 : ℝ) ^ 10 := by positivity
  have hqL : (qLoN : ℝ) / 500 ≤ (yLoInt c : ℝ) / (10000 : ℝ) ^ 11 -
      (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) := by
    rw [← sub_nonneg]; field_simp; linarith
  have hqH : (yHiInt c : ℝ) / (10000 : ℝ) ^ 11 + (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) ≤
      (qHiN : ℝ) / 500 := by
    rw [← sub_nonneg]; field_simp; linarith
  have hpL : (pLoN : ℝ) / 500 ≤ (zLoInt c : ℝ) / (10000 : ℝ) ^ 10 -
      (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) := by
    rw [← sub_nonneg]; field_simp; linarith
  have hpH : (zHiInt c : ℝ) / (10000 : ℝ) ^ 10 + (8 / 5 : ℝ) * ((Rnum : ℝ) / 10000) ≤
      (pHiN : ℝ) / 500 := by
    rw [← sub_nonneg]; field_simp; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Certified Entrywise Bounds at `(β₀, β₁) = (4π / 13, 11π / 41)` -/

private def pBcos : Fin 6 → ℤ := ![26524, 0, -8429, 0, 702, 0]
private def pAcos : Fin 6 → ℤ := ![-7191, 0, 8429, 0, -702, 0]
private def pBsin : Fin 6 → ℤ := ![9666, 16857, 0, -2810, 0, 140]
private def pAsin : Fin 6 → ℤ := ![9666, -16857, 0, 2810, 0, -140]

private def cBcos0 : Fin 11 → ℤ := ![10000, 0, -13262, 0, 3634, 0, -717, 0, 105, 0, -13]
private def cBcos1 : Fin 11 → ℤ := ![0, 10000, 0, -4421, 0, 1008, 0, -169, 0, 22, 0]
private def cAcos0 : Fin 11 → ℤ := ![10000, 0, 3596, 0, -487, 0, -89, 0, 11, 0, 1]
private def cAcos1 : Fin 11 → ℤ := ![0, 10000, 0, 1198, 0, -378, 0, -14, 0, 5, 0]
private def cBsin0 : Fin 11 → ℤ := ![10000, 0, -4833, -2810, 389, 684, 145, -67, -37, 0, 4]
private def cBsin1 : Fin 11 → ℤ := ![0, 10000, 0, -1611, -1405, 78, 229, 55, -17, -12, 0]
private def cAsin0 : Fin 11 → ℤ := ![10000, 0, -4833, 2810, 389, -684, 145, 67, -37, 0, 4]
private def cAsin1 : Fin 11 → ℤ := ![0, 10000, 0, -1611, 1405, 78, -229, 55, 17, -12, 0]

private theorem paul_potential_bounds (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi / 4)) :
    let b0 := 4 * Real.pi / 13
    let b1 := 11 * Real.pi / 41
    |1 - (b0 + 2 * b1 * Real.cos r)| / 2 ≤ 43 / 50 ∧
    |1 - (b0 - 2 * b1 * Real.cos r)| / 2 ≤ 43 / 50 ∧
    |1 - (b0 + 2 * b1 * Real.sin r)| / 2 ≤ 43 / 50 ∧
    |1 - (b0 - 2 * b1 * Real.sin r)| / 2 ≤ 43 / 50 ∧
    |(b0 + 2 * b1 * Real.cos r) - evalPoly5 pBcos r| ≤ 1 / 1000 ∧
    |(b0 - 2 * b1 * Real.cos r) - evalPoly5 pAcos r| ≤ 1 / 1000 ∧
    |(b0 + 2 * b1 * Real.sin r) - evalPoly5 pBsin r| ≤ 1 / 1000 ∧
    |(b0 - 2 * b1 * Real.sin r) - evalPoly5 pAsin r| ≤ 1 / 1000 := by
  intro b0 b1
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hb0_lo : 96664 / 100000 ≤ b0 := by dsimp [b0]; linarith
  have hb0_hi : b0 ≤ 96665 / 100000 := by dsimp [b0]; linarith
  have hb1_lo : 84286 / 100000 ≤ b1 := by dsimp [b1]; linarith
  have hb1_hi : b1 ≤ 84287 / 100000 := by dsimp [b1]; linarith
  have hr0 : 0 ≤ r := hr.1
  have hr45 : r ≤ 4 / 5 := hr.2.trans (by linarith)
  have hcos_bd := Real.abs_cos_le_one r
  have hsin_bd := Real.abs_sin_le_one r
  have hK (x : ℝ) (hx : |x| ≤ 1) : |1 - (b0 + 2 * b1 * x)| / 2 ≤ 43 / 50 := by
    rw [abs_le] at hx
    have h1 : -2 * b1 ≤ 2 * b1 * x := by nlinarith
    have h2 : 2 * b1 * x ≤ 2 * b1 := by nlinarith
    have hab : |1 - (b0 + 2 * b1 * x)| ≤ 43 / 25 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨htc, hts⟩ := sin_cos_taylor5_bounds hr0 (hr45.trans (by norm_num))
  have hr6 : r ^ 6 ≤ (4 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hr0 hr45 6
  have hr2 : r ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr45 2
  have hr3 : r ^ 3 ≤ (4 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hr0 hr45 3
  have hr4 : r ^ 4 ≤ (4 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hr0 hr45 4
  have hr5 : r ^ 5 ≤ (4 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ hr0 hr45 5
  have h2b1_c : 2 * b1 * |Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24)| ≤
      2 * (84287 / 100000) * ((4 / 5 : ℝ) ^ 6 / 720) :=
    mul_le_mul (by linarith) (htc.trans (by linarith)) (abs_nonneg _) (by positivity)
  have h2b1_s : 2 * b1 * |Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)| ≤
      2 * (84287 / 100000) * ((4 / 5 : ℝ) ^ 6 / 720) :=
    mul_le_mul (by linarith) (hts.trans (by linarith)) (abs_nonneg _) (by positivity)
  have hP_eval (p : Fin 6 → ℤ) : evalPoly5 p r =
      (p 0 : ℝ) / 10000 + (p 1 : ℝ) / 10000 * r + (p 2 : ℝ) / 10000 * r ^ 2 +
      (p 3 : ℝ) / 10000 * r ^ 3 + (p 4 : ℝ) / 10000 * r ^ 4 + (p 5 : ℝ) / 10000 * r ^ 5 := by
    simp only [evalPoly5, Fin.sum_univ_six, scaleInt, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Fin.val_ofNat]
  refine ⟨hK (Real.cos r) hcos_bd,
    by simpa only [mul_neg, ← sub_eq_add_neg] using hK (-Real.cos r) (by simpa using hcos_bd),
    hK (Real.sin r) hsin_bd,
    by simpa only [mul_neg, ← sub_eq_add_neg] using hK (-Real.sin r) (by simpa using hsin_bd),
    ?_, ?_, ?_, ?_⟩
  · rw [hP_eval]; norm_num [pBcos]
    have hpoly : |(b0 + 2 * b1 - 26524 / 10000) + (8429 / 10000 - b1) * r ^ 2 +
        (b1 / 12 - 702 / 10000) * r ^ 4| ≤ 2 / 10000 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hr0 2, pow_nonneg hr0 4]
    have htri := abs_add_le (2 * b1 * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24)))
      ((b0 + 2 * b1 - 26524 / 10000) + (8429 / 10000 - b1) * r ^ 2 +
        (b1 / 12 - 702 / 10000) * r ^ 4)
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * b1)] at htri
    refine (le_of_eq (congrArg abs (by ring : _ =
      2 * b1 * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24)) +
        ((b0 + 2 * b1 - 26524 / 10000) + (8429 / 10000 - b1) * r ^ 2 +
          (b1 / 12 - 702 / 10000) * r ^ 4)))).trans ?_
    linarith
  · rw [hP_eval]; norm_num [pAcos]
    have hpoly : |(b0 - 2 * b1 + 7191 / 10000) + (b1 - 8429 / 10000) * r ^ 2 +
        (702 / 10000 - b1 / 12) * r ^ 4| ≤ 2 / 10000 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hr0 2, pow_nonneg hr0 4]
    have htri := abs_add_le (-(2 * b1 * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24))))
      ((b0 - 2 * b1 + 7191 / 10000) + (b1 - 8429 / 10000) * r ^ 2 +
        (702 / 10000 - b1 / 12) * r ^ 4)
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 * b1)] at htri
    refine (le_of_eq (congrArg abs (by ring : _ =
      -(2 * b1 * (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24))) +
        ((b0 - 2 * b1 + 7191 / 10000) + (b1 - 8429 / 10000) * r ^ 2 +
          (702 / 10000 - b1 / 12) * r ^ 4)))).trans ?_
    linarith
  · rw [hP_eval]; norm_num [pBsin]
    have hpoly : |(b0 - 9666 / 10000) + (2 * b1 - 16857 / 10000) * r +
        (2810 / 10000 - b1 / 3) * r ^ 3 + (b1 / 60 - 140 / 10000) * r ^ 5| ≤ 3 / 10000 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hr0 3, pow_nonneg hr0 5]
    have htri := abs_add_le (2 * b1 * (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)))
      ((b0 - 9666 / 10000) + (2 * b1 - 16857 / 10000) * r +
        (2810 / 10000 - b1 / 3) * r ^ 3 + (b1 / 60 - 140 / 10000) * r ^ 5)
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * b1)] at htri
    refine (le_of_eq (congrArg abs (by ring : _ =
      2 * b1 * (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120)) +
        ((b0 - 9666 / 10000) + (2 * b1 - 16857 / 10000) * r +
          (2810 / 10000 - b1 / 3) * r ^ 3 + (b1 / 60 - 140 / 10000) * r ^ 5)))).trans ?_
    linarith
  · rw [hP_eval]; norm_num [pAsin]
    have hpoly : |(b0 - 9666 / 10000) + (16857 / 10000 - 2 * b1) * r +
        (b1 / 3 - 2810 / 10000) * r ^ 3 + (140 / 10000 - b1 / 60) * r ^ 5| ≤ 3 / 10000 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hr0 3, pow_nonneg hr0 5]
    have htri := abs_add_le (-(2 * b1 * (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120))))
      ((b0 - 9666 / 10000) + (16857 / 10000 - 2 * b1) * r +
        (b1 / 3 - 2810 / 10000) * r ^ 3 + (140 / 10000 - b1 / 60) * r ^ 5)
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 2 * b1)] at htri
    refine (le_of_eq (congrArg abs (by ring : _ =
      -(2 * b1 * (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120))) +
        ((b0 - 9666 / 10000) + (16857 / 10000 - 2 * b1) * r +
          (b1 / 3 - 2810 / 10000) * r ^ 3 + (140 / 10000 - b1 / 60) * r ^ 5)))).trans ?_
    linarith

private theorem cert_mul_add {x₁ x₂ y₁ y₂ a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ lo hi : ℝ}
    (hx₁ : a₁ ≤ x₁ ∧ x₁ ≤ b₁) (hy₁ : c₁ ≤ y₁ ∧ y₁ ≤ d₁)
    (hx₂ : a₂ ≤ x₂ ∧ x₂ ≤ b₂) (hy₂ : c₂ ≤ y₂ ∧ y₂ ≤ d₂)
    (hlo : lo ≤ min (min (a₁ * c₁) (a₁ * d₁)) (min (b₁ * c₁) (b₁ * d₁)) +
      min (min (a₂ * c₂) (a₂ * d₂)) (min (b₂ * c₂) (b₂ * d₂)))
    (hhi : max (max (a₁ * c₁) (a₁ * d₁)) (max (b₁ * c₁) (b₁ * d₁)) +
      max (max (a₂ * c₂) (a₂ * d₂)) (max (b₂ * c₂) (b₂ * d₂)) ≤ hi) :
    lo ≤ x₁ * y₁ + x₂ * y₂ ∧ x₁ * y₁ + x₂ * y₂ ≤ hi := by
  have hm {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
      min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
      rcases le_total 0 y with h | h
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 h),
          le_trans (mul_le_mul_of_nonneg_right hx.2 h) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 h),
          le_trans (mul_le_mul_of_nonpos_right hx.1 h) (le_max_left _ _)⟩
    have h2 (u : ℝ) : min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
      rcases le_total 0 u with h | h
      · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h),
          le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h),
          le_trans (mul_le_mul_of_nonpos_left hy.1 h) (le_max_left _ _)⟩
    exact ⟨le_trans (min_le_min (h2 a).1 (h2 b).1) h1.1,
      le_trans h1.2 (max_le_max (h2 a).2 (h2 b).2)⟩
  have p1 := hm hx₁ hy₁
  have p2 := hm hx₂ hy₂
  exact ⟨by linarith, by linarith⟩

/-- For `(β₀, β₁) = (4π / 13, 11π / 41)`, the Paul-trap propagator
`U = paulPropagator (4π / 13) (11π / 41)` over `[π / 2, 5π / 2]` satisfies `U.det = 1`,
`U 0 0 < -1 / 4`, `U 0 1 < -9 / 5`, `19 / 20 < U 1 0`, and `79 / 20 < U 1 1`; hence
`(4π / 13, 11π / 41)` lies outside `paulUpperOffDiagZeroSet`, `paulLowerOffDiagZeroSet`, and
`paulPureSqueezingSet`, and `U ≠ Matrix.diagonal ![227 / 1000, 4394 / 1000]`. -/
theorem erratum3b_paul_eq9_parameter_discrepancy :
    let b0 := 4 * Real.pi / 13
    let b1 := 11 * Real.pi / 41
    let U := paulPropagator b0 b1
    U.det = 1 ∧
      U 0 0 < -1 / 4 ∧ U 0 1 < -9 / 5 ∧ 19 / 20 < U 1 0 ∧ 79 / 20 < U 1 1 ∧
      1 < |U 0 1| ∧ 1 / 2 < |U 1 0| ∧
      (b0, b1) ∉ paulUpperOffDiagZeroSet ∧
      (b0, b1) ∉ paulLowerOffDiagZeroSet ∧
      (b0, b1) ∉ paulPureSqueezingSet ∧
      U ≠ Matrix.diagonal ![227 / 1000, 4394 / 1000] := by
  intro b0 b1 U
  have hdet : U.det = 1 := det_paulPropagator b0 b1
  set YBc := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 + 2 * b1 * Real.cos r))
    (Real.pi / 4)
  set YBs := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 + 2 * b1 * Real.sin r))
    (Real.pi / 4)
  set YAc := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 - 2 * b1 * Real.cos r))
    (Real.pi / 4)
  set YAs := dysonSeriesLeft (Matrix.hillCompanionMatrix (fun r ↦ b0 - 2 * b1 * Real.sin r))
    (Real.pi / 4)
  have hdec : U = (swapDiag YBs * YBc * swapDiag (swapDiag YBs * YBc)) *
      (swapDiag YAs * YAc * swapDiag (swapDiag YAs * YAc)) :=
    paul_propagator_decomposition b0 b1
  have hBc0 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).1)
    pBcos (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.1) cBcos0 0
    (by decide) (by decide) 56 147 157 (-752) (-742) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBc1 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).1)
    pBcos (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.1) cBcos1 1
    (by decide) (by decide) 61 294 305 169 180 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAc0 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.1)
    pAcos (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.1) cAcos0 0
    (by decide) (by decide) 31 598 604 225 231 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAc1 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.1)
    pAcos (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.1) cAcos1 1
    (by decide) (by decide) 27 413 419 571 577 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBs0 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.2.1)
    pBsin (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.2.1) cBsin0 0
    (by decide) (by decide) 54 296 306 (-537) (-527) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBs1 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.2.1)
    pBsin (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.2.1) cBsin1 1
    (by decide) (by decide) 59 326 336 240 251 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAs0 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.1)
    pAsin (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.2.2) cAsin0 0
    (by decide) (by decide) 54 413 423 (-136) (-126) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAs1 := hill_col_cert_int (by fun_prop) (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.1)
    pAsin (fun r hr ↦ (paul_potential_bounds r hr).2.2.2.2.2.2.2) cAsin1 1
    (by decide) (by decide) 59 374 385 474 484 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  set B := swapDiag YBs * YBc
  set A := swapDiag YAs * YAc
  set U2 := B * swapDiag B
  set U1 := A * swapDiag A
  have hB00 : (-87 / 100 : ℝ) ≤ B 0 0 ∧ B 0 0 ≤ -161 / 200 := by
    simpa [B, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hBs1.2.2.1, hBs1.2.2.2⟩ ⟨hBc0.1, hBc0.2.1⟩
        ⟨hBs1.1, hBs1.2.1⟩ ⟨hBc0.2.2.1, hBc0.2.2.2⟩ (by norm_num) (by norm_num)
  have hB01 : (1 / 2 : ℝ) ≤ B 0 1 ∧ B 0 1 ≤ 11 / 20 := by
    simpa [B, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hBs1.2.2.1, hBs1.2.2.2⟩ ⟨hBc1.1, hBc1.2.1⟩
        ⟨hBs1.1, hBs1.2.1⟩ ⟨hBc1.2.2.1, hBc1.2.2.2⟩ (by norm_num) (by norm_num)
  have hB10 : (-63 / 50 : ℝ) ≤ B 1 0 ∧ B 1 0 ≤ -237 / 200 := by
    simpa [B, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hBs0.2.2.1, hBs0.2.2.2⟩ ⟨hBc0.1, hBc0.2.1⟩
        ⟨hBs0.1, hBs0.2.1⟩ ⟨hBc0.2.2.1, hBc0.2.2.2⟩ (by norm_num) (by norm_num)
  have hB11 : (-23 / 50 : ℝ) ≤ B 1 1 ∧ B 1 1 ≤ -79 / 200 := by
    simpa [B, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hBs0.2.2.1, hBs0.2.2.2⟩ ⟨hBc1.1, hBc1.2.1⟩
        ⟨hBs0.1, hBs0.2.1⟩ ⟨hBc1.2.2.1, hBc1.2.2.2⟩ (by norm_num) (by norm_num)
  have hA00 : (147 / 100 : ℝ) ≤ A 0 0 ∧ A 0 0 ≤ 153 / 100 := by
    simpa [A, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hAs1.2.2.1, hAs1.2.2.2⟩ ⟨hAc0.1, hAc0.2.1⟩
        ⟨hAs1.1, hAs1.2.1⟩ ⟨hAc0.2.2.1, hAc0.2.2.2⟩ (by norm_num) (by norm_num)
  have hA01 : (327 / 200 : ℝ) ≤ A 0 1 ∧ A 0 1 ≤ 17 / 10 := by
    simpa [A, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hAs1.2.2.1, hAs1.2.2.2⟩ ⟨hAc1.1, hAc1.2.1⟩
        ⟨hAs1.1, hAs1.2.1⟩ ⟨hAc1.2.2.1, hAc1.2.2.2⟩ (by norm_num) (by norm_num)
  have hA10 : (1 / 25 : ℝ) ≤ A 1 0 ∧ A 1 0 ≤ 9 / 100 := by
    simpa [A, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hAs0.2.2.1, hAs0.2.2.2⟩ ⟨hAc0.1, hAc0.2.1⟩
        ⟨hAs0.1, hAs0.2.1⟩ ⟨hAc0.2.2.1, hAc0.2.2.2⟩ (by norm_num) (by norm_num)
  have hA11 : (143 / 200 : ℝ) ≤ A 1 1 ∧ A 1 1 ≤ 77 / 100 := by
    simpa [A, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add ⟨hAs0.2.2.1, hAs0.2.2.2⟩ ⟨hAc1.1, hAc1.2.1⟩
        ⟨hAs0.1, hAs0.2.1⟩ ⟨hAc1.2.2.1, hAc1.2.2.2⟩ (by norm_num) (by norm_num)
  have hU1_00 : (111 / 100 : ℝ) ≤ U1 0 0 ∧ U1 0 0 ≤ 67 / 50 := by
    simpa [U1, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hA00 hA11 hA01 hA10 (by norm_num) (by norm_num)
  have hU1_01 : (24 / 5 : ℝ) ≤ U1 0 1 ∧ U1 0 1 ≤ 521 / 100 := by
    simpa [U1, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hA00 hA01 hA01 hA00 (by norm_num) (by norm_num)
  have hU1_10 : (1 / 20 : ℝ) ≤ U1 1 0 ∧ U1 1 0 ≤ 7 / 50 := by
    simpa [U1, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hA10 hA11 hA11 hA10 (by norm_num) (by norm_num)
  have hU1_11 : (111 / 100 : ℝ) ≤ U1 1 1 ∧ U1 1 1 ≤ 67 / 50 := by
    simpa [U1, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hA10 hA01 hA11 hA00 (by norm_num) (by norm_num)
  have hU2_00 : (-19 / 50 : ℝ) ≤ U2 0 0 ∧ U2 0 0 ≤ -192 / 1000 := by
    simpa [U2, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hB00 hB11 hB01 hB10 (by norm_num) (by norm_num)
  have hU2_01 : (-24 / 25 : ℝ) ≤ U2 0 1 ∧ U2 0 1 ≤ -4 / 5 := by
    simpa [U2, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hB00 hB01 hB01 hB00 (by norm_num) (by norm_num)
  have hU2_10 : (93 / 100 : ℝ) ≤ U2 1 0 ∧ U2 1 0 ≤ 29 / 25 := by
    simpa [U2, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hB10 hB11 hB11 hB10 (by norm_num) (by norm_num)
  have hU2_11 : (-19 / 50 : ℝ) ≤ U2 1 1 ∧ U2 1 1 ≤ -19 / 100 := by
    simpa [U2, swapDiag, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hB10 hB01 hB11 hB00 (by norm_num) (by norm_num)
  have hU00 : (-65 / 100 : ℝ) ≤ U 0 0 ∧ U 0 0 ≤ -2509 / 10000 := by
    rw [hdec]
    simpa [U2, U1, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hU2_00 hU1_00 hU2_01 hU1_10 (by norm_num) (by norm_num)
  have hU01 : (-33 / 10 : ℝ) ≤ U 0 1 ∧ U 0 1 ≤ -1809 / 1000 := by
    rw [hdec]
    simpa [U2, U1, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hU2_00 hU1_01 hU2_01 hU1_11 (by norm_num) (by norm_num)
  have hU10 : (9791 / 10000 : ℝ) ≤ U 1 0 ∧ U 1 0 ≤ 16 / 10 := by
    rw [hdec]
    simpa [U2, U1, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hU2_10 hU1_00 hU2_11 hU1_10 (by norm_num) (by norm_num)
  have hU11 : (39548 / 10000 : ℝ) ≤ U 1 1 ∧ U 1 1 ≤ 59 / 10 := by
    rw [hdec]
    simpa [U2, U1, Matrix.mul_apply, Fin.sum_univ_two] using
      cert_mul_add hU2_10 hU1_01 hU2_11 hU1_11 (by norm_num) (by norm_num)
  have hnot_up : (b0, b1) ∉ paulUpperOffDiagZeroSet := fun h ↦ by
    rw [mem_paulUpperOffDiagZeroSet_iff] at h
    linarith [hU01.2]
  have hnot_lo : (b0, b1) ∉ paulLowerOffDiagZeroSet := fun h ↦ by
    rw [mem_paulLowerOffDiagZeroSet_iff] at h
    linarith [hU10.1]
  have hnot_pure : (b0, b1) ∉ paulPureSqueezingSet := fun h ↦
    hnot_up ((mem_paulUpperOffDiagZeroSet_iff _).2 ((mem_paulPureSqueezingSet_iff _).1 h).1)
  have hne : U ≠ Matrix.diagonal ![227 / 1000, 4394 / 1000] := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp at h00
    linarith [hU00.2]
  exact ⟨hdet, by linarith [hU00.2], by linarith [hU01.2], by linarith [hU10.1],
    by linarith [hU11.1], by rw [abs_of_neg (by linarith [hU01.2])]; linarith [hU01.2],
    by rw [abs_of_pos (by linarith [hU10.1])]; linarith [hU10.1],
    hnot_up, hnot_lo, hnot_pure, hne⟩

end PaulTrapCert

end

end Papers.arxiv_2406_06529

end
