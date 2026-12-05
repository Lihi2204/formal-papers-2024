module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.NumericalPicard
public import Papers.arxiv_2406_18793.NumericalTaylor

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Crank–Nicolson Consistency and Truncation Error Bound (`arXiv:2406.18793`)

Grid sampling (`sampleGrid`), interior Crank–Nicolson truncation residual (`cnInteriorResidual`),
joint space-time regularity `IsC2TimeC5SpaceOn`, and `O(Δt + Δx²)` mesh-`L²` truncation
consistency bounds on interior nodes (`crankNicolson_truncation_meshL2Sq_bound` and
`crankNicolson_truncation_meshL2Sq_bound_homog`), verified under standard Lean axioms. Full-grid
`cnFullResidual` bounds under order-`4` endpoint vanishing and boundary-node counterexamples reside
in `NumericalFullConvergence` and `NumericalFullErrata`.
-/

public section
namespace Papers.arxiv_2406_18793
open Set
open scoped ContDiff

section CrankNicolsonConvergence

/-- Grid sampling `(g(j Δx))_j` of a continuous spatial profile on `Fin (M + 1)`. -/
def sampleGrid (M : ℕ) (dxStep : ℝ) (g : ℝ → ℂ) : Fin (M + 1) → ℂ :=
  fun j : Fin (M + 1) ↦ g ((j : ℕ) * dxStep)
theorem sampleGrid_def (M : ℕ) (dxStep : ℝ) (g : ℝ → ℂ) :
    sampleGrid M dxStep g = fun j : Fin (M + 1) ↦ g ((j : ℕ) * dxStep) := by rfl
@[simp, grind =] theorem sampleGrid_apply (M : ℕ) (dxStep : ℝ) (g : ℝ → ℂ) (j : Fin (M + 1)) :
    sampleGrid M dxStep g j = g ((j : ℕ) * dxStep) := by rfl

/-- Interior Crank–Nicolson truncation residual supported on `2 ≤ k` and `k + 2 ≤ M`. -/
noncomputable def cnInteriorResidual (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : ℂ :=
  if 2 ≤ (k : ℕ) ∧ (k : ℕ) + 2 ≤ M then
    let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
    let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
    let uMid := midpointVec uNext uCurr
    let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
      (sampleGrid M dxStep (fun x ↦ J x t))
    Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
      Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
      (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
      coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
      cubicVec uMid k - Complex.I * JMid k
  else 0
theorem cnInteriorResidual_def (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : cnInteriorResidual α β M dxStep dtStep χ γ t u J k =
      if 2 ≤ (k : ℕ) ∧ (k : ℕ) + 2 ≤ M then
        let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
        let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
        let uMid := midpointVec uNext uCurr
        let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
          (sampleGrid M dxStep (fun x ↦ J x t))
        Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
          Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
          (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
          coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
          cubicVec uMid k - Complex.I * JMid k
      else 0 := by rfl
@[simp, grind =] theorem cnInteriorResidual_apply (α β : ℝ → ℝ) (M : ℕ) (dxStep dtStep χ γ t : ℝ)
    (u J : ℝ → ℝ → ℂ) (k : Fin (M + 1)) : cnInteriorResidual α β M dxStep dtStep χ γ t u J k =
      if 2 ≤ (k : ℕ) ∧ (k : ℕ) + 2 ≤ M then
        let uCurr := sampleGrid M dxStep (fun x ↦ u x t)
        let uNext := sampleGrid M dxStep (fun x ↦ u x (t + dtStep))
        let uMid := midpointVec uNext uCurr
        let JMid := midpointVec (sampleGrid M dxStep (fun x ↦ J x (t + dtStep)))
          (sampleGrid M dxStep (fun x ↦ J x t))
        Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
          Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird dxStep uMid k +
          (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond dxStep uMid k +
          coeffI α β ((k : ℕ) * dxStep) t * fdCenter dxStep uCurr k -
          cubicVec uMid k - Complex.I * JMid k
      else 0 := by rfl

/-- Regularity on `[0, 1] × [0, T]` (`C²` in time and `C⁵` in space, with jointly continuous
derivatives on the compact rectangle) for `O(Δt + Δx²)` Crank–Nicolson consistency. -/
def IsC2TimeC5SpaceOn (u : ℝ → ℝ → ℂ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun τ ↦ u p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxx u p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxxx u p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 3 (fun y ↦ u y p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 4 (fun y ↦ u y p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 5 (fun y ↦ u y p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, ContDiffOn ℝ 5 (fun x ↦ u x s) (Icc 0 1)) ∧
    (∀ x ∈ Icc 0 1, ContDiffOn ℝ 2 (fun s ↦ u x s) (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ u x τ) (dt u x s) s) ∧
      ContDiffOn ℝ 1 (fun s ↦ dxx u x s) (Icc 0 T) ∧
      ContDiffOn ℝ 1 (fun s ↦ dxxx u x s) (Icc 0 T))
theorem isC2TimeC5SpaceOn_def (u : ℝ → ℝ → ℂ) (T : ℝ) : IsC2TimeC5SpaceOn u T =
    (ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun τ ↦ u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxx u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxxx u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 3 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 4 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 5 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, ContDiffOn ℝ 5 (fun x ↦ u x s) (Icc 0 1)) ∧
      (∀ x ∈ Icc 0 1, ContDiffOn ℝ 2 (fun s ↦ u x s) (Icc 0 T) ∧
        (∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ u x τ) (dt u x s) s) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxx u x s) (Icc 0 T) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxxx u x s) (Icc 0 T))) := by rfl
@[simp, grind =] theorem isC2TimeC5SpaceOn_iff {u : ℝ → ℝ → ℂ} {T : ℝ} : IsC2TimeC5SpaceOn u T ↔
    ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (Function.uncurry (dt u)) (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 2 (fun τ ↦ u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxx u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ dxxx u p.1 τ) (Icc 0 T) p.2)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 3 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 4 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivWithin 5 (fun y ↦ u y p.2) (Icc 0 1) p.1)
        (Icc 0 1 ×ˢ Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, ContDiffOn ℝ 5 (fun x ↦ u x s) (Icc 0 1)) ∧
      (∀ x ∈ Icc 0 1, ContDiffOn ℝ 2 (fun s ↦ u x s) (Icc 0 T) ∧
        (∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ u x τ) (dt u x s) s) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxx u x s) (Icc 0 T) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxxx u x s) (Icc 0 T)) := by rfl

/-- The zero profile satisfies `IsC2TimeC5SpaceOn 0 T`. -/
theorem isC2TimeC5SpaceOn_zero (T : ℝ) : IsC2TimeC5SpaceOn (fun _ _ ↦ 0) T := by
  have hdxx : dxx (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; rw [dxx_eq_deriv_dx]; simp
  have hdxxx : dxxx (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; rw [dxxx_eq_deriv_dxx, hdxx]; simp
  have hdt : dt (fun _ _ ↦ 0) = fun _ _ ↦ 0 := by ext; simp
  refine ⟨continuousOn_const, by rw [hdt]; exact continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ contDiffOn_const, fun _ _ ↦ ⟨contDiffOn_const,
      fun _ _ ↦ by simpa [hdt] using hasDerivAt_const _ (0 : ℂ),
      by rw [hdxx]; exact contDiffOn_const, by rw [hdxxx]; exact contDiffOn_const⟩⟩
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))
  · rw [hdxx]; simp [continuousOn_const]
  · rw [hdxxx]; simp [continuousOn_const]
  · simpa [iteratedDerivWithin_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))
  · simpa [iteratedDerivWithin_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))
  · simpa [iteratedDerivWithin_const] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T))

/-- Invariance of `iteratedDerivWithin` under subset inclusion on `UniqueDiffOn` intervals. -/
theorem iteratedDerivWithin_Icc_subset {g : ℝ → ℂ} {s t : Set ℝ} {n : ℕ} {x : ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hg : ContDiffOn ℝ n g t)
    (hx : x ∈ s) : iteratedDerivWithin n g s x = iteratedDerivWithin n g t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht hg hx]

/-- Evaluation of `zeroExtendVec (sampleGrid M h g)` at in-range shifted indices `k + δ`. -/
theorem zeroExtendVec_sampleGrid_shift (h : ℝ) (g : ℝ → ℂ) {M : ℕ} (k : Fin (M + 1))
    {δ : ℤ} (hk_lo : 0 ≤ (k : ℤ) + δ) (hk_hi : (k : ℤ) + δ ≤ M) :
    zeroExtendVec (sampleGrid M h g) ((k : ℤ) + δ) = g (((k : ℕ) : ℝ) * h + (δ : ℝ) * h) := by
  rw [zeroExtendVec_apply]; split_ifs with hm
  · simp only [sampleGrid_apply]
    have hnat : (((((k : ℤ) + δ).toNat : ℕ) : ℝ)) = ((k : ℕ) : ℝ) + (δ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_lo
    rw [hnat]; ring_nf
  · exfalso; exact hm ⟨hk_lo, hk_hi⟩

private lemma fdThird_sampleGrid_eq_fdThirdFun (h : ℝ) (g : ℝ → ℂ) {M : ℕ} (k : Fin (M + 1))
    (hk2 : 2 ≤ (k : ℕ)) (hkM : (k : ℕ) + 2 ≤ M) :
    fdThird h (sampleGrid M h g) k = fdThirdFun h g ((k : ℕ) * h) := by
  simp only [fdThird_apply, fdThirdFun_apply,
    zeroExtendVec_sampleGrid_shift h g k (δ := 2) (by omega) (by omega),
    zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
    show ((k : ℤ) - 1) = (k : ℤ) + (-1) by omega,
    show ((k : ℤ) - 2) = (k : ℤ) + (-2) by omega,
    zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega),
    zeroExtendVec_sampleGrid_shift h g k (δ := -2) (by omega) (by omega)]
  push_cast; ring_nf

private lemma fdSecond_sampleGrid_eq_fdSecondFun (h : ℝ) (g : ℝ → ℂ) {M : ℕ} (k : Fin (M + 1))
    (hk1 : 1 ≤ (k : ℕ)) (hkM : (k : ℕ) + 1 ≤ M) :
    fdSecond h (sampleGrid M h g) k = fdSecondFun h g ((k : ℕ) * h) := by
  simp only [fdSecond_apply, fdSecondFun_apply, zeroExtendVec_coe, sampleGrid_apply,
    zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
    show ((k : ℤ) - 1) = (k : ℤ) + (-1) by omega,
    zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega)]
  push_cast; ring_nf

private lemma fdCenter_sampleGrid_eq_fdCenterFun (h : ℝ) (g : ℝ → ℂ) {M : ℕ} (k : Fin (M + 1))
    (hk1 : 1 ≤ (k : ℕ)) (hkM : (k : ℕ) + 1 ≤ M) :
    fdCenter h (sampleGrid M h g) k = fdCenterFun h g ((k : ℕ) * h) := by
  simp only [fdCenter_apply, fdCenterFun_apply, fdPlus_apply, fdMinus_apply, zeroExtendVec_coe,
    zeroExtendVec_sampleGrid_shift h g k (δ := 1) (by omega) (by omega),
    show ((k : ℤ) - 1) = (k : ℤ) + (-1) by omega,
    zeroExtendVec_sampleGrid_shift h g k (δ := -1) (by omega) (by omega)]
  push_cast; ring_nf

private lemma midpointVec_sampleGrid (M : ℕ) (h : ℝ) (f g : ℝ → ℂ) :
    midpointVec (sampleGrid M h f) (sampleGrid M h g) = sampleGrid M h (fun y ↦ (f y + g y) / 2) :=
  by ext j; simp only [midpointVec_apply, sampleGrid_apply]

/-- Local Lipschitz bound for the cubic nonlinearity `z ↦ |z|² z` on balls of radius `B`. -/
theorem norm_cubic_sub_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 3 * B ^ 2 * ‖a - b‖ := by
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + (((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b := by
    push_cast; ring
  rw [hid]
  calc _ ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖(((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq,
          abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + (‖a‖ + ‖b‖) * ‖a - b‖ * ‖b‖ := by
        gcongr; exact abs_norm_sub_norm_le a b
    _ = (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by ring
    _ ≤ 3 * B ^ 2 * ‖a - b‖ := by gcongr; nlinarith [norm_nonneg a, norm_nonneg b]

/-- Joint nonnegative upper bound combining eight uniform derivative bounds. -/
theorem le_sum_eight_max {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : ℝ}
    (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (h₃ : x₃ ≤ y₃)
    (h₄ : x₄ ≤ y₄) (h₅ : x₅ ≤ y₅) (h₆ : x₆ ≤ y₆) (h₇ : x₇ ≤ y₇) :
    let B := max 0 y₀ + max 0 y₁ + max 0 y₂ + max 0 y₃ +
      max 0 y₄ + max 0 y₅ + max 0 y₆ + max 0 y₇
    x₀ ≤ B ∧ x₁ ≤ B ∧ x₂ ≤ B ∧ x₃ ≤ B ∧ x₄ ≤ B ∧ x₅ ≤ B ∧ x₆ ≤ B ∧ x₇ ≤ B := by
  intro B
  have p₀ : 0 ≤ max 0 y₀ := le_max_left _ _; have m₀ : y₀ ≤ max 0 y₀ := le_max_right _ _
  have p₁ : 0 ≤ max 0 y₁ := le_max_left _ _; have m₁ : y₁ ≤ max 0 y₁ := le_max_right _ _
  have p₂ : 0 ≤ max 0 y₂ := le_max_left _ _; have m₂ : y₂ ≤ max 0 y₂ := le_max_right _ _
  have p₃ : 0 ≤ max 0 y₃ := le_max_left _ _; have m₃ : y₃ ≤ max 0 y₃ := le_max_right _ _
  have p₄ : 0 ≤ max 0 y₄ := le_max_left _ _; have m₄ : y₄ ≤ max 0 y₄ := le_max_right _ _
  have p₅ : 0 ≤ max 0 y₅ := le_max_left _ _; have m₅ : y₅ ≤ max 0 y₅ := le_max_right _ _
  have p₆ : 0 ≤ max 0 y₆ := le_max_left _ _; have m₆ : y₆ ≤ max 0 y₆ := le_max_right _ _
  have p₇ : 0 ≤ max 0 y₇ := le_max_left _ _; have m₇ : y₇ ≤ max 0 y₇ := le_max_right _ _
  exact ⟨h₀.trans (m₀.trans (by dsimp only [B]; linarith)),
    h₁.trans (m₁.trans (by dsimp only [B]; linarith)),
    h₂.trans (m₂.trans (by dsimp only [B]; linarith)),
    h₃.trans (m₃.trans (by dsimp only [B]; linarith)),
    h₄.trans (m₄.trans (by dsimp only [B]; linarith)),
    h₅.trans (m₅.trans (by dsimp only [B]; linarith)),
    h₆.trans (m₆.trans (by dsimp only [B]; linarith)),
    h₇.trans (m₇.trans (by dsimp only [B]; linarith))⟩

/-- Algebraic decomposition of the Crank–Nicolson truncation residual relative to `hnlsOp`. -/
theorem res_decomp_eq {α β : ℝ → ℝ} {γ χ : ℝ} {u J : ℝ → ℝ → ℂ} {M : ℕ}
    (h dtStep t : ℝ) (k : Fin (M + 1))
    (hpde : hnlsOp α β γ χ u ((k : ℕ) * h) t = Complex.I * J ((k : ℕ) * h) t) :
    let uCurr := sampleGrid M h (fun x ↦ u x t)
    let uNext := sampleGrid M h (fun x ↦ u x (t + dtStep))
    let uMid := midpointVec uNext uCurr
    let JMid := midpointVec (sampleGrid M h (fun x ↦ J x (t + dtStep)))
      (sampleGrid M h (fun x ↦ J x t))
    let xk : ℝ := (k : ℕ) * h
    Complex.I * ((uNext k - uCurr k) / (dtStep : ℂ)) +
        Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * fdThird h uMid k +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * fdSecond h uMid k +
        coeffI α β xk t * fdCenter h uCurr k - cubicVec uMid k - Complex.I * JMid k =
      Complex.I * ((u xk (t + dtStep) - u xk t) / (dtStep : ℂ) - dt u xk t) +
      Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) *
        (fdThird h uMid k - dxxx u xk t) +
      (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * (fdSecond h uMid k - dxx u xk t) +
      coeffI α β xk t * (fdCenter h uCurr k - dx u xk t) -
      (((‖(u xk (t + dtStep) + u xk t) / 2‖ ^ 2 : ℝ) : ℂ) *
          ((u xk (t + dtStep) + u xk t) / 2) - ((‖u xk t‖ ^ 2 : ℝ) : ℂ) * u xk t) -
      Complex.I * ((J xk (t + dtStep) + J xk t) / 2 - J xk t) := by
  intro uCurr uNext uMid JMid xk
  have h0 : hnlsOp α β γ χ u xk t - Complex.I * J xk t = 0 := sub_eq_zero.2 hpde
  simp only [uCurr, uNext, uMid, JMid, sampleGrid_apply, midpointVec_apply, cubicVec_apply]
  simp only [hnlsOp_apply, coeffB_apply, coeffC_apply] at h0
  dsimp only [xk] at h0 ⊢
  linear_combination h0

/-- Triangle-inequality norm bound for the Crank–Nicolson truncation residual decomposition. -/
theorem res_decomp_norm_le {α β : ℝ → ℝ} {γ χ t xk : ℝ} (a b c d e f : ℂ) :
    ‖Complex.I * a +
        Complex.I * (χ : ℂ) * (((widthInv α β t) ^ 3 : ℝ) : ℂ) * b +
        (γ : ℂ) * (((widthInv α β t) ^ 2 : ℝ) : ℂ) * c +
        coeffI α β xk t * d - e - Complex.I * f‖ ≤
      ‖a‖ + |χ| * |widthInv α β t| ^ 3 * ‖b‖ + |γ| * |widthInv α β t| ^ 2 * ‖c‖ +
        |coeffL α β xk t| * ‖d‖ + ‖e‖ + ‖f‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]; gcongr
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
    (by rw [norm_mul, norm_coeffI]))
  refine add_le_add ((norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul, Complex.norm_I, one_mul]) ?_)) ?_
  · simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact le_rfl
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]; exact le_rfl

private lemma pointwise_res_norm_le {α β : ℝ → ℝ} {γ χ T B BJ Cw Cα Cβ : ℝ}
    {u J : ℝ → ℝ → ℂ} (hT : 0 < T) (hB0 : 0 ≤ B) (hBJ0 : 0 ≤ BJ) (hCw0 : 0 ≤ Cw)
    (hCα0 : 0 ≤ Cα) (hCβ0 : 0 ≤ Cβ)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      ‖u x s‖ ≤ B ∧ ‖derivWithin (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 2 (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 3 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 4 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 5 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B)
    (hu_reg : (∀ s ∈ Icc 0 T, ContDiffOn ℝ 5 (fun x ↦ u x s) (Icc 0 1)) ∧
      ∀ x ∈ Icc 0 1, ContDiffOn ℝ 2 (fun s ↦ u x s) (Icc 0 T) ∧
        (∀ s ∈ Icc 0 T, HasDerivAt (fun τ ↦ u x τ) (dt u x s) s) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxx u x s) (Icc 0 T) ∧
        ContDiffOn ℝ 1 (fun s ↦ dxxx u x s) (Icc 0 T))
    (hJ : ∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T))
    (hJB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T,
      ‖derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2‖ ≤ BJ)
    (hCwB : ∀ τ ∈ Icc 0 T, |widthInv α β τ| ≤ Cw)
    (hCαB : ∀ τ ∈ Icc 0 T, |deriv α τ| ≤ Cα)
    (hCβB : ∀ τ ∈ Icc 0 T, |deriv β τ| ≤ Cβ)
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = Complex.I * J x s)
    {M : ℕ} (hM : 4 ≤ M) {t dtStep : ℝ} (ht0 : 0 ≤ t) (hdt : 0 < dtStep) (hT_le : t + dtStep ≤ T)
    (k : Fin (M + 1)) :
    let h := 1 / (M : ℝ)
    let C₀ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2 + B / 4) +
      |γ| * Cw ^ 2 * (B / 2 + B / 12) + (Cα + (Cβ + Cα)) * Cw * (B / 6) + BJ / 2
    ‖cnInteriorResidual α β M h dtStep χ γ t u J k‖ ≤ C₀ * (dtStep + h ^ 2) := by
  intro h C₀
  have hC₀0 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  rw [cnInteriorResidual_apply]; split_ifs with hk
  · have hk2 : 2 ≤ (k : ℕ) := hk.1; have hkM : (k : ℕ) + 2 ≤ M := hk.2
    have hMpos : (0 : ℝ) < M := by positivity
    have hh_pos : 0 < h := one_div_pos.2 hMpos
    have hM_le : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
    have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
    have ht1_mem : t + dtStep ∈ Icc 0 T := ⟨by linarith, hT_le⟩
    have hIcc_t : Icc t (t + dtStep) ⊆ Icc 0 T := Icc_subset_Icc ht0 hT_le
    set xk : ℝ := (k : ℕ) * h
    have hlo : 0 ≤ xk - 2 * h := by
      have : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk2
      dsimp only [xk]; nlinarith [hh_pos]
    have hhi : xk + 2 * h ≤ 1 := by
      have : ((k : ℕ) : ℝ) + 2 ≤ M := by exact_mod_cast hkM
      dsimp only [xk]; nlinarith [hh_pos, hM_le]
    have hxk_sub : Icc (xk - 2 * h) (xk + 2 * h) ⊆ Icc 0 1 := Icc_subset_Icc hlo hhi
    have hxk1_sub : Icc (xk - h) (xk + h) ⊆ Icc 0 1 :=
      (Icc_subset_Icc (by linarith) (by linarith)).trans hxk_sub
    have hxk_mem : xk ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have htime : ‖(u xk (t + dtStep) - u xk t) / (dtStep : ℂ) - dt u xk t‖ ≤
        (B / 2) * dtStep := by
      simpa only [dt_apply] using
        norm_forwardDiff_sub_deriv_le hdt ((hu_reg.2 xk hxk_mem).1.mono hIcc_t)
        ((hu_reg.2 xk hxk_mem).2.1 t ht_mem).differentiableAt fun τ hτ ↦ by
        rw [iteratedDerivWithin_Icc_subset hIcc_t (uniqueDiffOn_Icc (by linarith))
          (uniqueDiffOn_Icc hT) (hu_reg.2 xk hxk_mem).1 hτ]
        exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.1
    have hu_mid : ‖(u xk (t + dtStep) + u xk t) / 2 - u xk t‖ ≤ (B / 2) * dtStep :=
      norm_midpoint_sub_left_le hdt.le (((hu_reg.2 xk hxk_mem).1.mono hIcc_t).of_le (by norm_num))
        fun τ hτ ↦ by
          rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
            (((hu_reg.2 xk hxk_mem).1.differentiableOn (by norm_num)) τ (hIcc_t hτ))]
          exact (hB xk hxk_mem τ (hIcc_t hτ)).2.1
    have hJ_mid : ‖(J xk (t + dtStep) + J xk t) / 2 - J xk t‖ ≤ (BJ / 2) * dtStep :=
      norm_midpoint_sub_left_le hdt.le ((hJ xk hxk_mem).mono hIcc_t) fun τ hτ ↦ by
        rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
          (((hJ xk hxk_mem).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
        exact hJB (xk, τ) ⟨hxk_mem, hIcc_t hτ⟩
    have hcub : ‖((‖(u xk (t + dtStep) + u xk t) / 2‖ ^ 2 : ℝ) : ℂ) *
          ((u xk (t + dtStep) + u xk t) / 2) - ((‖u xk t‖ ^ 2 : ℝ) : ℂ) * u xk t‖ ≤
        (3 * B ^ 2 / 2) * B * dtStep := by
      have hBm : ‖(u xk (t + dtStep) + u xk t) / 2‖ ≤ B := by
        rw [norm_div, Complex.norm_ofNat]
        calc _ ≤ (‖u xk (t + dtStep)‖ + ‖u xk t‖) / 2 := by gcongr; exact norm_add_le _ _
          _ ≤ B := by
              linarith [(hB xk hxk_mem (t + dtStep) ht1_mem).1, (hB xk hxk_mem t ht_mem).1]
      calc _ ≤ 3 * B ^ 2 * ‖(u xk (t + dtStep) + u xk t) / 2 - u xk t‖ :=
            norm_cubic_sub_le hBm (hB xk hxk_mem t ht_mem).1
        _ ≤ 3 * B ^ 2 * ((B / 2) * dtStep) := by gcongr
        _ = _ := by ring
    have hfd1 : ‖fdCenterFun h (fun y ↦ u y t) xk - dx u xk t‖ ≤ (B / 6) * h ^ 2 := by
      simpa only [dx_apply] using norm_fdCenterFun_sub_deriv_le hh_pos
        (((hu_reg.1 t ht_mem).mono hxk1_sub).of_le (by norm_num)) fun y hy ↦ by
        rw [iteratedDerivWithin_Icc_subset hxk1_sub (uniqueDiffOn_Icc (by linarith))
          (uniqueDiffOn_Icc zero_lt_one) ((hu_reg.1 t ht_mem).of_le (by norm_num)) hy]
        exact (hB y (hxk1_sub hy) t ht_mem).2.2.2.2.2.1
    have hfd2_s : ∀ s ∈ Icc t (t + dtStep),
        ‖fdSecondFun h (fun y ↦ u y s) xk - dxx u xk s‖ ≤ (B / 12) * h ^ 2 := fun s hs ↦ by
      simpa only [dxx_apply] using norm_fdSecondFun_sub_iteratedDeriv_two_le hh_pos
        (((hu_reg.1 s (hIcc_t hs)).mono hxk1_sub).of_le (by norm_num)) fun y hy ↦ by
        rw [iteratedDerivWithin_Icc_subset hxk1_sub (uniqueDiffOn_Icc (by linarith))
          (uniqueDiffOn_Icc zero_lt_one) ((hu_reg.1 s (hIcc_t hs)).of_le (by norm_num)) hy]
        exact (hB y (hxk1_sub hy) s (hIcc_t hs)).2.2.2.2.2.2.1
    have hfd3_s : ∀ s ∈ Icc t (t + dtStep),
        ‖fdThirdFun h (fun y ↦ u y s) xk - dxxx u xk s‖ ≤ (B / 4) * h ^ 2 := fun s hs ↦ by
      simpa only [dxxx_apply] using norm_fdThirdFun_sub_iteratedDeriv_three_le hh_pos
        ((hu_reg.1 s (hIcc_t hs)).mono hxk_sub) fun y hy ↦ by
        rw [iteratedDerivWithin_Icc_subset hxk_sub (uniqueDiffOn_Icc (by linarith))
          (uniqueDiffOn_Icc zero_lt_one) (hu_reg.1 s (hIcc_t hs)) hy]
        exact (hB y (hxk_sub hy) s (hIcc_t hs)).2.2.2.2.2.2.2
    have hdxx_t : ‖(dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t‖ ≤ (B / 2) * dtStep :=
      norm_midpoint_sub_left_le hdt.le ((hu_reg.2 xk hxk_mem).2.2.1.mono hIcc_t) fun τ hτ ↦ by
        rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
          ((((hu_reg.2 xk hxk_mem).2.2.1).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
        exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.2.1
    have hdxxx_t : ‖(dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t‖ ≤
        (B / 2) * dtStep :=
      norm_midpoint_sub_left_le hdt.le ((hu_reg.2 xk hxk_mem).2.2.2.mono hIcc_t) fun τ hτ ↦ by
        rw [derivWithin_subset hIcc_t (uniqueDiffOn_Icc (by linarith) τ hτ)
          ((((hu_reg.2 xk hxk_mem).2.2.2).differentiableOn (by norm_num)) τ (hIcc_t hτ))]
        exact (hB xk hxk_mem τ (hIcc_t hτ)).2.2.2.2.1
    have hfd2_mid : ‖fdSecond h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
          (sampleGrid M h (fun y ↦ u y t))) k - dxx u xk t‖ ≤
        (B / 2) * dtStep + (B / 12) * h ^ 2 := by
      rw [midpointVec_sampleGrid, fdSecond_sampleGrid_eq_fdSecondFun h _ k (by omega) (by omega),
        show fdSecondFun h (fun y ↦ (u y (t + dtStep) + u y t) / 2) xk - dxx u xk t =
          ((fdSecondFun h (fun y ↦ u y (t + dtStep)) xk - dxx u xk (t + dtStep)) +
            (fdSecondFun h (fun y ↦ u y t) xk - dxx u xk t)) / 2 +
            ((dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t) by
          simp only [fdSecondFun_apply]; ring]
      calc _ ≤ ‖((fdSecondFun h (fun y ↦ u y (t + dtStep)) xk - dxx u xk (t + dtStep)) +
              (fdSecondFun h (fun y ↦ u y t) xk - dxx u xk t)) / 2‖ +
            ‖(dxx u xk (t + dtStep) + dxx u xk t) / 2 - dxx u xk t‖ := norm_add_le _ _
        _ ≤ (‖fdSecondFun h (fun y ↦ u y (t + dtStep)) xk - dxx u xk (t + dtStep)‖ +
              ‖fdSecondFun h (fun y ↦ u y t) xk - dxx u xk t‖) / 2 + _ := by
            rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ ≤ ((B / 12) * h ^ 2 + (B / 12) * h ^ 2) / 2 + (B / 2) * dtStep := by
            gcongr; · exact hfd2_s (t + dtStep) ⟨by linarith, le_rfl⟩
            · exact hfd2_s t ⟨le_rfl, by linarith⟩
        _ = _ := by ring
    have hfd3_mid : ‖fdThird h (midpointVec (sampleGrid M h (fun y ↦ u y (t + dtStep)))
          (sampleGrid M h (fun y ↦ u y t))) k - dxxx u xk t‖ ≤
        (B / 2) * dtStep + (B / 4) * h ^ 2 := by
      rw [midpointVec_sampleGrid, fdThird_sampleGrid_eq_fdThirdFun h _ k hk2 hkM,
        show fdThirdFun h (fun y ↦ (u y (t + dtStep) + u y t) / 2) xk - dxxx u xk t =
          ((fdThirdFun h (fun y ↦ u y (t + dtStep)) xk - dxxx u xk (t + dtStep)) +
            (fdThirdFun h (fun y ↦ u y t) xk - dxxx u xk t)) / 2 +
            ((dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t) by
          simp only [fdThirdFun_apply]; ring]
      calc _ ≤ ‖((fdThirdFun h (fun y ↦ u y (t + dtStep)) xk - dxxx u xk (t + dtStep)) +
              (fdThirdFun h (fun y ↦ u y t) xk - dxxx u xk t)) / 2‖ +
            ‖(dxxx u xk (t + dtStep) + dxxx u xk t) / 2 - dxxx u xk t‖ := norm_add_le _ _
        _ ≤ (‖fdThirdFun h (fun y ↦ u y (t + dtStep)) xk - dxxx u xk (t + dtStep)‖ +
              ‖fdThirdFun h (fun y ↦ u y t) xk - dxxx u xk t‖) / 2 + _ := by
            rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
        _ ≤ ((B / 4) * h ^ 2 + (B / 4) * h ^ 2) / 2 + (B / 2) * dtStep := by
            gcongr; · exact hfd3_s (t + dtStep) ⟨by linarith, le_rfl⟩
            · exact hfd3_s t ⟨le_rfl, by linarith⟩
        _ = _ := by ring
    have hw_bd : |widthInv α β t| ≤ Cw := hCwB t ht_mem
    have hL_bd : |coeffL α β xk t| ≤ (Cα + (Cβ + Cα)) * Cw := by
      have hda : |deriv α t| ≤ Cα := hCαB t ht_mem
      have hdb : |deriv β t| ≤ Cβ := hCβB t ht_mem
      rw [coeffL_apply, show -deriv α t * widthInv α β t -
          xk * (deriv β t - deriv α t) * widthInv α β t =
          (-deriv α t - xk * (deriv β t - deriv α t)) * widthInv α β t by ring, abs_mul]
      refine mul_le_mul ?_ hw_bd (abs_nonneg _) (by positivity)
      calc _ ≤ |-deriv α t| + |xk * (deriv β t - deriv α t)| := abs_sub _ _
        _ = |deriv α t| + |xk| * |deriv β t - deriv α t| := by rw [abs_neg, abs_mul]
        _ ≤ Cα + 1 * (Cβ + Cα) := by
            gcongr; · rw [abs_of_nonneg hxk_mem.1]; exact hxk_mem.2
            · exact (abs_sub _ _).trans (add_le_add hdb hda)
        _ = _ := by ring
    rw [res_decomp_eq h dtStep t k (hpde xk hxk_mem t ht_mem),
      fdCenter_sampleGrid_eq_fdCenterFun h _ k (by omega) (by omega)]
    have htri := res_decomp_norm_le (α := α) (β := β) (γ := γ) (χ := χ) (t := t) (xk := xk)
      ((u xk (t + dtStep) - u xk t) / (dtStep : ℂ) - dt u xk t)
      (fdThird h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
        (sampleGrid M h (fun x ↦ u x t))) k - dxxx u xk t)
      (fdSecond h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
        (sampleGrid M h (fun x ↦ u x t))) k - dxx u xk t)
      (fdCenterFun h (fun y ↦ u y t) xk - dx u xk t)
      (((‖(u xk (t + dtStep) + u xk t) / 2‖ ^ 2 : ℝ) : ℂ) *
        ((u xk (t + dtStep) + u xk t) / 2) - ((‖u xk t‖ ^ 2 : ℝ) : ℂ) * u xk t)
      ((J xk (t + dtStep) + J xk t) / 2 - J xk t)
    have hterm1 : |χ| * |widthInv α β t| ^ 3 *
        ‖fdThird h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
          (sampleGrid M h (fun x ↦ u x t))) k - dxxx u xk t‖ ≤
        |χ| * Cw ^ 3 * ((B / 2) * dtStep + (B / 4) * h ^ 2) := by gcongr
    have hterm2 : |γ| * |widthInv α β t| ^ 2 *
        ‖fdSecond h (midpointVec (sampleGrid M h (fun x ↦ u x (t + dtStep)))
          (sampleGrid M h (fun x ↦ u x t))) k - dxx u xk t‖ ≤
        |γ| * Cw ^ 2 * ((B / 2) * dtStep + (B / 12) * h ^ 2) := by gcongr
    have hterm3 : |coeffL α β xk t| * ‖fdCenterFun h (fun y ↦ u y t) xk - dx u xk t‖ ≤
        (Cα + (Cβ + Cα)) * Cw * ((B / 6) * h ^ 2) := by gcongr
    set Adt : ℝ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2) +
      |γ| * Cw ^ 2 * (B / 2) + BJ / 2
    set Ah2 : ℝ := |χ| * Cw ^ 3 * (B / 4) + |γ| * Cw ^ 2 * (B / 12) +
      (Cα + (Cβ + Cα)) * Cw * (B / 6)
    have hAdt_le : Adt ≤ C₀ := by
      have p1 : 0 ≤ |χ| * Cw ^ 3 * (B / 4) := by positivity
      have p2 : 0 ≤ |γ| * Cw ^ 2 * (B / 12) := by positivity
      have p3 : 0 ≤ (Cα + (Cβ + Cα)) * Cw * (B / 6) := by positivity
      dsimp only [Adt, C₀]; linarith
    have hAh2_le : Ah2 ≤ C₀ := by
      have p1 : 0 ≤ (1 / 2 + 3 * B ^ 2 / 2) * B := by positivity
      have p2 : 0 ≤ |χ| * Cw ^ 3 * (B / 2) := by positivity
      have p3 : 0 ≤ |γ| * Cw ^ 2 * (B / 2) := by positivity
      have p4 : 0 ≤ BJ / 2 := by positivity
      dsimp only [Ah2, C₀]; linarith
    refine htri.trans (le_trans (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add htime hterm1) hterm2) hterm3) hcub) hJ_mid) ?_)
    have hsum_eq : (B / 2) * dtStep + |χ| * Cw ^ 3 * ((B / 2) * dtStep + (B / 4) * h ^ 2) +
        |γ| * Cw ^ 2 * ((B / 2) * dtStep + (B / 12) * h ^ 2) +
        (Cα + (Cβ + Cα)) * Cw * ((B / 6) * h ^ 2) + (3 * B ^ 2 / 2) * B * dtStep +
        (BJ / 2) * dtStep = Adt * dtStep + Ah2 * h ^ 2 := by dsimp only [Adt, Ah2]; ring
    rw [hsum_eq]
    calc Adt * dtStep + Ah2 * h ^ 2 ≤ C₀ * dtStep + C₀ * h ^ 2 := by gcongr
      _ = C₀ * (dtStep + h ^ 2) := by ring
  · simp only [norm_zero]; positivity

/-- Mesh-`L²` truncation bound implied by a uniform pointwise grid estimate. -/
theorem meshL2Sq_of_pointwise_le {M : ℕ} (hM : 4 ≤ M) {C₀ dtStep : ℝ} (hC₀ : 0 ≤ C₀)
    (hdt : 0 ≤ dtStep) {v : Fin (M + 1) → ℂ}
    (hpt : ∀ k : Fin (M + 1), ‖v k‖ ≤ C₀ * (dtStep + (1 / (M : ℝ)) ^ 2)) :
    Real.sqrt (meshL2Sq (1 / (M : ℝ)) v) ≤ 2 * C₀ * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  set h : ℝ := 1 / (M : ℝ)
  have hMpos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := one_div_pos.2 hMpos
  have hM_le : (M : ℝ) * h = 1 := mul_one_div_cancel hMpos.ne'
  have hL2 : discreteL2Sq v ≤ ((M + 1 : ℕ) : ℝ) * (C₀ * (dtStep + h ^ 2)) ^ 2 := by
    rw [discreteL2Sq_apply]
    calc _ ≤ ∑ _k : Fin (M + 1), (C₀ * (dtStep + h ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
      _ = _ := by simp
  have hM_mul : h * ((M + 1 : ℕ) : ℝ) ≤ 2 := by
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
    rw [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring, mul_add, mul_comm h (M : ℝ),
      hM_le, mul_one]
    have h1 : h ≤ 1 := by dsimp only [h]; rw [div_le_one hMpos]; linarith
    linarith
  have hsum_bd : meshL2Sq h v ≤ (2 * C₀ * (dtStep + h ^ 2)) ^ 2 := by
    calc meshL2Sq h v = h * discreteL2Sq v := meshL2Sq_apply _ _
      _ ≤ h * (((M + 1 : ℕ) : ℝ) * (C₀ * (dtStep + h ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 hh_pos.le
      _ = (h * ((M + 1 : ℕ) : ℝ)) * (C₀ * (dtStep + h ^ 2)) ^ 2 := by ring
      _ ≤ 2 * (C₀ * (dtStep + h ^ 2)) ^ 2 := mul_le_mul_of_nonneg_right hM_mul (sq_nonneg _)
      _ ≤ 4 * (C₀ * (dtStep + h ^ 2)) ^ 2 := by nlinarith [sq_nonneg (C₀ * (dtStep + h ^ 2))]
      _ = _ := by ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum_bd⟩

/-- Second-order in space, first-order in time (`O(Δt + Δx²)`) mesh-`L²` truncation residual
bound for the Crank–Nicolson scheme on `[0, 1] × [0, T]`. -/
theorem crankNicolson_truncation_meshL2Sq_bound {α β : ℝ → ℝ} {γ χ T : ℝ}
    {u J : ℝ → ℝ → ℂ} (hT : 0 < T)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0)
    (hu : IsC2TimeC5SpaceOn u T)
    (hJ : ∀ x ∈ Icc 0 1, ContDiffOn ℝ 1 (fun s ↦ J x s) (Icc 0 T))
    (hJc : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun τ ↦ J p.1 τ) (Icc 0 T) p.2)
      (Icc 0 1 ×ˢ Icc 0 T))
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = Complex.I * J x s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
      Real.sqrt (meshL2Sq (1 / (M : ℝ))
        (cnInteriorResidual α β M (1 / (M : ℝ)) dtStep χ γ t u J)) ≤
        C * (dtStep + (1 / (M : ℝ)) ^ 2) := by
  have hkrect : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hkrect.exists_bound_of_continuousOn hu.1
  obtain ⟨B_t, hB_t⟩ := hkrect.exists_bound_of_continuousOn hu.2.1
  obtain ⟨B_tt, hB_tt⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.1
  obtain ⟨B_txx, hB_txx⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.2.1
  obtain ⟨B_txxx, hB_txxx⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.2.2.1
  obtain ⟨B_3, hB_3⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.2.2.2.1
  obtain ⟨B_4, hB_4⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.2.2.2.2.1
  obtain ⟨B_5, hB_5⟩ := hkrect.exists_bound_of_continuousOn hu.2.2.2.2.2.2.2.1
  obtain ⟨BJ₀, hBJ₀⟩ := hkrect.exists_bound_of_continuousOn hJc
  obtain ⟨Cw₀, hCw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_widthInv hα hβ hne)
  obtain ⟨Cα₀, hCα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα'
  obtain ⟨Cβ₀, hCβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ'
  set B : ℝ := max 0 B₀ + max 0 B_t + max 0 B_tt + max 0 B_txx + max 0 B_txxx + max 0 B_3 +
    max 0 B_4 + max 0 B_5
  set BJ : ℝ := max 0 BJ₀; set Cw : ℝ := max 0 Cw₀; set Cα : ℝ := max 0 Cα₀; set Cβ : ℝ := max 0 Cβ₀
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hu_reg := hu.2.2.2.2.2.2.2.2
  have hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      ‖u x s‖ ≤ B ∧ ‖derivWithin (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 2 (fun τ ↦ u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖derivWithin (fun τ ↦ dxxx u x τ) (Icc 0 T) s‖ ≤ B ∧
      ‖iteratedDerivWithin 3 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 4 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B ∧
      ‖iteratedDerivWithin 5 (fun y ↦ u y s) (Icc 0 1) x‖ ≤ B := fun x hx s hs ↦ by
    have hdt_eq : derivWithin (fun τ ↦ u x τ) (Icc 0 T) s = dt u x s :=
      ((hu_reg.2 x hx).2.1 s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT s hs)
    have hp : (x, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T := ⟨hx, hs⟩
    rw [hdt_eq]
    exact le_sum_eight_max (hB₀ (x, s) hp) (hB_t (x, s) hp) (hB_tt (x, s) hp)
      (hB_txx (x, s) hp) (hB_txxx (x, s) hp) (hB_3 (x, s) hp) (hB_4 (x, s) hp) (hB_5 (x, s) hp)
  set C₀ : ℝ := (1 / 2 + 3 * B ^ 2 / 2) * B + |χ| * Cw ^ 3 * (B / 2 + B / 4) +
    |γ| * Cw ^ 2 * (B / 2 + B / 12) + (Cα + (Cβ + Cα)) * Cw * (B / 6) + BJ / 2
  have hCw0 : 0 ≤ Cw := le_max_left _ _; have hCα0 : 0 ≤ Cα := le_max_left _ _
  have hCβ0 : 0 ≤ Cβ := le_max_left _ _; have hBJ0 : 0 ≤ BJ := le_max_left _ _
  have hC₀0 : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨2 * C₀, by positivity, fun M hM t dtStep ht0 hdt hT_le ↦ ?_⟩
  refine meshL2Sq_of_pointwise_le hM hC₀0 hdt.le fun k ↦
    pointwise_res_norm_le hT hB0 hBJ0 hCw0 hCα0 hCβ0 hB hu_reg hJ
      (fun p hp ↦ (hBJ₀ p hp).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCw τ hτ).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCα τ hτ).trans (le_max_right _ _))
      (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hCβ τ hτ).trans (le_max_right _ _))
      hpde hM ht0 hdt hT_le k

/-- Homogeneous (`J = 0`) specialization of `crankNicolson_truncation_meshL2Sq_bound`. -/
theorem crankNicolson_truncation_meshL2Sq_bound_homog {α β : ℝ → ℝ} {γ χ T : ℝ}
    {u : ℝ → ℝ → ℂ} (hT : 0 < T)
    (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hα' : ContinuousOn (deriv α) (Icc 0 T)) (hβ' : ContinuousOn (deriv β) (Icc 0 T))
    (hne : ∀ τ ∈ Icc 0 T, β τ - α τ ≠ 0)
    (hu : IsC2TimeC5SpaceOn u T)
    (hpde : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 T, hnlsOp α β γ χ u x s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 4 ≤ M → ∀ t dtStep : ℝ, 0 ≤ t → 0 < dtStep → t + dtStep ≤ T →
      Real.sqrt (meshL2Sq (1 / (M : ℝ))
        (cnInteriorResidual α β M (1 / (M : ℝ)) dtStep χ γ t u 0)) ≤
        C * (dtStep + (1 / (M : ℝ)) ^ 2) :=
  crankNicolson_truncation_meshL2Sq_bound hT hα hβ hα' hβ' hne hu
    (fun _ _ ↦ contDiffOn_const) (by simpa using (continuousOn_const :
      ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (Icc 0 1 ×ˢ Icc 0 T)))
    fun x hx s hs ↦ by simpa using hpde x hx s hs

end CrankNicolsonConvergence

end Papers.arxiv_2406_18793
