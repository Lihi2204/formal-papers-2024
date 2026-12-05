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

public import Papers.arxiv_2406_18793.ExistenceConvergence
public import Papers.arxiv_2406_18793.Stability
public import Papers.arxiv_2406_18793.Uniqueness

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Well-Posedness Synthesis and Domain Non-Vacuity (`arXiv:2406.18793`)

Combined existence, uniqueness, and sharp exponential `L²` stability theorems for the three-BC
higher-order nonlinear Schrödinger equation on both the fixed cylinder `[0, 1] × [0, T]` and the
moving-boundary domain `movingClosure α β T`, together with an explicit non-degenerate moving-domain
inhabitation witness (`witnessAlpha`, `witnessBeta`, `witnessV0`) and the unconditional nonlinear
Section 5 decay-rate counterexample (`theorem51_nonlinear_exp_decay_erratum_counterexample`),
verified under standard Lean axioms.

## Main declarations

* `existsUnique_classicalCylThreeBCSol_on`: global existence and uniqueness of cylindrical
  three-BC classical solutions for compatible `C⁶` data.
* `existsUnique_classicalCylThreeBCSol_exp_decay`: cylindrical well-posedness paired with sharp
  exponential `L²` decay when `0 < stabDecayRate α₀ β₀ γ χ ML`.
* `isClassicalMovingThreeBCSol_pushforwardCyl`: transfer of cylindrical solutions to the
  moving-boundary domain `movingDomain α β T`.
* `existsUnique_classicalMovingThreeBCSol_on`,
  `existsUnique_classicalMovingThreeBCSol_exp_decay`: moving-domain existence, uniqueness, and
  exponential `L²` stability.
* `intended_domain_movingThreeBCSol_nonvacuous`: concrete intended-domain inhabitation on
  time-varying boundaries `α(t) = sin(t)/100`, `β(t) = 1 + cos(t)/100` with nonzero data and
  nonzero dispersion `γ = χ = 1`.
* `theorem51_nonlinear_exp_decay_erratum_counterexample`: unconditional nonlinear counterexample
  refuting unguarded `C ‖u₀‖² e^{-T}` decay at `γ = 2 √3 π, χ = 1`.
-/

public section
namespace Papers.arxiv_2406_18793

open Filter MeasureTheory Set Topology

section CompatibilityHelpers

private lemma hasDerivAt_mul_complex {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := by
  convert hf.mul hg

private lemma hasDerivAt_const_mul_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (c : ℂ)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ c * f y) (c * f') x := by
  convert hf.const_mul c

private lemma hasDerivAt_sub_complex {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := by
  convert hf.sub hg

private lemma hasDerivAt_add_complex {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := by
  convert hf.add hg

private lemma differentiableAt_norm_sq_complex {f : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ)) x := by
  have hre : DifferentiableAt ℝ (fun y ↦ (f y).re) x :=
    Complex.reCLM.differentiableAt.comp x hf
  have him : DifferentiableAt ℝ (fun y ↦ (f y).im) x :=
    Complex.imCLM.differentiableAt.comp x hf
  have heq : (fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ)) =
      fun y ↦ Complex.ofRealCLM ((f y).re ^ 2 + (f y).im ^ 2) := by
    ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [heq]
  exact Complex.ofRealCLM.differentiableAt.comp x ((hre.pow 2).add (him.pow 2))

/-- Compatibility `IsThreeBCCompatible (u₀ ∘ affine)` in terms of boundary traces on `[α 0, β 0]`.
-/
theorem isThreeBCCompatible_comp_affine_iff {α β : ℝ → ℝ} {v₀ : ℝ → ℂ}
    (hne : β 0 - α 0 ≠ 0) (hd : DifferentiableAt ℝ v₀ (β 0)) :
    IsThreeBCCompatible (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)) ↔
      v₀ (α 0) = 0 ∧ v₀ (β 0) = 0 ∧ deriv v₀ (β 0) = 0 := by
  have haff : HasDerivAt (fun x : ℝ ↦ α 0 + (β 0 - α 0) * x) (β 0 - α 0) 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).const_mul (β 0 - α 0)).const_add (α 0) using 1
    ring
  have hcomp : HasDerivAt (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x))
      (((β 0 - α 0 : ℝ) : ℂ) * deriv v₀ (β 0)) 1 := by
    have hs := HasDerivAt.scomp (1 : ℝ)
      (by simpa only [mul_one, add_sub_cancel] using hd.hasDerivAt) haff
    simpa only [Function.comp_def, Complex.real_smul, mul_comm] using hs
  rw [isThreeBCCompatible_iff, mul_zero, add_zero, mul_one, add_sub_cancel, hcomp.deriv,
    mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 hne)]

/-- Any `C⁶` datum `u₀` vanishing to order `3` at `x = 0` and order `4` at `x = 1` satisfies both
`IsThreeBCCompatible u₀` and `IsThreeBCCompatible (rotheInitVel α β γ χ u₀)`. -/
theorem isThreeBCCompatible_rotheInitVel_of_vanish_four {α β : ℝ → ℝ} {γ χ : ℝ} {u₀ : ℝ → ℂ}
    (hu₀ : ContDiff ℝ 6 u₀) (hz0 : ∀ k ≤ 3, iteratedDeriv k u₀ 0 = 0)
    (hz1 : ∀ k ≤ 4, iteratedDeriv k u₀ 1 = 0) :
    IsThreeBCCompatible u₀ ∧ IsThreeBCCompatible (rotheInitVel α β γ χ u₀) := by
  have hu_at_0 : u₀ 0 = 0 := by simpa using hz0 0 (by decide)
  have hu_at_1 : u₀ 1 = 0 := by simpa using hz1 0 (by decide)
  have hdu_at_1 : deriv u₀ 1 = 0 := by simpa using hz1 1 (by decide)
  have hd2_at_1 : iteratedDeriv 2 u₀ 1 = 0 := hz1 2 (by decide)
  have hd3_at_1 : iteratedDeriv 3 u₀ 1 = 0 := hz1 3 (by decide)
  have hrv0 : rotheInitVel α β γ χ u₀ 0 = 0 := by
    rw [rotheInitVel_apply, hu_at_0, show deriv u₀ 0 = 0 by simpa using hz0 1 (by decide),
      hz0 2 (by decide), hz0 3 (by decide)]
    simp
  have hrv1 : rotheInitVel α β γ χ u₀ 1 = 0 := by
    rw [rotheInitVel_apply, hu_at_1, hdu_at_1, hd2_at_1, hd3_at_1]
    simp
  have h1 : ContDiff ℝ 5 (deriv u₀) := (hu₀ : ContDiff ℝ (5 + 1) u₀).deriv'
  have h2 : ContDiff ℝ 4 (iteratedDeriv 2 u₀) :=
    (show iteratedDeriv 2 u₀ = deriv (deriv u₀) by ext; simp [iteratedDeriv_succ]) ▸
      (h1 : ContDiff ℝ (4 + 1) (deriv u₀)).deriv'
  have h3 : ContDiff ℝ 3 (iteratedDeriv 3 u₀) :=
    (show iteratedDeriv 3 u₀ = deriv (iteratedDeriv 2 u₀) by ext; simp [iteratedDeriv_succ]) ▸
      (h2 : ContDiff ℝ (3 + 1) (iteratedDeriv 2 u₀)).deriv'
  have hd3 : HasDerivAt (iteratedDeriv 3 u₀) 0 1 :=
    (show deriv (iteratedDeriv 3 u₀) 1 = 0 by
      rw [← congrFun (iteratedDeriv_succ (f := u₀) (n := 3)) 1]; exact hz1 4 (by decide)) ▸
      (h3.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 1)
  have hd2 : HasDerivAt (iteratedDeriv 2 u₀) 0 1 :=
    (show deriv (iteratedDeriv 2 u₀) 1 = 0 by
      rw [← congrFun (iteratedDeriv_succ (f := u₀) (n := 2)) 1]; exact hd3_at_1) ▸
      (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 1)
  have hd1 : HasDerivAt (deriv u₀) 0 1 :=
    (show deriv (deriv u₀) 1 = 0 by
      rw [← iteratedDeriv_one (f := u₀), ← congrFun (iteratedDeriv_succ (f := u₀) (n := 1)) 1]
      exact hd2_at_1) ▸
      (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 1)
  have hd0 : HasDerivAt u₀ 0 1 := by
    simpa only [hdu_at_1] using
      (hu₀.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 1)
  let c₀ : ℂ := ((β 0 - α 0 : ℝ) ^ 3 * (-deriv α 0 * widthInv α β 0) : ℂ)
  let c₁ : ℂ := ((β 0 - α 0 : ℝ) ^ 3 * ((deriv β 0 - deriv α 0) * widthInv α β 0) : ℂ)
  have hL_diff : DifferentiableAt ℝ
      (fun x : ℝ ↦ (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ)) 1 := by
    have heq : (fun x : ℝ ↦ (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ)) =
        fun x : ℝ ↦ c₀ - c₁ * (x : ℂ) := by
      ext x; simp only [c₀, c₁, coeffL_apply]; push_cast; ring
    rw [heq]
    exact (differentiableAt_const _).sub
      ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)
  have hadv : HasDerivAt
      (fun x ↦ Complex.I * (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ) * deriv u₀ x) 0 1 := by
    have hm := hasDerivAt_mul_complex
      (hasDerivAt_const_mul_complex Complex.I hL_diff.hasDerivAt) hd1
    simpa only [hdu_at_1, mul_zero, zero_mul, add_zero] using hm
  have hns_diff : DifferentiableAt ℝ (fun x ↦ ((‖u₀ x‖ ^ 2 : ℝ) : ℂ)) 1 :=
    differentiableAt_norm_sq_complex (hu₀.differentiable (by norm_num)).differentiableAt
  have hcub : HasDerivAt
      (fun x ↦ (((β 0 - α 0) ^ 3 : ℝ) : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x) 0 1 := by
    have hm := hasDerivAt_mul_complex
      (hasDerivAt_const_mul_complex (((β 0 - α 0) ^ 3 : ℝ) : ℂ) hns_diff.hasDerivAt) hd0
    simpa only [hu_at_1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero] using hm
  have hsum : HasDerivAt (rotheInitVel α β γ χ u₀) 0 1 := by
    have ht1 := hasDerivAt_const_mul_complex (Complex.I * (χ : ℂ)) hd3
    have ht2 := hasDerivAt_const_mul_complex ((γ * (β 0 - α 0) : ℝ) : ℂ) hd2
    have hfull := hasDerivAt_const_mul_complex Complex.I
      (hasDerivAt_sub_complex (hasDerivAt_add_complex (hasDerivAt_add_complex ht1 ht2) hadv) hcub)
    simp only [mul_zero, add_zero, sub_zero] at hfull
    exact hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [rotheInitVel_apply])
  exact ⟨isThreeBCCompatible_iff.2 ⟨hu_at_0, hu_at_1, hdu_at_1⟩,
    isThreeBCCompatible_iff.2 ⟨hrv0, hrv1, hsum.deriv⟩⟩

end CompatibilityHelpers

section MainWellPosedness

variable {α β : ℝ → ℝ} {α₀ β₀ γ χ T ML : ℝ}

/-- Global existence and uniqueness of a classical three-BC solution on `[0, 1] × [0, T]` for
compatible `C⁶` initial data (`Section 2.2`, Main Results 1 & 2). -/
theorem existsUnique_classicalCylThreeBCSol_on
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 6 u₀)
    (hc0 : IsThreeBCCompatible u₀) (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) :
    ∃ u, IsClassicalCylThreeBCSol α β γ χ T u₀ u ∧
      ∀ w, IsClassicalCylThreeBCSol α β γ χ T u₀ w →
        ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, w x t = u x t := by
  obtain ⟨u, hu⟩ := exists_classicalCylThreeBCSol (γ := γ) hT hχ hw hα hβ hu₀ hc0 hc1
  have hα' : ContinuousOn (deriv α) (Icc 0 T) :=
    (hα.continuous_deriv (by norm_num)).continuousOn
  have hβ' : ContinuousOn (deriv β) (Icc 0 T) :=
    (hβ.continuous_deriv (by norm_num)).continuousOn
  refine ⟨u, hu, fun w hw_sol x hx t ht ↦ ?_⟩
  exact cylThreeBCSol_eqOn_of_initial_eq hT hχ hα.continuous.continuousOn hβ.continuous.continuousOn
    hα' hβ' (fun τ hτ ↦ lt_of_isBoundedMovingWidth hw hτ.1) hw_sol hu (fun _ _ ↦ rfl) x hx t ht

/-- Global cylindrical three-BC existence, uniqueness, and sharp exponential `L²` stability under
`0 < stabDecayRate α₀ β₀ γ χ ML` (`Section 2.2`, Main Results 1–3). -/
theorem existsUnique_classicalCylThreeBCSol_exp_decay
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {u₀ : ℝ → ℂ} (hu₀ : ContDiff ℝ 6 u₀)
    (hc0 : IsThreeBCCompatible u₀) (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |coeffL α β x t| ≤ ML)
    (hc : 0 < stabDecayRate α₀ β₀ γ χ ML) :
    ∃ u, IsClassicalCylThreeBCSol α β γ χ T u₀ u ∧
      (∀ w, IsClassicalCylThreeBCSol α β γ χ T u₀ w →
        ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T, w x t = u x t) ∧
      (∀ t ∈ Icc 0 T, l2SqNorm (fun x ↦ u x t) ≤
        4 * l2SqNorm u₀ * Real.exp (-(stabDecayRate α₀ β₀ γ χ ML / 4) * t)) := by
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_classicalCylThreeBCSol_on hT hχ hw hα hβ hu₀ hc0 hc1
  have hα' : ContinuousOn (deriv α) (Icc 0 T) :=
    (hα.continuous_deriv (by norm_num)).continuousOn
  have hβ' : ContinuousOn (deriv β) (Icc 0 T) :=
    (hβ.continuous_deriv (by norm_num)).continuousOn
  refine ⟨u, hu, huniq, cylThreeBCSol_l2SqNorm_exp_decay hT hχ hw hα.continuous.continuousOn
    hβ.continuous.continuousOn hα' hβ' hL hc hu⟩

/-- Pushforward of a cylindrical classical three-BC solution is a classical moving-domain
three-BC solution on `movingClosure α β T`. -/
theorem isClassicalMovingThreeBCSol_pushforwardCyl
    (hT : 0 < T) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    {v₀ : ℝ → ℂ} {u : ℝ → ℝ → ℂ}
    (hu : IsClassicalCylThreeBCSol α β γ χ T (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)) u) :
    IsClassicalMovingThreeBCSol α β γ χ T v₀ (pushforwardCyl α β u) := by
  have hlt : ∀ τ ∈ Icc 0 T, α τ < β τ := fun τ hτ ↦ lt_of_isBoundedMovingWidth hw hτ.1
  have hα2 : ContDiffOn ℝ 2 α (Icc 0 T) := (hα.of_le (by norm_num)).contDiffOn
  have hβ2 : ContDiffOn ℝ 2 β (Icc 0 T) := (hβ.of_le (by norm_num)).contDiffOn
  rw [← isClassicalCylThreeBCSol_pullbackMoving_iff hT hα2 hβ2 hlt]
  set u' : ℝ → ℝ → ℂ := pullbackMoving α β (pushforwardCyl α β u)
  have hopen : IsOpen {s : ℝ | α s < β s} := isOpen_lt hα.continuous hβ.continuous
  have hsub : Icc 0 T ⊆ {s : ℝ | α s < β s} := fun s hs ↦ hlt s hs
  have heq_lt : ∀ {s : ℝ}, α s < β s → ∀ y : ℝ, u' y s = u y s := fun hs y ↦
    pullbackMoving_pushforwardCyl (sub_pos.2 hs).ne'
  have heq_Icc : ∀ {s : ℝ}, s ∈ Icc 0 T → ∀ y : ℝ, u' y s = u y s := fun hs y ↦ heq_lt (hsub hs) y
  have hev_t : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ y : ℝ, (fun s ↦ u' y s) =ᶠ[𝓝 t] fun s ↦ u y s :=
    fun ht y ↦ Filter.mem_of_superset (hopen.mem_nhds (hsub ht)) fun s hs ↦ heq_lt hs y
  have hdx_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ y : ℝ, dx u' y t = dx u y t := fun ht y ↦ by
    simp only [dx_apply, funext (heq_Icc ht)]
  have hdxx_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ y : ℝ, dxx u' y t = dxx u y t := fun ht y ↦ by
    simp only [dxx_apply, funext (heq_Icc ht)]
  have hdxxx_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ y : ℝ, dxxx u' y t = dxxx u y t := fun ht y ↦ by
    simp only [dxxx_apply, funext (heq_Icc ht)]
  have hdt_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ y : ℝ, dt u' y t = dt u y t := fun ht y ↦ by
    simp only [dt_apply, (hev_t ht y).deriv_eq]
  obtain ⟨hru, hpde, hinit, hbc⟩ := isClassicalCylThreeBCSol_iff.1 hu
  rw [isClassicalReg_iff] at hru
  have hru' : IsClassicalReg u' T := isClassicalReg_iff.2
    ⟨hru.1.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ heq_Icc ht x,
     hru.2.1.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hdx_eq ht x,
     hru.2.2.1.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hdxx_eq ht x,
     hru.2.2.2.1.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hdxxx_eq ht x,
     hru.2.2.2.2.1.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hdt_eq ht x,
     fun t ht x ↦ by
       obtain ⟨d0, d1, d2⟩ := hru.2.2.2.2.2.1 t ht x
       refine ⟨?_, ?_, ?_⟩
       · rw [funext (heq_Icc ht), hdx_eq ht x]; exact d0
       · rw [funext (hdx_eq ht), hdxx_eq ht x]; exact d1
       · rw [funext (hdxx_eq ht), hdxxx_eq ht x]; exact d2,
     fun x hx t ht ↦ by
       rw [hdt_eq ht x]
       exact (hru.2.2.2.2.2.2 x hx t ht).congr_of_eventuallyEq (hev_t ht x)⟩
  refine isClassicalCylThreeBCSol_iff.2 ⟨hru', fun x hx t ht ↦ ?_,
    fun x hx ↦ by rw [heq_Icc (left_mem_Icc.2 hT.le) x]; exact hinit x hx,
    hasThreeBC_iff.2 fun t ht ↦ by
      have hb := hasThreeBC_iff.1 hbc t ht
      rw [heq_Icc ht 0, heq_Icc ht 1, hdx_eq ht 1]
      exact hb⟩
  have htI := Ioo_subset_Icc_self ht
  rw [hnlsOp_apply, heq_Icc htI x, hdt_eq htI x, hdx_eq htI x, hdxx_eq htI x, hdxxx_eq htI x,
    ← hnlsOp_apply]
  exact hpde x hx t ht

/-- Global existence and uniqueness of a classical moving-boundary three-BC solution on
`movingClosure α β T` for compatible `C⁶` data (`Section 1` & `Section 2.2`, `\label{101}`). -/
theorem existsUnique_classicalMovingThreeBCSol_on
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {v₀ : ℝ → ℂ} (hv₀ : ContDiff ℝ 6 v₀)
    (hc0 : IsThreeBCCompatible (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)))
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)))) :
    ∃ v, IsClassicalMovingThreeBCSol α β γ χ T v₀ v ∧
      ∀ w, IsClassicalMovingThreeBCSol α β γ χ T v₀ w →
        ∀ p ∈ movingClosure α β T, w p.1 p.2 = v p.1 p.2 := by
  have haff : ContDiff ℝ 6 (fun x : ℝ ↦ α 0 + (β 0 - α 0) * x) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).of_le le_top
  obtain ⟨u, hu⟩ := exists_classicalCylThreeBCSol (γ := γ) hT hχ hw hα hβ (hv₀.comp haff) hc0 hc1
  let v := pushforwardCyl α β u
  have hv := isClassicalMovingThreeBCSol_pushforwardCyl hT hw hα hβ hu
  have hlt : ∀ τ ∈ Icc 0 T, α τ < β τ := fun τ hτ ↦ lt_of_isBoundedMovingWidth hw hτ.1
  refine ⟨v, hv, fun w hw_sol p hp ↦ ?_⟩
  exact movingThreeBCSol_eqOn_of_initial_eq hT hχ (hα.of_le (by norm_num)).contDiffOn
    (hβ.of_le (by norm_num)).contDiffOn hlt hw_sol hv (fun _ _ ↦ rfl) p hp

/-- Global moving-boundary three-BC existence, uniqueness, and sharp exponential `L²` stability
under `0 < stabDecayRate α₀ β₀ γ χ ML`. -/
theorem existsUnique_classicalMovingThreeBCSol_exp_decay
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) {v₀ : ℝ → ℂ} (hv₀ : ContDiff ℝ 6 v₀)
    (hc0 : IsThreeBCCompatible (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x)))
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ (fun x ↦ v₀ (α 0 + (β 0 - α 0) * x))))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, |coeffL α β x t| ≤ ML)
    (hc : 0 < stabDecayRate α₀ β₀ γ χ ML) :
    ∃ v, IsClassicalMovingThreeBCSol α β γ χ T v₀ v ∧
      (∀ w, IsClassicalMovingThreeBCSol α β γ χ T v₀ w →
        ∀ p ∈ movingClosure α β T, w p.1 p.2 = v p.1 p.2) ∧
      (∀ τ ∈ Icc 0 T, (∫ ξ in α τ..β τ, ‖v ξ τ‖ ^ 2) ≤
        4 * β₀ * α₀⁻¹ * (∫ ξ in α 0..β 0, ‖v₀ ξ‖ ^ 2) *
          Real.exp (-(stabDecayRate α₀ β₀ γ χ ML / 4) * τ)) := by
  obtain ⟨v, hv, huniq⟩ :=
    existsUnique_classicalMovingThreeBCSol_on hT hχ hw hα hβ hv₀ hc0 hc1
  have hdec := movingThreeBCSol_l2SqNorm_exp_decay hT hχ hw (hα.of_le (by norm_num)).contDiffOn
    (hβ.of_le (by norm_num)).contDiffOn hL hc hv
  exact ⟨v, hv, huniq, fun τ hτ ↦ (hdec τ hτ).2⟩

end MainWellPosedness

section NonVacuityWitness

/-- Genuinely time-varying left boundary `α(t) = sin(t) / 100`. -/
noncomputable def witnessAlpha (t : ℝ) : ℝ := Real.sin t / 100

/-- Genuinely time-varying right boundary `β(t) = 1 + cos(t) / 100`. -/
noncomputable def witnessBeta (t : ℝ) : ℝ := 1 + Real.cos t / 100

/-- Non-zero `C^∞` moving-domain initial datum obtained from `quinticBubble`. -/
noncomputable def witnessV0 (ξ : ℝ) : ℂ :=
  quinticBubble ((ξ - witnessAlpha 0) * widthInv witnessAlpha witnessBeta 0)

theorem isBoundedMovingWidth_witness :
    IsBoundedMovingWidth witnessAlpha witnessBeta (49 / 50) (51 / 50) := by
  refine isBoundedMovingWidth_iff.2 ⟨by norm_num, fun τ _ ↦ ?_⟩
  have hs := Real.sin_le_one τ; have hs' := Real.neg_one_le_sin τ
  have hc := Real.cos_le_one τ; have hc' := Real.neg_one_le_cos τ
  simp only [witnessAlpha, witnessBeta]
  constructor <;> linarith

theorem coeffL_witness_bound (x t : ℝ) (hx : x ∈ Icc 0 1) :
    |coeffL witnessAlpha witnessBeta x t| ≤ 1 / 50 := by
  have ha : HasDerivAt witnessAlpha (Real.cos t / 100) t :=
    ((Real.hasDerivAt_sin t).div_const 100).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hb : HasDerivAt witnessBeta (-Real.sin t / 100) t := by
    have h1 : HasDerivAt (fun s ↦ 1 + Real.cos s / 100) (-Real.sin t / 100) t := by
      convert ((Real.hasDerivAt_cos t).div_const 100).const_add (1 : ℝ) using 1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hnum : |-deriv witnessAlpha t - x * (deriv witnessBeta t - deriv witnessAlpha t)| ≤
      1 / 100 := by
    rw [ha.deriv, hb.deriv]
    have hrewrite : -(Real.cos t / 100) - x * (-Real.sin t / 100 - Real.cos t / 100) =
        -((1 - x) * (Real.cos t / 100) - x * (Real.sin t / 100)) := by ring
    rw [hrewrite, abs_neg]
    have hca : |Real.cos t / 100| ≤ 1 / 100 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (by norm_num)
    have hsa : |Real.sin t / 100| ≤ 1 / 100 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (by norm_num)
    calc |(1 - x) * (Real.cos t / 100) - x * (Real.sin t / 100)|
        ≤ |(1 - x) * (Real.cos t / 100)| + |x * (Real.sin t / 100)| := abs_sub _ _
      _ = (1 - x) * |Real.cos t / 100| + x * |Real.sin t / 100| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hx.2), abs_of_nonneg hx.1]
      _ ≤ (1 - x) * (1 / 100) + x * (1 / 100) := by
          have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx.2
          have hx0 : 0 ≤ x := hx.1
          gcongr
      _ = 1 / 100 := by ring
  have hwi : |widthInv witnessAlpha witnessBeta t| ≤ 50 / 49 := by
    have hlow : (49 / 50 : ℝ) ≤ witnessBeta t - witnessAlpha t := by
      have := Real.sin_le_one t; have := Real.neg_one_le_cos t
      simp only [witnessAlpha, witnessBeta]; linarith
    have hpos : 0 < witnessBeta t - witnessAlpha t := by linarith
    rw [widthInv_apply, abs_of_pos (inv_pos.2 hpos)]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 49 / 50) hlow).trans_eq (by norm_num)
  rw [coeffL_apply, show -deriv witnessAlpha t * widthInv witnessAlpha witnessBeta t -
      x * (deriv witnessBeta t - deriv witnessAlpha t) * widthInv witnessAlpha witnessBeta t =
      (-deriv witnessAlpha t - x * (deriv witnessBeta t - deriv witnessAlpha t)) *
        widthInv witnessAlpha witnessBeta t by ring, abs_mul]
  exact (mul_le_mul hnum hwi (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem stabDecayRate_witness_pos : 0 < stabDecayRate (49 / 50) (51 / 50) 1 1 (1 / 50) := by
  rw [stabDecayRate_apply]; norm_num

/-- Joint intended-domain non-vacuity witness: all hypotheses of the moving-domain existence,
uniqueness, and exponential `L²` stability theorems are simultaneously satisfied with genuinely
time-varying boundaries `witnessAlpha`, `witnessBeta`, nonzero dispersion `γ = χ = 1`, and a
nonzero initial datum `witnessV0`, yielding a unique nontrivial solution with strictly positive
exponential decay rate. -/
theorem intended_domain_movingThreeBCSol_nonvacuous :
    IsBoundedMovingWidth witnessAlpha witnessBeta (49 / 50) (51 / 50) ∧
      witnessBeta 0 - witnessAlpha 0 ≠ witnessBeta 1 - witnessAlpha 1 ∧
      0 < stabDecayRate (49 / 50) (51 / 50) 1 1 (1 / 50) ∧
      witnessV0 ((witnessAlpha 0 + witnessBeta 0) / 2) ≠ 0 ∧
      0 < (∫ ξ in witnessAlpha 0..witnessBeta 0, ‖witnessV0 ξ‖ ^ 2) ∧
      ∃ v, IsClassicalMovingThreeBCSol witnessAlpha witnessBeta 1 1 1 witnessV0 v ∧
        (∀ w, IsClassicalMovingThreeBCSol witnessAlpha witnessBeta 1 1 1 witnessV0 w →
          ∀ p ∈ movingClosure witnessAlpha witnessBeta 1, w p.1 p.2 = v p.1 p.2) ∧
        (∀ τ ∈ Icc 0 1, (∫ ξ in witnessAlpha τ..witnessBeta τ, ‖v ξ τ‖ ^ 2) ≤
          4 * (51 / 50) * (49 / 50)⁻¹ *
            (∫ ξ in witnessAlpha 0..witnessBeta 0, ‖witnessV0 ξ‖ ^ 2) *
            Real.exp (-(stabDecayRate (49 / 50) (51 / 50) 1 1 (1 / 50) / 4) * τ)) := by
  have hw := isBoundedMovingWidth_witness
  have hα : ContDiff ℝ 3 witnessAlpha :=
    (Real.contDiff_sin.div_const 100).of_le le_top
  have hβ : ContDiff ℝ 3 witnessBeta :=
    (contDiff_const.add (Real.contDiff_cos.div_const 100)).of_le le_top
  have hv0 : ContDiff ℝ 6 witnessV0 :=
    (contDiff_quinticBubble.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).of_le le_top
  have hne0 : witnessBeta 0 - witnessAlpha 0 ≠ 0 := hw.sub_ne_zero le_rfl
  have hpull : (fun x ↦ witnessV0 (witnessAlpha 0 + (witnessBeta 0 - witnessAlpha 0) * x)) =
      quinticBubble := by
    ext x; simp only [witnessV0, add_sub_cancel_left, mul_comm (witnessBeta 0 - witnessAlpha 0) x,
      mul_assoc, mul_widthInv_self hne0, mul_one]
  obtain ⟨hc0, hc1⟩ := isThreeBCCompatible_rotheInitVel_of_vanish_four
    (α := witnessAlpha) (β := witnessBeta) (γ := 1) (χ := 1)
    (contDiff_quinticBubble.of_le le_top)
    (fun k hk ↦ iteratedDeriv_quinticBubble_zero (by omega))
    (fun k hk ↦ iteratedDeriv_quinticBubble_one (by omega))
  have hc0' : IsThreeBCCompatible
      (fun x ↦ witnessV0 (witnessAlpha 0 + (witnessBeta 0 - witnessAlpha 0) * x)) :=
    hpull.symm ▸ hc0
  have hc1' : IsThreeBCCompatible (rotheInitVel witnessAlpha witnessBeta 1 1
      (fun x ↦ witnessV0 (witnessAlpha 0 + (witnessBeta 0 - witnessAlpha 0) * x))) :=
    hpull.symm ▸ hc1
  have hwidth_ne : witnessBeta 0 - witnessAlpha 0 ≠ witnessBeta 1 - witnessAlpha 1 := by
    simp only [witnessAlpha, witnessBeta, Real.sin_zero, Real.cos_zero, zero_div, sub_zero]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hs1 : (0 : ℝ) < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    have hc1_lt : Real.cos 1 < 1 := by
      simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi one_pos
    linarith
  have hmid : witnessV0 ((witnessAlpha 0 + witnessBeta 0) / 2) = quinticBubble (1 / 2) := by
    rw [witnessV0]; congr 1
    have hmid_eq : (witnessAlpha 0 + witnessBeta 0) / 2 - witnessAlpha 0 =
        (1 / 2) * (witnessBeta 0 - witnessAlpha 0) := by ring
    rw [hmid_eq, mul_assoc, mul_widthInv_self hne0, mul_one]
  have hint_eq : (∫ ξ in witnessAlpha 0..witnessBeta 0, ‖witnessV0 ξ‖ ^ 2) =
      (witnessBeta 0 - witnessAlpha 0) * l2SqNorm quinticBubble := by
    rw [l2SqNorm_apply]
    have hcomp := intervalIntegral.integral_comp_add_mul (fun ξ ↦ ‖witnessV0 ξ‖ ^ 2) hne0
      (witnessAlpha 0) (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    have heq_f : (fun x ↦ ‖witnessV0 (witnessAlpha 0 + (witnessBeta 0 - witnessAlpha 0) * x)‖ ^ 2) =
        fun x ↦ ‖quinticBubble x‖ ^ 2 := funext fun x ↦ by rw [congrFun hpull x]
    rw [heq_f] at hcomp
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
  have hint_pos : 0 < ∫ ξ in witnessAlpha 0..witnessBeta 0, ‖witnessV0 ξ‖ ^ 2 := by
    rw [hint_eq]; exact mul_pos (sub_pos.2 (lt_of_isBoundedMovingWidth hw le_rfl))
      l2SqNorm_quinticBubble_pos
  obtain ⟨v, hv, huniq, hdec⟩ := existsUnique_classicalMovingThreeBCSol_exp_decay
    (α := witnessAlpha) (β := witnessBeta) (α₀ := 49 / 50) (β₀ := 51 / 50) (γ := 1) (χ := 1)
    (T := 1) (ML := 1 / 50) zero_lt_one zero_lt_one hw hα hβ hv0 hc0' hc1'
    (fun x hx t _ ↦ coeffL_witness_bound x t hx) stabDecayRate_witness_pos
  exact ⟨hw, hwidth_ne, stabDecayRate_witness_pos, hmid ▸ quinticBubble_half_ne_zero, hint_pos, v,
    hv, huniq, hdec⟩

end NonVacuityWitness

section Section5NonlinearCounterexample

private lemma iteratedDeriv_const_mul_critMode (c : ℂ) :
    ∀ k x, iteratedDeriv k (fun y ↦ c * critMode y) x = c * iteratedDeriv k critMode x
  | 0, _ => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun y ↦ c * critMode y) = fun y ↦ c * iteratedDeriv k critMode y
        from funext (iteratedDeriv_const_mul_critMode c k)]
    have hk : ContDiff ℝ (k + 1 : ℕ) critMode := contDiff_critMode.of_le le_top
    have hkd : ContDiff ℝ 1 (iteratedDeriv k critMode) :=
      contDiff_iteratedDeriv_of_add (n := k) (m := 1) hk
    exact deriv_const_mul c (hkd.differentiable (by norm_num)).differentiableAt

private lemma isThreeBCCompatible_rotheInitVel_critMode (δ : ℝ) :
    IsThreeBCCompatible
      (rotheInitVel (fun _ ↦ 0) (fun _ ↦ 1) (2 * Real.sqrt 3 * Real.pi) 1 (δ • critMode)) := by
  let γ₀ : ℝ := 2 * Real.sqrt 3 * Real.pi
  let u₀ : ℝ → ℂ := δ • critMode
  have hsm : u₀ = fun x ↦ (δ : ℂ) * critMode x := funext fun _ ↦ Complex.real_smul
  have hL0 : ∀ x, coeffL (fun _ ↦ 0) (fun _ ↦ 1) x 0 = 0 := fun x ↦ by
    simp [coeffL_apply]
  have h10 : ((fun _ : ℝ ↦ (1 : ℝ)) 0 - (fun _ : ℝ ↦ (0 : ℝ)) 0) = 1 := by norm_num
  have hrv : rotheInitVel (fun _ ↦ 0) (fun _ ↦ 1) γ₀ 1 u₀ =
      fun x ↦ Complex.I * ((critEigenval : ℂ) * ((δ : ℂ) * critMode x) -
        ((‖(δ : ℂ) * critMode x‖ ^ 2 : ℝ) : ℂ) * ((δ : ℂ) * critMode x)) := by
    ext x
    rw [rotheInitVel_apply, hL0, h10, hsm]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, add_zero, one_pow, Complex.ofReal_one,
      one_mul, mul_one]
    have h2 : iteratedDeriv 2 (fun y ↦ (δ : ℂ) * critMode y) x =
        (δ : ℂ) * iteratedDeriv 2 critMode x := iteratedDeriv_const_mul_critMode _ 2 x
    have h3 : iteratedDeriv 3 (fun y ↦ (δ : ℂ) * critMode y) x =
        (δ : ℂ) * iteratedDeriv 3 critMode x := iteratedDeriv_const_mul_critMode _ 3 x
    rw [h2, h3]
    have hode := congrArg ((δ : ℂ) * ·) (critMode_eigen_ode x)
    linear_combination Complex.I * hode
  have hdiff_crit : HasDerivAt critMode 0 1 := by
    simpa only [deriv_critMode_one] using
      (contDiff_critMode.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := 1)
  have hu_diff : DifferentiableAt ℝ (fun x ↦ (δ : ℂ) * critMode x) 1 := by
    convert (contDiff_critMode.differentiable (by norm_num)).differentiableAt.const_mul (δ : ℂ)
  have hns_diff : DifferentiableAt ℝ (fun x ↦ ((‖(δ : ℂ) * critMode x‖ ^ 2 : ℝ) : ℂ)) 1 :=
    differentiableAt_norm_sq_complex hu_diff
  have hcub : HasDerivAt
      (fun x ↦ ((‖(δ : ℂ) * critMode x‖ ^ 2 : ℝ) : ℂ) * ((δ : ℂ) * critMode x)) 0 1 := by
    have hm := hasDerivAt_mul_complex hns_diff.hasDerivAt
      (hasDerivAt_const_mul_complex (δ : ℂ) hdiff_crit)
    simpa only [critMode_one, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_zero, zero_mul, add_zero] using hm
  have hrv_d : HasDerivAt (rotheInitVel (fun _ ↦ 0) (fun _ ↦ 1) γ₀ 1 u₀) 0 1 := by
    rw [hrv]
    have h1 := hasDerivAt_sub_complex
      (hasDerivAt_const_mul_complex (critEigenval : ℂ)
        (hasDerivAt_const_mul_complex (δ : ℂ) hdiff_crit))
      hcub
    simpa only [mul_zero, sub_zero] using hasDerivAt_const_mul_complex Complex.I h1
  refine isThreeBCCompatible_iff.2 ⟨?_, ?_, hrv_d.deriv⟩
  · rw [hrv]; simp
  · rw [hrv]; simp

/-- Unconditional nonlinear counterexample to the unguarded exponential decay inequality in
Section 5 (`\label{603}`, `arXiv:2406.18793`): for `α ≡ 0, β ≡ 1, γ = 2 √3 π, χ = 1` and every
candidate decay prefactor `C_claim : ℝ`, there exist `T > 0`, smooth compatible nonzero data `u₀`
(`δ • critMode`), and a global classical 3-BC solution `u` with
`C_claim ‖u₀‖_{L²}² e^{-T} < ‖u(·, T)‖_{L²}²`. -/
theorem theorem51_nonlinear_exp_decay_erratum_counterexample (C_claim : ℝ) :
    ∃ T > 0, ∃ u₀ : ℝ → ℂ, ContDiff ℝ 6 u₀ ∧ IsThreeBCCompatible u₀ ∧ 0 < l2SqNorm u₀ ∧
      ∃ u, IsClassicalCylThreeBCSol (fun _ ↦ 0) (fun _ ↦ 1) (2 * Real.sqrt 3 * Real.pi) 1 T u₀ u ∧
        C_claim * l2SqNorm u₀ * Real.exp (-T) < l2SqNorm (fun x ↦ u x T) := by
  have hw_unit : IsBoundedMovingWidth (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    isBoundedMovingWidth_iff.2 ⟨zero_lt_one, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hcrit_bd : ∃ M_crit ≥ 1,
      ∀ j ≤ 6, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j critMode x‖ ≤ M_crit := by
    have hbd : ∀ j ∈ Finset.range 7,
        ∃ M ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j critMode x‖ ≤ M := fun j _ ↦ by
      have hc : ContinuousOn (iteratedDeriv j critMode) (Icc 0 1) :=
        (contDiff_critMode.continuous_iteratedDeriv j (by simp)).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      exact ⟨max 0 M, le_max_left _ _, fun x hx ↦ (hM x hx).trans (le_max_right _ _)⟩
    choose M hM0 hM_bd using fun j (hj : j ∈ Finset.range 7) ↦ hbd j hj
    let M_crit := 1 + ∑ j ∈ (Finset.range 7).attach, M j.1 j.2
    refine ⟨M_crit,
      by linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.range 7).attach) ↦ hM0 j.1 j.2],
      fun j hj x hx ↦ ?_⟩
    have hj7 : j ∈ Finset.range 7 := Finset.mem_range.2 (by omega)
    have hle := (hM_bd j hj7 x hx).trans (Finset.single_le_sum (fun i _ ↦ hM0 i.1 i.2)
      (Finset.mem_attach _ ⟨j, hj7⟩))
    linarith
  obtain ⟨M_crit, hM1, hcrit⟩ := hcrit_bd
  let T : ℝ := max 1 (Real.log (4 * max 1 C_claim))
  have hT : 0 < T := by positivity
  obtain ⟨C_sol, hC0, hex⟩ := exists_classicalCylThreeBCSol_bound (M₀ := M_crit)
    (α := fun _ ↦ 0) (β := fun _ ↦ 1) (γ := 2 * Real.sqrt 3 * Real.pi) (χ := 1)
    hT zero_lt_one hw_unit contDiff_const contDiff_const (by linarith)
  let K_nl : ℝ := 6 * Real.exp 1 * (C_sol * M_crit) ^ 2 / (2 + 4 * Real.pi ^ 2) *
    Real.exp ((2 + 4 * Real.pi ^ 2) * T)
  have hK_nn : 0 ≤ K_nl := by positivity
  let δ : ℝ := min 1 (1 / (4 * (K_nl + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (one_div_pos.2 (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let u₀ : ℝ → ℂ := δ • critMode
  have hu₀_cd : ContDiff ℝ 6 u₀ :=
    (contDiff_critMode.of_le le_top).const_smul δ
  have hc0 : IsThreeBCCompatible u₀ := by
    refine isThreeBCCompatible_iff.2 ⟨by simp [u₀], by simp [u₀], ?_⟩
    have hsm : u₀ = fun x ↦ (δ : ℂ) * critMode x := funext fun _ ↦ Complex.real_smul
    rw [hsm, deriv_const_mul _ (contDiff_critMode.differentiable (by norm_num)).differentiableAt,
      deriv_critMode_one, mul_zero]
  have hc1 := isThreeBCCompatible_rotheInitVel_critMode δ
  have hbd_u₀ : ∀ j ≤ 6, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv j u₀ x‖ ≤ δ * M_crit := by
    intro j hj x hx
    have hsm : u₀ = fun y ↦ (δ : ℂ) * critMode y := funext fun _ ↦ Complex.real_smul
    rw [hsm, iteratedDeriv_const_mul_critMode, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ_pos]
    exact mul_le_mul_of_nonneg_left (hcrit j hj x hx) hδ_pos.le
  obtain ⟨u, hu_sol, hu_bd⟩ := hex u₀ (δ * M_crit) hu₀_cd hc0 hc1
    (mul_nonneg hδ_pos.le (by linarith)) (mul_le_of_le_one_left (by linarith) hδ_le1) hbd_u₀
  have hlow := l2SqNorm_sub_critLinSol_lower_bound hT δ (C_sol * (δ * M_crit))
    (fun x hx t ht ↦ (hu_bd x hx t ht).1) hu_sol
  have hKδ : 6 * Real.exp 1 * (C_sol * (δ * M_crit)) ^ 2 * δ ^ 2 / (2 + 4 * Real.pi ^ 2) *
      Real.exp ((2 + 4 * Real.pi ^ 2) * T) ≤ 1 / 4 := by
    have hpow : δ ^ 4 ≤ δ := by
      have h3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ_pos.le hδ_le1
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h3 hδ_pos.le
        _ = δ := mul_one _
    have hδ_le_inv : δ ≤ 1 / (4 * (K_nl + 1)) := min_le_right _ _
    have heq : 6 * Real.exp 1 * (C_sol * (δ * M_crit)) ^ 2 * δ ^ 2 / (2 + 4 * Real.pi ^ 2) *
        Real.exp ((2 + 4 * Real.pi ^ 2) * T) = K_nl * δ ^ 4 := by
      dsimp only [K_nl]; ring
    rw [heq]
    calc K_nl * δ ^ 4 ≤ (K_nl + 1) * δ :=
          mul_le_mul (by linarith) hpow (by positivity) (by linarith)
      _ ≤ (K_nl + 1) * (1 / (4 * (K_nl + 1))) := mul_le_mul_of_nonneg_left hδ_le_inv (by linarith)
      _ = 1 / 4 := by field_simp [show K_nl + 1 ≠ 0 by linarith]
  have hl2_uT : (1 / 2) * δ ^ 2 ≤ l2SqNorm (fun x ↦ u x T) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)) hlow
  have hl2_u₀ : l2SqNorm u₀ = (3 / 2) * δ ^ 2 := by
    have hsm : u₀ = fun x ↦ (δ : ℂ) * critMode x := funext fun _ ↦ Complex.real_smul
    rw [hsm, l2SqNorm_apply, show (fun x ↦ ‖(δ : ℂ) * critMode x‖ ^ 2) =
        fun x ↦ δ ^ 2 * ‖critMode x‖ ^ 2 from funext fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs],
      intervalIntegral.integral_const_mul, ← l2SqNorm_apply, l2SqNorm_critMode]; ring
  have hl2_u₀_pos : 0 < l2SqNorm u₀ := by rw [hl2_u₀]; positivity
  have hexpT : 4 * max 1 C_claim ≤ Real.exp T := by
    have hlog : Real.log (4 * max 1 C_claim) ≤ T := le_max_right _ _
    have hm_pos : 0 < 4 * max 1 C_claim := by positivity
    exact (Real.exp_log hm_pos).symm.trans_le (Real.exp_le_exp.2 hlog)
  have hC_bound : C_claim * l2SqNorm u₀ * Real.exp (-T) ≤ (3 / 8) * δ ^ 2 := by
    rw [hl2_u₀, Real.exp_neg]
    have hm : C_claim ≤ max 1 C_claim := le_max_right _ _
    have hm1 : 1 ≤ max 1 C_claim := le_max_left _ _
    have hinv : (Real.exp T)⁻¹ ≤ (4 * max 1 C_claim)⁻¹ := inv_anti₀ (by positivity) hexpT
    calc C_claim * ((3 / 2) * δ ^ 2) * (Real.exp T)⁻¹
        ≤ (max 1 C_claim) * ((3 / 2) * δ ^ 2) * (4 * max 1 C_claim)⁻¹ := by gcongr
      _ = (3 / 8) * δ ^ 2 := by field_simp [show max 1 C_claim ≠ 0 by linarith]; norm_num
  exact ⟨T, hT, u₀, hu₀_cd, hc0, hl2_u₀_pos, u, hu_sol, by linarith [sq_pos_of_pos hδ_pos]⟩

end Section5NonlinearCounterexample

end Papers.arxiv_2406_18793
