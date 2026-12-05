module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.OutputFeedbackISS

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Joint Non-Vacuity Witnesses

Constructs an explicit nonzero, genuinely time-varying solution tuple for the reaction coefficient
`λ(t) = 1 + exp(-t)`, design parameters `c₀ = 10`, `q = 3π/4`, `p₀ = 6`, decay rate `σ = 1`,
horizon `T = 1`, plant trajectory `u(x, t) = (1 + x²) exp(-t)`, nonzero observer target trajectory
`\hat{w}(x, t) = sin(q(1 - x)) exp(-(q² + c₀ - 1)t - exp(-t))`, and inverse-Volterra observer
trajectory `\hat{u}`, verifying joint satisfiability of all hypotheses and positive norms in all
main target, state-feedback, estimation-error, observer-target, and output-feedback ISS results.

## Main declarations

* `witnessC0`, `witnessQ`, `witnessP0`, `witnessSigma`, `witnessT`, `witnessLam`, `witnessP`.
* `witnessU`, `witnessU0`, `witnessD0`, `witnessF`, `witnessD1SF`, `witnessW`.
* `witnessWHat`, `witnessUHat`, `witnessUHat0`, `witnessUTilde`, `witnessDm`, `witnessD1OF`.
* `witness_joint_nonvacuity`: verifies admissibility, compatibility, all PDE solution predicates,
  strict positivity of initial and terminal norms, and concrete instantiations of
  `proposition_3_3_target_iss`, `theorem_3_4_state_feedback_iss`, `theorem_4_4_error_iss`,
  `proposition_5_2_observer_target_iss`, `theorem_5_3_output_feedback_iss`, and
  `theorem_5_3_output_feedback_closedloop_plant_observer`.

## Source correspondence

* Non-vacuity sanity check for `ISS_Dirichlet_arxiv_0617.tex`
  (`arXiv:2406.11264`, §§2–5).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Parameters, Time-Varying Reaction Coefficient, and Observer Gains -/

/-- Concrete design reaction bound `c₀ = 10`. -/
def witnessC0 : ℝ := 10

/-- Concrete Robin boundary parameter `q = 3π / 4 > 0`. -/
def witnessQ : ℝ := 3 * Real.pi / 4

/-- Concrete scalar observer gain `p₀ = 6`. -/
def witnessP0 : ℝ := 6

/-- Concrete exponential decay rate `σ = 1`. -/
def witnessSigma : ℝ := 1

/-- Concrete positive horizon `T = 1`. -/
def witnessT : ℝ := 1

/-- Non-constant time-varying reaction coefficient `λ(t) := 1 + exp(-t)`. -/
def witnessLam (t : ℝ) : ℝ := 1 + Real.exp (-t)

/-- Concrete distributed observer gain `p(x) := observerGainP 10 (3π/4) 6 x`. -/
def witnessP : ℝ → ℝ := observerGainP witnessC0 witnessQ witnessP0

theorem witnessC0_def : witnessC0 = 10 := by rfl

theorem witnessQ_def : witnessQ = 3 * Real.pi / 4 := by rfl

theorem witnessP0_def : witnessP0 = 6 := by rfl

theorem witnessSigma_def : witnessSigma = 1 := by rfl

theorem witnessT_def : witnessT = 1 := by rfl

theorem witnessLam_def (t : ℝ) : witnessLam t = 1 + Real.exp (-t) := by rfl

theorem witnessP_def : witnessP = observerGainP witnessC0 witnessQ witnessP0 := by rfl

/-- Positivity of `witnessC0`. -/
theorem witnessC0_pos : 0 < witnessC0 := by rw [witnessC0_def]; norm_num

/-- Positivity of `witnessQ`. -/
theorem witnessQ_pos : 0 < witnessQ := by rw [witnessQ_def]; positivity

/-- Positivity of `witnessSigma`. -/
theorem witnessSigma_pos : 0 < witnessSigma := by rw [witnessSigma_def]; norm_num

/-- Positivity of `witnessT`. -/
theorem witnessT_pos : 0 < witnessT := by rw [witnessT_def]; norm_num

/-- Verification that `witnessLam` is genuinely non-constant on `[0, ∞)`. -/
theorem witnessLam_ne_const : witnessLam 0 ≠ witnessLam 1 := by
  rw [witnessLam_def, witnessLam_def]
  intro h
  have h1 : Real.exp (-0 : ℝ) = Real.exp (-1) := by linarith
  have hlt : Real.exp (-1 : ℝ) < Real.exp (-0 : ℝ) := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- Admissibility of `witnessLam` for design constant `witnessC0 = 10`. -/
theorem witness_isAdmissibleLambda : IsAdmissibleLambda witnessLam witnessC0 := by
  have hlam_eq : witnessLam = fun t ↦ 1 + Real.exp (-t) := funext witnessLam_def
  have hcont : ContinuousOn witnessLam (Ici (0 : ℝ)) := by
    rw [hlam_eq]
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hne : (witnessLam '' Ici (0 : ℝ)).Nonempty := ⟨witnessLam 0, 0, le_rfl, rfl⟩
  have hle2 : ∀ y ∈ witnessLam '' Ici (0 : ℝ), y ≤ (2 : ℝ) := by
    rintro y ⟨t, ht, rfl⟩
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mem_Ici.1 ht])
    rw [witnessLam_def]
    linarith
  have hbdd : BddAbove (witnessLam '' Ici (0 : ℝ)) := ⟨2, hle2⟩
  have hsup : sSup (witnessLam '' Ici (0 : ℝ)) ≤ 2 := csSup_le hne hle2
  rw [isAdmissibleLambda_iff]
  refine ⟨hcont, hbdd, witnessC0_pos, ?_⟩
  rw [witnessC0_def]
  linarith

/-- Exact infimum value `cUnder witnessLam witnessC0 = 8`. -/
theorem witness_cUnder : cUnder witnessLam witnessC0 = 8 := by
  rw [cUnder_def]
  have hne : ((fun t ↦ witnessC0 - witnessLam t) '' Ici (0 : ℝ)).Nonempty :=
    ⟨witnessC0 - witnessLam 0, 0, le_rfl, rfl⟩
  have hge8 : ∀ y ∈ (fun t ↦ witnessC0 - witnessLam t) '' Ici (0 : ℝ), (8 : ℝ) ≤ y := by
    rintro y ⟨t, ht, rfl⟩
    dsimp only
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mem_Ici.1 ht])
    rw [witnessC0_def, witnessLam_def]
    linarith
  have hle8 : sInf ((fun t ↦ witnessC0 - witnessLam t) '' Ici (0 : ℝ)) ≤ 8 := by
    refine csInf_le ⟨8, hge8⟩ ?_
    refine ⟨0, le_rfl, ?_⟩
    dsimp only
    rw [witnessC0_def, witnessLam_def]
    norm_num
  exact le_antisymm hle8 (le_csInf hne hge8)

/-- Verification of `witnessSigma < cUnder witnessLam witnessC0`. -/
theorem witness_sigma_lt_cUnder : witnessSigma < cUnder witnessLam witnessC0 := by
  rw [witness_cUnder, witnessSigma_def]
  norm_num

/-- Admissibility of the scalar observer gain `witnessP0 = 6`. -/
theorem witness_isAdmissibleObserverP0 :
    IsAdmissibleObserverP0 witnessC0 witnessQ witnessP0 := by
  rw [isAdmissibleObserverP0_iff_half, witnessC0_def, witnessP0_def]
  linarith [witnessQ_pos]

/-- Satisfaction of the observer gain integral equation by `witnessP`. -/
theorem witness_isObserverGainSol :
    IsObserverGainSol witnessC0 witnessQ witnessP0 witnessP := by
  rw [witnessP_def]
  exact observerGainP_isObserverGainSol witnessC0 witnessQ witnessP0

/-! ### 2. Concrete Plant, Observer, and Error Trajectories -/

/-- Explicit nonzero time-varying plant state `u(x, t) := (1 + x²) exp(-t)`. -/
def witnessU (p : ℝ × ℝ) : ℝ := (1 + p.1 ^ 2) * Real.exp (-p.2)

/-- Explicit initial datum `u₀(x) := 1 + x²`. -/
def witnessU0 (x : ℝ) : ℝ := 1 + x ^ 2

/-- Explicit nonzero Robin boundary disturbance `d₀(t) := -q exp(-t)`. -/
def witnessD0 (t : ℝ) : ℝ := -witnessQ * Real.exp (-t)

/-- Explicit nonzero in-domain forcing matching `u_t - u_{xx} - λ(t) u`. -/
def witnessF (p : ℝ × ℝ) : ℝ :=
  (-(1 + p.1 ^ 2) - 2 - witnessLam p.2 * (1 + p.1 ^ 2)) * Real.exp (-p.2)

/-- State-feedback Dirichlet boundary disturbance `d_1^{SF}(t) := 2 exp(-t) - U_SF(t)`. -/
def witnessD1SF (t : ℝ) : ℝ :=
  2 * Real.exp (-t) - stateFeedbackLaw (kernelK witnessC0 witnessQ) witnessU t

/-- Forward-Volterra plant target trajectory `w := volterraFwd k u`. -/
def witnessW : ℝ × ℝ → ℝ :=
  volterraFwd (kernelK witnessC0 witnessQ) witnessU

/-- Explicit nonzero observer target trajectory `\hat{w}(x, t) := sin(q(1 - x)) ψ(t)` solving the
homogeneous Robin-Dirichlet target PDE with zero boundary noise. -/
def witnessWHat (p : ℝ × ℝ) : ℝ :=
  Real.sin (witnessQ * (1 - p.1)) *
    Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * p.2 - Real.exp (-p.2))

/-- Inverse-Volterra observer state `\hat{u} := volterraBwd l \hat{w}`. -/
def witnessUHat : ℝ × ℝ → ℝ :=
  volterraBwd (kernelL witnessC0 witnessQ) witnessWHat

/-- Observer initial datum `\hat{u}_0(x) := volterraBwd01 l (\hat{w}(·, 0)) x`. -/
def witnessUHat0 : ℝ → ℝ :=
  volterraBwd01 (kernelL witnessC0 witnessQ) (fun z ↦ witnessWHat (z, 0))

/-- State estimation error `\tilde{u} := u - \hat{u}`. -/
def witnessUTilde (p : ℝ × ℝ) : ℝ := witnessU p - witnessUHat p

/-- Measurement noise `d_m(t) := \hat{w}(0, t) - u(0, t)` so `y(t) - \hat{u}(0, t) = 0`. -/
def witnessDm (t : ℝ) : ℝ := witnessWHat (0, t) - witnessU (0, t)

/-- Output-feedback Dirichlet boundary disturbance `d_1^{OF}(t) := 2 exp(-t) - U_OF(t)`. -/
def witnessD1OF (t : ℝ) : ℝ :=
  2 * Real.exp (-t) - outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat t

theorem witnessU_def (p : ℝ × ℝ) : witnessU p = (1 + p.1 ^ 2) * Real.exp (-p.2) := by rfl

theorem witnessU0_def (x : ℝ) : witnessU0 x = 1 + x ^ 2 := by rfl

theorem witnessD0_def (t : ℝ) : witnessD0 t = -witnessQ * Real.exp (-t) := by rfl

theorem witnessF_def (p : ℝ × ℝ) :
    witnessF p = (-(1 + p.1 ^ 2) - 2 - witnessLam p.2 * (1 + p.1 ^ 2)) * Real.exp (-p.2) := by
  rfl

theorem witnessD1SF_def (t : ℝ) :
    witnessD1SF t = 2 * Real.exp (-t) - stateFeedbackLaw (kernelK witnessC0 witnessQ) witnessU t :=
  by rfl

theorem witnessW_def : witnessW = volterraFwd (kernelK witnessC0 witnessQ) witnessU := by rfl

theorem witnessWHat_def (p : ℝ × ℝ) :
    witnessWHat p =
      Real.sin (witnessQ * (1 - p.1)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * p.2 - Real.exp (-p.2)) := by rfl

theorem witnessUHat_def : witnessUHat = volterraBwd (kernelL witnessC0 witnessQ) witnessWHat := by
  rfl

theorem witnessUHat0_def :
    witnessUHat0 = volterraBwd01 (kernelL witnessC0 witnessQ) (fun z ↦ witnessWHat (z, 0)) := by
  rfl

theorem witnessUTilde_def (p : ℝ × ℝ) : witnessUTilde p = witnessU p - witnessUHat p := by rfl

theorem witnessDm_def (t : ℝ) : witnessDm t = witnessWHat (0, t) - witnessU (0, t) := by rfl

theorem witnessD1OF_def (t : ℝ) :
    witnessD1OF t =
      2 * Real.exp (-t) - outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat t := by rfl

/-! ### 3. Regularity, Compatibility, and PDE Solution Verification -/

private theorem contDiff_witnessU : ContDiff ℝ ∞ witnessU := by
  have heq : witnessU = fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2) * Real.exp (-p.2) := funext witnessU_def
  rw [heq]
  fun_prop

private theorem contDiff_witnessWHat : ContDiff ℝ ∞ witnessWHat := by
  have heq : witnessWHat = fun p : ℝ × ℝ ↦
      Real.sin (witnessQ * (1 - p.1)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * p.2 - Real.exp (-p.2)) :=
    funext witnessWHat_def
  rw [heq]
  fun_prop

/-- Continuity of `witnessF` on `qtClosed T`. -/
theorem continuousOn_witnessF (T : ℝ) : ContinuousOn witnessF (qtClosed T) := by
  have heq : witnessF = fun p : ℝ × ℝ ↦
      (-(1 + p.1 ^ 2) - 2 - (1 + Real.exp (-p.2)) * (1 + p.1 ^ 2)) * Real.exp (-p.2) := by
    ext p
    rw [witnessF_def, witnessLam_def]
  rw [heq]
  fun_prop

/-- Continuity of `witnessD0` on `[0, T]`. -/
theorem continuousOn_witnessD0 (T : ℝ) : ContinuousOn witnessD0 (Icc (0 : ℝ) T) := by
  have heq : witnessD0 = fun t : ℝ ↦ -witnessQ * Real.exp (-t) := funext witnessD0_def
  rw [heq]
  fun_prop

/-- Continuity of `witnessU0` on `[0, 1]`. -/
theorem continuousOn_witnessU0 : ContinuousOn witnessU0 (Icc (0 : ℝ) 1) := by
  have heq : witnessU0 = fun x : ℝ ↦ 1 + x ^ 2 := funext witnessU0_def
  rw [heq]
  fun_prop

/-- Continuity of `witnessDm` on `[0, T]`. -/
theorem continuousOn_witnessDm (T : ℝ) : ContinuousOn witnessDm (Icc (0 : ℝ) T) := by
  have heq : witnessDm = fun t : ℝ ↦ witnessWHat (0, t) - witnessU (0, t) := funext witnessDm_def
  rw [heq]
  exact ((contDiff_witnessWHat.continuous.comp (continuous_const.prodMk continuous_id)).sub
    (contDiff_witnessU.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn

/-- Continuity of `witnessUHat` on `qtClosed T`. -/
theorem continuousOn_witnessUHat (T : ℝ) : ContinuousOn witnessUHat (qtClosed T) := by
  have hL : ContinuousOn (kernelL witnessC0 witnessQ) kernelTriangle :=
    (contDiff_kernelL witnessC0 witnessQ).continuous.continuousOn
  rw [witnessUHat_def]
  exact continuousOn_volterraBwd hL contDiff_witnessWHat.continuous.continuousOn

/-- Continuity of `witnessUHat0` on `[0, 1]`. -/
theorem continuousOn_witnessUHat0 : ContinuousOn witnessUHat0 (Icc (0 : ℝ) 1) := by
  have hL : ContinuousOn (kernelL witnessC0 witnessQ) kernelTriangle :=
    (contDiff_kernelL witnessC0 witnessQ).continuous.continuousOn
  have hw0 : ContinuousOn (fun z ↦ witnessWHat (z, 0)) (Icc (0 : ℝ) 1) :=
    (contDiff_witnessWHat.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [witnessUHat0_def]
  exact continuousOn_volterraBwd01 hL hw0

/-- Continuity of `witnessD1SF` on `[0, T]`. -/
theorem continuousOn_witnessD1SF (T : ℝ) : ContinuousOn witnessD1SF (Icc (0 : ℝ) T) := by
  have heq : witnessD1SF = fun t ↦
      (2 - ∫ z in (0 : ℝ)..1, kernelK witnessC0 witnessQ (1, z) * (1 + z ^ 2)) *
        Real.exp (-t) := by
    ext t
    rw [witnessD1SF_def, stateFeedbackLaw_apply]
    have hint : (∫ z in (0 : ℝ)..1, kernelK witnessC0 witnessQ (1, z) * witnessU (z, t)) =
        (∫ z in (0 : ℝ)..1, kernelK witnessC0 witnessQ (1, z) * (1 + z ^ 2)) *
          Real.exp (-t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [witnessU_def]
      ring
    rw [hint]
    ring
  rw [heq]
  fun_prop

/-- Continuity of `witnessD1OF` on `[0, T]` when `0 ≤ T`. -/
theorem continuousOn_witnessD1OF {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn witnessD1OF (Icc (0 : ℝ) T) := by
  have hK : Continuous (kernelK witnessC0 witnessQ) :=
    (contDiff_kernelK witnessC0 witnessQ).continuous
  let uExt : ℝ × ℝ → ℝ := fun q ↦ witnessUHat (max 0 (min 1 q.1), max 0 (min T q.2))
  have huExt_cont : Continuous uExt := by
    refine (continuousOn_witnessUHat T).comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))) fun q ↦ ?_
    exact mem_qtClosed_iff.2
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
       ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩
  let H : ℝ → ℝ → ℝ := fun t z ↦ kernelK witnessC0 witnessQ (1, z) * uExt (z, t)
  have hH_cont : Continuous H.uncurry :=
    (hK.comp (continuous_const.prodMk continuous_snd)).mul
      (huExt_cont.comp (continuous_snd.prodMk continuous_fst))
  have hInt_cont : Continuous fun t ↦ ∫ z in (0 : ℝ)..1, H t z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont 0 1
  have hU_cont : ContinuousOn
      (outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat) (Icc (0 : ℝ) T) := by
    refine hInt_cont.continuousOn.congr fun t ht ↦ ?_
    rw [outputFeedbackLaw_apply]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hz
    have hzx : max (0 : ℝ) (min 1 z) = z := by
      rw [min_eq_right hz.2, max_eq_right hz.1]
    have htt : max (0 : ℝ) (min T t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    simp [H, uExt, hzx, htt]
  have heq : witnessD1OF = fun t ↦
      2 * Real.exp (-t) - outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat t :=
    funext witnessD1OF_def
  rw [heq]
  exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.sub hU_cont

private theorem isC21On_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (T : ℝ) :
    IsC21On F T := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by simp)
  have hPF_cd : ContDiff ℝ 1 (partialFst F) :=
    contDiffOn_univ.1 ((hF2.contDiffOn).partialFst isOpen_univ)
  have hPPF_cd : ContDiff ℝ 0 (partialFst (partialFst F)) :=
    contDiffOn_univ.1 ((hPF_cd.contDiffOn).partialFst isOpen_univ)
  have hPS_cd : ContDiff ℝ 0 (partialSnd F) :=
    contDiffOn_univ.1 ((hF1.contDiffOn).partialSnd isOpen_univ)
  have hSpat_eq : EqOn (spatialDeriv F) (partialFst F) (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) T) := by
    rintro ⟨x, t⟩ ⟨hx, _⟩
    have hd : HasDerivAt (fun y ↦ F (y, t)) (partialFst F (x, t)) x := by
      have hfd := (hF2.differentiable (by simp) (x, t)).hasFDerivAt
      simpa [hfd.partialFst_eq] using hfd.hasDerivAt_fst
    rw [spatialDeriv_def, (hd.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin
      (uniqueDiffOn_Ici (0 : ℝ) x hx.1)]
  rw [isC21On_iff]
  refine ⟨hF.continuous.continuousOn, ?_, hPF_cd.continuous.continuousOn, ?_,
    hPPF_cd.continuous.continuousOn, ?_, hPS_cd.continuous.continuousOn, ?_,
    hPF_cd.continuous.continuousOn.congr hSpat_eq⟩
  · intro p _
    exact (hF2.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const p.2))
      p.1
  · intro p _
    exact (hPF_cd.differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const p.2)) p.1
  · intro p _
    exact (hF2.differentiable (by simp)).comp ((differentiable_const p.1).prodMk differentiable_id)
      p.2
  · intro t _
    exact ((hF2.differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const t)) 0).differentiableWithinAt

private theorem partialFst_witnessU (x t : ℝ) :
    partialFst witnessU (x, t) = 2 * x * Real.exp (-t) := by
  have heq : (fun y ↦ witnessU (y, t)) = fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-t) :=
    funext fun y ↦ witnessU_def (y, t)
  have hp : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
  rw [partialFst_def, heq]
  exact (hp.mul_const (Real.exp (-t))).deriv

private theorem partialFst_partialFst_witnessU (x t : ℝ) :
    partialFst (partialFst witnessU) (x, t) = 2 * Real.exp (-t) := by
  have heq : (fun y ↦ partialFst witnessU (y, t)) = fun y ↦ 2 * y * Real.exp (-t) :=
    funext fun y ↦ partialFst_witnessU y t
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.exp (-t)) (2 * Real.exp (-t)) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).mul_const (Real.exp (-t))
  rw [partialFst_def, heq]
  exact hd.deriv

private theorem partialSnd_witnessU (x t : ℝ) :
    partialSnd witnessU (x, t) = -(1 + x ^ 2) * Real.exp (-t) := by
  have heq : (fun s ↦ witnessU (x, s)) = fun s : ℝ ↦ (1 + x ^ 2) * Real.exp (-s) :=
    funext fun s ↦ witnessU_def (x, s)
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + x ^ 2) * Real.exp (-s))
      (-(1 + x ^ 2) * Real.exp (-t)) t := by
    refine (he.const_mul (1 + x ^ 2)).congr_deriv ?_
    ring
  rw [partialSnd_def, heq]
  exact hd.deriv

private theorem spatialDeriv_witnessU_zero (t : ℝ) :
    spatialDeriv witnessU (0, t) = 0 := by
  have heq : (fun y ↦ witnessU (y, t)) = fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-t) :=
    funext fun y ↦ witnessU_def (y, t)
  have hd : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-t)) 0 0 := by
    have hp : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
    simpa using hp.mul_const (Real.exp (-t))
  rw [spatialDeriv_def, heq, (hd.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin
    (uniqueDiffWithinAt_Ici 0)]

private theorem witnessU_pde (pt : ℝ × ℝ) :
    partialSnd witnessU pt =
      partialFst (partialFst witnessU) pt + witnessLam pt.2 * witnessU pt + witnessF pt := by
  rcases pt with ⟨x, t⟩
  rw [partialSnd_witnessU, partialFst_partialFst_witnessU, witnessU_def, witnessF_def]
  ring

/-- Verification that `witnessU` solves the state-feedback closed-loop plant PDE. -/
theorem witness_isPlantSol_SF :
    IsPlantSol witnessLam witnessQ witnessF witnessD0 witnessD1SF witnessU0
      (stateFeedbackLaw (kernelK witnessC0 witnessQ) witnessU) witnessU witnessT := by
  rw [isPlantSol_iff]
  refine ⟨isC21On_of_contDiff contDiff_witnessU witnessT, fun pt _ ↦ witnessU_pde pt,
    ?_, ?_, ?_⟩
  · intro t _
    rw [spatialDeriv_witnessU_zero, witnessU_def, witnessD0_def]
    ring
  · intro t _
    rw [witnessU_def, witnessD1SF_def]
    ring
  · intro x _
    rw [witnessU_def, witnessU0_def]
    simp

/-- Verification that `witnessU` solves the output-feedback closed-loop plant PDE. -/
theorem witness_isPlantSol_OF :
    IsPlantSol witnessLam witnessQ witnessF witnessD0 witnessD1OF witnessU0
      (outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat) witnessU witnessT := by
  rw [isPlantSol_iff]
  refine ⟨isC21On_of_contDiff contDiff_witnessU witnessT, fun pt _ ↦ witnessU_pde pt,
    ?_, ?_, ?_⟩
  · intro t _
    rw [spatialDeriv_witnessU_zero, witnessU_def, witnessD0_def]
    ring
  · intro t _
    rw [witnessU_def, witnessD1OF_def]
    ring
  · intro x _
    rw [witnessU_def, witnessU0_def]
    simp

/-- Verification that `witnessW` solves the plant target PDE under state feedback. -/
theorem witness_isPlantTargetSol_SF :
    IsPlantTargetSol (kernelK witnessC0 witnessQ) witnessLam witnessC0 witnessQ
      witnessF witnessD0 witnessD1SF witnessU0 witnessW witnessT := by
  have hlam : ContinuousOn witnessLam (Icc (0 : ℝ) witnessT) :=
    (isAdmissibleLambda_iff.1 witness_isAdmissibleLambda).1.mono fun _ ht ↦ ht.1
  rw [witnessW_def]
  exact lemma_3_2_plant_to_target hlam (continuousOn_witnessF witnessT) witness_isPlantSol_SF

/-- Verification of initial-boundary compatibility for `witnessU0` under state feedback. -/
theorem witness_isPlantCompatible_SF :
    IsPlantCompatible (kernelK witnessC0 witnessQ) witnessQ witnessD0 witnessD1SF witnessU0 := by
  rw [isPlantCompatible_iff]
  refine ⟨?_, ?_⟩
  · have heq : witnessU0 = fun x : ℝ ↦ 1 + x ^ 2 := funext witnessU0_def
    have hd : HasDerivWithinAt (fun x : ℝ ↦ 1 + x ^ 2) 0 (Ici (0 : ℝ)) 0 := by
      have h : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      exact h.hasDerivWithinAt
    rw [heq, hd.derivWithin (uniqueDiffWithinAt_Ici 0), witnessD0_def]
    simp
  · have hsf0 : stateFeedbackLaw (kernelK witnessC0 witnessQ) witnessU 0 =
        ∫ z in (0 : ℝ)..1, kernelK witnessC0 witnessQ (1, z) * witnessU0 z := by
      rw [stateFeedbackLaw_apply]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [witnessU_def, witnessU0_def]
      simp
    rw [witnessD1SF_def, hsf0, witnessU0_def]
    norm_num

private theorem cos_witnessQ_eq : -Real.cos witnessQ = Real.sin witnessQ := by
  have hpi : witnessQ = Real.pi / 4 + Real.pi / 2 := by
    rw [witnessQ_def]
    ring
  rw [hpi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  ring

private theorem partialFst_witnessWHat (x t : ℝ) :
    partialFst witnessWHat (x, t) =
      -witnessQ * Real.cos (witnessQ * (1 - x)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t)) := by
  have heq : (fun y ↦ witnessWHat (y, t)) = fun y ↦
      Real.sin (witnessQ * (1 - y)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t)) :=
    funext fun y ↦ witnessWHat_def (y, t)
  have harg : HasDerivAt (fun y : ℝ ↦ witnessQ * (1 - y)) (-witnessQ) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul witnessQ
  have hsin : HasDerivAt (fun y ↦ Real.sin (witnessQ * (1 - y)))
      (Real.cos (witnessQ * (1 - x)) * (-witnessQ)) x :=
    (Real.hasDerivAt_sin _).comp x harg
  rw [partialFst_def, heq]
  exact ((hsin.mul_const _).congr_deriv (by ring)).deriv

private theorem partialFst_partialFst_witnessWHat (x t : ℝ) :
    partialFst (partialFst witnessWHat) (x, t) = -(witnessQ ^ 2) * witnessWHat (x, t) := by
  have heq : (fun y ↦ partialFst witnessWHat (y, t)) = fun y ↦
      -witnessQ * Real.cos (witnessQ * (1 - y)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t)) :=
    funext fun y ↦ partialFst_witnessWHat y t
  have harg : HasDerivAt (fun y : ℝ ↦ witnessQ * (1 - y)) (-witnessQ) x := by
    simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul witnessQ
  have hcos : HasDerivAt (fun y ↦ Real.cos (witnessQ * (1 - y)))
      (-Real.sin (witnessQ * (1 - x)) * (-witnessQ)) x :=
    (Real.hasDerivAt_cos _).comp x harg
  have hd : HasDerivAt
      (fun y ↦ -witnessQ * Real.cos (witnessQ * (1 - y)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t)))
      (-(witnessQ ^ 2) * witnessWHat (x, t)) x := by
    refine ((hcos.const_mul (-witnessQ)).mul_const _).congr_deriv ?_
    rw [witnessWHat_def]
    ring
  rw [partialFst_def, heq]
  exact hd.deriv

private theorem partialSnd_witnessWHat (x t : ℝ) :
    partialSnd witnessWHat (x, t) =
      (-(witnessQ ^ 2) - cFun witnessLam witnessC0 t) * witnessWHat (x, t) := by
  have heq : (fun s ↦ witnessWHat (x, s)) = fun s ↦
      Real.sin (witnessQ * (1 - x)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * s - Real.exp (-s)) :=
    funext fun s ↦ witnessWHat_def (x, s)
  have h1 : HasDerivAt (fun s : ℝ ↦ -(witnessQ ^ 2 + witnessC0 - 1) * s)
      (-(witnessQ ^ 2 + witnessC0 - 1)) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(witnessQ ^ 2 + witnessC0 - 1))
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have harg : HasDerivAt (fun s : ℝ ↦ -(witnessQ ^ 2 + witnessC0 - 1) * s - Real.exp (-s))
      (-(witnessQ ^ 2 + witnessC0 - 1) - (-Real.exp (-t))) t := h1.fun_sub h2
  have hd : HasDerivAt
      (fun s ↦ Real.sin (witnessQ * (1 - x)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * s - Real.exp (-s)))
      ((-(witnessQ ^ 2) - cFun witnessLam witnessC0 t) * witnessWHat (x, t)) t := by
    refine (harg.exp.const_mul (Real.sin (witnessQ * (1 - x)))).congr_deriv ?_
    rw [witnessWHat_def, cFun_apply, witnessLam_def]
    ring
  rw [partialSnd_def, heq]
  exact hd.deriv

private theorem witnessWHat_spatialDeriv_zero (t : ℝ) :
    spatialDeriv witnessWHat (0, t) = witnessQ * witnessWHat (0, t) := by
  have hd : HasDerivAt (fun y ↦ witnessWHat (y, t)) (partialFst witnessWHat (0, t)) 0 := by
    have h2 : ContDiff ℝ 2 witnessWHat := contDiff_witnessWHat.of_le (by simp)
    have hfd := (h2.differentiable (by simp) (0, t)).hasFDerivAt
    simpa [hfd.partialFst_eq] using hfd.hasDerivAt_fst
  rw [spatialDeriv_def, (hd.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin
    (uniqueDiffWithinAt_Ici 0), partialFst_witnessWHat, witnessWHat_def]
  have hcos := cos_witnessQ_eq
  calc -witnessQ * Real.cos (witnessQ * (1 - 0)) *
        Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t))
      = witnessQ * (-Real.cos witnessQ) *
          Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t)) := by
        rw [sub_zero, mul_one]; ring
    _ = witnessQ * (Real.sin (witnessQ * (1 - 0)) *
          Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * t - Real.exp (-t))) := by
        rw [hcos, sub_zero, mul_one]; ring

/-- Verification that `witnessWHat` solves the observer target PDE driven by `witnessDm` and
`witnessUTilde`. -/
theorem witness_isObserverTargetSol :
    IsObserverTargetSol (kernelK witnessC0 witnessQ) witnessP witnessLam witnessC0 witnessQ
      witnessP0 witnessDm witnessUHat0 witnessUTilde witnessWHat witnessT := by
  have htrace : ∀ t : ℝ, witnessDm t + witnessUTilde (0, t) = 0 := fun t ↦ by
    rw [witnessDm_def, witnessUTilde_def, witnessUHat_def, volterraBwd_zero_left]
    ring
  have hw0 : ContinuousOn (fun z ↦ witnessWHat (z, 0)) (Icc (0 : ℝ) 1) :=
    (contDiff_witnessWHat.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [isObserverTargetSol_iff]
  refine ⟨isC21On_of_contDiff contDiff_witnessWHat witnessT, ?_, ?_, ?_, ?_⟩
  · intro pt _
    rw [partialSnd_witnessWHat, partialFst_partialFst_witnessWHat,
      observerBrevePsi_eq_observerKp_mul]
    have h0 : observerKp (kernelK witnessC0 witnessQ) witnessP witnessP0 pt.1 * witnessDm pt.2 +
        observerKp (kernelK witnessC0 witnessQ) witnessP witnessP0 pt.1 *
          witnessUTilde (0, pt.2) = 0 := by
      have ht := htrace pt.2
      calc observerKp (kernelK witnessC0 witnessQ) witnessP witnessP0 pt.1 * witnessDm pt.2 +
            observerKp (kernelK witnessC0 witnessQ) witnessP witnessP0 pt.1 *
              witnessUTilde (0, pt.2)
          = observerKp (kernelK witnessC0 witnessQ) witnessP witnessP0 pt.1 *
              (witnessDm pt.2 + witnessUTilde (0, pt.2)) := by ring
        _ = 0 := by rw [ht, mul_zero]
    linarith
  · intro t _
    rw [witnessWHat_spatialDeriv_zero]
    have ht := htrace t
    linarith [congrArg (-witnessP0 * ·) ht]
  · intro t _
    rw [witnessWHat_def]
    simp
  · intro x hx
    rw [witnessUHat0_def]
    exact (volterraFwd01_volterraBwd01_eqOn hw0 (Ioo_subset_Icc_self hx)).symm

/-- Verification that `witnessUHat` solves the observer PDE under output feedback. -/
theorem witness_isObserverSol :
    IsObserverSol witnessLam witnessQ witnessP0 witnessP witnessDm witnessUHat0
      (outputFeedbackLaw (kernelK witnessC0 witnessQ) witnessUHat)
      witnessU witnessUHat witnessT := by
  have hp_sol := (isObserverGainSol_iff.1 witness_isObserverGainSol).1
  have hlam : ContinuousOn witnessLam (Icc (0 : ℝ) witnessT) :=
    (isAdmissibleLambda_iff.1 witness_isAdmissibleLambda).1.mono fun _ ht ↦ ht.1
  have hu_cont : ContinuousOn (fun t ↦ witnessU (0, t)) (Ioo (0 : ℝ) witnessT) :=
    (contDiff_witnessU.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have huHat_cont : ContinuousOn witnessUHat (qtClosed witnessT) :=
    continuousOn_witnessUHat witnessT
  have huT0_cont : ContinuousOn (fun t ↦ witnessUTilde (0, t)) (Ioo (0 : ℝ) witnessT) := by
    have heq : (fun t ↦ witnessUTilde (0, t)) = fun t ↦ witnessU (0, t) - witnessUHat (0, t) :=
      funext fun t ↦ witnessUTilde_def (0, t)
    rw [heq]
    exact hu_cont.sub (huHat_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      mem_qtClosed_iff.2 ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self ht⟩)
  have htrace : ∀ t ∈ Ioo (0 : ℝ) witnessT,
      witnessUTilde (0, t) = witnessU (0, t) - witnessWHat (0, t) := fun t _ ↦ by
    rw [witnessUTilde_def, witnessUHat_def, volterraBwd_zero_left]
  have hres := lemma_5_1_target_to_observer hp_sol hlam (continuousOn_witnessDm witnessT)
    continuousOn_witnessUHat0 huT0_cont htrace witness_isObserverTargetSol
  simpa [← witnessUHat_def] using hres.1

/-- Verification that `witnessUTilde` solves the state estimation error PDE. -/
theorem witness_isErrorSol :
    IsErrorSol witnessLam witnessQ witnessP0 witnessP witnessF witnessD0 witnessD1OF witnessDm
      witnessU0 witnessUHat0 witnessUTilde witnessT := by
  have heq : witnessUTilde = fun pt ↦ witnessU pt - witnessUHat pt := funext witnessUTilde_def
  rw [heq]
  exact witness_isPlantSol_OF.sub_isObserverSol_isErrorSol witness_isObserverSol

/-- Verification of initial-boundary compatibility for `witnessUHat0` in the observer system. -/
theorem witness_isObserverCompatible :
    IsObserverCompatible (kernelK witnessC0 witnessQ) witnessQ witnessP0
      witnessDm witnessU0 witnessUHat0 := by
  rw [isObserverCompatible_iff]
  refine ⟨?_, ?_⟩
  · let wConst : ℝ × ℝ → ℝ := fun p ↦ witnessWHat (p.1, 0)
    have huHat0_eq : ∀ x : ℝ,
        witnessUHat0 x = volterraBwd (kernelL witnessC0 witnessQ) wConst (x, 1 / 2) :=
      fun x ↦ by
        rw [witnessUHat0_def, volterraBwd01_apply, volterraBwd_apply]
    have hwConst_cd : ContDiff ℝ ∞ wConst :=
      contDiff_witnessWHat.comp (contDiff_fst.prodMk contDiff_const)
    have hwConst_c21 : IsC21On wConst 1 := isC21On_of_contDiff hwConst_cd 1
    have hL2 : ContDiff ℝ 2 (kernelL witnessC0 witnessQ) :=
      (contDiff_kernelL witnessC0 witnessQ).of_le (by simp)
    have hspat := spatialDeriv_volterraBwd_zero hL2 hwConst_c21
      (t := (1 / 2 : ℝ)) (by norm_num)
    have hL0 : kernelL witnessC0 witnessQ (0, 0) = 0 :=
      (isKernelKTypeSolOn_iff.1 (kernelL_isKernelKTypeSolOn witnessC0 witnessQ)).2.2.2.2
    have hwConst_spat : spatialDeriv wConst (0, 1 / 2) = witnessQ * witnessWHat (0, 0) := by
      have hd : HasDerivAt (fun x ↦ wConst (x, 1 / 2)) (partialFst witnessWHat (0, 0)) 0 := by
        have h2 : ContDiff ℝ 2 witnessWHat := contDiff_witnessWHat.of_le (by simp)
        have hfd := (h2.differentiable (by simp) (0, 0)).hasFDerivAt
        simpa [wConst, hfd.partialFst_eq] using hfd.hasDerivAt_fst
      rw [spatialDeriv_def, (hd.hasDerivWithinAt (s := Ici (0 : ℝ))).derivWithin
        (uniqueDiffWithinAt_Ici 0), partialFst_witnessWHat, witnessWHat_def]
      calc -witnessQ * Real.cos (witnessQ * (1 - 0)) *
            Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * 0 - Real.exp (-0))
          = witnessQ * (-Real.cos witnessQ) * Real.exp (-1) := by
            simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero, sub_zero, mul_one]; ring
        _ = witnessQ * (Real.sin (witnessQ * (1 - 0)) *
              Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * 0 - Real.exp (-0))) := by
            rw [cos_witnessQ_eq]
            simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero, sub_zero, mul_one]; ring
    have hderiv_eq : derivWithin witnessUHat0 (Ici (0 : ℝ)) 0 =
        spatialDeriv (volterraBwd (kernelL witnessC0 witnessQ) wConst) (0, 1 / 2) := by
      rw [spatialDeriv_def]
      congr 1
      ext x
      exact huHat0_eq x
    have huHat0_zero : witnessUHat0 0 = witnessWHat (0, 0) := by
      rw [witnessUHat0_def, volterraBwd01_apply]
      simp
    have hu0_bal : witnessU0 0 + witnessDm 0 - witnessWHat (0, 0) = 0 := by
      rw [witnessU0_def, witnessDm_def, witnessU_def]
      simp
    rw [hderiv_eq, hspat, hL0, zero_mul, add_zero, hwConst_spat, huHat0_zero, hu0_bal]
    ring
  · have hw0 : ContinuousOn (fun z ↦ witnessWHat (z, 0)) (Icc (0 : ℝ) 1) :=
      (contDiff_witnessWHat.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hinv := volterraFwd01_volterraBwd01_eqOn (c₀ := witnessC0) (q := witnessQ) hw0
      (x := 1) ⟨zero_le_one, le_rfl⟩
    change volterraFwd01 (kernelK witnessC0 witnessQ) witnessUHat0 1 = witnessWHat (1, 0) at hinv
    rw [volterraFwd01_apply] at hinv
    have hw10 : witnessWHat (1, 0) = 0 := by
      rw [witnessWHat_def]
      simp
    linarith

/-! ### 4. Positivity of Witness Norms and Joint Instantiation of All Main Results -/

private theorem sin_witnessQ_pos : 0 < Real.sin witnessQ := by
  have hpi : witnessQ = Real.pi / 4 + Real.pi / 2 := by rw [witnessQ_def]; ring
  rw [hpi, Real.sin_add_pi_div_two, Real.cos_pi_div_four]
  positivity

/-- Positivity of `linfNorm01 witnessU0`. -/
theorem witnessU0_norm_pos : 0 < linfNorm01 witnessU0 := by
  have h := abs_le_linfNorm01_of_continuousOn continuousOn_witnessU0 ⟨le_rfl, zero_le_one⟩
  rw [witnessU0_def] at h
  norm_num at h
  linarith

/-- Positivity of `linfNorm01 witnessUHat0`. -/
theorem witnessUHat0_norm_pos : 0 < linfNorm01 witnessUHat0 := by
  have h0 := abs_le_linfNorm01_of_continuousOn continuousOn_witnessUHat0 ⟨le_rfl, zero_le_one⟩
  have hval : witnessUHat0 0 = witnessWHat (0, 0) := by
    rw [witnessUHat0_def, volterraBwd01_apply]
    simp
  have hpos : 0 < witnessWHat (0, 0) := by
    rw [witnessWHat_def, sub_zero, mul_one]
    exact mul_pos sin_witnessQ_pos (Real.exp_pos _)
  rw [hval, abs_of_pos hpos] at h0
  exact lt_of_lt_of_le hpos h0

/-- Positivity of `linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x)`. -/
theorem witnessUTilde0_norm_pos : 0 < linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x) := by
  have h0 := abs_le_linfNorm01_of_continuousOn
    (continuousOn_witnessU0.sub continuousOn_witnessUHat0) ⟨le_rfl, zero_le_one⟩
  have huH0 : witnessUHat0 0 = witnessWHat (0, 0) := by
    rw [witnessUHat0_def, volterraBwd01_apply]
    simp
  have hw_lt1 : witnessWHat (0, 0) < 1 := by
    rw [witnessWHat_def]
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hsin : Real.sin (witnessQ * (1 - 0)) ≤ 1 := Real.sin_le_one _
    have hpow : -(witnessQ ^ 2 + witnessC0 - 1) * 0 - Real.exp (-0) = (-1 : ℝ) := by ring_nf; simp
    rw [hpow]
    calc Real.sin (witnessQ * (1 - 0)) * Real.exp (-1)
        ≤ 1 * Real.exp (-1) := mul_le_mul_of_nonneg_right hsin (Real.exp_nonneg _)
      _ = Real.exp (-1) := one_mul _
      _ < 1 := hexp
  have hpos : 0 < witnessU0 0 - witnessUHat0 0 := by
    rw [huH0, witnessU0_def]
    norm_num
    linarith
  exact lt_of_lt_of_le hpos (h0.trans' (le_abs_self _))

/-- Positivity of `linfNorm01 (fun x ↦ witnessU (x, witnessT))`. -/
theorem witnessUT_norm_pos : 0 < linfNorm01 (fun x ↦ witnessU (x, witnessT)) := by
  have hcont : ContinuousOn (fun x ↦ witnessU (x, witnessT)) (Icc (0 : ℝ) 1) :=
    (contDiff_witnessU.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have h0 := abs_le_linfNorm01_of_continuousOn hcont ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < witnessU (0, witnessT) := by rw [witnessU_def]; positivity
  exact lt_of_lt_of_le hpos (h0.trans' (le_abs_self _))

/-- Positivity of `linfNorm01 (fun x ↦ witnessWHat (x, witnessT))`. -/
theorem witnessWHatT_norm_pos : 0 < linfNorm01 (fun x ↦ witnessWHat (x, witnessT)) := by
  have hcont : ContinuousOn (fun x ↦ witnessWHat (x, witnessT)) (Icc (0 : ℝ) 1) :=
    (contDiff_witnessWHat.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have h0 := abs_le_linfNorm01_of_continuousOn hcont ⟨le_rfl, zero_le_one⟩
  have hpos : 0 < witnessWHat (0, witnessT) := by
    rw [witnessWHat_def, sub_zero, mul_one]
    exact mul_pos sin_witnessQ_pos (Real.exp_pos _)
  exact lt_of_lt_of_le hpos (h0.trans' (le_abs_self _))

/-- Positivity of `linfNorm01 (fun x ↦ witnessUHat (x, witnessT))`. -/
theorem witnessUHatT_norm_pos : 0 < linfNorm01 (fun x ↦ witnessUHat (x, witnessT)) := by
  have hcont : ContinuousOn (fun x ↦ witnessUHat (x, witnessT)) (Icc (0 : ℝ) 1) :=
    (continuousOn_witnessUHat witnessT).comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ mem_qtClosed_iff.2 ⟨hx, ⟨witnessT_pos.le, le_rfl⟩⟩
  have h0 := abs_le_linfNorm01_of_continuousOn hcont ⟨le_rfl, zero_le_one⟩
  have huH : witnessUHat (0, witnessT) = witnessWHat (0, witnessT) := by
    rw [witnessUHat_def, volterraBwd_zero_left]
  have hpos : 0 < witnessWHat (0, witnessT) := by
    rw [witnessWHat_def, sub_zero, mul_one]
    exact mul_pos sin_witnessQ_pos (Real.exp_pos _)
  rw [huH] at h0
  exact lt_of_lt_of_le hpos (h0.trans' (le_abs_self _))

/-- Positivity of `linfNorm01 (fun x ↦ witnessUTilde (x, witnessT))`. -/
theorem witnessUTildeT_norm_pos : 0 < linfNorm01 (fun x ↦ witnessUTilde (x, witnessT)) := by
  have hcont : ContinuousOn (fun x ↦ witnessUTilde (x, witnessT)) (Icc (0 : ℝ) 1) := by
    have heq : (fun x ↦ witnessUTilde (x, witnessT)) =
        fun x ↦ witnessU (x, witnessT) - witnessUHat (x, witnessT) :=
      funext fun x ↦ witnessUTilde_def (x, witnessT)
    rw [heq]
    exact (contDiff_witnessU.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn.sub
      ((continuousOn_witnessUHat witnessT).comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ mem_qtClosed_iff.2 ⟨hx, ⟨witnessT_pos.le, le_rfl⟩⟩)
  have h0 := abs_le_linfNorm01_of_continuousOn hcont ⟨le_rfl, zero_le_one⟩
  have huH : witnessUHat (0, witnessT) = witnessWHat (0, witnessT) := by
    rw [witnessUHat_def, volterraBwd_zero_left]
  have hlt : witnessWHat (0, witnessT) < witnessU (0, witnessT) := by
    have hq_nn : 0 ≤ witnessQ ^ 2 := sq_nonneg _
    have hexp_pos : 0 < Real.exp (-witnessT) := Real.exp_pos _
    have hsin : Real.sin (witnessQ * (1 - 0)) ≤ 1 := Real.sin_le_one _
    have hexp_lt : Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * witnessT - Real.exp (-witnessT)) <
        Real.exp (-witnessT) := by
      refine Real.exp_lt_exp.2 ?_
      rw [witnessC0_def, witnessT_def]
      linarith [Real.exp_pos (-1 : ℝ)]
    have hsin_lt :
        Real.sin (witnessQ * (1 - 0)) *
            Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * witnessT - Real.exp (-witnessT)) ≤
          Real.exp (-(witnessQ ^ 2 + witnessC0 - 1) * witnessT - Real.exp (-witnessT)) := by
      simpa using mul_le_mul_of_nonneg_right hsin (Real.exp_nonneg _)
    have hfin : witnessWHat (0, witnessT) < Real.exp (-witnessT) := by
      rw [witnessWHat_def]
      linarith
    have hu_eq : witnessU (0, witnessT) = Real.exp (-witnessT) := by
      rw [witnessU_def]
      simp
    linarith
  have hpos : 0 < witnessUTilde (0, witnessT) := by
    rw [witnessUTilde_def, huH]
    linarith
  exact lt_of_lt_of_le hpos (h0.trans' (le_abs_self _))

/-- Joint non-vacuity theorem simultaneously inhabiting all hypotheses and verifying
`proposition_3_3_target_iss`, `theorem_3_4_state_feedback_iss`, `theorem_4_4_error_iss`,
`proposition_5_2_observer_target_iss`, `theorem_5_3_output_feedback_iss`, and
`theorem_5_3_output_feedback_closedloop_plant_observer` on a non-constant time-varying `λ(t)`
with strictly positive initial and terminal states and non-zero disturbances. -/
theorem witness_joint_nonvacuity :
    IsAdmissibleLambda witnessLam witnessC0 ∧
      IsAdmissibleObserverP0 witnessC0 witnessQ witnessP0 ∧
      IsObserverGainSol witnessC0 witnessQ witnessP0 witnessP ∧
      IsPlantCompatible (kernelK witnessC0 witnessQ) witnessQ
        witnessD0 witnessD1SF witnessU0 ∧
      IsObserverCompatible (kernelK witnessC0 witnessQ) witnessQ witnessP0
        witnessDm witnessU0 witnessUHat0 ∧
      witnessLam 0 ≠ witnessLam 1 ∧
      0 < linfNorm01 witnessU0 ∧
      0 < linfNorm01 witnessUHat0 ∧
      0 < linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x) ∧
      0 < linfNorm01 (fun x ↦ witnessU (x, witnessT)) ∧
      0 < linfNorm01 (fun x ↦ witnessUHat (x, witnessT)) ∧
      0 < linfNorm01 (fun x ↦ witnessUTilde (x, witnessT)) ∧
      0 < linfNorm01 (fun x ↦ witnessWHat (x, witnessT)) ∧
      (linfNorm01 (fun x ↦ witnessW (x, witnessT)) ≤
        targetISSConst witnessQ (cUnder witnessLam witnessC0) witnessSigma
            (kernelMaxNorm (kernelK witnessC0 witnessQ)) *
          (Real.exp (-witnessSigma * witnessT) *
              linfNorm01 (volterraFwd01 (kernelK witnessC0 witnessQ) witnessU0) +
            linfNormTime witnessT witnessD0 + linfNormTime witnessT witnessD1SF +
            linfNormSpacetime witnessT witnessF)) ∧
      (linfNorm01 (fun x ↦ witnessU (x, witnessT)) ≤
        stateFeedbackISSConst witnessQ (cUnder witnessLam witnessC0) witnessSigma
            (kernelMaxNorm (kernelK witnessC0 witnessQ))
            (kernelMaxNorm (kernelL witnessC0 witnessQ)) *
          (Real.exp (-witnessSigma * witnessT) * linfNorm01 witnessU0 +
            linfNormTime witnessT witnessD0 + linfNormTime witnessT witnessD1SF +
            linfNormSpacetime witnessT witnessF)) ∧
      (linfNorm01 (fun x ↦ witnessUTilde (x, witnessT)) ≤
        errorISSConst witnessQ witnessP0 (cUnder witnessLam witnessC0) witnessSigma
            (intervalMaxNorm witnessP) (kernelMaxNorm (kernelM witnessC0))
            (kernelMaxNorm (kernelN witnessC0)) *
          (Real.exp (-witnessSigma * witnessT) *
              linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x) +
            linfNormTime witnessT witnessDm + linfNormTime witnessT witnessD0 +
            linfNormTime witnessT witnessD1OF + linfNormSpacetime witnessT witnessF)) ∧
      (linfNorm01 (fun x ↦ witnessWHat (x, witnessT)) ≤
        observerTargetISSConst witnessQ witnessP0 (cUnder witnessLam witnessC0) witnessSigma
            (kernelMaxNorm (kernelK witnessC0 witnessQ)) (intervalMaxNorm witnessP)
            (kernelMaxNorm (kernelM witnessC0)) (kernelMaxNorm (kernelN witnessC0)) *
          (Real.exp (-witnessSigma * witnessT) *
              linfNorm01 (volterraFwd01 (kernelK witnessC0 witnessQ) witnessUHat0) +
            Real.exp (-witnessSigma * witnessT) *
              linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x) +
            linfNormSpacetime witnessT witnessF + linfNormTime witnessT witnessD0 +
            linfNormTime witnessT witnessD1OF + linfNormTime witnessT witnessDm)) ∧
      (linfNorm01 (fun x ↦ witnessU (x, witnessT)) +
          linfNorm01 (fun x ↦ witnessU (x, witnessT) - witnessUHat (x, witnessT)) ≤
        outputFeedbackISSConst witnessQ witnessP0 (cUnder witnessLam witnessC0) witnessSigma
            (kernelMaxNorm (kernelK witnessC0 witnessQ))
            (kernelMaxNorm (kernelL witnessC0 witnessQ))
            (intervalMaxNorm witnessP) (kernelMaxNorm (kernelM witnessC0))
            (kernelMaxNorm (kernelN witnessC0)) *
          (Real.exp (-witnessSigma * witnessT) * linfNorm01 witnessU0 +
            Real.exp (-witnessSigma * witnessT) *
              linfNorm01 (fun x ↦ witnessU0 x - witnessUHat0 x) +
            linfNormSpacetime witnessT witnessF + linfNormTime witnessT witnessD0 +
            linfNormTime witnessT witnessD1OF + linfNormTime witnessT witnessDm)) ∧
      (linfNorm01 (fun x ↦ witnessU (x, witnessT)) +
          linfNorm01 (fun x ↦ witnessUHat (x, witnessT)) ≤
        outputFeedbackISSConst witnessQ witnessP0 (cUnder witnessLam witnessC0) witnessSigma
            (kernelMaxNorm (kernelK witnessC0 witnessQ))
            (kernelMaxNorm (kernelL witnessC0 witnessQ))
            (intervalMaxNorm witnessP) (kernelMaxNorm (kernelM witnessC0))
            (kernelMaxNorm (kernelN witnessC0)) *
          (Real.exp (-witnessSigma * witnessT) * linfNorm01 witnessU0 +
            Real.exp (-witnessSigma * witnessT) * linfNorm01 witnessUHat0 +
            linfNormSpacetime witnessT witnessF + linfNormTime witnessT witnessD0 +
            linfNormTime witnessT witnessD1OF + linfNormTime witnessT witnessDm)) := by
  have hK : ContinuousOn (kernelK witnessC0 witnessQ) kernelTriangle :=
    (contDiff_kernelK witnessC0 witnessQ).continuous.continuousOn
  have hF := continuousOn_witnessF witnessT
  have hd0 := continuousOn_witnessD0 witnessT
  have hd1SF := continuousOn_witnessD1SF witnessT
  have hd1OF := continuousOn_witnessD1OF witnessT_pos.le
  have hdm := continuousOn_witnessDm witnessT
  refine ⟨witness_isAdmissibleLambda, witness_isAdmissibleObserverP0, witness_isObserverGainSol,
    witness_isPlantCompatible_SF, witness_isObserverCompatible, witnessLam_ne_const,
    witnessU0_norm_pos, witnessUHat0_norm_pos, witnessUTilde0_norm_pos,
    witnessUT_norm_pos, witnessUHatT_norm_pos, witnessUTildeT_norm_pos, witnessWHatT_norm_pos,
    proposition_3_3_target_iss witness_isAdmissibleLambda witnessQ_pos witnessSigma_pos
      witness_sigma_lt_cUnder witnessT_pos hK hF hd0 hd1SF continuousOn_witnessU0
      witness_isPlantTargetSol_SF,
    theorem_3_4_state_feedback_iss witness_isAdmissibleLambda witnessQ_pos witnessSigma_pos
      witness_sigma_lt_cUnder witnessT_pos hF hd0 hd1SF continuousOn_witnessU0
      witness_isPlantSol_SF,
    theorem_4_4_error_iss witness_isAdmissibleLambda witness_isAdmissibleObserverP0
      witness_isObserverGainSol witnessSigma_pos witness_sigma_lt_cUnder witnessT_pos
      hF hd0 hd1OF hdm continuousOn_witnessU0 continuousOn_witnessUHat0 witness_isErrorSol,
    proposition_5_2_observer_target_iss witness_isAdmissibleLambda witnessQ_pos
      witness_isAdmissibleObserverP0 witness_isObserverGainSol witnessSigma_pos
      witness_sigma_lt_cUnder witnessT_pos hF hd0 hd1OF hdm continuousOn_witnessU0
      continuousOn_witnessUHat0 witness_isErrorSol witness_isObserverTargetSol,
    theorem_5_3_output_feedback_iss witness_isAdmissibleLambda witnessQ_pos
      witness_isAdmissibleObserverP0 witness_isObserverGainSol witnessSigma_pos
      witness_sigma_lt_cUnder witnessT_pos hF hd0 hd1OF hdm continuousOn_witnessU0
      continuousOn_witnessUHat0 witness_isPlantSol_OF witness_isObserverSol,
    theorem_5_3_output_feedback_closedloop_plant_observer witness_isAdmissibleLambda witnessQ_pos
      witness_isAdmissibleObserverP0 witness_isObserverGainSol witnessSigma_pos
      witness_sigma_lt_cUnder witnessT_pos hF hd0 hd1OF hdm continuousOn_witnessU0
      continuousOn_witnessUHat0 witness_isPlantSol_OF witness_isObserverSol⟩

end Papers.arxiv_2406_11264
