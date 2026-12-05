module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.ClosedLoopExistence
public import Papers.arxiv_2405_20502.UniformBounds

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Closed-Loop Well-Definedness (Theorem 12) and Uniform Tracking Bounds (Corollary 3)

This module formalizes Section VI-C of Mohamed Serry, Haocheng Chang, and Jun Liu, *"Reach-Avoid
Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*, arXiv:2405.20502v1, under
standard Lean axioms.

## Main declarations

- **Unconditional initial Lyapunov nonnegativity**: `lyapV2_nonneg_of_desiredAttitude`.
- **Theorem 12**: `exists_closedLoopQuadrotor_on_Icc`,
  `closedLoop_wellDefinedness`.
- **Corollary 3**: `forceErrorBound_pos_of_pos`, `cor_pvf_bound`.

## Source correspondence

- Section VI-C (lines 807–901): Theorem 12, well-definedness
  conditions `\label{eq:LowerBoundPddot}`–`\label{eq:ConditionOnMathcalF}`, and Corollary 3.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set Function
open scoped Matrix Matrix.Norms.L2Operator Topology

public section

/-! ### 1. Initial Well-Definedness Bootstrap and `lyapV2` Nonnegativity -/

section Bootstrap

private lemma desiredAttitude_zero : desiredAttitude (0 : Fin 3 → ℝ) = 0 := by
  ext i j; fin_cases j <;> simp [desiredAxis1_def, desiredAxis2_def, desiredAxis3_def]

private lemma desiredAttitude_neg_e3_smul {r : ℝ} (hr : 0 < r) :
    desiredAttitude ![0, 0, -r] = -1 := by
  have hnorm : euclideanNorm (![0, 0, -r] : Fin 3 → ℝ) = r := by
    rw [euclideanNorm_eq_sqrt_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add, neg_mul_neg]
    rw [← sq, Real.sqrt_sq hr.le]
  have hr_ne : r ≠ 0 := hr.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [desiredAxis1_def, desiredAxis2_def, desiredAxis3_def, hnorm, hr_ne]

/-- Rotational Lyapunov function `lyapV2` evaluated at `Rd = desiredAttitude Fd` is always
nonnegative whenever `J.PosDef`, `0 < kR`, `validLyapC2`, and `R ∈ SO(3)`, even before verifying
`forceWellDefined Fd`. -/
theorem lyapV2_nonneg_of_desiredAttitude {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {kR kω c2 : ℝ} (hkR : 0 < kR) (hc2 : validLyapC2 J kR kω c2)
    {Fd : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) :
    0 ≤ lyapV2 J kR c2 (desiredAttitude Fd) R ωd ω := by
  have hM21 := posDef_lyapMatM21 hJ hkR hc2
  by_cases hwd : forceWellDefined Fd
  · exact lyapV2_nonneg hM21 (desiredAttitude_mem_specialOrthogonalGroup hwd) hR hkR.le ωd ω
  · by_cases hF0 : Fd = 0
    · rw [hF0, desiredAttitude_zero, lyapV2_def]
      have heR : rotError (0 : Matrix (Fin 3) (Fin 3) ℝ) R = 0 := by
        simp [rotError_def]
      have hΨ : configError (0 : Matrix (Fin 3) (Fin 3) ℝ) R = 3 / 2 := by
        rw [configError_def]; norm_num [Matrix.trace]
      have heω_nn : 0 ≤ angVelError 0 R ωd ω ⬝ᵥ (J *ᵥ angVelError 0 R ωd ω) := by
        rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hJ]; exact sq_nonneg _
      rw [heR, hΨ, zero_dotProduct, mul_zero, add_zero]
      nlinarith
    · have hle0 : euclideanNorm Fd + Fd 2 ≤ 0 := by
        by_contra! hpos; exact hwd ((forceWellDefined_iff_pos Fd).mpr hpos)
      have hge0 : -euclideanNorm Fd ≤ Fd 2 := (abs_le.mp (abs_apply_le_euclideanNorm Fd 2)).1
      have hF2 : Fd 2 = -euclideanNorm Fd := le_antisymm (by linarith) hge0
      have hsq : Fd 0 ^ 2 + Fd 1 ^ 2 + Fd 2 ^ 2 = euclideanNorm Fd ^ 2 := by
        simpa only [dotProduct, Fin.sum_univ_three, sq] using (euclideanNorm_sq Fd).symm
      rw [hF2, neg_sq] at hsq
      have hF0c : Fd 0 = 0 := by nlinarith [sq_nonneg (Fd 0), sq_nonneg (Fd 1)]
      have hF1c : Fd 1 = 0 := by nlinarith [sq_nonneg (Fd 0), sq_nonneg (Fd 1)]
      have hFeq : Fd = ![0, 0, -euclideanNorm Fd] := by
        ext i; fin_cases i <;> simp [hF0c, hF1c, hF2]
      have hr_pos : 0 < euclideanNorm Fd := euclideanNorm_pos_iff.mpr hF0
      have hRd_eq : desiredAttitude Fd = -1 := by
        rw [hFeq]; exact desiredAttitude_neg_e3_smul hr_pos
      have heR_eq : rotError (-1) R = -rotError 1 R := by
        rw [rotError_def, rotError_def, ← smul_neg, ← veeMap_neg]
        congr 2; ext i j; simp [sub_eq_neg_add, add_comm]
      have hΨ_eq : configError (-1) R = 3 - configError 1 R := by
        rw [configError_def, configError_def]
        have htr : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
        simp only [Matrix.transpose_neg, Matrix.transpose_one, neg_mul, one_mul, sub_neg_eq_add,
          Matrix.trace_add, Matrix.trace_sub, htr]
        ring
      have hbounds := configError_nonneg_and_le_two (Submonoid.one_mem _) hR
      have hΨ_ge1 : 1 ≤ configError (-1) R := by linarith
      have heR_sq : euclideanNorm (rotError (-1) R) ^ 2 ≤ 1 := by
        rw [heR_eq, euclideanNorm_neg, euclideanNorm_rotError_sq_eq_configError
          (Submonoid.one_mem _) hR]
        nlinarith [sq_nonneg (configError 1 R - 1)]
      set eR := rotError (desiredAttitude Fd) R
      set eω := angVelError (desiredAttitude Fd) R ωd ω
      set z2 := rotErrorVec eR eω
      have hq : z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) =
          (1 / 2 : ℝ) * (eω ⬝ᵥ (J *ᵥ eω)) + kR * ((1 / 2 : ℝ) * (eR ⬝ᵥ eR)) +
            c2 * (eR ⬝ᵥ eω) := by
        dsimp only [z2]
        rw [rotErrorVec_def, lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul,
          dotProduct_blockMat6_stackVec6]
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_comm eω eR]
        ring
      have hz2_nn : 0 ≤ z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) := by
        rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM21]; exact sq_nonneg _
      have heR_le_Ψ : (1 / 2 : ℝ) * (eR ⬝ᵥ eR) ≤ configError (desiredAttitude Fd) R := by
        rw [← euclideanNorm_sq]
        change (1 / 2 : ℝ) * euclideanNorm (rotError (desiredAttitude Fd) R) ^ 2 ≤
          configError (desiredAttitude Fd) R
        rw [hRd_eq]
        linarith
      rw [lyapV2_def]
      change (1 / 2 : ℝ) * (eω ⬝ᵥ (J *ᵥ eω)) + kR * configError (desiredAttitude Fd) R +
          c2 * (eR ⬝ᵥ eω) ≥ 0
      nlinarith

private lemma closedLoopForce_third_ge_of_bounds {m g kp kv kR kω c1 c2 Ψbar αf ε : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {pd0 pd1 pd2 pd3 p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hLf_le : forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax
        (lyapV1 m kp c1 (posError p0 pd0) (velError v0 pd1))
        (lyapV2 J kR c2 (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p0 v0) R0
          (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p0 v0 R0) ω0) ≤ αf)
    (hpd2_lb : αf - m * g + ε ≤ m * pd2 2) :
    ε ≤ closedLoopForceAt m g kp kv pd0 pd1 pd2 p0 v0 2 := by
  have hM1 := posDef_lyapMatM1 hkp hc1
  have hV2_nn : 0 ≤ lyapV2 J kR c2 (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p0 v0) R0
      (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p0 v0 R0) ω0 := by
    rw [closedLoopDesiredAttitudeAt_def]
    exact lyapV2_nonneg_of_desiredAttitude hJ hkR hc2 hR0 _ _
  have hlin := euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 kp kv
    (posError p0 pd0) (velError v0 pd1)
  have hcomb_le_0 : euclideanNorm (kp • posError p0 pd0 + kv • velError v0 pd1) ≤
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax
        (lyapV1 m kp c1 (posError p0 pd0) (velError v0 pd1)) 0 := by
    simpa only [forceErrorBound_zero_right] using hlin
  have hcomb_le : euclideanNorm (kp • posError p0 pd0 + kv • velError v0 pd1) ≤ αf :=
    (hcomb_le_0.trans
      (forceErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 le_rfl hV2_nn)).trans hLf_le
  have habs : |kp * posError p0 pd0 2 + kv * velError v0 pd1 2| ≤ αf :=
    (abs_apply_le_euclideanNorm (kp • posError p0 pd0 + kv • velError v0 pd1) 2).trans hcomb_le
  have hlow : -αf ≤ -(kp * posError p0 pd0 2 + kv * velError v0 pd1 2) := by
    linarith [(abs_le.mp habs).2]
  rw [closedLoopForceAt_apply]
  simp only [posError_apply, velError_apply, e3Vec_two, mul_one] at hlow ⊢
  linarith

end Bootstrap

/-! ### 2. Closed-Loop Well-Definedness (Theorem 12) -/

section Theorem12

private lemma hasDerivWithinAt_const_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c e' : E) (t₀ : ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ c) e' (Icc t₀ t₀) t₀ := by
  rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
  simp

private lemma euclideanNorm_bound_of_continuousOn {I : Set ℝ} (hIc : IsCompact I)
    {f : ℝ → Fin 3 → ℝ} (hf : ContinuousOn f I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ I, euclideanNorm (f t) ≤ B := by
  obtain ⟨C, hC⟩ := hIc.exists_bound_of_continuousOn hf
  refine ⟨3 * max C 0, by positivity, fun t ht ↦ ?_⟩
  have hpi : ‖f t‖ ≤ max C 0 := (hC t ht).trans (le_max_left _ _)
  have hi (i : Fin 3) : |f t i| ≤ max C 0 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f t) i).trans hpi
  have hsq : euclideanNorm (f t) ^ 2 ≤ (3 * max C 0) ^ 2 := by
    rw [euclideanNorm_sq, dotProduct, Fin.sum_univ_three]
    have h0 := abs_le.mp (hi 0); have h1 := abs_le.mp (hi 1); have h2 := abs_le.mp (hi 2)
    nlinarith [le_max_right C 0]
  have hnn : 0 ≤ 3 * max C 0 := by positivity
  rwa [← Real.sqrt_sq (euclideanNorm_nonneg _), ← Real.sqrt_sq hnn,
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

private lemma init_attitude_angVel_bounds_of_eq {m g kp kv kR αψ Ψbar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {pd0 pd1 pd2 pd3 p0 v0 ω0 pInit vInit ωInit : Fin 3 → ℝ}
    {R0 RInit : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : pInit = p0) (hv : vInit = v0) (hR : RInit = R0) (hω : ωInit = ω0)
    (hΨ0 : configError (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p0 v0) R0 ≤ αψ * Ψbar)
    (heω0 :
      let Rd0 := closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 p0 v0
      let ωd0 := closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 p0 v0 R0
      (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
        kR * (1 - αψ) * Ψbar) :
    configError (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 pInit vInit) RInit ≤
        αψ * Ψbar ∧
      (1 / 2 : ℝ) * (angVelError
        (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 pInit vInit) RInit
        (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 pInit vInit RInit) ωInit ⬝ᵥ
        (J *ᵥ angVelError
          (closedLoopDesiredAttitudeAt m g kp kv pd0 pd1 pd2 pInit vInit) RInit
          (closedLoopDesiredAngVelAt m g kp kv pd0 pd1 pd2 pd3 pInit vInit RInit) ωInit)) ≤
        kR * (1 - αψ) * Ψbar := by
  subst hp hv hR hω
  exact ⟨hΨ0, heω0⟩

/-- **Theorem 12 on a compact interval `[0, T]`**:
under admissible Lyapunov parameters, initial attitude/angular-velocity bounds, reference
acceleration bound `\label{eq:BoundingAcceleration}`, and vertical-acceleration lower bound
`\label{eq:LowerBoundPddot}`–`\label{eq:ConditionOnMathcalF}`, there exists a unique solution
`(p, v, R, ω)` of `closedLoopQuadrotor` on `[0, T]` starting from `(p0, v0, R0, ω0)`, with
`ε ≤ Fd(t)_3` (`forceWellDefined (Fd t)`) and the attitude-configuration and Lyapunov-decay
bounds of Theorem 11 on `[0, T]`. -/
theorem exists_closedLoopQuadrotor_on_Icc {m g kp kv kR kω c1 c2 αψ Ψbar αf ε T : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} (hT : 0 ≤ T)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) (hε : 0 < ε)
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    (hpd : hasFourContDerivsOn (Icc 0 T) pd pd1 pd2 pd3 pd4)
    (hAcc : ∀ t ∈ Icc 0 T, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hpd2_lb : ∀ t ∈ Icc 0 T, m * pd2 t 2 ≥ αf - m * g + ε)
    {p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hΨ0 : configError (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0) R0 ≤
      αψ * Ψbar)
    (heω0 :
      let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
      let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
      (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
        kR * (1 - αψ) * Ψbar)
    (hLf_le :
      let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
      let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax
        (lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0)))
        (lyapV2 J kR c2 Rd0 R0 ωd0 ω0) ≤ αf) :
    ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      p 0 = p0 ∧ v 0 = v0 ∧ R 0 = R0 ∧ ω 0 = ω0 ∧
      closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p v R ω ∧
      (∀ t ∈ Icc 0 T,
        ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
        forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) ∧
      (∀ t ∈ Icc 0 T,
        configError (closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))
          (R t) ≤ Ψbar) ∧
      (∀ t ∈ Icc 0 T,
        let β := lyapBeta J kR kω c2 Ψbar
        let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
        let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
        let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
        let Rd := closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
        let ωd :=
          closedLoopDesiredAngVelAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t)
        let V1_0 := lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0))
        let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
        let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
        let V2_0 := lyapV2 J kR c2 Rd0 R0 ωd0 ω0
        lyapV2 J kR c2 Rd (R t) ωd (ω t) ≤ V2_0 * Real.exp (-2 * β * t) ∧
          Real.sqrt (lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
            Rd (R t) ωd (ω t)) ≤ lyapBoundL β α₀ α₁ α₂ V1_0 V2_0 t) ∧
      (∀ p' v' ω' : ℝ → Fin 3 → ℝ, ∀ R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p' v' R' ω' →
        p' 0 = p0 → v' 0 = v0 → R' 0 = R0 → ω' 0 = ω0 →
        ∀ t ∈ Icc 0 T, p' t = p t ∧ v' t = v t ∧ R' t = R t ∧ ω' t = ω t) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, hpd2, hpd3, hcont4⟩
  have hcont0 : ContinuousOn pd (Icc 0 T) := fun t ht ↦ (hpd0 t ht).continuousWithinAt
  have hcont1 : ContinuousOn pd1 (Icc 0 T) := fun t ht ↦ (hpd1 t ht).continuousWithinAt
  have hcont2 : ContinuousOn pd2 (Icc 0 T) := fun t ht ↦ (hpd2 t ht).continuousWithinAt
  have hcont3 : ContinuousOn pd3 (Icc 0 T) := fun t ht ↦ (hpd3 t ht).continuousWithinAt
  obtain ⟨Bpd0, _, hpd0_b⟩ := euclideanNorm_bound_of_continuousOn isCompact_Icc hcont0
  obtain ⟨Bpd1, _, hpd1_b⟩ := euclideanNorm_bound_of_continuousOn isCompact_Icc hcont1
  obtain ⟨Bpd3, hBpd3, hpd3_b⟩ := euclideanNorm_bound_of_continuousOn isCompact_Icc hcont3
  set V1bar := lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0))
  set Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
  set ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
  set V2bar := lyapV2 J kR c2 Rd0 R0 ωd0 ω0
  set εHalf := ε / 2
  have hεHalf : 0 < εHalf := half_pos hε
  obtain ⟨M, hM_pos, hM_bound⟩ := closedLoopQuadrotor_state_bound hm hkp hkv hkR hkω hJ hΨbar
    hc1 hc2 hεHalf hBpd3 (Bpd0 := Bpd0) (Bpd1 := Bpd1) (V1bar := V1bar) (V2bar := V2bar)
  set BX := M + 1
  set BF := max (M + 1) εHalf
  have hBX_nn : 0 ≤ BX := by linarith
  have hεB : εHalf ≤ BF := le_max_right _ _
  have hM_BX : M < BX := by linarith
  have hM_BF : M < BF := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set X0 : quadState := (p0, v0, (fun i j ↦ R0 i j), ω0)
  set rhs := clampedQuadRHS m g J kp kv kR kω pd pd1 pd2 pd3 pd4 BX εHalf BF
  set γ := ODE.nonautFlow rhs 0 T 0 X0
  have hrhs_cont := continuousOn_clampedQuadRHS (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
    (kR := kR) (kω := kω) hεHalf hεB hcont0 hcont1 hcont2 hcont3 hcont4 (BX := BX)
  obtain ⟨K, hK⟩ := lipschitz_clampedQuadRHS (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
    (kR := kR) (kω := kω) hBX_nn hεHalf hεB hcont0 hcont1 hcont2 hcont3 hcont4
  have hcont_γ : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow h0_mem hrhs_cont hK X0
  have hγ0 : γ 0 = X0 := ODE.nonautFlow_init rhs h0_mem X0
  set p : ℝ → Fin 3 → ℝ := fun t ↦ (γ t).1
  set v : ℝ → Fin 3 → ℝ := fun t ↦ (γ t).2.1
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ Matrix.of (γ t).2.2.1
  set ω : ℝ → Fin 3 → ℝ := fun t ↦ (γ t).2.2.2
  have hp0_eq : p 0 = p0 := congrArg Prod.fst hγ0
  have hv0_eq : v 0 = v0 := congrArg (fun q : quadState ↦ q.2.1) hγ0
  have hR0_eq : R 0 = R0 := by
    ext i j; exact congrFun₂ (congrArg (fun q : quadState ↦ q.2.2.1) hγ0) i j
  have hω0_eq : ω 0 = ω0 := congrArg (fun q : quadState ↦ q.2.2.2) hγ0
  have hFd0_ge : ε ≤ closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0 2 :=
    closedLoopForce_third_ge_of_bounds hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hR0 hLf_le
      (by linarith [hpd2_lb 0 h0_mem])
  have hX0_Fd0_bound : ‖X0‖ ≤ M ∧
      ‖closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0‖ ≤ M := by
    have h0sub : Icc (0 : ℝ) 0 ⊆ Icc 0 T := Icc_subset_Icc_right hT
    have hODE0 : closedLoopQuadrotor m g J kp kv kR kω (Icc (0 : ℝ) 0) pd pd1 pd2 pd3 pd4
        (fun _ ↦ p0) (fun _ ↦ v0) (fun _ ↦ R0) (fun _ ↦ ω0) := by
      rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
      refine ⟨fun _ _ ↦ hR0, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht i j ↦ ?_, fun t ht ↦ ?_⟩ <;>
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1 <;>
        exact hasDerivWithinAt_const_singleton _ _ 0
    exact hM_bound le_rfl (hasFourContDerivsOn_mono hpd h0sub) hODE0
      (fun t ht ↦ hAcc t (h0sub ht))
      (fun t ht ↦ ⟨hpd0_b t (h0sub ht), hpd1_b t (h0sub ht), hpd3_b t (h0sub ht)⟩)
      (fun t ht ↦ by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; dsimp only [εHalf]; linarith)
      le_rfl le_rfl hΨ0 heω0 0 ⟨le_rfl, le_rfl⟩
  set Fd_γ : ℝ → Fin 3 → ℝ :=
    fun t ↦ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
  have hcont_Fd : ContinuousOn Fd_γ (Icc 0 T) :=
    continuousOn_closedLoopForce hcont0 hcont1 hcont2 hcont_γ.fst hcont_γ.snd.fst
  set S_bad : Set ℝ := {t ∈ Icc 0 T | BX ≤ ‖γ t‖ ∨ BF ≤ ‖Fd_γ t‖ ∨ Fd_γ t 2 ≤ εHalf}
  have hS_empty : S_bad = ∅ := by
    by_contra hne_s
    have hS_ne : S_bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_s
    have hS_eq : S_bad = (Icc 0 T ∩ (fun t ↦ ‖γ t‖) ⁻¹' Ici BX) ∪
        (Icc 0 T ∩ (fun t ↦ ‖Fd_γ t‖) ⁻¹' Ici BF) ∪
        (Icc 0 T ∩ (fun t ↦ Fd_γ t 2) ⁻¹' Iic εHalf) := by
      ext t; simp only [S_bad, mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic,
        mem_ofPred_eq]
      tauto
    have hS_closed : IsClosed S_bad := by
      rw [hS_eq]
      exact ((hcont_γ.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
        (hcont_Fd.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)).union
        (((continuous_apply 2).continuousOn.comp hcont_Fd
          (mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    set tStar := sInf S_bad
    have htStar_mem : tStar ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have htStar_nn : 0 ≤ tStar := htStar_mem.1.1
    have htStar_le : tStar ≤ T := htStar_mem.1.2
    have htStar_pos : 0 < tStar := by
      refine lt_of_le_of_ne htStar_nn fun heq ↦ ?_
      have h0_bad : (0 : ℝ) ∈ S_bad := heq ▸ htStar_mem
      rcases h0_bad.2 with h1 | h2 | h3
      · linarith [show ‖γ 0‖ ≤ M by rw [hγ0]; exact hX0_Fd0_bound.1, hM_BX]
      · have h0_eq : Fd_γ 0 = closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0 := by
          simp [Fd_γ, hp0_eq, hv0_eq]
        rw [h0_eq] at h2; linarith [hX0_Fd0_bound.2, hM_BF]
      · have h0_eq : Fd_γ 0 = closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0 := by
          simp [Fd_γ, hp0_eq, hv0_eq]
        rw [h0_eq] at h3; dsimp only [εHalf] at h3; linarith
    have hgood_lt : ∀ s ∈ Ico 0 tStar, ‖γ s‖ ≤ BX ∧ ‖Fd_γ s‖ ≤ BF ∧ εHalf ≤ Fd_γ s 2 := by
      intro s hs
      have hnot : s ∉ S_bad := fun hbad ↦ absurd (csInf_le hS_bdd hbad) (not_le_of_gt hs.2)
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans htStar_le⟩
      simp only [S_bad, mem_ofPred_eq, not_and, not_or, not_le] at hnot
      obtain ⟨h1, h2, h3⟩ := hnot hs_Icc
      exact ⟨h1.le, h2.le, h3.le⟩
    have hsub_tStar : Icc 0 tStar ⊆ Icc 0 T := Icc_subset_Icc_right htStar_le
    have hgood_Icc : ∀ s ∈ Icc 0 tStar, ‖γ s‖ ≤ BX ∧ ‖Fd_γ s‖ ≤ BF ∧ εHalf ≤ Fd_γ s 2 := by
      have hcl : IsClosed {s ∈ Icc 0 tStar | ‖γ s‖ ≤ BX ∧ ‖Fd_γ s‖ ≤ BF ∧ εHalf ≤ Fd_γ s 2} := by
        have h1 := (hcont_γ.mono hsub_tStar).norm.preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_Iic (a := BX))
        have h2 := (hcont_Fd.mono hsub_tStar).norm.preimage_isClosed_of_isClosed
          isClosed_Icc (isClosed_Iic (a := BF))
        have h3 := ((continuous_apply 2).continuousOn.comp (hcont_Fd.mono hsub_tStar)
          (mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_Ici (a := εHalf))
        convert (h1.inter (h2.inter h3)) using 1
        ext s; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_ofPred_eq]; tauto
      have hsub := hcl.closure_subset_iff.mpr fun s (hs : s ∈ Ico 0 tStar) ↦
        ⟨⟨hs.1, hs.2.le⟩, hgood_lt s hs⟩
      rw [closure_Ico htStar_pos.ne] at hsub
      exact fun s hs ↦ (hsub hs).2
    have hrhs_unclamped : ∀ s ∈ Icc 0 tStar, rhs s (γ s) =
        (v s, -(g • e3Vec) +
            (m⁻¹ * closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) (R s)) •
              (R s *ᵥ e3Vec),
          (fun i j ↦ (R s * hatMap (ω s)) i j),
          J⁻¹ *ᵥ (-(ω s ⨯₃ (J *ᵥ ω s)) +
            closedLoopTorqueAt m g J kp kv kR kω (pd s) (pd1 s) (pd2 s) (pd3 s) (pd4 s)
              (p s) (v s) (R s) (ω s))) := fun s hs ↦ by
      obtain ⟨hX_le, hF_le, hF2_ge⟩ := hgood_Icc s hs
      have hF_i (i : Fin 3) : |Fd_γ s i| ≤ BF := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Fd_γ s) i).trans hF_le
      have hF_eq := clampedQuadRHS_eq_of_mem (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
        (kR := kR) (kω := kω) (pd := pd) (pd1 := pd1) (pd2 := pd2) (pd3 := pd3) (pd4 := pd4)
        (t := s) (X := γ s) hX_le (hF_i 0) (hF_i 1) ⟨hF2_ge, (abs_le.mp (hF_i 2)).2⟩
      exact hF_eq
    have hγ_deriv : ∀ s ∈ Icc 0 tStar,
        HasDerivWithinAt (fun u ↦ ((p u, v u, (fun i j ↦ R u i j), ω u) : quadState))
          (rhs s (γ s)) (Icc 0 tStar) s := fun s hs ↦ by
      have h0 : HasDerivWithinAt γ (rhs s (γ s)) (Icc 0 T) s :=
        ODE.hasDerivWithinAt_nonautFlow h0_mem hrhs_cont hK X0 (hsub_tStar hs)
      exact h0.mono hsub_tStar
    have hR_SO : ∀ s ∈ Icc 0 tStar, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      mem_specialOrthogonalGroup_of_hasDerivWithinAt (I := Icc 0 tStar) ⟨le_rfl, htStar_nn⟩
        (by rw [hR0_eq]; exact hR0) fun s hs i j ↦ by
          have hd := (hasDerivWithinAt_quadState_iff.mp
            ((hγ_deriv s hs).congr_deriv (hrhs_unclamped s hs))).2.2.1 i j
          exact hd
    have hODE_tStar : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 tStar)
        pd pd1 pd2 pd3 pd4 p v R ω := by
      rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
      refine ⟨hR_SO, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs i j ↦ ?_, fun s hs ↦ ?_⟩
      all_goals
        have hd := hasDerivWithinAt_quadState_iff.mp
          ((hγ_deriv s hs).congr_deriv (hrhs_unclamped s hs))
      · exact hd.1
      · exact hd.2.1
      · exact hd.2.2.1 i j
      · exact hd.2.2.2
    have hFd_wd_tStar : ∀ s ∈ Icc 0 tStar, forceWellDefined (Fd_γ s) :=
      fun s hs ↦ forceWellDefined_of_pos_third (hεHalf.trans_le (hgood_Icc s hs).2.2)
    obtain ⟨hqODE, hFd_eq, hRd_eq, hRd_d, hωd_d⟩ :=
      closedLoopQuadrotor_to_quadrotorODE (hasFourContDerivsOn_mono hpd hsub_tStar)
        hODE_tStar hFd_wd_tStar
    have hpd0' : ∀ s ∈ Icc 0 tStar, HasDerivWithinAt pd (pd1 s) (Icc 0 tStar) s :=
      fun s hs ↦ (hpd0 s (hsub_tStar hs)).mono hsub_tStar
    have hpd1' : ∀ s ∈ Icc 0 tStar, HasDerivWithinAt pd1 (pd2 s) (Icc 0 tStar) s :=
      fun s hs ↦ (hpd1 s (hsub_tStar hs)).mono hsub_tStar
    obtain ⟨hΨ0', heω0'⟩ :=
      init_attitude_angVel_bounds_of_eq hp0_eq hv0_eq hR0_eq hω0_eq hΨ0 heω0
    have hV1_eq0 : lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0)) = V1bar := by
      simp [V1bar, hp0_eq, hv0_eq]
    have hV2_eq0 : lyapV2 J kR c2
        (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) (p 0) (v 0)) (R 0)
        (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) (p 0) (v 0) (R 0))
        (ω 0) = V2bar := by
      simp [V2bar, Rd0, ωd0, hp0_eq, hv0_eq, hR0_eq, hω0_eq]
    obtain ⟨_, _, hef_tStar⟩ := uniform_pos_vel_force_bounds (I := Icc 0 tStar)
      ⟨le_rfl, htStar_nn⟩ (fun _ hs ↦ hs.1) hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hqODE hFd_eq
      hFd_wd_tStar hRd_eq hpd0' hpd1' hRd_d hωd_d (fun s hs ↦ hAcc s (hsub_tStar hs)) hΨ0' heω0'
      tStar ⟨htStar_nn, le_rfl⟩
    rw [hV1_eq0, hV2_eq0] at hef_tStar
    have hef_le_αf : euclideanNorm (kp • posError (p tStar) (pd tStar) +
        kv • velError (v tStar) (pd1 tStar)) ≤ αf := hef_tStar.trans hLf_le
    have hFd_ge_ε : ε ≤ Fd_γ tStar 2 := by
      have habs : |kp * posError (p tStar) (pd tStar) 2 +
          kv * velError (v tStar) (pd1 tStar) 2| ≤ αf :=
        (abs_apply_le_euclideanNorm _ 2).trans hef_le_αf
      have hlow : -αf ≤ -(kp * posError (p tStar) (pd tStar) 2 +
          kv * velError (v tStar) (pd1 tStar) 2) := by linarith [(abs_le.mp habs).2]
      have hlb := hpd2_lb tStar ⟨htStar_nn, htStar_le⟩
      dsimp only [Fd_γ]; rw [closedLoopForceAt_apply]
      simp only [posError_apply, velError_apply, e3Vec_two, mul_one] at hlow ⊢
      linarith
    have hM_tStar := hM_bound htStar_nn (hasFourContDerivsOn_mono hpd hsub_tStar) hODE_tStar
      (fun s hs ↦ hAcc s (hsub_tStar hs))
      (fun s hs ↦ ⟨hpd0_b s (hsub_tStar hs), hpd1_b s (hsub_tStar hs),
        hpd3_b s (hsub_tStar hs)⟩)
      (fun s hs ↦ (hgood_Icc s hs).2.2) (by linarith [hV1_eq0]) (by linarith [hV2_eq0])
      hΨ0' heω0' tStar ⟨htStar_nn, le_rfl⟩
    have hγ_lt_BX : ‖γ tStar‖ < BX := lt_of_le_of_lt hM_tStar.1 hM_BX
    have hFd_lt_BF : ‖Fd_γ tStar‖ < BF := lt_of_le_of_lt hM_tStar.2 hM_BF
    have hFd_gt_εHalf : εHalf < Fd_γ tStar 2 := by dsimp only [εHalf]; linarith
    rcases htStar_mem.2 with hbad1 | hbad2 | hbad3
    · linarith
    · linarith
    · linarith
  have hgood_all : ∀ s ∈ Icc 0 T, ‖γ s‖ ≤ BX ∧ ‖Fd_γ s‖ ≤ BF ∧ εHalf ≤ Fd_γ s 2 := by
    intro s hs
    have hnot : s ∉ S_bad := fun hmem ↦ by rw [hS_empty] at hmem; exact hmem
    simp only [S_bad, mem_ofPred_eq, not_and, not_or, not_le] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot hs
    exact ⟨h1.le, h2.le, h3.le⟩
  have hrhs_all : ∀ s ∈ Icc 0 T, rhs s (γ s) =
      (v s, -(g • e3Vec) +
          (m⁻¹ * closedLoopThrustAt m g kp kv (pd s) (pd1 s) (pd2 s) (p s) (v s) (R s)) •
            (R s *ᵥ e3Vec),
        (fun i j ↦ (R s * hatMap (ω s)) i j),
        J⁻¹ *ᵥ (-(ω s ⨯₃ (J *ᵥ ω s)) +
          closedLoopTorqueAt m g J kp kv kR kω (pd s) (pd1 s) (pd2 s) (pd3 s) (pd4 s)
            (p s) (v s) (R s) (ω s))) := fun s hs ↦ by
    obtain ⟨hX_le, hF_le, hF2_ge⟩ := hgood_all s hs
    have hF_i (i : Fin 3) : |Fd_γ s i| ≤ BF := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Fd_γ s) i).trans hF_le
    exact clampedQuadRHS_eq_of_mem (m := m) (g := g) (J := J) (kp := kp) (kv := kv)
      (kR := kR) (kω := kω) (pd := pd) (pd1 := pd1) (pd2 := pd2) (pd3 := pd3) (pd4 := pd4)
      (t := s) (X := γ s) hX_le (hF_i 0) (hF_i 1) ⟨hF2_ge, (abs_le.mp (hF_i 2)).2⟩
  have hγ_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun u ↦ ((p u, v u, (fun i j ↦ R u i j), ω u) : quadState))
        (rhs s (γ s)) (Icc 0 T) s := fun s hs ↦
    ODE.hasDerivWithinAt_nonautFlow h0_mem hrhs_cont hK X0 hs
  have hR_SO : ∀ s ∈ Icc 0 T, R s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_of_hasDerivWithinAt h0_mem (by rw [hR0_eq]; exact hR0)
      fun s hs i j ↦
        (hasDerivWithinAt_quadState_iff.mp ((hγ_deriv s hs).congr_deriv (hrhs_all s hs))).2.2.1 i j
  have hODE : closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p v R ω := by
    rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
    refine ⟨hR_SO, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs i j ↦ ?_, fun s hs ↦ ?_⟩
    all_goals
      have hd := hasDerivWithinAt_quadState_iff.mp ((hγ_deriv s hs).congr_deriv (hrhs_all s hs))
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.1 i j
    · exact hd.2.2.2
  have hFd_wd : ∀ s ∈ Icc 0 T, forceWellDefined (Fd_γ s) :=
    fun s hs ↦ forceWellDefined_of_pos_third (hεHalf.trans_le (hgood_all s hs).2.2)
  obtain ⟨hqODE, hFd_eq, hRd_eq, hRd_d, hωd_d⟩ :=
    closedLoopQuadrotor_to_quadrotorODE hpd hODE hFd_wd
  obtain ⟨hΨ0', heω0'⟩ :=
    init_attitude_angVel_bounds_of_eq hp0_eq hv0_eq hR0_eq hω0_eq hΨ0 heω0
  have hstab := lyapunov_stability h0_mem (fun _ hs ↦ hs.1) hm hkp hkv hkR hkω hJ hΨbar
    hc1 hc2 hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d hAcc hΨ0' heω0'
  have hFd_ge_ε : ∀ t ∈ Icc 0 T, ε ≤ Fd_γ t 2 ∧ forceWellDefined (Fd_γ t) := by
    intro t ht
    obtain ⟨_, _, hef_t⟩ := uniform_pos_vel_force_bounds (I := Icc 0 T) h0_mem (fun _ hs ↦ hs.1)
      hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d
      hAcc hΨ0' heω0' t ht
    have hV1_eq0 : lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0)) = V1bar := by
      simp [V1bar, hp0_eq, hv0_eq]
    have hV2_eq0 : lyapV2 J kR c2
        (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) (p 0) (v 0)) (R 0)
        (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) (p 0) (v 0) (R 0))
        (ω 0) = V2bar := by
      simp [V2bar, Rd0, ωd0, hp0_eq, hv0_eq, hR0_eq, hω0_eq]
    rw [hV1_eq0, hV2_eq0] at hef_t
    have hef_le_αf := hef_t.trans hLf_le
    have habs : |kp * posError (p t) (pd t) 2 + kv * velError (v t) (pd1 t) 2| ≤ αf :=
      (abs_apply_le_euclideanNorm _ 2).trans hef_le_αf
    have hlow : -αf ≤ -(kp * posError (p t) (pd t) 2 + kv * velError (v t) (pd1 t) 2) := by
      linarith [(abs_le.mp habs).2]
    have hlb := hpd2_lb t ht
    have hge : ε ≤ Fd_γ t 2 := by
      dsimp only [Fd_γ]; rw [closedLoopForceAt_apply]
      simp only [posError_apply, velError_apply, e3Vec_two, mul_one] at hlow ⊢
      linarith
    exact ⟨hge, forceWellDefined_of_pos_third (hε.trans_le hge)⟩
  refine ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge_ε,
    fun t ht ↦ hstab.2.2.2.2.2.1 t ht, fun t ht ↦ ?_,
    fun p' v' ω' R' hODE' hp' hv' hR' hω' t ht ↦ ?_⟩
  · have h1 := hstab.2.2.2.2.2.2.2.1 t ht
    have h2 := hstab.2.2.2.2.2.2.2.2 t ht
    simp only [hp0_eq, hv0_eq, hR0_eq, hω0_eq] at h1 h2
    exact ⟨h1, h2⟩
  · have huniq := closedLoopQuadrotor_unique_from_first hpd hODE hODE'
      (hp0_eq.trans hp'.symm) (hv0_eq.trans hv'.symm) (hR0_eq.trans hR'.symm)
      (hω0_eq.trans hω'.symm) (fun s hs ↦ hε.trans_le (hFd_ge_ε s hs).1) t ht
    exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.1.symm, huniq.2.2.2.symm⟩

/-- **Theorem 12** over any arbitrary time interval
$I \subseteq \mathbb{R}_+$ containing $0$: under the same hypotheses on $I$, there exists a
unique global solution `(p, v, R, ω)` of `closedLoopQuadrotor` on `I` starting from
`(p0, v0, R0, ω0)`, satisfying `ε ≤ Fd(t)_3` (`forceWellDefined (Fd t)`) and all Theorem 11
Lyapunov stability conclusions on all of `I`. -/
theorem closedLoop_wellDefinedness {m g kp kv kR kω c1 c2 αψ Ψbar αf ε : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) (hε : 0 < ε)
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    (hpd : hasFourContDerivsOn I pd pd1 pd2 pd3 pd4)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hpd2_lb : ∀ t ∈ I, m * pd2 t 2 ≥ αf - m * g + ε)
    {p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hΨ0 : configError (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0) R0 ≤
      αψ * Ψbar)
    (heω0 :
      let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
      let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
      (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
        kR * (1 - αψ) * Ψbar)
    (hLf_le :
      let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
      let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax
        (lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0)))
        (lyapV2 J kR c2 Rd0 R0 ωd0 ω0) ≤ αf) :
    ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      p 0 = p0 ∧ v 0 = v0 ∧ R 0 = R0 ∧ ω 0 = ω0 ∧
      closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω ∧
      (∀ t ∈ I,
        ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
        forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) ∧
      (lyapMatM1 m kp c1).PosDef ∧
      (lyapMatW1 m kp kv c1).PosDef ∧
      (lyapMatM21 J kR c2).PosDef ∧
      (lyapMatM22 J kR c2 Ψbar).PosDef ∧
      (lyapMatW2 J kR kω c2).PosDef ∧
      (∀ t ∈ I,
        configError (closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))
          (R t) ≤ Ψbar) ∧
      (∀ t ∈ I,
        let Rd := closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
        let ωd :=
          closedLoopDesiredAngVelAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t)
        let z2 := rotErrorVec (rotError Rd (R t)) (angVelError Rd (R t) ωd (ω t))
        z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ lyapV2 J kR c2 Rd (R t) ωd (ω t) ∧
          lyapV2 J kR c2 Rd (R t) ωd (ω t) ≤ z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2)) ∧
      (∀ t ∈ I,
        let β := lyapBeta J kR kω c2 Ψbar
        let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
        let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
        let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
        let Rd := closedLoopDesiredAttitudeAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)
        let ωd :=
          closedLoopDesiredAngVelAt m g kp kv (pd t) (pd1 t) (pd2 t) (pd3 t) (p t) (v t) (R t)
        let V1_0 := lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0))
        let Rd0 := closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0
        let ωd0 := closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0
        let V2_0 := lyapV2 J kR c2 Rd0 R0 ωd0 ω0
        lyapV2 J kR c2 Rd (R t) ωd (ω t) ≤ V2_0 * Real.exp (-2 * β * t) ∧
          Real.sqrt (lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
            Rd (R t) ωd (ω t)) ≤ lyapBoundL β α₀ α₁ α₂ V1_0 V2_0 t) ∧
      (∀ p' v' ω' : ℝ → Fin 3 → ℝ, ∀ R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p' v' R' ω' →
        p' 0 = p0 → v' 0 = v0 → R' 0 = R0 → ω' 0 = ω0 →
        ∀ t ∈ I, p' t = p t ∧ v' t = v t ∧ R' t = R t ∧ ω' t = ω t) := by
  have hIcc_sub : ∀ {b : ℝ}, b ∈ I → Icc 0 b ⊆ I := fun hb ↦ by
    simpa only [Set.uIcc_of_le (hI_nonneg _ hb)] using OrdConnected.uIcc_subset inferInstance h0 hb
  have hex_on : ∀ {b : ℝ} (hb : b ∈ I),
      ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        p 0 = p0 ∧ v 0 = v0 ∧ R 0 = R0 ∧ ω 0 = ω0 ∧
        closedLoopQuadrotor m g J kp kv kR kω (Icc 0 b) pd pd1 pd2 pd3 pd4 p v R ω ∧
        (∀ t ∈ Icc 0 b,
          ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
          forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) := by
    intro b hb
    obtain ⟨p_b, v_b, ω_b, R_b, hp0_b, hv0_b, hR0_b, hω0_b, hODE_b, hFd_b, _⟩ :=
      exists_closedLoopQuadrotor_on_Icc (hI_nonneg b hb) hm hkp hkv hkR hkω hJ hΨbar hc1
        hc2 hε (hasFourContDerivsOn_mono hpd (hIcc_sub hb)) (fun s hs ↦ hAcc s (hIcc_sub hb hs))
        (fun s hs ↦ hpd2_lb s (hIcc_sub hb hs)) hR0 hΨ0 heω0 hLf_le
    exact ⟨p_b, v_b, ω_b, R_b, hp0_b, hv0_b, hR0_b, hω0_b, hODE_b, hFd_b⟩
  choose pSol vSol ωSol RSol hpSol0 hvSol0 hRSol0 hωSol0 hODESol hFdSol using
    fun b (hb : b ∈ I) ↦ hex_on hb
  classical
  let p : ℝ → Fin 3 → ℝ := fun t ↦ if ht : t ∈ I then pSol t ht t else 0
  let v : ℝ → Fin 3 → ℝ := fun t ↦ if ht : t ∈ I then vSol t ht t else 0
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ if ht : t ∈ I then RSol t ht t else 1
  let ω : ℝ → Fin 3 → ℝ := fun t ↦ if ht : t ∈ I then ωSol t ht t else 0
  have hagree : ∀ {b : ℝ} (hb : b ∈ I) {s : ℝ} (hs : s ∈ Icc 0 b),
      p s = pSol b hb s ∧ v s = vSol b hb s ∧ R s = RSol b hb s ∧ ω s = ωSol b hb s := by
    intro b hb s hs
    have hs_mem : s ∈ I := hIcc_sub hb hs
    have hsub_s : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
    have huniq := closedLoopQuadrotor_unique_from_first
      (hasFourContDerivsOn_mono hpd (hIcc_sub hs_mem))
      (hODESol s hs_mem) (closedLoopQuadrotor_mono hsub_s (hODESol b hb))
      ((hpSol0 s hs_mem).trans (hpSol0 b hb).symm)
      ((hvSol0 s hs_mem).trans (hvSol0 b hb).symm)
      ((hRSol0 s hs_mem).trans (hRSol0 b hb).symm)
      ((hωSol0 s hs_mem).trans (hωSol0 b hb).symm)
      (fun u hu ↦ hε.trans_le (hFdSol s hs_mem u hu).1) s ⟨hs.1, le_rfl⟩
    simpa only [p, v, R, ω, dite_eq_left hs_mem] using huniq
  have hp0_eq : p 0 = p0 := by simpa only [p, dite_eq_left h0] using hpSol0 0 h0
  have hv0_eq : v 0 = v0 := by simpa only [v, dite_eq_left h0] using hvSol0 0 h0
  have hR0_eq : R 0 = R0 := by simpa only [R, dite_eq_left h0] using hRSol0 0 h0
  have hω0_eq : ω 0 = ω0 := by simpa only [ω, dite_eq_left h0] using hωSol0 0 h0
  have hFd_eq_I : ∀ t ∈ I,
      ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
      forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) := by
    intro t ht
    obtain ⟨hp_t, hv_t, _, _⟩ := hagree ht ⟨hI_nonneg t ht, le_rfl⟩
    simpa only [hp_t, hv_t] using hFdSol t ht t ⟨hI_nonneg t ht, le_rfl⟩
  have hODE_I : closedLoopQuadrotor m g J kp kv kR kω I pd pd1 pd2 pd3 pd4 p v R ω := by
    rw [closedLoopQuadrotor_iff, quadrotorODE_iff]
    have hR_SO_I : ∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ht ↦ by
      obtain ⟨_, _, hR_t, _⟩ := hagree ht ⟨hI_nonneg t ht, le_rfl⟩
      rw [hR_t]; exact (quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp (hODESol t ht))).1 t
        ⟨hI_nonneg t ht, le_rfl⟩
    have hderiv_quad_I : ∀ t ∈ I,
        HasDerivWithinAt (fun s ↦ ((p s, v s, (fun i j ↦ R s i j), ω s) : quadState))
          (v t, -(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t)
              (p t) (v t) (R t)) • (R t *ᵥ e3Vec),
            (fun i j ↦ (R t * hatMap (ω t)) i j),
            J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) + closedLoopTorqueAt m g J kp kv kR kω
              (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (p t) (v t) (R t) (ω t))) I t := by
      intro t ht
      by_cases hgt : ∃ b ∈ I, t < b
      · rcases hgt with ⟨b, hb, htb⟩
        have ht_b : t ∈ Icc 0 b := ⟨hI_nonneg t ht, htb.le⟩
        have hderiv_b := closedLoopQuadrotor_hasDeriv_quadState (hODESol b hb) t ht_b
        have hcongr_b := hderiv_b.congr
          (f₁ := fun s ↦ ((p s, v s, (fun i j ↦ R s i j), ω s) : quadState))
          (fun s hs ↦ by obtain ⟨hs1, hs2, hs3, hs4⟩ := hagree hb hs; simp [hs1, hs2, hs3, hs4])
          (by obtain ⟨ht1, ht2, ht3, ht4⟩ := hagree hb ht_b; simp [ht1, ht2, ht3, ht4])
        obtain ⟨ht1, ht2, ht3, ht4⟩ := hagree hb ht_b
        have hrhs_eq : (vSol b hb t, -(g • e3Vec) +
              (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t)
                (pSol b hb t) (vSol b hb t) (RSol b hb t)) • (RSol b hb t *ᵥ e3Vec),
              (fun i j ↦ (RSol b hb t * hatMap (ωSol b hb t)) i j),
              J⁻¹ *ᵥ (-(ωSol b hb t ⨯₃ (J *ᵥ ωSol b hb t)) +
                closedLoopTorqueAt m g J kp kv kR kω (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t)
                  (pSol b hb t) (vSol b hb t) (RSol b hb t) (ωSol b hb t))) =
            (v t, -(g • e3Vec) + (m⁻¹ * closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t)
                (p t) (v t) (R t)) • (R t *ᵥ e3Vec),
              (fun i j ↦ (R t * hatMap (ω t)) i j),
              J⁻¹ *ᵥ (-(ω t ⨯₃ (J *ᵥ ω t)) + closedLoopTorqueAt m g J kp kv kR kω
                (pd t) (pd1 t) (pd2 t) (pd3 t) (pd4 t) (p t) (v t) (R t) (ω t))) := by
          rw [← ht1, ← ht2, ← ht3, ← ht4]
        have hsub : I ∩ Iio b ⊆ Icc 0 b := fun s ⟨hsI, hsb⟩ ↦ ⟨hI_nonneg s hsI, hsb.le⟩
        exact (hasDerivWithinAt_inter (Iio_mem_nhds htb)).mp
          ((hcongr_b.mono hsub).congr_deriv hrhs_eq)
      · push Not at hgt
        have hI_eq : I = Icc 0 t :=
          Subset.antisymm (fun s hs ↦ ⟨hI_nonneg s hs, hgt s hs⟩) (hIcc_sub ht)
        have ht_t : t ∈ Icc 0 t := ⟨hI_nonneg t ht, le_rfl⟩
        have hderiv_t := closedLoopQuadrotor_hasDeriv_quadState (hODESol t ht) t ht_t
        obtain ⟨ht1, ht2, ht3, ht4⟩ := hagree ht ht_t
        rw [hI_eq]
        refine (hderiv_t.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
        · obtain ⟨hs1, hs2, hs3, hs4⟩ := hagree ht hs; simp [hs1, hs2, hs3, hs4]
        · simp [ht1, ht2, ht3, ht4]
        · rw [← ht1, ← ht2, ← ht3, ← ht4]
    refine ⟨hR_SO_I, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht i j ↦ ?_, fun t ht ↦ ?_⟩
    all_goals have hd := hasDerivWithinAt_quadState_iff.mp (hderiv_quad_I t ht)
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.1 i j
    · exact hd.2.2.2
  have hFd_wd_I : ∀ t ∈ I, forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t)
      (p t) (v t)) := fun t ht ↦ (hFd_eq_I t ht).2
  obtain ⟨hqODE, hFd_eq, hRd_eq, hRd_d, hωd_d⟩ :=
    closedLoopQuadrotor_to_quadrotorODE hpd hODE_I hFd_wd_I
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, _, _, _⟩
  obtain ⟨hΨ0', heω0'⟩ :=
    init_attitude_angVel_bounds_of_eq hp0_eq hv0_eq hR0_eq hω0_eq hΨ0 heω0
  have hstab := lyapunov_stability h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
    hqODE hFd_eq hFd_wd_I hRd_eq hpd0 hpd1 hRd_d hωd_d hAcc hΨ0' heω0'
  refine ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE_I, hFd_eq_I,
    hstab.1, hstab.2.1, hstab.2.2.1, hstab.2.2.2.1, hstab.2.2.2.2.1,
    fun t ht ↦ hstab.2.2.2.2.2.1 t ht, fun t ht ↦ hstab.2.2.2.2.2.2.1 t ht, fun t ht ↦ ?_,
    fun p' v' ω' R' hODE' hp' hv' hR' hω' t ht ↦ ?_⟩
  · have h1 := hstab.2.2.2.2.2.2.2.1 t ht
    have h2 := hstab.2.2.2.2.2.2.2.2 t ht
    simp only [hp0_eq, hv0_eq, hR0_eq, hω0_eq] at h1 h2
    exact ⟨h1, h2⟩
  · have huniq := closedLoopQuadrotor_unique_from_first
      (hasFourContDerivsOn_mono hpd (hIcc_sub ht))
      (closedLoopQuadrotor_mono (hIcc_sub ht) hODE_I)
      (closedLoopQuadrotor_mono (hIcc_sub ht) hODE')
      (hp0_eq.trans hp'.symm) (hv0_eq.trans hv'.symm) (hR0_eq.trans hR'.symm)
      (hω0_eq.trans hω'.symm) (fun s hs ↦ hε.trans_le (hFd_eq_I s (hIcc_sub ht hs)).1)
      t ⟨hI_nonneg t ht, le_rfl⟩
    exact ⟨huniq.1.symm, huniq.2.1.symm, huniq.2.2.1.symm, huniq.2.2.2.symm⟩

end Theorem12

/-! ### 3. Time- and Initial-State-Independent Uniform Tracking Bounds (Corollary 3) -/

section Corollary3

/-- Strict positivity of `forceErrorBound` whenever `m, kp, kv, kR, kω > 0`, `J.PosDef`,
`Ψbar ∈ (0, 2)`, `validLyapC1`, `validLyapC2`, `0 < V1bar`, and `0 ≤ V2bar`. -/
theorem forceErrorBound_pos_of_pos {m kp kv kR kω c1 c2 Ψbar V1bar V2bar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hV1 : 0 < V1bar) (hV2 : 0 ≤ V2bar) :
    0 < forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar := by
  have hM1 := posDef_lyapMatM1 hkp hc1
  have hmat_pos : 0 < ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ := by
    have he := euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 kp kv e1Vec 0
    simp only [smul_zero, add_zero, euclideanNorm_smul, abs_of_pos hkp, euclideanNorm_e1Vec,
      mul_one] at he
    have hV1_e1_nn : 0 ≤ Real.sqrt (lyapV1 m kp c1 e1Vec 0) := Real.sqrt_nonneg _
    by_contra! hle
    have h0 : ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at he; linarith
  have hLu_pos : 0 < uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar) (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) V1bar V2bar := by
    have hL0 : 0 < lyapBoundL (lyapBeta J kR kω c2 Ψbar)
        (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar) (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
        (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) V1bar V2bar 0 := by
      rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]
      simp only [mul_zero, Real.exp_zero, mul_one, intervalIntegral.integral_same, add_zero]
      exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))
    exact hL0.trans_le (lyapBoundL_le_uniformLyapunovBound
      (lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2)
      (lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax) le_rfl)
  rw [forceErrorBound_def]
  exact mul_pos hmat_pos hLu_pos

/-- **Corollary 3**: given `αψ ∈ (0, 1)`, `Ψbar ∈ (0, 2)`, `V1bar > 0`,
`V2bar = initV2Bound J kR c2 αψ Ψbar`, finite horizon `T > 0`, and a $C^4$ reference trajectory
`pd` satisfying `\label{eq:BoundingAcceleration}` and `m * pd2 t 2 ≥ Lf(V1bar, V2bar) - m * g + ε`
for `ε > 0`, for any initial state `(p0, v0, R0, ω0)` in `safeInitialSet`, the unique closed-loop
trajectory exists on `[0, T]`, satisfies `ε ≤ Fd(t)_3` (`forceWellDefined`), and obeys the
time-independent uniform tracking bounds `‖e_p(t)‖ ≤ L_p(V1bar, V2bar)`,
`‖e_v(t)‖ ≤ L_v(V1bar, V2bar)`, and `‖k_p e_p(t) + k_v e_v(t)‖ ≤ L_f(V1bar, V2bar)`. -/
theorem cor_pvf_bound {m g kp kv kR kω c1 c2 αψ Ψbar V1bar ε T : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hT : 0 < T) (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω)
    (hJ : J.PosDef) (hαψ : αψ ∈ Set.Ioo 0 1) (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) (hV1bar : 0 < V1bar) (hε : 0 < ε)
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    (hpd : hasFourContDerivsOn (Icc 0 T) pd pd1 pd2 pd3 pd4)
    (hAcc : ∀ t ∈ Icc 0 T, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hpd2_lb : ∀ t ∈ Icc 0 T,
      m * pd2 t 2 ≥ forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
        (initV2Bound J kR c2 αψ Ψbar) - m * g + ε)
    {p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hsafe : safeInitialSet m kp c1 J kR αψ Ψbar V1bar (pd 0) (pd1 0)
      (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0)
      (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0)
      p0 v0 R0 ω0) :
    let V2bar := initV2Bound J kR c2 αψ Ψbar
    ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      p 0 = p0 ∧ v 0 = v0 ∧ R 0 = R0 ∧ ω 0 = ω0 ∧
      closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p v R ω ∧
      (∀ t ∈ Icc 0 T,
        ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
        forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) ∧
      (∀ t ∈ Icc 0 T,
        euclideanNorm (posError (p t) (pd t)) ≤
          posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar ∧
        euclideanNorm (velError (v t) (pd1 t)) ≤
          velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar ∧
        euclideanNorm (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t)) ≤
          forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar) ∧
      (∀ p' v' ω' : ℝ → Fin 3 → ℝ, ∀ R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p' v' R' ω' →
        p' 0 = p0 → v' 0 = v0 → R' 0 = R0 → ω' 0 = ω0 →
        ∀ t ∈ Icc 0 T, p' t = p t ∧ v' t = v t ∧ R' t = R t ∧ ω' t = ω t) := by
  intro V2bar
  rw [safeInitialSet_iff] at hsafe
  rcases hsafe with ⟨hΨ0, heω0, hV1_0⟩
  have hc2_pos : 0 ≤ c2 := (validLyapC2_iff.mp hc2).1.le
  have hV2bar_nn : 0 ≤ V2bar := initV2Bound_nonneg J hkR.le hc2_pos (hΨbar.1.le)
  have hLf_pos : 0 < forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar :=
    forceErrorBound_pos_of_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1bar hV2bar_nn
  have hFd0_ge : ε ≤ closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0 2 := by
    have hM1 := posDef_lyapMatM1 hkp hc1
    have hlin := euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 kp kv
      (posError p0 (pd 0)) (velError v0 (pd1 0))
    have hcomb_le_0 : euclideanNorm (kp • posError p0 (pd 0) + kv • velError v0 (pd1 0)) ≤
        forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax
          (lyapV1 m kp c1 (posError p0 (pd 0)) (velError v0 (pd1 0))) 0 := by
      simpa only [forceErrorBound_zero_right] using hlin
    have hcomb_le : euclideanNorm (kp • posError p0 (pd 0) + kv • velError v0 (pd1 0)) ≤
        forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar :=
      hcomb_le_0.trans (forceErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2bar_nn)
    have habs : |kp * posError p0 (pd 0) 2 + kv * velError v0 (pd1 0) 2| ≤
        forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar :=
      (abs_apply_le_euclideanNorm _ 2).trans hcomb_le
    have hlow : -forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar ≤
        -(kp * posError p0 (pd 0) 2 + kv * velError v0 (pd1 0) 2) := by
      linarith [(abs_le.mp habs).2]
    have hlb0 := hpd2_lb 0 ⟨le_rfl, hT.le⟩
    rw [closedLoopForceAt_apply]
    simp only [posError_apply, velError_apply, e3Vec_two, mul_one] at hlow ⊢
    linarith
  have hRd0_SO : closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0 ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [closedLoopDesiredAttitudeAt_def]
    exact desiredAttitude_mem_specialOrthogonalGroup
      (forceWellDefined_of_pos_third (hε.trans_le hFd0_ge))
  have hV2_0 : lyapV2 J kR c2
      (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0) R0
      (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0) ω0 ≤ V2bar :=
    lyapV2_le_initV2Bound hJ hkR hc2_pos hαψ hΨbar.1 hRd0_SO hR0 hΨ0 heω0
  have hLf_le := forceErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 (aMax := aMax) hV1_0 hV2_0
  obtain ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge, _, _, huniq⟩ :=
    exists_closedLoopQuadrotor_on_Icc hT.le hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hε hpd hAcc
      hpd2_lb hR0 hΨ0 heω0 hLf_le
  have hFd_wd : ∀ t ∈ Icc 0 T,
      forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) :=
    fun t ht ↦ (hFd_ge t ht).2
  obtain ⟨hqODE, hFd_eq, hRd_eq, hRd_d, hωd_d⟩ :=
    closedLoopQuadrotor_to_quadrotorODE hpd hODE hFd_wd
  rcases hasFourContDerivsOn_iff.mp hpd with ⟨hpd0, hpd1, _, _, _⟩
  obtain ⟨hΨ0', heω0'⟩ :=
    init_attitude_angVel_bounds_of_eq hp0_eq hv0_eq hR0_eq hω0_eq hΨ0 heω0
  have hub := uniform_pos_vel_force_bounds (I := Icc 0 T) ⟨le_rfl, hT.le⟩ (fun _ hs ↦ hs.1)
    hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hqODE hFd_eq hFd_wd hRd_eq hpd0 hpd1 hRd_d hωd_d
    hAcc hΨ0' heω0'
  refine ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge, fun t ht ↦ ?_, huniq⟩
  obtain ⟨hep_t, hev_t, hef_t⟩ := hub t ht
  simp only [hp0_eq, hv0_eq, hR0_eq, hω0_eq] at hep_t hev_t hef_t
  exact ⟨hep_t.trans (posErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2_0),
    hev_t.trans (velErrorBound_mono hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hV1_0 hV2_0),
    hef_t.trans hLf_le⟩

end Corollary3

end

end Papers.arxiv_2405_20502
