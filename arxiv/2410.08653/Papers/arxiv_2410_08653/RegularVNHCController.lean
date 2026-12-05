module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.VirtualConstraints
public import Papers.arxiv_2410_08653.VirtualConstraintsDecoupling

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# VNHC Second Drift Derivative, Invariance Controller, and Stabilizing Error ODE

Formalizes the second drift Lie derivative (`vnhcSecondDriftDeriv`), invariance-rendering controller
(`vnhcInvarianceController`), feedback-linearizing error controller (`stabilizingController`,
`eqn:stabilizing-controller`), drift-derivative chain rule (`hasDerivAt_error_and_driftDeriv`), and
closed-loop error ODE (`closedLoop_error_dynamics`) for Section 3.2 of Moran-MacDonald, Maggiore,
and Wang (`arXiv:2410.08653v1`). All proofs use standard Lean axioms.

## Main declarations

* `vnhcSecondDriftDeriv`: intrinsic second drift Lie derivative $E(q, p) = L_{F_0}^2 h(q, p)$.
* `vnhcInvarianceController`: invariance-rendering feedback $\tau_0(q, p) = -H(q, p)^{-1} E(q, p)$.
* `configCoordToReal`, `stabilizingController`: coordinate-read error representation and
  feedback-linearizing stabilizing controller (`eqn:stabilizing-controller`).
* `hasDerivAt_error_and_driftDeriv`: closed-loop drift-derivative formula along
  `IsMechHamiltonianCurveOn` trajectories.
* `closedLoop_error_dynamics`: closed-loop error ODE $\ddot{e} = -k_p e - k_d \dot{e}$ on the
  regular neighborhood `{z ∈ U | IsUnit (H(z))}`.

## References

* A. Moran-MacDonald, M. Maggiore, and X. Wang, *From gymnastics to virtual nonholonomic
  constraints: energy injection, dissipation, and regulation for the acrobot*, IEEE Transactions
  on Control Systems Technology 32 (2024), 47–60, `arXiv:2410.08653v1`,
  `doi:10.1109/TCST.2023.3294065`.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instRVCTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Second drift Lie derivative `E(q, p) = L_{F_0}^2 h(q, p) ∈ ℝ^k` (`main.tex:546`), defined
intrinsically on `ConfigSpace isAngle × (Fin n → ℝ)`. -/
noncomputable def vnhcSecondDriftDeriv {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Fin k → ℝ :=
  let zLift := (Classical.choose (configCover_surjective isAngle z.1), z.2)
  mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
    (simplyActuatedDrift S zLift)

theorem vnhcSecondDriftDeriv_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    vnhcSecondDriftDeriv S h z =
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
        (simplyActuatedDrift S (Classical.choose (configCover_surjective isAngle z.1), z.2)) := by
  rfl

theorem vnhcSecondDriftDeriv_eq_of_cover {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    {q : ConfigSpace isAngle} {qLift : Fin n → ℝ} (hq : configCover isAngle qLift = q)
    (p : Fin n → ℝ) :
    vnhcSecondDriftDeriv S h (q, p) =
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) (q, p)
        (simplyActuatedDrift S (qLift, p)) := by
  have h1 := Classical.choose_spec (configCover_surjective isAngle q)
  have hqeq : configCover isAngle (Classical.choose (configCover_surjective isAngle q)) =
      configCover isAngle qLift := h1.trans hq.symm
  have hD : (S.D (configCover isAngle (Classical.choose (configCover_surjective isAngle q))))⁻¹ =
      (S.D (configCover isAngle qLift))⁻¹ := by rw [hqeq]
  have hvg : vecGrad (fun q' ↦ mechHamiltonianLift S (q', p))
        (Classical.choose (configCover_surjective isAngle q)) =
      vecGrad (fun q' ↦ mechHamiltonianLift S (q', p)) qLift := by
    rw [← mechForceGrad_configCover, hqeq, mechForceGrad_configCover]
  have hdr : simplyActuatedDrift S (Classical.choose (configCover_surjective isAngle q), p) =
      simplyActuatedDrift S (qLift, p) := by
    rw [simplyActuatedDrift_apply, simplyActuatedDrift_apply, hD, hvg]
  rw [vnhcSecondDriftDeriv_def, hdr]

/-- Invariance-rendering feedback controller `τ_0(q, p) = -H(q, p)⁻¹ E(q, p)`. -/
noncomputable def vnhcInvarianceController {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Fin k → ℝ :=
  -(decouplingMatrix S h z)⁻¹ *ᵥ vnhcSecondDriftDeriv S h z

theorem vnhcInvarianceController_def {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    vnhcInvarianceController S h z =
      -(decouplingMatrix S h z)⁻¹ *ᵥ vnhcSecondDriftDeriv S h z := by rfl

/-- Signed real coordinate representation on `ConfigCoord b` (identity on `ℝ`, principal
representative `angleToReal` in `(-π, π]` on `AddCircle (2 * Real.pi)`). -/
noncomputable def configCoordToReal : ∀ {b : Bool}, ConfigCoord b → ℝ
  | false, x => x
  | true, x => angleToReal x

@[simp] theorem configCoordToReal_false (x : ℝ) : configCoordToReal (b := false) x = x := by rfl
@[simp] theorem configCoordToReal_true (x : AddCircle (2 * Real.pi)) :
    configCoordToReal (b := true) x = angleToReal x := by rfl

/-- Input-output feedback-linearizing stabilizing controller (`eqn:stabilizing-controller`):
`τ(q, p) = -H(q, p)⁻¹ (E(q, p) + k_p e + k_d ė)`, where `e = h(q, p)` is read in the error
coordinates of `ConfigSpace errAngle` via `configCoordToReal`. -/
noncomputable def stabilizingController {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) (kp kd : ℝ)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Fin k → ℝ :=
  -(decouplingMatrix S h z)⁻¹ *ᵥ
    (vnhcSecondDriftDeriv S h z + kp • (fun i ↦ configCoordToReal (h z i)) +
      kd • vnhcDriftDeriv S h z)

theorem stabilizingController_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle) (kp kd : ℝ)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    stabilizingController S h kp kd z =
      -(decouplingMatrix S h z)⁻¹ *ᵥ
        (vnhcSecondDriftDeriv S h z + kp • (fun i ↦ configCoordToReal (h z i)) +
          kd • vnhcDriftDeriv S h z) := by rfl

/-- Time derivative of `vnhcDriftDeriv S h` along an `IsMechHamiltonianCurveOn` trajectory at a
point `t₀ ∈ J` in an open region `U` where `dh_{p_a} = 0`:
`d/dt (L_{F_0} h(q, p)) = E(q, p) + H(q, p) τ`. -/
theorem hasDerivAt_error_and_driftDeriv {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U)
    (hpa : ∀ z ∈ U, dh_pa S.hk h z = 0)
    {J : Set ℝ} {q : ℝ → ConfigSpace isAngle} {p : ℝ → (Fin n → ℝ)} {τ : ℝ → (Fin k → ℝ)}
    (hcurve : IsMechHamiltonianCurveOn S J q p τ) {t₀ : ℝ} (ht₀J : t₀ ∈ J)
    (ht₀U : (q t₀, p t₀) ∈ U) :
    HasDerivAt (fun t ↦ vnhcDriftDeriv S h (q t, p t))
      (vnhcSecondDriftDeriv S h (q t₀, p t₀) +
        decouplingMatrix S h (q t₀, p t₀) *ᵥ τ t₀) t₀ := by
  obtain ⟨qLift, hcov, hqd, hpd⟩ := (isMechHamiltonianCurveOn_def S J q p τ).mp hcurve t₀ ht₀J
  have hqt₀ : configCover isAngle (qLift t₀) = q t₀ := hcov.self_of_nhds
  have hzd : HasDerivAt (fun t ↦ (qLift t, p t))
      (simplyActuatedDrift S (qLift t₀, p t₀) + (0, S.B *ᵥ τ t₀)) t₀ := by
    have hq' := hqd
    rw [vecGrad_mechHamiltonianLift_snd] at hq'
    refine (hq'.prodMk hpd).congr_deriv ?_
    ext r <;> simp [simplyActuatedDrift_apply]
  have h1p1 : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  have hmd_vnhc : MDifferentiableAt (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ)
      (vnhcDriftDeriv S h) (q t₀, p t₀) :=
    ((contMDiff_vnhcDriftDeriv S (m := 1) (by simp) (by simpa [h1p1] using hh))
      (q t₀, p t₀)).mdifferentiableAt one_ne_zero
  have hmd_vnhc' : MDifferentiableAt (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ)
      (vnhcDriftDeriv S h) (phaseCover isAngle (qLift t₀, p t₀)) := by
    simpa [phaseCover_apply, hqt₀] using hmd_vnhc
  have hcomp_md := hmd_vnhc'.comp (qLift t₀, p t₀)
    (hasMFDerivAt_phaseCover isAngle _).mdifferentiableAt
  let Lcomp : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin k → ℝ)
      (vnhcDriftDeriv S h ∘ phaseCover isAngle) (qLift t₀, p t₀)
  have hcomp_fd : HasFDerivAt (vnhcDriftDeriv S h ∘ phaseCover isAngle) Lcomp (qLift t₀, p t₀) :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp_md.hasMFDerivAt
  have hchain := hcomp_fd.comp_hasDerivAt t₀ hzd
  have hev : (fun t ↦ vnhcDriftDeriv S h (phaseCover isAngle (qLift t, p t))) =ᶠ[𝓝 t₀]
      fun t ↦ vnhcDriftDeriv S h (q t, p t) :=
    hcov.mono fun t ht ↦ by dsimp only; rw [phaseCover_apply, ht]
  have hchain' := hchain.congr_of_eventuallyEq hev.symm
  have hrhs : Lcomp (simplyActuatedDrift S (qLift t₀, p t₀) + (0, S.B *ᵥ τ t₀)) =
      vnhcSecondDriftDeriv S h (q t₀, p t₀) + decouplingMatrix S h (q t₀, p t₀) *ᵥ τ t₀ := by
    let L : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) (q t₀, p t₀)
    have hmf_eq : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), Lcomp w = L w := fun w ↦ by
      have h1 := mfderiv_comp_phaseCover_apply (vnhcDriftDeriv S h) (qLift t₀, p t₀) w hmd_vnhc'
      have hcov_pt : phaseCover isAngle (qLift t₀, p t₀) = (q t₀, p t₀) := by
        rw [phaseCover_apply, hqt₀]
      rw [hcov_pt] at h1
      exact h1.symm
    refine (hmf_eq _).trans ?_
    rw [map_add L, show L (simplyActuatedDrift S (qLift t₀, p t₀)) =
        vnhcSecondDriftDeriv S h (q t₀, p t₀) from
      (vnhcSecondDriftDeriv_eq_of_cover S h hqt₀ (p t₀)).symm]
    congr 1
    rw [prod_zero_mulVec_eq_sum S.B (τ t₀), map_sum L]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← lieDecouplingMatrix_eq_decouplingMatrix S hB hh hU hpa ht₀U]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lieDecouplingMatrix_apply, mul_comm]; rfl
  exact hchain'.congr_deriv hrhs

/-- Closed-loop error ODE (`eqn:stabilizing-controller`, `main.tex:558`): along any trajectory
in the regular neighborhood `{z ∈ U | IsUnit (H(z))}` under `stabilizingController S h kp kd`,
the error drift derivative satisfies `d/dt ė₀ = -k_p e - k_d ė₀` and `d/dt e = ė₀`. -/
theorem closedLoop_error_dynamics {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace (fun _ : Fin k ↦ false)}
    (hh : ContMDiff (phaseModel isAngle) (configModel (fun _ : Fin k ↦ false)) 2 h)
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U)
    (hpa : ∀ z ∈ U, dh_pa S.hk h z = 0)
    (kp kd : ℝ) {q : ℝ → ConfigSpace isAngle} {p : ℝ → (Fin n → ℝ)}
    (hcurve : IsMechHamiltonianCurve S q p (fun t ↦ stabilizingController S h kp kd (q t, p t)))
    {t₀ : ℝ} (ht₀U : (q t₀, p t₀) ∈ U) (hunit : IsUnit (decouplingMatrix S h (q t₀, p t₀))) :
    HasDerivAt (fun t ↦ configSpaceRealEquiv k (h (q t, p t)))
        (vnhcDriftDeriv S h (q t₀, p t₀)) t₀ ∧
      HasDerivAt (fun t ↦ vnhcDriftDeriv S h (q t, p t))
        (-kp • configSpaceRealEquiv k (h (q t₀, p t₀)) -
          kd • vnhcDriftDeriv S h (q t₀, p t₀)) t₀ := by
  have hd2 := hasDerivAt_error_and_driftDeriv S hB hh hU hpa
    (hcurve.isMechHamiltonianCurveOn univ) (mem_univ t₀) ht₀U
  have hmul : decouplingMatrix S h (q t₀, p t₀) *ᵥ
      stabilizingController S h kp kd (q t₀, p t₀) =
      -(vnhcSecondDriftDeriv S h (q t₀, p t₀) +
        kp • configSpaceRealEquiv k (h (q t₀, p t₀)) +
        kd • vnhcDriftDeriv S h (q t₀, p t₀)) := by
    rw [stabilizingController_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rfl
  rw [hmul] at hd2
  have hd1 : HasDerivAt (fun t ↦ configSpaceRealEquiv k (h (q t, p t)))
      (vnhcDriftDeriv S h (q t₀, p t₀)) t₀ := by
    obtain ⟨qLift, hcov, hqd, hpd⟩ := (isMechHamiltonianCurve_iff S q p _).mp hcurve t₀
    have hqt₀ : configCover isAngle (qLift t₀) = q t₀ := hcov.self_of_nhds
    have hzd : HasDerivAt (fun t ↦ (qLift t, p t))
        (simplyActuatedDrift S (qLift t₀, p t₀) +
          (0, S.B *ᵥ stabilizingController S h kp kd (q t₀, p t₀))) t₀ := by
      have hq' := hqd; rw [vecGrad_mechHamiltonianLift_snd] at hq'
      refine (hq'.prodMk hpd).congr_deriv ?_
      ext r <;> simp [simplyActuatedDrift_apply]
    obtain ⟨V, htilde, hV_open, hzV, hcd, h_cover_eq, -, hmf_eq⟩ :=
      exists_localChartLift_configSpace (m := (2 : ℕ∞ω)) (by simp)
        (hh.comp (contMDiff_phaseCover isAngle)) (qLift t₀, p t₀)
    have hht_fd : HasFDerivAt htilde (fderiv ℝ htilde (qLift t₀, p t₀)) (qLift t₀, p t₀) :=
      ((hcd.contDiffAt (hV_open.mem_nhds hzV)).differentiableAt (by simp)).hasFDerivAt
    have hchain := hht_fd.comp_hasDerivAt t₀ hzd
    have hzd_mem : ∀ᶠ t in 𝓝 t₀, (qLift t, p t) ∈ V :=
      hzd.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hzV)
    have hev : (fun t ↦ configSpaceRealEquiv k (h (q t, p t))) =ᶠ[𝓝 t₀]
        (htilde ∘ fun t ↦ (qLift t, p t)) := by
      filter_upwards [hcov, hzd_mem] with t hcov_t hVt
      have h_cov := h_cover_eq (qLift t, p t) hVt
      rw [configCover_real_eq_symm] at h_cov
      have h_cov' := congrArg (configSpaceRealEquiv k) h_cov
      rw [ContinuousLinearEquiv.apply_symm_apply] at h_cov'
      simp only [Function.comp_apply, phaseCover_apply, hcov_t] at h_cov'
      exact h_cov'.symm
    have hchain' := hchain.congr_of_eventuallyEq hev
    have hmd_h : MDifferentiableAt (phaseModel isAngle) (configModel (fun _ : Fin k ↦ false)) h
        (phaseCover isAngle (qLift t₀, p t₀)) := by
      simpa [phaseCover_apply, hqt₀] using (hh (q t₀, p t₀)).mdifferentiableAt (by simp)
    let Lh : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
      mfderiv (phaseModel isAngle) (configModel (fun _ : Fin k ↦ false)) h (q t₀, p t₀)
    have hmf_all : ∀ w : (Fin n → ℝ) × (Fin n → ℝ),
        fderiv ℝ htilde (qLift t₀, p t₀) w = Lh w := fun w ↦ by
      have h1 := DFunLike.congr_fun (hmf_eq (qLift t₀, p t₀) hzV).symm w
      have h2 := mfderiv_comp_phaseCover_apply h (qLift t₀, p t₀) w hmd_h
      have hcov_pt : phaseCover isAngle (qLift t₀, p t₀) = (q t₀, p t₀) := by
        rw [phaseCover_apply, hqt₀]
      rw [hcov_pt] at h2
      exact h1.trans h2.symm
    have hzero : Lh (0, S.B *ᵥ stabilizingController S h kp kd (q t₀, p t₀)) = 0 := by
      rw [prod_zero_mulVec_eq_sum, map_sum Lh]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, show Lh (0, S.B *ᵥ Pi.single j 1) = 0 from
          (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h _).mp (hpa _ ht₀U) j, smul_zero]
    have hdrift : Lh (simplyActuatedDrift S (qLift t₀, p t₀)) =
        vnhcDriftDeriv S h (q t₀, p t₀) := by
      have h1 := vnhcDriftDeriv_phaseCover_eq_mfderiv S h (qLift t₀, p t₀)
      rw [phaseCover_apply, hqt₀] at h1
      exact h1.symm
    have hderiv_eq : fderiv ℝ htilde (qLift t₀, p t₀)
        (simplyActuatedDrift S (qLift t₀, p t₀) +
          (0, S.B *ᵥ stabilizingController S h kp kd (q t₀, p t₀))) =
        vnhcDriftDeriv S h (q t₀, p t₀) := by
      rw [hmf_all, map_add Lh, hdrift, hzero, add_zero]
    exact hchain'.congr_deriv hderiv_eq
  refine ⟨hd1, ?_⟩
  convert hd2 using 1
  ext i; simp; ring

end Papers.arxiv_2410_08653
