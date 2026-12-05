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

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.SimplyActuatedLemma
public import Papers.arxiv_2410_08653.VirtualConstraints

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# VNHC Relative-Degree Equivalence and Decoupling Matrix Identity

Formalizes the equivalence `hasVectorRelativeDegreeTwoOn_iff_hasNonlinearRelativeDegreeOn` with
`Dynamics.HasNonlinearRelativeDegreeOn` and the Section 3.2 decoupling matrix identity
`lieDecouplingMatrix_eq_decouplingMatrix` from Moran-MacDonald, Maggiore, and Wang
(`arXiv:2410.08653v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Kronecker Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instVCDTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- On Euclidean configuration space `ℝ^n` (`isAngle = false`) with `k = 1` scalar output,
MIMO vector relative degree `{2}` on an open set `U` agrees with
`Dynamics.HasNonlinearRelativeDegreeOn` of order `2`. -/
theorem hasVectorRelativeDegreeTwoOn_iff_hasNonlinearRelativeDegreeOn {n : ℕ}
    (S : MechanicalLagrangian n 1 (fun _ : Fin n ↦ false))
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    (h : ConfigSpace (fun _ : Fin n ↦ false) × (Fin n → ℝ) → ConfigSpace (fun _ : Fin 1 ↦ false))
    (U : Set ((Fin n → ℝ) × (Fin n → ℝ)))
    (hh : ContMDiff (phaseModel (fun _ : Fin n ↦ false))
      (configModel (fun _ : Fin 1 ↦ false)) 2 h) :
    let hScalar : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun z ↦ (configSpaceRealEquiv 1 (h (phaseCover (fun _ : Fin n ↦ false) z))) 0
    (∀ z ∈ phaseCover (fun _ : Fin n ↦ false) '' U, ∀ j : Fin 1,
        mfderiv (phaseModel (fun _ : Fin n ↦ false)) (configModel (fun _ : Fin 1 ↦ false)) h z
          (0, S.B *ᵥ Pi.single j 1) = 0) ∧
      (∀ z ∈ phaseCover (fun _ : Fin n ↦ false) '' U, IsUnit (lieDecouplingMatrix S h z)) ↔
      Dynamics.HasNonlinearRelativeDegreeOn (simplyActuatedDrift S) (simplyActuatedInputCol S 0)
        hScalar U 2 := by
  intro hScalar
  have h1p1 : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  have hmd_vnhc : ContMDiff (phaseModel (fun _ : Fin n ↦ false)) 𝓘(ℝ, Fin 1 → ℝ) 1
      (vnhcDriftDeriv S h) :=
    contMDiff_vnhcDriftDeriv S (m := 1) (by simp) (by simpa [h1p1] using hh)
  have hfd_dh : ∀ (z v : (Fin n → ℝ) × (Fin n → ℝ)),
      mfderiv (phaseModel (fun _ : Fin n ↦ false)) (configModel (fun _ : Fin 1 ↦ false)) h
        (phaseCover (fun _ : Fin n ↦ false) z) v 0 = fderiv ℝ hScalar z v := fun z v ↦ by
    have hmd := ((hh (phaseCover _ z)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hmd.comp z (hasMFDerivAt_phaseCover (fun _ : Fin n ↦ false) z)
    have hproj := (TauCeti.hasMFDerivAt_apply
      (M := fun _ : Fin 1 ↦ ConfigCoord false) (I := fun _ ↦ 𝓘(ℝ)) (0 : Fin 1)
      (h (phaseCover (fun _ : Fin n ↦ false) z))).comp z hcomp
    have hc : HasFDerivAt hScalar
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          ((mfderiv (phaseModel (fun _ : Fin n ↦ false))
            (configModel (fun _ : Fin 1 ↦ false)) h
            (phaseCover (fun _ : Fin n ↦ false) z)).comp
            (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))))) z :=
      hasMFDerivAt_iff_hasFDerivAt.mp hproj
    exact (DFunLike.congr_fun hc.fderiv v).symm
  have hlie_f0 : ∀ z, vnhcDriftDeriv S h (phaseCover (fun _ : Fin n ↦ false) z) 0 =
      Dynamics.lieDeriv (simplyActuatedDrift S) hScalar z := fun z ↦
    (congrFun (vnhcDriftDeriv_phaseCover_eq_mfderiv S h z) 0).trans
      ((hfd_dh z (simplyActuatedDrift S z)).trans (Dynamics.lieDeriv_def _ _ _).symm)
  have hfd_lie : ∀ (z v : (Fin n → ℝ) × (Fin n → ℝ)),
      mfderiv (phaseModel (fun _ : Fin n ↦ false)) 𝓘(ℝ, Fin 1 → ℝ) (vnhcDriftDeriv S h)
        (phaseCover (fun _ : Fin n ↦ false) z) v 0 =
      fderiv ℝ (Dynamics.lieDeriv (simplyActuatedDrift S) hScalar) z v := fun z v ↦ by
    have hmd := ((hmd_vnhc (phaseCover _ z)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hmd.comp z (hasMFDerivAt_phaseCover (fun _ : Fin n ↦ false) z)
    have hproj := (TauCeti.hasMFDerivAt_apply
      (M := fun _ : Fin 1 ↦ ℝ) (I := fun _ ↦ 𝓘(ℝ)) (0 : Fin 1)
      (vnhcDriftDeriv S h (phaseCover (fun _ : Fin n ↦ false) z))).comp z hcomp
    have hc : HasFDerivAt (fun z' ↦ vnhcDriftDeriv S h (phaseCover (fun _ : Fin n ↦ false) z') 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          ((mfderiv (phaseModel (fun _ : Fin n ↦ false)) 𝓘(ℝ, Fin 1 → ℝ) (vnhcDriftDeriv S h)
            (phaseCover (fun _ : Fin n ↦ false) z)).comp
            (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))))) z :=
      hasMFDerivAt_iff_hasFDerivAt.mp hproj
    have hfun : (fun z' ↦ vnhcDriftDeriv S h (phaseCover (fun _ : Fin n ↦ false) z') 0) =
        Dynamics.lieDeriv (simplyActuatedDrift S) hScalar := funext hlie_f0
    rw [hfun] at hc
    exact (DFunLike.congr_fun hc.fderiv v).symm
  constructor
  · rintro ⟨hzero, hunit⟩
    rw [Dynamics.hasNonlinearRelativeDegreeOn_iff]
    refine ⟨by omega, fun k hk x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def, simplyActuatedInputCol_apply,
        ← hB, ← hfd_dh x (0, S.B *ᵥ Pi.single 0 1)]
      exact congrFun (hzero (phaseCover _ x) ⟨x, hx, rfl⟩ 0) 0
    · rw [show (2 - 1 : ℕ) = 1 by rfl, Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def,
        simplyActuatedInputCol_apply, ← hB, ← hfd_lie x (0, S.B *ᵥ Pi.single 0 1)]
      have hu := hunit (phaseCover _ x) ⟨x, hx, rfl⟩
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, lieDecouplingMatrix_apply] at hu
      exact isUnit_iff_ne_zero.mp hu
  · intro hrel
    refine ⟨fun z hz j ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hz
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      refine funext fun i ↦ ?_
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      refine (hfd_dh x (0, S.B *ᵥ Pi.single 0 1)).trans ?_
      have h0 := hrel.lieDeriv_g_eq_zero (by omega : 0 < 2 - 1) hx
      simp only [Dynamics.iteratedLieDeriv_zero, Dynamics.lieDeriv_def,
        simplyActuatedInputCol_apply] at h0
      rw [hB]
      exact h0
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, lieDecouplingMatrix_apply,
        hfd_lie x (0, S.B *ᵥ Pi.single 0 1)]
      have hne := hrel.decoupling_ne_zero hx
      simp only [show (2 - 1 : ℕ) = 1 by rfl, Dynamics.iteratedLieDeriv_one,
        Dynamics.lieDeriv_def, simplyActuatedInputCol_apply] at hne
      rw [hB]
      exact isUnit_iff_ne_zero.mpr hne

/-- **Key decoupling identity (`main.tex:537-549`)**: if `h` is `C^2` and `dh_{p_a} = 0` on an open
set `U`, then at every `z ∈ U`, the Lie decoupling matrix `[L_{G_j} L_{F_0} h_i(z)]` equals
`decouplingMatrix S h z = (𝒜 - dh_{p_u} ℳ) [0; I_k]`. -/
theorem lieDecouplingMatrix_eq_decouplingMatrix {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U)
    (hpa : ∀ z ∈ U, dh_pa S.hk h z = 0) {z : ConfigSpace isAngle × (Fin n → ℝ)} (hzU : z ∈ U) :
    lieDecouplingMatrix S h z = decouplingMatrix S h z := by
  obtain ⟨zLift, rfl⟩ := phaseCover_surjective isAngle z
  have hh_comp : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (configModel errAngle) 2
      (h ∘ phaseCover isAngle) := hh.comp (contMDiff_phaseCover isAngle)
  obtain ⟨V, htilde, hV_open, hz₀V, hcd, -, -, hmf_eq⟩ :=
    exists_localChartLift_configSpace (m := (2 : ℕ∞ω)) (by simp) hh_comp zLift
  let W : Set ((Fin n → ℝ) × (Fin n → ℝ)) := V ∩ phaseCover isAngle ⁻¹' U
  have hW_nhds : W ∈ 𝓝 zLift :=
    (hV_open.inter (isOpen_phaseCover_preimage hU)).mem_nhds ⟨hz₀V, hzU⟩
  have hcd_W : ContDiffOn ℝ 2 htilde W := hcd.mono inter_subset_left
  have hsymm_htilde : IsSymmSndFDerivAt ℝ htilde zLift :=
    (hcd_W.contDiffAt hW_nhds).isSymmSndFDerivAt (by simp)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ htilde) zLift :=
    ((hcd_W.contDiffAt hW_nhds).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv_pa_zero : ∀ v : (Fin n → ℝ) × (Fin n → ℝ), ∀ j : Fin k,
      fderiv ℝ (fun w ↦ fderiv ℝ htilde w v) zLift (0, S.B *ᵥ Pi.single j 1) = 0 := fun v j ↦ by
    have hev : (fun w ↦ fderiv ℝ htilde w (0, S.B *ᵥ Pi.single j 1)) =ᶠ[𝓝 zLift]
        fun _ ↦ (0 : Fin k → ℝ) := by
      filter_upwards [hW_nhds] with w hw
      have h1 := mfderiv_comp_phaseCover_apply h w (0, S.B *ᵥ Pi.single j 1)
        ((hh (phaseCover isAngle w)).mdifferentiableAt (by simp))
      have h2 := DFunLike.congr_fun (hmf_eq w hw.1) (0, S.B *ᵥ Pi.single j 1)
      have h3 := (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h (phaseCover isAngle w)).mp
        (hpa _ hw.2) j
      exact (h1.trans h2).symm.trans h3
    have hfd_eq : fderiv ℝ (fun w ↦ fderiv ℝ htilde w (0, S.B *ᵥ Pi.single j 1)) zLift = 0 := by
      rw [hev.fderiv_eq, fderiv_fun_const]
      rfl
    have hflip : ∀ w u, fderiv ℝ (fun y ↦ fderiv ℝ htilde y w) zLift u =
        fderiv ℝ (fderiv ℝ htilde) zLift u w := fun w u ↦ by
      have ha : HasFDerivAt (fun y ↦ fderiv ℝ htilde y w)
          ((ContinuousLinearMap.apply ℝ (Fin k → ℝ) w).comp (fderiv ℝ (fderiv ℝ htilde) zLift))
          zLift :=
        (ContinuousLinearMap.apply ℝ (Fin k → ℝ) w).hasFDerivAt.comp zLift hdiff_fd.hasFDerivAt
      rw [ha.fderiv]
      rfl
    have hu := DFunLike.congr_fun hfd_eq v
    rw [hflip, hsymm_htilde.eq] at hu
    rw [hflip]
    exact hu
  have hline_deriv : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), ∀ j : Fin k,
      (∀ t : ℝ, zLift + t • (0, S.B *ᵥ Pi.single j 1) ∈ V →
        (fun i : Fin k ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h
          (phaseCover isAngle (zLift + t • (0, S.B *ᵥ Pi.single j 1))) w i) =
        fderiv ℝ htilde (zLift + t • (0, S.B *ᵥ Pi.single j 1)) w) →
      HasDerivAt (fun t : ℝ ↦ (fun i : Fin k ↦ mfderiv (phaseModel isAngle) (configModel errAngle)
        h (phaseCover isAngle (zLift + t • (0, S.B *ᵥ Pi.single j 1))) w i)) 0 (0 : ℝ) := by
    intro w j hmatch
    have hcont : ContinuousAt (fun t : ℝ ↦ zLift + t • (0, S.B *ᵥ Pi.single j 1)) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hev : (fun t : ℝ ↦ (fun i : Fin k ↦ mfderiv (phaseModel isAngle) (configModel errAngle)
        h (phaseCover isAngle (zLift + t • (0, S.B *ᵥ Pi.single j 1))) w i)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ fderiv ℝ htilde (zLift + t • (0, S.B *ᵥ Pi.single j 1)) w := by
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hV_open.mem_nhds hz₀V)] with t ht
      exact hmatch t ht
    have hline : HasFDerivAt (fun y ↦ fderiv ℝ htilde y w)
        (fderiv ℝ (fun y ↦ fderiv ℝ htilde y w) zLift) zLift :=
      (hdiff_fd.clm_apply (differentiableAt_const _)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ zLift + t • (0, S.B *ᵥ Pi.single j 1))
        (0, S.B *ᵥ Pi.single j 1) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (0, S.B *ᵥ Pi.single j 1)).const_add zLift
    have hcomp := (hline.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)).congr_of_eventuallyEq
      hev
    rw [hderiv_pa_zero w j] at hcomp
    exact hcomp
  have hmd_vnhc : MDifferentiableAt (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ)
      (vnhcDriftDeriv S h) (phaseCover isAngle zLift) := by
    have h1p1 : (1 + 1 : ℕ∞ω) = 2 := by norm_num
    exact ((contMDiff_vnhcDriftDeriv S (m := 1) (by simp) (by simpa [h1p1] using hh))
      (phaseCover isAngle zLift)).mdifferentiableAt one_ne_zero
  ext i j
  rw [lieDecouplingMatrix_apply, mfderiv_comp_phaseCover_apply _ zLift _ hmd_vnhc]
  let v : (Fin n → ℝ) × (Fin n → ℝ) := (0, S.B *ᵥ Pi.single j 1)
  have hcurve : HasDerivAt (fun t : ℝ ↦ zLift + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add zLift
  have hcomp_deriv : HasDerivAt
      (fun t : ℝ ↦ vnhcDriftDeriv S h (phaseCover isAngle (zLift + t • v)))
      (mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin k → ℝ)
        (vnhcDriftDeriv S h ∘ phaseCover isAngle) zLift v) (0 : ℝ) := by
    have hmd_comp := hmd_vnhc.comp zLift (hasMFDerivAt_phaseCover isAngle zLift).mdifferentiableAt
    exact (hasMFDerivAt_iff_hasFDerivAt.mp hmd_comp.hasMFDerivAt).comp_hasDerivAt_of_eq
      (0 : ℝ) hcurve (by simp)
  let q₀ := configCover isAngle zLift.1
  let p_t : ℝ → Fin n → ℝ := fun t ↦ zLift.2 + t • (S.B *ᵥ Pi.single j 1)
  have hp_t_0 : p_t 0 = zLift.2 := by simp [p_t]
  have hq_t : ∀ t : ℝ, (phaseCover isAngle (zLift + t • v)).1 = q₀ := fun t ↦ by
    simp [phaseCover_apply, v, q₀]
  have hp_t : ∀ t : ℝ, (phaseCover isAngle (zLift + t • v)).2 = p_t t := fun t ↦ by
    rw [phaseCover_apply]; rfl
  have hev_vnhc :
      (fun t : ℝ ↦ vnhcDriftDeriv S h (phaseCover isAngle (zLift + t • v))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦
        matA S (dh_q h (phaseCover isAngle (zLift + t • v))) q₀ *ᵥ p_t t -
        dh_pu S.hk h (phaseCover isAngle (zLift + t • v)) *ᵥ
          ((1 / 2 : ℝ) • (matM S q₀ (p_t t) *ᵥ p_t t) + unactPotentialGrad S q₀) := by
    have hzU' : zLift + (0 : ℝ) • v ∈ phaseCover isAngle ⁻¹' U := by simpa using hzU
    filter_upwards [hcurve.continuousAt.preimage_mem_nhds
      ((isOpen_phaseCover_preimage hU).mem_nhds hzU')] with t ht
    rw [vnhcDriftDeriv_eq_of_dh_pa_zero S h (hpa _ ht), hq_t t, hp_t t]
  have hmatch_w : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ), zLift + t • v ∈ V →
      (fun i' : Fin k ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h
        (phaseCover isAngle (zLift + t • v)) w i') = fderiv ℝ htilde (zLift + t • v) w :=
    fun w t ht ↦ by
      ext i'
      have h1 := mfderiv_comp_phaseCover_apply h (zLift + t • v) w
        ((hh (phaseCover isAngle _)).mdifferentiableAt (by simp))
      have h2 := DFunLike.congr_fun (hmf_eq _ ht) w
      exact congrFun (h1.trans h2) i'
  have hp_curve : HasDerivAt p_t (S.B *ᵥ Pi.single j 1) (0 : ℝ) := by
    simpa [p_t] using ((hasDerivAt_id (0 : ℝ)).smul_const (S.B *ᵥ Pi.single j 1)).const_add zLift.2
  have hM_curve : HasDerivAt (fun t : ℝ ↦
      (1 / 2 : ℝ) • (matM S q₀ (p_t t) *ᵥ p_t t) + unactPotentialGrad S q₀)
      (matM S q₀ zLift.2 *ᵥ (S.B *ᵥ Pi.single j 1)) (0 : ℝ) := by
    have h1 := (hasFDerivAt_half_matM_mulVec S q₀ zLift.2).comp_hasDerivAt_of_eq (0 : ℝ) hp_curve
      hp_t_0.symm
    exact h1.add_const (unactPotentialGrad S q₀)
  have hA_d : ∀ r c : Fin n, HasDerivAt (fun t : ℝ ↦
      dh_q h (phaseCover isAngle (zLift + t • v)) i r * (S.D q₀)⁻¹ r c) 0 (0 : ℝ) := fun r c ↦ by
    have hr := hasDerivAt_pi.mp (hline_deriv (Pi.single r 1, 0) j (hmatch_w (Pi.single r 1, 0))) i
    change HasDerivAt (fun t : ℝ ↦
      mfderiv (phaseModel isAngle) (configModel errAngle) h
        (phaseCover isAngle (zLift + t • (0, S.B *ᵥ Pi.single j 1)))
        (Pi.single r 1, 0) i) 0 (0 : ℝ) at hr
    have hr' : HasDerivAt (fun t : ℝ ↦
        dh_q h (phaseCover isAngle (zLift + t • v)) i r) 0 (0 : ℝ) := by
      simpa only [dh_q_apply, v] using hr
    simpa only [zero_mul] using hr'.mul_const ((S.D q₀)⁻¹ r c)
  have hpu_d : ∀ l : Fin (n - k), HasDerivAt (fun t : ℝ ↦
      dh_pu S.hk h (phaseCover isAngle (zLift + t • v)) i l) 0 (0 : ℝ) := fun l ↦ by
    have hl := hasDerivAt_pi.mp
      (hline_deriv (0, Pi.single (unactIdx S.hk l) 1) j
        (hmatch_w (0, Pi.single (unactIdx S.hk l) 1))) i
    change HasDerivAt (fun t : ℝ ↦
      mfderiv (phaseModel isAngle) (configModel errAngle) h
        (phaseCover isAngle (zLift + t • (0, S.B *ᵥ Pi.single j 1)))
        (0, Pi.single (unactIdx S.hk l) 1) i) 0 (0 : ℝ) at hl
    simpa only [dh_pu_apply, dh_p_apply, v] using hl
  have h1 : HasDerivAt (fun t : ℝ ↦
      (matA S (dh_q h (phaseCover isAngle (zLift + t • v))) q₀ *ᵥ p_t t) i)
      (∑ c : Fin n, (∑ r : Fin n, dh_q h (phaseCover isAngle zLift) i r *
        (S.D q₀)⁻¹ r c) * (S.B *ᵥ Pi.single j 1) c) (0 : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, matA_apply, Matrix.mul_apply]
    have hsum := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
      (HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦ hA_d r c).mul
        (hasDerivAt_pi.mp hp_curve c)
    convert hsum using 1
    simp only [zero_smul, zero_mul, add_zero, zero_add, Finset.sum_const_zero, hp_t_0,
      Matrix.mulVec, dotProduct]
  have h2 : HasDerivAt (fun t : ℝ ↦
      (dh_pu S.hk h (phaseCover isAngle (zLift + t • v)) *ᵥ
        ((1 / 2 : ℝ) • (matM S q₀ (p_t t) *ᵥ p_t t) + unactPotentialGrad S q₀)) i)
      (∑ l : Fin (n - k), dh_pu S.hk h (phaseCover isAngle zLift) i l *
        (matM S q₀ zLift.2 *ᵥ (S.B *ᵥ Pi.single j 1)) l) (0 : ℝ) := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
      (hpu_d l).mul (hasDerivAt_pi.mp hM_curve l)
    convert hsum using 1
    simp only [zero_mul, zero_add, zero_smul, add_zero, Matrix.mulVec, dotProduct]
  have hcoord : HasDerivAt (fun t : ℝ ↦
      (matA S (dh_q h (phaseCover isAngle (zLift + t • v))) q₀ *ᵥ p_t t -
        dh_pu S.hk h (phaseCover isAngle (zLift + t • v)) *ᵥ
          ((1 / 2 : ℝ) • (matM S q₀ (p_t t) *ᵥ p_t t) + unactPotentialGrad S q₀)) i)
      ((decouplingMatrix S h (phaseCover isAngle zLift)) i j) (0 : ℝ) := by
    refine (h1.sub h2).congr_deriv ?_
    have hmul_col : ∀ M : Matrix (Fin k) (Fin n) ℝ,
        (M *ᵥ (S.B *ᵥ Pi.single j 1)) i = (M * simplyActuatedInputMatrix S.hk) i j := fun M ↦ by
      rw [← hB, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hL1 : ∑ c : Fin n, (∑ r : Fin n, dh_q h (phaseCover isAngle zLift) i r *
        (S.D q₀)⁻¹ r c) * (S.B *ᵥ Pi.single j 1) c =
        (matA S (dh_q h (phaseCover isAngle zLift)) q₀ *ᵥ (S.B *ᵥ Pi.single j 1)) i := by
      simp only [Matrix.mulVec, dotProduct, matA_apply, Matrix.mul_apply]
    have hL2 : ∑ l : Fin (n - k), dh_pu S.hk h (phaseCover isAngle zLift) i l *
        (matM S q₀ zLift.2 *ᵥ (S.B *ᵥ Pi.single j 1)) l =
        ((dh_pu S.hk h (phaseCover isAngle zLift) * matM S q₀ zLift.2) *ᵥ
          (S.B *ᵥ Pi.single j 1)) i := by
      rw [← Matrix.mulVec_mulVec]; rfl
    rw [hL1, hL2, hmul_col, hmul_col, ← Matrix.sub_apply, ← Matrix.sub_mul, decouplingMatrix_apply,
      phaseCover_apply]
  have hcomp_i := (hasDerivAt_pi.mp hcomp_deriv i).congr_of_eventuallyEq
    (hev_vnhc.mono fun t ht ↦ (congrFun ht i).symm)
  exact hcomp_i.unique hcoord

end Papers.arxiv_2410_08653
