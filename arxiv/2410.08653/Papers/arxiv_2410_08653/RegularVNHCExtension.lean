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
public import Papers.arxiv_2410_08653.RegularVNHCController
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.VirtualConstraints

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Continuity and Urysohn Controller Extension for Regular VNHCs

Formalizes continuity of the decoupling matrix (`continuous_decouplingMatrix`), openness of the
invertible locus (`isOpen_isUnit_decouplingMatrix`), continuity of the second drift derivative
(`continuous_vnhcSecondDriftDeriv`) and invariance controller
(`continuousOn_vnhcInvarianceController`), and global continuous Urysohn extension of the
invariance controller (`exists_continuous_controller_eq_vnhcInvarianceController`) for Section 3.2
of Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`). All proofs use standard Lean
axioms.

## Main declarations

* `continuous_decouplingMatrix`, `isOpen_isUnit_decouplingMatrix`: continuity of $H(q, p)$ and
  openness of $\{z \mid \mathrm{IsUnit}(H(z))\}$.
* `continuous_vnhcSecondDriftDeriv`, `continuousOn_vnhcInvarianceController`: continuity of
  $E(q, p)$ and $\tau_0(q, p)$ on the invertible locus.
* `exists_continuous_controller_eq_vnhcInvarianceController`: global continuous extension of
  $\tau_0$ agreeing on an open neighborhood $V_0 \supseteq \Gamma$.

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

local instance instRVXTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Continuity of the decoupling matrix `decouplingMatrix S h` for any `C^2` constraint `h`. -/
theorem continuous_decouplingMatrix {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h) :
    Continuous (decouplingMatrix S h) := by
  obtain ⟨hdhq, hdhpu⟩ := contMDiff_dh_q_and_dh_pu S.hk (m := (0 : ℕ∞ω)) (by simp)
    (by simpa using hh.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  refine continuous_matrix fun i j ↦ ?_
  simp only [decouplingMatrix_apply, Matrix.mul_apply, Matrix.sub_apply, matA_apply]
  refine continuous_finsetSum _ fun c _ ↦ (Continuous.sub ?_ ?_).mul continuous_const
  · refine continuous_finsetSum _ fun r _ ↦ (hdhq i r).continuous.mul ?_
    rw [← contMDiff_zero_iff (I := phaseModel isAngle) (I' := 𝓘(ℝ)),
      ← (isLocalDiffeomorph_phaseCover isAngle).contMDiff_comp_iff
        (phaseCover_surjective isAngle) (by simp),
      contMDiff_zero_iff]
    simp only [Function.comp_def, phaseCover_apply]
    exact ((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) r c).continuous.comp
      (continuous_fst : Continuous (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ))
  · refine continuous_finsetSum _ fun l _ ↦ (hdhpu i l).continuous.mul ?_
    rw [← contMDiff_zero_iff (I := phaseModel isAngle) (I' := 𝓘(ℝ)),
      ← (isLocalDiffeomorph_phaseCover isAngle).contMDiff_comp_iff
        (phaseCover_surjective isAngle) (by simp),
      contMDiff_zero_iff]
    simp only [Function.comp_def, phaseCover_apply, matM_apply]
    refine continuous_finsetSum _ fun r _ ↦ ((continuous_apply r).comp continuous_snd).mul ?_
    have hcd_M : ContDiff ℝ ∞ (fun q' : Fin n → ℝ ↦
        fderiv ℝ (fun q'' ↦ (S.D (configCover isAngle q''))⁻¹ r c) q'
          (Pi.single (unactIdx S.hk l) 1)) :=
      (((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) r c).fderiv_right
        (m := ∞) le_rfl).clm_apply contDiff_const
    have heq_M : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        configCoordDeriv (fun q' ↦ (S.D q')⁻¹ r c) (configCover isAngle z.1)
          (unactIdx S.hk l)) =
        fun z ↦ fderiv ℝ (fun q'' ↦ (S.D (configCover isAngle q''))⁻¹ r c) z.1
          (Pi.single (unactIdx S.hk l) 1) := funext fun z ↦
      configCoordDeriv_configCover (fun q' ↦ (S.D q')⁻¹ r c) z.1
        (((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) r c).differentiable
          (by simp) z.1) _
    rw [heq_M]
    exact hcd_M.continuous.comp continuous_fst

/-- Openness of the regular locus `{z | IsUnit (decouplingMatrix S h z)}` for a `C^2` constraint
`h`. -/
theorem isOpen_isUnit_decouplingMatrix {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h) :
    IsOpen {z | IsUnit (decouplingMatrix S h z)} := by
  have hc_det : Continuous (fun z ↦ (decouplingMatrix S h z).det) :=
    (continuous_decouplingMatrix S hh).matrix_det
  have heq : {z | IsUnit (decouplingMatrix S h z)} =
      (fun z ↦ (decouplingMatrix S h z).det) ⁻¹' {0}ᶜ := by
    ext z; simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  exact isClosed_singleton.isOpen_compl.preimage hc_det

/-- Continuity of the second drift derivative `vnhcSecondDriftDeriv S h` for any `C^2`
constraint `h`. -/
theorem continuous_vnhcSecondDriftDeriv {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h) :
    Continuous (vnhcSecondDriftDeriv S h) := by
  rw [← contMDiff_zero_iff (I := phaseModel isAngle) (I' := 𝓘(ℝ, Fin k → ℝ)),
    ← (isLocalDiffeomorph_phaseCover isAngle).contMDiff_comp_iff
      (phaseCover_surjective isAngle) (by simp),
    contMDiff_zero_iff]
  have h1p1 : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  have hmd1 : ContMDiff (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) 1 (vnhcDriftDeriv S h) :=
    contMDiff_vnhcDriftDeriv S (m := 1) (by simp) (by simpa [h1p1] using hh)
  have hcd : ContDiff ℝ 1 (vnhcDriftDeriv S h ∘ phaseCover isAngle) :=
    contMDiff_iff_contDiff.mp (hmd1.comp (contMDiff_phaseCover isAngle))
  have heq : vnhcSecondDriftDeriv S h ∘ phaseCover isAngle =
      fun zLift ↦ fderiv ℝ (vnhcDriftDeriv S h ∘ phaseCover isAngle) zLift
        (simplyActuatedDrift S zLift) := by
    funext zLift
    have hmd_pt : MDifferentiableAt (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ)
        (vnhcDriftDeriv S h) (phaseCover isAngle zLift) :=
      (hmd1 (phaseCover isAngle zLift)).mdifferentiableAt one_ne_zero
    have hdiff_pt : DifferentiableAt ℝ (vnhcDriftDeriv S h ∘ phaseCover isAngle) zLift :=
      (hcd.differentiable one_ne_zero) zLift
    have hmf := mfderiv_comp_phaseCover_apply (vnhcDriftDeriv S h) zLift
      (simplyActuatedDrift S zLift) hmd_pt
    have hcov := vnhcSecondDriftDeriv_eq_of_cover S h (qLift := zLift.1) rfl zLift.2
    have h1 : vnhcSecondDriftDeriv S h (phaseCover isAngle zLift) =
        mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h)
          (phaseCover isAngle zLift) (simplyActuatedDrift S zLift) := by
      rw [phaseCover_apply]
      exact hcov
    exact h1.trans (by rw [hmf, hdiff_pt.hasFDerivAt.hasMFDerivAt.mfderiv]; rfl)
  rw [heq]
  exact (hcd.continuous_fderiv one_ne_zero).clm_apply (contDiff_simplyActuatedDrift S).continuous

/-- Continuity of `vnhcInvarianceController S h` on the open regular locus where
`decouplingMatrix S h` is invertible. -/
theorem continuousOn_vnhcInvarianceController {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h) :
    ContinuousOn (vnhcInvarianceController S h) {z | IsUnit (decouplingMatrix S h z)} := by
  have hH : Continuous (decouplingMatrix S h) := continuous_decouplingMatrix S hh
  have hE : Continuous (vnhcSecondDriftDeriv S h) := continuous_vnhcSecondDriftDeriv S hh
  have hdet : Continuous (fun z ↦ (decouplingMatrix S h z).det) := hH.matrix_det
  have hadj : Continuous (fun z ↦ (decouplingMatrix S h z).adjugate) := hH.matrix_adjugate
  rw [continuousOn_pi]
  intro i
  have heq : (fun z ↦ vnhcInvarianceController S h z i) =
      fun z ↦ ∑ j : Fin k,
        (-(((decouplingMatrix S h z).det)⁻¹ * (decouplingMatrix S h z).adjugate i j)) *
          vnhcSecondDriftDeriv S h z j := by
    funext z
    simp only [vnhcInvarianceController_def, Matrix.mulVec, dotProduct, Matrix.inv_def,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ ↦
    ContinuousOn.mul ?_ ((continuous_apply j).comp hE).continuousOn
  refine ContinuousOn.neg (ContinuousOn.mul ?_ (hadj.matrix_elem i j).continuousOn)
  exact hdet.continuousOn.inv₀ fun z hz ↦ ((Matrix.isUnit_iff_isUnit_det _).mp hz).ne_zero

/-- Global continuous Urysohn extension of `vnhcInvarianceController S h` agreeing with it on an
open neighborhood `V₀ ⊆ U ∩ {z | IsUnit (decouplingMatrix S h z)}` of `vnhcManifold S h`. -/
theorem exists_continuous_controller_eq_vnhcInvarianceController {n k : ℕ}
    {isAngle : Fin n → Bool} {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U)
    (hG_U : vnhcManifold S h ⊆ U)
    (hunit : ∀ z ∈ vnhcManifold S h, IsUnit (decouplingMatrix S h z)) :
    ∃ (τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ))
      (V₀ : Set (ConfigSpace isAngle × (Fin n → ℝ))),
      Continuous τ ∧ IsOpen V₀ ∧ vnhcManifold S h ⊆ V₀ ∧
      V₀ ⊆ U ∩ {z | IsUnit (decouplingMatrix S h z)} ∧
      ∀ z ∈ V₀, τ z = vnhcInvarianceController S h z := by
  have hPM_coord : ∀ b : Bool, TopologicalSpace.PseudoMetrizableSpace (ConfigCoord b) := fun b ↦ by
    cases b
    · exact (UniformSpace.pseudoMetrizableSpace : TopologicalSpace.PseudoMetrizableSpace ℝ)
    · exact (UniformSpace.pseudoMetrizableSpace :
        TopologicalSpace.PseudoMetrizableSpace (AddCircle (2 * Real.pi)))
  let : TopologicalSpace.PseudoMetrizableSpace (ConfigSpace isAngle × (Fin n → ℝ)) :=
    @TopologicalSpace.pseudoMetrizableSpace_prod (ConfigSpace isAngle) (Fin n → ℝ) _ _
      (@TopologicalSpace.pseudoMetrizableSpace_pi _ _ _ _ fun i ↦ hPM_coord (isAngle i))
      (@TopologicalSpace.pseudoMetrizableSpace_pi _ _ _ _ fun _ ↦
        (UniformSpace.pseudoMetrizableSpace : TopologicalSpace.PseudoMetrizableSpace ℝ))
  let W : Set (ConfigSpace isAngle × (Fin n → ℝ)) :=
    U ∩ {z | IsUnit (decouplingMatrix S h z)}
  have hW_open : IsOpen W := hU.inter (isOpen_isUnit_decouplingMatrix S hh)
  have hG_W : vnhcManifold S h ⊆ W := subset_inter hG_U hunit
  have hG_closed : IsClosed (vnhcManifold S h) := isClosed_vnhcManifold S (hh.of_le one_le_two)
  obtain ⟨V₀, hV₀_open, hG_V₀, hV₀_clos⟩ := normal_exists_closure_subset hG_closed hW_open hG_W
  obtain ⟨V₁, hV₁_open, hV₀_V₁, hV₁_clos⟩ :=
    normal_exists_closure_subset isClosed_closure hW_open hV₀_clos
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hV₁_open.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.mpr hV₀_V₁)
  let τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ) :=
    fun z ↦ χ z • vnhcInvarianceController S h z
  refine ⟨τ, V₀, ?_, hV₀_open, hG_V₀, subset_closure.trans hV₀_clos, fun z hz ↦ ?_⟩
  · have hτ_on_W : ContinuousOn τ W :=
      χ.continuous.continuousOn.smul
        ((continuousOn_vnhcInvarianceController S hh).mono fun _ hz ↦ hz.2)
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ ∈ W
    · exact hτ_on_W.continuousAt (hW_open.mem_nhds hz₀)
    · have hz₀_compl : z₀ ∈ (closure V₁)ᶜ := fun hmem ↦ hz₀ (hV₁_clos hmem)
      have hev : τ =ᶠ[𝓝 z₀] fun _ ↦ (0 : Fin k → ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz₀_compl] with z hz
        have hzV₁ : z ∈ V₁ᶜ := fun hmem ↦ hz (subset_closure hmem)
        dsimp only [τ]
        rw [hχ0 hzV₁, Pi.zero_apply, zero_smul]
      exact continuousAt_const.congr hev.symm
  · dsimp only [τ]
    rw [hχ1 (subset_closure hz), Pi.one_apply, one_smul]

end Papers.arxiv_2410_08653
