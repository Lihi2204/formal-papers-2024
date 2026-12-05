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

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.ODE.Basic

/-!
# Local ODE Trajectory Existence for Simply Actuated Mechanical Systems

Formalizes local Cauchy–Peano trajectory existence
(`exists_local_mechHamiltonianCurveOn_of_continuous`) for closed-loop mechanical systems on
`ConfigSpace isAngle × (Fin n → ℝ)` driven by any globally continuous state-feedback
controller `τ`, supporting Section 3.2 of Moran-MacDonald, Maggiore, and Wang
(`arXiv:2410.08653v1`). All proofs use standard Lean axioms.

## Main declarations

* `exists_local_mechHamiltonianCurveOn_of_continuous`: Cauchy–Peano local existence of
  closed-loop mechanical trajectories on $(-\delta, \delta)$ for any globally continuous
  feedback $\tau$.

## References

* A. Moran-MacDonald, M. Maggiore, and X. Wang, *From gymnastics to virtual nonholonomic
  constraints: energy injection, dissipation, and regulation for the acrobot*, IEEE Transactions
  on Control Systems Technology 32 (2024), 47–60, `arXiv:2410.08653v1`,
  `doi:10.1109/TCST.2023.3294065`.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Matrix Topology

local instance instRVETwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Local trajectory existence (Cauchy–Peano) on `ConfigSpace isAngle × (Fin n → ℝ)` for any
globally continuous state-feedback controller `τ`. -/
theorem exists_local_mechHamiltonianCurveOn_of_continuous {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ)) (hτ : Continuous τ)
    (z₀ : ConfigSpace isAngle × (Fin n → ℝ)) :
    ∃ δ > 0, ∃ (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ)),
      (q 0, p 0) = z₀ ∧
      IsMechHamiltonianCurveOn S (Ioo (-δ) δ) q p (fun t ↦ τ (q t, p t)) := by
  obtain ⟨x₀, hx₀⟩ := phaseCover_surjective isAngle z₀
  let g : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun x ↦ simplyActuatedDrift S x + (0, S.B *ᵥ τ (phaseCover isAngle x))
  have hg_cont : Continuous g := by
    have h1 : Continuous (simplyActuatedDrift S) := (contDiff_simplyActuatedDrift S).continuous
    have h2 : Continuous (fun x ↦ τ (phaseCover isAngle x)) :=
      hτ.comp (contMDiff_phaseCover isAngle (m := 0)).continuous
    have h3 : Continuous (fun x ↦ S.B *ᵥ τ (phaseCover isAngle x)) :=
      (LinearMap.toContinuousLinearMap S.B.mulVecLin).continuous.comp h2
    exact h1.add (continuous_const.prodMk h3)
  obtain ⟨α, _, hα0, hα_ic⟩ :=
    ODE.exists_isIntegralCurveAt_of_continuousAt (x₀ := x₀) (u := univ) Filter.univ_mem
      hg_cont.continuousOn 0
  obtain ⟨δ, hδ_pos, hδ_ic⟩ := isIntegralCurveAt_iff_exists_pos.mp hα_ic
  let q : ℝ → ConfigSpace isAngle := fun t ↦ configCover isAngle (α t).1
  let p : ℝ → Fin n → ℝ := fun t ↦ (α t).2
  refine ⟨δ, hδ_pos, q, p, ?_, ?_⟩
  · rw [← hx₀, ← hα0, phaseCover_apply]
  · rw [isMechHamiltonianCurveOn_def]
    intro t₀ ht₀
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ht₀
    have hα_d : HasDerivAt α (g (α t₀)) t₀ :=
      (hδ_ic t₀ ht₀_ball).hasDerivAt (Metric.isOpen_ball.mem_nhds ht₀_ball)
    refine ⟨fun t ↦ (α t).1, Filter.Eventually.of_forall fun _ ↦ rfl, ?_, ?_⟩
    · have hfst : HasDerivAt (fun t ↦ (α t).1) (g (α t₀)).1 t₀ :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hα_d
      refine hfst.congr_deriv ?_
      rw [vecGrad_mechHamiltonianLift_snd]
      dsimp only [g, p]
      rw [Prod.fst_add, simplyActuatedDrift_apply]
      exact add_zero _
    · have hsnd : HasDerivAt p (g (α t₀)).2 t₀ :=
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hα_d
      refine hsnd.congr_deriv ?_
      dsimp only [g, q, p]
      rw [Prod.snd_add, simplyActuatedDrift_apply, phaseCover_apply]

end Papers.arxiv_2410_08653
