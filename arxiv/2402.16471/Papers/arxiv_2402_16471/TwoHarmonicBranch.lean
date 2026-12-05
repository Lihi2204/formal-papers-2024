module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16471.DistinctCriticality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Anti-Phase Trajectory Bridge and Two-Harmonic Connecting Branch

Formalizes two components of Ocampo-Espindola, Kiss, Bick, and Wedgwood (`arXiv:2402.16471`):
1. The symmetric anti-phase out-of-phase trajectory bridge `pitchfork_outOfPhase_solutions_pi`
   (`GoingStrong_FINAL.tex:271-280,333-341`), pairing with `pitchfork_outOfPhase_solutions_zero`.
2. Section 2.1 (`GoingStrong_FINAL.tex:287`): the exact $C^\infty$ connecting equilibrium branch
   `twoHarmonicBranch` for $n = 2$, $\gamma_2 = 0$, $r \neq 0$, together with its nondegeneracy,
   strict monotonicity, emerging stability, lifted Eq. (2) trajectories outside both
   `inPhaseManifold` and `antiPhaseManifold`, and shared endpoint pitchfork criticality
   (`twoHarmonic_connecting_branch_gamma_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Anti-phase trajectory bridge**: `notMem_inPhaseManifold_of_sub_eq`,
  `notMem_antiPhaseManifold_of_sub_eq`, `pitchfork_outOfPhase_solutions_pi`.
- **Two-harmonic branch**: `twoHarmonicBranch`, `twoHarmonicBranch_def`,
  `twoHarmonicBranch_apply`, `twoHarmonicBranch_mem_Ioo`, `twoHarmonicBranch_midpoint`,
  `twoHarmonicBranch_pi_sub`, `twoHarmonicBranch_contDiff`, `twoHarmonicBranch_strictMonoOn`,
  `twoHarmonicBranch_strictAntiOn`, `twoHarmonic_phaseDiffField_eq`, `twoHarmonic_critD1Zero_eq`,
  `twoHarmonic_critD1Pi_eq`, `twoHarmonic_critD3Zero_eq`, `twoHarmonic_critD3Pi_eq`,
  `hasDerivAt_twoHarmonic_alpha`, `deriv_critD1Pi_pi_sub_of_gamma_zero`,
  `phaseDiffField_twoHarmonicBranch_eq_zero`, `deriv_alpha_phaseDiffField_twoHarmonicBranch`,
  `deriv_psi_phaseDiffField_twoHarmonicBranch`, `critD3Zero_twoHarmonicBranch_zero`,
  `critD3Pi_twoHarmonicBranch_pi`, `twoHarmonic_connecting_branch_gamma_zero`.
-/

public section

namespace Papers.arxiv_2402_16471

/-! ### Anti-phase out-of-phase trajectory bridge (`GoingStrong_FINAL.tex:271-280,333-341`) -/

section AntiPhaseTrajectoryBridge

private lemma notMem_circle_zero_of_abs_pos_lt {x : ℝ}
    (hpos : 0 < |x|) (hlt : |x| < 2 * Real.pi) :
    ((x : ℝ) : AddCircle (2 * Real.pi)) ≠ 0 := by
  intro hsub
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hsub
  have hk_eq : (k : ℝ) * (2 * Real.pi) = x := by simpa [zsmul_eq_mul] using hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Int.cast_zero, zero_mul] at hk_eq
    rw [← hk_eq, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have hmul : 2 * Real.pi ≤ |x| := by
      rw [← hk_eq, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    linarith

/-- Any pair $(\theta_1(t), \theta_2(t))$ with $\theta_2(t) - \theta_1(t) = \psi$ and
$0 < |\psi| < 2\pi$ avoids the in-phase manifold `inPhaseManifold`. -/
theorem notMem_inPhaseManifold_of_sub_eq {θ₁ θ₂ : ℝ → ℝ} {ψ t : ℝ}
    (hdiff : θ₂ t - θ₁ t = ψ) (hpos : 0 < |ψ|) (hlt : |ψ| < 2 * Real.pi) :
    ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
      inPhaseManifold := by
  rw [mem_inPhaseManifold_iff]
  intro heq
  dsimp only at heq
  apply notMem_circle_zero_of_abs_pos_lt hpos hlt
  have hsub : ((θ₂ t - θ₁ t : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, ← heq, sub_self]
  simpa [hdiff] using hsub

/-- Any pair $(\theta_1(t), \theta_2(t))$ with $\theta_2(t) - \theta_1(t) = \pi + u$ and
$0 < |u| < 2\pi$ avoids the anti-phase manifold `antiPhaseManifold`. -/
theorem notMem_antiPhaseManifold_of_sub_eq {θ₁ θ₂ : ℝ → ℝ} {u t : ℝ}
    (hdiff : θ₂ t - θ₁ t = Real.pi + u) (hpos : 0 < |u|) (hlt : |u| < 2 * Real.pi) :
    ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
      antiPhaseManifold := by
  rw [mem_antiPhaseManifold_iff]
  intro heq
  dsimp only at heq
  apply notMem_circle_zero_of_abs_pos_lt hpos hlt
  have h0 :
      ((θ₂ t - θ₁ t + Real.pi - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    have hper : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 :=
      AddCircle.coe_period (2 * Real.pi)
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_sub, heq, hper, sub_zero]
    abel
  simpa [show θ₂ t - θ₁ t + Real.pi - 2 * Real.pi = u by linarith] using h0

/-- Combining `HasSupercriticalAntiPhase` / `HasSubcriticalAntiPhase` with
`pitchfork_at_pi_of_transverse` and `isPhaseOscillatorSol_of_phaseDiffField_eq_zero` produces
emerging nontrivial phase-locked trajectories of Eq. (2) outside `antiPhaseManifold` and
`inPhaseManifold`, along both the secondary curve $\alpha(u)$ and the bifurcating parameter side
near $\alpha_\pi$. -/
theorem pitchfork_outOfPhase_solutions_pi {n : ℕ} {a γ : ℕ → ℝ} {απ : ℝ}
    (h : HasSupercriticalAntiPhase n a γ απ ∨ HasSubcriticalAntiPhase n a γ απ) :
    let d₁ := deriv (critD1Pi n a γ) απ
    let c₃ := critD3Pi n a γ απ
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ αCurve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) αCurve (Set.Ioo (-ε) ε) ∧
      αCurve 0 = απ ∧ deriv αCurve 0 = 0 ∧
      deriv (deriv αCurve) 0 = -(2 * c₃) / d₁ ∧ deriv (deriv αCurve) 0 ≠ 0 ∧
      (∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → ∀ ω θ₀ : ℝ,
        ∃ θ₁ θ₂ : ℝ → ℝ,
          θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u) ∧
          IsPhaseOscillatorSol n a γ ω (αCurve u) θ₁ θ₂ ∧
          (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u) ∧
          ∀ t : ℝ,
            ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
              antiPhaseManifold ∧
            ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
              inPhaseManifold) ∧
      (HasSupercriticalAntiPhase n a γ απ →
        ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → deriv (phaseDiffFieldPi n a γ (αCurve u)) u < 0) ∧
      (HasSubcriticalAntiPhase n a γ απ →
        ∀ u ∈ Set.Ioo (-ε) ε, u ≠ 0 → 0 < deriv (phaseDiffFieldPi n a γ (αCurve u)) u) ∧
      (0 < -(2 * c₃) / d₁ →
        ∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo απ (απ + η₀),
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            ∀ ω θ₀ : ℝ,
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u₁) ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
                (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u₁) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    antiPhaseManifold ∧
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold) ∧
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u₂) ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
                (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u₂) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    antiPhaseManifold ∧
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold)) ∧
      (-(2 * c₃) / d₁ < 0 →
        ∃ η₀ ∈ Set.Ioo 0 η, ∀ α ∈ Set.Ioo (απ - η₀) απ,
          ∃ u₁ ∈ Set.Ioo (-ε) 0, ∃ u₂ ∈ Set.Ioo 0 ε,
            ∀ ω θ₀ : ℝ,
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u₁) ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
                (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u₁) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    antiPhaseManifold ∧
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold) ∧
              (∃ θ₁ θ₂ : ℝ → ℝ, θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u₂) ∧
                IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
                (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u₂) ∧
                ∀ t : ℝ,
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    antiPhaseManifold ∧
                  ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                    inPhaseManifold)) := by
  have h1 : critD1Pi n a γ απ = 0 := h.elim
    (fun hs ↦ ((hasSupercriticalAntiPhase_iff n a γ απ).mp hs).2.1)
    (fun hs ↦ ((hasSubcriticalAntiPhase_iff n a γ απ).mp hs).2.1)
  have hd : deriv (critD1Pi n a γ) απ ≠ 0 := h.elim
    (fun hs ↦ ((hasSupercriticalAntiPhase_iff n a γ απ).mp hs).2.2.1)
    (fun hs ↦ ((hasSubcriticalAntiPhase_iff n a γ απ).mp hs).2.2.1)
  have h3 : critD3Pi n a γ απ ≠ 0 := h.elim
    (fun hs ↦ ((hasSupercriticalAntiPhase_iff n a γ απ).mp hs).2.2.2.ne)
    (fun hs ↦ ((hasSubcriticalAntiPhase_iff n a γ απ).mp hs).2.2.2.ne')
  obtain ⟨ε₀, hε₀, η, hη, αCurve, hαC, hαC0, hd1, hd2, hd2_ne, hsol, -, hpos, hneg, hstab,
      hinstab⟩ :=
    pitchfork_at_pi_of_transverse h1 hd h3
  let ε : ℝ := min (ε₀ / 2) Real.pi
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) Real.pi_pos
  have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le_pi : ε ≤ Real.pi := min_le_right _ _
  have hsub_Icc : Set.Icc (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ :=
    Set.Icc_subset_Ioo (neg_lt_neg hε_lt₀) hε_lt₀
  have hsub_Ioo : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ :=
    Set.Ioo_subset_Ioo (neg_le_neg hε_lt₀.le) hε_lt₀.le
  have hcontL : ContinuousOn αCurve (Set.Icc (-ε) 0) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_right hε_pos.le).trans hsub_Icc)
  have hcontR : ContinuousOn αCurve (Set.Icc 0 ε) :=
    hαC.continuousOn.mono ((Set.Icc_subset_Icc_left (by linarith)).trans hsub_Icc)
  have htraj : ∀ {α u : ℝ}, u ∈ Set.Ioo (-ε) ε → u ≠ 0 → phaseDiffFieldPi n a γ α u = 0 →
      ∀ ω θ₀ : ℝ, ∃ θ₁ θ₂ : ℝ → ℝ,
        θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + (Real.pi + u) ∧
        IsPhaseOscillatorSol n a γ ω α θ₁ θ₂ ∧
        (∀ t : ℝ, θ₂ t - θ₁ t = Real.pi + u) ∧
        ∀ t : ℝ,
          ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
            antiPhaseManifold ∧
          ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
            inPhaseManifold := by
    intro α u hu hu_ne hzero ω θ₀
    have hzero' : phaseDiffField n a γ α (Real.pi + u) = 0 := by
      simpa [phaseDiffFieldPi_apply] using hzero
    obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, -⟩ :=
      isPhaseOscillatorSol_of_phaseDiffField_eq_zero hzero' ω θ₀
    have hu_abs : |u| < ε := abs_lt.mpr hu
    have hu_lt_2pi : |u| < 2 * Real.pi := by linarith
    have hpsi_pos : 0 < |Real.pi + u| := by
      have : 0 < Real.pi + u := by linarith [hu.1]
      exact abs_pos.mpr this.ne'
    have hpsi_lt_2pi : |Real.pi + u| < 2 * Real.pi := by
      have h1 : 0 < Real.pi + u := by linarith [hu.1]
      have h2 : Real.pi + u < 2 * Real.pi := by linarith [hu.2]
      rw [abs_of_pos h1]; exact h2
    refine ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, fun t ↦ ⟨?_, ?_⟩⟩
    · exact notMem_antiPhaseManifold_of_sub_eq (hdiff t) (abs_pos.mpr hu_ne) hu_lt_2pi
    · exact notMem_inPhaseManifold_of_sub_eq (hdiff t) hpsi_pos hpsi_lt_2pi
  refine ⟨ε, hε_pos, η, hη, αCurve, hαC.mono hsub_Ioo, hαC0, hd1, hd2, hd2_ne,
    fun u hu hu_ne ω θ₀ ↦ htraj hu hu_ne (hsol u (hsub_Ioo hu)) ω θ₀,
    fun hsup u hu hu_ne ↦ hstab ((hasSupercriticalAntiPhase_iff n a γ απ).mp hsup).2.2.2 u
      (hsub_Ioo hu) hu_ne,
    fun hsub u hu hu_ne ↦ hinstab ((hasSubcriticalAntiPhase_iff n a γ απ).mp hsub).2.2.2 u
      (hsub_Ioo hu) hu_ne,
    fun hpitch ↦ ?_, fun hpitch ↦ ?_⟩
  · obtain ⟨hgt, -, -⟩ := hpos hpitch
    have hL_gt : απ < αCurve (-ε) :=
      hgt (-ε) (hsub_Icc ⟨le_rfl, by linarith⟩) (neg_ne_zero.mpr hε_pos.ne')
    have hR_gt : απ < αCurve ε :=
      hgt ε (hsub_Icc ⟨by linarith, le_rfl⟩) hε_pos.ne'
    let η₀ : ℝ := min (η / 2) (min (αCurve (-ε) - απ) (αCurve ε - απ))
    have hη₀_pos : 0 < η₀ :=
      lt_min (half_pos hη) (lt_min (sub_pos.mpr hL_gt) (sub_pos.mpr hR_gt))
    refine ⟨η₀, ⟨hη₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)⟩, fun α hα ↦ ?_⟩
    have hη_L : η₀ ≤ αCurve (-ε) - απ := (min_le_right _ _).trans (min_le_left _ _)
    have hη_R : η₀ ≤ αCurve ε - απ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc' (by linarith : -ε ≤ 0) hcontL
      ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hη_L]⟩
    obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := intermediate_value_Icc hε_pos.le hcontR
      ⟨hαC0 ▸ hα.1.le, by linarith [hα.2, hη_R]⟩
    have hu₁_Ioo : u₁ ∈ Set.Ioo (-ε) 0 :=
      ⟨lt_of_le_of_ne hu₁_Icc.1 fun h ↦ by linarith [h ▸ hu₁_eq, hα.2, hη_L],
        lt_of_le_of_ne hu₁_Icc.2 fun h ↦ by linarith [hαC0 ▸ h ▸ hu₁_eq, hα.1]⟩
    have hu₂_Ioo : u₂ ∈ Set.Ioo 0 ε :=
      ⟨lt_of_le_of_ne hu₂_Icc.1 fun h ↦ by linarith [hαC0 ▸ h.symm ▸ hu₂_eq, hα.1],
        lt_of_le_of_ne hu₂_Icc.2 fun h ↦ by linarith [h ▸ hu₂_eq, hα.2, hη_R]⟩
    have hu₁_mem : u₁ ∈ Set.Ioo (-ε) ε := ⟨hu₁_Ioo.1, hu₁_Ioo.2.trans hε_pos⟩
    have hu₂_mem : u₂ ∈ Set.Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε_pos).trans hu₂_Ioo.1, hu₂_Ioo.2⟩
    have hz₁ : phaseDiffFieldPi n a γ α u₁ = 0 := by
      rw [← hu₁_eq]; exact hsol u₁ (hsub_Ioo hu₁_mem)
    have hz₂ : phaseDiffFieldPi n a γ α u₂ = 0 := by
      rw [← hu₂_eq]; exact hsol u₂ (hsub_Ioo hu₂_mem)
    exact ⟨u₁, hu₁_Ioo, u₂, hu₂_Ioo, fun ω θ₀ ↦
      ⟨htraj hu₁_mem hu₁_Ioo.2.ne hz₁ ω θ₀, htraj hu₂_mem hu₂_Ioo.1.ne' hz₂ ω θ₀⟩⟩
  · obtain ⟨hlt, -, -⟩ := hneg hpitch
    have hL_lt : αCurve (-ε) < απ :=
      hlt (-ε) (hsub_Icc ⟨le_rfl, by linarith⟩) (neg_ne_zero.mpr hε_pos.ne')
    have hR_lt : αCurve ε < απ :=
      hlt ε (hsub_Icc ⟨by linarith, le_rfl⟩) hε_pos.ne'
    let η₀ : ℝ := min (η / 2) (min (απ - αCurve (-ε)) (απ - αCurve ε))
    have hη₀_pos : 0 < η₀ :=
      lt_min (half_pos hη) (lt_min (sub_pos.mpr hL_lt) (sub_pos.mpr hR_lt))
    refine ⟨η₀, ⟨hη₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)⟩, fun α hα ↦ ?_⟩
    have hη_L : η₀ ≤ απ - αCurve (-ε) := (min_le_right _ _).trans (min_le_left _ _)
    have hη_R : η₀ ≤ απ - αCurve ε := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc (by linarith : -ε ≤ 0) hcontL
      ⟨by linarith [hα.1, hη_L], hαC0 ▸ hα.2.le⟩
    obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := intermediate_value_Icc' hε_pos.le hcontR
      ⟨by linarith [hα.1, hη_R], hαC0 ▸ hα.2.le⟩
    have hu₁_Ioo : u₁ ∈ Set.Ioo (-ε) 0 :=
      ⟨lt_of_le_of_ne hu₁_Icc.1 fun h ↦ by linarith [h ▸ hu₁_eq, hα.1, hη_L],
        lt_of_le_of_ne hu₁_Icc.2 fun h ↦ by linarith [hαC0 ▸ h ▸ hu₁_eq, hα.2]⟩
    have hu₂_Ioo : u₂ ∈ Set.Ioo 0 ε :=
      ⟨lt_of_le_of_ne hu₂_Icc.1 fun h ↦ by linarith [hαC0 ▸ h.symm ▸ hu₂_eq, hα.2],
        lt_of_le_of_ne hu₂_Icc.2 fun h ↦ by linarith [h ▸ hu₂_eq, hα.1, hη_R]⟩
    have hu₁_mem : u₁ ∈ Set.Ioo (-ε) ε := ⟨hu₁_Ioo.1, hu₁_Ioo.2.trans hε_pos⟩
    have hu₂_mem : u₂ ∈ Set.Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε_pos).trans hu₂_Ioo.1, hu₂_Ioo.2⟩
    have hz₁ : phaseDiffFieldPi n a γ α u₁ = 0 := by
      rw [← hu₁_eq]; exact hsol u₁ (hsub_Ioo hu₁_mem)
    have hz₂ : phaseDiffFieldPi n a γ α u₂ = 0 := by
      rw [← hu₂_eq]; exact hsol u₂ (hsub_Ioo hu₂_mem)
    exact ⟨u₁, hu₁_Ioo, u₂, hu₂_Ioo, fun ω θ₀ ↦
      ⟨htraj hu₁_mem hu₁_Ioo.2.ne hz₁ ω θ₀, htraj hu₂_mem hu₂_Ioo.1.ne' hz₂ ω θ₀⟩⟩

end AntiPhaseTrajectoryBridge

/-! ### Section 2.1: Two-harmonic connecting branch (`GoingStrong_FINAL.tex:287`) -/

section TwoHarmonicBranch

/-- Explicit connecting equilibrium curve $\alpha(\psi)$ around $\alpha = \pi/2$ for the normalized
two-harmonic phase-difference system with $a_1 = 1$, $a_2 = r$, $\gamma_1 = \gamma_2 = 0$:
$\alpha(\psi) = \frac{\pi}{2} - \arcsin\!\left(\frac{4 r \cos\psi}{1 + \sqrt{1 + 32 r^2
\cos^2\psi}}\right)$. -/
noncomputable def twoHarmonicBranch (r ψ : ℝ) : ℝ :=
  Real.pi / 2 -
    Real.arcsin ((4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)))

/-- Definitional unfolding of `twoHarmonicBranch`. -/
theorem twoHarmonicBranch_def (r : ℝ) :
    twoHarmonicBranch r = fun ψ ↦
      Real.pi / 2 -
        Real.arcsin
          ((4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2))) := by
  rfl

/-- Pointwise evaluation of `twoHarmonicBranch`. -/
@[simp] theorem twoHarmonicBranch_apply (r ψ : ℝ) :
    twoHarmonicBranch r ψ =
      Real.pi / 2 -
        Real.arcsin
          ((4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2))) := by
  rfl

private noncomputable def branchArg (c : ℝ) : ℝ :=
  (4 * c) / (1 + Real.sqrt (1 + 32 * c ^ 2))

private lemma branchArg_mul_cos (r ψ : ℝ) :
    (4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) =
      branchArg (r * Real.cos ψ) := by
  simp only [branchArg]
  rw [show 4 * (r * Real.cos ψ) = 4 * r * Real.cos ψ by ring,
    show 32 * (r * Real.cos ψ) ^ 2 = 32 * r ^ 2 * Real.cos ψ ^ 2 by ring]

private lemma sqrt_rad_ge_one (c : ℝ) : 1 ≤ Real.sqrt (1 + 32 * c ^ 2) := by
  simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg c] : (1 : ℝ) ≤ 1 + 32 * c ^ 2)

private lemma branchArg_sq_lt_half (c : ℝ) : branchArg c ^ 2 < 1 / 2 := by
  let S := Real.sqrt (1 + 32 * c ^ 2)
  have hS_ge : 1 ≤ S := sqrt_rad_ge_one c
  have hS_sq : S ^ 2 = 1 + 32 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < 1 + S := by linarith
  have hnum_lt : 2 * (4 * c) ^ 2 < (1 + S) ^ 2 := by
    have : (1 + S) ^ 2 = 2 + 2 * S + 32 * c ^ 2 := by nlinarith [hS_sq]
    linarith
  have hdiv : (4 * c) ^ 2 / (1 + S) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (pow_pos hden_pos 2) (by norm_num)]
    linarith
  simpa [branchArg, div_pow] using hdiv

private lemma branchArg_abs_lt_sqrt_two_div_two (c : ℝ) :
    |branchArg c| < Real.sqrt 2 / 2 := by
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  have hsq : branchArg c ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [branchArg_sq_lt_half c]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hpos.le)

private lemma branchArg_abs_lt_one (c : ℝ) : |branchArg c| < 1 := by
  have hsq : branchArg c ^ 2 < 1 ^ 2 := by linarith [branchArg_sq_lt_half c]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq zero_le_one)

private lemma branchArg_quad (c : ℝ) :
    4 * c * branchArg c ^ 2 + branchArg c - 2 * c = 0 := by
  let S := Real.sqrt (1 + 32 * c ^ 2)
  have hS_ge : 1 ≤ S := sqrt_rad_ge_one c
  have hden_ne : 1 + S ≠ 0 := by linarith
  have hS_sq : S ^ 2 = 1 + 32 * c ^ 2 := Real.sq_sqrt (by positivity)
  change 4 * c * ((4 * c) / (1 + S)) ^ 2 + (4 * c) / (1 + S) - 2 * c = 0
  field_simp [hden_ne]
  rw [show (1 + S) ^ 2 = 1 + 2 * S + S ^ 2 by ring, hS_sq]
  ring

private lemma branchArg_inv (c : ℝ) :
    branchArg c / (2 * (1 - 2 * branchArg c ^ 2)) = c := by
  have hden_ne : 2 * (1 - 2 * branchArg c ^ 2) ≠ 0 := by linarith [branchArg_sq_lt_half c]
  rw [div_eq_iff hden_ne]
  linarith [branchArg_quad c]

private lemma branchArg_strictMono : StrictMono branchArg := by
  intro c₁ c₂ hc
  by_contra hle
  have hx_le : branchArg c₂ ≤ branchArg c₁ := not_lt.mp hle
  have h1 : 0 < 1 - 2 * branchArg c₁ ^ 2 := by linarith [branchArg_sq_lt_half c₁]
  have h2 : 0 < 1 - 2 * branchArg c₂ ^ 2 := by linarith [branchArg_sq_lt_half c₂]
  have hx1_abs : |branchArg c₁| < Real.sqrt 2 / 2 := branchArg_abs_lt_sqrt_two_div_two c₁
  have hx2_abs : |branchArg c₂| < Real.sqrt 2 / 2 := branchArg_abs_lt_sqrt_two_div_two c₂
  have hprod_lt : |branchArg c₁ * branchArg c₂| < 1 / 2 := by
    rw [abs_mul]
    have hmul := mul_lt_mul' hx1_abs.le hx2_abs (abs_nonneg _) (by positivity)
    have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hpos_mid : 0 < 1 + 2 * branchArg c₁ * branchArg c₂ := by
    linarith [(abs_lt.mp hprod_lt).1]
  have hc_diff :
      c₁ - c₂ =
        (branchArg c₁ - branchArg c₂) * (1 + 2 * branchArg c₁ * branchArg c₂) /
          (2 * (1 - 2 * branchArg c₁ ^ 2) * (1 - 2 * branchArg c₂ ^ 2)) := by
    let x₁ := branchArg c₁
    let x₂ := branchArg c₂
    have hc1 : c₁ = x₁ / (2 * (1 - 2 * x₁ ^ 2)) := (branchArg_inv c₁).symm
    have hc2 : c₂ = x₂ / (2 * (1 - 2 * x₂ ^ 2)) := (branchArg_inv c₂).symm
    have hd1 : 2 * (1 - 2 * x₁ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (by dsimp [x₁]; linarith)
    have hd2 : 2 * (1 - 2 * x₂ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (by dsimp [x₂]; linarith)
    have hd12 : 2 * (1 - 2 * x₁ ^ 2) * (1 - 2 * x₂ ^ 2) ≠ 0 :=
      mul_ne_zero hd1 (by dsimp [x₂]; linarith)
    conv_lhs => rw [hc1, hc2]
    change x₁ / (2 * (1 - 2 * x₁ ^ 2)) - x₂ / (2 * (1 - 2 * x₂ ^ 2)) =
      (x₁ - x₂) * (1 + 2 * x₁ * x₂) / (2 * (1 - 2 * x₁ ^ 2) * (1 - 2 * x₂ ^ 2))
    rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd12]
    ring
  have hnonneg : 0 ≤ c₁ - c₂ := by
    rw [hc_diff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx_le) hpos_mid.le) (by positivity)
  linarith

/-- For every $r, \psi \in \mathbb{R}$, `twoHarmonicBranch r ψ` lies strictly in
$(\pi/4, 3\pi/4) \subseteq (0, \pi)$. -/
theorem twoHarmonicBranch_mem_Ioo (r ψ : ℝ) :
    twoHarmonicBranch r ψ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) := by
  have habs := branchArg_abs_lt_sqrt_two_div_two (r * Real.cos ψ)
  have hmem_x : branchArg (r * Real.cos ψ) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hlt := branchArg_abs_lt_one (r * Real.cos ψ)
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hmem_p : Real.sqrt 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hsin4]; exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hmem_n : -(Real.sqrt 2 / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hsin4]; exact ⟨by linarith [Real.sin_le_one (Real.pi / 4)],
      by linarith [Real.neg_one_le_sin (Real.pi / 4)]⟩
  have harc_p : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← hsin4]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harc_n : Real.arcsin (-(Real.sqrt 2 / 2)) = -Real.pi / 4 := by
    rw [Real.arcsin_neg, harc_p]; ring
  have hlt1 : Real.arcsin (branchArg (r * Real.cos ψ)) < Real.pi / 4 := by
    rw [← harc_p]
    exact Real.strictMonoOn_arcsin hmem_x hmem_p (abs_lt.mp habs).2
  have hlt2 : -Real.pi / 4 < Real.arcsin (branchArg (r * Real.cos ψ)) := by
    rw [← harc_n]
    exact Real.strictMonoOn_arcsin hmem_n hmem_x (abs_lt.mp habs).1
  have harg :
      twoHarmonicBranch r ψ = Real.pi / 2 - Real.arcsin (branchArg (r * Real.cos ψ)) := by
    rw [twoHarmonicBranch_apply, branchArg_mul_cos]
  rw [harg]
  exact ⟨by linarith, by linarith⟩

/-- At the midpoint $\psi = \pi/2$, `twoHarmonicBranch r (π / 2) = π / 2`. -/
theorem twoHarmonicBranch_midpoint (r : ℝ) :
    twoHarmonicBranch r (Real.pi / 2) = Real.pi / 2 := by
  simp [twoHarmonicBranch_apply]

/-- Reflection symmetry $\alpha(\pi - \psi) = \pi - \alpha(\psi)$ of `twoHarmonicBranch`. -/
theorem twoHarmonicBranch_pi_sub (r ψ : ℝ) :
    twoHarmonicBranch r (Real.pi - ψ) = Real.pi - twoHarmonicBranch r ψ := by
  have harg :
      (4 * r * Real.cos (Real.pi - ψ)) /
          (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos (Real.pi - ψ) ^ 2)) =
        -((4 * r * Real.cos ψ) /
          (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2))) := by
    rw [Real.cos_pi_sub, neg_sq]; ring
  rw [twoHarmonicBranch_apply, twoHarmonicBranch_apply, harg, Real.arcsin_neg]
  ring

/-- `twoHarmonicBranch r` is $C^\infty$ smooth everywhere on $\mathbb{R}$. -/
theorem twoHarmonicBranch_contDiff (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twoHarmonicBranch r) := by
  have hrad_ne : ∀ ψ : ℝ, 1 + 32 * r ^ 2 * Real.cos ψ ^ 2 ≠ 0 := fun ψ ↦ by positivity
  have hrad_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ψ : ℝ ↦ 1 + 32 * r ^ 2 * Real.cos ψ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.pow 2))
  have hsqrt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ψ : ℝ ↦ Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) :=
    hrad_cd.sqrt hrad_ne
  have hden_ne : ∀ ψ : ℝ, 1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2) ≠ 0 :=
    fun ψ ↦ by positivity
  have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun ψ : ℝ ↦ 4 * r * Real.cos ψ) :=
    contDiff_const.mul Real.contDiff_cos
  have harg_cd :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun ψ : ℝ ↦
          (4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2))) :=
    hnum_cd.div (contDiff_const.add hsqrt_cd) hden_ne
  have harc_cd :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun ψ : ℝ ↦
          Real.arcsin
            ((4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)))) := by
    rw [contDiff_iff_contDiffAt]
    intro ψ
    have habs :
        |branchArg (r * Real.cos ψ)| < 1 := branchArg_abs_lt_one (r * Real.cos ψ)
    have hx_eq :
        (4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) =
          branchArg (r * Real.cos ψ) :=
      branchArg_mul_cos r ψ
    have h1 :
        (4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) ≠ -1 := by
      rw [hx_eq]; linarith [(abs_lt.mp habs).1]
    have h2 :
        (4 * r * Real.cos ψ) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) ≠ 1 := by
      rw [hx_eq]; linarith [(abs_lt.mp habs).2]
    exact ContDiffAt.comp (g := Real.arcsin) ψ
      (Real.contDiffAt_arcsin h1 h2 (n := (⊤ : ℕ∞))) harg_cd.contDiffAt
  exact contDiff_const.sub harc_cd

/-- For $0 < r$, `twoHarmonicBranch r` is strictly increasing on $[0, \pi]$. -/
theorem twoHarmonicBranch_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (twoHarmonicBranch r) (Set.Icc 0 Real.pi) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hlt
  have hcos : Real.cos ψ₂ < Real.cos ψ₁ := Real.strictAntiOn_cos hψ₁ hψ₂ hlt
  have hc : r * Real.cos ψ₂ < r * Real.cos ψ₁ := mul_lt_mul_of_pos_left hcos hr
  have hx : branchArg (r * Real.cos ψ₂) < branchArg (r * Real.cos ψ₁) := branchArg_strictMono hc
  have hm₁ : branchArg (r * Real.cos ψ₁) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := branchArg_abs_lt_one (r * Real.cos ψ₁)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have hm₂ : branchArg (r * Real.cos ψ₂) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := branchArg_abs_lt_one (r * Real.cos ψ₂)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have harc := Real.strictMonoOn_arcsin hm₂ hm₁ hx
  rw [twoHarmonicBranch_apply, twoHarmonicBranch_apply, branchArg_mul_cos, branchArg_mul_cos]
  linarith

/-- For $r < 0$, `twoHarmonicBranch r` is strictly decreasing on $[0, \pi]$. -/
theorem twoHarmonicBranch_strictAntiOn {r : ℝ} (hr : r < 0) :
    StrictAntiOn (twoHarmonicBranch r) (Set.Icc 0 Real.pi) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hlt
  have hcos : Real.cos ψ₂ < Real.cos ψ₁ := Real.strictAntiOn_cos hψ₁ hψ₂ hlt
  have hc : r * Real.cos ψ₁ < r * Real.cos ψ₂ := mul_lt_mul_of_neg_left hcos hr
  have hx : branchArg (r * Real.cos ψ₁) < branchArg (r * Real.cos ψ₂) := branchArg_strictMono hc
  have hm₁ : branchArg (r * Real.cos ψ₁) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := branchArg_abs_lt_one (r * Real.cos ψ₁)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have hm₂ : branchArg (r * Real.cos ψ₂) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := branchArg_abs_lt_one (r * Real.cos ψ₂)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have harc := Real.strictMonoOn_arcsin hm₁ hm₂ hx
  rw [twoHarmonicBranch_apply, twoHarmonicBranch_apply, branchArg_mul_cos, branchArg_mul_cos]
  linarith

/-- Closed-form evaluation of `phaseDiffField` for the two-harmonic profile
`(threeHarmonicAmps r 0, threeHarmonicShifts g2 0)`. -/
theorem twoHarmonic_phaseDiffField_eq (r g2 α ψ : ℝ) :
    phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) α ψ =
      -Real.sin ψ * (Real.cos α + 2 * r * Real.cos ψ * Real.cos (2 * α + g2)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num
  rw [Real.sin_two_mul]
  ring

/-- Closed-form evaluation of `critD1Zero` for the two-harmonic profile. -/
theorem twoHarmonic_critD1Zero_eq (r g2 α : ℝ) :
    critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) α =
      -(Real.cos α + 2 * r * Real.cos (2 * α + g2)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD1Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num

/-- Closed-form evaluation of `critD1Pi` for the two-harmonic profile. -/
theorem twoHarmonic_critD1Pi_eq (r g2 α : ℝ) :
    critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) α =
      Real.cos α - 2 * r * Real.cos (2 * α + g2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD1Pi_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num
  ring

/-- Closed-form evaluation of `critD3Zero` for the two-harmonic profile. -/
theorem twoHarmonic_critD3Zero_eq (r g2 α : ℝ) :
    critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) α =
      (1 / 6 : ℝ) * (Real.cos α + 8 * r * Real.cos (2 * α + g2)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD3Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num

/-- Closed-form evaluation of `critD3Pi` for the two-harmonic profile. -/
theorem twoHarmonic_critD3Pi_eq (r g2 α : ℝ) :
    critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) α =
      (1 / 6 : ℝ) * (-Real.cos α + 8 * r * Real.cos (2 * α + g2)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD3Pi_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [threeHarmonicAmps_apply, threeHarmonicShifts_apply, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  norm_num

private lemma cos_twoHarmonicBranch (r ψ : ℝ) :
    Real.cos (twoHarmonicBranch r ψ) = branchArg (r * Real.cos ψ) := by
  have hx : branchArg (r * Real.cos ψ) ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := branchArg_abs_lt_one (r * Real.cos ψ)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have harg :
      twoHarmonicBranch r ψ = Real.pi / 2 - Real.arcsin (branchArg (r * Real.cos ψ)) := by
    rw [twoHarmonicBranch_apply, branchArg_mul_cos]
  rw [harg, Real.cos_pi_div_two_sub, Real.sin_arcsin hx.1 hx.2]

private lemma cos_two_mul_twoHarmonicBranch (r ψ : ℝ) :
    Real.cos (2 * twoHarmonicBranch r ψ) =
      -(2 : ℝ) / (1 + Real.sqrt (1 + 32 * (r * Real.cos ψ) ^ 2)) := by
  let c := r * Real.cos ψ
  let S := Real.sqrt (1 + 32 * c ^ 2)
  have hS_ge : 1 ≤ S := sqrt_rad_ge_one c
  have hden_ne : 1 + S ≠ 0 := by linarith
  have hS_sq : S ^ 2 = 1 + 32 * c ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.cos_two_mul, cos_twoHarmonicBranch]
  change 2 * ((4 * c) / (1 + S)) ^ 2 - 1 = -2 / (1 + S)
  field_simp [hden_ne]
  rw [show (1 + S) ^ 2 = 1 + 2 * S + S ^ 2 by ring, hS_sq]
  ring

/-- `twoHarmonicBranch r ψ` solves the reduced phase-difference equilibrium equation for all
$r, \psi \in \mathbb{R}$. -/
theorem phaseDiffField_twoHarmonicBranch_eq_zero (r ψ : ℝ) :
    phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
      (twoHarmonicBranch r ψ) ψ = 0 := by
  rw [twoHarmonic_phaseDiffField_eq, add_zero, cos_twoHarmonicBranch, Real.cos_two_mul,
    cos_twoHarmonicBranch]
  have h :
      branchArg (r * Real.cos ψ) +
          2 * (r * Real.cos ψ) * (2 * branchArg (r * Real.cos ψ) ^ 2 - 1) =
        4 * (r * Real.cos ψ) * branchArg (r * Real.cos ψ) ^ 2 +
          branchArg (r * Real.cos ψ) - 2 * (r * Real.cos ψ) := by ring
  rw [show 2 * r * Real.cos ψ * (2 * branchArg (r * Real.cos ψ) ^ 2 - 1) =
      2 * (r * Real.cos ψ) * (2 * branchArg (r * Real.cos ψ) ^ 2 - 1) by ring, h, branchArg_quad,
    mul_zero]

private lemma sin_twoHarmonicBranch_pos (r ψ : ℝ) :
    0 < Real.sin (twoHarmonicBranch r ψ) := by
  have hmem := twoHarmonicBranch_mem_Ioo r ψ
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hmem.1])
    (by linarith [Real.pi_pos, hmem.2])

/-- Derivative of the two-harmonic `phaseDiffField` with respect to the phase-lag parameter
$\alpha$. -/
theorem hasDerivAt_twoHarmonic_alpha (r g2 α ψ : ℝ) :
    HasDerivAt
      (fun a ↦ phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) a ψ)
      (Real.sin ψ * (Real.sin α + 4 * r * Real.cos ψ * Real.sin (2 * α + g2))) α := by
  have heq :
      (fun a ↦ phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) a ψ) =
        fun a ↦ -Real.sin ψ * (Real.cos a + 2 * r * Real.cos ψ * Real.cos (2 * a + g2)) :=
    funext fun a ↦ twoHarmonic_phaseDiffField_eq r g2 a ψ
  rw [heq]
  have h1 : HasDerivAt (fun a ↦ Real.cos a) (-Real.sin α) α := Real.hasDerivAt_cos α
  have h2 : HasDerivAt (fun a ↦ Real.cos (2 * a + g2)) (-2 * Real.sin (2 * α + g2)) α :=
    ((((hasDerivAt_id' α).const_mul 2).add_const g2).cos).congr_deriv (by ring)
  exact ((h1.add (h2.const_mul (2 * r * Real.cos ψ))).const_mul (-Real.sin ψ)).congr_deriv
    (by ring)

/-- Parameter nondegeneracy $\partial_\alpha \mathrm{phaseDiffField} > 0$ along
`twoHarmonicBranch r` for all $\psi \in (0, \pi)$ and all $r \in \mathbb{R}$. -/
theorem deriv_alpha_phaseDiffField_twoHarmonicBranch (r : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) :
    0 < deriv
      (fun α ↦ phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0) α ψ)
      (twoHarmonicBranch r ψ) := by
  rw [(hasDerivAt_twoHarmonic_alpha r 0 (twoHarmonicBranch r ψ) ψ).deriv, add_zero]
  have hsin_psi : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have hsin_al : 0 < Real.sin (twoHarmonicBranch r ψ) := sin_twoHarmonicBranch_pos r ψ
  let c := r * Real.cos ψ
  let S := Real.sqrt (1 + 32 * c ^ 2)
  have hS_pos : 0 < S := by positivity
  have hS_sq : S ^ 2 = 1 + 32 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hfactor :
      Real.sin (twoHarmonicBranch r ψ) +
          4 * r * Real.cos ψ * Real.sin (2 * twoHarmonicBranch r ψ) =
        Real.sin (twoHarmonicBranch r ψ) * (1 + 8 * c * branchArg c) := by
    rw [Real.sin_two_mul, cos_twoHarmonicBranch]
    dsimp only [c]
    ring
  have h1p8 : 1 + 8 * c * branchArg c = S := by
    dsimp only [branchArg]
    have hden_ne : 1 + S ≠ 0 := by positivity
    change 1 + 8 * c * ((4 * c) / (1 + S)) = S
    field_simp [hden_ne]
    rw [show S * (1 + S) = S + S ^ 2 by ring, hS_sq]
    ring
  rw [hfactor, h1p8]
  exact mul_pos hsin_psi (mul_pos hsin_al hS_pos)

/-- Phase-difference derivative along `twoHarmonicBranch r`:
$\partial_\psi \mathrm{phaseDiffField} = -4 r \sin^2\psi / (1 + \sqrt{1 + 32 r^2 \cos^2\psi})$. -/
theorem deriv_psi_phaseDiffField_twoHarmonicBranch (r ψ : ℝ) :
    deriv (phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (twoHarmonicBranch r ψ)) ψ =
      -(4 * r * Real.sin ψ ^ 2) / (1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2)) := by
  have heq :
      phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
          (twoHarmonicBranch r ψ) =
        fun y ↦
          -Real.cos (twoHarmonicBranch r ψ) * Real.sin y -
            r * Real.cos (2 * twoHarmonicBranch r ψ) * Real.sin (2 * y) := by
    ext y
    rw [twoHarmonic_phaseDiffField_eq, add_zero, Real.sin_two_mul]
    ring
  have hd :
      HasDerivAt
        (phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
          (twoHarmonicBranch r ψ))
        (-Real.cos (twoHarmonicBranch r ψ) * Real.cos ψ -
          2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * Real.cos (2 * ψ)) ψ := by
    rw [heq]
    have h1 := (Real.hasDerivAt_sin ψ).const_mul (-Real.cos (twoHarmonicBranch r ψ))
    have h2 : HasDerivAt (fun y ↦ Real.sin (2 * y)) (2 * Real.cos (2 * ψ)) ψ :=
      (((hasDerivAt_id' ψ).const_mul 2).sin).congr_deriv (by ring)
    exact (h1.sub (h2.const_mul (r * Real.cos (2 * twoHarmonicBranch r ψ)))).congr_deriv
      (by ring)
  rw [hd.deriv]
  have hcos_eq :
      Real.cos (twoHarmonicBranch r ψ) =
        -2 * r * Real.cos ψ * Real.cos (2 * twoHarmonicBranch r ψ) := by
    have halg :
        branchArg (r * Real.cos ψ) +
            2 * r * Real.cos ψ * Real.cos (2 * twoHarmonicBranch r ψ) = 0 := by
      rw [cos_two_mul_twoHarmonicBranch]
      dsimp only [branchArg]
      ring
    rw [cos_twoHarmonicBranch]; linarith
  rw [hcos_eq]
  have hsub :
      -(-2 * r * Real.cos ψ * Real.cos (2 * twoHarmonicBranch r ψ)) * Real.cos ψ -
          2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * Real.cos (2 * ψ) =
        2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * Real.sin ψ ^ 2 := by
    rw [Real.cos_two_mul ψ]
    have hsin2 : 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ψ]
    calc
      -(-2 * r * Real.cos ψ * Real.cos (2 * twoHarmonicBranch r ψ)) * Real.cos ψ -
          2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * (2 * Real.cos ψ ^ 2 - 1) =
        2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * (1 - Real.cos ψ ^ 2) := by ring
      _ = 2 * r * Real.cos (2 * twoHarmonicBranch r ψ) * Real.sin ψ ^ 2 := by rw [hsin2]
  rw [hsub, cos_two_mul_twoHarmonicBranch]
  rw [show 32 * r ^ 2 * Real.cos ψ ^ 2 = 32 * (r * Real.cos ψ) ^ 2 by ring]
  ring

/-- Exact criticality coefficient `critD3Zero` at the in-phase endpoint `twoHarmonicBranch r 0`. -/
theorem critD3Zero_twoHarmonicBranch_zero (r : ℝ) :
    critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0) (twoHarmonicBranch r 0) =
      -(2 * r) / (1 + Real.sqrt (1 + 32 * r ^ 2)) := by
  rw [twoHarmonic_critD3Zero_eq, add_zero, cos_twoHarmonicBranch, Real.cos_zero, mul_one]
  have h2 :
      Real.cos (2 * twoHarmonicBranch r 0) = -(2 : ℝ) / (1 + Real.sqrt (1 + 32 * r ^ 2)) := by
    simpa [Real.cos_zero, mul_one] using cos_two_mul_twoHarmonicBranch r 0
  rw [h2]
  change (1 / 6 : ℝ) * ((4 * r) / (1 + Real.sqrt (1 + 32 * r ^ 2)) +
      8 * r * (-2 / (1 + Real.sqrt (1 + 32 * r ^ 2)))) =
    -(2 * r) / (1 + Real.sqrt (1 + 32 * r ^ 2))
  ring

private lemma threeHarmonicShifts_zero_eq (m : ℕ) : threeHarmonicShifts 0 0 m = 0 := by
  simp only [threeHarmonicShifts_apply]
  split_ifs <;> rfl

/-- Exact criticality coefficient `critD3Pi` at the anti-phase endpoint
`twoHarmonicBranch r π`. -/
theorem critD3Pi_twoHarmonicBranch_pi (r : ℝ) :
    critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0) (twoHarmonicBranch r Real.pi) =
      -(2 * r) / (1 + Real.sqrt (1 + 32 * r ^ 2)) := by
  rw [show twoHarmonicBranch r Real.pi = Real.pi - twoHarmonicBranch r 0 by
      simpa using twoHarmonicBranch_pi_sub r 0,
    critD3Pi_pi_sub_of_gamma_zero (fun m _ ↦ threeHarmonicShifts_zero_eq m)
      (twoHarmonicBranch r 0),
    critD3Zero_twoHarmonicBranch_zero]

private lemma deriv_critD1Zero_twoHarmonicBranch_zero_pos (r : ℝ) :
    0 < deriv (critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0))
      (twoHarmonicBranch r 0) := by
  have hd :
      HasDerivAt (critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0))
        (Real.sin (twoHarmonicBranch r 0) + 4 * r * Real.sin (2 * twoHarmonicBranch r 0))
        (twoHarmonicBranch r 0) := by
    rw [show critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0) =
        fun α ↦ -(Real.cos α + 2 * r * Real.cos (2 * α)) from
      funext fun α ↦ by simpa using twoHarmonic_critD1Zero_eq r 0 α]
    have h1 := Real.hasDerivAt_cos (twoHarmonicBranch r 0)
    have h2 : HasDerivAt (fun α ↦ Real.cos (2 * α))
        (-2 * Real.sin (2 * twoHarmonicBranch r 0)) (twoHarmonicBranch r 0) :=
      (((hasDerivAt_id' _).const_mul 2).cos).congr_deriv (by ring)
    exact (h1.add (h2.const_mul (2 * r))).neg.congr_deriv (by ring)
  rw [hd.deriv]
  let S := Real.sqrt (1 + 32 * r ^ 2)
  have hS_pos : 0 < S := by positivity
  have hS_sq : S ^ 2 = 1 + 32 * r ^ 2 := Real.sq_sqrt (by positivity)
  have hfactor :
      Real.sin (twoHarmonicBranch r 0) + 4 * r * Real.sin (2 * twoHarmonicBranch r 0) =
        Real.sin (twoHarmonicBranch r 0) * (1 + 8 * r * branchArg r) := by
    rw [Real.sin_two_mul, cos_twoHarmonicBranch, Real.cos_zero, mul_one]
    ring
  have h1p8 : 1 + 8 * r * branchArg r = S := by
    change 1 + 8 * r * ((4 * r) / (1 + S)) = S
    have hden_ne : 1 + S ≠ 0 := by positivity
    field_simp [hden_ne]
    rw [show S * (1 + S) = S + S ^ 2 by ring, hS_sq]
    ring
  rw [hfactor, h1p8]
  exact mul_pos (sin_twoHarmonicBranch_pos r 0) hS_pos

/-- Parameter-reflection relation between `deriv (critD1Pi ...)` and `deriv (critD1Zero ...)`
under zero harmonic phase shifts $\gamma_m = 0$. -/
theorem deriv_critD1Pi_pi_sub_of_gamma_zero {n : ℕ} {a γ : ℕ → ℝ}
    (hγ : ∀ m ∈ Finset.Icc 1 n, γ m = 0) (α : ℝ) :
    deriv (critD1Pi n a γ) (Real.pi - α) = -deriv (critD1Zero n a γ) α := by
  rw [deriv_critD1Pi_eq, deriv_critD1Zero_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hγ m hm, add_zero, add_zero, mul_sub, Real.sin_sub, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi, zero_mul, zero_sub]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℝ) ^ m * (m : ℝ) ^ 2 * a m * -((-1 : ℝ) ^ m * Real.sin (m * α))
        = -(((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((m : ℝ) ^ 2 * a m * Real.sin (m * α))) := by ring
    _ = -((m : ℝ) ^ 2 * a m * Real.sin (m * α)) := by rw [hsq, one_mul]

/-- Complete Section 2.1 (`GoingStrong_FINAL.tex:287`) connecting-branch and shared-criticality
theorem under $\gamma_2 = 0$ and arbitrary $r \neq 0$: `twoHarmonicBranch r` is a $C^\infty$
strictly monotone nondegenerate curve of equilibria around $\alpha = \pi/2$ connecting $\psi = 0$ to
$\psi = \pi$, lifting to out-of-phase Eq. (2) trajectories and terminating at pitchfork bifurcations
of identical criticality (both supercritical for $r > 0$, both subcritical for $r < 0$). -/
theorem twoHarmonic_connecting_branch_gamma_zero {r : ℝ} (hr : r ≠ 0) :
    let a := threeHarmonicAmps r 0
    let γ := threeHarmonicShifts 0 0
    let α := twoHarmonicBranch r
    ContDiff ℝ (⊤ : ℕ∞) α ∧
      α (Real.pi / 2) = Real.pi / 2 ∧
      α Real.pi = Real.pi - α 0 ∧
      (∀ ψ : ℝ, α ψ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ∧
        phaseDiffField 2 a γ (α ψ) ψ = 0) ∧
      (∀ ψ ∈ Set.Ioo 0 Real.pi,
        0 < deriv (fun α' ↦ phaseDiffField 2 a γ α' ψ) (α ψ) ∧
        deriv (phaseDiffField 2 a γ (α ψ)) ψ ≠ 0) ∧
      (0 < r →
        StrictMonoOn α (Set.Icc 0 Real.pi) ∧
        (∀ ψ ∈ Set.Ioo 0 Real.pi, deriv (phaseDiffField 2 a γ (α ψ)) ψ < 0) ∧
        HasSupercriticalInPhase 2 a γ (α 0) ∧
        HasSupercriticalAntiPhase 2 a γ (α Real.pi)) ∧
      (r < 0 →
        StrictAntiOn α (Set.Icc 0 Real.pi) ∧
        (∀ ψ ∈ Set.Ioo 0 Real.pi, 0 < deriv (phaseDiffField 2 a γ (α ψ)) ψ) ∧
        HasSubcriticalInPhase 2 a γ (α 0) ∧
        HasSubcriticalAntiPhase 2 a γ (α Real.pi)) ∧
      (∀ ψ ∈ Set.Ioo 0 Real.pi, ∀ ω θ₀ : ℝ,
        ∃ θ₁ θ₂ : ℝ → ℝ,
          θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ ∧
          IsPhaseOscillatorSol 2 a γ ω (α ψ) θ₁ θ₂ ∧
          (∀ t : ℝ, θ₂ t - θ₁ t = ψ) ∧
          ∀ t : ℝ,
            ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
              inPhaseManifold ∧
            ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
              antiPhaseManifold) := by
  dsimp only
  have hmem0 : twoHarmonicBranch r 0 ∈ Set.Ioo 0 Real.pi := by
    have h := twoHarmonicBranch_mem_Ioo r 0
    exact ⟨by linarith [Real.pi_pos, h.1], by linarith [Real.pi_pos, h.2]⟩
  have hmemPi : twoHarmonicBranch r Real.pi ∈ Set.Ioo 0 Real.pi := by
    have h := twoHarmonicBranch_mem_Ioo r Real.pi
    exact ⟨by linarith [Real.pi_pos, h.1], by linarith [Real.pi_pos, h.2]⟩
  have h0_eq : critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
      (twoHarmonicBranch r 0) = 0 := by
    rw [twoHarmonic_critD1Zero_eq, add_zero, cos_twoHarmonicBranch, Real.cos_zero, mul_one]
    have h2 :
        Real.cos (2 * twoHarmonicBranch r 0) = -(2 : ℝ) / (1 + Real.sqrt (1 + 32 * r ^ 2)) := by
      simpa [Real.cos_zero, mul_one] using cos_two_mul_twoHarmonicBranch r 0
    rw [h2]
    change -((4 * r) / (1 + Real.sqrt (1 + 32 * r ^ 2)) +
      2 * r * (-2 / (1 + Real.sqrt (1 + 32 * r ^ 2)))) = 0
    ring
  have hPi_eq : critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
      (twoHarmonicBranch r Real.pi) = 0 := by
    rw [show twoHarmonicBranch r Real.pi = Real.pi - twoHarmonicBranch r 0 by
        simpa using twoHarmonicBranch_pi_sub r 0,
      critD1Pi_pi_sub_of_gamma_zero (fun m _ ↦ threeHarmonicShifts_zero_eq m)
        (twoHarmonicBranch r 0), h0_eq]
  have hd0_pos := deriv_critD1Zero_twoHarmonicBranch_zero_pos r
  have hdPi_neg :
      deriv (critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0))
        (twoHarmonicBranch r Real.pi) < 0 := by
    rw [show twoHarmonicBranch r Real.pi = Real.pi - twoHarmonicBranch r 0 by
        simpa using twoHarmonicBranch_pi_sub r 0,
      deriv_critD1Pi_pi_sub_of_gamma_zero (fun m _ ↦ threeHarmonicShifts_zero_eq m)]
    linarith
  have hden_pos : 0 < 1 + Real.sqrt (1 + 32 * r ^ 2) := by positivity
  refine ⟨twoHarmonicBranch_contDiff r, twoHarmonicBranch_midpoint r,
    by simpa using twoHarmonicBranch_pi_sub r 0,
    fun ψ ↦ ⟨twoHarmonicBranch_mem_Ioo r ψ, phaseDiffField_twoHarmonicBranch_eq_zero r ψ⟩,
    fun ψ hψ ↦ ⟨deriv_alpha_phaseDiffField_twoHarmonicBranch r hψ, ?_⟩,
    fun hr_pos ↦ ?_, fun hr_neg ↦ ?_, fun ψ hψ ω θ₀ ↦ ?_⟩
  · rw [deriv_psi_phaseDiffField_twoHarmonicBranch]
    have hsin : Real.sin ψ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).ne'
    have hden_ne : 1 + Real.sqrt (1 + 32 * r ^ 2 * Real.cos ψ ^ 2) ≠ 0 := by positivity
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hr)
      (pow_ne_zero 2 hsin))) hden_ne
  · have hc3 : critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (twoHarmonicBranch r 0) < 0 := by
      rw [critD3Zero_twoHarmonicBranch_zero]
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
    have hc3Pi : critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (twoHarmonicBranch r Real.pi) < 0 := by
      rw [critD3Pi_twoHarmonicBranch_pi]
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
    refine ⟨twoHarmonicBranch_strictMonoOn hr_pos, fun ψ hψ ↦ ?_,
      (hasSupercriticalInPhase_iff _ _ _ _).mpr ⟨hmem0, h0_eq, hd0_pos.ne', hc3⟩,
      (hasSupercriticalAntiPhase_iff _ _ _ _).mpr ⟨hmemPi, hPi_eq, hdPi_neg.ne, hc3Pi⟩⟩
    rw [deriv_psi_phaseDiffField_twoHarmonicBranch]
    have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
    exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hsin]) (by positivity)
  · have hc3 : 0 < critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (twoHarmonicBranch r 0) := by
      rw [critD3Zero_twoHarmonicBranch_zero]
      exact div_pos (by linarith) hden_pos
    have hc3Pi : 0 < critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts 0 0)
        (twoHarmonicBranch r Real.pi) := by
      rw [critD3Pi_twoHarmonicBranch_pi]
      exact div_pos (by linarith) hden_pos
    refine ⟨twoHarmonicBranch_strictAntiOn hr_neg, fun ψ hψ ↦ ?_,
      (hasSubcriticalInPhase_iff _ _ _ _).mpr ⟨hmem0, h0_eq, hd0_pos.ne', hc3⟩,
      (hasSubcriticalAntiPhase_iff _ _ _ _).mpr ⟨hmemPi, hPi_eq, hdPi_neg.ne, hc3Pi⟩⟩
    rw [deriv_psi_phaseDiffField_twoHarmonicBranch]
    have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
    exact div_pos (by nlinarith [sq_pos_of_pos hsin]) (by positivity)
  · obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, hout⟩ :=
      isPhaseOscillatorSol_of_phaseDiffField_eq_zero
        (phaseDiffField_twoHarmonicBranch_eq_zero r ψ) ω θ₀
    have hpsi_pos : 0 < |ψ| := abs_pos.mpr hψ.1.ne'
    have hpsi_lt : |ψ| < 2 * Real.pi := by rw [abs_of_pos hψ.1]; linarith [hψ.2, Real.pi_pos]
    have hu_pos : 0 < |ψ - Real.pi| := by
      rw [abs_pos, sub_ne_zero]; exact hψ.2.ne
    have hu_lt : |ψ - Real.pi| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hψ.1, hψ.2, Real.pi_pos]
    refine ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, fun t ↦ ⟨hout hpsi_pos hpsi_lt t, ?_⟩⟩
    exact notMem_antiPhaseManifold_of_sub_eq (by rw [hdiff t]; ring) hu_pos hu_lt

end TwoHarmonicBranch

end Papers.arxiv_2402_16471
