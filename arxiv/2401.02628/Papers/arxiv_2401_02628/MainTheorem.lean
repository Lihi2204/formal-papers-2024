module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.ClassicalEvaluation
public import Papers.arxiv_2401_02628.NashMoserConvergence
public import Papers.arxiv_2401_02628.ResponseCounterexample

/-!
# Main Quasi-Periodic Existence Theorem and Case-2 Refutations (`Theorem 2.2`)

This module formalizes the main existence theorem (`Theorem 2.2`) and its
classical quasi-periodic PDE correspondence for Bochao Chen, Yixian Gao, Zhaosheng Feng, and
Huiying Liu, *Quasi-periodic response solutions of nonlinear plate models with nonlocal energy
damping* (`arXiv:2401.02628v3`, Sections 1–2 and 4), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Classical-to-spectral PDE equivalence and scaling** (`classicalKirchhoffPde_zero_iff`,
   `fullBeamTorusOp_eq_zero_iff_classicalKirchhoffPde`,
   `beamNonlinearOp_eq_zero_iff_classicalKirchhoffPde`): under non-resonance
   ($\omega \cdot k \ne 0$ for $k \ne 0$), vanishing of `fullBeamTorusOp` or `beamNonlinearOp`
   is equivalent to pointwise solvability of `\eqref{kirchhoff1}` (`ClassicalKirchhoffPde`), and
   rescaling by $\varepsilon^p$ recovers the unrescaled Kirchhoff–Love plate PDE
   `\eqref{kirchhoff}`.
2. **Sharp fiberwise zero-spatial-mean `Theorem 2.2` on $\widetilde{H}^{\rho_0, s}_0$**
   (`IsSmoothZeroMeanQuasiPeriodic`, `isSmoothZeroMeanQuasiPeriodic_iff`):
   - `theorem_2_2_exp_nonresonant`: under `HasUnitFreqBound ω` and `IsExpNonresonant ω γ ρ₀ M`,
     existence of $\kappa \in (0, 1)$, a compatible smooth solution family
     $v(k) \in \widetilde{H}^{\rho_0/2, s+k}_0$ solving `beamNonlinearOp = 0` and
     `fullBeamTorusOp = 0`, a joint $C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$
     quasi-periodic solution $u_{\mathrm{cl}}(t, x) = u(\omega t, x)$ solving `\eqref{kirchhoff1}`,
     the unrescaled solution $u_{\mathrm{orig}}(t, x) = \varepsilon^p u_{\mathrm{cl}}(t, x)$ solving
     `\eqref{kirchhoff}`, torus-profile uniqueness, and full classical-to-spectral equivalence.
   - `theorem_2_2_main_result`: literal `Theorem 2.2` under `IsDiophantineFreq ω γ τ` on
     $\widetilde{H}^{\rho_0, s}_0$, plus `theorem_2_2_nash_moser_approximations` connecting to the
     inductive Galerkin sequence (`Lemma 4.1`).
3. **Planar instantiations and joint-hypothesis non-vacuity**:
   `theorem_2_2_diophantine_instantiation` at `diophantineFreqWitness`,
   `theorem_2_2_liouvillean_instantiation` at the non-Brjuno `liouvilleanFreqWitness`,
   `theorem_2_2_main_result_hypotheses_nonvacuous`, and
   `theorem_2_2_exp_nonresonant_hypotheses_nonvacuous`.
4. **Case-2 refutation for unrescaled `\eqref{kirchhoff}` on $H^{\rho_0, s}_0$**:
   `not_theorem_2_2_spacetime_zero_mean_unrescaled` complements
   `not_theorem_2_2_spacetime_zero_mean` and `not_theorem_2_2_spacetime_zero_mean_spectral`
   (`ResponseCounterexample`) by ruling out solutions to `\eqref{kirchhoff}` under
   `HasSpacetimeZeroMean` ($\int_{\mathbb{T}^{\nu+d}} g = 0$).

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 1, eq. `\eqref{kirchhoff}` (line 119): unrescaled plate PDE via
  `ClassicalKirchhoffPde lam mu α 0 ε` and `classicalKirchhoffPde_zero_iff`.
- Section 2, eq. `\eqref{kirchhoff1}` (lines 188–195), `\eqref{f:bound}` (line 250),
  `\eqref{non-resonance0}` (line 255), `\eqref{E:Func}` (lines 284–289), and `Theorem 2.2`
  (`\label{main-result}`, lines 295–298).
- Section 4, `Lemma 4.1` (`\label{le:iterative}`, lines 752–776) and Subsection 4.2 (lines
  982–995).
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ClassicalCorrespondence

/-- Characterization of `ClassicalKirchhoffPde lam mu α 0 ε u g` as the unrescaled
Kirchhoff–Love plate equation `\eqref{kirchhoff}` (`main.tex` line 119, `arXiv:2401.02628v3`). -/
theorem classicalKirchhoffPde_zero_iff {d : ℕ} (lam mu α ε : ℝ)
    (u g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ClassicalKirchhoffPde lam mu α 0 ε u g ↔
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u r x) τ) t +
          lam * classicalSpatialLap (classicalSpatialLap (u t)) x -
          mu * classicalSpatialLap (u t) x +
          (ε + α *
            (lam * (∫ y : TwoPiTorus d, (classicalSpatialLap (u t) (WithLp.toLp 2
                fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) ^ 2) +
              (∫ y : TwoPiTorus d, (deriv (fun r : ℝ ↦ u r (WithLp.toLp 2
                fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) t) ^ 2))) *
            deriv (fun r : ℝ ↦ u r x) t =
          ε ^ (2 : ℕ) * g t x := by
  rw [classicalKirchhoffPde_iff]
  simp only [mul_zero, Real.rpow_zero, one_mul, sub_zero, Real.rpow_two]

private lemma energyAngleFull_smul {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs_nu : (ν : ℝ) / 2 < s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (c : ℝ) (u : BeamSpace ν d ρ (s + 2)) :
    energyAngleFull hρ hs_nu lam ω (c • u) = (c ^ 2) • energyAngleFull hρ hs_nu lam ω u := by
  ext k
  simp only [energyAngleFull_def, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    coeff_spatialInnerAngleFull, map_smul, BeamSpace.coeff_smul]
  have hs1 :
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          ((c : ℂ) * (spatialLapSpace u).coeff (k - q.1, q.2)) *
            ((c : ℂ) * (spatialLapSpace u).coeff (q.1, -q.2))) =
        (c : ℂ) ^ 2 * ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          (spatialLapSpace u).coeff (k - q.1, q.2) * (spatialLapSpace u).coeff (q.1, -q.2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring
  have hs2 :
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          ((c : ℂ) *
              (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)).coeff (k - q.1, q.2)) *
            ((c : ℂ) *
              (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)).coeff (q.1, -q.2))) =
        (c : ℂ) ^ 2 * ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)).coeff (k - q.1, q.2) *
            (omegaDerivSpace ω (inclusionSpace le_rfl (by linarith) u)).coeff (q.1, -q.2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring
  rw [hs1, hs2]; push_cast; ring

private lemma mulAngleSpace_smul {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs_nu : (ν : ℝ) / 2 < s)
    (a c : ℝ) (b : BeamAngleSpace ν ρ s) (w : BeamSpace ν d ρ s) :
    mulAngleSpace hρ hs_nu (a • b) (c • w) = (a * c) • mulAngleSpace hρ hs_nu b w := by
  ext ⟨k, j⟩
  rw [BeamSpace.coeff_smul, coeff_mulAngleSpace, coeff_mulAngleSpace, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [BeamAngleSpace.coeff_smul, BeamSpace.coeff_smul]
  push_cast; ring

private lemma fullBeamTorusOp_smul_rescale {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs_nu : (ν : ℝ) / 2 < s) {lam mu α p p' ε : ℝ} (hε : 0 < ε)
    (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    fullBeamTorusOp hρ hs_nu lam mu α p' ε ω g ((ε ^ (p - p')) • u) =
      (ε ^ (p - p')) • fullBeamTorusOp hρ hs_nu lam mu α p ε ω g u := by
  set c : ℝ := ε ^ (p - p')
  rw [fullBeamTorusOp_def, fullBeamTorusOp_def]
  simp only [map_smul]
  rw [energyAngleFull_smul hρ hs_nu lam ω c (inclusionSpace le_rfl (by linarith) u),
    mulAngleSpace_smul hρ hs_nu (c ^ 2) c]
  have hc_nl : ε ^ (2 * p') * α * (c ^ 2 * c) = c * (ε ^ (2 * p) * α) := by
    have hc2 : c ^ 2 = ε ^ (2 * p - 2 * p') := by
      dsimp only [c]
      rw [← Real.rpow_natCast (ε ^ (p - p')) 2, ← Real.rpow_mul hε.le]
      congr 1; push_cast; ring
    have hp_eq : ε ^ (2 * p') * ε ^ (2 * p - 2 * p') = ε ^ (2 * p) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    calc ε ^ (2 * p') * α * (c ^ 2 * c)
        = c * ((ε ^ (2 * p') * c ^ 2) * α) := by ring
      _ = c * (ε ^ (2 * p) * α) := by rw [hc2, hp_eq]
  have hc_g : ε ^ (2 - p') = c * ε ^ (2 - p) := by
    dsimp only [c]; rw [← Real.rpow_add hε]; congr 1; ring
  have hc_nl_C :
      ((ε ^ (2 * p') * α : ℝ) : ℂ) * ((c ^ 2 * c : ℝ) : ℂ) =
        (c : ℂ) * ((ε ^ (2 * p) * α : ℝ) : ℂ) := by exact_mod_cast hc_nl
  ext q
  simp only [BeamSpace.coeff_sub, BeamSpace.coeff_add, BeamSpace.coeff_smul]
  rw [← mul_assoc ((ε ^ (2 * p') * α : ℝ) : ℂ), hc_nl_C, hc_g]
  push_cast; ring

private lemma inclusionSpace_fullBeamTorusOp {ν d : ℕ} {ρ ρ' s : ℝ} (hρ : 0 ≤ ρ)
    (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ) (hs_nu : (ν : ℝ) / 2 < s) (lam mu α p ε : ℝ)
    (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    inclusionSpace hρ_le (le_refl s) (fullBeamTorusOp hρ hs_nu lam mu α p ε ω g u) =
      fullBeamTorusOp hρ' hs_nu lam mu α p ε ω
        (inclusionSpace hρ_le (le_refl s) g)
        (inclusionSpace hρ_le (le_refl (s + 4)) u) := by
  ext ⟨k, j⟩
  rw [coeff_inclusionSpace, fullBeamTorusOp_def, fullBeamTorusOp_def]
  simp only [BeamSpace.coeff_sub, BeamSpace.coeff_add, BeamSpace.coeff_smul,
    coeff_omegaDerivSqSpace, coeff_spatialBiharmSpace, coeff_spatialLapSpace,
    coeff_omegaDerivSpace, coeff_inclusionSpace]
  congr 1; congr 1; congr 1
  rw [coeff_mulAngleSpace, coeff_mulAngleSpace]
  refine tsum_congr fun l ↦ ?_
  simp only [energyAngleFull_def, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    coeff_spatialInnerAngleFull, coeff_spatialLapSpace, coeff_omegaDerivSpace,
    coeff_inclusionSpace]

private lemma classicalKirchhoffPde_of_fullBeamTorusOp_eq_zero {ν d : ℕ} {ρ s lam mu α p ε : ℝ}
    (hρ : 0 ≤ ρ) (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4))
    (hfull : fullBeamTorusOp hρ hs_nu lam mu α p ε ω g u = 0) :
    ClassicalKirchhoffPde lam mu α p ε
      (fun t x ↦ quasiPeriodicEval ω u (t, x))
      (fun t x ↦ quasiPeriodicEval ω g (t, x)) := by
  rw [classicalKirchhoffPde_iff]
  intro t x
  let u₀ : BeamSpace ν d 0 (s + 4) := inclusionSpace hρ le_rfl u
  let g₀ : BeamSpace ν d 0 s := inclusionSpace hρ le_rfl g
  let u₁ : BeamSpace ν d 0 (s + 1) := inclusionSpace (s' := s + 1) le_rfl (by linarith) u₀
  let u₂ : BeamSpace ν d 0 (s + 2) := inclusionSpace (s' := s + 2) le_rfl (by linarith) u₀
  have hfull₀ : fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω g₀ u₀ = 0 := by
    rw [← inclusionSpace_fullBeamTorusOp hρ le_rfl hρ hs_nu lam mu α p ε ω g u, hfull, map_zero]
  have hu0_c (q : (Fin ν → ℤ) × (Fin d → ℤ)) : u₀.coeff q = u.coeff q :=
    coeff_inclusionSpace _ _ u q
  have hu1_c (q : (Fin ν → ℤ) × (Fin d → ℤ)) : u₁.coeff q = u.coeff q :=
    (coeff_inclusionSpace _ _ u₀ q).trans (hu0_c q)
  have hu2_c (q : (Fin ν → ℤ) × (Fin d → ℤ)) : u₂.coeff q = u.coeff q :=
    (coeff_inclusionSpace _ _ u₀ q).trans (hu0_c q)
  have hdt : deriv (fun r : ℝ ↦ quasiPeriodicEval ω u (r, x)) t =
      quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x) := by
    have h1 : (fun r : ℝ ↦ quasiPeriodicEval ω u (r, x)) =
        fun r ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₁) (r, x) := by
      ext r; simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, hu1_c]
    rw [h1]
    exact (hasDerivAt_quasiPeriodicEval_time hs ω u₁ t x).deriv
  have hdtt : deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ quasiPeriodicEval ω u (r, x)) τ) t =
      quasiPeriodicEval ω (omegaDerivSqSpace ω u₂) (t, x) := by
    have h2 : (fun r : ℝ ↦ quasiPeriodicEval ω u (r, x)) =
        fun r ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (r, x) := by
      ext r; simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, hu2_c]
    rw [h2]
    exact (hasDerivAt_quasiPeriodicEval_time_sq hs ω u₂ t x).deriv
  have hlap : classicalSpatialLap (fun z ↦ quasiPeriodicEval ω u (t, z)) x =
      quasiPeriodicEval ω (spatialLapSpace u₂) (t, x) := by
    have h2 : (fun y : EuclideanSpace ℝ (Fin d) ↦ quasiPeriodicEval ω u (t, y)) =
        fun y ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (t, y) := by
      ext y; simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, hu2_c]
    rw [h2]
    exact classicalSpatialLap_eq hs ω u₂ t x
  have hbih :
      classicalSpatialLap (classicalSpatialLap (fun z ↦ quasiPeriodicEval ω u (t, z))) x =
        quasiPeriodicEval ω (spatialBiharmSpace u₀) (t, x) := by
    have h0 : (fun y : EuclideanSpace ℝ (Fin d) ↦ quasiPeriodicEval ω u (t, y)) =
        fun y ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₀) (t, y) := by
      ext y; simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, hu0_c]
    rw [h0]
    exact classicalSpatialBiharm_eq hs ω u₀ t x
  have henergy :
      lam * (∫ y : TwoPiTorus d,
          (classicalSpatialLap (fun z ↦ quasiPeriodicEval ω u (t, z))
            (WithLp.toLp 2 (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) ^ 2) +
        (∫ y : TwoPiTorus d,
          (deriv (fun r : ℝ ↦ quasiPeriodicEval ω u
            (r, WithLp.toLp 2
              (fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ)))) t) ^ 2) =
        evalAngle (energyAngleFull le_rfl hs_nu lam ω u₂) (toTwoPiTorus (t • ω)) := by
    have hu2_pt : ∀ (τ : ℝ) (z : EuclideanSpace ℝ (Fin d)),
        quasiPeriodicEval ω u (τ, z) =
          quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u₂) (τ, z) :=
      fun τ z ↦ by simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, hu2_c]
    simp_rw [hu2_pt]
    exact integral_classical_energy_eq_energyAngleFull hs hs_nu lam ω u₂ t
  have hpt := congr_arg
    (fun w : BeamSpace ν d 0 s ↦ evalSpace w (toTwoPiTorus (t • ω), toTwoPiTorus x)) hfull₀
  rw [fullBeamTorusOp_def] at hpt
  rw [evalSpace_sub (Or.inl ⟨le_rfl, hs⟩), evalSpace_add (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_add (Or.inl ⟨le_rfl, hs⟩), evalSpace_sub (Or.inl ⟨le_rfl, hs⟩),
    evalSpace_add (Or.inl ⟨le_rfl, hs⟩), evalSpace_smul, evalSpace_smul, evalSpace_smul,
    evalSpace_smul, evalSpace_smul, evalSpace_mulAngleSpace hs_nu hs] at hpt
  have hg_eq : evalSpace g₀ (toTwoPiTorus (t • ω), toTwoPiTorus x) =
      quasiPeriodicEval ω g (t, x) := rfl
  have heval0 : evalSpace (0 : BeamSpace ν d 0 s) (toTwoPiTorus (t • ω), toTwoPiTorus x) = 0 := by
    simp [evalSpace_def]
  rw [hg_eq, heval0] at hpt
  change quasiPeriodicEval ω (omegaDerivSqSpace ω u₂) (t, x) +
      lam * quasiPeriodicEval ω (spatialBiharmSpace u₀) (t, x) -
      mu * quasiPeriodicEval ω (spatialLapSpace u₂) (t, x) +
      ε * quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x) +
      (ε ^ (2 * p) * α) *
        (evalAngle (energyAngleFull le_rfl hs_nu lam ω u₂) (toTwoPiTorus (t • ω)) *
          quasiPeriodicEval ω (omegaDerivSpace ω u₁) (t, x)) -
      ε ^ (2 - p) * quasiPeriodicEval ω g (t, x) = 0 at hpt
  rw [hdtt, hbih, hlap, henergy, hdt]
  linarith

/-- **Full-Torus Classical-to-Spectral Equivalence** (`\eqref{E:Func} ↔ \eqref{kirchhoff1}`,
`main.tex` lines 188–298, `arXiv:2401.02628v3`): when $\omega$ is non-resonant
($\omega \cdot k \ne 0$ for all $k \ne 0$) and $s > (\nu + d) / 2$, a torus profile
$u \in H^{\rho, s+4}$ solves `fullBeamTorusOp = 0` if and only if
$u_{\mathrm{cl}}(t, x) = u(\omega t, x)$ solves the classical rescaled Kirchhoff–Love plate
equation `\eqref{kirchhoff1}` pointwise on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem fullBeamTorusOp_eq_zero_iff_classicalKirchhoffPde {ν d : ℕ} {ρ s lam mu α p ε : ℝ}
    (hρ : 0 ≤ ρ) (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4)) :
    fullBeamTorusOp hρ hs_nu lam mu α p ε ω g u = 0 ↔
      ClassicalKirchhoffPde lam mu α p ε
        (fun t x ↦ quasiPeriodicEval ω u (t, x))
        (fun t x ↦ quasiPeriodicEval ω g (t, x)) := by
  refine ⟨classicalKirchhoffPde_of_fullBeamTorusOp_eq_zero hρ hs hs_nu ω g u, fun hpde ↦ ?_⟩
  let g₀ : BeamSpace ν d 0 s := inclusionSpace hρ le_rfl g
  let u₀ : BeamSpace ν d 0 (s + 4) := inclusionSpace hρ le_rfl u
  have hfull₀ : fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω g₀ u₀ = 0 := by
    refine fullBeamTorusOp_eq_zero_of_classical_pde hs hs_nu hnr g₀ u₀ ?_
    rw [← classicalKirchhoffPde_iff]
    exact hpde
  ext q
  have hq := congrArg (fun z : BeamSpace ν d 0 s ↦ z.coeff q) hfull₀
  rw [← inclusionSpace_fullBeamTorusOp hρ le_rfl hρ hs_nu lam mu α p ε ω g u,
    coeff_inclusionSpace, BeamSpace.coeff_zero] at hq
  exact hq

/-- **Zero-Spatial-Mean Classical-to-Spectral Equivalence** on $\widetilde{H}^{\rho, s+4}_0$:
for non-resonant $\omega$ and $g \in \widetilde{H}^{\rho, s}_0$, $v \in \widetilde{H}^{\rho, s+4}_0$
solves `beamNonlinearOp = 0` if and only if $v(\omega t, x)$ solves `\eqref{kirchhoff1}`. -/
theorem beamNonlinearOp_eq_zero_iff_classicalKirchhoffPde {ν d : ℕ} {ρ s lam mu α p ε : ℝ}
    (hρ : 0 ≤ ρ) (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    {ω : EuclideanSpace ℝ (Fin ν)} (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (g : BeamZeroMeanSpace ν d ρ s) (v : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlinearOp hρ hs_nu lam mu α p ε ω g v = 0 ↔
      ClassicalKirchhoffPde lam mu α p ε
        (fun t x ↦ quasiPeriodicEval ω v.toBeamSpace (t, x))
        (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) := by
  rw [← fullBeamTorusOp_toBeamSpace_eq_zero_iff hρ hs_nu lam mu α p ε ω g v]
  exact fullBeamTorusOp_eq_zero_iff_classicalKirchhoffPde hρ hs hs_nu hnr g.toBeamSpace
    v.toBeamSpace

end ClassicalCorrespondence

section MainTheorem

private lemma classicalKirchhoffPde_unrescaled_of_fullBeamTorusOp_eq_zero
    {ν d : ℕ} {ρ s lam mu α p ε : ℝ} (hρ : 0 ≤ ρ) (hs : ((ν + d : ℝ) / 2) < s)
    (hs_nu : (ν : ℝ) / 2 < s) (hε : 0 < ε) (ω : EuclideanSpace ℝ (Fin ν))
    (g : BeamSpace ν d ρ s) (u : BeamSpace ν d ρ (s + 4))
    (hfull : fullBeamTorusOp hρ hs_nu lam mu α p ε ω g u = 0) :
    ClassicalKirchhoffPde lam mu α 0 ε
      (fun τ y ↦ ε ^ p * quasiPeriodicEval ω u (τ, y))
      (fun t x ↦ quasiPeriodicEval ω g (t, x)) := by
  have hfull₀ : fullBeamTorusOp hρ hs_nu lam mu α 0 ε ω g ((ε ^ p) • u) = 0 := by
    have hsc := fullBeamTorusOp_smul_rescale hρ hs_nu
      (lam := lam) (mu := mu) (α := α) (p := p) (p' := 0) hε ω g u
    rw [sub_zero] at hsc
    rw [hsc, hfull, smul_zero]
  have hpde := classicalKirchhoffPde_of_fullBeamTorusOp_eq_zero hρ hs hs_nu ω g ((ε ^ p) • u)
    hfull₀
  have heq : (fun τ y ↦ quasiPeriodicEval ω ((ε ^ p) • u) (τ, y)) =
      fun τ y ↦ ε ^ p * quasiPeriodicEval ω u (τ, y) := by
    ext τ y
    rw [quasiPeriodicEval_def, evalSpace_smul, quasiPeriodicEval_def]
  rwa [heq] at hpde

/-- Joint $C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$ regularity,
$2\pi\mathbb{Z}^d$-spatial periodicity, and zero spatial mean on $\mathbb{T}^d$. -/
def IsSmoothZeroMeanQuasiPeriodic {d : ℕ}
    (u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_cl tx.1 tx.2) ∧
  (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ),
    u_cl t (x + twoPiLatticeVec j) = u_cl t x) ∧
  (∀ t : ℝ, (∫ x : TwoPiTorus d,
    u_cl t (WithLp.toLp 2
      (fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ)))) = 0)

@[simp, grind =]
lemma isSmoothZeroMeanQuasiPeriodic_iff {d : ℕ}
    (u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothZeroMeanQuasiPeriodic u_cl ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_cl tx.1 tx.2) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ),
        u_cl t (x + twoPiLatticeVec j) = u_cl t x) ∧
      (∀ t : ℝ, (∫ x : TwoPiTorus d,
        u_cl t (WithLp.toLp 2
          (fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ)))) = 0) := by rfl

/-- **Main Response-Solution Theorem Under Exponential Non-Resonance** (`arXiv:2401.02628v3`,
Section 2 & Section 4):
Let $\rho_0 > 0$, $s \ge s_0 = \lfloor (\nu + d) / 2 \rfloor + 1$, $\lambda > 0$, $\mu \ge 0$,
$\alpha > 0$, $p \in (1/2, 1)$, and $\gamma > 1$. Assume $g \in \widetilde{H}^{\rho_0, s}_0$
and $\omega \in \mathbb{R}^\nu$ satisfies $|\omega|^2 \le 1$ (`\eqref{f:bound}`) together with
the exponential small-divisor non-resonance condition `IsExpNonresonant ω γ ρ₀ M`. Then there
exists $\kappa \in (0, 1)$ such that for every $\delta > 0$ with
$\delta^{\min\{2p-1, 1-p\}} \gamma \le \kappa$ and every $\varepsilon \in \Lambda_\delta =
[\delta/2, \delta]$:
1. There exists a compatible $C^\infty$ torus family $v(k) \in \widetilde{H}^{\rho_0/2, s+k}_0$
   ($k \in \mathbb{N}$) solving `beamNonlinearOp = 0` and `fullBeamTorusOp = 0` in
   $\widetilde{H}^{\rho_0/2, s}_0$.
2. The quasi-periodic evaluation $u_{\mathrm{cl}}(t, x) = v_0(\omega t, x)$ is jointly
   $C^\infty(\mathbb{R} \times \mathbb{R}^d; \mathbb{R})$, spatially $2\pi\mathbb{Z}^d$-periodic,
   has zero spatial mean, satisfies the rescaled PDE `\eqref{kirchhoff1}` pointwise, and its
   unrescaling $u_{\mathrm{orig}}(t, x) = \varepsilon^p u_{\mathrm{cl}}(t, x)$ satisfies the
   original nonlocal plate equation `\eqref{kirchhoff}` pointwise.
3. The torus embedding $v_0$ is uniquely determined by $u_{\mathrm{cl}}$, and for every
   $w \in \widetilde{H}^{\rho_0/2, s+4}_0$, `ClassicalKirchhoffPde` for `\eqref{kirchhoff1}` holds
   if and only if `beamNonlinearOp = 0`. -/
theorem theorem_2_2_exp_nonresonant {ν d : ℕ} {ρ₀ s lam mu α p γ M : ℝ}
    (hρ₀ : 0 < ρ₀) (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hα : 0 < α) (hp1 : 1 / 2 < p) (hp2 : p < 1) (hγ : 1 < γ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (hnr : IsExpNonresonant ω γ ρ₀ M) (g : BeamZeroMeanSpace ν d ρ₀ s) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
        ∃ v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)),
          (∀ k : ℕ, ∀ q : (Fin ν → ℤ) × (Fin d → ℤ), (v k).coeff q = (v 0).coeff q) ∧
          beamNonlinearOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
            lam mu α p ε ω (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g)
            (v 4) = 0 ∧
          fullBeamTorusOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
            lam mu α p ε ω
            (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace)
            (v 4).toBeamSpace = 0 ∧
          let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
            fun t x ↦ quasiPeriodicEval ω (v 0).toBeamSpace (t, x)
          IsSmoothZeroMeanQuasiPeriodic u_cl ∧
          ClassicalKirchhoffPde lam mu α p ε u_cl
            (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ∧
          ClassicalKirchhoffPde lam mu α 0 ε (fun τ y ↦ ε ^ p * u_cl τ y)
            (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ∧
          (∀ w : BeamZeroMeanSpace ν d 0 s,
            (∀ t x, quasiPeriodicEval ω w.toBeamSpace (t, x) = u_cl t x) →
              ∀ q : (Fin ν → ℤ) × (Fin d → ℤ), w.coeff q = (v 0).coeff q) ∧
          (∀ w : BeamZeroMeanSpace ν d (ρ₀ / 2) (s + 4),
            ClassicalKirchhoffPde lam mu α p ε
              (fun t x ↦ quasiPeriodicEval ω w.toBeamSpace (t, x))
              (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ↔
            beamNonlinearOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
              lam mu α p ε ω (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g)
              w = 0) := by
  have hs_full : ((ν + d : ℝ) / 2) < s := (half_add_lt_beamCriticalOrder ν d).trans_le hs
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  let N₀ : ℝ := initBaseCutoff ν d ρ₀ s lam mu α
  let τ : ℝ := (ν : ℝ)
  let C_small : ℝ := nashMoserSmallConst ν d lam mu α τ N₀ g
  have hC_ge : 1 ≤ C_small := one_le_nashMoserSmallConst ν d lam mu α τ N₀ g
  have hC_pos : 0 < C_small := zero_lt_one.trans_le hC_ge
  let κ : ℝ := 1 / (2 * C_small)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt : κ < 1 := by
    dsimp only [κ]
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨κ, hκ_pos, hκ_lt, fun δ ε hδ hsmall hε ↦ ?_⟩
  have hγ_ge : 1 ≤ γ := hγ.le
  have hδm_pos : 0 < δ ^ min (2 * p - 1) (1 - p) := Real.rpow_pos_of_pos hδ _
  have hδm_le : δ ^ min (2 * p - 1) (1 - p) ≤ κ := by nlinarith
  have hexp_pos : 0 < min (2 * p - 1) (1 - p) := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < δ ^ min (2 * p - 1) (1 - p) := Real.one_lt_rpow hgt hexp_pos
    linarith
  have hsmall_nm : δ ^ min (2 * p - 1) (1 - p) * C_small ≤ 1 := by
    calc δ ^ min (2 * p - 1) (1 - p) * C_small
        ≤ (1 / (2 * C_small)) * C_small := mul_le_mul_of_nonneg_right hδm_le hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
      _ ≤ 1 := by norm_num
  obtain ⟨v, hv_compat, hv_eq⟩ := exists_smooth_zeroMean_beam_sol_of_small
    hρ₀ hs_nu hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω g (le_refl N₀) hsmall_nm
  have hfull_eq : fullBeamTorusOp (half_pos hρ₀).le hs_nu lam mu α p ε ω
      (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace) (v 4).toBeamSpace = 0 :=
    (fullBeamTorusOp_toBeamSpace_eq_zero_iff (half_pos hρ₀).le hs_nu lam mu α p ε ω _ (v 4)).mpr
      hv_eq
  let uFam : ∀ m : ℕ, BeamSpace ν d 0 (s + (m : ℝ)) :=
    fun m ↦ inclusionSpace (half_pos hρ₀).le le_rfl (v m).toBeamSpace
  have huFam_compat : ∀ (m : ℕ) (q : (Fin ν → ℤ) × (Fin d → ℤ)),
      (uFam m).coeff q = (uFam 0).coeff q := fun m q ↦ hv_compat m q
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦
        quasiPeriodicEval ω (v 0).toBeamSpace (tx.1, tx.2)) := by
    have heq : (fun tx : ℝ × EuclideanSpace ℝ (Fin d) ↦
        quasiPeriodicEval ω (v 0).toBeamSpace (tx.1, tx.2)) = quasiPeriodicEval ω (uFam 0) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact contDiff_quasiPeriodicEval_top hs_full ω uFam huFam_compat
  have hper : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ),
      quasiPeriodicEval ω (v 0).toBeamSpace (t, x + twoPiLatticeVec j) =
        quasiPeriodicEval ω (v 0).toBeamSpace (t, x) := fun t x j ↦
    quasiPeriodicEval_periodic_space ω (v 0).toBeamSpace t x j
  have hzero_mean : ∀ t : ℝ, (∫ x : TwoPiTorus d,
      quasiPeriodicEval ω (v 0).toBeamSpace
        (t, WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (x i) : ℝ)))) = 0 := by
    intro t
    have htor : ∀ y : TwoPiTorus d,
        quasiPeriodicEval ω (v 0).toBeamSpace
          (t, WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y i) : ℝ))) =
          evalSpace (v 0).toBeamSpace (toTwoPiTorus (t • ω), y) := fun y ↦ by
      dsimp only [quasiPeriodicEval_def]
      congr 2; ext i; simp only [toTwoPiTorus_apply]; exact AddCircle.coe_equivIco
    simp_rw [htor]
    exact integral_evalSpace_zeroMean (v 0)
      (Or.inl ⟨(half_pos hρ₀).le, by simpa using hs_full⟩) (toTwoPiTorus (t • ω))
  have hsmooth_qp :
      IsSmoothZeroMeanQuasiPeriodic (fun t x ↦ quasiPeriodicEval ω (v 0).toBeamSpace (t, x)) :=
    ⟨hsmooth, hper, hzero_mean⟩
  have hv4_pt : ∀ t x, quasiPeriodicEval ω (v 4).toBeamSpace (t, x) =
      quasiPeriodicEval ω (v 0).toBeamSpace (t, x) := fun t x ↦ by
    simp only [quasiPeriodicEval_def, evalSpace_def]
    congr 2; ext q
    rw [BeamZeroMeanSpace.coeff_toBeamSpace, BeamZeroMeanSpace.coeff_toBeamSpace, hv_compat 4 q]
  have hg_pt : ∀ t x, quasiPeriodicEval ω
      (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g).toBeamSpace (t, x) =
      quasiPeriodicEval ω g.toBeamSpace (t, x) := fun _ _ ↦ rfl
  have hg_sp_pt : ∀ t x, quasiPeriodicEval ω
      (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace) (t, x) =
      quasiPeriodicEval ω g.toBeamSpace (t, x) := fun _ _ ↦ by
    simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace]
  have hpde1 : ClassicalKirchhoffPde lam mu α p ε
      (fun t x ↦ quasiPeriodicEval ω (v 0).toBeamSpace (t, x))
      (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) := by
    have h0 := (beamNonlinearOp_eq_zero_iff_classicalKirchhoffPde (half_pos hρ₀).le hs_full hs_nu
      (fun _ hk ↦ hnr.freqPairing_ne_zero hk)
      (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g) (v 4)).mp hv_eq
    simp_rw [hv4_pt, hg_pt] at h0
    exact h0
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hpde0 : ClassicalKirchhoffPde lam mu α 0 ε
      (fun τ y ↦ ε ^ p * quasiPeriodicEval ω (v 0).toBeamSpace (τ, y))
      (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) := by
    have h0 := classicalKirchhoffPde_unrescaled_of_fullBeamTorusOp_eq_zero (half_pos hρ₀).le
      hs_full hs_nu hε_pos ω
      (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace)
      (v 4).toBeamSpace hfull_eq
    simp_rw [hv4_pt, hg_sp_pt] at h0
    exact h0
  have hunique : ∀ w : BeamZeroMeanSpace ν d 0 s,
      (∀ t x, quasiPeriodicEval ω w.toBeamSpace (t, x) =
        quasiPeriodicEval ω (v 0).toBeamSpace (t, x)) →
        ∀ q : (Fin ν → ℤ) × (Fin d → ℤ), w.coeff q = (v 0).coeff q := by
    intro w hw_eq q
    let u0 : BeamSpace ν d 0 s :=
      inclusionSpace (half_pos hρ₀).le (by simp : s ≤ s + ((0 : ℕ) : ℝ)) (v 0).toBeamSpace
    have hzero_R : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        quasiPeriodicEval ω (w.toBeamSpace - u0) (t, x) = 0 := fun t x ↦ by
      rw [quasiPeriodicEval_def, evalSpace_sub (Or.inl ⟨le_rfl, hs_full⟩)]
      have hu0_ev : evalSpace u0 (toTwoPiTorus (t • ω), toTwoPiTorus x) =
          quasiPeriodicEval ω (v 0).toBeamSpace (t, x) := by
        simp only [u0, quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace]
      rw [hu0_ev]
      exact sub_eq_zero.mpr (hw_eq t x)
    have hR0 := eq_zero_of_quasiPeriodicEval_eq_zero hs_full
      (fun _ hk ↦ hnr.freqPairing_ne_zero hk) (w.toBeamSpace - u0) hzero_R
    have hq := congrArg (fun z : BeamSpace ν d 0 s ↦ z.coeff q) hR0
    rw [BeamSpace.coeff_sub, BeamSpace.coeff_zero, sub_eq_zero] at hq
    dsimp only [u0] at hq
    rw [coeff_inclusionSpace, BeamZeroMeanSpace.coeff_toBeamSpace,
      BeamZeroMeanSpace.coeff_toBeamSpace] at hq
    exact hq
  have hequiv : ∀ w : BeamZeroMeanSpace ν d (ρ₀ / 2) (s + 4),
      ClassicalKirchhoffPde lam mu α p ε
        (fun t x ↦ quasiPeriodicEval ω w.toBeamSpace (t, x))
        (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ↔
      beamNonlinearOp (half_pos hρ₀).le hs_nu lam mu α p ε ω
        (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g) w = 0 := fun w ↦ by
    simp_rw [← hg_pt]
    exact (beamNonlinearOp_eq_zero_iff_classicalKirchhoffPde (half_pos hρ₀).le hs_full hs_nu
      (fun _ hk ↦ hnr.freqPairing_ne_zero hk)
      (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g) w).symm
  exact ⟨v, hv_compat, hv_eq, hfull_eq, hsmooth_qp, hpde1, hpde0, hunique, hequiv⟩

/-- **`Theorem 2.2`** (`\label{main-result}`, `main.tex` lines 295–298, `arXiv:2401.02628v3`)
on $\widetilde{H}^{\rho_0, s}_0$ (`BeamZeroMeanSpace`):
Let $\rho_0 > 0$, $s \ge s_0 = \lfloor (\nu + d) / 2 \rfloor + 1$, $\lambda > 0$, $\mu \ge 0$,
$\alpha > 0$, and $p \in (1/2, 1)$. Assume $g \in \widetilde{H}^{\rho_0, s}_0$ (note that under
spacetime zero average `HasSpacetimeZeroMean` alone the literal theorem is refuted by
`not_theorem_2_2_spacetime_zero_mean`, `not_theorem_2_2_spacetime_zero_mean_spectral`, and
`not_theorem_2_2_spacetime_zero_mean_unrescaled`) and $\omega \in \mathbb{R}^\nu$ satisfies
$|\omega|^2 \le 1$ (`\eqref{f:bound}`) and the Diophantine condition `\eqref{non-resonance0}`
(`IsDiophantineFreq ω γ τ`). Then there exists $\kappa \in (0, 1)$ such that for all
$\delta > 0$ with $\delta^{\min\{2p-1, 1-p\}} \gamma \le \kappa$ and $\varepsilon \in
\Lambda_\delta = [\delta/2, \delta]$, equation `\eqref{E:Func}` (equivalently `\eqref{kirchhoff1}`
and unrescaled `\eqref{kirchhoff}`) admits a unique $C^\infty$ quasi-periodic zero-spatial-mean
response solution $u(\varepsilon, \omega) \in \widetilde{H}^{\rho_0/2, s}_0$. -/
theorem theorem_2_2_main_result {ν d : ℕ} {ρ₀ s lam mu α p γ τ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (g : BeamZeroMeanSpace ν d ρ₀ s) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
        ∃ v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ)),
          (∀ k : ℕ, ∀ q : (Fin ν → ℤ) × (Fin d → ℤ), (v k).coeff q = (v 0).coeff q) ∧
          beamNonlinearOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
            lam mu α p ε ω (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g)
            (v 4) = 0 ∧
          fullBeamTorusOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
            lam mu α p ε ω
            (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace)
            (v 4).toBeamSpace = 0 ∧
          let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
            fun t x ↦ quasiPeriodicEval ω (v 0).toBeamSpace (t, x)
          IsSmoothZeroMeanQuasiPeriodic u_cl ∧
          ClassicalKirchhoffPde lam mu α p ε u_cl
            (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ∧
          ClassicalKirchhoffPde lam mu α 0 ε (fun τ y ↦ ε ^ p * u_cl τ y)
            (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ∧
          (∀ w : BeamZeroMeanSpace ν d 0 s,
            (∀ t x, quasiPeriodicEval ω w.toBeamSpace (t, x) = u_cl t x) →
              ∀ q : (Fin ν → ℤ) × (Fin d → ℤ), w.coeff q = (v 0).coeff q) ∧
          (∀ w : BeamZeroMeanSpace ν d (ρ₀ / 2) (s + 4),
            ClassicalKirchhoffPde lam mu α p ε
              (fun t x ↦ quasiPeriodicEval ω w.toBeamSpace (t, x))
              (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ↔
            beamNonlinearOp (half_pos hρ₀).le ((half_nu_lt_beamCriticalOrder ν d).trans_le hs)
              lam mu α p ε ω (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g)
              w = 0) := by
  obtain ⟨γ', hγ', hnr⟩ := hdio.exists_isExpNonresonant hρ₀ (by norm_num : (0 : ℝ) < 3)
  obtain ⟨κ', hκ'_pos, _, hmain⟩ :=
    theorem_2_2_exp_nonresonant hρ₀ hs hlam hmu hα hp1 hp2 hγ' hω hnr g
  have hγ_pos : 0 < γ := zero_lt_one.trans hdio.1
  have hγ'_pos : 0 < γ' := zero_lt_one.trans hγ'
  let κ : ℝ := min (1 / 2) (κ' * (γ / γ'))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_lt : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨κ, hκ_pos, hκ_lt, fun δ ε hδ hsmall hε ↦ ?_⟩
  have hsmall' : δ ^ min (2 * p - 1) (1 - p) * γ' ≤ κ' := by
    calc δ ^ min (2 * p - 1) (1 - p) * γ'
        = (δ ^ min (2 * p - 1) (1 - p) * γ) * (γ' / γ) := by
          field_simp [hγ_pos.ne']
      _ ≤ (κ' * (γ / γ')) * (γ' / γ) :=
          mul_le_mul_of_nonneg_right (hsmall.trans (min_le_right _ _)) (by positivity)
      _ = κ' := by field_simp [hγ_pos.ne', hγ'_pos.ne']
  exact hmain δ ε hδ hsmall' hε

/-- **Nash–Moser Galerkin Approximation Sequence for `Theorem 2.2`** (`Lemma 4.1`, `main.tex` lines
752–776, `arXiv:2401.02628v3`):
Under the Diophantine hypotheses of `theorem_2_2_main_result`, there exists $\kappa \in (0, 1)$
such that whenever $\delta^{\min\{2p-1, 1-p\}} \gamma \le \kappa$ and $\varepsilon \in
\Lambda_\delta$, the Baldi–Berti Nash–Moser approximations $v_n \in H_{N_n}(\rho_n, s)$ solve
$(\mathcal{P}_n)$ and satisfy `\eqref{prior}` ($\|v_n\|_{\rho_{n+1}, s+\tau+6} \le 1$),
`\eqref{initial}`, and `\eqref{iteration}` for all $n, l \in \mathbb{N}$. -/
theorem theorem_2_2_nash_moser_approximations {ν d : ℕ} {ρ₀ s lam mu α p γ τ : ℝ}
    (hρ₀ : 0 < ρ₀) (hs : (beamCriticalOrder ν d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hα : 0 < α) (hp1 : 1 / 2 < p) (hp2 : p < 1) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (hdio : IsDiophantineFreq ω γ τ)
    (g : BeamZeroMeanSpace ν d ρ₀ s) :
    let N₀ := initBaseCutoff ν d ρ₀ s lam mu α
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
        ∃ vSeq : ∀ n : ℕ, galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n),
          (∀ n : ℕ,
            galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le
              ((half_nu_lt_beamCriticalOrder ν d).trans_le hs) lam mu α p ε ω
              (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) g)
              (galerkinScale N₀ n) (vSeq n) = 0) ∧
          (∀ n : ℕ,
            ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4)
              (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
          (∀ n : ℕ,
            ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ (n + 1)) (s' := s + τ + 6)
              (vSeq n).1 (mem_galerkinSubspace_iff.mp (vSeq n).2)‖ ≤ 1) ∧
          ‖vSeq 0‖ ≤ δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α g * N₀ ^ 12 ∧
          (∀ l : ℕ,
            ‖(vSeq (l + 1)).1 -
              inclusionZeroMean (analyticStripSeq_succ_le hρ₀ l) (le_refl s) (vSeq l).1‖ ≤
              stepBallRadius lam mu α p δ N₀ g l) := by
  intro N₀
  have hs_nu : (ν : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder ν d).trans_le hs
  let C_small : ℝ := nashMoserSmallConst ν d lam mu α τ N₀ g
  have hC_ge : 1 ≤ C_small := one_le_nashMoserSmallConst ν d lam mu α τ N₀ g
  have hC_pos : 0 < C_small := zero_lt_one.trans_le hC_ge
  let κ : ℝ := 1 / (2 * C_small)
  have hκ_pos : 0 < κ := by positivity
  have hκ_lt : κ < 1 := by dsimp only [κ]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨κ, hκ_pos, hκ_lt, fun δ ε hδ hsmall hε ↦ ?_⟩
  have hγ_ge : 1 ≤ γ := hdio.1.le
  have hδm_pos : 0 < δ ^ min (2 * p - 1) (1 - p) := Real.rpow_pos_of_pos hδ _
  have hδm_le : δ ^ min (2 * p - 1) (1 - p) ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < δ ^ min (2 * p - 1) (1 - p) :=
      Real.one_lt_rpow hgt (lt_min (by linarith) (by linarith))
    linarith
  have hsmall_nm : δ ^ min (2 * p - 1) (1 - p) * C_small ≤ 1 := by
    calc δ ^ min (2 * p - 1) (1 - p) * C_small
        ≤ (1 / (2 * C_small)) * C_small := mul_le_mul_of_nonneg_right hδm_le hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
      _ ≤ 1 := by norm_num
  exact lemma_4_1_iterative_of_small hρ₀ hs_nu hlam hmu hα hp1 hp2 hdio.2.1 hδ hδ1 ε hε hω g
    le_rfl hsmall_nm

end MainTheorem

section InstantiationsAndNonVacuity

/-- **Planar Diophantine Instantiation (`Theorem 2.2` + `diophantineFreqWitness`)**:
For $\nu = 2$ and $\omega = \mathrm{diophantineFreqWitness} = (\frac{1}{2}, \frac{1}{2\sqrt{2}})$,
`HasUnitFreqBound ω`, `IsDiophantineFreq ω 8 (3 / 2)`, and `IsBrjunoFreq ω` hold, and for every
$d \in \mathbb{N}$, $\rho_0 > 0$, $s \ge s_0$, $\lambda > 0$, $\mu \ge 0$, $\alpha > 0$,
$p \in (1/2, 1)$, and zero-spatial-mean forcing $g \in \widetilde{H}^{\rho_0, s}_0$, there exists
$\kappa \in (0, 1)$ such that for all $\delta > 0$ with $8\,\delta^{\min\{2p-1, 1-p\}} \le \kappa$
and $\varepsilon \in [\delta/2, \delta]$, equations `\eqref{E:Func}`, `\eqref{kirchhoff1}`, and
`\eqref{kirchhoff}` admit a $C^\infty$ quasi-periodic response solution. -/
theorem theorem_2_2_diophantine_instantiation {d : ℕ} {ρ₀ s lam mu α p : ℝ}
    (hρ₀ : 0 < ρ₀) (hs : (beamCriticalOrder 2 d : ℝ) ≤ s) (hlam : 0 < lam)
    (hmu : 0 ≤ mu) (hα : 0 < α) (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : BeamZeroMeanSpace 2 d ρ₀ s) :
    HasUnitFreqBound diophantineFreqWitness ∧
      IsDiophantineFreq diophantineFreqWitness 8 (3 / 2) ∧
      IsBrjunoFreq diophantineFreqWitness ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
        ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * 8 ≤ κ →
          ε ∈ dampingInterval δ →
          ∃ v : ∀ k : ℕ, BeamZeroMeanSpace 2 d (ρ₀ / 2) (s + (k : ℝ)),
            (∀ k : ℕ, ∀ q : (Fin 2 → ℤ) × (Fin d → ℤ), (v k).coeff q = (v 0).coeff q) ∧
            beamNonlinearOp (half_pos hρ₀).le
              ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε diophantineFreqWitness
              (inclusionZeroMean (half_le_self hρ₀.le) (le_refl s) g) (v 4) = 0 ∧
            fullBeamTorusOp (half_pos hρ₀).le
              ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε diophantineFreqWitness
              (inclusionSpace (half_le_self hρ₀.le) (le_refl s) g.toBeamSpace)
              (v 4).toBeamSpace = 0 ∧
            let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
              fun t x ↦ quasiPeriodicEval diophantineFreqWitness (v 0).toBeamSpace (t, x)
            IsSmoothZeroMeanQuasiPeriodic u_cl ∧
            ClassicalKirchhoffPde lam mu α p ε u_cl
              (fun t x ↦ quasiPeriodicEval diophantineFreqWitness g.toBeamSpace (t, x)) ∧
            ClassicalKirchhoffPde lam mu α 0 ε (fun τ y ↦ ε ^ p * u_cl τ y)
              (fun t x ↦ quasiPeriodicEval diophantineFreqWitness g.toBeamSpace (t, x)) := by
  refine ⟨hasUnitFreqBound_diophantineFreqWitness, isDiophantineFreq_diophantineFreqWitness,
    isDiophantineFreq_diophantineFreqWitness.isBrjunoFreq (by omega), ?_⟩
  obtain ⟨κ, hκ0, hκ1, hmain⟩ := theorem_2_2_main_result hρ₀ hs hlam hmu hα hp1 hp2
    hasUnitFreqBound_diophantineFreqWitness isDiophantineFreq_diophantineFreqWitness g
  refine ⟨κ, hκ0, hκ1, fun δ ε hδ hsmall hε ↦ ?_⟩
  obtain ⟨v, hcompat, hv_eq, hfull_eq, hsmooth_qp, hpde1, hpde0, _, _⟩ :=
    hmain δ ε hδ hsmall hε
  exact ⟨v, hcompat, hv_eq, hfull_eq, hsmooth_qp, hpde1, hpde0⟩

/-- **Planar Liouvillean Instantiation (`theorem_2_2_exp_nonresonant` + `liouvilleanFreqWitness`)**:
For $\nu = 2$ and $\omega = \mathrm{liouvilleanFreqWitness} = (\frac{1}{2}\alpha, -\frac{1}{2})$,
`IsLiouvilleanFreq ω` holds (non-resonant and non-Brjuno) and `IsExpNonresonant` holds on the
initial strip $\rho_0 = 3\ln 2$ with $\gamma = 32$, $M = 3$ while failing on every shrunk strip
$(2/3)^n (3\ln 2)$ ($n \ge 1$). Nevertheless, the anisotropic Nash–Moser existence theorem
`theorem_2_2_exp_nonresonant` still yields smooth and classical $C^\infty$ quasi-periodic response
solutions on $\widetilde{H}^{3\ln 2, s}_0$. -/
theorem theorem_2_2_liouvillean_instantiation {d : ℕ} {s lam mu α p : ℝ}
    (hs : (beamCriticalOrder 2 d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (g : BeamZeroMeanSpace 2 d (3 * Real.log 2) s) :
    IsLiouvilleanFreq liouvilleanFreqWitness ∧
      HasUnitFreqBound liouvilleanFreqWitness ∧
      IsExpNonresonant liouvilleanFreqWitness 32 (3 * Real.log 2) 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ,
        ¬ IsExpNonresonant liouvilleanFreqWitness γ
          (((2 : ℝ) / 3) ^ n * (3 * Real.log 2)) 3) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
        ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * 32 ≤ κ →
          ε ∈ dampingInterval δ →
          ∃ v : ∀ k : ℕ, BeamZeroMeanSpace 2 d ((3 * Real.log 2) / 2) (s + (k : ℝ)),
            (∀ k : ℕ, ∀ q : (Fin 2 → ℤ) × (Fin d → ℤ), (v k).coeff q = (v 0).coeff q) ∧
            beamNonlinearOp (half_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two))).le
              ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε liouvilleanFreqWitness
              (inclusionZeroMean
                (half_le_self (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)))
                (le_refl s) g)
              (v 4) = 0 ∧
            fullBeamTorusOp (half_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two))).le
              ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε liouvilleanFreqWitness
              (inclusionSpace
                (half_le_self (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)))
                (le_refl s) g.toBeamSpace)
              (v 4).toBeamSpace = 0 ∧
            let u_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
              fun t x ↦ quasiPeriodicEval liouvilleanFreqWitness (v 0).toBeamSpace (t, x)
            IsSmoothZeroMeanQuasiPeriodic u_cl ∧
            ClassicalKirchhoffPde lam mu α p ε u_cl
              (fun t x ↦ quasiPeriodicEval liouvilleanFreqWitness g.toBeamSpace (t, x)) ∧
            ClassicalKirchhoffPde lam mu α 0 ε (fun τ y ↦ ε ^ p * u_cl τ y)
              (fun t x ↦ quasiPeriodicEval liouvilleanFreqWitness g.toBeamSpace (t, x)) := by
  have hρ₀ : 0 < 3 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  refine ⟨isLiouvilleanFreq_liouvilleanFreqWitness, hasUnitFreqBound_liouvilleanFreqWitness,
    isExpNonresonant_liouvilleanFreqWitness,
    fun _ hn γ ↦ not_isExpNonresonant_liouvilleanFreqWitness_shrunk hn γ, ?_⟩
  obtain ⟨κ, hκ0, hκ1, hmain⟩ := theorem_2_2_exp_nonresonant hρ₀ hs hlam hmu hα hp1 hp2
    (by norm_num : (1 : ℝ) < 32) hasUnitFreqBound_liouvilleanFreqWitness
    isExpNonresonant_liouvilleanFreqWitness g
  refine ⟨κ, hκ0, hκ1, fun δ ε hδ hsmall hε ↦ ?_⟩
  obtain ⟨v, hcompat, hv_eq, hfull_eq, hsmooth_qp, hpde1, hpde0, _, _⟩ :=
    hmain δ ε hδ hsmall hε
  exact ⟨v, hcompat, hv_eq, hfull_eq, hsmooth_qp, hpde1, hpde0⟩

private noncomputable def sampleZeroMeanForcing (ρ₀ s : ℝ) : BeamZeroMeanSpace 2 1 ρ₀ s where
  coeff q :=
    if q = (planarMode 1, unitSpatialMode 1) ∨ q = (planarMode (-1), unitSpatialMode (-1))
    then 1 else 0
  conj_symm k j := by
    have hiff :
        ((-k, -j) = (planarMode 1, unitSpatialMode 1) ∨
          (-k, -j) = (planarMode (-1), unitSpatialMode (-1))) ↔
        ((k, j) = (planarMode 1, unitSpatialMode 1) ∨
          (k, j) = (planarMode (-1), unitSpatialMode (-1))) := by
      simp only [Prod.mk.injEq, neg_eq_iff_eq_neg, planarMode_neg, unitSpatialMode_neg]
      tauto
    change (if (-k, -j) = _ ∨ (-k, -j) = _ then (1 : ℂ) else 0) =
      star (if (k, j) = _ ∨ (k, j) = _ then (1 : ℂ) else 0)
    simp only [hiff]
    split_ifs <;> simp
  mem_weighted_l2 := by
    classical
    refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_
    refine summable_of_ne_finset_zero
      (s := {(planarMode 1, unitSpatialMode 1), (planarMode (-1), unitSpatialMode (-1))}) ?_
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [hq.1, hq.2]
  zero_spatial_mean k := by
    have h1 : (0 : Fin 1 → ℤ) ≠ unitSpatialMode 1 := fun h ↦ by
      have h0 := congrFun h 0
      rw [unitSpatialMode_def] at h0
      simp at h0
    have h2 : (0 : Fin 1 → ℤ) ≠ unitSpatialMode (-1) := fun h ↦ by
      have h0 := congrFun h 0
      rw [unitSpatialMode_def] at h0
      simp at h0
    simp [h1, h2]

private lemma sampleZeroMeanForcing_ne_zero (ρ₀ s : ℝ) :
    sampleZeroMeanForcing ρ₀ s ≠ 0 := by
  intro h0
  have hc := congrArg (fun g : BeamZeroMeanSpace 2 1 ρ₀ s ↦
    g.coeff (planarMode 1, unitSpatialMode 1)) h0
  simp [sampleZeroMeanForcing] at hc

private lemma exists_damping_of_kappa {p γ κ : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (hγ : 0 < γ)
    (hκ : 0 < κ) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ ∧ ε ∈ dampingInterval δ := by
  let q : ℝ := min (2 * p - 1) (1 - p)
  have hq_pos : 0 < q := lt_min (by linarith) (by linarith)
  let c : ℝ := min 1 (κ / γ)
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hκ hγ)
  let δ : ℝ := c ^ (1 / q)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hc_pos _
  have hδ_pow : δ ^ q = c := by
    dsimp only [δ]
    rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hsmall : δ ^ q * γ ≤ κ := by
    rw [hδ_pow]
    calc c * γ ≤ (κ / γ) * γ := mul_le_mul_of_nonneg_right (min_le_right _ _) hγ.le
      _ = κ := div_mul_cancel₀ κ hγ.ne'
  exact ⟨δ, δ, hδ_pos, hsmall, mem_dampingInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩

/-- **Standing-Hypothesis Non-Vacuity Witness for `Theorem 2.2` on $\widetilde{H}^{\rho, s}_0$**:
All hypotheses of `theorem_2_2_main_result` are jointly satisfied by concrete non-degenerate
parameters ($\nu = 2$, $d = 1$, $\rho_0 = 3$, $s = s_0 = 2$, $\lambda = \mu = \alpha = 1$,
$p = 3/4$, $\omega = \mathrm{diophantineFreqWitness}$), a nonzero forcing
$g \in \widetilde{H}^{3, 2}_0$, and an explicit smallness parameter $(\delta, \varepsilon)$
producing a nontrivial nonzero response solution $v_0 \ne 0$. -/
theorem theorem_2_2_main_result_hypotheses_nonvacuous :
    ∃ (ν d : ℕ) (ρ₀ s lam mu α p γ τ : ℝ)
      (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamZeroMeanSpace ν d ρ₀ s),
      2 ≤ ν ∧ 1 ≤ d ∧ 0 < ρ₀ ∧ (beamCriticalOrder ν d : ℝ) ≤ s ∧
      0 < lam ∧ 0 < mu ∧ 0 < α ∧ 1 / 2 < p ∧ p < 1 ∧ 1 < γ ∧ (ν : ℝ) - 1 < τ ∧
      HasUnitFreqBound ω ∧ IsDiophantineFreq ω γ τ ∧ g ≠ 0 ∧
      (∀ κ : ℝ, 0 < κ → ∃ δ ε : ℝ, 0 < δ ∧
        δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ ∧ ε ∈ dampingInterval δ) ∧
      ∃ (κ δ ε : ℝ) (v : ∀ k : ℕ, BeamZeroMeanSpace ν d (ρ₀ / 2) (s + (k : ℝ))),
        0 < κ ∧ κ < 1 ∧ 0 < δ ∧ δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ ∧
        ε ∈ dampingInterval δ ∧ v 0 ≠ 0 ∧
        ClassicalKirchhoffPde lam mu α p ε
          (fun t x ↦ quasiPeriodicEval ω (v 0).toBeamSpace (t, x))
          (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) ∧
        ClassicalKirchhoffPde lam mu α 0 ε
          (fun t x ↦ ε ^ p * quasiPeriodicEval ω (v 0).toBeamSpace (t, x))
          (fun t x ↦ quasiPeriodicEval ω g.toBeamSpace (t, x)) := by
  let s : ℝ := (beamCriticalOrder 2 1 : ℝ)
  let g := sampleZeroMeanForcing 3 s
  have hg_ne : g ≠ 0 := sampleZeroMeanForcing_ne_zero 3 s
  obtain ⟨κ, hκ0, hκ1, hmain⟩ := theorem_2_2_main_result (by norm_num : (0 : ℝ) < 3)
    (le_refl s) zero_lt_one zero_le_one zero_lt_one (by norm_num : (1 : ℝ) / 2 < 3 / 4)
    (by norm_num : (3 : ℝ) / 4 < 1) hasUnitFreqBound_diophantineFreqWitness
    isDiophantineFreq_diophantineFreqWitness g
  obtain ⟨δ, ε, hδ_pos, hsmall, hε⟩ := exists_damping_of_kappa
    (by norm_num : (1 : ℝ) / 2 < 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
    (by norm_num : (0 : ℝ) < 8) hκ0
  obtain ⟨v, hv_compat, hv_eq, _, _, hpde1, hpde0, _, _⟩ :=
    hmain δ ε hδ_pos hsmall hε
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    have hv4 : v 4 = 0 := by
      ext q
      rw [hv_compat 4 q, hv0]
      rfl
    rw [hv4, beamNonlinearOp_def, map_zero,
      show beamNonlin (half_pos (by norm_num : (0 : ℝ) < 3)).le
          ((half_nu_lt_beamCriticalOrder 2 1).trans_le (le_refl s)) 1
          diophantineFreqWitness (0 : BeamZeroMeanSpace 2 1 (3 / 2) (s + 4)) = 0 by
        ext q
        simp only [beamNonlin_def, map_zero, coeff_smulAngleZeroMean, BeamZeroMeanSpace.coeff_zero,
          mul_zero, tsum_zero],
      smul_zero, add_zero, zero_sub, neg_eq_zero] at hv_eq
    have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ_pos hε
    have hεp_ne : ε ^ (2 - (3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hε_pos _).ne'
    have hg0 : inclusionZeroMean (half_le_self (by norm_num : (0 : ℝ) ≤ 3)) (le_refl s) g = 0 :=
      (smul_eq_zero.mp hv_eq).resolve_left hεp_ne
    apply hg_ne
    ext q
    exact congrArg (fun z : BeamZeroMeanSpace 2 1 (3 / 2) s ↦ z.coeff q) hg0
  refine ⟨2, 1, 3, s, 1, 1, 1, 3 / 4, 8, 3 / 2, diophantineFreqWitness, g, le_rfl, le_rfl,
    by norm_num, le_refl s, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by norm_num, by norm_num, hasUnitFreqBound_diophantineFreqWitness,
    isDiophantineFreq_diophantineFreqWitness, hg_ne, fun κ' hκ' ↦ ?_,
    κ, δ, ε, v, hκ0, hκ1, hδ_pos, hsmall, hε, hv0_ne, hpde1, hpde0⟩
  exact exists_damping_of_kappa (by norm_num : (1 : ℝ) / 2 < 3 / 4)
    (by norm_num : (3 : ℝ) / 4 < 1) (by norm_num : (0 : ℝ) < 8) hκ'

/-- **Standing-Hypothesis Non-Vacuity Witness for `theorem_2_2_exp_nonresonant`**:
All hypotheses of `theorem_2_2_exp_nonresonant` are jointly satisfied at the non-Brjuno
Liouvillean frequency `liouvilleanFreqWitness` ($\nu = 2, d = 1, \rho_0 = 3\ln 2, \gamma = 32,
M = 3$) and a nonzero forcing $g \in \widetilde{H}^{3\ln 2, 2}_0$. -/
theorem theorem_2_2_exp_nonresonant_hypotheses_nonvacuous :
    ∃ (ν d : ℕ) (ρ₀ s lam mu α p γ M : ℝ)
      (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamZeroMeanSpace ν d ρ₀ s),
      2 ≤ ν ∧ 1 ≤ d ∧ 0 < ρ₀ ∧ (beamCriticalOrder ν d : ℝ) ≤ s ∧
      0 < lam ∧ 0 < mu ∧ 0 < α ∧ 1 / 2 < p ∧ p < 1 ∧ 1 < γ ∧ 0 < M ∧
      IsLiouvilleanFreq ω ∧ HasUnitFreqBound ω ∧ IsExpNonresonant ω γ ρ₀ M ∧ g ≠ 0 ∧
      (∀ κ : ℝ, 0 < κ → ∃ δ ε : ℝ, 0 < δ ∧
        δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ ∧ ε ∈ dampingInterval δ) := by
  let ρ₀ : ℝ := 3 * Real.log 2
  let s : ℝ := (beamCriticalOrder 2 1 : ℝ)
  have hρ₀ : 0 < ρ₀ := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  refine ⟨2, 1, ρ₀, s, 1, 1, 1, 3 / 4, 32, 3, liouvilleanFreqWitness,
    sampleZeroMeanForcing ρ₀ s, le_rfl, le_rfl, hρ₀, le_refl s, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    isLiouvilleanFreq_liouvilleanFreqWitness, hasUnitFreqBound_liouvilleanFreqWitness,
    isExpNonresonant_liouvilleanFreqWitness, sampleZeroMeanForcing_ne_zero ρ₀ s,
    fun κ hκ ↦ ?_⟩
  exact exists_damping_of_kappa (by norm_num : (1 : ℝ) / 2 < 3 / 4)
    (by norm_num : (3 : ℝ) / 4 < 1) (by norm_num : (0 : ℝ) < 32) hκ

end InstantiationsAndNonVacuity

section UnrescaledRefutation

/-- **Universal Unrescaled Case-2 Negation of Literal `Theorem 2.2` Under
`HasSpacetimeZeroMean`** (`main.tex` lines 119, 202–218, 295–298, `arXiv:2401.02628v3`):
The literal statement of `Theorem 2.2` on $H^{\rho, s}_0$ (`HasSpacetimeZeroMean`,
$\int_{\mathbb{T}^{\nu+d}} g = 0$) is also false directly for the unrescaled Kirchhoff–Love plate
equation `\eqref{kirchhoff}` (`ClassicalKirchhoffPde lam mu α 0 ε`). -/
theorem not_theorem_2_2_spacetime_zero_mean_unrescaled :
    ¬ (∀ (ρ₀ s p lam mu α γ τ : ℝ) (hρ₀ : 0 < ρ₀), (beamCriticalOrder 2 1 : ℝ) ≤ s →
        1 / 2 < p → p < 1 → 0 < lam → 0 < mu → 0 < α → 1 < γ → (2 : ℝ) - 1 < τ →
        ∀ (ω : EuclideanSpace ℝ (Fin 2)), HasUnitFreqBound ω → IsDiophantineFreq ω γ τ →
        ∀ (g : BeamSpace 2 1 ρ₀ s),
          (∫ q : TwoPiTorus 2 × TwoPiTorus 1, evalSpace g q) = 0 →
          ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
            ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
              ∃ u_orig : BeamSpace 2 1 (ρ₀ / 2) s,
                (∫ q : TwoPiTorus 2 × TwoPiTorus 1, evalSpace u_orig q) = 0 ∧
                  ClassicalKirchhoffPde lam mu α 0 ε
                    (fun t x ↦ quasiPeriodicEval ω u_orig (t, x))
                    (fun t x ↦ quasiPeriodicEval ω
                      (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g) (t, x))) := by
  intro hall
  apply not_theorem_2_2_spacetime_zero_mean
  intro ρ₀ s p lam mu α γ τ hρ₀ hs hp1 hp2 hlam hmu hα hγ hτ ω hω hdio g hg_int
  obtain ⟨κ, hκ0, hκ1, hex⟩ := hall ρ₀ s p lam mu α γ τ hρ₀ hs hp1 hp2 hlam hmu hα hγ hτ ω hω
    hdio g hg_int
  refine ⟨κ, hκ0, hκ1, fun δ ε hδ hsmall hε ↦ ?_⟩
  obtain ⟨u_orig, hu_int, hpde0⟩ := hex δ ε hδ hsmall hε
  have hε_pos : 0 < ε := pos_of_mem_dampingInterval hδ hε
  have hs_full : (((2 : ℕ) + (1 : ℕ) : ℝ) / 2) < s :=
    (half_add_lt_beamCriticalOrder 2 1).trans_le hs
  have hs_nu : (2 : ℝ) / 2 < s := (half_nu_lt_beamCriticalOrder 2 1).trans_le hs
  have hfull0 : fullBeamTorusOp le_rfl hs_nu lam mu α 0 ε ω
      (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g)
      (spaceOfPosStrip (half_pos hρ₀) u_orig (s + 4)) = 0 := by
    refine fullBeamTorusOp_eq_zero_of_classical_pde hs_full hs_nu
      (fun _ hk ↦ hdio.freqPairing_ne_zero hk) _ _ ?_
    have heq : (fun τ z ↦ quasiPeriodicEval ω
        (inclusionSpace (s' := s) le_rfl (by linarith)
          (spaceOfPosStrip (half_pos hρ₀) u_orig (s + 4))) (τ, z)) =
        fun t x ↦ quasiPeriodicEval ω u_orig (t, x) := by
      ext τ z
      rw [quasiPeriodicEval_def, evalSpace_def, quasiPeriodicEval_def, evalSpace_def]
      congr 2; ext q; simp
    rw [← classicalKirchhoffPde_iff, heq]
    exact hpde0
  let u : BeamSpace 2 1 (ρ₀ / 2) s := (ε ^ (-p)) • u_orig
  refine ⟨u, ?_, ?_⟩
  · have hev : (fun q : TwoPiTorus 2 × TwoPiTorus 1 ↦ evalSpace u q) =
        fun q ↦ ε ^ (-p) * evalSpace u_orig q := by
      ext q; exact evalSpace_smul (ε ^ (-p)) u_orig q
    rw [hev, integral_const_mul, hu_int, mul_zero]
  · have hfullp : fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω
        (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g)
        (spaceOfPosStrip (half_pos hρ₀) u (s + 4)) = 0 := by
      have hsp_smul : spaceOfPosStrip (half_pos hρ₀) u (s + 4) =
          (ε ^ (0 - p)) • spaceOfPosStrip (half_pos hρ₀) u_orig (s + 4) := by
        ext q
        simp [u, zero_sub, BeamSpace.coeff_smul]
      rw [hsp_smul, fullBeamTorusOp_smul_rescale le_rfl hs_nu hε_pos ω
        (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g)
        (spaceOfPosStrip (half_pos hρ₀) u_orig (s + 4)), hfull0, smul_zero]
    have hpde_p := classicalKirchhoffPde_of_fullBeamTorusOp_eq_zero le_rfl hs_full hs_nu ω
      (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g)
      (spaceOfPosStrip (half_pos hρ₀) u (s + 4)) hfullp
    have heq_u : (fun r z ↦ quasiPeriodicEval ω
        (spaceOfPosStrip (half_pos hρ₀) u (s + 4)) (r, z)) =
        fun r z ↦ quasiPeriodicEval ω u (r, z) := by
      ext r z; exact quasiPeriodicEval_spaceOfPosStrip (half_pos hρ₀) ω u (s + 4) (r, z)
    rwa [heq_u, classicalKirchhoffPde_iff] at hpde_p

end UnrescaledRefutation

end Papers.arxiv_2401_02628
