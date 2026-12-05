module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yexin Li, Ping Jiang, Haochen Li, "A novel
   directly energy-preserving method for charged particle dynamics", arXiv:2403.17322 (v1),
   https://arxiv.org/abs/2403.17322, DOI: https://doi.org/10.1016/j.cam.2024.115869. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17322.BenchmarkFields
public import Papers.arxiv_2403_17322.CIDGConvergence

/-!
# CIDG Integrator Theory Applied to Physical Electromagnetic Benchmark Systems

Instantiation of the CIDG-I, CIDG-II, and CIDG-C discrete-gradient integrators, exact discrete
energy conservation, Remark 3.2 separability equivalence, non-equilibrium initial-value problem
existence, continuous first integrals, and second-order local/global convergence on all three
electromagnetic benchmark systems of Section 4:
1. 2D dynamics in a static non-uniform Coulombic/axial electromagnetic field (Subsection 4.1),
2. 3D dynamics in a non-quadratic cubic-quartic scalar potential (Subsection 4.2), and
3. 2D transit-orbit and banana-orbit dynamics in an axisymmetric tokamak magnetic field
   (Subsection 4.3).

## Main declarations

- **Subsection 4.1**: `staticInitVel_ne_zero`, `staticStep_pos`,
  `lorentzHamiltonian_staticInit`, `staticCanonicalAngMom_staticInit`,
  `staticField_cidgI_trajectory_conserves_energy`, `staticField_cidgII_trajectory_conserves_energy`,
  `staticField_cidgC_trajectory_conserves_energy`, `staticField_cidgCFlow_iterate_conserves_energy`,
  `staticField_ivp_and_cidgCFlow_order_two`.
- **Subsection 4.2**: `quarticInitVel_ne_zero`, `quarticStep_pos`,
  `contDiffOn_quarticMagField`, `quarticTest_remark32_equiv`,
  `quarticTest_cidgI_trajectory_conserves_energy`, `quarticTest_cidgII_trajectory_conserves_energy`,
  `quarticTest_cidgC_trajectory_conserves_energy`, `quarticTest_cidgCFlow_iterate_conserves_energy`,
  `quarticTest_ivp_and_cidgCFlow_order_two`.
- **Subsection 4.3**: `tokamakTransitVel_ne_zero`, `tokamakBananaVel_ne_zero`,
  `tokamakTransitVel_ne_tokamakBananaVel`, `tokamakStep_pos`, `tokamakOffMagneticAxis`,
  `isOpen_tokamakOffMagneticAxis`, `tokamak_cidgI_trajectory_conserves_energy`,
  `tokamak_cidgII_trajectory_conserves_energy`, `tokamak_cidgC_trajectory_conserves_energy`,
  `tokamak_cidgCFlow_iterate_conserves_energy`, `tokamakTransit_ivp_and_cidgCFlow_order_two`,
  `tokamakBanana_ivp_and_cidgCFlow_order_two`.

## Source correspondence

From `arXiv:2403.17322v1`, `DG-20240228.tex`, Section 4 (`\label{sec:5}`, L354–521):
- Subsection 4.1 (`\label{sec:5s1}`, `\eqref{eq:5s1}`–`\eqref{eq:5s2}`, L361–452):
  `staticField_cidgC_trajectory_conserves_energy`, `staticField_ivp_and_cidgCFlow_order_two`.
- Subsection 4.2 (`\label{sec:5s2}`, `\eqref{eq:6s1}`–`\eqref{eq:6s3}`, Remark 4.1, L454–481):
  `quarticTest_cidgC_trajectory_conserves_energy`, `quarticTest_remark32_equiv`,
  `quarticTest_ivp_and_cidgCFlow_order_two`.
- Subsection 4.3 (`\label{sec:5s3}`, `\eqref{eq:5s3}`–`\eqref{eq:5s5}`, L484–521):
  `tokamak_cidgC_trajectory_conserves_energy`, `tokamakTransit_ivp_and_cidgCFlow_order_two`,
  `tokamakBanana_ivp_and_cidgCFlow_order_two`.

## Formalization Notes

None (vector-potential errata in `\eqref{eq:5s1}` and `\eqref{eq:5s4}` are documented in
`BenchmarkFields.lean` and `README.md#formalization-notes`; Remark 4.1 (`\label{remark:3}`,
L478–481) is the authors'
own figure-upload correction note for `arXiv:2403.17322v1`).
-/

public section

namespace Papers.arxiv_2403_17322

open PaperLib
open Dynamics Set
open scoped ContDiff Topology

/-! ### Private unified benchmark IVP and CIDG-I/II/C convergence driver -/

section PrivateDriver

private lemma benchmark_ivp_and_cidgFlows {Ωx : Set (Fin 3 → ℝ)}
    {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {U : (Fin 3 → ℝ) → ℝ}
    (hΩx : IsOpen Ωx) (hB : ContDiffOn ℝ 2 B Ωx) (hU : ContDiffOn ℝ 3 U Ωx)
    {x₀ v₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ Ωx) (hv₀ : v₀ ≠ 0) :
    let z₀ := phaseEquiv (x₀, v₀)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ,
        let S := Metric.closedBall z₀ r
        x 0 = x₀ ∧ v 0 = v₀ ∧
        Metric.closedBall x₀ r ⊆ Ωx ∧
        (∃ t ∈ Set.Icc 0 T, x t ≠ x₀) ∧
        (∀ t ∈ Set.Icc (-T) T,
          x t ∈ Ωx ∧
          HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix B (x t)).mulVec (v t) - grad U (x t)) t) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgIStep B U h z₀ (cidgIFlow S B U h z₀) ∧
          (∀ u ∈ S, cidgIStep B U h z₀ u → u = cidgIFlow S B U h z₀) ∧
          cidgIIStep B U h z₀ (cidgIIFlow S B U h z₀) ∧
          (∀ u ∈ S, cidgIIStep B U h z₀ u → u = cidgIIFlow S B U h z₀) ∧
          ‖cidgIFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep B U h z₀ (cidgCFlow S B U h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep B U (h / 2) z₀ w' → cidgIStep B U (h / 2) w' z' →
            w' = cidgIIFlow S B U (h / 2) z₀ ∧ z' = cidgCFlow S B U h z₀) ∧
          cidgCFlow S B U (-h) (cidgCFlow S B U h z₀) = z₀ ∧
          lorentzHamiltonian U (cidgCFlow S B U h z₀) = lorentzHamiltonian U z₀ ∧
          ‖cidgCFlow S B U h z₀ - phaseEquiv (x h, v h)‖ ≤ C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S B U h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S B U h)^[k] z₀ - phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
          lorentzHamiltonian U ((cidgCFlow S B U h)^[k] z₀) =
            lorentzHamiltonian U z₀) := by
  intro z₀
  obtain ⟨r, hr, T, hT, hm₁, hhm₁, hhm₁T, C_loc, hCloc, C_glob, hCglob, x, v, hx0, hv0, hr_sub,
    hsol, hlocC, hglobC⟩ :=
    exists_lorentzTrajectory_and_cidgCFlow_order_two hΩx hB hU hx₀ v₀
  have hsub_pos : Metric.closedBall (phasePos z₀) r ⊆ Ωx := by
    simpa only [z₀, phasePos_phaseEquiv] using hr_sub
  obtain ⟨h₀, hh₀, _, _, hwp⟩ := exists_cidgFlow_closedBall_wellPosed hΩx hB hU hr hsub_pos
  have hsub_x0 : Metric.closedBall (x 0) r ⊆ Ωx := hx0.symm ▸ hr_sub
  obtain ⟨h₂, hh₂, _, C₁, hC₁, _, _, hloc12⟩ :=
    exists_cidgCFlow_local_order_two_firstOrder hΩx hB hU hr hsub_x0 hT hsol
  let h_max := min hm₁ (min h₀ h₂)
  have hh_max : 0 < h_max := lt_min hhm₁ (lt_min hh₀ hh₂)
  have hm_le1 : h_max ≤ hm₁ := min_le_left _ _
  have hm_le0 : h_max ≤ h₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le2 : h_max ≤ h₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hd0 : HasDerivAt x v₀ 0 := hv0 ▸ (hsol 0 ⟨by linarith, hT.le⟩).2.1
  have hne := exists_mem_Icc_pos_ne_of_vel_ne_zero hT hx0 hv₀ hd0
  have hz₀_eq : phaseEquiv (x 0, v 0) = z₀ := by rw [hx0, hv0]
  have hz₀_half : z₀ ∈ Metric.closedBall z₀ (r / 2) := Metric.mem_closedBall_self (by positivity)
  refine ⟨r, hr, T, hT, h_max, hh_max, hm_le1.trans hhm₁T, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, hsol, fun h hh ↦ ?_, fun h hh n hn k hk ↦ ?_⟩
  · obtain ⟨_, hf_st, hf_un, _, ha_st, ha_un, _, _, _⟩ := (hwp h (hh.trans hm_le0)).1 z₀ hz₀_half
    obtain ⟨herrI, herrII, _⟩ := hloc12 h (hh.trans hm_le2)
    rw [hz₀_eq] at herrI herrII
    obtain ⟨hc_st, hc_un, hc_sym, hc_en, herrC⟩ := hlocC h (hh.trans hm_le1)
    exact ⟨hf_st, hf_un, ha_st, ha_un, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩
  · obtain ⟨hball, herr, hen⟩ := hglobC h ⟨hh.1, hh.2.trans hm_le1⟩ n hn k hk
    refine ⟨hball, herr, hen.trans ?_⟩
    simp [z₀, lorentzHamiltonian_apply]

end PrivateDriver

/-! ### Subsection 4.1: 2D dynamics in a static non-uniform electromagnetic field -/

section StaticFieldExperiment

/-- The static-field initial velocity `staticInitVel = (0.1, 0.01, 0)` is nonzero. -/
theorem staticInitVel_ne_zero : staticInitVel ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  rw [staticInitVel_def] at h0
  norm_num at h0

/-- The static-field benchmark time step `staticStep = π / 10` is strictly positive. -/
theorem staticStep_pos : 0 < staticStep := by
  rw [staticStep_def]; exact div_pos Real.pi_pos (by norm_num)

/-- Exact initial Hamiltonian energy `301 / 20000` at `(staticInitPos, staticInitVel)`. -/
theorem lorentzHamiltonian_staticInit :
    lorentzHamiltonian staticPotential (phaseEquiv (staticInitPos, staticInitVel)) =
      301 / 20000 := by
  rw [lorentzHamiltonian_apply, phasePos_phaseEquiv, phaseVel_phaseEquiv, staticPotential_def,
    cylRadius_staticInitPos, staticInitVel_def]
  simp [dotProduct, Fin.sum_univ_three]
  norm_num

/-- Exact initial canonical angular momentum `7 / 30` at `(staticInitPos, staticInitVel)`. -/
theorem staticCanonicalAngMom_staticInit :
    staticCanonicalAngMom staticInitPos staticInitVel = 7 / 30 := by
  rw [staticCanonicalAngMom_def, cylRadius_staticInitPos, staticInitPos_def, staticInitVel_def]
  norm_num

/-- Multi-step energy conservation for any `N`-step `cidgIStep` trajectory of the static
electromagnetic field at step `staticStep = π / 10`. -/
theorem staticField_cidgI_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (staticInitPos, staticInitVel))
    (htraj : ∀ n < N, cidgIStep staticMagField staticPotential staticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian staticPotential (z n) =
      lorentzHamiltonian staticPotential (phaseEquiv (staticInitPos, staticInitVel)) :=
  fun n hn ↦ (cidgIStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Multi-step energy conservation for any `N`-step `cidgIIStep` trajectory of the static
electromagnetic field at step `staticStep = π / 10`. -/
theorem staticField_cidgII_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (staticInitPos, staticInitVel))
    (htraj : ∀ n < N, cidgIIStep staticMagField staticPotential staticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian staticPotential (z n) =
      lorentzHamiltonian staticPotential (phaseEquiv (staticInitPos, staticInitVel)) :=
  fun n hn ↦ (cidgIIStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Multi-step exact Hamiltonian energy conservation for any `N`-step `cidgCStep` trajectory of
the static electromagnetic field starting at `(staticInitPos, staticInitVel)` with step
`staticStep = π / 10`. -/
theorem staticField_cidgC_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (staticInitPos, staticInitVel))
    (htraj : ∀ n < N, cidgCStep staticMagField staticPotential staticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian staticPotential (z n) =
      lorentzHamiltonian staticPotential (phaseEquiv (staticInitPos, staticInitVel)) :=
  fun n hn ↦ (cidgCStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Unconditional iterate energy conservation for `cidgCFlow` on the static electromagnetic field
at `staticStep = π / 10`. -/
theorem staticField_cidgCFlow_iterate_conserves_energy (S : Set (Fin 6 → ℝ)) (k : ℕ) :
    lorentzHamiltonian staticPotential
      ((cidgCFlow S staticMagField staticPotential staticStep)^[k]
        (phaseEquiv (staticInitPos, staticInitVel))) =
      lorentzHamiltonian staticPotential (phaseEquiv (staticInitPos, staticInitVel)) :=
  cidgCFlow_iterate_conserves_energy S staticMagField staticPotential staticStep k _

/-- Static electromagnetic field IVP, invariants, and CIDG-C order-2 convergence: from
`(staticInitPos, staticInitVel)` in `offZAxis`, there exists a non-constant smooth Lorentz
trajectory `(x, v)` conserving both `lorentzHamiltonian staticPotential` and
`staticCanonicalAngMom`, around which `cidgIFlow`, `cidgIIFlow`, and `cidgCFlow` are locally
uniquely solvable and `cidgCFlow` is time-symmetric, energy-preserving, $O(|h|^3)$ locally
accurate, and $O(h^2)$ globally convergent on `[0, T]`. -/
theorem staticField_ivp_and_cidgCFlow_order_two :
    let z₀ := phaseEquiv (staticInitPos, staticInitVel)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ, let S := Metric.closedBall z₀ r
        x 0 = staticInitPos ∧ v 0 = staticInitVel ∧
        Metric.closedBall staticInitPos r ⊆ offZAxis ∧ (∃ t ∈ Set.Icc 0 T, x t ≠ staticInitPos) ∧
        (∀ t ∈ Set.Icc (-T) T, x t ∈ offZAxis ∧ HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix staticMagField (x t)).mulVec (v t) -
            grad staticPotential (x t)) t ∧
          lorentzHamiltonian staticPotential (phaseEquiv (x t, v t)) =
            lorentzHamiltonian staticPotential z₀ ∧
          staticCanonicalAngMom (x t) (v t) =
            staticCanonicalAngMom staticInitPos staticInitVel) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgIStep staticMagField staticPotential h z₀
            (cidgIFlow S staticMagField staticPotential h z₀) ∧
          cidgIIStep staticMagField staticPotential h z₀
            (cidgIIFlow S staticMagField staticPotential h z₀) ∧
          ‖cidgIFlow S staticMagField staticPotential h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow S staticMagField staticPotential h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep staticMagField staticPotential h z₀
            (cidgCFlow S staticMagField staticPotential h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep staticMagField staticPotential (h / 2) z₀ w' →
            cidgIStep staticMagField staticPotential (h / 2) w' z' →
              w' = cidgIIFlow S staticMagField staticPotential (h / 2) z₀ ∧
              z' = cidgCFlow S staticMagField staticPotential h z₀) ∧
          cidgCFlow S staticMagField staticPotential (-h)
            (cidgCFlow S staticMagField staticPotential h z₀) = z₀ ∧
          lorentzHamiltonian staticPotential (cidgCFlow S staticMagField staticPotential h z₀) =
            lorentzHamiltonian staticPotential z₀ ∧
          ‖cidgCFlow S staticMagField staticPotential h z₀ - phaseEquiv (x h, v h)‖ ≤
            C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S staticMagField staticPotential h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S staticMagField staticPotential h)^[k] z₀ -
              phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
          lorentzHamiltonian staticPotential
              ((cidgCFlow S staticMagField staticPotential h)^[k] z₀) =
            lorentzHamiltonian staticPotential z₀) := by
  intro z₀
  obtain ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, hsol, hloc, hglob⟩ :=
    benchmark_ivp_and_cidgFlows isOpen_offZAxis (contDiffOn_staticMagField.of_le le_top)
      (contDiffOn_staticPotential.of_le le_top) staticInitPos_mem_offZAxis staticInitVel_ne_zero
  refine ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, fun t ht ↦ ?_, fun h hh ↦ ?_, hglob⟩
  · obtain ⟨hxt, hxd, hvd⟩ := hsol t ht
    obtain ⟨hE, hp⟩ := staticField_conserves_energy_and_angMom isPreconnected_Icc
      (fun τ hτ ↦ (hsol τ hτ).1) (fun τ hτ ↦ (hsol τ hτ).2.1.hasDerivWithinAt)
      (fun τ hτ ↦ (hsol τ hτ).2.2.hasDerivWithinAt) ht ⟨by linarith, hT.le⟩
    rw [hx0, hv0] at hE hp; exact ⟨hxt, hxd, hvd, hE, hp⟩
  · obtain ⟨hf_st, _, ha_st, _, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩ := hloc h hh
    exact ⟨hf_st, ha_st, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩

end StaticFieldExperiment

/-! ### Subsection 4.2: Cubic-quartic scalar potential energy behavior test -/

section QuarticEnergyExperiment

/-- The quartic-potential initial velocity `quarticInitVel = (0.09, 0.55, 0.3)` is nonzero. -/
theorem quarticInitVel_ne_zero : quarticInitVel ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; rw [quarticInitVel_def] at h0; norm_num at h0

/-- The quartic-potential time step `quarticStep = 10⁻²` is strictly positive. -/
theorem quarticStep_pos : 0 < quarticStep := by rw [quarticStep_def]; norm_num

/-- `quarticMagField` is $C^\infty$ on `offZAxis`. -/
theorem contDiffOn_quarticMagField : ContDiffOn ℝ ⊤ quarticMagField offZAxis := by
  rw [funext quarticMagField_def]; exact contDiffOn_staticMagField

/-- Exact equivalence between the split two-stage formulation `IsRemark32LiteralStep` and
`cidgCStep` on the coordinate-separable polynomial potential `quarticPotential`. -/
theorem quarticTest_remark32_equiv (h : ℝ) (x₀ v₀ x₁ v₁ : Fin 3 → ℝ) :
    IsRemark32LiteralStep quarticMagField quarticPotential h x₀ v₀ x₁ v₁ ↔
      cidgCStep quarticMagField quarticPotential h (phaseEquiv (x₀, v₀)) (phaseEquiv (x₁, v₁)) :=
  isRemark32LiteralStep_iff_cidgCStep_of_separable quarticPotential_eq_sep
    ((differentiable_id.pow 3).add ((differentiable_id.pow 4).const_mul _))
    ((differentiable_id.pow 3).neg.add (differentiable_id.pow 4))
    (differentiable_id.pow 4) h x₀ v₀ x₁ v₁

/-- Multi-step energy conservation for any `N`-step `cidgIStep` trajectory on the cubic-quartic
potential benchmark at `quarticStep = 10⁻²`. -/
theorem quarticTest_cidgI_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (quarticInitPos, quarticInitVel))
    (htraj : ∀ n < N, cidgIStep quarticMagField quarticPotential quarticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian quarticPotential (z n) =
      lorentzHamiltonian quarticPotential (phaseEquiv (quarticInitPos, quarticInitVel)) :=
  fun n hn ↦ (cidgIStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Multi-step energy conservation for any `N`-step `cidgIIStep` trajectory on the cubic-quartic
potential benchmark at `quarticStep = 10⁻²`. -/
theorem quarticTest_cidgII_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (quarticInitPos, quarticInitVel))
    (htraj : ∀ n < N, cidgIIStep quarticMagField quarticPotential quarticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian quarticPotential (z n) =
      lorentzHamiltonian quarticPotential (phaseEquiv (quarticInitPos, quarticInitVel)) :=
  fun n hn ↦ (cidgIIStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Zero energy drift across all `n ≤ N` for any `cidgCStep` trajectory solving the
cubic-quartic potential test with step size `quarticStep = 10⁻²`. -/
theorem quarticTest_cidgC_trajectory_conserves_energy {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (quarticInitPos, quarticInitVel))
    (htraj : ∀ n < N, cidgCStep quarticMagField quarticPotential quarticStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian quarticPotential (z n) =
      lorentzHamiltonian quarticPotential (phaseEquiv (quarticInitPos, quarticInitVel)) :=
  fun n hn ↦ (cidgCStep_trajectory_conserves_energy htraj n hn).trans (congrArg _ hz₀)

/-- Unconditional iterate energy conservation for `cidgCFlow` on the cubic-quartic potential
benchmark at `quarticStep = 10⁻²`. -/
theorem quarticTest_cidgCFlow_iterate_conserves_energy (S : Set (Fin 6 → ℝ)) (k : ℕ) :
    lorentzHamiltonian quarticPotential
      ((cidgCFlow S quarticMagField quarticPotential quarticStep)^[k]
        (phaseEquiv (quarticInitPos, quarticInitVel))) =
      lorentzHamiltonian quarticPotential (phaseEquiv (quarticInitPos, quarticInitVel)) :=
  cidgCFlow_iterate_conserves_energy S quarticMagField quarticPotential quarticStep k _

/-- Cubic-quartic potential IVP and CIDG-C order-2 convergence: existence of a non-constant
smooth Lorentz trajectory from `(quarticInitPos, quarticInitVel)` in `offZAxis` conserving
`lorentzHamiltonian quarticPotential`, together with local unique solvability, time-symmetry, exact
zero-drift energy conservation, $O(|h|^3)$ local error, and $O(h^2)$ global convergence of
`cidgCFlow`. -/
theorem quarticTest_ivp_and_cidgCFlow_order_two :
    let z₀ := phaseEquiv (quarticInitPos, quarticInitVel)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ, let S := Metric.closedBall z₀ r
        x 0 = quarticInitPos ∧ v 0 = quarticInitVel ∧
        Metric.closedBall quarticInitPos r ⊆ offZAxis ∧ (∃ t ∈ Set.Icc 0 T, x t ≠ quarticInitPos) ∧
        (∀ t ∈ Set.Icc (-T) T, x t ∈ offZAxis ∧ HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix quarticMagField (x t)).mulVec (v t) -
            grad quarticPotential (x t)) t ∧
          lorentzHamiltonian quarticPotential (phaseEquiv (x t, v t)) =
            lorentzHamiltonian quarticPotential z₀) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgIStep quarticMagField quarticPotential h z₀
            (cidgIFlow S quarticMagField quarticPotential h z₀) ∧
          cidgIIStep quarticMagField quarticPotential h z₀
            (cidgIIFlow S quarticMagField quarticPotential h z₀) ∧
          ‖cidgIFlow S quarticMagField quarticPotential h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow S quarticMagField quarticPotential h z₀ -
              phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep quarticMagField quarticPotential h z₀
            (cidgCFlow S quarticMagField quarticPotential h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep quarticMagField quarticPotential (h / 2) z₀ w' →
            cidgIStep quarticMagField quarticPotential (h / 2) w' z' →
              w' = cidgIIFlow S quarticMagField quarticPotential (h / 2) z₀ ∧
              z' = cidgCFlow S quarticMagField quarticPotential h z₀) ∧
          cidgCFlow S quarticMagField quarticPotential (-h)
            (cidgCFlow S quarticMagField quarticPotential h z₀) = z₀ ∧
          lorentzHamiltonian quarticPotential (cidgCFlow S quarticMagField quarticPotential h z₀) =
            lorentzHamiltonian quarticPotential z₀ ∧
          ‖cidgCFlow S quarticMagField quarticPotential h z₀ - phaseEquiv (x h, v h)‖ ≤
            C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S quarticMagField quarticPotential h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S quarticMagField quarticPotential h)^[k] z₀ -
              phaseEquiv (x (k * h), v (k * h))‖ ≤ C_glob * h ^ 2 ∧
          lorentzHamiltonian quarticPotential
              ((cidgCFlow S quarticMagField quarticPotential h)^[k] z₀) =
            lorentzHamiltonian quarticPotential z₀) := by
  intro z₀
  obtain ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, hsol, hloc, hglob⟩ :=
    benchmark_ivp_and_cidgFlows isOpen_offZAxis (contDiffOn_quarticMagField.of_le le_top)
      ((contDiff_quarticPotential.of_le le_top).contDiffOn)
      quarticInitPos_mem_offZAxis quarticInitVel_ne_zero
  have hU_diff : Differentiable ℝ quarticPotential :=
    contDiff_quarticPotential.differentiable (by simp)
  refine ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, fun t ht ↦ ?_, fun h hh ↦ ?_, hglob⟩
  · obtain ⟨hxt, hxd, hvd⟩ := hsol t ht
    have hE := lorentzHamiltonian_eq_initial_of_isPreconnected quarticMagField quarticPotential
      (Ω := Set.univ) isPreconnected_Icc ⟨by linarith, hT.le⟩ hx0 hv0 (fun _ _ ↦ Set.mem_univ _)
      (fun τ hτ ↦ (hsol τ hτ).2.1.hasDerivWithinAt)
      (fun τ hτ ↦ (hsol τ hτ).2.2.hasDerivWithinAt) (fun p _ ↦ hU_diff p.1) ht
    have hz₀_E : (1 / 2 : ℝ) * dotProduct quarticInitVel quarticInitVel +
        quarticPotential quarticInitPos = lorentzHamiltonian quarticPotential z₀ := by
      simp [z₀, lorentzHamiltonian_apply]
    exact ⟨hxt, hxd, hvd, hE.trans hz₀_E⟩
  · obtain ⟨hf_st, _, ha_st, _, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩ := hloc h hh
    exact ⟨hf_st, ha_st, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩

end QuarticEnergyExperiment

/-! ### Subsection 4.3: 2D axisymmetric tokamak transit and banana orbit benchmarks -/

section TokamakExperiment

/-- The tokamak transit initial velocity `tokamakTransitVel` is nonzero. -/
theorem tokamakTransitVel_ne_zero : tokamakTransitVel ≠ 0 := fun h ↦ by
  have h1 := congrFun h 1
  rw [tokamakTransitVel_def] at h1
  norm_num at h1

/-- The tokamak banana initial velocity `tokamakBananaVel` is nonzero. -/
theorem tokamakBananaVel_ne_zero : tokamakBananaVel ≠ 0 := fun h ↦ by
  have h1 := congrFun h 1
  rw [tokamakBananaVel_def] at h1
  norm_num at h1

/-- The tokamak transit and banana initial velocities are distinct. -/
theorem tokamakTransitVel_ne_tokamakBananaVel : tokamakTransitVel ≠ tokamakBananaVel := fun h ↦ by
  have h1 := congrFun h 1
  rw [tokamakTransitVel_def, tokamakBananaVel_def] at h1
  norm_num at h1

/-- The tokamak benchmark time step `tokamakStep = π / 10` is strictly positive. -/
theorem tokamakStep_pos : 0 < tokamakStep := by
  rw [tokamakStep_def]; exact div_pos Real.pi_pos (by norm_num)

/-- Open spatial domain away from both the $z$-axis and the tokamak magnetic axis $(R = 1, z = 0)$,
on which toroidal `tokamakMagFieldToroidal` and Cartesian `tokamakMagField` coincide. -/
def tokamakOffMagneticAxis : Set (Fin 3 → ℝ) :=
  {x ∈ offZAxis | toroidalPoloidalRadius 1 x ≠ 0}

theorem tokamakOffMagneticAxis_def :
    tokamakOffMagneticAxis = {x ∈ offZAxis | toroidalPoloidalRadius 1 x ≠ 0} := by rfl

/-- `tokamakOffMagneticAxis` is an open subset of `Fin 3 → ℝ`. -/
theorem isOpen_tokamakOffMagneticAxis : IsOpen tokamakOffMagneticAxis := by
  have hcont_R : Continuous cylRadius := by
    rw [funext cylRadius_def]
    exact Real.continuous_sqrt.comp (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
  have hcont_r : Continuous (toroidalPoloidalRadius 1) := by
    rw [funext (toroidalPoloidalRadius_def 1)]
    exact Real.continuous_sqrt.comp
      (((hcont_R.sub continuous_const).pow 2).add ((continuous_apply 2).pow 2))
  exact isOpen_offZAxis.inter (isOpen_ne_fun hcont_r continuous_const)

/-- `tokamakInitPos = (1.05, 0, 0)` lies in `tokamakOffMagneticAxis`. -/
theorem tokamakInitPos_mem_tokamakOffMagneticAxis : tokamakInitPos ∈ tokamakOffMagneticAxis :=
  ⟨tokamakInitPos_mem_offZAxis, toroidalPoloidalRadius_tokamakInitPos_ne_zero⟩

/-- Multi-step kinetic energy conservation for `cidgIStep` on the axisymmetric tokamak field. -/
theorem tokamak_cidgI_trajectory_conserves_energy (v₀ : Fin 3 → ℝ) {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (tokamakInitPos, v₀))
    (htraj : ∀ n < N, cidgIStep tokamakMagField 0 tokamakStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian 0 (z n) = (1 / 2 : ℝ) * dotProduct v₀ v₀ := fun n hn ↦ by
  rw [cidgIStep_trajectory_conserves_energy htraj n hn, hz₀, lorentzHamiltonian_zero]

/-- Multi-step kinetic energy conservation for `cidgIIStep` on the axisymmetric tokamak field. -/
theorem tokamak_cidgII_trajectory_conserves_energy (v₀ : Fin 3 → ℝ) {z : ℕ → Fin 6 → ℝ} {N : ℕ}
    (hz₀ : z 0 = phaseEquiv (tokamakInitPos, v₀))
    (htraj : ∀ n < N, cidgIIStep tokamakMagField 0 tokamakStep (z n) (z (n + 1))) :
    ∀ n ≤ N, lorentzHamiltonian 0 (z n) = (1 / 2 : ℝ) * dotProduct v₀ v₀ := fun n hn ↦ by
  rw [cidgIIStep_trajectory_conserves_energy htraj n hn, hz₀, lorentzHamiltonian_zero]

/-- Exact multi-step kinetic energy conservation for `cidgCStep` on the tokamak field at step
`tokamakStep = π / 10` for both `tokamakTransitVel` and `tokamakBananaVel`. -/
theorem tokamak_cidgC_trajectory_conserves_energy :
    (∀ {z : ℕ → Fin 6 → ℝ} {N : ℕ},
      z 0 = phaseEquiv (tokamakInitPos, tokamakTransitVel) →
      (∀ n < N, cidgCStep tokamakMagField 0 tokamakStep (z n) (z (n + 1))) →
      ∀ n ≤ N, lorentzHamiltonian 0 (z n) =
        (1 / 2 : ℝ) * dotProduct tokamakTransitVel tokamakTransitVel) ∧
    (∀ {z : ℕ → Fin 6 → ℝ} {N : ℕ},
      z 0 = phaseEquiv (tokamakInitPos, tokamakBananaVel) →
      (∀ n < N, cidgCStep tokamakMagField 0 tokamakStep (z n) (z (n + 1))) →
      ∀ n ≤ N, lorentzHamiltonian 0 (z n) =
        (1 / 2 : ℝ) * dotProduct tokamakBananaVel tokamakBananaVel) :=
  ⟨fun hz₀ htraj n hn ↦ by
    rw [cidgCStep_trajectory_conserves_energy htraj n hn, hz₀, lorentzHamiltonian_zero],
   fun hz₀ htraj n hn ↦ by
    rw [cidgCStep_trajectory_conserves_energy htraj n hn, hz₀, lorentzHamiltonian_zero]⟩

/-- Unconditional iterate energy conservation for `cidgCFlow` on the tokamak field at
`tokamakStep = π / 10` for both transit and banana initial states. -/
theorem tokamak_cidgCFlow_iterate_conserves_energy (S : Set (Fin 6 → ℝ)) (k : ℕ) :
    lorentzHamiltonian 0
        ((cidgCFlow S tokamakMagField 0 tokamakStep)^[k]
          (phaseEquiv (tokamakInitPos, tokamakTransitVel))) =
      (1 / 2 : ℝ) * dotProduct tokamakTransitVel tokamakTransitVel ∧
    lorentzHamiltonian 0
        ((cidgCFlow S tokamakMagField 0 tokamakStep)^[k]
          (phaseEquiv (tokamakInitPos, tokamakBananaVel))) =
      (1 / 2 : ℝ) * dotProduct tokamakBananaVel tokamakBananaVel :=
  ⟨(cidgCFlow_iterate_conserves_energy S tokamakMagField 0 tokamakStep k _).trans
      (lorentzHamiltonian_zero tokamakInitPos tokamakTransitVel),
   (cidgCFlow_iterate_conserves_energy S tokamakMagField 0 tokamakStep k _).trans
      (lorentzHamiltonian_zero tokamakInitPos tokamakBananaVel)⟩

private lemma tokamak_ivp_and_cidgCFlow_of_vel {v₀ : Fin 3 → ℝ} (hv₀ : v₀ ≠ 0) :
    let z_init := phaseEquiv (tokamakInitPos, v₀)
    ∃ rad > 0, ∃ T_end > 0, ∃ h_lim > 0, h_lim ≤ T_end ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ q p : ℝ → Fin 3 → ℝ, let B_ball := Metric.closedBall z_init rad
        q 0 = tokamakInitPos ∧ p 0 = v₀ ∧
        Metric.closedBall tokamakInitPos rad ⊆ tokamakOffMagneticAxis ∧
        (∃ t ∈ Set.Icc 0 T_end, q t ≠ tokamakInitPos) ∧
        (∀ t ∈ Set.Icc (-T_end) T_end, q t ∈ offZAxis ∧ toroidalPoloidalRadius 1 (q t) ≠ 0 ∧
          tokamakMagFieldToroidal (q t) = tokamakMagField (q t) ∧ HasDerivAt q (p t) t ∧
          HasDerivAt p ((lorentzMagMatrix tokamakMagField (q t)).mulVec (p t)) t ∧
          lorentzHamiltonian 0 (phaseEquiv (q t, p t)) = (1 / 2 : ℝ) * dotProduct v₀ v₀ ∧
          tokamakCanonicalMom (q t) (p t) = tokamakCanonicalMom tokamakInitPos v₀) ∧
        (∀ h : ℝ, |h| ≤ h_lim →
          cidgIStep tokamakMagField 0 h z_init (cidgIFlow B_ball tokamakMagField 0 h z_init) ∧
          cidgIIStep tokamakMagField 0 h z_init (cidgIIFlow B_ball tokamakMagField 0 h z_init) ∧
          ‖cidgIFlow B_ball tokamakMagField 0 h z_init - phaseEquiv (q h, p h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow B_ball tokamakMagField 0 h z_init - phaseEquiv (q h, p h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep tokamakMagField 0 h z_init (cidgCFlow B_ball tokamakMagField 0 h z_init) ∧
          (∀ w' ∈ B_ball, ∀ z' ∈ B_ball, cidgIIStep tokamakMagField 0 (h / 2) z_init w' →
            cidgIStep tokamakMagField 0 (h / 2) w' z' →
              w' = cidgIIFlow B_ball tokamakMagField 0 (h / 2) z_init ∧
              z' = cidgCFlow B_ball tokamakMagField 0 h z_init) ∧
          cidgCFlow B_ball tokamakMagField 0 (-h)
            (cidgCFlow B_ball tokamakMagField 0 h z_init) = z_init ∧
          lorentzHamiltonian 0 (cidgCFlow B_ball tokamakMagField 0 h z_init) =
            (1 / 2 : ℝ) * dotProduct v₀ v₀ ∧
          ‖cidgCFlow B_ball tokamakMagField 0 h z_init - phaseEquiv (q h, p h)‖ ≤
            C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_lim, ∀ n : ℕ, (n : ℝ) * h ≤ T_end → ∀ k ≤ n,
          (cidgCFlow B_ball tokamakMagField 0 h)^[k] z_init ∈
            Metric.closedBall z_init (rad / 2) ∧
          ‖(cidgCFlow B_ball tokamakMagField 0 h)^[k] z_init -
              phaseEquiv (q (k * h), p (k * h))‖ ≤ C_glob * h ^ 2 ∧
          lorentzHamiltonian 0 ((cidgCFlow B_ball tokamakMagField 0 h)^[k] z_init) =
            (1 / 2 : ℝ) * dotProduct v₀ v₀) := by
  intro z_init
  have hB : ContDiffOn ℝ 2 tokamakMagField tokamakOffMagneticAxis :=
    (contDiffOn_tokamakMagField.of_le le_top).mono fun _ hx ↦ hx.1
  have hU : ContDiffOn ℝ 3 (0 : (Fin 3 → ℝ) → ℝ) tokamakOffMagneticAxis := contDiffOn_const
  obtain ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, hsol, hloc, hglob⟩ :=
    benchmark_ivp_and_cidgFlows isOpen_tokamakOffMagneticAxis hB hU
      tokamakInitPos_mem_tokamakOffMagneticAxis hv₀
  have hE0 : lorentzHamiltonian 0 z_init = (1 / 2 : ℝ) * dotProduct v₀ v₀ :=
    lorentzHamiltonian_zero tokamakInitPos v₀
  refine ⟨r, hr, T, hT, h_max, hh_max, hhT, C₁, hC₁, C_loc, hCloc, C_glob, hCglob,
    x, v, hx0, hv0, hr_sub, hne, fun t ht ↦ ?_, fun h hh ↦ ?_, fun h hh n hn k hk ↦ ?_⟩
  · obtain ⟨hxt, hxd, hvd⟩ := hsol t ht
    obtain ⟨hE, hp⟩ := tokamakField_conserves_energy_and_mom isPreconnected_Icc
      (fun τ hτ ↦ (hsol τ hτ).1.1) (fun τ hτ ↦ (hsol τ hτ).2.1.hasDerivWithinAt)
      (fun τ hτ ↦ (hsol τ hτ).2.2.hasDerivWithinAt) ht ⟨by linarith, hT.le⟩
    rw [hx0, hv0] at hE hp
    have hgrad0 : grad (0 : (Fin 3 → ℝ) → ℝ) (x t) = 0 := grad_const 0 (x t)
    have hvd' : HasDerivAt v ((lorentzMagMatrix tokamakMagField (x t)).mulVec (v t)) t := by
      simpa only [hgrad0, sub_zero] using hvd
    exact ⟨hxt.1, hxt.2, tokamakMagFieldToroidal_eq_tokamakMagField hxt.1 hxt.2,
      hxd, hvd', hE.trans hE0, hp⟩
  · obtain ⟨hf_st, _, ha_st, _, herrI, herrII, hc_st, hc_un, hc_sym, hc_en, herrC⟩ := hloc h hh
    exact ⟨hf_st, ha_st, herrI, herrII, hc_st, hc_un, hc_sym, hc_en.trans hE0, herrC⟩
  · obtain ⟨hball, herr, hen⟩ := hglob h hh n hn k hk
    exact ⟨hball, herr, hen.trans hE0⟩

/-- Tokamak transit-orbit IVP, invariants, and CIDG-C order-2 convergence: from
`(tokamakInitPos, tokamakTransitVel)`, there exists a non-constant smooth tokamak Lorentz trajectory
staying off both the $z$-axis and the magnetic axis, conserving kinetic energy and toroidal
canonical momentum `tokamakCanonicalMom`, with local unique solvability, time-symmetry, exact
energy preservation, $O(|h|^3)$ local error, and $O(h^2)$ global convergence of `cidgCFlow`. -/
theorem tokamakTransit_ivp_and_cidgCFlow_order_two :
    let z₀ := phaseEquiv (tokamakInitPos, tokamakTransitVel)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ, let S := Metric.closedBall z₀ r
        x 0 = tokamakInitPos ∧ v 0 = tokamakTransitVel ∧
        Metric.closedBall tokamakInitPos r ⊆ tokamakOffMagneticAxis ∧
        (∃ t ∈ Set.Icc 0 T, x t ≠ tokamakInitPos) ∧
        (∀ t ∈ Set.Icc (-T) T, x t ∈ offZAxis ∧ toroidalPoloidalRadius 1 (x t) ≠ 0 ∧
          tokamakMagFieldToroidal (x t) = tokamakMagField (x t) ∧ HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix tokamakMagField (x t)).mulVec (v t)) t ∧
          lorentzHamiltonian 0 (phaseEquiv (x t, v t)) =
            (1 / 2 : ℝ) * dotProduct tokamakTransitVel tokamakTransitVel ∧
          tokamakCanonicalMom (x t) (v t) =
            tokamakCanonicalMom tokamakInitPos tokamakTransitVel) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgIStep tokamakMagField 0 h z₀ (cidgIFlow S tokamakMagField 0 h z₀) ∧
          cidgIIStep tokamakMagField 0 h z₀ (cidgIIFlow S tokamakMagField 0 h z₀) ∧
          ‖cidgIFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep tokamakMagField 0 h z₀ (cidgCFlow S tokamakMagField 0 h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep tokamakMagField 0 (h / 2) z₀ w' →
            cidgIStep tokamakMagField 0 (h / 2) w' z' →
              w' = cidgIIFlow S tokamakMagField 0 (h / 2) z₀ ∧
              z' = cidgCFlow S tokamakMagField 0 h z₀) ∧
          cidgCFlow S tokamakMagField 0 (-h) (cidgCFlow S tokamakMagField 0 h z₀) = z₀ ∧
          lorentzHamiltonian 0 (cidgCFlow S tokamakMagField 0 h z₀) =
            (1 / 2 : ℝ) * dotProduct tokamakTransitVel tokamakTransitVel ∧
          ‖cidgCFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S tokamakMagField 0 h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S tokamakMagField 0 h)^[k] z₀ - phaseEquiv (x (k * h), v (k * h))‖ ≤
            C_glob * h ^ 2 ∧
          lorentzHamiltonian 0 ((cidgCFlow S tokamakMagField 0 h)^[k] z₀) =
            (1 / 2 : ℝ) * dotProduct tokamakTransitVel tokamakTransitVel) := by
  exact tokamak_ivp_and_cidgCFlow_of_vel tokamakTransitVel_ne_zero

/-- Tokamak banana-orbit IVP, invariants, and CIDG-C order-2 convergence: from
`(tokamakInitPos, tokamakBananaVel)`, there exists a non-constant smooth tokamak Lorentz trajectory
staying off both the $z$-axis and the magnetic axis, conserving kinetic energy and toroidal
canonical momentum `tokamakCanonicalMom`, with local unique solvability, time-symmetry, exact
energy preservation, $O(|h|^3)$ local error, and $O(h^2)$ global convergence of `cidgCFlow`. -/
theorem tokamakBanana_ivp_and_cidgCFlow_order_two :
    let z₀ := phaseEquiv (tokamakInitPos, tokamakBananaVel)
    ∃ r > 0, ∃ T > 0, ∃ h_max > 0, h_max ≤ T ∧ ∃ C₁ ≥ 0, ∃ C_loc ≥ 0, ∃ C_glob ≥ 0,
      ∃ x v : ℝ → Fin 3 → ℝ, let S := Metric.closedBall z₀ r
        x 0 = tokamakInitPos ∧ v 0 = tokamakBananaVel ∧
        Metric.closedBall tokamakInitPos r ⊆ tokamakOffMagneticAxis ∧
        (∃ t ∈ Set.Icc 0 T, x t ≠ tokamakInitPos) ∧
        (∀ t ∈ Set.Icc (-T) T, x t ∈ offZAxis ∧ toroidalPoloidalRadius 1 (x t) ≠ 0 ∧
          tokamakMagFieldToroidal (x t) = tokamakMagField (x t) ∧ HasDerivAt x (v t) t ∧
          HasDerivAt v ((lorentzMagMatrix tokamakMagField (x t)).mulVec (v t)) t ∧
          lorentzHamiltonian 0 (phaseEquiv (x t, v t)) =
            (1 / 2 : ℝ) * dotProduct tokamakBananaVel tokamakBananaVel ∧
          tokamakCanonicalMom (x t) (v t) =
            tokamakCanonicalMom tokamakInitPos tokamakBananaVel) ∧
        (∀ h : ℝ, |h| ≤ h_max →
          cidgIStep tokamakMagField 0 h z₀ (cidgIFlow S tokamakMagField 0 h z₀) ∧
          cidgIIStep tokamakMagField 0 h z₀ (cidgIIFlow S tokamakMagField 0 h z₀) ∧
          ‖cidgIFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          ‖cidgIIFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C₁ * h ^ 2 ∧
          cidgCStep tokamakMagField 0 h z₀ (cidgCFlow S tokamakMagField 0 h z₀) ∧
          (∀ w' ∈ S, ∀ z' ∈ S, cidgIIStep tokamakMagField 0 (h / 2) z₀ w' →
            cidgIStep tokamakMagField 0 (h / 2) w' z' →
              w' = cidgIIFlow S tokamakMagField 0 (h / 2) z₀ ∧
              z' = cidgCFlow S tokamakMagField 0 h z₀) ∧
          cidgCFlow S tokamakMagField 0 (-h) (cidgCFlow S tokamakMagField 0 h z₀) = z₀ ∧
          lorentzHamiltonian 0 (cidgCFlow S tokamakMagField 0 h z₀) =
            (1 / 2 : ℝ) * dotProduct tokamakBananaVel tokamakBananaVel ∧
          ‖cidgCFlow S tokamakMagField 0 h z₀ - phaseEquiv (x h, v h)‖ ≤ C_loc * |h| ^ 3) ∧
        (∀ h ∈ Set.Ioc 0 h_max, ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ k ≤ n,
          (cidgCFlow S tokamakMagField 0 h)^[k] z₀ ∈ Metric.closedBall z₀ (r / 2) ∧
          ‖(cidgCFlow S tokamakMagField 0 h)^[k] z₀ - phaseEquiv (x (k * h), v (k * h))‖ ≤
            C_glob * h ^ 2 ∧
          lorentzHamiltonian 0 ((cidgCFlow S tokamakMagField 0 h)^[k] z₀) =
            (1 / 2 : ℝ) * dotProduct tokamakBananaVel tokamakBananaVel) := by
  exact tokamak_ivp_and_cidgCFlow_of_vel tokamakBananaVel_ne_zero

end TokamakExperiment

end Papers.arxiv_2403_17322
