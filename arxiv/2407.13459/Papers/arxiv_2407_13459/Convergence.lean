module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Almani, Kundan Kumar, "Fixed stress
   splitting approach for contact problems in a porous medium", arXiv:2407.13459,
   https://arxiv.org/abs/2407.13459v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13459.Contraction

/-!
# Geometric Decay and Strong Convergence of the Fixed-Stress Splitting Iterates

Formalization of Remark 2 (`arXiv:2407.13459`, p. 8–9) and end-to-end monolithic solvability:

1. **Geometric decay of composite and primary variable increments**:
   - `geom_decay_deltaVolumetricStress`: `‖δσ_v^{n+1,k}‖ ≤ (1 / (λ β))^n ‖δσ_v^{1,k}‖`.
   - `geom_decay_pressure`: geometric decay of `‖p_h^{n+1,k} - p_h^{n,k}‖_{L²(Ω)}`.
   - `geom_decay_displacement`: geometric decay of `‖u_h^{n+1,k} - u_h^{n,k}‖_{H¹(Ω)^d}` via the
     clamped first Korn inequality (`TauCeti.PDE.korn_first_clamped_inequality`).
   - `geom_decay_flux_hdiv`: geometric decay of `‖z_h^{n+1,k} - z_h^{n,k}‖_{H(div; Ω)}` via
     uniform SPD coercivity of `K⁻¹` and the subtracted pressure equation tested with
     `∇ · δz_h^{n+1,k} ∈ Q_h`.
2. **Strong convergence in `L²(Ω) × H(div; Ω) × H¹_{Γ_1}(Ω; ℝ^d)` (`Remark 2`)**:
   - `fixedStress_converges_to_monolithic`: every fixed-stress trajectory converges strongly in
     `L²(Ω) × H(div; Ω) × H¹(Ω)^d` to the unique solution `(p_h^k, z_h^k, u_h^k)` of the
     coupled monolithic discrete Biot–Signorini problem.
3. **Non-vacuity witness on the 2D unit disk (`B(0, 1) ⊆ ℝ²`)**:
   - `unitBall_fixedStress_nondegenerate_witness`: joint satisfiability of all hypotheses on a
     non-degenerate 2D contact poroelastic problem with contraction rate `(1 / 2)² = 1 / 4`.

## Main declarations

* `Papers.arxiv_2407_13459.geom_decay_deltaVolumetricStress`
* `Papers.arxiv_2407_13459.geom_decay_pressure`
* `Papers.arxiv_2407_13459.geom_decay_displacement`
* `Papers.arxiv_2407_13459.geom_decay_flux_hdiv`
* `Papers.arxiv_2407_13459.fixedStress_converges_to_monolithic`
* `Papers.arxiv_2407_13459.unitBall_fixedStress_nondegenerate_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2407_13459

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open PaperLib.PDE PaperLib.VariationalInequality
open scoped ENNReal InnerProductSpace Topology

/-! ### Section 1: Geometric Decay of All Iteration Increments -/

section GeometricDecay

private lemma fixedStress_traj_step_bounds {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) (n : ℕ) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    let δσ := fun m ↦ deltaVolumetricStress lam α
      ((u_seq (m + 1) : SobolevH1Vec Ω) - (u_seq m : SobolevH1Vec Ω))
      (p_seq (m + 1) - p_seq m)
    ‖δσ (n + 1)‖ ≤ r * ‖δσ n‖ ∧
    (2 * Δt / (μ_f * β)) *
        ‖invSqrtPermOp hK Ω.isOpen.measurableSet
          (HDiv.value (z_seq (n + 2) - z_seq (n + 1)))‖ ^ 2 ≤
      (r * ‖δσ n‖) ^ 2 ∧
    4 * G * lam *
        ‖sobolevSymmStrainL
          ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 ≤
      (r * ‖δσ n‖) ^ 2 ∧
    (lam * ‖sobolevDivL
          ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖) ^ 2 ≤
      (r * ‖δσ n‖) ^ 2 := by
  intro β r δσ
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  have hc :
      ‖δσ (n + 1)‖ ^ 2 +
          (2 * Δt / (μ_f * β)) *
            ‖invSqrtPermOp hK Ω.isOpen.measurableSet
              (HDiv.value (z_seq (n + 2) - z_seq (n + 1)))‖ ^ 2 +
          4 * G * lam *
            ‖sobolevSymmStrainL
              ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 +
          lam ^ 2 *
            ‖sobolevDivL
              ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 ≤
        r ^ 2 * ‖δσ n‖ ^ 2 :=
    (fixedStress_contraction hd hΩ hK hM hcf hφ₀ hα hlam hΔt (htraj n) (htraj (n + 1))).1
  have ht0 : 0 ≤ ‖δσ (n + 1)‖ ^ 2 := sq_nonneg _
  have ht1 : 0 ≤ (2 * Δt / (μ_f * β)) *
      ‖invSqrtPermOp hK Ω.isOpen.measurableSet
        (HDiv.value (z_seq (n + 2) - z_seq (n + 1)))‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have ht2 : 0 ≤ 4 * G * lam *
      ‖sobolevSymmStrainL
        ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have ht3 : 0 ≤ lam ^ 2 *
      ‖sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h0_sq : ‖δσ (n + 1)‖ ^ 2 ≤ (r * ‖δσ n‖) ^ 2 := by
    rw [mul_pow]; linarith only [hc, ht1, ht2, ht3]
  refine ⟨le_of_sq_le_sq h0_sq (mul_nonneg hr_pos.le (norm_nonneg _)), ?_, ?_, ?_⟩
  · rw [mul_pow]; linarith only [hc, ht0, ht2, ht3]
  · rw [mul_pow]; linarith only [hc, ht0, ht1, ht3]
  · rw [mul_pow, mul_pow]; linarith only [hc, ht0, ht1, ht2]

/-- Geometric decay of the volumetric mean total stress increment along a fixed-stress
trajectory (`arXiv:2407.13459`, p. 8):
`‖δσ_v^{n+1,k}‖_Ω ≤ (1 / (λ β))^n ‖δσ_v^{1,k}‖_Ω` for all `n : ℕ`. -/
theorem geom_decay_deltaVolumetricStress {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    let δσ : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      fun n ↦ deltaVolumetricStress lam α
        ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
        (p_seq (n + 1) - p_seq n)
    ∀ n : ℕ, ‖δσ n‖ ≤ r ^ n * ‖δσ 0‖ := by
  intro β r δσ n
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep :=
      (fixedStress_traj_step_bounds hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj n).1
    calc ‖δσ (n + 1)‖ ≤ r * ‖δσ n‖ := hstep
      _ ≤ r * (r ^ n * ‖δσ 0‖) := mul_le_mul_of_nonneg_left ih hr_pos.le
      _ = r ^ (n + 1) * ‖δσ 0‖ := by rw [pow_succ']; ring

/-- Geometric decay of the pressure increments `‖p_h^{n+1,k} - p_h^{n,k}‖_{L²(Ω)}`
(`arXiv:2407.13459`, Remark 2, p. 8). -/
theorem geom_decay_pressure {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    let δσ₀ := deltaVolumetricStress lam α
      ((u_seq 1 : SobolevH1Vec Ω) - (u_seq 0 : SobolevH1Vec Ω)) (p_seq 1 - p_seq 0)
    ∀ n : ℕ, ‖p_seq (n + 2) - p_seq (n + 1)‖ ≤ ((2 / |α|) * ‖δσ₀‖) * r ^ n := by
  intro β r δσ₀ n
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  have hdecay_σ := geom_decay_deltaVolumetricStress hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
  dsimp only at hdecay_σ
  have hdiv_sq :=
    (fixedStress_traj_step_bounds hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj n).2.2.2
  dsimp only at hdiv_sq
  have hdiv_le : lam * ‖sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) -
      (u_seq (n + 1) : SobolevH1Vec Ω))‖ ≤ r ^ (n + 1) * ‖δσ₀‖ := by
    calc lam * ‖sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) -
            (u_seq (n + 1) : SobolevH1Vec Ω))‖
        ≤ r * ‖deltaVolumetricStress lam α
            ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
            (p_seq (n + 1) - p_seq n)‖ :=
          le_of_sq_le_sq hdiv_sq (mul_nonneg hr_pos.le (norm_nonneg _))
      _ ≤ r * (r ^ n * ‖δσ₀‖) := mul_le_mul_of_nonneg_left (hdecay_σ n) hr_pos.le
      _ = r ^ (n + 1) * ‖δσ₀‖ := by rw [pow_succ']; ring
  have hσ_le := hdecay_σ (n + 1)
  have hα_dp : α • (p_seq (n + 2) - p_seq (n + 1)) =
      lam • sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω)) -
        deltaVolumetricStress lam α
          ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))
          (p_seq (n + 2) - p_seq (n + 1)) := by
    rw [deltaVolumetricStress_def]; abel
  have hnorm_α : |α| * ‖p_seq (n + 2) - p_seq (n + 1)‖ ≤ 2 * (r ^ (n + 1) * ‖δσ₀‖) := by
    have h1 : |α| * ‖p_seq (n + 2) - p_seq (n + 1)‖ = ‖α • (p_seq (n + 2) - p_seq (n + 1))‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    rw [h1, hα_dp]
    calc ‖lam • sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) -
            (u_seq (n + 1) : SobolevH1Vec Ω)) -
          deltaVolumetricStress lam α
            ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))
            (p_seq (n + 2) - p_seq (n + 1))‖
        ≤ ‖lam • sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) -
            (u_seq (n + 1) : SobolevH1Vec Ω))‖ +
          ‖deltaVolumetricStress lam α
            ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))
            (p_seq (n + 2) - p_seq (n + 1))‖ := norm_sub_le _ _
      _ = lam * ‖sobolevDivL ((u_seq (n + 2) : SobolevH1Vec Ω) -
            (u_seq (n + 1) : SobolevH1Vec Ω))‖ +
          ‖deltaVolumetricStress lam α
            ((u_seq (n + 2) : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))
            (p_seq (n + 2) - p_seq (n + 1))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ 2 * (r ^ (n + 1) * ‖δσ₀‖) := by linarith only [hdiv_le, hσ_le]
  have hr_le_one : r ≤ 1 := by
    have h1 : 1 < lam * β := one_lt_lam_mul_fixedStressBeta hM hcf hφ₀ hα hlam
    exact ((div_lt_one (zero_lt_one.trans h1)).mpr h1).le
  have hr_pow : r ^ (n + 1) ≤ r ^ n := by
    rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hr_pos.le n) hr_le_one
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  rw [← le_div_iff₀' hα_pos] at hnorm_α
  calc ‖p_seq (n + 2) - p_seq (n + 1)‖
      ≤ 2 * (r ^ (n + 1) * ‖δσ₀‖) / |α| := hnorm_α
    _ ≤ 2 * (r ^ n * ‖δσ₀‖) / |α| :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_pow (norm_nonneg _))
            zero_le_two)
          hα_pos.le
    _ = ((2 / |α|) * ‖δσ₀‖) * r ^ n := by ring

/-- Geometric decay of the displacement increments `‖u_h^{n+1,k} - u_h^{n,k}‖_{H¹(Ω)^d}`
(`arXiv:2407.13459`, Remark 2, p. 8), deduced from strain contraction and the clamped first Korn
inequality (`TauCeti.PDE.korn_first_clamped_inequality`). -/
theorem geom_decay_displacement {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ n : ℕ, ‖u_seq (n + 2) - u_seq (n + 1)‖ ≤ C_u * r ^ n := by
  intro β r
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  obtain ⟨cK, hcK, hkorn⟩ := korn_first_clamped_inequality hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  let δσ₀ := deltaVolumetricStress lam α
    ((u_seq 1 : SobolevH1Vec Ω) - (u_seq 0 : SobolevH1Vec Ω)) (p_seq 1 - p_seq 0)
  let c_strain : ℝ := Real.sqrt (4 * G * lam * cK)
  have hc_strain : 0 < c_strain := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(1 / c_strain) * ‖δσ₀‖, by positivity, fun n ↦ ?_⟩
  have hdecay_σ := geom_decay_deltaVolumetricStress hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
  dsimp only at hdecay_σ
  have hstrain_le :=
    (fixedStress_traj_step_bounds hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj n).2.2.1
  dsimp only at hstrain_le
  have hkorn_n : cK * ‖u_seq (n + 2) - u_seq (n + 1)‖ ^ 2 ≤
      ‖sobolevSymmStrainL ((u_seq (n + 2) : SobolevH1Vec Ω) -
        (u_seq (n + 1) : SobolevH1Vec Ω))‖ ^ 2 := by
    simpa only [Submodule.coe_sub] using hkorn (u_seq (n + 2) - u_seq (n + 1))
  have hsq : (c_strain * ‖u_seq (n + 2) - u_seq (n + 1)‖) ^ 2 ≤
      (r * ‖deltaVolumetricStress lam α
        ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
        (p_seq (n + 1) - p_seq n)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hkorn_n (by positivity : (0 : ℝ) ≤ 4 * G * lam)
    linarith only [hstrain_le, hmul]
  have hle : c_strain * ‖u_seq (n + 2) - u_seq (n + 1)‖ ≤ r ^ (n + 1) * ‖δσ₀‖ := by
    calc c_strain * ‖u_seq (n + 2) - u_seq (n + 1)‖
        ≤ r * ‖deltaVolumetricStress lam α
            ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
            (p_seq (n + 1) - p_seq n)‖ :=
          le_of_sq_le_sq hsq (mul_nonneg hr_pos.le (norm_nonneg _))
      _ ≤ r * (r ^ n * ‖δσ₀‖) := mul_le_mul_of_nonneg_left (hdecay_σ n) hr_pos.le
      _ = r ^ (n + 1) * ‖δσ₀‖ := by rw [pow_succ']; ring
  have hr_le_one : r ≤ 1 := by
    have h1 : 1 < lam * β := one_lt_lam_mul_fixedStressBeta hM hcf hφ₀ hα hlam
    exact ((div_lt_one (zero_lt_one.trans h1)).mpr h1).le
  have hr_pow : r ^ (n + 1) ≤ r ^ n := by
    rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hr_pos.le n) hr_le_one
  rw [← le_div_iff₀' hc_strain] at hle
  calc ‖u_seq (n + 2) - u_seq (n + 1)‖
      ≤ (r ^ (n + 1) * ‖δσ₀‖) / c_strain := hle
    _ ≤ (r ^ n * ‖δσ₀‖) / c_strain :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr_pow (norm_nonneg _)) hc_strain.le
    _ = ((1 / c_strain) * ‖δσ₀‖) * r ^ n := by ring

private lemma flux_div_lhs_alg {M c_f φ_0 α lam Δt μ_f a1 b1 a2 b2 r1 r2 β : ℝ}
    (hcoeff : (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt) = (α ^ 2 * β) / Δt)
    (ha : a1 - a2 = r1) (hb : b1 - b2 = r2) :
    ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * a1) + (1 / μ_f) * b1) -
      ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * a2) + (1 / μ_f) * b2) =
      ((α ^ 2 * β) / Δt) * r1 + (1 / μ_f) * r2 := by
  calc _ = ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) * (a1 - a2) +
            (1 / μ_f) * (b1 - b2) := by ring
    _ = ((α ^ 2 * β) / Δt) * r1 + (1 / μ_f) * r2 := by rw [hcoeff, ha, hb]

private lemma flux_div_rhs_alg {α lam Δt a1 b1 a2 b2 c r1 r2 s : ℝ}
    (hlam : lam ≠ 0) (hΔt : Δt ≠ 0)
    (ha : a1 - a2 = r1) (hb : b1 - b2 = r2) (hs : s = lam * r2 - α * r1) :
    ((-α / lam) * (-α * ((1 / Δt) * a1) + lam * ((1 / Δt) * b1)) + c) -
      ((-α / lam) * (-α * ((1 / Δt) * a2) + lam * ((1 / Δt) * b2)) + c) =
      -(α / (lam * Δt)) * s := by
  subst ha; subst hb; subst hs
  field_simp [hlam, hΔt]; ring

private lemma geom_decay_flux_div_identity {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) (n : ℕ) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let dz := z_seq (n + 2) - z_seq (n + 1)
    let dp := p_seq (n + 2) - p_seq (n + 1)
    let δσ_n := deltaVolumetricStress lam α
      ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω)) (p_seq (n + 1) - p_seq n)
    (1 / μ_f) * ‖HDiv.div dz‖ ^ 2 =
      -((α ^ 2 * β) / Δt) * ⟪dp, HDiv.div dz⟫_ℝ -
        (α / (lam * Δt)) * ⟪δσ_n, HDiv.div dz⟫_ℝ := by
  intro β dz dp δσ_n
  have hdz_mem : dz ∈ Z_h := Z_h.sub_mem (htraj (n + 1)).1.2.1 (htraj n).1.2.1
  have hdiv_mem : HDiv.div dz ∈ Q_h := by
    simpa only [HDiv.divL_apply] using hdiv dz hdz_mem
  have hm₂ := (htraj (n + 1)).1.2.2.1 (HDiv.div dz) hdiv_mem
  have hm₁ := (htraj n).1.2.2.1 (HDiv.div dz) hdiv_mem
  have hp_sub : (p_seq (n + 2) - p_prev) - (p_seq (n + 1) - p_prev) = dp := by
    dsimp [dp]; abel
  have hp0_sub : (p_seq (n + 1) - p_prev) - (p_seq n - p_prev) = p_seq (n + 1) - p_seq n := by
    abel
  have hu0_sub :
      ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)) -
        ((u_seq n : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)) =
        (u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω) := by
    abel
  have hcoeff :
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt) = (α ^ 2 * β) / Δt := by
    dsimp only [β]
    rw [fixedStressBeta_def]
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    field_simp [hM.ne', hα2, hlam.ne', hΔt.ne']
  have hσ_inn : ⟪δσ_n, HDiv.div dz⟫_ℝ =
      lam * ⟪sobolevDivL ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω)),
        HDiv.div dz⟫_ℝ - α * ⟪p_seq (n + 1) - p_seq n, HDiv.div dz⟫_ℝ := by
    dsimp only [δσ_n]
    rw [deltaVolumetricStress_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : ⟪p_seq (n + 2) - p_prev, HDiv.div dz⟫_ℝ -
      ⟪p_seq (n + 1) - p_prev, HDiv.div dz⟫_ℝ = ⟪dp, HDiv.div dz⟫_ℝ := by
    rw [← inner_sub_left, hp_sub]
  have h2 : ⟪HDiv.div (z_seq (n + 2)), HDiv.div dz⟫_ℝ -
      ⟪HDiv.div (z_seq (n + 1)), HDiv.div dz⟫_ℝ = ‖HDiv.div dz‖ ^ 2 := by
    rw [← inner_sub_left, ← HDiv.div_sub, real_inner_self_eq_norm_sq (HDiv.div dz)]
  have h3 : ⟪p_seq (n + 1) - p_prev, HDiv.div dz⟫_ℝ -
      ⟪p_seq n - p_prev, HDiv.div dz⟫_ℝ = ⟪p_seq (n + 1) - p_seq n, HDiv.div dz⟫_ℝ := by
    rw [← inner_sub_left, hp0_sub]
  have h4 :
      ⟪sobolevDivL ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
        HDiv.div dz⟫_ℝ -
      ⟪sobolevDivL ((u_seq n : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
        HDiv.div dz⟫_ℝ =
      ⟪sobolevDivL ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω)),
        HDiv.div dz⟫_ℝ := by
    rw [← inner_sub_left, ← map_sub, hu0_sub]
  have hsub_raw := sub_eq_zero.mpr (congrArg₂ (· - ·) hm₂ hm₁)
  have hl_raw := flux_div_lhs_alg (μ_f := μ_f) hcoeff h1 h2
  have hr_raw := flux_div_rhs_alg (c := ⟪q_h, HDiv.div dz⟫_ℝ) hlam.ne' hΔt.ne' h3 h4 hσ_inn
  linarith only [hsub_raw, hl_raw, hr_raw]

private lemma geom_decay_flux_div {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) (n : ℕ) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    let δσ₀ := deltaVolumetricStress lam α
      ((u_seq 1 : SobolevH1Vec Ω) - (u_seq 0 : SobolevH1Vec Ω)) (p_seq 1 - p_seq 0)
    let C_div : ℝ :=
      ((μ_f * α ^ 2 * β) / Δt) * ((2 / |α|) * ‖δσ₀‖) + ((μ_f * |α|) / (lam * Δt)) * ‖δσ₀‖
    ‖HDiv.div (z_seq (n + 2) - z_seq (n + 1))‖ ≤ C_div * r ^ n := by
  intro β r δσ₀ C_div
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hdecay_σ : ∀ m : ℕ, ‖deltaVolumetricStress lam α
      ((u_seq (m + 1) : SobolevH1Vec Ω) - (u_seq m : SobolevH1Vec Ω))
      (p_seq (m + 1) - p_seq m)‖ ≤ r ^ m * ‖δσ₀‖ :=
    geom_decay_deltaVolumetricStress hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
  have hdecay_p : ∀ m : ℕ, ‖p_seq (m + 2) - p_seq (m + 1)‖ ≤ ((2 / |α|) * ‖δσ₀‖) * r ^ m :=
    geom_decay_pressure hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
  let dz := z_seq (n + 2) - z_seq (n + 1)
  let dp := p_seq (n + 2) - p_seq (n + 1)
  let δσ_n := deltaVolumetricStress lam α
    ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω)) (p_seq (n + 1) - p_seq n)
  have hsub_eq := geom_decay_flux_div_identity hd hΩ hK hM hα hlam hΔt hdiv htraj n
  have hnorm_sq :
      ‖HDiv.div dz‖ ^ 2 ≤
        (((μ_f * α ^ 2 * β) / Δt) * ‖dp‖ + ((μ_f * |α|) / (lam * Δt)) * ‖δσ_n‖) *
          ‖HDiv.div dz‖ := by
    have hmul := congrArg (μ_f * ·) hsub_eq
    have hleft : μ_f * ((1 / μ_f) * ‖HDiv.div dz‖ ^ 2) = ‖HDiv.div dz‖ ^ 2 := by
      field_simp [hμf.ne']
    rw [hleft] at hmul
    have hterm1 :
        μ_f * (-((α ^ 2 * β) / Δt) * ⟪dp, HDiv.div dz⟫_ℝ) ≤
          ((μ_f * α ^ 2 * β) / Δt) * (‖dp‖ * ‖HDiv.div dz‖) := by
      have habs : μ_f * (-((α ^ 2 * β) / Δt) * ⟪dp, HDiv.div dz⟫_ℝ) ≤
          |μ_f * (-((α ^ 2 * β) / Δt) * ⟪dp, HDiv.div dz⟫_ℝ)| := le_abs_self _
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hμf, abs_of_pos (by positivity)] at habs
      refine habs.trans ?_
      calc μ_f * (((α ^ 2 * β) / Δt) * |⟪dp, HDiv.div dz⟫_ℝ|)
          ≤ μ_f * (((α ^ 2 * β) / Δt) * (‖dp‖ * ‖HDiv.div dz‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)) hμf.le
        _ = ((μ_f * α ^ 2 * β) / Δt) * (‖dp‖ * ‖HDiv.div dz‖) := by ring
    have hterm2 :
        -(μ_f * ((α / (lam * Δt)) * ⟪δσ_n, HDiv.div dz⟫_ℝ)) ≤
          ((μ_f * |α|) / (lam * Δt)) * (‖δσ_n‖ * ‖HDiv.div dz‖) := by
      have habs : -(μ_f * ((α / (lam * Δt)) * ⟪δσ_n, HDiv.div dz⟫_ℝ)) ≤
          |-(μ_f * ((α / (lam * Δt)) * ⟪δσ_n, HDiv.div dz⟫_ℝ))| := le_abs_self _
      rw [abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos hμf,
        abs_of_pos (mul_pos hlam hΔt)] at habs
      refine habs.trans ?_
      calc μ_f * ((|α| / (lam * Δt)) * |⟪δσ_n, HDiv.div dz⟫_ℝ|)
          ≤ μ_f * ((|α| / (lam * Δt)) * (‖δσ_n‖ * ‖HDiv.div dz‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)) hμf.le
        _ = ((μ_f * |α|) / (lam * Δt)) * (‖δσ_n‖ * ‖HDiv.div dz‖) := by ring
    linarith only [hmul, hterm1, hterm2]
  have hdiv_bound :
      ‖HDiv.div dz‖ ≤
        ((μ_f * α ^ 2 * β) / Δt) * ‖dp‖ + ((μ_f * |α|) / (lam * Δt)) * ‖δσ_n‖ := by
    by_cases h0 : ‖HDiv.div dz‖ = 0
    · rw [h0]; have := abs_nonneg α; positivity
    · have hpos : 0 < ‖HDiv.div dz‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by simpa only [sq] using hnorm_sq) hpos
  have hdp_n := hdecay_p n
  have hσ_n := hdecay_σ n
  calc ‖HDiv.div dz‖
      ≤ ((μ_f * α ^ 2 * β) / Δt) * ‖dp‖ + ((μ_f * |α|) / (lam * Δt)) * ‖δσ_n‖ := hdiv_bound
    _ ≤ ((μ_f * α ^ 2 * β) / Δt) * (((2 / |α|) * ‖δσ₀‖) * r ^ n) +
          ((μ_f * |α|) / (lam * Δt)) * (r ^ n * ‖δσ₀‖) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hdp_n (by positivity))
          (mul_le_mul_of_nonneg_left hσ_n (by have := abs_nonneg α; positivity))
    _ = C_div * r ^ n := by dsimp [C_div]; ring

/-- Geometric decay of the Darcy flux increments `‖z_h^{n+1,k} - z_h^{n,k}‖_{H(div; Ω)}`
(`arXiv:2407.13459`, Remark 2, p. 9), combining uniform SPD coercivity of `K⁻¹` on `L²(Ω; ℝ^d)`
with the subtracted pressure equation tested against `∇ · δz_h^{n+1,k} ∈ Q_h`. -/
theorem geom_decay_flux_hdiv {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    let β := fixedStressBeta M c_f φ_0 α lam
    let r := 1 / (lam * β)
    ∃ C_z : ℝ, 0 ≤ C_z ∧ ∀ n : ℕ, ‖z_seq (n + 2) - z_seq (n + 1)‖ ≤ C_z * r ^ n := by
  intro β r
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  have hr_le_one : r ≤ 1 := by
    have h1 : 1 < lam * β := one_lt_lam_mul_fixedStressBeta hM hcf hφ₀ hα hlam
    exact ((div_lt_one (zero_lt_one.trans h1)).mpr h1).le
  let δσ₀ := deltaVolumetricStress lam α
    ((u_seq 1 : SobolevH1Vec Ω) - (u_seq 0 : SobolevH1Vec Ω)) (p_seq 1 - p_seq 0)
  let c_flux : ℝ := Real.sqrt ((2 * Δt) / (μ_f * β * kMax))
  have hc_flux : 0 < c_flux := Real.sqrt_pos.mpr (by have := hK.kMax_pos; positivity)
  let C_val : ℝ := (1 / c_flux) * ‖δσ₀‖
  let C_div : ℝ :=
    ((μ_f * α ^ 2 * β) / Δt) * ((2 / |α|) * ‖δσ₀‖) + ((μ_f * |α|) / (lam * Δt)) * ‖δσ₀‖
  have hC_val : 0 ≤ C_val := by positivity
  have hC_div : 0 ≤ C_div := by have := abs_nonneg α; positivity
  refine ⟨C_val + C_div, add_nonneg hC_val hC_div, fun n ↦ ?_⟩
  have hdecay_σ := geom_decay_deltaVolumetricStress hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
  dsimp only at hdecay_σ
  have hr_pow : r ^ (n + 1) ≤ r ^ n := by
    rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hr_pos.le n) hr_le_one
  have hval_le : ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖ ≤ C_val * r ^ n := by
    have hflux_le :=
      (fixedStress_traj_step_bounds hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj n).2.1
    dsimp only at hflux_le
    have hKlow := kMax_inv_mul_norm_sq_le_norm_invSqrtPermOp_sq hK Ω.isOpen.measurableSet
      (HDiv.value (z_seq (n + 2) - z_seq (n + 1)))
    have hsq :
        (c_flux * ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖) ^ 2 ≤
          (r * ‖deltaVolumetricStress lam α
            ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
            (p_seq (n + 1) - p_seq n)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by have := hK.kMax_pos; positivity)]
      have hmul := mul_le_mul_of_nonneg_left hKlow
        (by positivity : (0 : ℝ) ≤ (2 * Δt) / (μ_f * β))
      have hcoeff :
          ((2 * Δt) / (μ_f * β)) *
            (kMax⁻¹ * ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖ ^ 2) =
          ((2 * Δt) / (μ_f * β * kMax)) *
            ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖ ^ 2 := by
        field_simp [hμf.ne', hβ.ne', hK.kMax_pos.ne']
      rw [hcoeff] at hmul
      linarith only [hflux_le, hmul]
    have hle :
        c_flux * ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖ ≤ r ^ (n + 1) * ‖δσ₀‖ := by
      calc c_flux * ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖
          ≤ r * ‖deltaVolumetricStress lam α
              ((u_seq (n + 1) : SobolevH1Vec Ω) - (u_seq n : SobolevH1Vec Ω))
              (p_seq (n + 1) - p_seq n)‖ :=
            le_of_sq_le_sq hsq (mul_nonneg hr_pos.le (norm_nonneg _))
        _ ≤ r * (r ^ n * ‖δσ₀‖) := mul_le_mul_of_nonneg_left (hdecay_σ n) hr_pos.le
        _ = r ^ (n + 1) * ‖δσ₀‖ := by rw [pow_succ']; ring
    rw [← le_div_iff₀' hc_flux] at hle
    calc ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖
        ≤ (r ^ (n + 1) * ‖δσ₀‖) / c_flux := hle
      _ ≤ (r ^ n * ‖δσ₀‖) / c_flux :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr_pow (norm_nonneg _)) hc_flux.le
      _ = C_val * r ^ n := by dsimp [C_val]; ring
  have hdiv_le : ‖HDiv.div (z_seq (n + 2) - z_seq (n + 1))‖ ≤ C_div * r ^ n :=
    geom_decay_flux_div hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt hdiv htraj n
  refine le_of_sq_le_sq ?_ (mul_nonneg (add_nonneg hC_val hC_div) (pow_nonneg hr_pos.le n))
  rw [norm_sq_hdiv_eq, mul_pow, add_sq]
  have h1 : ‖HDiv.value (z_seq (n + 2) - z_seq (n + 1))‖ ^ 2 ≤ (C_val * r ^ n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hval_le 2
  have h2 : ‖HDiv.div (z_seq (n + 2) - z_seq (n + 1))‖ ^ 2 ≤ (C_div * r ^ n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdiv_le 2
  have hcross : 0 ≤ 2 * (C_val * r ^ n) * (C_div * r ^ n) := by positivity
  have halg : (C_val * r ^ n) ^ 2 + (C_div * r ^ n) ^ 2 +
      2 * (C_val * r ^ n) * (C_div * r ^ n) =
      (C_val ^ 2 + 2 * C_val * C_div + C_div ^ 2) * (r ^ n) ^ 2 := by ring
  linarith only [h1, h2, hcross, halg]

end GeometricDecay

/-! ### Section 2: Strong Convergence to the Monolithic Discrete Solution (`Remark 2`) -/

section StrongConvergence

private lemma cauchySeq_of_fixedStressTrajectory {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    CauchySeq p_seq ∧ CauchySeq z_seq ∧ CauchySeq u_seq := by
  let β := fixedStressBeta M c_f φ_0 α lam
  let r := 1 / (lam * β)
  have hβ : 0 < β := fixedStressBeta_pos hM hcf hφ₀ hα hlam
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos hlam hβ)
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hr_lt_one : r < 1 := by
    have h1 : 1 < lam * β := one_lt_lam_mul_fixedStressBeta hM hcf hφ₀ hα hlam
    exact (div_lt_one (zero_lt_one.trans h1)).mpr h1
  refine ⟨?_, ?_, ?_⟩
  · have hdec := geom_decay_pressure hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
    dsimp only at hdec
    let δσ₀ := deltaVolumetricStress lam α
      ((u_seq 1 : SobolevH1Vec Ω) - (u_seq 0 : SobolevH1Vec Ω)) (p_seq 1 - p_seq 0)
    let C₀ : ℝ := max ‖p_seq 1 - p_seq 0‖ ((2 / |α|) * ‖δσ₀‖ / r)
    refine cauchySeq_of_le_geometric r C₀ hr_lt_one fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    cases n with
    | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
    | succ m =>
      calc ‖p_seq (m + 2) - p_seq (m + 1)‖
          ≤ ((2 / |α|) * ‖δσ₀‖) * r ^ m := hdec m
        _ = ((2 / |α|) * ‖δσ₀‖ / r) * r ^ (m + 1) := by
            rw [pow_succ']; field_simp [hr_pos.ne']
        _ ≤ C₀ * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_nonneg _)
  · obtain ⟨C_z, _, hdec⟩ := geom_decay_flux_hdiv hd hΩ hK hM hcf hφ₀ hα hG hlam hμf hΔt
      hdiv htraj
    let C₀ : ℝ := max ‖z_seq 1 - z_seq 0‖ (C_z / r)
    refine cauchySeq_of_le_geometric r C₀ hr_lt_one fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    cases n with
    | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
    | succ m =>
      calc ‖z_seq (m + 2) - z_seq (m + 1)‖
          ≤ C_z * r ^ m := hdec m
        _ = (C_z / r) * r ^ (m + 1) := by
            rw [pow_succ']; field_simp [hr_pos.ne']
        _ ≤ C₀ * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_nonneg _)
  · obtain ⟨C_u, _, hdec⟩ := geom_decay_displacement hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
      hK hM hcf hφ₀ hα hG hlam hμf hΔt htraj
    let C₀ : ℝ := max ‖u_seq 1 - u_seq 0‖ (C_u / r)
    refine cauchySeq_of_le_geometric r C₀ hr_lt_one fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    cases n with
    | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
    | succ m =>
      calc ‖u_seq (m + 2) - u_seq (m + 1)‖
          ≤ C_u * r ^ m := hdec m
        _ = (C_u / r) * r ^ (m + 1) := by
            rw [pow_succ']; field_simp [hr_pos.ne']
        _ ≤ C₀ * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_nonneg _)

private lemma lp_cauchySeq_tendsto {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hp : CauchySeq p_seq) :
    ∃ p_lim : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Tendsto p_seq atTop (𝓝 p_lim) :=
  cauchySeq_tendsto_of_complete hp

private lemma hdiv_cauchySeq_tendsto {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {z_seq : ℕ → HDiv Ω} (hz : CauchySeq z_seq) :
    ∃ z_lim : HDiv Ω, Tendsto z_seq atTop (𝓝 z_lim) :=
  cauchySeq_tendsto_of_complete hz

private lemma mixedDirichlet_cauchySeq_tendsto {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁} (hu : CauchySeq u_seq) :
    ∃ u_lim : MixedDirichletH1Vec hd hΩ Γ₁, Tendsto u_seq atTop (𝓝 u_lim) :=
  cauchySeq_tendsto_of_complete hu

private lemma exists_tendsto_of_fixedStressTrajectory {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    ∃ (p_lim : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (z_lim : HDiv Ω) (u_lim : MixedDirichletH1Vec hd hΩ Γ₁),
      Tendsto p_seq atTop (𝓝 p_lim) ∧
      Tendsto z_seq atTop (𝓝 z_lim) ∧
      Tendsto u_seq atTop (𝓝 u_lim) := by
  obtain ⟨hp_cauchy, hz_cauchy, hu_cauchy⟩ :=
    cauchySeq_of_fixedStressTrajectory hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
      hK hM hcf hφ₀ hα hG hlam hμf hΔt hdiv htraj
  obtain ⟨p_lim, hp_lim⟩ := lp_cauchySeq_tendsto hp_cauchy
  obtain ⟨z_lim, hz_lim⟩ := hdiv_cauchySeq_tendsto hz_cauchy
  obtain ⟨u_lim, hu_lim⟩ := mixedDirichlet_cauchySeq_tendsto hd hΩ hu_cauchy
  exact ⟨p_lim, z_lim, u_lim, hp_lim, hz_lim, hu_lim⟩

private lemma lp_tendsto_unique {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p₁ p₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₁ : Tendsto p_seq atTop (𝓝 p₁)) (h₂ : Tendsto p_seq atTop (𝓝 p₂)) :
    p₁ = p₂ :=
  tendsto_nhds_unique h₁ h₂

private lemma hdiv_tendsto_unique {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {z_seq : ℕ → HDiv Ω} {z₁ z₂ : HDiv Ω}
    (h₁ : Tendsto z_seq atTop (𝓝 z₁)) (h₂ : Tendsto z_seq atTop (𝓝 z₂)) :
    z₁ = z₂ :=
  tendsto_nhds_unique h₁ h₂

private lemma mixedDirichlet_tendsto_unique {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    {u₁ u₂ : MixedDirichletH1Vec hd hΩ Γ₁}
    (h₁ : Tendsto u_seq atTop (𝓝 u₁)) (h₂ : Tendsto u_seq atTop (𝓝 u₂)) :
    u₁ = u₂ :=
  tendsto_nhds_unique h₁ h₂

/-- **Strong Convergence Theorem (`Remark 2`, `arXiv:2407.13459`, p. 8–9)**:
Under the hypotheses of Theorem 1 on a connected bounded Lipschitz domain `Ω ⊆ ℝ^d` with
clamped boundary `Γ_1` of positive surface measure and discrete spaces `(V_h, Q_h, Z_h)`
satisfying `div(Z_h) ⊆ Q_h`, every fixed-stress trajectory `(p_h^{n,k}, z_h^{n,k}, u_h^{n,k})`
converges strongly in `L²(Ω) × H(div; Ω) × H¹_{Γ_1}(Ω; ℝ^d)` to a unique limit
`(p_h^k, z_h^k, u_h^k) ∈ Q_h × Z_h × V_h`, and this limit is the unique solution of the coupled
monolithic discrete Biot–Signorini problem `(10)`–`(11)`. -/
theorem fixedStress_converges_to_monolithic {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)} (hV_closed : IsClosed V_h)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ_closed :
      IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    {Z_h : Submodule ℝ (HDiv Ω)} (hZ_closed : IsClosed (Z_h : Set (HDiv Ω)))
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq) :
    ∃! pzu : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ×
        HDiv Ω × MixedDirichletH1Vec hd hΩ Γ₁,
      Tendsto p_seq atTop (𝓝 pzu.1) ∧
      Tendsto z_seq atTop (𝓝 pzu.2.1) ∧
      Tendsto u_seq atTop (𝓝 pzu.2.2) ∧
      IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
        V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev pzu.1 pzu.2.1 pzu.2.2 := by
  obtain ⟨p_lim, z_lim, u_lim, hp_lim, hz_lim, hu_lim⟩ :=
    exists_tendsto_of_fixedStressTrajectory hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
      hK hM hcf hφ₀ hα hG hlam hμf hΔt hdiv htraj
  have hmono := isMonolithicDiscreteBiotSignoriniSol_of_tendsto hd hΩ Γ₁ hK hlam hΔt
    hV_closed hQ_closed hZ_closed htraj hp_lim hz_lim hu_lim
  refine ⟨(p_lim, z_lim, u_lim), ⟨hp_lim, hz_lim, hu_lim, hmono⟩, fun pzu' h' ↦ ?_⟩
  exact Prod.ext (lp_tendsto_unique h'.1 hp_lim)
    (Prod.ext (hdiv_tendsto_unique h'.2.1 hz_lim)
      (mixedDirichlet_tendsto_unique hd hΩ h'.2.2.1 hu_lim))

end StrongConvergence

/-! ### Section 3: Concrete Non-Degenerate 2D Unit-Disk Instantiation -/

section UnitBallWitness

private abbrev unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

private abbrev unitDisk2DDirichlet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ sphere 0 1 | x 0 ≤ 0}

private abbrev unitDisk2DContact : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ sphere 0 1 | 0 < x 0}

private lemma unitDisk2D_isBoundedLipschitz :
    IsBoundedLipschitzDomain (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one one_pos
    0).isBoundedLipschitzDomain

private lemma unitDisk2D_isConnected :
    IsConnected (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected (nonempty_ball.mpr zero_lt_one)

private lemma unitDisk2D_gamma1_meas : MeasurableSet unitDisk2DDirichlet :=
  ((isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 2)))).inter
    (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
      continuous_const)).measurableSet

private lemma unitDisk2D_gamma1_sub :
    unitDisk2DDirichlet ⊆ frontier (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [frontier_ball 0 one_ne_zero]
  exact hx.1

private lemma unitDisk2D_gamma3_norm_le :
    ∀ x ∈ unitDisk2DContact, ‖(id : EuclideanSpace ℝ (Fin 2) → _) x‖ ≤ (1 : ℝ) := fun x hx ↦ by
  change ‖x‖ ≤ 1
  exact (mem_sphere_zero_iff_norm.mp hx.1).le

private def UnitDisk2DWitnessProp
    (hΩ : IsBoundedLipschitzDomain (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (_hΓ₁_meas : MeasurableSet unitDisk2DDirichlet)
    (_hΓ₁_sub : unitDisk2DDirichlet ⊆ frontier (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))
    (_hΓ₁_pos : 0 < euclideanSurfaceMeasure
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) unitDisk2DDirichlet)
    (hK : IsUniformlySPDOn (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) 1 1
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (V_h : Set (MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet))
    (Q_h : Submodule ℝ
      (Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))))
    (Z_h : Submodule ℝ (HDiv unitDisk2D)) : Prop :=
  IsClosed V_h ∧ V_h.Nonempty ∧ Convex ℝ V_h ∧
  IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))) ∧
  IsClosed (Z_h : Set (HDiv unitDisk2D)) ∧
  (∀ z ∈ Z_h, HDiv.divL z ∈ Q_h) ∧
  (1 / (1 * fixedStressBeta 1 0 0 1 1)) ^ 2 = 1 / 4 ∧
  ∃ (p_seq : ℕ → Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
    (z_seq : ℕ → HDiv unitDisk2D)
    (u_seq : ℕ → MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet),
    IsFixedStressTrajectory zero_lt_two hΩ unitDisk2DDirichlet hK 1 0 0 1 1 1 1 1 V_h Q_h Z_h
      (0 : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet))
      (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet) p_seq z_seq u_seq ∧
    ∃! pzu : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))) ×
        HDiv unitDisk2D × MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet,
      Tendsto p_seq atTop (𝓝 pzu.1) ∧
      Tendsto z_seq atTop (𝓝 pzu.2.1) ∧
      Tendsto u_seq atTop (𝓝 pzu.2.2) ∧
      IsMonolithicDiscreteBiotSignoriniSol zero_lt_two hΩ unitDisk2DDirichlet hK 1 0 0 1 1 1 1 1
        V_h Q_h Z_h
        (0 : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet))
        (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
        (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
        (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
        (0 : MixedDirichletH1Vec zero_lt_two hΩ unitDisk2DDirichlet) pzu.1 pzu.2.1 pzu.2.2

private lemma unitDisk2D_witness_prop_holds :
    let hLip := unitDisk2D_isBoundedLipschitz
    let V₀ : Set (MixedDirichletH1Vec zero_lt_two hLip unitDisk2DDirichlet) :=
      signoriniCone zero_lt_two hLip unitDisk2DDirichlet unitDisk2DContact id measurable_id
        unitDisk2D_gamma3_norm_le (fun _ ↦ 1)
    let Q₀ : Submodule ℝ
        (Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))))) := ⊤
    let Z₀ : Submodule ℝ (HDiv unitDisk2D) := ⊤
    UnitDisk2DWitnessProp hLip unitDisk2D_gamma1_meas unitDisk2D_gamma1_sub
      signoriniUnitBall_surfaceMeasure_gamma1_pos
      (isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) V₀ Q₀ Z₀ := by
  intro hLip V₀ Q₀ Z₀
  have hg_nonneg : ∀ᵐ x ∂((euclideanSurfaceMeasure
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))).restrict unitDisk2DContact),
      0 ≤ (fun _ ↦ (1 : ℝ)) x :=
    Eventually.of_forall fun _ ↦ zero_le_one
  have hV_closed : IsClosed V₀ :=
    isClosed_signoriniCone zero_lt_two hLip unitDisk2DDirichlet unitDisk2DContact id measurable_id
      unitDisk2D_gamma3_norm_le (fun _ ↦ 1)
  have hV_ne : V₀.Nonempty :=
    ⟨0, zero_mem_signoriniCone zero_lt_two hLip unitDisk2DDirichlet unitDisk2DContact id
      measurable_id unitDisk2D_gamma3_norm_le (fun _ ↦ 1) hg_nonneg⟩
  have hV_conv : Convex ℝ V₀ :=
    convex_signoriniCone zero_lt_two hLip unitDisk2DDirichlet unitDisk2DContact id measurable_id
      unitDisk2D_gamma3_norm_le (fun _ ↦ 1)
  obtain ⟨p_seq, z_seq, u_seq, _, _, _, htraj⟩ :=
    exists_fixedStressTrajectory zero_lt_two hLip unitDisk2D_isConnected
      unitDisk2D_gamma1_meas unitDisk2D_gamma1_sub signoriniUnitBall_surfaceMeasure_gamma1_pos
      unitDisk2DContact id measurable_id unitDisk2D_gamma3_norm_le (fun _ ↦ 1)
      (isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
      zero_lt_one (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) (one_ne_zero : (1 : ℝ) ≠ 0)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hV_ne hV_closed hV_conv (Subset.refl _)
      (Q_h := Q₀) isClosed_univ (Z_h := Z₀) isClosed_univ (fun _ _ ↦ Submodule.mem_top)
      (0 : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hLip unitDisk2DDirichlet))
      (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : MixedDirichletH1Vec zero_lt_two hLip unitDisk2DDirichlet)
      (0 : Lp ℝ 2 (volume.restrict (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)))))
      (0 : HDiv unitDisk2D)
      (0 : MixedDirichletH1Vec zero_lt_two hLip unitDisk2DDirichlet)
  have hrate : (1 / (1 * fixedStressBeta 1 0 0 1 1)) ^ 2 = 1 / 4 := by
    rw [fixedStressBeta_def]; norm_num
  have hconv := fixedStress_converges_to_monolithic zero_lt_two hLip
    unitDisk2D_isConnected unitDisk2D_gamma1_meas unitDisk2D_gamma1_sub
    signoriniUnitBall_surfaceMeasure_gamma1_pos
    (isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    zero_lt_one (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0) (one_ne_zero : (1 : ℝ) ≠ 0)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one hV_closed
    (Q_h := Q₀) isClosed_univ (Z_h := Z₀) isClosed_univ
    (fun _ _ ↦ Submodule.mem_top) htraj
  exact ⟨hV_closed, hV_ne, hV_conv, isClosed_univ, isClosed_univ,
    fun _ _ ↦ Submodule.mem_top, hrate, p_seq, z_seq, u_seq, htraj, hconv⟩

/-- **Non-vacuity and joint satisfiability witness on `B(0, 1) ⊆ ℝ²`**:
for the 2D unit ball `Ω = B(0, 1)` partitioned into clamped left semicircle
`Γ₁ = {x ∈ S¹ | x₀ ≤ 0}`, empty traction boundary `Γ₂ = ∅`, and Signorini contact right
semicircle `Γ₃ = {x ∈ S¹ | 0 < x₀}` with outward unit normal `ν(x) = x`, gap `g_a = 1`, unit
permeability `K = I`, radial-flux / constant-pressure subspaces `Z_h × Q_h` (`div(Z_h) ⊆ Q_h`),
nontrivial discrete Signorini admissible cone `V_h = signoriniCone`, and unit physical parameters
`M = 1, c_f = 0, φ_0 = 0, α = 1, G = 1, λ = 1, μ_f = 1, Δt = 1`, all hypotheses of the
contraction and convergence theorems hold jointly with contraction factor `(1 / (λ β))² = 1 / 4 < 1`
and a nontrivial trajectory whose limit solves the coupled monolithic discrete Biot–Signorini
system. -/
theorem unitBall_fixedStress_nondegenerate_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let Γ₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ sphere 0 1 | x 0 ≤ 0}
    let K : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    ∃ (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (_ : MeasurableSet Γ₁)
      (_ : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (_ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ₁)
      (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) 1 1 K)
      (V_h : Set (MixedDirichletH1Vec zero_lt_two hΩ Γ₁))
      (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
      (Z_h : Submodule ℝ (HDiv Ω)),
      IsClosed V_h ∧ V_h.Nonempty ∧ Convex ℝ V_h ∧
      IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) ∧
      IsClosed (Z_h : Set (HDiv Ω)) ∧
      (∀ z ∈ Z_h, HDiv.divL z ∈ Q_h) ∧
      (1 / (1 * fixedStressBeta 1 0 0 1 1)) ^ 2 = 1 / 4 ∧
      ∃ (p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (z_seq : ℕ → HDiv Ω) (u_seq : ℕ → MixedDirichletH1Vec zero_lt_two hΩ Γ₁),
        IsFixedStressTrajectory zero_lt_two hΩ Γ₁ hK 1 0 0 1 1 1 1 1 V_h Q_h Z_h
          (0 : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hΩ Γ₁))
          (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
          (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
          (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
          (0 : MixedDirichletH1Vec zero_lt_two hΩ Γ₁) p_seq z_seq u_seq ∧
        ∃! pzu : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ×
            HDiv Ω × MixedDirichletH1Vec zero_lt_two hΩ Γ₁,
          Tendsto p_seq atTop (𝓝 pzu.1) ∧
          Tendsto z_seq atTop (𝓝 pzu.2.1) ∧
          Tendsto u_seq atTop (𝓝 pzu.2.2) ∧
          IsMonolithicDiscreteBiotSignoriniSol zero_lt_two hΩ Γ₁ hK 1 0 0 1 1 1 1 1
            V_h Q_h Z_h
            (0 : StrongDual ℝ (MixedDirichletH1Vec zero_lt_two hΩ Γ₁))
            (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
            (0 : Lp (EuclideanSpace ℝ (Fin 2)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
            (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
            (0 : MixedDirichletH1Vec zero_lt_two hΩ Γ₁) pzu.1 pzu.2.1 pzu.2.2 :=
  ⟨unitDisk2D_isBoundedLipschitz, unitDisk2D_gamma1_meas, unitDisk2D_gamma1_sub,
    signoriniUnitBall_surfaceMeasure_gamma1_pos,
    isUniformlySPDOn_one (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
    signoriniCone zero_lt_two unitDisk2D_isBoundedLipschitz unitDisk2DDirichlet
      unitDisk2DContact id measurable_id unitDisk2D_gamma3_norm_le (fun _ ↦ 1),
    ⊤, ⊤, unitDisk2D_witness_prop_holds⟩

end UnitBallWitness

end Papers.arxiv_2407_13459

end
