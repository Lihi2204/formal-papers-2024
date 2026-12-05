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

public import Papers.arxiv_2407_13459.Model

/-!
# Fixed-Stress Iterative Splitting Scheme: Well-Posedness and Consistency

Formalization of Section 2.2 and the limit-consistency argument (`arXiv:2407.13459`, p. 6 and
Remark 2):

1. **Two-step fixed-stress splitting operator**:
   - Step (a) (`IsFixedStressFlowStep`): stabilized mixed flow solve for `(p_h^{n+1,k}, z_h^{n+1,k})
     ∈ Q_h × Z_h` with volumetric stress-rate lag.
   - Step (b) (`IsFixedStressMechStep`): discrete frictionless Signorini contact mechanics
     variational inequality for `u_h^{n+1,k} ∈ V_h` given `p_h^{n+1,k}`.
   - Combined step (`IsFixedStressStep`) and iterative trajectory (`IsFixedStressTrajectory`).
2. **Well-posedness of each decoupled subproblem and trajectory existence**:
   - `existsUnique_fixedStressFlowStep`: unique solvability of the stabilized mixed parabolic
     flow system on arbitrary closed subspaces `(Z_h, Q_h)` with `div(Z_h) ⊆ Q_h` via augmented
     coercive Lax–Milgram on `H(div; Ω) × L²(Ω)`.
   - `existsUnique_fixedStressMechStep`: unique solvability of the discrete Signorini contact
     variational inequality via `TauCeti.PDE.existsUnique_signoriniDiscrete`.
   - `exists_fixedStressTrajectory`: existence of an infinite fixed-stress iterate sequence from
     any admissible starting state `(p_0, z_0, u_0) ∈ Q_h × Z_h × V_h`.
3. **Limit consistency (`isMonolithicDiscreteBiotSignoriniSol_of_tendsto`)**:
   - Any strong limit `(p_h^k, z_h^k, u_h^k)` in `L²(Ω) × H(div; Ω) × H¹_{Γ_1}(Ω; ℝ^d)` solves the
     coupled monolithic discrete Biot–Signorini problem.

## Main declarations

* `Papers.arxiv_2407_13459.IsFixedStressFlowStep`
* `Papers.arxiv_2407_13459.IsFixedStressMechStep`
* `Papers.arxiv_2407_13459.IsFixedStressStep`
* `Papers.arxiv_2407_13459.IsFixedStressTrajectory`
* `Papers.arxiv_2407_13459.existsUnique_fixedStressFlowStep`
* `Papers.arxiv_2407_13459.existsUnique_fixedStressMechStep`
* `Papers.arxiv_2407_13459.exists_fixedStressTrajectory`
* `Papers.arxiv_2407_13459.isMonolithicDiscreteBiotSignoriniSol_of_tendsto`
-/

public section

noncomputable section

namespace Papers.arxiv_2407_13459

open Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open PaperLib.PDE PaperLib.VariationalInequality
open scoped ENNReal InnerProductSpace Topology

/-! ### Section 1: Fixed-Stress Splitting Step Definitions -/

section SchemeDefinitions

/-- Step (a) of the fixed-stress splitting scheme (`\label{eq:nf_eq4_fs_sr}` and
`\label{eq:nf_eq5_fs_sr}`): given `(p_h^{n,k}, u_h^{n,k})` and previous time-step data
`(p_h^{k-1}, u_h^{k-1})`, find `(p_h^{n+1,k}, z_h^{n+1,k}) ∈ Q_h × Z_h` solving the regularized
mixed flow equations. -/
@[expose] def IsFixedStressFlowStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α lam μ_f Δt : ℝ)
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_next : HDiv Ω) : Prop :=
  p_next ∈ Q_h ∧ z_next ∈ Z_h ∧
    (∀ θ_h ∈ Q_h,
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p_next - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z_next, θ_h⟫_ℝ =
        (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ_h⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ) ∧
    (∀ r_h ∈ Z_h,
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z_next), HDiv.value r_h⟫_ℝ =
        ⟪p_next, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)

/-- Step (b) of the fixed-stress splitting scheme: given updated
pressure `p_h^{n+1,k}`, find `u_h^{n+1,k} ∈ V_h` solving the discrete frictionless Signorini
contact variational inequality. -/
@[expose] def IsFixedStressMechStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (G lam α : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_next : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  IsDiscreteBiotSignoriniMechSol hd hΩ Γ₁ G lam α V_h ℓ_mech p_next u_next

/-- One complete iteration `(p_curr, z_curr, u_curr) ↦ (p_next, z_next, u_next)` of the
fixed-stress splitting algorithm (`\label{eq:nf_eq4_fs_sr}`–`\label{eq:fixedstress2}`). -/
@[expose] def IsFixedStressStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α G lam μ_f Δt : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (_z_curr : HDiv Ω)
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_next : HDiv Ω)
    (u_next : MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
      p_prev u_prev p_curr u_curr p_next z_next ∧
    IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p_next u_next

/-- Infinite sequence of fixed-stress splitting iterates `(p_h^{n,k}, z_h^{n,k}, u_h^{n,k})_{n ≥ 0}`
at fixed time step `k`. -/
@[expose] def IsFixedStressTrajectory {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (M c_f φ_0 α G lam μ_f Δt : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (Z_h : Submodule ℝ (HDiv Ω))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z_seq : ℕ → HDiv Ω)
    (u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁) : Prop :=
  ∀ n : ℕ, IsFixedStressStep hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
    ℓ_mech q_h gravGrad p_prev u_prev
    (p_seq n) (z_seq n) (u_seq n) (p_seq (n + 1)) (z_seq (n + 1)) (u_seq (n + 1))

end SchemeDefinitions

/-! ### Section 2: Well-Posedness of Step (a) Flow Solve and Step (b) Mechanics Solve -/

section SubproblemWellPosedness

private def augParabolicDarcyBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (c_p inv_μ : ℝ) :
    WithLp 2 (Z_h × Q_h) →L[ℝ] WithLp 2 (Z_h × Q_h) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦
            inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
                HDiv.value y.fst.1⟫_ℝ +
              (inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ +
              inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ +
              c_p * ⟪x.snd.1, y.snd.1⟫_ℝ
          map_add' := fun y₁ y₂ ↦ by
            simp only [WithLp.add_fst, WithLp.add_snd, Submodule.coe_add, HDiv.value_add,
              HDiv.div_add, inner_add_right]
            ring
          map_smul' := fun r y ↦ by
            simp only [WithLp.smul_fst, WithLp.smul_snd, Submodule.coe_smul, HDiv.value_smul,
              HDiv.div_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, WithLp.add_fst,
          WithLp.add_snd, Submodule.coe_add, HDiv.value_add, HDiv.div_add, map_add,
          inner_add_left]
        ring
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, WithLp.smul_fst,
          WithLp.smul_snd, Submodule.coe_smul, HDiv.value_smul, HDiv.div_smul, map_smul,
          real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring }
    (|inv_μ| * kMin⁻¹ + |inv_μ ^ 2 / c_p| + |inv_μ| + |c_p|) fun x y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hx1 : ‖x.fst.1‖ ≤ ‖x‖ := by
        have hsq : ‖x.fst.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Submodule.norm_coe]
          linarith [sq_nonneg ‖x.snd‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hx2 : ‖x.snd.1‖ ≤ ‖x‖ := by
        have hsq : ‖x.snd.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Submodule.norm_coe]
          linarith [sq_nonneg ‖x.fst‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hy1 : ‖y.fst.1‖ ≤ ‖y‖ := by
        have hsq : ‖y.fst.1‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Submodule.norm_coe]
          linarith [sq_nonneg ‖y.snd‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hy2 : ‖y.snd.1‖ ≤ ‖y‖ := by
        have hsq : ‖y.snd.1‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Submodule.norm_coe]
          linarith [sq_nonneg ‖y.fst‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have h1 : |inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
          HDiv.value y.fst.1⟫_ℝ| ≤ (|inv_μ| * kMin⁻¹) * ‖x‖ * ‖y‖ := by
        rw [abs_mul]
        have ha : |⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value y.fst.1⟫_ℝ| ≤ kMin⁻¹ * ‖HDiv.value x.fst.1‖ * ‖HDiv.value y.fst.1‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (((invPermOp hK Ω.isOpen.measurableSet).le_opNorm (HDiv.value x.fst.1)).trans
              (mul_le_mul_of_nonneg_right (norm_invPermOp_le hK Ω.isOpen.measurableSet)
                (norm_nonneg _))) (norm_nonneg _))
        have hb : |⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value y.fst.1⟫_ℝ| ≤ kMin⁻¹ * (‖x‖ * ‖y‖) := by
          calc |⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
                  HDiv.value y.fst.1⟫_ℝ|
              ≤ kMin⁻¹ * ‖HDiv.value x.fst.1‖ * ‖HDiv.value y.fst.1‖ := ha
            _ = kMin⁻¹ * (‖HDiv.value x.fst.1‖ * ‖HDiv.value y.fst.1‖) := by ring
            _ ≤ kMin⁻¹ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul ((HDiv.norm_value_le x.fst.1).trans hx1)
                  ((HDiv.norm_value_le y.fst.1).trans hy1) (norm_nonneg _) (norm_nonneg x))
                (inv_nonneg.mpr hK.kMin_pos.le)
        calc |inv_μ| * |⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
                HDiv.value y.fst.1⟫_ℝ|
            ≤ |inv_μ| * (kMin⁻¹ * (‖x‖ * ‖y‖)) :=
              mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          _ = (|inv_μ| * kMin⁻¹) * ‖x‖ * ‖y‖ := by ring
      have h2 : |(inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ| ≤
          |inv_μ ^ 2 / c_p| * ‖x‖ * ‖y‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((HDiv.norm_div_le x.fst.1).trans hx1)
            ((HDiv.norm_div_le y.fst.1).trans hy1) (norm_nonneg _) (norm_nonneg _)))
          (abs_nonneg _)
      have h3 : |inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ| ≤ |inv_μ| * ‖x‖ * ‖y‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((HDiv.norm_div_le x.fst.1).trans hx1) hy2 (norm_nonneg _) (norm_nonneg _)))
          (abs_nonneg _)
      have h4 : |c_p * ⟪x.snd.1, y.snd.1⟫_ℝ| ≤ |c_p| * ‖x‖ * ‖y‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hx2 hy2 (norm_nonneg _) (norm_nonneg _))) (abs_nonneg _)
      have htri1 := abs_add_le
        (inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value y.fst.1⟫_ℝ +
          (inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ +
          inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ)
        (c_p * ⟪x.snd.1, y.snd.1⟫_ℝ)
      have htri2 := abs_add_le
        (inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value y.fst.1⟫_ℝ +
          (inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ)
        (inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ)
      have htri3 := abs_add_le
        (inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value y.fst.1⟫_ℝ)
        ((inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ)
      rw [Real.norm_eq_abs]
      have hsum :
          |inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
              HDiv.value y.fst.1⟫_ℝ +
            (inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ +
            inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ +
            c_p * ⟪x.snd.1, y.snd.1⟫_ℝ| ≤
          (|inv_μ| * kMin⁻¹) * ‖x‖ * ‖y‖ + |inv_μ ^ 2 / c_p| * ‖x‖ * ‖y‖ +
            |inv_μ| * ‖x‖ * ‖y‖ + |c_p| * ‖x‖ * ‖y‖ := by
        linarith only [h1, h2, h3, h4, htri1, htri2, htri3]
      exact hsum.trans_eq (by ring)

private lemma augParabolicDarcyBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (c_p inv_μ : ℝ) (x y : WithLp 2 (Z_h × Q_h)) :
    augParabolicDarcyBilin hK Z_h Q_h c_p inv_μ x y =
      inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
          HDiv.value y.fst.1⟫_ℝ +
        (inv_μ ^ 2 / c_p) * ⟪HDiv.div x.fst.1, HDiv.div y.fst.1⟫_ℝ +
        inv_μ * ⟪HDiv.div x.fst.1, y.snd.1⟫_ℝ +
        c_p * ⟪x.snd.1, y.snd.1⟫_ℝ := by
  rw [augParabolicDarcyBilin, LinearMap.mkContinuous₂_apply]
  rfl

private lemma isCoercive_augParabolicDarcyBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {c_p inv_μ : ℝ} (hcp : 0 < c_p) (hinvμ : 0 < inv_μ) :
    IsCoercive (augParabolicDarcyBilin hK Z_h Q_h c_p inv_μ) := by
  let α₀ : ℝ := min (min (inv_μ * kMax⁻¹) ((1 / 2) * (inv_μ ^ 2 / c_p))) ((1 / 2) * c_p)
  have hα₀ : 0 < α₀ := lt_min
    (lt_min (mul_pos hinvμ (inv_pos.mpr hK.kMax_pos))
      (mul_pos (by norm_num) (div_pos (sq_pos_of_ne_zero hinvμ.ne') hcp)))
    (mul_pos (by norm_num) hcp)
  refine ⟨α₀, hα₀, fun x ↦ ?_⟩
  rw [augParabolicDarcyBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcross :
      -(1 / 2 * (inv_μ ^ 2 / c_p) * ‖HDiv.div x.fst.1‖ ^ 2 + 1 / 2 * c_p * ‖x.snd.1‖ ^ 2) ≤
        inv_μ * ⟪HDiv.div x.fst.1, x.snd.1⟫_ℝ := by
    have hcs : |⟪HDiv.div x.fst.1, x.snd.1⟫_ℝ| ≤ ‖HDiv.div x.fst.1‖ * ‖x.snd.1‖ :=
      abs_real_inner_le_norm _ _
    have hamgm : 2 * ((inv_μ / Real.sqrt c_p) * ‖HDiv.div x.fst.1‖) *
        (Real.sqrt c_p * ‖x.snd.1‖) ≤
        ((inv_μ / Real.sqrt c_p) * ‖HDiv.div x.fst.1‖) ^ 2 +
          (Real.sqrt c_p * ‖x.snd.1‖) ^ 2 :=
      two_mul_le_add_sq _ _
    have hsq1 : ((inv_μ / Real.sqrt c_p) * ‖HDiv.div x.fst.1‖) ^ 2 =
        (inv_μ ^ 2 / c_p) * ‖HDiv.div x.fst.1‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hcp.le]
    have hsq2 : (Real.sqrt c_p * ‖x.snd.1‖) ^ 2 = c_p * ‖x.snd.1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcp.le]
    have hprod : (inv_μ / Real.sqrt c_p) * ‖HDiv.div x.fst.1‖ * (Real.sqrt c_p * ‖x.snd.1‖) =
        inv_μ * (‖HDiv.div x.fst.1‖ * ‖x.snd.1‖) := by
      have hsr : Real.sqrt c_p ≠ 0 := (Real.sqrt_pos.mpr hcp).ne'
      field_simp [hsr]
    have habs : inv_μ * |⟪HDiv.div x.fst.1, x.snd.1⟫_ℝ| ≤
        1 / 2 * (inv_μ ^ 2 / c_p) * ‖HDiv.div x.fst.1‖ ^ 2 + 1 / 2 * c_p * ‖x.snd.1‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs hinvμ.le
      linarith only [hmul, hamgm, hsq1, hsq2, hprod]
    linarith only [habs, neg_abs_le ⟪HDiv.div x.fst.1, x.snd.1⟫_ℝ,
      mul_le_mul_of_nonneg_left (neg_abs_le ⟪HDiv.div x.fst.1, x.snd.1⟫_ℝ) hinvμ.le]
  have hKlow :=
    kMax_inv_mul_norm_sq_le_inner_invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1)
  have h1 : α₀ * ‖HDiv.value x.fst.1‖ ^ 2 ≤
      inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
        HDiv.value x.fst.1⟫_ℝ := by
    have ha : α₀ ≤ inv_μ * kMax⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
    calc α₀ * ‖HDiv.value x.fst.1‖ ^ 2
        ≤ (inv_μ * kMax⁻¹) * ‖HDiv.value x.fst.1‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = inv_μ * (kMax⁻¹ * ‖HDiv.value x.fst.1‖ ^ 2) := by ring
      _ ≤ inv_μ * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value x.fst.1),
            HDiv.value x.fst.1⟫_ℝ := mul_le_mul_of_nonneg_left hKlow hinvμ.le
  have h2 : α₀ * ‖HDiv.div x.fst.1‖ ^ 2 ≤ (1 / 2) * (inv_μ ^ 2 / c_p) * ‖HDiv.div x.fst.1‖ ^ 2 := by
    have ha : α₀ ≤ (1 / 2) * (inv_μ ^ 2 / c_p) := (min_le_left _ _).trans (min_le_right _ _)
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h3 : α₀ * ‖x.snd.1‖ ^ 2 ≤ (1 / 2) * c_p * ‖x.snd.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hnorm_x : ‖x‖ ^ 2 = ‖HDiv.value x.fst.1‖ ^ 2 + ‖HDiv.div x.fst.1‖ ^ 2 + ‖x.snd.1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← Submodule.norm_coe x.fst, ← Submodule.norm_coe x.snd,
      norm_sq_hdiv_eq x.fst.1]
  rw [mul_assoc, ← sq, hnorm_x]
  linarith only [hcross, h1, h2, h3]

private def fixedStressRhsVec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (c_p α lam Δt : ℝ)
    (q_h p_prev p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev u_curr : MixedDirichletH1Vec hd hΩ Γ₁) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  c_p • p_prev +
    ((-α / lam) * (-α * (1 / Δt))) • (p_curr - p_prev) +
    ((-α / lam) * (lam * (1 / Δt))) •
      sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)) + q_h

private lemma inner_fixedStressRhsVec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (c_p α lam Δt : ℝ)
    (q_h p_prev p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (θ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪fixedStressRhsVec hd hΩ Γ₁ c_p α lam Δt q_h p_prev p_curr u_prev u_curr, θ⟫_ℝ =
      c_p * ⟪p_prev, θ⟫_ℝ +
        (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ⟫_ℝ)) + ⟪q_h, θ⟫_ℝ := by
  simp only [fixedStressRhsVec, inner_add_left, real_inner_smul_left]
  ring

private def fixedStressFlowRhs {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (c_p inv_μ : ℝ)
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g_Q : Q_h)
    (rhs_p_vec : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (WithLp 2 (Z_h × Q_h)) :=
  let ℓ_Q : StrongDual ℝ Q_h := (innerSL ℝ rhs_p_vec).comp Q_h.subtypeL
  let ℓ_Z : StrongDual ℝ Z_h :=
    (inv_μ • (innerSL ℝ gravGrad)).comp (HDiv.valueL.comp Z_h.subtypeL) +
      ((inv_μ / c_p) • (innerSL ℝ g_Q.1)).comp (HDiv.divL.comp Z_h.subtypeL)
  ℓ_Z.comp (WithLp.fstL 2 ℝ Z_h Q_h) + ℓ_Q.comp (WithLp.sndL 2 ℝ Z_h Q_h)

private lemma fixedStressFlowRhs_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Z_h : Submodule ℝ (HDiv Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (c_p inv_μ : ℝ)
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g_Q : Q_h)
    (rhs_p_vec : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : WithLp 2 (Z_h × Q_h)) :
    fixedStressFlowRhs Z_h Q_h c_p inv_μ gravGrad g_Q rhs_p_vec y =
      inv_μ * ⟪gravGrad, HDiv.value y.fst.1⟫_ℝ +
        (inv_μ / c_p) * ⟪g_Q.1, HDiv.div y.fst.1⟫_ℝ + ⟪rhs_p_vec, y.snd.1⟫_ℝ := by
  simp only [fixedStressFlowRhs, add_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_apply, innerSL_apply_apply,
    HDiv.valueL_apply, HDiv.divL_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    smul_eq_mul]

private lemma augParabolicDarcyBilin_mass {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (g_Q : Q_h) (z : Z_h) (p : Q_h)
    (hB : ∀ y : WithLp 2 (Z_h × Q_h),
      augParabolicDarcyBilin hK Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f)
        (WithLp.toLp 2 (z, p)) y =
      fixedStressFlowRhs Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f) gravGrad g_Q
        (fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr) y)
    {θ_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hθ : θ_h ∈ Q_h) :
    (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p.1 - p_prev, θ_h⟫_ℝ) +
        (1 / μ_f) * ⟪HDiv.div z.1, θ_h⟫_ℝ =
      (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ_h⟫_ℝ) +
        lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
          θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ := by
  have h0 := hB (WithLp.toLp 2 (0, ⟨θ_h, hθ⟩))
  rw [augParabolicDarcyBilin_apply, fixedStressFlowRhs_apply] at h0
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, ZeroMemClass.coe_zero, HDiv.value_zero,
    HDiv.div_zero, inner_zero_right, mul_zero, add_zero, zero_add] at h0
  have hsplit := inner_fixedStressRhsVec hd hΩ Γ₁
    ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) α lam Δt q_h p_prev p_curr u_prev u_curr θ_h
  rw [inner_sub_left]
  linarith only [h0, hsplit]

private lemma augParabolicDarcyBilin_div_ident {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {M c_f φ_0 α lam μ_f Δt : ℝ}
    {Z_h : Submodule ℝ (HDiv Ω)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (g_Q : Q_h)
    (hgQ : ∀ w : Q_h,
      ⟪g_Q.1, w.1⟫_ℝ =
        ⟪fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr, w.1⟫_ℝ)
    (z : Z_h) (p : Q_h)
    (hmass : ∀ θ_h ∈ Q_h,
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p.1 - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z.1, θ_h⟫_ℝ =
        (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ_h⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ) :
    ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) • p +
        (1 / μ_f) •
          (⟨HDiv.div z.1, by simpa only [HDiv.divL_apply] using hdiv z.1 z.2⟩ : Q_h) =
      g_Q := by
  let rQ : Q_h := ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) • p +
    (1 / μ_f) • ⟨HDiv.div z.1, by simpa only [HDiv.divL_apply] using hdiv z.1 z.2⟩ - g_Q
  have hrQ_val :
      (rQ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) • p.1 +
          (1 / μ_f) • HDiv.div z.1 - g_Q.1 := by
    simp only [rQ, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul]
  refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ) (x := rQ)).mp ?_)
  change ⟪rQ.1, rQ.1⟫_ℝ = 0
  rw [congrArg (⟪·, rQ.1⟫_ℝ) hrQ_val, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hgQ rQ]
  have hm := hmass rQ.1 rQ.2
  rw [inner_sub_left] at hm
  have hsplit := inner_fixedStressRhsVec hd hΩ Γ₁
    ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) α lam Δt q_h p_prev p_curr u_prev u_curr rQ.1
  linarith only [hm, hsplit]

private lemma augParabolicDarcyBilin_darcy {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {Z_h : Submodule ℝ (HDiv Ω)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (g_Q : Q_h)
    (hgQ : ∀ w : Q_h,
      ⟪g_Q.1, w.1⟫_ℝ =
        ⟪fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr, w.1⟫_ℝ)
    (z : Z_h) (p : Q_h)
    (hB : ∀ y : WithLp 2 (Z_h × Q_h),
      augParabolicDarcyBilin hK Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f)
        (WithLp.toLp 2 (z, p)) y =
      fixedStressFlowRhs Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f) gravGrad g_Q
        (fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr) y)
    {r_h : HDiv Ω} (hr : r_h ∈ Z_h) :
    ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.1), HDiv.value r_h⟫_ℝ =
      ⟪p.1, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ := by
  have h0 := hB (WithLp.toLp 2 (⟨r_h, hr⟩, 0))
  rw [augParabolicDarcyBilin_apply, fixedStressFlowRhs_apply] at h0
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, ZeroMemClass.coe_zero, inner_zero_right,
    mul_zero, add_zero] at h0
  have hmass : ∀ θ_h ∈ Q_h,
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p.1 - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z.1, θ_h⟫_ℝ =
        (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ_h⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ :=
    fun θ_h hθ ↦ augParabolicDarcyBilin_mass hd hΩ Γ₁ hK q_h gravGrad p_prev u_prev
      p_curr u_curr g_Q z p hB hθ
  have hid_vec := augParabolicDarcyBilin_div_ident hd hΩ Γ₁ hdiv q_h p_prev u_prev p_curr u_curr
    g_Q hgQ z p hmass
  have hid := congrArg
    (fun w : Q_h ↦
      ⟪(w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))), HDiv.div r_h⟫_ℝ)
    hid_vec
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    inner_add_left, real_inner_smul_left, real_inner_smul_left] at hid
  dsimp only at hid
  have hcp_ne : (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt) ≠ 0 := by
    have h1 : 0 < 1 / M + c_f * φ_0 + α ^ 2 / lam := by
      have : 0 < 1 / M := div_pos zero_lt_one hM
      have : 0 ≤ c_f * φ_0 := mul_nonneg hcf hφ₀
      have : 0 < α ^ 2 / lam := div_pos (sq_pos_of_ne_zero hα) hlam
      linarith
    exact (mul_pos h1 (div_pos zero_lt_one hΔt)).ne'
  have hid_scaled := congrArg (((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) * ·) hid
  have hcoeff1 :
      ((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          (((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) * ⟪p.1, HDiv.div r_h⟫_ℝ) =
        (1 / μ_f) * ⟪p.1, HDiv.div r_h⟫_ℝ := by
    field_simp [hcp_ne]
  have hcoeff2 :
      ((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          ((1 / μ_f) * ⟪HDiv.div z.1, HDiv.div r_h⟫_ℝ) =
        ((1 / μ_f) ^ 2 / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          ⟪HDiv.div z.1, HDiv.div r_h⟫_ℝ := by
    ring
  have hinvμ : (1 / μ_f) ≠ 0 := div_ne_zero one_ne_zero hμf.ne'
  have hcancel :
      (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z.1), HDiv.value r_h⟫_ℝ -
        (1 / μ_f) * ⟪p.1, HDiv.div r_h⟫_ℝ = (1 / μ_f) * ⟪gravGrad, HDiv.value r_h⟫_ℝ := by
    linarith only [h0, hid_scaled, hcoeff1, hcoeff2]
  exact mul_left_cancel₀ hinvμ (by linarith only [hcancel])

private lemma augParabolicDarcyBilin_eq_of_sol {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hΔt : 0 < Δt)
    {Z_h : Submodule ℝ (HDiv Ω)}
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁)
    (g_Q : Q_h)
    (hgQ : ∀ w : Q_h,
      ⟪g_Q.1, w.1⟫_ℝ =
        ⟪fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr, w.1⟫_ℝ)
    (z' : Z_h) (p' : Q_h)
    (hmass' : ∀ θ_h ∈ Q_h,
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p'.1 - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z'.1, θ_h⟫_ℝ =
        (-α / lam) * (-α * ((1 / Δt) * ⟪p_curr - p_prev, θ_h⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_curr : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ)
    (hdarcy' : ∀ r_h ∈ Z_h,
      ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z'.1), HDiv.value r_h⟫_ℝ =
        ⟪p'.1, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)
    (y : WithLp 2 (Z_h × Q_h)) :
    augParabolicDarcyBilin hK Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f)
        (WithLp.toLp 2 (z', p')) y =
      fixedStressFlowRhs Z_h Q_h
        ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) (1 / μ_f) gravGrad g_Q
        (fixedStressRhsVec hd hΩ Γ₁ ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))
          α lam Δt q_h p_prev p_curr u_prev u_curr) y := by
  rw [augParabolicDarcyBilin_apply, fixedStressFlowRhs_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hid_vec := augParabolicDarcyBilin_div_ident hd hΩ Γ₁ hdiv q_h p_prev u_prev p_curr u_curr
    g_Q hgQ z' p' hmass'
  have hid := congrArg
    (fun w : Q_h ↦
      ⟪(w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))), HDiv.div y.fst.1⟫_ℝ)
    hid_vec
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
    inner_add_left, real_inner_smul_left, real_inner_smul_left] at hid
  dsimp only at hid
  have hcp_ne : (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt) ≠ 0 := by
    have h1 : 0 < 1 / M + c_f * φ_0 + α ^ 2 / lam := by
      have : 0 < 1 / M := div_pos zero_lt_one hM
      have : 0 ≤ c_f * φ_0 := mul_nonneg hcf hφ₀
      have : 0 < α ^ 2 / lam := div_pos (sq_pos_of_ne_zero hα) hlam
      linarith
    exact (mul_pos h1 (div_pos zero_lt_one hΔt)).ne'
  have hid_scaled :=
    congrArg (((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) * ·) hid
  have hcoeff1 :
      ((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          (((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) * ⟪p'.1, HDiv.div y.fst.1⟫_ℝ) =
        (1 / μ_f) * ⟪p'.1, HDiv.div y.fst.1⟫_ℝ := by
    field_simp [hcp_ne]
  have hcoeff2 :
      ((1 / μ_f) / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          ((1 / μ_f) * ⟪HDiv.div z'.1, HDiv.div y.fst.1⟫_ℝ) =
        ((1 / μ_f) ^ 2 / ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt))) *
          ⟪HDiv.div z'.1, HDiv.div y.fst.1⟫_ℝ := by
    ring
  have hm_y := hmass' y.snd.1 y.snd.2
  rw [inner_sub_left] at hm_y
  have hsplit_y := inner_fixedStressRhsVec hd hΩ Γ₁
    ((1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)) α lam Δt q_h p_prev p_curr u_prev u_curr y.snd.1
  have hd_y := hdarcy' y.fst.1 y.fst.2
  have hd_scaled :
      (1 / μ_f) * ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z'.1), HDiv.value y.fst.1⟫_ℝ =
        (1 / μ_f) * (⟪p'.1, HDiv.div y.fst.1⟫_ℝ + ⟪gravGrad, HDiv.value y.fst.1⟫_ℝ) :=
    congrArg ((1 / μ_f) * ·) hd_y
  linarith only [hm_y, hsplit_y, hid_scaled, hcoeff1, hcoeff2, hd_scaled]

/-- **Unique solvability of Step (a) Flow Solve** (`\label{eq:nf_eq4_fs_sr}`–
`\label{eq:nf_eq5_fs_sr}`): for any closed subspaces `Z_h ⊆ H(div; Ω)` and `Q_h ⊆ L²(Ω)` with
`div(Z_h) ⊆ Q_h`, any previous state `(p_prev, u_prev)`, and any current iterate `(p_curr, u_curr)`,
there exists a unique pair `(p_next, z_next)` solving the stabilized mixed parabolic flow system. -/
theorem existsUnique_fixedStressFlowStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ : IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hZ : IsClosed (Z_h : Set (HDiv Ω)))
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p_curr : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_curr : MixedDirichletH1Vec hd hΩ Γ₁) :
    ∃! pz : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × HDiv Ω,
      IsFixedStressFlowStep hd hΩ Γ₁ hK M c_f φ_0 α lam μ_f Δt Q_h Z_h q_h gravGrad
        p_prev u_prev p_curr u_curr pz.1 pz.2 := by
  have : CompleteSpace Q_h := hQ.completeSpace_coe
  have : CompleteSpace Z_h := hZ.completeSpace_coe
  let c_p : ℝ := (1 / M + c_f * φ_0 + α ^ 2 / lam) * (1 / Δt)
  let inv_μ : ℝ := 1 / μ_f
  have hcp : 0 < c_p := by
    have h1 : 0 < 1 / M + c_f * φ_0 + α ^ 2 / lam := by
      have : 0 < 1 / M := div_pos zero_lt_one hM
      have : 0 ≤ c_f * φ_0 := mul_nonneg hcf hφ₀
      have : 0 < α ^ 2 / lam := div_pos (sq_pos_of_ne_zero hα) hlam
      linarith
    exact mul_pos h1 (div_pos zero_lt_one hΔt)
  have hinvμ : 0 < inv_μ := div_pos zero_lt_one hμf
  let rhs := fixedStressRhsVec hd hΩ Γ₁ c_p α lam Δt q_h p_prev p_curr u_prev u_curr
  let g_Q : Q_h := (InnerProductSpace.toDual ℝ Q_h).symm ((innerSL ℝ rhs).comp Q_h.subtypeL)
  have hgQ : ∀ w : Q_h, ⟪g_Q.1, w.1⟫_ℝ = ⟪rhs, w.1⟫_ℝ := fun w ↦ by
    change ⟪g_Q, w⟫_ℝ = ((innerSL ℝ rhs).comp Q_h.subtypeL) w
    exact InnerProductSpace.toDual_symm_apply
  let ℓ_W := fixedStressFlowRhs Z_h Q_h c_p inv_μ gravGrad g_Q rhs
  obtain ⟨sol, hsol, hsol_uniq⟩ :=
    (isCoercive_augParabolicDarcyBilin hK Z_h Q_h hcp hinvμ).existsUnique_forall_eq ℓ_W
  refine ⟨(sol.snd.1, sol.fst.1),
    ⟨sol.snd.2, sol.fst.2,
      fun θ_h hθ ↦ augParabolicDarcyBilin_mass hd hΩ Γ₁ hK q_h gravGrad p_prev u_prev p_curr u_curr
        g_Q sol.fst sol.snd hsol hθ,
      fun r_h hr ↦ augParabolicDarcyBilin_darcy hd hΩ Γ₁ hK hM hcf hφ₀ hα hlam hμf hΔt hdiv q_h
        gravGrad p_prev u_prev p_curr u_curr g_Q hgQ sol.fst sol.snd hsol hr⟩,
    fun ⟨p', z'⟩ ⟨hp', hz', hmass', hdarcy'⟩ ↦ ?_⟩
  have hw'_eq : WithLp.toLp 2 ((⟨z', hz'⟩ : Z_h), (⟨p', hp'⟩ : Q_h)) = sol :=
    hsol_uniq _ (augParabolicDarcyBilin_eq_of_sol hd hΩ Γ₁ hK hM hcf hφ₀ hα hlam hΔt hdiv q_h
      gravGrad p_prev u_prev p_curr u_curr g_Q hgQ ⟨z', hz'⟩ ⟨p', hp'⟩ hmass' hdarcy')
  exact Prod.ext (congrArg (fun w : WithLp 2 (Z_h × Q_h) ↦ w.snd.1) hw'_eq)
    (congrArg (fun w : WithLp 2 (Z_h × Q_h) ↦ w.fst.1) hw'_eq)

private def fixedStressEffLoad {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁) :=
  ℓ_mech + α • ((innerSL ℝ p_next).comp
    (sobolevDivL.comp (mixedDirichletSubmodule hd hΩ Γ₁).subtypeL))

private lemma fixedStressEffLoad_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (w : MixedDirichletH1Vec hd hΩ Γ₁) :
    fixedStressEffLoad hd hΩ Γ₁ α ℓ_mech p_next w =
      ℓ_mech w + α * ⟪p_next, sobolevDivL (w : SobolevH1Vec Ω)⟫_ℝ := by
  simp only [fixedStressEffLoad, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, smul_eq_mul]

private lemma isFixedStressMechStep_iff_isBilinVISolution {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (G lam α : ℝ)
    (V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁))
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_next : MixedDirichletH1Vec hd hΩ Γ₁) :
    IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p_next u_next ↔
      IsBilinVISolution (clampedElasticBilin hd hΩ Γ₁ G lam) V_h
        (fixedStressEffLoad hd hΩ Γ₁ α ℓ_mech p_next) u_next := by
  rw [IsFixedStressMechStep, isDiscreteBiotSignoriniMechSol_def]
  constructor
  · rintro ⟨hu_mem, hu_ineq⟩
    refine isBilinVISolution_iff.mpr ⟨hu_mem, fun v_h hv_h ↦ ?_⟩
    have h := hu_ineq v_h hv_h
    have heff := fixedStressEffLoad_apply hd hΩ Γ₁ α ℓ_mech p_next (v_h - u_next)
    have hsub_coe :
        ((v_h - u_next : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω) =
          (v_h : SobolevH1Vec Ω) - (u_next : SobolevH1Vec Ω) :=
      Submodule.coe_sub _ v_h u_next
    have hinn_sub :
        ⟪p_next, sobolevDivL ((v_h - u_next : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω)⟫_ℝ =
          ⟪p_next, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_next : SobolevH1Vec Ω))⟫_ℝ :=
      congrArg (fun w : SobolevH1Vec Ω ↦ ⟪p_next, sobolevDivL w⟫_ℝ) hsub_coe
    have hmul_sub := congrArg (α * ·) hinn_sub
    linarith only [h, heff, hmul_sub]
  · intro hvi
    refine ⟨hvi.mem, fun v_h hv_h ↦ ?_⟩
    have h := hvi.ineq hv_h
    have heff := fixedStressEffLoad_apply hd hΩ Γ₁ α ℓ_mech p_next (v_h - u_next)
    have hsub_coe :
        ((v_h - u_next : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω) =
          (v_h : SobolevH1Vec Ω) - (u_next : SobolevH1Vec Ω) :=
      Submodule.coe_sub _ v_h u_next
    have hinn_sub :
        ⟪p_next, sobolevDivL ((v_h - u_next : MixedDirichletH1Vec hd hΩ Γ₁) : SobolevH1Vec Ω)⟫_ℝ =
          ⟪p_next, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_next : SobolevH1Vec Ω))⟫_ℝ :=
      congrArg (fun w : SobolevH1Vec Ω ↦ ⟪p_next, sobolevDivL w⟫_ℝ) hsub_coe
    have hmul_sub := congrArg (α * ·) hinn_sub
    linarith only [h, heff, hmul_sub]

/-- **Unique solvability of Step (b) Mechanics Solve**: for any
pressure iterate `p_next ∈ L²(Ω)` and any nonempty closed convex discrete admissible cone
`V_h ⊆ signoriniCone ...`, there exists a unique displacement iterate `u_next ∈ V_h` solving the
discrete frictionless Signorini contact variational inequality. -/
theorem existsUnique_fixedStressMechStep {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {Mν : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ Mν)
    (g_a : EuclideanSpace ℝ (Fin d) → ℝ)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    (hne : V_h.Nonempty) (hclosed : IsClosed V_h) (hconv : Convex ℝ V_h)
    (hsub : V_h ⊆ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a)
    {G lam : ℝ} (hG : 0 < G) (hlam : 0 < lam) (α : ℝ)
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (p_next : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u_next : MixedDirichletH1Vec hd hΩ Γ₁,
      IsFixedStressMechStep hd hΩ Γ₁ G lam α V_h ℓ_mech p_next u_next := by
  have hbulk : 0 < 2 * G + (d : ℝ) * lam := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith [mul_pos hd_pos hlam]
  have hex := existsUnique_signoriniDiscrete hd hΩ hconn
    hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ ν hν_meas hν_bdd g_a hne hclosed hconv hsub hG hbulk
    (fixedStressEffLoad hd hΩ Γ₁ α ℓ_mech p_next)
  refine ⟨hex.choose,
    (isFixedStressMechStep_iff_isBilinVISolution hd hΩ Γ₁ G lam α V_h ℓ_mech p_next
      hex.choose).mpr hex.choose_spec.1.1,
    fun v_h hv ↦ hex.choose_spec.2 v_h
      ⟨(isFixedStressMechStep_iff_isBilinVISolution hd hΩ Γ₁ G lam α V_h ℓ_mech p_next v_h).mp
        hv,
        (mem_signoriniCone_iff hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a v_h).mp (hsub hv.1)⟩⟩

/-- **Existence of an infinite fixed-stress splitting trajectory** from any initial guess
`(p_0, z_0, u_0) ∈ Q_h × Z_h × V_h`. -/
theorem exists_fixedStressTrajectory {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (Γ₃ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν_meas : Measurable ν) {Mν : ℝ} (hν_bdd : ∀ x ∈ Γ₃, ‖ν x‖ ≤ Mν)
    (g_a : EuclideanSpace ℝ (Fin d) → ℝ)
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hM : 0 < M) (hcf : 0 ≤ c_f) (hφ₀ : 0 ≤ φ_0)
    (hα : α ≠ 0) (hG : 0 < G) (hlam : 0 < lam) (hμf : 0 < μ_f) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)}
    (hne : V_h.Nonempty) (hclosed : IsClosed V_h) (hconv : Convex ℝ V_h)
    (hsub : V_h ⊆ signoriniCone hd hΩ Γ₁ Γ₃ ν hν_meas hν_bdd g_a)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ : IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    {Z_h : Submodule ℝ (HDiv Ω)}
    (hZ : IsClosed (Z_h : Set (HDiv Ω)))
    (hdiv : ∀ z ∈ Z_h, HDiv.divL z ∈ Q_h)
    (ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁))
    (q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u_prev : MixedDirichletH1Vec hd hΩ Γ₁)
    (p₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (z₀ : HDiv Ω) (u₀ : MixedDirichletH1Vec hd hΩ Γ₁) :
    ∃ (p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (z_seq : ℕ → HDiv Ω) (u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁),
      p_seq 0 = p₀ ∧ z_seq 0 = z₀ ∧ u_seq 0 = u₀ ∧
        IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
          ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq := by
  let stepFn :
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × HDiv Ω ×
        MixedDirichletH1Vec hd hΩ Γ₁) →
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × HDiv Ω ×
        MixedDirichletH1Vec hd hΩ Γ₁) :=
    fun s ↦
      let pz := Classical.choose (existsUnique_fixedStressFlowStep hd hΩ Γ₁ hK
        hM hcf hφ₀ hα hlam hμf hΔt hQ hZ hdiv q_h gravGrad p_prev u_prev s.1 s.2.2)
      let u := Classical.choose (existsUnique_fixedStressMechStep hd hΩ hconn
        hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ ν hν_meas hν_bdd g_a hne hclosed hconv hsub hG hlam α
        ℓ_mech pz.1)
      (pz.1, pz.2, u)
  let seq : ℕ →
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × HDiv Ω ×
        MixedDirichletH1Vec hd hΩ Γ₁) :=
    Nat.rec (p₀, z₀, u₀) (fun _ s ↦ stepFn s)
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2,
    rfl, rfl, rfl, fun n ↦ ?_⟩
  have hflow := (Classical.choose_spec (existsUnique_fixedStressFlowStep hd hΩ Γ₁ hK
    hM hcf hφ₀ hα hlam hμf hΔt hQ hZ hdiv q_h gravGrad p_prev u_prev
    (seq n).1 (seq n).2.2)).1
  have hmech := (Classical.choose_spec (existsUnique_fixedStressMechStep hd hΩ hconn
    hΓ₁_meas hΓ₁_sub hΓ₁_pos Γ₃ ν hν_meas hν_bdd g_a hne hclosed hconv hsub hG hlam α
    ℓ_mech (Classical.choose (existsUnique_fixedStressFlowStep hd hΩ Γ₁ hK
      hM hcf hφ₀ hα hlam hμf hΔt hQ hZ hdiv q_h gravGrad p_prev u_prev
      (seq n).1 (seq n).2.2)).1)).1
  exact ⟨hflow, hmech⟩

end SubproblemWellPosedness

/-! ### Section 3: Consistency of the Fixed-Stress Limit -/

section LimitConsistency

/-- **Consistency of the fixed-stress splitting scheme** (`arXiv:2407.13459`, p. 6 & Remark 2):
if a fixed-stress trajectory `(p_h^{n,k}, z_h^{n,k}, u_h^{n,k})` converges strongly in
`L²(Ω) × H(div; Ω) × H¹_{Γ_1}(Ω; ℝ^d)` to `(p_h^k, z_h^k, u_h^k)` and `V_h, Q_h, Z_h` are closed,
then the regularization terms cancel in the limit and `(p_h^k, z_h^k, u_h^k)` solves the coupled
monolithic discrete Biot–Signorini problem `(10)`–`(11)`. -/
theorem isMonolithicDiscreteBiotSignoriniSol_of_tendsto {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    {M c_f φ_0 α G lam μ_f Δt : ℝ} (hlam : 0 < lam) (hΔt : 0 < Δt)
    {V_h : Set (MixedDirichletH1Vec hd hΩ Γ₁)} (hV_closed : IsClosed V_h)
    {Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    (hQ_closed :
      IsClosed (Q_h : Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    {Z_h : Submodule ℝ (HDiv Ω)} (hZ_closed : IsClosed (Z_h : Set (HDiv Ω)))
    {ℓ_mech : StrongDual ℝ (MixedDirichletH1Vec hd hΩ Γ₁)}
    {q_h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {gravGrad : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {p_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_prev : MixedDirichletH1Vec hd hΩ Γ₁}
    {p_seq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_seq : ℕ → HDiv Ω} {u_seq : ℕ → MixedDirichletH1Vec hd hΩ Γ₁}
    {p_lim : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z_lim : HDiv Ω} {u_lim : MixedDirichletH1Vec hd hΩ Γ₁}
    (htraj : IsFixedStressTrajectory hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt V_h Q_h Z_h
      ℓ_mech q_h gravGrad p_prev u_prev p_seq z_seq u_seq)
    (hp_lim : Tendsto p_seq atTop (𝓝 p_lim))
    (hz_lim : Tendsto z_seq atTop (𝓝 z_lim))
    (hu_lim : Tendsto u_seq atTop (𝓝 u_lim)) :
    IsMonolithicDiscreteBiotSignoriniSol hd hΩ Γ₁ hK M c_f φ_0 α G lam μ_f Δt
      V_h Q_h Z_h ℓ_mech q_h gravGrad p_prev u_prev p_lim z_lim u_lim := by
  have hp_shift : Tendsto (fun n ↦ p_seq (n + 1)) atTop (𝓝 p_lim) :=
    hp_lim.comp (tendsto_add_atTop_nat 1)
  have hz_shift : Tendsto (fun n ↦ z_seq (n + 1)) atTop (𝓝 z_lim) :=
    hz_lim.comp (tendsto_add_atTop_nat 1)
  have hu_shift : Tendsto (fun n ↦ u_seq (n + 1)) atTop (𝓝 u_lim) :=
    hu_lim.comp (tendsto_add_atTop_nat 1)
  have hu_mem : u_lim ∈ V_h :=
    hV_closed.mem_of_tendsto hu_shift (Eventually.of_forall fun n ↦ (htraj n).2.1)
  have hp_mem : p_lim ∈ Q_h :=
    hQ_closed.mem_of_tendsto hp_shift (Eventually.of_forall fun n ↦ (htraj n).1.1)
  have hz_mem : z_lim ∈ Z_h :=
    hZ_closed.mem_of_tendsto hz_shift (Eventually.of_forall fun n ↦ (htraj n).1.2.1)
  rw [isMonolithicDiscreteBiotSignoriniSol_def, isDiscreteBiotFlowSol_def]
  refine ⟨⟨hu_mem, fun v_h hv_h ↦ ?_⟩, hp_mem, hz_mem, fun θ_h hθ ↦ ?_, fun r_h hr ↦ ?_⟩
  · let lhsFn : ℕ → ℝ := fun n ↦ ℓ_mech (v_h - u_seq (n + 1))
    let rhsFn : ℕ → ℝ := fun n ↦
      clampedElasticBilin hd hΩ Γ₁ G lam (u_seq (n + 1)) (v_h - u_seq (n + 1)) -
        α * ⟪p_seq (n + 1),
          sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))⟫_ℝ
    have hlhs_lim : Tendsto lhsFn atTop
        (𝓝 (ℓ_mech (v_h - u_lim))) :=
      (ℓ_mech.continuous.tendsto _).comp (tendsto_const_nhds.sub hu_shift)
    have hrhs_lim : Tendsto rhsFn atTop
        (𝓝 (clampedElasticBilin hd hΩ Γ₁ G lam u_lim (v_h - u_lim) -
          α * ⟪p_lim, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_lim : SobolevH1Vec Ω))⟫_ℝ)) := by
      have hpair : Tendsto (fun n ↦ (u_seq (n + 1), v_h - u_seq (n + 1))) atTop
          (𝓝 (u_lim, v_h - u_lim)) :=
        hu_shift.prodMk_nhds (tendsto_const_nhds.sub hu_shift)
      have hbil : Tendsto (fun n ↦
          clampedElasticBilin hd hΩ Γ₁ G lam (u_seq (n + 1)) (v_h - u_seq (n + 1)))
          atTop (𝓝 (clampedElasticBilin hd hΩ Γ₁ G lam u_lim (v_h - u_lim))) :=
        ((clampedElasticBilin hd hΩ Γ₁ G lam).continuous₂.tendsto (u_lim, v_h - u_lim)).comp hpair
      have hdiv_tend : Tendsto (fun n ↦
          sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω)))
          atTop (𝓝 (sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_lim : SobolevH1Vec Ω)))) :=
        (sobolevDivL.continuous.tendsto _).comp
          (tendsto_const_nhds.sub ((continuous_subtype_val.tendsto u_lim).comp hu_shift))
      have hinn : Tendsto (fun n ↦
          ⟪p_seq (n + 1),
            sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_seq (n + 1) : SobolevH1Vec Ω))⟫_ℝ)
          atTop (𝓝 ⟪p_lim, sobolevDivL ((v_h : SobolevH1Vec Ω) - (u_lim : SobolevH1Vec Ω))⟫_ℝ) :=
        hp_shift.inner hdiv_tend
      exact hbil.sub (tendsto_const_nhds.mul hinn)
    exact le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim fun n ↦ (htraj n).2.2 v_h hv_h
  · let lhsFn : ℕ → ℝ := fun n ↦
      (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p_seq (n + 1) - p_prev, θ_h⟫_ℝ) +
        (1 / μ_f) * ⟪HDiv.div (z_seq (n + 1)), θ_h⟫_ℝ
    let rhsFn : ℕ → ℝ := fun n ↦
      (-α / lam) * (-α * ((1 / Δt) * ⟪p_seq n - p_prev, θ_h⟫_ℝ) +
        lam * ((1 / Δt) * ⟪sobolevDivL ((u_seq n : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
          θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ
    have hlhs_lim : Tendsto lhsFn atTop
        (𝓝 ((1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p_lim - p_prev, θ_h⟫_ℝ) +
          (1 / μ_f) * ⟪HDiv.div z_lim, θ_h⟫_ℝ)) := by
      have hp1 : Tendsto (fun n ↦ ⟪p_seq (n + 1) - p_prev, θ_h⟫_ℝ)
          atTop (𝓝 ⟪p_lim - p_prev, θ_h⟫_ℝ) :=
        (hp_shift.sub tendsto_const_nhds).inner tendsto_const_nhds
      have hz_div : Tendsto (fun n ↦ HDiv.div (z_seq (n + 1))) atTop (𝓝 (HDiv.div z_lim)) := by
        have h0 := (HDiv.divL.continuous.tendsto z_lim).comp hz_shift
        simpa only [Function.comp_def, HDiv.divL_apply] using h0
      have hz1 : Tendsto (fun n ↦ ⟪HDiv.div (z_seq (n + 1)), θ_h⟫_ℝ)
          atTop (𝓝 ⟪HDiv.div z_lim, θ_h⟫_ℝ) :=
        hz_div.inner (tendsto_const_nhds (x := θ_h))
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul hp1)).add (tendsto_const_nhds.mul hz1)
    have hrhs_lim : Tendsto rhsFn atTop
        (𝓝 ((-α / lam) * (-α * ((1 / Δt) * ⟪p_lim - p_prev, θ_h⟫_ℝ) +
          lam * ((1 / Δt) * ⟪sobolevDivL ((u_lim : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)),
            θ_h⟫_ℝ)) + ⟪q_h, θ_h⟫_ℝ)) := by
      have hp0 : Tendsto (fun n ↦ ⟪p_seq n - p_prev, θ_h⟫_ℝ)
          atTop (𝓝 ⟪p_lim - p_prev, θ_h⟫_ℝ) :=
        (hp_lim.sub tendsto_const_nhds).inner tendsto_const_nhds
      have hu0 : Tendsto (fun n ↦
          ⟪sobolevDivL ((u_seq n : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ)
          atTop (𝓝 ⟪sobolevDivL ((u_lim : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ) :=
        ((sobolevDivL.continuous.tendsto _).comp
          (((continuous_subtype_val.tendsto u_lim).comp hu_lim).sub tendsto_const_nhds)).inner
          tendsto_const_nhds
      exact (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hp0)).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.mul hu0)))).add tendsto_const_nhds
    have heq := tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr fun n ↦ ((htraj n).1.2.2.1 θ_h hθ).symm)
    have hcancel :
        (1 / M + c_f * φ_0 + α ^ 2 / lam) * ((1 / Δt) * ⟪p_lim - p_prev, θ_h⟫_ℝ) -
          (-α / lam) * (-α * ((1 / Δt) * ⟪p_lim - p_prev, θ_h⟫_ℝ)) =
          (1 / Δt) * ((1 / M + c_f * φ_0) * ⟪p_lim - p_prev, θ_h⟫_ℝ) := by
      field_simp [hlam.ne', hΔt.ne']; ring
    have hdiv_cancel :
        (-α / lam) * (lam * ((1 / Δt) *
          ⟪sobolevDivL ((u_lim : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ)) =
          -(α / Δt) *
            ⟪sobolevDivL ((u_lim : SobolevH1Vec Ω) - (u_prev : SobolevH1Vec Ω)), θ_h⟫_ℝ := by
      field_simp [hlam.ne', hΔt.ne']
    linarith
  · have hval : Tendsto (fun n ↦ HDiv.value (z_seq (n + 1))) atTop (𝓝 (HDiv.value z_lim)) := by
      have h0 := (HDiv.valueL.continuous.tendsto z_lim).comp hz_shift
      simpa only [Function.comp_def, HDiv.valueL_apply] using h0
    have hop : Tendsto (fun n ↦ invPermOp hK Ω.isOpen.measurableSet (HDiv.value (z_seq (n + 1))))
        atTop (𝓝 (invPermOp hK Ω.isOpen.measurableSet (HDiv.value z_lim))) :=
      ((invPermOp hK Ω.isOpen.measurableSet).continuous.tendsto _).comp hval
    have hlhs_lim : Tendsto (fun n ↦
          ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value (z_seq (n + 1))), HDiv.value r_h⟫_ℝ)
          atTop (𝓝 ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value z_lim), HDiv.value r_h⟫_ℝ) :=
      hop.inner tendsto_const_nhds
    have hrhs_lim : Tendsto (fun n ↦
        ⟪p_seq (n + 1), HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)
        atTop (𝓝 (⟪p_lim, HDiv.div r_h⟫_ℝ + ⟪gravGrad, HDiv.value r_h⟫_ℝ)) :=
      (hp_shift.inner tendsto_const_nhds).add tendsto_const_nhds
    exact tendsto_nhds_unique hlhs_lim
      (hrhs_lim.congr fun n ↦ ((htraj n).1.2.2.2 r_h hr).symm)

end LimitConsistency

end Papers.arxiv_2407_13459

end
