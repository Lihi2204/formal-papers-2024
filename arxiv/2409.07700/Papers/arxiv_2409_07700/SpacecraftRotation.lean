module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07700.Defs
public import Papers.arxiv_2409_07700.Preliminaries
public import Papers.arxiv_2409_07700.DisturbanceRobustness
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Geometry.Convex.Zonotope
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rigid Body Spacecraft Rotation Example

Formalization of Section V-B (`sections/05_NumericalExamples.tex`) of
`arXiv:2409.07700v1`: rigid body spacecraft angular-velocity dynamics under bounded torque inputs
and additive disturbances.

## Main declarations

* **System dynamics and barrier definitions**: `cross3`, `scInputSet`, `scDrift`, `scControlMat`,
  `scBackupCtrl`, `scSafeBarrier`, `scBackupBarrier`, `scNominalFlow`, `scPrimaryCtrl`.
* **Polytopic torque bounds**: `isPolytope_scInputSet`, `convex_scInputSet`, `isCompact_scInputSet`.
* **Feedback linearization and set inclusion**: `sc_closedLoopField_eq`,
  `superlevelSet_scBackupBarrier_subset_scSafeBarrier`,
  `norm_le_of_mem_superlevelSet_scBackupBarrier`.
* **Boundary barrier condition and robust forward invariance**:
  `fderiv_scBackupBarrier_nonneg_of_eq_zero`, `isRobustBackupInvariant_scBackupBarrier`.
* **Strong contraction and Eq.**:
  `sc_isStronglyContractingAutonomousOn`, `sc_contraction_deviation_bound`,
  `sc_closedLoop_contraction_deviation_bound`.
* **Simulation parameters and disturbance check**: `scSimInertia`, `scSimInertia_posDef`,
  `five_le_scSimInertia_eigenvalues₀_last`, `scSimInertia_eigenvalues₀_zero_le_twelve`,
  `scSim_backup_subset_safe_cond`, `scSim_gain_cond`, `scSimDisturbanceVec`,
  `scSimDisturbance`, `isPiecewiseContinuousVec_scSimDisturbance`, `norm_scSimDisturbance_le`,
  `scSim_robust_safety`.

## Source correspondence

* `sections/05_NumericalExamples.tex` (`\label{sec: spacecraft}`, lines 34–73): Euler rigid body
  rotational equations of motion,
  cubic control torque set $\mathcal{U} = [-1, 1]^3$, feedback-linearizing backup controller
  $\boldsymbol{u}_{\mathrm{b}}(\boldsymbol{\omega}) = -k_b \boldsymbol{J}\boldsymbol{\omega} +
  \boldsymbol{\omega} \times \boldsymbol{J}\boldsymbol{\omega}$, rotational-energy backup set
  $\mathcal{C}_{\mathrm{B}}$ invariance for
  $k_b > \lambda_{\max}\xi / \sqrt{2\gamma\lambda_{\min}}$, strong contraction rate $k_b$, and
  the diagonal inertia matrix $\boldsymbol{J} = \mathrm{diag}(12, 12, 5)$ and time-varying unit
  disturbance simulation parameters.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology Pointwise

namespace Papers.arxiv_2409_07700

/-! ## 1. Cross Product on `EuclideanSpace ℝ (Fin 3)` and Spacecraft Definitions -/

section Definitions

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Definitional equality for `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl

@[simp, grind =]
theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 u v i = (u.ofLp ⨯₃ v.ofLp) i := rfl

@[simp, grind =]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; simp [cross3_def]

@[simp, grind =]
theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 u v, u⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, cross3_def, crossProduct, Fin.sum_univ_three]
  ring

@[simp, grind =]
theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_cross3_left u v

/-- Admissible control torque hypercube `[-1, 1]^3` in `EuclideanSpace ℝ (Fin 3)`. -/
def scInputSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | ∀ i : Fin 3, -1 ≤ u i ∧ u i ≤ 1}

/-- Definitional equality for `scInputSet`. -/
theorem scInputSet_def :
    scInputSet = {u : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, -1 ≤ u i ∧ u i ≤ 1} := rfl

@[simp, grind =]
theorem mem_scInputSet_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ scInputSet ↔ ∀ i : Fin 3, -1 ≤ u i ∧ u i ≤ 1 := Iff.rfl

/-- Zero torque belongs to `scInputSet`. -/
theorem zero_mem_scInputSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ scInputSet := fun _ ↦ by norm_num

/-- Drift vector field `J⁻¹ (-ω × J ω)` of Euler's rigid-body rotational equations. -/
noncomputable def scDrift (J : Matrix (Fin 3) (Fin 3) ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  J⁻¹.toEuclideanLin (-cross3 ω (J.toEuclideanLin ω))

/-- Definitional equality for `scDrift`. -/
theorem scDrift_def (J : Matrix (Fin 3) (Fin 3) ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scDrift J ω = J⁻¹.toEuclideanLin (-cross3 ω (J.toEuclideanLin ω)) := rfl

@[simp, grind =]
theorem scDrift_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scDrift J ω = J⁻¹.toEuclideanLin (-cross3 ω (J.toEuclideanLin ω)) := rfl

/-- Constant input matrix `g(ω) = J⁻¹` of Euler's rotational equations. -/
noncomputable def scControlMat (J : Matrix (Fin 3) (Fin 3) ℝ) (_ : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  J⁻¹

/-- Definitional equality for `scControlMat`. -/
theorem scControlMat_def (J : Matrix (Fin 3) (Fin 3) ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scControlMat J ω = J⁻¹ := rfl

@[simp, grind =]
theorem scControlMat_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scControlMat J ω = J⁻¹ := rfl

/-- Feedback-linearizing backup control law `u_b(ω) = -k_b J ω + ω × J ω`. -/
noncomputable def scBackupCtrl (J : Matrix (Fin 3) (Fin 3) ℝ) (k_b : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-k_b) • J.toEuclideanLin ω + cross3 ω (J.toEuclideanLin ω)

/-- Definitional equality for `scBackupCtrl`. -/
theorem scBackupCtrl_def (J : Matrix (Fin 3) (Fin 3) ℝ) (k_b : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    scBackupCtrl J k_b ω = (-k_b) • J.toEuclideanLin ω + cross3 ω (J.toEuclideanLin ω) := rfl

@[simp, grind =]
theorem scBackupCtrl_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (k_b : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    scBackupCtrl J k_b ω = (-k_b) • J.toEuclideanLin ω + cross3 ω (J.toEuclideanLin ω) := rfl

/-- Safe barrier function `h(ω) = ω_max^2 - ‖ω‖^2`. -/
noncomputable def scSafeBarrier (ω_max : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ω_max ^ 2 - ‖ω‖ ^ 2

/-- Definitional equality for `scSafeBarrier`. -/
theorem scSafeBarrier_def (ω_max : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scSafeBarrier ω_max ω = ω_max ^ 2 - ‖ω‖ ^ 2 := rfl

@[simp, grind =]
theorem scSafeBarrier_apply (ω_max : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scSafeBarrier ω_max ω = ω_max ^ 2 - ‖ω‖ ^ 2 := rfl

theorem mem_superlevelSet_scSafeBarrier_iff {ω_max : ℝ} {ω : EuclideanSpace ℝ (Fin 3)} :
    ω ∈ superlevelSet univ (scSafeBarrier ω_max) ↔ ‖ω‖ ^ 2 ≤ ω_max ^ 2 := by
  simp [superlevelSet_def]

/-- Rotational-energy backup barrier `h_b(ω) = γ - (1 / 2) ⟪ω, J ω⟫`. -/
noncomputable def scBackupBarrier (J : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  γ - (1 / 2 : ℝ) * ⟪ω, J.toEuclideanLin ω⟫_ℝ

/-- Definitional equality for `scBackupBarrier`. -/
theorem scBackupBarrier_def (J : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    scBackupBarrier J γ ω = γ - (1 / 2 : ℝ) * ⟪ω, J.toEuclideanLin ω⟫_ℝ := rfl

@[simp, grind =]
theorem scBackupBarrier_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    scBackupBarrier J γ ω = γ - (1 / 2 : ℝ) * ⟪ω, J.toEuclideanLin ω⟫_ℝ := rfl

theorem mem_superlevelSet_scBackupBarrier_iff {J : Matrix (Fin 3) (Fin 3) ℝ} {γ : ℝ}
    {ω : EuclideanSpace ℝ (Fin 3)} :
    ω ∈ superlevelSet univ (scBackupBarrier J γ) ↔
      (1 / 2 : ℝ) * ⟪ω, J.toEuclideanLin ω⟫_ℝ ≤ γ := by
  simp [superlevelSet_def]

/-- Closed-form nominal backup flow `φ^n_b(τ, ω) = exp(-k_b τ) • ω` of `f_cl(ω) = -k_b ω`. -/
noncomputable def scNominalFlow (k_b τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-k_b * τ) • ω

/-- Definitional equality for `scNominalFlow`. -/
theorem scNominalFlow_def (k_b τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scNominalFlow k_b τ ω = Real.exp (-k_b * τ) • ω := rfl

@[simp, grind =]
theorem scNominalFlow_apply (k_b τ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scNominalFlow k_b τ ω = Real.exp (-k_b * τ) • ω := rfl

theorem scNominalFlow_zero (k_b : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    scNominalFlow k_b 0 ω = ω := by
  simp

/-- Primary control law `u_p(t) = sin([t/2, t/2 - π/4, t/4 + π/4]ᵀ)`. -/
noncomputable def scPrimaryCtrl (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (t / 2), Real.sin (t / 2 - Real.pi / 4),
    Real.sin (t / 4 + Real.pi / 4)]

/-- Definitional equality for `scPrimaryCtrl`. -/
theorem scPrimaryCtrl_def (t : ℝ) :
    scPrimaryCtrl t = WithLp.toLp 2 ![Real.sin (t / 2), Real.sin (t / 2 - Real.pi / 4),
      Real.sin (t / 4 + Real.pi / 4)] := rfl

/-- The primary controller output always lies in the admissible torque hypercube `scInputSet`. -/
theorem scPrimaryCtrl_mem_scInputSet (t : ℝ) : scPrimaryCtrl t ∈ scInputSet := fun i ↦ by
  fin_cases i <;> exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

end Definitions

/-! ## 2. Polytopic Structure of the Control Torque Hypercube -/

section InputPolytope

private noncomputable def coordAxisSegment (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  segment ℝ (-EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private lemma mem_coordAxisSegment_iff {i : Fin 3} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ coordAxisSegment i ↔ -1 ≤ v i ∧ v i ≤ 1 ∧ ∀ j : Fin 3, j ≠ i → v j = 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_, fun j hji ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      linarith
    · simp [hji]
  · rintro ⟨hlo, hhi, hzero⟩
    refine ⟨(1 - v i) / 2, (1 + v i) / 2, by linarith, by linarith, by ring, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.single_apply, ↓reduceIte, smul_eq_mul]
      ring
    · simp [hji, hzero j hji]

private lemma scInputSet_eq_minkowski_segments :
    scInputSet = (coordAxisSegment 0 + coordAxisSegment 1) + coordAxisSegment 2 := by
  ext u
  rw [mem_scInputSet_iff]
  constructor
  · intro hu
    refine ⟨(u 0) • EuclideanSpace.single 0 1 + (u 1) • EuclideanSpace.single 1 1,
      ⟨(u 0) • EuclideanSpace.single 0 1,
        mem_coordAxisSegment_iff.mpr ⟨by simp [(hu 0).1], by simp [(hu 0).2],
          fun j hj ↦ by simp [hj]⟩,
        (u 1) • EuclideanSpace.single 1 1,
        mem_coordAxisSegment_iff.mpr ⟨by simp [(hu 1).1], by simp [(hu 1).2],
          fun j hj ↦ by simp [hj]⟩, rfl⟩,
      (u 2) • EuclideanSpace.single 2 1,
      mem_coordAxisSegment_iff.mpr ⟨by simp [(hu 2).1], by simp [(hu 2).2],
          fun j hj ↦ by simp [hj]⟩, ?_⟩
    ext j
    fin_cases j <;> simp
  · rintro ⟨_, ⟨v₀, hv₀, v₁, hv₁, rfl⟩, v₂, hv₂, rfl⟩ i
    obtain ⟨h0lo, h0hi, h0z⟩ := mem_coordAxisSegment_iff.mp hv₀
    obtain ⟨h1lo, h1hi, h1z⟩ := mem_coordAxisSegment_iff.mp hv₁
    obtain ⟨h2lo, h2hi, h2z⟩ := mem_coordAxisSegment_iff.mp hv₂
    fin_cases i
    · have h1 : v₁ 0 = 0 := h1z 0 (by decide)
      have h2 : v₂ 0 = 0 := h2z 0 (by decide)
      change -1 ≤ v₀ 0 + v₁ 0 + v₂ 0 ∧ v₀ 0 + v₁ 0 + v₂ 0 ≤ 1
      constructor <;> linarith
    · have h0 : v₀ 1 = 0 := h0z 1 (by decide)
      have h2 : v₂ 1 = 0 := h2z 1 (by decide)
      change -1 ≤ v₀ 1 + v₁ 1 + v₂ 1 ∧ v₀ 1 + v₁ 1 + v₂ 1 ≤ 1
      constructor <;> linarith
    · have h0 : v₀ 2 = 0 := h0z 2 (by decide)
      have h1 : v₁ 2 = 0 := h1z 2 (by decide)
      change -1 ≤ v₀ 2 + v₁ 2 + v₂ 2 ∧ v₀ 2 + v₁ 2 + v₂ 2 ≤ 1
      constructor <;> linarith

/-- The admissible control torque box `scInputSet = [-1, 1]^3` is a convex polytope
(`Convex.IsPolytope`), realized as the Minkowski sum of the three coordinate segments. -/
theorem isPolytope_scInputSet : Convex.IsPolytope scInputSet := by
  rw [scInputSet_eq_minkowski_segments]
  exact ((Convex.isPolytope_segment _ _).add (Convex.isPolytope_segment _ _)).add
    (Convex.isPolytope_segment _ _)

/-- The admissible control torque set `scInputSet` is convex. -/
theorem convex_scInputSet : Convex ℝ scInputSet := isPolytope_scInputSet.convex

/-- The admissible control torque set `scInputSet` is compact. -/
theorem isCompact_scInputSet : IsCompact scInputSet := isPolytope_scInputSet.isCompact

end InputPolytope

/-! ## 3. Closed-Loop Feedback Linearization and Backup-to-Safe Set Inclusion -/

section ClosedLoopAndInclusion

private lemma posDef_eigenvalues₀_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (k : Fin 3) : 0 < hJ.isHermitian.eigenvalues₀ k := by
  have h1 := (hJ.isHermitian.posDef_iff_eigenvalues_pos.mp hJ)
    (Fintype.equivOfCardEq (Fintype.card_fin 3) (k.cast (Fintype.card_fin 3).symm))
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h1
  exact h1

/-- **Closed-Loop Feedback Linearization Cancellation**: for any
positive-definite inertia matrix `J`, substituting `u_b(ω) = -k_b J ω + ω × J ω` into Euler's
equations cancels the gyroscopic term `ω × J ω` and yields `f_cl(ω) = -k_b ω`. -/
theorem sc_closedLoopField_eq {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) (k_b : ℝ)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    closedLoopField (scDrift J) (scControlMat J) (scBackupCtrl J k_b) ω = (-k_b) • ω := by
  have hdet : J.det ≠ 0 := hJ.det_pos.ne'
  have hinv_cancel : J⁻¹.toEuclideanLin (J.toEuclideanLin ω) = ω := by
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) J ω) =
        (Matrix.toEuclideanCLE (𝕜 := ℝ) J hdet).symm
          (Matrix.toEuclideanCLE (𝕜 := ℝ) J hdet ω) := by
      rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply]
      rfl
    change Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) J ω) = ω
    rw [h2, ContinuousLinearEquiv.symm_apply_apply]
  simp only [closedLoopField_apply, scDrift_apply, scControlMat_apply, scBackupCtrl_apply,
    ← map_add, neg_add_cancel_comm_assoc, map_smul, hinv_cancel]

/-- **Backup-to-Safe Set Inclusion**: if `J` is positive definite and
`2 * γ ≤ λ_min(J) * ω_max ^ 2`, then the rotational-energy backup set
`superlevelSet univ (scBackupBarrier J γ)` is contained in
`superlevelSet univ (scSafeBarrier ω_max)`. -/
theorem superlevelSet_scBackupBarrier_subset_scSafeBarrier {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) {γ ω_max : ℝ}
    (hγ : 2 * γ ≤ hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * ω_max ^ 2) :
    superlevelSet univ (scBackupBarrier J γ) ⊆ superlevelSet univ (scSafeBarrier ω_max) := by
  intro ω hω
  rw [mem_superlevelSet_scBackupBarrier_iff] at hω
  rw [mem_superlevelSet_scSafeBarrier_iff]
  have hray : hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * ‖ω‖ ^ 2 ≤
      ⟪ω, J.toEuclideanLin ω⟫_ℝ :=
    hJ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin ω
  have hlam_pos : 0 < hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ :=
    posDef_eigenvalues₀_pos hJ ⟨2, by decide⟩
  have hmul : hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * ‖ω‖ ^ 2 ≤
      hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * ω_max ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left hmul hlam_pos

/-- Angular-velocity norm bound `‖ω‖ ≤ ω_max` on `superlevelSet univ (scBackupBarrier J γ)` when
`0 ≤ ω_max` and `2 * γ ≤ λ_min(J) * ω_max ^ 2`. -/
theorem norm_le_of_mem_superlevelSet_scBackupBarrier {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) {γ ω_max : ℝ} (hω_max : 0 ≤ ω_max)
    (hγ : 2 * γ ≤ hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * ω_max ^ 2)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ∈ superlevelSet univ (scBackupBarrier J γ)) :
    ‖ω‖ ≤ ω_max := by
  have hsq : ‖ω‖ ^ 2 ≤ ω_max ^ 2 :=
    mem_superlevelSet_scSafeBarrier_iff.mp
      (superlevelSet_scBackupBarrier_subset_scSafeBarrier hJ hγ hω)
  exact le_of_pow_le_pow_left₀ two_ne_zero hω_max hsq

end ClosedLoopAndInclusion

/-! ## 4. Derivative of `scBackupBarrier` and Robust Forward Invariance of
$\mathcal{C}_{\mathrm{B}}$ -/

section BackupInvariance

/-- Fréchet derivative of `scBackupBarrier J γ` for a symmetric (`IsHermitian`) inertia matrix `J`:
`HasFDerivAt (scBackupBarrier J γ) (-(innerSL ℝ (J.toEuclideanLin ω))) ω`. -/
theorem hasFderivAt_scBackupBarrier {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (γ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (scBackupBarrier J γ) (-(innerSL ℝ (J.toEuclideanLin ω))) ω := by
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) J
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ω := hasFDerivAt_id ω
  have hquad := hid.inner ℝ T.hasFDerivAt
  have hbar := (hquad.const_mul (1 / 2 : ℝ)).const_sub γ
  refine hbar.congr_fderiv ?_
  ext v
  simp only [neg_apply, innerSL_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  have hTv : T v = J.toEuclideanLin v := Matrix.toEuclideanCLM_apply J v
  have hTω : T ω = J.toEuclideanLin ω := Matrix.toEuclideanCLM_apply J ω
  rw [hTv, hTω, real_inner_comm v (J.toEuclideanLin ω)]
  linarith [real_inner_comm ω (J.toEuclideanLin v),
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hJ v ω]

/-- Pointwise evaluation of `fderiv ℝ (scBackupBarrier J γ) ω v` for symmetric `J`. -/
theorem fderiv_scBackupBarrier_apply {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (γ : ℝ) (ω v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (scBackupBarrier J γ) ω v = -⟪J.toEuclideanLin ω, v⟫_ℝ := by
  rw [(hasFderivAt_scBackupBarrier hJ γ ω).fderiv, neg_apply, innerSL_apply_apply]

private lemma inner_toEuclideanLin_le_kb_mul_inner_of_quad_ge {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) {γ ξ k_b : ℝ} (hγ : 0 < γ) (hξ : 0 ≤ ξ)
    (hk : hJ.isHermitian.eigenvalues₀ ⟨0, by decide⟩ * ξ /
        Real.sqrt (2 * γ * hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩) ≤ k_b)
    {ω d_x : EuclideanSpace ℝ (Fin 3)} (hd_x : ‖d_x‖ ≤ ξ)
    (hquad : 2 * γ ≤ ⟪ω, J.toEuclideanLin ω⟫_ℝ) :
    ⟪J.toEuclideanLin ω, d_x⟫_ℝ ≤ k_b * ⟪ω, J.toEuclideanLin ω⟫_ℝ := by
  set lamMin := hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩
  set lamMax := hJ.isHermitian.eigenvalues₀ ⟨0, by decide⟩
  set Q := ⟪ω, J.toEuclideanLin ω⟫_ℝ
  have hlamMin_pos : 0 < lamMin := posDef_eigenvalues₀_pos hJ ⟨2, by decide⟩
  have hlamMax_pos : 0 < lamMax := posDef_eigenvalues₀_pos hJ ⟨0, by decide⟩
  have hsqrt_pos : 0 < Real.sqrt (2 * γ * lamMin) := by positivity
  have hkb_nn : 0 ≤ k_b := (by positivity : 0 ≤ lamMax * ξ / Real.sqrt (2 * γ * lamMin)).trans hk
  have hray : lamMin * ‖ω‖ ^ 2 ≤ Q :=
    hJ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin ω
  have hQ_pos : 0 < Q := by linarith
  have hsqrtQ_pos : 0 < Real.sqrt (Q * lamMin) := by positivity
  have hnorm_bound : lamMin * ‖ω‖ ≤ Real.sqrt (Q * lamMin) := by
    have hsq : (lamMin * ‖ω‖) ^ 2 ≤ (Real.sqrt (Q * lamMin)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hsqrt_mono : Real.sqrt (2 * γ * lamMin) ≤ Real.sqrt (Q * lamMin) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hquad hlamMin_pos.le)
  have hgain : lamMax * ξ ≤ k_b * Real.sqrt (Q * lamMin) := by
    have h1 : lamMax * ξ ≤ k_b * Real.sqrt (2 * γ * lamMin) := (div_le_iff₀ hsqrt_pos).mp hk
    exact h1.trans (mul_le_mul_of_nonneg_left hsqrt_mono hkb_nn)
  have hcs : ⟪J.toEuclideanLin ω, d_x⟫_ℝ ≤ (lamMax * ξ) * ‖ω‖ := by
    have h1 := real_inner_le_norm (J.toEuclideanLin ω) d_x
    have h2 := hJ.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm ω
    have h3 : ‖J.toEuclideanLin ω‖ * ‖d_x‖ ≤ (lamMax * ‖ω‖) * ξ :=
      mul_le_mul h2 hd_x (norm_nonneg _) (by positivity)
    linarith [show (lamMax * ‖ω‖) * ξ = (lamMax * ξ) * ‖ω‖ by ring]
  have hsqrtQ_norm : Real.sqrt (Q * lamMin) * ‖ω‖ ≤ Q := by
    have hmul : lamMin * (Real.sqrt (Q * lamMin) * ‖ω‖) ≤ lamMin * Q := by
      calc lamMin * (Real.sqrt (Q * lamMin) * ‖ω‖)
          = Real.sqrt (Q * lamMin) * (lamMin * ‖ω‖) := by ring
        _ ≤ Real.sqrt (Q * lamMin) * Real.sqrt (Q * lamMin) :=
            mul_le_mul_of_nonneg_left hnorm_bound hsqrtQ_pos.le
        _ = (Real.sqrt (Q * lamMin)) ^ 2 := by ring
        _ = Q * lamMin := Real.sq_sqrt (by positivity)
        _ = lamMin * Q := by ring
    exact le_of_mul_le_mul_left hmul hlamMin_pos
  calc ⟪J.toEuclideanLin ω, d_x⟫_ℝ
      ≤ (lamMax * ξ) * ‖ω‖ := hcs
    _ ≤ (k_b * Real.sqrt (Q * lamMin)) * ‖ω‖ :=
        mul_le_mul_of_nonneg_right hgain (norm_nonneg _)
    _ = k_b * (Real.sqrt (Q * lamMin) * ‖ω‖) := by ring
    _ ≤ k_b * Q := mul_le_mul_of_nonneg_left hsqrtQ_norm hkb_nn

/-- **Boundary Barrier Inequality (`\label{sec: spacecraft}`, line 59)**: whenever
`k_b ≥ λ_max * ξ / Real.sqrt (2 * γ * λ_min)` (in particular whenever
`k_b > λ_max * ξ / Real.sqrt (2 * γ * λ_min)`), at every boundary point
`scBackupBarrier J γ ω = 0` and every disturbance `‖d_x‖ ≤ ξ`, the time derivative
`fderiv ℝ (scBackupBarrier J γ) ω ((-k_b) • ω + d_x)` is nonnegative. -/
theorem fderiv_scBackupBarrier_nonneg_of_eq_zero {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {γ ξ k_b : ℝ} (hγ : 0 < γ) (hξ : 0 ≤ ξ)
    (hk : hJ.isHermitian.eigenvalues₀ ⟨0, by decide⟩ * ξ /
        Real.sqrt (2 * γ * hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩) ≤ k_b)
    {ω d_x : EuclideanSpace ℝ (Fin 3)} (hbd : scBackupBarrier J γ ω = 0) (hd_x : ‖d_x‖ ≤ ξ) :
    0 ≤ fderiv ℝ (scBackupBarrier J γ) ω ((-k_b) • ω + d_x) := by
  rw [fderiv_scBackupBarrier_apply hJ.isHermitian, inner_add_right, inner_smul_right, neg_mul,
    neg_add, neg_neg, ← sub_eq_add_neg, real_inner_comm]
  have hquad : 2 * γ ≤ ⟪ω, J.toEuclideanLin ω⟫_ℝ := by
    have h0 := hbd; rw [scBackupBarrier_def] at h0; linarith
  linarith [inner_toEuclideanLin_le_kb_mul_inner_of_quad_ge hJ hγ hξ hk hd_x hquad]

/-- **Robust Forward Invariance of $\mathcal{C}_{\mathrm{B}}$ (`\label{sec: spacecraft}`,
line 59)**: for `J.PosDef`, `0 < γ`, `0 ≤ ξ`, and `k_b ≥ λ_max * ξ / Real.sqrt (2 * γ * λ_min)`
(holding for any `k_b > λ_max * ξ / Real.sqrt (2 * γ * λ_min)`), the rotational-energy backup set
`superlevelSet univ (scBackupBarrier J γ)` is robustly forward invariant under `ω ↦ (-k_b) • ω`
for all piecewise-continuous disturbances bounded by `ξ`. -/
theorem isRobustBackupInvariant_scBackupBarrier {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {γ ξ k_b : ℝ} (hγ : 0 < γ) (hξ : 0 ≤ ξ)
    (hk : hJ.isHermitian.eigenvalues₀ ⟨0, by decide⟩ * ξ /
        Real.sqrt (2 * γ * hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩) ≤ k_b) :
    IsRobustBackupInvariant (fun ω ↦ (-k_b) • ω) univ
      (superlevelSet univ (scBackupBarrier J γ)) ξ := by
  set lamMin := hJ.isHermitian.eigenvalues₀ ⟨2, by decide⟩
  set lamMax := hJ.isHermitian.eigenvalues₀ ⟨0, by decide⟩
  have hlamMin_pos : 0 < lamMin := posDef_eigenvalues₀_pos hJ ⟨2, by decide⟩
  have hlamMax_pos : 0 < lamMax := posDef_eigenvalues₀_pos hJ ⟨0, by decide⟩
  have hsqrt_pos : 0 < Real.sqrt (2 * γ * lamMin) := by positivity
  have hkb_nn : 0 ≤ k_b := (by positivity : 0 ≤ lamMax * ξ / Real.sqrt (2 * γ * lamMin)).trans hk
  rcases hkb_nn.eq_or_lt with hkb0 | hkb_pos
  · have hξ0 : ξ = 0 := by
      have hle : lamMax * ξ / Real.sqrt (2 * γ * lamMin) ≤ 0 := hkb0 ▸ hk
      have hmul : lamMax * ξ ≤ 0 := by
        have h1 := (div_le_iff₀ hsqrt_pos).mp (by simpa using hle)
        rwa [zero_mul] at h1
      exact le_antisymm (nonpos_of_mul_nonpos_right hmul hlamMax_pos) hξ
    intro ω₀ hω₀ d _ hd_bd T hT γ_sol hγ_sol t ht
    have hd0 : ∀ s, d s = 0 := fun s ↦ norm_le_zero_iff.mp (hξ0 ▸ hd_bd s)
    have hsol' : IsPiecewiseODESolOn (fun ω : EuclideanSpace ℝ (Fin 3) ↦ 0) (fun _ ↦ 0)
        univ ω₀ 0 T γ_sol := by
      rcases hγ_sol with ⟨h1, h2, h3, h4, s, hderiv⟩
      exact ⟨h1, h2, h3, h4, s, fun r hr hrs ↦ by
        have h := hderiv r hr hrs
        simpa only [← hkb0, neg_zero, zero_smul, hd0 r, add_zero] using h⟩
    have hconst : IsPiecewiseODESolOn (fun ω : EuclideanSpace ℝ (Fin 3) ↦ 0) (fun _ ↦ 0)
        univ ω₀ 0 T (fun _ ↦ ω₀) :=
      ⟨hT, rfl, continuousOn_const, fun _ _ ↦ mem_univ _, ∅, fun r _ _ ↦ by
        simpa only [add_zero] using hasDerivAt_const r ω₀⟩
    have hdev := norm_sub_le_gronwallDeviationBound (ξ := 0)
      (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 3)))
      (fun r _ ↦ by simp) hconst hsol' t ht
    simp only [NNReal.coe_zero, gronwallDeviationBound_def, ↓reduceIte, zero_mul] at hdev
    have heq_ω₀ : γ_sol t = ω₀ := (sub_eq_zero.mp (norm_le_zero_iff.mp hdev)).symm
    rwa [heq_ω₀]
  · have hcbf : ∀ d' : ℝ → EuclideanSpace ℝ (Fin 3), (∀ s, ‖d' s‖ ≤ ξ) →
        ∀ ω ∈ (univ : Set (EuclideanSpace ℝ (Fin 3))), ∀ s,
          -(k_b * scBackupBarrier J γ ω) ≤
            fderiv ℝ (scBackupBarrier J γ) ω ((-k_b) • ω + d' s) := by
      intro d' hd'_bd ω _ s
      rw [fderiv_scBackupBarrier_apply hJ.isHermitian, inner_add_right, inner_smul_right,
        neg_mul, neg_add, neg_neg, ← sub_eq_add_neg, scBackupBarrier_def]
      set Q := ⟪ω, J.toEuclideanLin ω⟫_ℝ
      have hcomm : ⟪J.toEuclideanLin ω, ω⟫_ℝ = Q := real_inner_comm _ _
      have hray : lamMin * ‖ω‖ ^ 2 ≤ Q :=
        hJ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin ω
      have hamgm_sq : 0 ≤ (Real.sqrt (2 * γ * lamMin) - lamMin * ‖ω‖) ^ 2 := sq_nonneg _
      have hsq_eq : (Real.sqrt (2 * γ * lamMin)) ^ 2 = 2 * γ * lamMin :=
        Real.sq_sqrt (by positivity)
      have hquad_bound : Real.sqrt (2 * γ * lamMin) * ‖ω‖ ≤ γ + (1 / 2 : ℝ) * Q := by
        have hmul2 : 2 * lamMin * (Real.sqrt (2 * γ * lamMin) * ‖ω‖) ≤
            2 * lamMin * (γ + (1 / 2 : ℝ) * Q) := by
          nlinarith [mul_le_mul_of_nonneg_left hray hlamMin_pos.le]
        exact le_of_mul_le_mul_left hmul2 (by positivity)
      have hgain : lamMax * ξ ≤ k_b * Real.sqrt (2 * γ * lamMin) :=
        (div_le_iff₀ hsqrt_pos).mp hk
      have hcs : ⟪J.toEuclideanLin ω, d' s⟫_ℝ ≤ (lamMax * ξ) * ‖ω‖ := by
        have h1 := real_inner_le_norm (J.toEuclideanLin ω) (d' s)
        have h2 := hJ.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm ω
        have h3 := mul_le_mul h2 (hd'_bd s) (norm_nonneg _) (by positivity)
        linarith [show (lamMax * ‖ω‖) * ξ = (lamMax * ξ) * ‖ω‖ by ring]
      have hinner_bd : ⟪J.toEuclideanLin ω, d' s⟫_ℝ ≤ k_b * (γ + (1 / 2 : ℝ) * Q) := by
        have hmul : lamMin * ⟪J.toEuclideanLin ω, d' s⟫_ℝ ≤
            lamMin * (k_b * (γ + (1 / 2 : ℝ) * Q)) := by
          calc lamMin * ⟪J.toEuclideanLin ω, d' s⟫_ℝ
              ≤ lamMin * ((lamMax * ξ) * ‖ω‖) := mul_le_mul_of_nonneg_left hcs hlamMin_pos.le
            _ = (lamMax * ξ) * (lamMin * ‖ω‖) := by ring
            _ ≤ (k_b * Real.sqrt (2 * γ * lamMin)) * (lamMin * ‖ω‖) :=
                mul_le_mul_of_nonneg_right hgain (by positivity)
            _ = lamMin * (k_b * (Real.sqrt (2 * γ * lamMin) * ‖ω‖)) := by ring
            _ ≤ lamMin * (k_b * (γ + (1 / 2 : ℝ) * Q)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_bound hkb_pos.le)
                  hlamMin_pos.le
        exact le_of_mul_le_mul_left hmul hlamMin_pos
      rw [hcomm]
      linarith [show -(k_b * (γ - (1 / 2 : ℝ) * Q)) =
        k_b * Q - k_b * (γ + (1 / 2 : ℝ) * Q) by ring]
    intro ω₀ hω₀ d _ hd_bd T _ γ_sol hγ_sol t ht
    exact isPiecewiseODESolOn_superlevelSet_of_extendedClassKInf
      (isExtendedClassKInf_mul_left hkb_pos)
      (fun x _ ↦ (hasFderivAt_scBackupBarrier hJ.isHermitian γ x).fderiv ▸
        hasFderivAt_scBackupBarrier hJ.isHermitian γ x)
      (hcbf d hd_bd) hω₀ hγ_sol t ht

end BackupInvariance

/-! ## 5. Strong Contraction and Eq. -/

section Contraction

/-- **Strong Infinitesimal Contraction**: for `0 < k_b`, the
feedback-linearized closed-loop field `ω ↦ (-k_b) • ω` is strongly contracting on `univ` with
contraction rate `k_b`. -/
theorem sc_isStronglyContractingAutonomousOn {k_b : ℝ} (hk : 0 < k_b) :
    ODE.IsStronglyContractingAutonomousOn univ k_b
      (fun ω : EuclideanSpace ℝ (Fin 3) ↦ (-k_b) • ω) := by
  rw [ODE.isStronglyContractingAutonomousOn_iff]
  refine ⟨hk, fun ω _ ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-k_b) • (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hfderiv : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (-k_b) • z) ω = L := by
    have hL : (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
        fun z : EuclideanSpace ℝ (Fin 3) ↦ (-k_b) • z := by
      ext z i; simp [L]
    rw [← hL, L.fderiv]
  rw [hfderiv, ContinuousLinearMap.logNorm_smul_one]

/-- **Contraction Flow Deviation Bound**: for `0 < k_b` and any
nominal and disturbed piecewise ODE trajectories `φ_n`, `φ_d` of `ω ↦ (-k_b) • ω` starting at `ω`
with disturbance bound `‖d t‖ ≤ ξ`,
`‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ = (ξ / k_b) * (1 - exp (-k_b * τ))` for all
`τ ∈ Icc 0 T`. -/
theorem sc_contraction_deviation_bound {k_b ξ T : ℝ} (hk : 0 < k_b)
    {d : ℝ → EuclideanSpace ℝ (Fin 3)} (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ)
    {X : Set (EuclideanSpace ℝ (Fin 3))} {ω : EuclideanSpace ℝ (Fin 3)}
    {φ_n φ_d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ_n : IsPiecewiseODESolOn (fun z ↦ (-k_b) • z) (fun _ ↦ 0) X ω 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn (fun z ↦ (-k_b) • z) d X ω 0 T φ_d) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (-k_b) • (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hL : (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ (-k_b) • z := by
    ext z i; simp [L]
  exact norm_sub_le_contractionDeviationBound convex_univ
    (fun z _ ↦ hL ▸ L.differentiableAt)
    (sc_isStronglyContractingAutonomousOn hk) hd_bd hφ_n hφ_d
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)

/-- Specialization of `sc_contraction_deviation_bound` to the closed-loop spacecraft dynamics
`closedLoopField (scDrift J) (scControlMat J) (scBackupCtrl J k_b)` with explicit formula
`(ξ / k_b) * (1 - Real.exp (-k_b * τ))`. -/
theorem sc_closedLoop_contraction_deviation_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {k_b ξ T : ℝ} (hk : 0 < k_b) {d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ) {X : Set (EuclideanSpace ℝ (Fin 3))}
    {ω : EuclideanSpace ℝ (Fin 3)} {φ_n φ_d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ_n : IsPiecewiseODESolOn
      (closedLoopField (scDrift J) (scControlMat J) (scBackupCtrl J k_b)) (fun _ ↦ 0) X ω 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn
      (closedLoopField (scDrift J) (scControlMat J) (scBackupCtrl J k_b)) d X ω 0 T φ_d) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ (ξ / k_b) * (1 - Real.exp (-k_b * τ)) := by
  have hcl : closedLoopField (scDrift J) (scControlMat J) (scBackupCtrl J k_b) =
      fun z ↦ (-k_b) • z := funext (sc_closedLoopField_eq hJ k_b)
  rw [hcl] at hφ_n hφ_d
  intro τ hτ
  have h := sc_contraction_deviation_bound hk hd_bd hφ_n hφ_d τ hτ
  simpa only [contractionDeviationBound_def,
    ite_eq_right_iff.mpr fun h0 ↦ False.elim (hk.ne' h0)] using h

/-- The closed-form flow `scNominalFlow k_b τ ω` solves the nominal closed-loop ODE
`ω̇ = (-k_b) • ω` globally on `ℝ`. -/
theorem isGlobalPiecewiseODESol_scNominalFlow (k_b : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    IsGlobalPiecewiseODESol (fun z ↦ (-k_b) • z) (fun _ ↦ 0) univ ω
      (fun τ ↦ scNominalFlow k_b τ ω) := fun T hT ↦ by
  refine ⟨hT, scNominalFlow_zero k_b ω, ?_, fun _ _ ↦ mem_univ _, ∅, fun τ _ _ ↦ ?_⟩
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      continuous_const).continuousOn
  · have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-k_b * s)) (Real.exp (-k_b * τ) * (-k_b)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-k_b)).exp
    have h2 := h1.smul_const ω
    simp only [scNominalFlow_def, smul_smul, add_zero] at h2 ⊢
    convert h2 using 2
    ring

end Contraction

/-! ## 6. Simulation Parameters and Time-Varying Disturbance Verification -/

section SimulationParameters

/-- Simulation inertia tensor `J = diag(12, 12, 5)` (`\label{sec: spacecraft}`, line 67). -/
def scSimInertia : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![12, 12, 5]

/-- Definitional equality for `scSimInertia`. -/
theorem scSimInertia_def : scSimInertia = Matrix.diagonal ![12, 12, 5] := rfl

/-- The simulation inertia matrix `scSimInertia = diag(12, 12, 5)` is positive definite. -/
theorem scSimInertia_posDef : scSimInertia.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

/-- Lower bound `5 ≤ λ_min(scSimInertia)` on the smallest eigenvalue of `scSimInertia`. -/
theorem five_le_scSimInertia_eigenvalues₀_last :
    5 ≤ scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩ :=
  Matrix.le_eigenvalues₀_last_diagonal (d := ![12, 12, 5]) (c := 5) fun i ↦ by
    fin_cases i <;> norm_num

/-- Upper bound `λ_max(scSimInertia) ≤ 12` on the largest eigenvalue of `scSimInertia`. -/
theorem scSimInertia_eigenvalues₀_zero_le_twelve :
    scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨0, by decide⟩ ≤ 12 :=
  Matrix.eigenvalues₀_zero_diagonal_le (d := ![12, 12, 5]) (C := 12) fun i ↦ by
    fin_cases i <;> norm_num

/-- Backup-to-safe inclusion inequality `2 * γ ≤ λ_min(J) * ω_max ^ 2` for the simulation
parameters `γ = 2` and `ω_max = 1`. -/
theorem scSim_backup_subset_safe_cond :
    2 * (2 : ℝ) ≤ scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩ * (1 : ℝ) ^ 2 := by
  linarith [five_le_scSimInertia_eigenvalues₀_last]

/-- Backup gain inequality `λ_max(J) * ξ / √(2 * γ * λ_min(J)) < 1` for the simulation
parameters `γ = 2`, `ξ = 0.1`, and `k_b = 1`. -/
theorem scSim_gain_cond :
    scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨0, by decide⟩ * (0.1 : ℝ) /
      Real.sqrt (2 * 2 * scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩) < 1 := by
  have hmax := scSimInertia_eigenvalues₀_zero_le_twelve
  have hmin := five_le_scSimInertia_eigenvalues₀_last
  have hsqrt4 : (4 : ℝ) ≤
      Real.sqrt (2 * 2 * scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩) := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (4 : ℝ) = Real.sqrt 16 := h16.symm
      _ ≤ Real.sqrt (2 * 2 * scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩) :=
          Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos :
      0 < Real.sqrt (2 * 2 * scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨2, by decide⟩) := by
    linarith
  rw [div_lt_one hsqrt_pos]
  have hnum : scSimInertia_posDef.isHermitian.eigenvalues₀ ⟨0, by decide⟩ * (0.1 : ℝ) ≤ 1.2 :=
    (mul_le_mul_of_nonneg_right hmax (by norm_num)).trans_eq (by norm_num)
  exact hnum.trans_lt ((by norm_num : (1.2 : ℝ) < 4).trans_le hsqrt4)

/-- Unnormalized direction vector `v(t) = sin([t/2 + π/2, t/2, t/2 - π/2]ᵀ)` of the simulation
disturbance (`\label{sec: spacecraft}`, line 68). -/
noncomputable def scSimDisturbanceVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (t / 2 + Real.pi / 2), Real.sin (t / 2),
    Real.sin (t / 2 - Real.pi / 2)]

/-- Definitional equality for `scSimDisturbanceVec`. -/
theorem scSimDisturbanceVec_def (t : ℝ) :
    scSimDisturbanceVec t = WithLp.toLp 2 ![Real.sin (t / 2 + Real.pi / 2), Real.sin (t / 2),
      Real.sin (t / 2 - Real.pi / 2)] := rfl

/-- Time-varying simulation disturbance `d_x(t) = 0.1 * v(t) / ‖v(t)‖` (`ξ = 0.1`). -/
noncomputable def scSimDisturbance (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (0.1 : ℝ) • (‖scSimDisturbanceVec t‖⁻¹ • scSimDisturbanceVec t)

/-- Definitional equality for `scSimDisturbance`. -/
theorem scSimDisturbance_def (t : ℝ) :
    scSimDisturbance t = (0.1 : ℝ) • (‖scSimDisturbanceVec t‖⁻¹ • scSimDisturbanceVec t) := rfl

/-- The direction vector `scSimDisturbanceVec t` satisfies `1 ≤ ‖scSimDisturbanceVec t‖` for all
`t : ℝ` because its first two components are `cos(t/2)` and `sin(t/2)`. -/
theorem one_le_norm_scSimDisturbanceVec (t : ℝ) : 1 ≤ ‖scSimDisturbanceVec t‖ := by
  have hsq : 1 ≤ ‖scSimDisturbanceVec t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, scSimDisturbanceVec_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs,
      Real.sin_add_pi_div_two]
    have htrig := Real.cos_sq_add_sin_sq (t / 2)
    have h3 : 0 ≤ (Matrix.vecHead (Matrix.vecTail
        ![Real.sin (t / 2), Real.sin (t / 2 - Real.pi / 2)])) ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (scSimDisturbanceVec t)]

/-- Continuity of `scSimDisturbance` on `ℝ`. -/
theorem continuous_scSimDisturbance : Continuous scSimDisturbance := by
  have hv_eq : scSimDisturbanceVec = fun t ↦
      Real.sin (t / 2 + Real.pi / 2) • EuclideanSpace.single 0 1 +
      Real.sin (t / 2) • EuclideanSpace.single 1 1 +
      Real.sin (t / 2 - Real.pi / 2) • EuclideanSpace.single 2 1 := by
    ext t i
    fin_cases i <;> simp [scSimDisturbanceVec_def]
  have hv_cont : Continuous scSimDisturbanceVec := by
    rw [hv_eq]
    exact (((Real.continuous_sin.comp
        ((continuous_id.div_const 2).add continuous_const)).smul continuous_const).add
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).smul continuous_const)).add
      ((Real.continuous_sin.comp
        ((continuous_id.div_const 2).sub continuous_const)).smul continuous_const)
  exact ((hv_cont.norm.inv₀ fun t ↦ by linarith [one_le_norm_scSimDisturbanceVec t]).smul
    hv_cont).const_smul (0.1 : ℝ)

/-- The simulation disturbance `scSimDisturbance` is piecewise continuous on `ℝ`. -/
theorem isPiecewiseContinuousVec_scSimDisturbance :
    IsPiecewiseContinuousVec scSimDisturbance :=
  IsPiecewiseContinuousVec.of_continuous continuous_scSimDisturbance

/-- Exact Euclidean norm `‖scSimDisturbance t‖ = 0.1` for all `t : ℝ`. -/
theorem norm_scSimDisturbance_eq (t : ℝ) : ‖scSimDisturbance t‖ = 0.1 := by
  have hne : ‖scSimDisturbanceVec t‖ ≠ 0 := by
    linarith [one_le_norm_scSimDisturbanceVec t]
  rw [scSimDisturbance_def, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne, mul_one]

/-- Disturbance norm bound `∀ t, ‖scSimDisturbance t‖ ≤ 0.1` (`ξ = 0.1`). -/
theorem norm_scSimDisturbance_le (t : ℝ) : ‖scSimDisturbance t‖ ≤ 0.1 :=
  (norm_scSimDisturbance_eq t).le

/-- **End-to-End Simulation Safety and Contraction Bound**: with the
simulation parameters `J = diag(12, 12, 5)`, `ω_max = 1`, `γ = 2`, `ξ = 0.1`, `k_b = 1`, and
`T = 1.75`, any closed-loop trajectory under `scSimDisturbance` starting in
`superlevelSet univ (scBackupBarrier scSimInertia 2)` stays inside both
`superlevelSet univ (scBackupBarrier scSimInertia 2)` and `superlevelSet univ (scSafeBarrier 1)` on
`[0, 1.75]`, and deviates from `scNominalFlow 1 τ ω₀` by at most `0.1 * (1 - Real.exp (-τ))`. -/
theorem scSim_robust_safety {ω₀ : EuclideanSpace ℝ (Fin 3)}
    (hω₀ : ω₀ ∈ superlevelSet univ (scBackupBarrier scSimInertia 2))
    {γ_sol : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ_sol : IsPiecewiseODESolOn
      (closedLoopField (scDrift scSimInertia) (scControlMat scSimInertia)
        (scBackupCtrl scSimInertia 1))
      scSimDisturbance univ ω₀ 0 1.75 γ_sol) :
    ∀ τ ∈ Icc (0 : ℝ) 1.75,
      γ_sol τ ∈ superlevelSet univ (scBackupBarrier scSimInertia 2) ∧
      γ_sol τ ∈ superlevelSet univ (scSafeBarrier 1) ∧
      ‖scNominalFlow 1 τ ω₀ - γ_sol τ‖ ≤ 0.1 * (1 - Real.exp (-τ)) := by
  have hcl : closedLoopField (scDrift scSimInertia) (scControlMat scSimInertia)
      (scBackupCtrl scSimInertia 1) = fun z ↦ (-1 : ℝ) • z :=
    funext (sc_closedLoopField_eq scSimInertia_posDef 1)
  have hinv := isRobustBackupInvariant_scBackupBarrier scSimInertia_posDef
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 0.1) scSim_gain_cond.le
  have hdev := sc_closedLoop_contraction_deviation_bound scSimInertia_posDef
    (by norm_num : (0 : ℝ) < 1) (fun t _ ↦ norm_scSimDisturbance_le t)
    (hcl ▸ isGlobalPiecewiseODESol_scNominalFlow 1 ω₀ 1.75 (by norm_num)) hγ_sol
  intro τ hτ
  have hmem_b : γ_sol τ ∈ superlevelSet univ (scBackupBarrier scSimInertia 2) :=
    hinv ω₀ hω₀ scSimDisturbance isPiecewiseContinuousVec_scSimDisturbance
      norm_scSimDisturbance_le 1.75 (by norm_num) γ_sol (hcl ▸ hγ_sol) τ hτ
  have hmem_s : γ_sol τ ∈ superlevelSet univ (scSafeBarrier 1) :=
    superlevelSet_scBackupBarrier_subset_scSafeBarrier scSimInertia_posDef
      scSim_backup_subset_safe_cond hmem_b
  have hbound : ‖scNominalFlow 1 τ ω₀ - γ_sol τ‖ ≤ 0.1 * (1 - Real.exp (-τ)) := by
    simpa using hdev τ hτ
  exact ⟨hmem_b, hmem_s, hbound⟩

end SimulationParameters

end Papers.arxiv_2409_07700
