module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Conger, Yiheng Lin, Adam Wierman,
   Eric Mazumdar, "Characterizing Controllability and Observability for Systems with Locality,
   Communication, and Actuation Constraints", arXiv:2403.18956,
   https://arxiv.org/abs/2403.18956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18956.EllipsoidGeometry
public import Papers.arxiv_2403_18956.SLSConstraints

/-!
# Constrained Controllability/Observability Volumes, Reduction, and Algorithm 1

This module formalizes Section 3 and Sections 4.1–4.2 of Lauren Conger, Yiheng Lin, Adam Wierman,
and Eric Mazumdar, *Characterizing Controllability and Observability for Systems with Locality,
Communication, and Actuation Constraints* (`arXiv:2403.18956v1`):

1. **Constrained controllability and observability definitions (`Y_c`, `h_c`, `Y_o`, `h_o`)**:
   feasibility predicate `IsSLSInputFeasible`, quadratic control effort `slsControlEffort`,
   infimal cost `constrainedControllabilityCost` ($h_c$), exact attainment of `h_c(x₀)` under
   feasibility (`exists_minimizer_constrainedControllabilityCost`), constrained controllability
   ellipsoid `constrainedControllabilitySet` and volume `constrainedControllability` ($Y_c$), and
   observability duals `IsSLSObsFeasible`, `constrainedObservabilityCost` ($h_o$),
   `constrainedObservabilitySet`, `constrainedObservability` ($Y_o$), and Kalman transpose duality
   `constrainedObservability_eq_constrainedControllability_transpose`.
2. **Reduction theorem**: when $S_x = 0$, $S_u = 0$, and $A$ is invertible (`IsUnit A`),
   `constrainedControllability A B T 0 0 ^ 2 = classicalControllability A B T` (both when the
   horizon controllability matrix $D$ has full row rank and when it is rank-deficient), together
   with the observability dual `constrainedObservability_zero_zero_sq`.
3. **Closed-form ellipsoid computation (Algorithm 1 and Proposition 1)**: general kernel
   parameterization `(ω_i, V_i)` of each column constraint $S_i \Phi_i + C_i = 0$ and canonical
   construction (`algColParticularSol`, `algColNullBasisMatrix`, `algMatrixM`, `algMatrixN`,
   `algResidualMatrix`, `algVolume`), unconstrained least-squares reformulation off coordinate
   hyperplanes, and volume identity `Y_c = |(A^T).det| / √((Kᵀ * K).det)` (plus observability
   dual).

## Main declarations

- `IsSLSInputFeasible`, `isSLSInputFeasible_def`, `isSLSInputFeasible_iff`,
  `isSLSInputFeasible_zero_zero_iff`, `slsControlEffort`, `slsControlEffort_def`,
  `slsControlEffort_eq_dotProduct`, `slsControlEffort_nonneg`, `constrainedControllabilityCost`,
  `constrainedControllabilityCost_def`, `exists_minimizer_constrainedControllabilityCost`,
  `constrainedControllabilitySet`, `constrainedControllabilitySet_def`,
  `mem_constrainedControllabilitySet_iff`,
  `constrainedControllabilitySet_eq_empty_of_not_feasible`,
  `constrainedControllability`, `constrainedControllability_def`,
  `constrainedControllability_nonneg`, `constrainedControllability_eq_zero_of_not_feasible`.
- `IsSLSObsFeasible`, `isSLSObsFeasible_def`, `constrainedObservabilityCost`,
  `constrainedObservabilityCost_def`, `constrainedObservabilitySet`,
  `constrainedObservabilitySet_def`, `constrainedObservability`, `constrainedObservability_def`,
  `constrainedObservability_eq_constrainedControllability_transpose`.
- `constrainedControllability_zero_zero_sq`, `constrainedObservability_zero_zero_sq`.
- `algColParticularSol`, `algColParticularSol_spec`, `algColNullDim`, `algColNullBasisMatrix`,
  `algColNullBasisMatrix_mulVec_injective`, `algColNullBasisMatrix_range`, `algMatrixM`,
  `algMatrixM_def`, `algMatrixN`, `algMatrixN_def`, `algResidualMatrix`, `algResidualMatrix_def`,
  `algVolume`, `algVolume_def`, `constrainedControllabilityCost_eq_alg_residual_of_coord_ne_zero`,
  `constrainedControllability_eq_residual_volume`, `constrainedControllability_eq_algVolume`,
  `constrainedObservability_eq_algVolume`.

## Source correspondence

Formalizes `output.tex` (`arXiv:2403.18956v1`):
- Section 3, `\label{eq:controllability_SLS}` and `\label{eq:observability_SLS}`:
  `constrainedControllabilityCost`, `constrainedControllabilitySet`,
  `constrainedControllability`, `constrainedObservabilityCost`, `constrainedObservabilitySet`,
  `constrainedObservability`, `constrainedObservability_eq_constrainedControllability_transpose`.
- Section 4.1, Theorem 1: `constrainedControllability_zero_zero_sq`,
  `constrainedObservability_zero_zero_sq`.
- Section 4.2, Algorithm 1,
  and Proposition 1: `algColParticularSol`,
  `algColNullBasisMatrix`, `algMatrixM`, `algMatrixN`, `algResidualMatrix`, `algVolume`,
  `constrainedControllabilityCost_eq_alg_residual_of_coord_ne_zero`,
  `constrainedControllability_eq_residual_volume`, `constrainedControllability_eq_algVolume`,
  `constrainedObservability_eq_algVolume`.

## Formalization Notes

- In `\label{thm:reduction}`, $Y_c^2 = V_c$ holds for all $B$ provided $A$ is invertible
  (`IsUnit A`); singular $A$ with $V_c > 0$ yields $Y_c = 0 \ne V_c$ (`PowerGridSwing`).
- In `\label{alg:ellipsoid-volume}` (Step 5) and `\label{prop:ellipsoid-algorithm}`, the
  determinant prefactor of the linear change of variables `x₀ ↦ A^T x₀` is `|(A ^ T).det|` rather
  than signed `(A ^ T).det` (`algVolume`), and finiteness of the preimage volume requires
  feasibility and `IsUnit A`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18956

open Matrix

/-! ### Constrained controllability and observability (`Y_c`, `h_c`, `Y_o`, `h_o`) -/

section ConstrainedDefs
variable {N_x N_u N_y T : ℕ} {r_x r_u : Type*}

/-- Feasibility of the unrolled SLS constraint system $S_c \vec{\phi}_u + C_c = 0$. -/
def IsSLSInputFeasible (A : Matrix (Fin N_x) (Fin N_x) ℝ) (B : Matrix (Fin N_x) (Fin N_u) ℝ)
    (T : ℕ) (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) : Prop :=
  ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
    slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0

/-- Definitional formula for `IsSLSInputFeasible`. -/
theorem isSLSInputFeasible_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    IsSLSInputFeasible A B T S_x S_u ↔
      ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
        slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSLSInputFeasible_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    IsSLSInputFeasible A B T S_x S_u ↔
      ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
        slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 :=
  Iff.rfl

/-- Without support constraints ($S_x = 0, S_u = 0$), feasibility reduces to existence of a
closed-loop input map achieving zero terminal state $\phi_x(T) = 0$. -/
theorem isSLSInputFeasible_zero_zero_iff (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) :
    IsSLSInputFeasible A B T (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) ↔
      ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ, slsTerminalState A B T ϕ_u = 0 := by
  simp [isSLSInputFeasible_iff, slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff]

/-- Closed-loop quadratic control effort
$x_0^\top \left(\sum_{t=0}^{T-1} \phi_u(t)^\top \phi_u(t)\right) x_0$. -/
def slsControlEffort (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (x₀ : Fin N_x → ℝ) : ℝ :=
  x₀ ⬝ᵥ ((∑ i : Fin T, (slsInputBlock ϕ_u i)ᵀ * slsInputBlock ϕ_u i) *ᵥ x₀)

/-- Defining formula for `slsControlEffort`. -/
theorem slsControlEffort_def (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ) (x₀ : Fin N_x → ℝ) :
    slsControlEffort ϕ_u x₀ =
      x₀ ⬝ᵥ ((∑ i : Fin T, (slsInputBlock ϕ_u i)ᵀ * slsInputBlock ϕ_u i) *ᵥ x₀) := rfl

/-- Exact dot-product form `slsControlEffort ϕ_u x₀ = (ϕ_u *ᵥ x₀) ⬝ᵥ (ϕ_u *ᵥ x₀)`. -/
@[simp, grind =]
theorem slsControlEffort_eq_dotProduct (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ)
    (x₀ : Fin N_x → ℝ) :
    slsControlEffort ϕ_u x₀ = (ϕ_u *ᵥ x₀) ⬝ᵥ (ϕ_u *ᵥ x₀) :=
  dotProduct_sum_slsInputBlock_transpose_mul ϕ_u x₀

/-- `slsControlEffort` is nonnegative for every `ϕ_u` and `x₀`. -/
theorem slsControlEffort_nonneg (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ)
    (x₀ : Fin N_x → ℝ) : 0 ≤ slsControlEffort ϕ_u x₀ := by
  rw [slsControlEffort_eq_dotProduct, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Euclidean squared-norm form of `slsControlEffort`. -/
theorem slsControlEffort_eq_norm_sq (ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N_x)) :
    slsControlEffort ϕ_u x₀.ofLp = ‖ϕ_u.toEuclideanLin x₀‖ ^ 2 := by
  rw [slsControlEffort_eq_dotProduct, PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun ta _ ↦ ?_
  change (ϕ_u *ᵥ x₀.ofLp) ta * (ϕ_u *ᵥ x₀.ofLp) ta = ‖(ϕ_u.toEuclideanLin x₀) ta‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, sq]
  rfl

/-- Minimum quadratic control cost $h_c(x_0)$ over all feasible $\phi_u$ satisfying
$S_c \vec{\phi}_u + C_c = 0$. (Guarded by `IsSLSInputFeasible` in `constrainedControllabilitySet`
so infeasible systems have empty controllability set rather than `sInf ∅ = 0`.) -/
noncomputable def constrainedControllabilityCost (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
    slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ∧
      v = slsControlEffort ϕ_u x₀}

/-- Defining formula for `constrainedControllabilityCost`. -/
theorem constrainedControllabilityCost_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) :
    constrainedControllabilityCost A B T S_x S_u x₀ =
      sInf {v : ℝ | ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
        slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ∧
          v = slsControlEffort ϕ_u x₀} := rfl

/-- `constrainedControllabilityCost` is nonnegative everywhere. -/
theorem constrainedControllabilityCost_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) (x₀ : Fin N_x → ℝ) :
    0 ≤ constrainedControllabilityCost A B T S_x S_u x₀ := by
  classical
  let S : Set ℝ := {v : ℝ | ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
    slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ∧
      v = slsControlEffort ϕ_u x₀}
  by_cases hne : S.Nonempty
  · exact le_csInf hne fun v ⟨ϕ_u, _, hv⟩ ↦ hv ▸ slsControlEffort_nonneg ϕ_u x₀
  · rw [constrainedControllabilityCost_def]
    change 0 ≤ sInf S
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any feasible $\phi_u$ upper-bounds `constrainedControllabilityCost` by `slsControlEffort`. -/
theorem constrainedControllabilityCost_le_of_feasible {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ} {x₀ : Fin N_x → ℝ}
    {ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ}
    (hϕ : slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u +
      slsConstraintVector A T S_x = 0) :
    constrainedControllabilityCost A B T S_x S_u x₀ ≤ slsControlEffort ϕ_u x₀ := by
  refine csInf_le ⟨0, fun _ ⟨ϕ', _, h⟩ ↦ h ▸ slsControlEffort_nonneg ϕ' x₀⟩ ?_
  exact ⟨ϕ_u, hϕ, rfl⟩

/-- Under `IsSLSInputFeasible`, the infimum defining `constrainedControllabilityCost` is
attained by a feasible closed-loop input map $\phi_u$. -/
theorem exists_minimizer_constrainedControllabilityCost
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hfeas : IsSLSInputFeasible A B T S_x S_u) (x₀ : Fin N_x → ℝ) :
    ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
      (slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0) ∧
        slsControlEffort ϕ_u x₀ = constrainedControllabilityCost A B T S_x S_u x₀ := by
  classical
  obtain ⟨ϕ₀, hϕ₀⟩ := (isSLSInputFeasible_iff A B T S_x S_u).mp hfeas
  let S_c := slsConstraintMatrix A B T S_x S_u
  let C_c := slsConstraintVector (r_u := r_u) A T S_x
  let K : Submodule ℝ (Fin N_x × (Fin T × Fin N_u) → ℝ) := LinearMap.ker S_c.mulVecLin
  let b := Module.finBasis ℝ K
  let r := Module.finrank ℝ K
  let W : Matrix (Fin N_x × (Fin T × Fin N_u)) (Fin r) ℝ := Matrix.of fun idx j ↦ (b j).1 idx
  have hSW : ∀ j : Fin r, S_c *ᵥ (fun idx ↦ W idx j) = 0 := fun j ↦
    LinearMap.mem_ker.mp (b j).2
  let unvec : (Fin N_x × (Fin T × Fin N_u) → ℝ) →ₗ[ℝ]
      Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
    { toFun := fun v ↦ Matrix.of fun u i ↦ v (i, u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hunvec_vec : ∀ Φ : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ, unvec (Matrix.vec Φ) = Φ :=
    fun _ ↦ rfl
  have hvec_unvec : ∀ v, Matrix.vec (unvec v) = v := fun _ ↦ rfl
  let L : (Fin r → ℝ) →ₗ[ℝ] (Fin T × Fin N_u → ℝ) :=
    { toFun := fun y ↦ (unvec (W *ᵥ y)) *ᵥ x₀
      map_add' := fun y₁ y₂ ↦ by
        have h : unvec (W *ᵥ (y₁ + y₂)) = unvec (W *ᵥ y₁) + unvec (W *ᵥ y₂) := by
          rw [mulVec_add, map_add]
        rw [h, add_mulVec]
      map_smul' := fun c y ↦ by
        have h : unvec (W *ᵥ (c • y)) = c • unvec (W *ᵥ y) := by
          rw [mulVec_smul, map_smul]
        dsimp only [RingHom.id_apply]
        rw [h, smul_mulVec] }
  let M₀ : Matrix (Fin T × Fin N_u) (Fin r) ℝ := LinearMap.toMatrix' L
  let n₀ : Fin T × Fin N_u → ℝ := ϕ₀ *ᵥ x₀
  have hL_eq : ∀ y : Fin r → ℝ, M₀ *ᵥ y = (unvec (W *ᵥ y)) *ᵥ x₀ := fun y ↦ by
    change (LinearMap.toMatrix' L) *ᵥ y = L y
    exact LinearMap.toMatrix'_mulVec L y
  let N₀ : Matrix (Fin T × Fin N_u) (Fin 1) ℝ := Matrix.of fun u _ ↦ n₀ u
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hN₀x : N₀ *ᵥ x₁ = n₀ := by ext u; simp [N₀, x₁, mulVec, dotProduct]
  let y_opt : Fin r → ℝ := -(M₀.pinv * N₀) *ᵥ x₁
  let ϕ_opt : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ := unvec (Matrix.vec ϕ₀ + W *ᵥ y_opt)
  have hfeas_opt : S_c *ᵥ Matrix.vec ϕ_opt + C_c = 0 := by
    rw [hvec_unvec, mulVec_add]
    have hWy : S_c *ᵥ (W *ᵥ y_opt) = 0 := by
      have : W *ᵥ y_opt = ∑ j : Fin r, y_opt j • (fun idx ↦ W idx j) := by
        ext idx
        simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [this, mulVec_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_smul, hSW j, smul_zero]
    rw [hWy, add_zero]
    exact hϕ₀
  refine ⟨ϕ_opt, hfeas_opt,
    le_antisymm ?_ (constrainedControllabilityCost_le_of_feasible hfeas_opt)⟩
  refine le_csInf ⟨slsControlEffort ϕ_opt x₀, ϕ_opt, hfeas_opt, rfl⟩ ?_
  rintro _ ⟨ϕ, hϕ, rfl⟩
  have hdiff_ker : Matrix.vec ϕ - Matrix.vec ϕ₀ ∈ K := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
    have : S_c *ᵥ Matrix.vec ϕ = S_c *ᵥ Matrix.vec ϕ₀ :=
      add_right_cancel (hϕ.trans hϕ₀.symm)
    rw [this, sub_self]
  let vdiff : K := ⟨Matrix.vec ϕ - Matrix.vec ϕ₀, hdiff_ker⟩
  let y : Fin r → ℝ := fun j ↦ b.repr vdiff j
  have hvdiff : Matrix.vec ϕ - Matrix.vec ϕ₀ = W *ᵥ y := by
    have hval : vdiff.1 = (∑ j : Fin r, b.repr vdiff j • b j).1 :=
      congrArg Subtype.val (b.sum_repr vdiff).symm
    ext idx
    rw [show (Matrix.vec ϕ - Matrix.vec ϕ₀) idx = vdiff.1 idx from rfl, hval, Submodule.coe_sum]
    simp only [W, y, mulVec, dotProduct, Finset.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hϕ_eq : ϕ = unvec (Matrix.vec ϕ₀ + W *ᵥ y) := by
    rw [← hvdiff, add_sub_cancel, hunvec_vec]
  have hϕx : ϕ *ᵥ x₀ = N₀ *ᵥ x₁ + M₀ *ᵥ y := by
    rw [hϕ_eq, map_add, add_mulVec, hunvec_vec, hN₀x, hL_eq]
  have hoptx : ϕ_opt *ᵥ x₀ = N₀ *ᵥ x₁ + M₀ *ᵥ y_opt := by
    dsimp [ϕ_opt]; rw [map_add, add_mulVec, hunvec_vec, hN₀x, hL_eq]
  rw [slsControlEffort_eq_dotProduct, slsControlEffort_eq_dotProduct, hoptx, hϕx]
  dsimp [y_opt]
  rw [residual_pinv_eq_add_mulVec]
  exact residual_pinv_norm_sq_le M₀ N₀ x₁ y

/-- Constrained controllability set $\{A^T x_0 : h_c(x_0) \le 1\}$ in `EuclideanSpace ℝ (Fin N_x)`
(empty when the constrained SLS system is infeasible). -/
noncomputable def constrainedControllabilitySet (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    Set (EuclideanSpace ℝ (Fin N_x)) :=
  (A ^ T).toEuclideanLin ''
    {x₀ : EuclideanSpace ℝ (Fin N_x) |
      IsSLSInputFeasible A B T S_x S_u ∧
        constrainedControllabilityCost A B T S_x S_u x₀.ofLp ≤ 1}

/-- Defining formula for `constrainedControllabilitySet`. -/
theorem constrainedControllabilitySet_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    constrainedControllabilitySet A B T S_x S_u =
      (A ^ T).toEuclideanLin ''
        {x₀ : EuclideanSpace ℝ (Fin N_x) |
          IsSLSInputFeasible A B T S_x S_u ∧
            constrainedControllabilityCost A B T S_x S_u x₀.ofLp ≤ 1} := rfl

/-- When the constrained SLS system is infeasible, `constrainedControllabilitySet` is empty. -/
theorem constrainedControllabilitySet_eq_empty_of_not_feasible
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hnot : ¬ IsSLSInputFeasible A B T S_x S_u) :
    constrainedControllabilitySet A B T S_x S_u = ∅ := by
  ext y
  simp only [constrainedControllabilitySet_def, Set.mem_image, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x₀ hf _
  exact hnot hf.1

/-- Membership characterization of `constrainedControllabilitySet` for feasible systems. -/
theorem mem_constrainedControllabilitySet_iff {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hfeas : IsSLSInputFeasible A B T S_x S_u) (y : EuclideanSpace ℝ (Fin N_x)) :
    y ∈ constrainedControllabilitySet A B T S_x S_u ↔
      ∃ x₀ : EuclideanSpace ℝ (Fin N_x),
        constrainedControllabilityCost A B T S_x S_u x₀.ofLp ≤ 1 ∧
          (A ^ T).toEuclideanLin x₀ = y := by
  simp only [constrainedControllabilitySet_def, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x₀, ⟨_, hc⟩, hy⟩ ↦ ⟨x₀, hc, hy⟩, fun ⟨x₀, hc, hy⟩ ↦ ⟨x₀, ⟨hfeas, hc⟩, hy⟩⟩

/-- Constrained controllability $Y_c = \mathrm{volume}\{A^T x_0 : h_c(x_0) \le 1\}$. -/
noncomputable def constrainedControllability (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) : ℝ :=
  normalizedVolume (constrainedControllabilitySet A B T S_x S_u)

/-- Defining formula for `constrainedControllability`. -/
theorem constrainedControllability_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    constrainedControllability A B T S_x S_u =
      normalizedVolume (constrainedControllabilitySet A B T S_x S_u) := rfl

/-- Constrained controllability $Y_c$ is nonnegative. -/
theorem constrainedControllability_nonneg (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :
    0 ≤ constrainedControllability A B T S_x S_u :=
  normalizedVolume_nonneg _

/-- When the constrained SLS system is infeasible, $Y_c = 0$. -/
theorem constrainedControllability_eq_zero_of_not_feasible
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hnot : ¬ IsSLSInputFeasible A B T S_x S_u) :
    constrainedControllability A B T S_x S_u = 0 := by
  rw [constrainedControllability_def, constrainedControllabilitySet_eq_empty_of_not_feasible hnot,
    normalizedVolume_empty]

/-- When $A^T$ is not invertible, $Y_c = 0$. -/
theorem constrainedControllability_eq_zero_of_not_isUnit_pow
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hA : ¬ IsUnit (A ^ T)) :
    constrainedControllability A B T S_x S_u = 0 :=
  normalizedVolume_eq_zero_of_subset_range_of_not_isUnit hA
    (Set.image_subset_range _ _)

/-- Feasibility of the dual observability SLS constraint system $S_o \vec{\phi}_u + C_o = 0$. -/
def IsSLSObsFeasible (A : Matrix (Fin N_x) (Fin N_x) ℝ) (C : Matrix (Fin N_y) (Fin N_x) ℝ)
    (T : ℕ) (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) : Prop :=
  IsSLSInputFeasible Aᵀ Cᵀ T S_x S_u

/-- Defining formula for `IsSLSObsFeasible`. -/
theorem isSLSObsFeasible_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    IsSLSObsFeasible A C T S_x S_u ↔ IsSLSInputFeasible Aᵀ Cᵀ T S_x S_u := Iff.rfl

/-- Minimum quadratic estimation cost $h_o(x_0)$ over all $\phi_u$ satisfying
$S_o \vec{\phi}_u + C_o = 0$. -/
noncomputable def constrainedObservabilityCost (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) (x₀ : Fin N_x → ℝ) : ℝ :=
  constrainedControllabilityCost Aᵀ Cᵀ T S_x S_u x₀

/-- Defining formula for `constrainedObservabilityCost`. -/
theorem constrainedObservabilityCost_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) (x₀ : Fin N_x → ℝ) :
    constrainedObservabilityCost A C T S_x S_u x₀ =
      constrainedControllabilityCost Aᵀ Cᵀ T S_x S_u x₀ := rfl

/-- Constrained observability set $\{(A^T)^\top x_0 : h_o(x_0) \le 1\}$. -/
noncomputable def constrainedObservabilitySet (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    Set (EuclideanSpace ℝ (Fin N_x)) :=
  constrainedControllabilitySet Aᵀ Cᵀ T S_x S_u

/-- Defining formula for `constrainedObservabilitySet`. -/
theorem constrainedObservabilitySet_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    constrainedObservabilitySet A C T S_x S_u =
      constrainedControllabilitySet Aᵀ Cᵀ T S_x S_u := rfl

/-- Constrained observability $Y_o = \mathrm{volume}\{(A^T)^\top x_0 : h_o(x_0) \le 1\}$. -/
noncomputable def constrainedObservability (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) : ℝ :=
  constrainedControllability Aᵀ Cᵀ T S_x S_u

/-- Defining formula for `constrainedObservability`. -/
theorem constrainedObservability_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    constrainedObservability A C T S_x S_u =
      constrainedControllability Aᵀ Cᵀ T S_x S_u := rfl

/-- Kalman transpose duality for constrained observability and controllability volumes:
$Y_o(A, C, T, S_x, S_u) = Y_c(A^\top, C^\top, T, S_x, S_u)$. -/
@[simp, grind =]
theorem constrainedObservability_eq_constrainedControllability_transpose
    (A : Matrix (Fin N_x) (Fin N_x) ℝ) (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) :
    constrainedObservability A C T S_x S_u =
      constrainedControllability Aᵀ Cᵀ T S_x S_u := rfl

end ConstrainedDefs

/-! ### Reduction to Classical Controllability and Observability (Theorem 1) -/

section ReductionTheorem
variable {N_x N_u N_y : ℕ} {r_x r_u : Type*}

private lemma mul_pinv_eq_one_of_surjective {d : ℕ} {m : Type*} [Fintype m]
    {D : Matrix (Fin d) m ℝ} (hD : Function.Surjective D.mulVec) :
    D * D.pinv = 1 := by
  have hinj : Function.Injective D.vecMul := by
    intro v₁ v₂ hv
    change v₁ ᵥ* D = v₂ ᵥ* D at hv
    ext i
    obtain ⟨u, hu⟩ := hD (Pi.single i 1)
    have hdot : (v₁ - v₂) ⬝ᵥ (D *ᵥ u) = 0 := by
      rw [dotProduct_mulVec, sub_vecMul, hv, sub_self, zero_dotProduct]
    rw [hu, dotProduct_single, mul_one, Pi.sub_apply, sub_eq_zero] at hdot
    exact hdot
  have hP : (D * Dᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self D hinj
  have hpinv : D.pinv = Dᵀ * (D * Dᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hinj
  let _ : Invertible (D * Dᵀ) := hP.isUnit.invertible
  calc D * D.pinv = D * (Dᵀ * (D * Dᵀ)⁻¹) := by rw [hpinv]
    _ = (D * Dᵀ) * (D * Dᵀ)⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 := mul_inv_of_invertible (D * Dᵀ)

/-- **Theorem 1 (`thm:reduction`)**: When $S_x = 0$, $S_u = 0$, and $A$ is invertible (`IsUnit A`),
the squared constrained controllability volume equals the classical controllability determinant
$Y_c^2 = V_c = \det W_c(A, B, T)$ for every $B \in \mathbb{R}^{N_x \times N_u}$ (both when $D$ has
full row rank and when $(A, B)$ is uncontrollable). -/
theorem constrainedControllability_zero_zero_sq (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ) (hA : IsUnit A) :
    constrainedControllability A B T
      (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) ^ 2 =
    classicalControllability A B T := by
  classical
  let D : Matrix (Fin N_x) (Fin T × Fin N_u) ℝ := horizonControllabilityMatrix A B T
  by_cases hD : Function.Surjective D.mulVec
  · obtain ⟨hDD, hvol_pinv⟩ := normalizedVolume_pinv_sublevel_of_surjective hD
    have hDD_inv : D * D.pinv = 1 := mul_pinv_eq_one_of_surjective hD
    let ϕ₀ : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ := -D.pinv * (A ^ T)
    have hterm₀ : slsTerminalState A B T ϕ₀ = 0 := by
      rw [slsTerminalState_def]
      change A ^ T + D * (-D.pinv * (A ^ T)) = 0
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hDD_inv, Matrix.one_mul,
        add_neg_cancel]
    have hfeas : IsSLSInputFeasible A B T
        (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) :=
      (isSLSInputFeasible_zero_zero_iff A B T).mpr ⟨ϕ₀, hterm₀⟩
    have hAT_unit : IsUnit (A ^ T) := hA.pow T
    let _ : Invertible (A ^ T) := hAT_unit.invertible
    have hAT_surj : Function.Surjective (A ^ T).toEuclideanLin := by
      intro y
      refine ⟨WithLp.toLp 2 ((A ^ T)⁻¹ *ᵥ y.ofLp), (WithLp.ofLp_injective 2) ?_⟩
      change (A ^ T) *ᵥ ((A ^ T)⁻¹ *ᵥ y.ofLp) = y.ofLp
      rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
    have hoff : ∀ x₀ : EuclideanSpace ℝ (Fin N_x),
        (∀ i : Fin N_x, x₀.ofLp i ≠ 0) →
        (x₀ ∈ {x₀ : EuclideanSpace ℝ (Fin N_x) |
          IsSLSInputFeasible A B T
            (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
            (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) ∧
          constrainedControllabilityCost A B T
            (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
            (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) x₀.ofLp ≤ 1} ↔
         x₀ ∈ {x₀ : EuclideanSpace ℝ (Fin N_x) |
          ‖D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)‖ ^ 2 ≤ 1}) := by
      intro x₀ hx₀
      simp only [Set.mem_ofPred_eq, hfeas, true_and]
      constructor
      · intro hcost
        obtain ⟨ϕ_u, hϕ_con, hϕ_eq⟩ := exists_minimizer_constrainedControllabilityCost hfeas x₀.ofLp
        have hterm : D * ϕ_u = -(A ^ T) := by
          have ht := (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff A B T ϕ_u).mp hϕ_con
          rw [slsTerminalState_def] at ht
          exact eq_neg_of_add_eq_zero_right ht
        let u_lp : EuclideanSpace ℝ (Fin T × Fin N_u) := WithLp.toLp 2 (ϕ_u *ᵥ x₀.ofLp)
        have hDu : D.toEuclideanLin u_lp = -((A ^ T).toEuclideanLin x₀) := by
          apply (WithLp.ofLp_injective 2)
          change D *ᵥ (ϕ_u *ᵥ x₀.ofLp) = -((A ^ T) *ᵥ x₀.ofLp)
          rw [mulVec_mulVec, hterm, neg_mulVec]
        have hnorm_le := norm_sub_affine_proj_le D (0 : EuclideanSpace ℝ (Fin T × Fin N_u)) hDu
        simp only [map_zero, zero_sub, neg_neg, norm_neg] at hnorm_le
        have hsq : ‖D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)‖ ^ 2 ≤ ‖u_lp‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm_le
        have hu_norm : ‖u_lp‖ ^ 2 = slsControlEffort ϕ_u x₀.ofLp := by
          rw [slsControlEffort_eq_norm_sq]; rfl
        linarith
      · intro hpinv_le
        rcases Nat.eq_zero_or_pos N_x with rfl | hNx
        · have hx0 : x₀.ofLp = 0 := Subsingleton.elim _ _
          have hcon0 : slsConstraintMatrix A B T
              (0 : Matrix r_x (Fin 0 × (Fin T × Fin 0)) ℝ)
              (0 : Matrix r_u (Fin 0 × (Fin T × Fin N_u)) ℝ) *ᵥ Matrix.vec ϕ₀ +
              slsConstraintVector A T (0 : Matrix r_x (Fin 0 × (Fin T × Fin 0)) ℝ) = 0 :=
            (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff A B T ϕ₀).mpr hterm₀
          refine (constrainedControllabilityCost_le_of_feasible hcon0).trans ?_
          rw [hx0, slsControlEffort_eq_dotProduct, mulVec_zero, dotProduct_zero]
          exact zero_le_one
        · let i₀ : Fin N_x := ⟨0, hNx⟩
          have hi₀ : x₀.ofLp i₀ ≠ 0 := hx₀ i₀
          let u : Fin T × Fin N_u → ℝ := -D.pinv *ᵥ ((A ^ T) *ᵥ x₀.ofLp)
          have hDu : D *ᵥ u = -(A ^ T) *ᵥ x₀.ofLp := by
            dsimp [u]
            rw [neg_mulVec, mulVec_neg, mulVec_mulVec, hDD_inv, one_mulVec, neg_mulVec]
          let δ : Fin T × Fin N_u → ℝ :=
            fun ta ↦ (x₀.ofLp i₀)⁻¹ * (u ta - (ϕ₀ *ᵥ x₀.ofLp) ta)
          let Δ : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
            Matrix.of fun ta i ↦ if i = i₀ then δ ta else 0
          have hDΔ : D * Δ = 0 := by
            ext j i
            by_cases hi : i = i₀
            · subst hi
              have hcol : (fun ta ↦ Δ ta i₀) = δ := by ext ta; simp [Δ]
              have hDδ : D *ᵥ δ = 0 := by
                have hsub : D *ᵥ (u - ϕ₀ *ᵥ x₀.ofLp) = 0 := by
                  rw [mulVec_sub, hDu, mulVec_mulVec]
                  have hDϕ₀ : D * ϕ₀ = -(A ^ T) := by
                    dsimp [ϕ₀]
                    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hDD_inv,
                      Matrix.one_mul]
                  rw [hDϕ₀, sub_self]
                have hδ_eq : δ = (x₀.ofLp i₀)⁻¹ • (u - ϕ₀ *ᵥ x₀.ofLp) := by
                  ext ta; simp [δ, Pi.smul_apply, smul_eq_mul]
                rw [hδ_eq, mulVec_smul, hsub, smul_zero]
              have hentry : (D * Δ) j i₀ = (D *ᵥ δ) j := by
                rw [Matrix.mul_apply, mulVec, dotProduct]
                refine Finset.sum_congr rfl fun ta _ ↦ ?_
                rw [congrFun hcol ta]
              rw [hentry, congrFun hDδ j]
              rfl
            · simp [Matrix.mul_apply, Δ, hi]
          let ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ := ϕ₀ + Δ
          have hterm : slsTerminalState A B T ϕ_u = 0 := by
            rw [slsTerminalState_def]
            change A ^ T + D * (ϕ₀ + Δ) = 0
            rw [Matrix.mul_add, hDΔ, add_zero]
            exact hterm₀
          have hcon : slsConstraintMatrix A B T
              (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
              (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) *ᵥ Matrix.vec ϕ_u +
              slsConstraintVector A T (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ) = 0 :=
            (slsConstraintMatrix_zero_zero_mulVec_add_eq_zero_iff A B T ϕ_u).mpr hterm
          have hϕux : ϕ_u *ᵥ x₀.ofLp = u := by
            ext ta
            rw [add_mulVec, Pi.add_apply]
            have hΔx : (Δ *ᵥ x₀.ofLp) ta = u ta - (ϕ₀ *ᵥ x₀.ofLp) ta := by
              rw [mulVec, dotProduct, Finset.sum_eq_single i₀]
              · simp only [Δ, of_apply, ↓reduceIte, δ]
                rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
              · intro i _ hi; simp [Δ, hi]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hΔx, add_sub_cancel]
          refine (constrainedControllabilityCost_le_of_feasible hcon).trans ?_
          rw [slsControlEffort_eq_dotProduct, hϕux]
          have hu_eq : u ⬝ᵥ u = ‖D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)‖ ^ 2 := by
            have hvec : WithLp.toLp 2 u = -(D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)) := by
              apply (WithLp.ofLp_injective 2)
              ext ta
              simp only [WithLp.ofLp_neg, toEuclideanLin, toLpLin_apply, Pi.neg_apply, u,
                neg_mulVec]
            rw [← norm_neg (D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)), ← hvec,
              PiLp.norm_sq_eq_of_L2, dotProduct]
            refine Finset.sum_congr rfl fun ta _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]
          rw [hu_eq]
          exact hpinv_le
    have himg_eq : (A ^ T).toEuclideanLin ''
        {x₀ : EuclideanSpace ℝ (Fin N_x) |
          ‖D.pinv.toEuclideanLin ((A ^ T).toEuclideanLin x₀)‖ ^ 2 ≤ 1} =
        {y : EuclideanSpace ℝ (Fin N_x) | ‖D.pinv.toEuclideanLin y‖ ^ 2 ≤ 1} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x₀, hx₀, rfl⟩; exact hx₀
      · obtain ⟨x₀, rfl⟩ := hAT_surj y
        exact ⟨x₀, hy, rfl⟩
    have hYc : constrainedControllability A B T
        (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) = √(D * Dᵀ).det := by
      rw [constrainedControllability_def, constrainedControllabilitySet_def,
        normalizedVolume_image_congr_off_coord_hyperplanes (A ^ T).toEuclideanLin hoff,
        himg_eq, hvol_pinv]
    rw [hYc, Real.sq_sqrt hDD.det_pos.le, classicalControllability_def,
      ← horizonControllabilityMatrix_mul_transpose]
  · have hrange_ne : LinearMap.range D.toEuclideanLin ≠ ⊤ := by
      intro htop
      apply hD
      intro y
      obtain ⟨u, hu⟩ := LinearMap.range_eq_top.mp htop (WithLp.toLp 2 y)
      exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩
    have hsub : constrainedControllabilitySet A B T
        (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) ⊆
        (LinearMap.range D.toEuclideanLin : Set (EuclideanSpace ℝ (Fin N_x))) := by
      rintro y ⟨x₀, ⟨hfeas, _⟩, rfl⟩
      obtain ⟨ϕ_u, hϕ_con⟩ := (isSLSInputFeasible_zero_zero_iff A B T).mp hfeas
      rw [slsTerminalState_def] at hϕ_con
      have hDϕ : D * ϕ_u = -(A ^ T) := eq_neg_of_add_eq_zero_right hϕ_con
      refine ⟨WithLp.toLp 2 (-(ϕ_u *ᵥ x₀.ofLp)), ?_⟩
      apply (WithLp.ofLp_injective 2)
      change D *ᵥ (-(ϕ_u *ᵥ x₀.ofLp)) = (A ^ T) *ᵥ x₀.ofLp
      rw [mulVec_neg, mulVec_mulVec, hDϕ, neg_mulVec, neg_neg]
    have hvol0 : MeasureTheory.volume (constrainedControllabilitySet A B T
        (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)) = 0 :=
      MeasureTheory.measure_mono_null hsub
        (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hrange_ne)
    have hYc0 : constrainedControllability A B T
        (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
        (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ) = 0 := by
      simp [constrainedControllability_def, normalizedVolume_def, MeasureTheory.measureReal_def,
        hvol0]
    have hrank_lt : (D * Dᵀ).rank < N_x := by
      have hDrank : D.rank < N_x := by
        have hlt : Module.finrank ℝ (LinearMap.range D.mulVecLin) <
            Module.finrank ℝ (Fin N_x → ℝ) :=
          Submodule.finrank_lt (fun htop ↦ hD (LinearMap.range_eq_top.mp htop))
        rwa [Module.finrank_pi, Fintype.card_fin] at hlt
      exact (Matrix.rank_mul_le_left D Dᵀ).trans_lt hDrank
    have hnot_unit : ¬ IsUnit (D * Dᵀ) := by
      intro hu
      let _ : Invertible (D * Dᵀ) := hu.invertible
      have hsurj : Function.Surjective (D * Dᵀ).mulVec :=
        fun y ↦ ⟨(D * Dᵀ)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_inv_of_invertible, one_mulVec]⟩
      have htop : LinearMap.range (D * Dᵀ).mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      have hr : (D * Dᵀ).rank = N_x := by
        rw [Matrix.rank, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    have hdet0 : (D * Dᵀ).det = 0 := by
      by_contra hne
      exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [hYc0, sq, mul_zero, classicalControllability_def,
      ← horizonControllabilityMatrix_mul_transpose, hdet0]

/-- Observability dual of Theorem 1 (`thm:reduction`): when $S_x = 0$, $S_u = 0$, and $A$ is
invertible (`IsUnit A`), $Y_o^2 = V_o = \det W_o(A, C, T)$. -/
theorem constrainedObservability_zero_zero_sq (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (C : Matrix (Fin N_y) (Fin N_x) ℝ) (T : ℕ) (hA : IsUnit A) :
    constrainedObservability A C T
      (0 : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
      (0 : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ) ^ 2 =
    classicalObservability A C T := by
  have hAT : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).mp hA)
  rw [constrainedObservability_eq_constrainedControllability_transpose,
    classicalObservability_eq_classicalControllability_transpose]
  exact constrainedControllability_zero_zero_sq Aᵀ Cᵀ T hAT

end ReductionTheorem

/-! ### Closed-Form Ellipsoid Computation (Algorithm 1 and Proposition 1) -/

section AlgorithmOne
variable {N_x N_u N_y T : ℕ} {r_x r_u : Type*}

/-- Step 2 particular solution $\omega_i \in \mathbb{R}^{T N_u}$ of the decoupled column constraint
$S_i \Phi_i + C_i = 0$ (chosen when `IsSLSInputFeasible` holds, `0` otherwise). -/
noncomputable def algColParticularSol (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Fin T × Fin N_u → ℝ := by
  classical
  exact if h : ∃ Φ : Fin T × Fin N_u → ℝ,
      slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ Φ +
        slsColConstraintVector A T S_x hSx hSu i = 0
    then h.choose else 0

/-- Under `IsSLSInputFeasible`, `algColParticularSol` solves $S_i \omega_i + C_i = 0$ for every
column $i \in \mathrm{Fin}\,N_x$. -/
theorem algColParticularSol_spec {A : Matrix (Fin N_x) (Fin N_x) ℝ}
    {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u) (i : Fin N_x) :
    slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ
        algColParticularSol A B T S_x S_u hSx hSu i +
      slsColConstraintVector A T S_x hSx hSu i = 0 := by
  classical
  obtain ⟨ϕ_u, hϕ⟩ := (isSLSInputFeasible_iff A B T S_x S_u).mp hfeas
  have hex : ∃ Φ : Fin T × Fin N_u → ℝ,
      slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ Φ +
        slsColConstraintVector A T S_x hSx hSu i = 0 :=
    ⟨fun u ↦ ϕ_u u i, (slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col A B S_x S_u hSx hSu
      ϕ_u).mp hϕ i⟩
  dsimp [algColParticularSol]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Nullity $r_i = \dim \ker(S_i)$ of the $i$-th column constraint matrix $S_i$. -/
noncomputable def algColNullDim (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (slsColConstraintMatrix A B T S_x S_u hSx hSu i).mulVecLin)

/-- Full-column-rank null-space basis matrix $V_i \in \mathbb{R}^{(T N_u) \times r_i}$ spanning
$\ker(S_i)$. -/
noncomputable def algColNullBasisMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Matrix (Fin T × Fin N_u) (Fin (algColNullDim A B T S_x S_u hSx hSu i)) ℝ :=
  Matrix.of fun u j ↦
    (Module.finBasis ℝ
      (LinearMap.ker (slsColConstraintMatrix A B T S_x S_u hSx hSu i).mulVecLin) j).1 u

/-- Each column basis matrix $V_i$ has full column rank (injective `mulVec`). -/
theorem algColNullBasisMatrix_mulVec_injective (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x) :
    Function.Injective (algColNullBasisMatrix A B T S_x S_u hSx hSu i).mulVec := by
  let b := Module.finBasis ℝ
    (LinearMap.ker (slsColConstraintMatrix A B T S_x S_u hSx hSu i).mulVecLin)
  intro lam₁ lam₂ hlam
  have hlin : (∑ j, lam₁ j • b j).1 = (∑ j, lam₂ j • b j).1 := by
    ext u
    have hu := congrFun hlam u
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    simp only [algColNullBasisMatrix, mulVec, dotProduct, Matrix.of_apply] at hu
    calc ∑ j, lam₁ j * (b j).1 u
        = ∑ j, (b j).1 u * lam₁ j := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ j, (b j).1 u * lam₂ j := hu
      _ = ∑ j, lam₂ j * (b j).1 u := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hsub : ∑ j, lam₁ j • b j = ∑ j, lam₂ j • b j := Subtype.ext hlin
  have hsub0 : ∑ j, (lam₁ j - lam₂ j) • b j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hsub, sub_self]
  ext j
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp b.linearIndependent (fun k ↦ lam₁ k - lam₂ k) hsub0 j)

/-- A vector $v \in \mathbb{R}^{T N_u}$ satisfies $S_i v = 0$ iff $v = V_i \lambda_i$ for some
$\lambda_i \in \mathbb{R}^{r_i}$. -/
theorem algColNullBasisMatrix_range (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) (i : Fin N_x)
    (v : Fin T × Fin N_u → ℝ) :
    slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ v = 0 ↔
      ∃ lam : Fin (algColNullDim A B T S_x S_u hSx hSu i) → ℝ,
        v = algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam := by
  let S_i := slsColConstraintMatrix A B T S_x S_u hSx hSu i
  let b := Module.finBasis ℝ (LinearMap.ker S_i.mulVecLin)
  refine ⟨fun hv ↦ ?_, ?_⟩
  · let vk : LinearMap.ker S_i.mulVecLin := ⟨v, LinearMap.mem_ker.mpr hv⟩
    refine ⟨fun j ↦ b.repr vk j, ?_⟩
    have hval : v = (∑ j, b.repr vk j • b j).1 := congrArg Subtype.val (b.sum_repr vk).symm
    ext u
    rw [hval, Submodule.coe_sum]
    simp only [algColNullBasisMatrix, mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rintro ⟨lam, rfl⟩
    have hcol : ∀ j, S_i *ᵥ (fun u ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu i u j) = 0 :=
      fun j ↦ LinearMap.mem_ker.mp (b j).2
    have hvec : algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam =
        ∑ j, lam j • (fun u ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu i u j) := by
      ext u
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hvec, mulVec_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [mulVec_smul, hcol j, smul_zero]

/-- Step 3 matrix $M = [V_1, V_2, \dots, V_{N_x}] \in \mathbb{R}^{(T N_u) \times (\sum_i r_i)}$. -/
noncomputable def algMatrixM (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    Matrix (Fin T × Fin N_u) (Σ i : Fin N_x, Fin (algColNullDim A B T S_x S_u hSx hSu i)) ℝ :=
  Matrix.of fun u ilam ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu ilam.1 u ilam.2

/-- Defining formula for `algMatrixM`. -/
theorem algMatrixM_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    algMatrixM A B T S_x S_u hSx hSu =
      Matrix.of fun u ilam ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu ilam.1 u ilam.2 := rfl

/-- Step 4 matrix
$N = [\omega_1, \omega_2, \dots, \omega_{N_x}] \in \mathbb{R}^{(T N_u) \times N_x}$. -/
noncomputable def algMatrixN (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
  Matrix.of fun u i ↦ algColParticularSol A B T S_x S_u hSx hSu i u

/-- Defining formula for `algMatrixN`. -/
theorem algMatrixN_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    algMatrixN A B T S_x S_u hSx hSu =
      Matrix.of fun u i ↦ algColParticularSol A B T S_x S_u hSx hSu i u := rfl

/-- Residual factor matrix $K = -M M^\dagger N + N \in \mathbb{R}^{(T N_u) \times N_x}$. -/
noncomputable def algResidualMatrix (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
  -(algMatrixM A B T S_x S_u hSx hSu) * (algMatrixM A B T S_x S_u hSx hSu).pinv *
    algMatrixN A B T S_x S_u hSx hSu + algMatrixN A B T S_x S_u hSx hSu

/-- Defining formula for `algResidualMatrix`. -/
theorem algResidualMatrix_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    algResidualMatrix A B T S_x S_u hSx hSu =
      -(algMatrixM A B T S_x S_u hSx hSu) * (algMatrixM A B T S_x S_u hSx hSu).pinv *
        algMatrixN A B T S_x S_u hSx hSu + algMatrixN A B T S_x S_u hSx hSu := rfl

/-- Step 5 closed-form volume returned by Algorithm 1:
$|\det(A^T)| / \sqrt{\det(K^\top K)}$ where $K = -M M^\dagger N + N$. -/
noncomputable def algVolume (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) : ℝ :=
  |(A ^ T).det| /
    √((algResidualMatrix A B T S_x S_u hSx hSu)ᵀ *
      algResidualMatrix A B T S_x S_u hSx hSu).det

/-- Defining formula for `algVolume`. -/
theorem algVolume_def (A : Matrix (Fin N_x) (Fin N_x) ℝ)
    (B : Matrix (Fin N_x) (Fin N_u) ℝ) (T : ℕ)
    (S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ)
    (S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ)
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u) :
    algVolume A B T S_x S_u hSx hSu =
      |(A ^ T).det| /
        √((algResidualMatrix A B T S_x S_u hSx hSu)ᵀ *
          algResidualMatrix A B T S_x S_u hSx hSu).det := rfl

/-- Off the coordinate hyperplanes ($\forall i, x_0(i) \ne 0$), `constrainedControllabilityCost`
equals the squared residual norm $\|( -M M^\dagger N + N ) x_0\|_2^2$ (`equ:unconstrained-volume`).
-/
theorem constrainedControllabilityCost_eq_alg_residual_of_coord_ne_zero
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u) {x₀ : Fin N_x → ℝ}
    (hx₀ : ∀ i : Fin N_x, x₀ i ≠ 0) :
    constrainedControllabilityCost A B T S_x S_u x₀ =
      (algResidualMatrix A B T S_x S_u hSx hSu *ᵥ x₀) ⬝ᵥ
        (algResidualMatrix A B T S_x S_u hSx hSu *ᵥ x₀) := by
  let M := algMatrixM A B T S_x S_u hSx hSu
  let N := algMatrixN A B T S_x S_u hSx hSu
  have hset : {v : ℝ | ∃ ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ,
      slsConstraintMatrix A B T S_x S_u *ᵥ Matrix.vec ϕ_u + slsConstraintVector A T S_x = 0 ∧
        v = slsControlEffort ϕ_u x₀} =
      {v : ℝ | ∃ y : (Σ i : Fin N_x, Fin (algColNullDim A B T S_x S_u hSx hSu i)) → ℝ,
        v = (N *ᵥ x₀ + M *ᵥ y) ⬝ᵥ (N *ᵥ x₀ + M *ᵥ y)} := by
    ext v
    simp only [Set.mem_ofPred_eq, slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col A B S_x S_u
      hSx hSu, slsControlEffort_eq_dotProduct]
    constructor
    · rintro ⟨ϕ_u, hcols, rfl⟩
      have hlam : ∀ i : Fin N_x,
          ∃ lam : Fin (algColNullDim A B T S_x S_u hSx hSu i) → ℝ,
            (fun u ↦ ϕ_u u i) = algColParticularSol A B T S_x S_u hSx hSu i +
              algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam := fun i ↦ by
        have hker : slsColConstraintMatrix A B T S_x S_u hSx hSu i *ᵥ
            ((fun u ↦ ϕ_u u i) - algColParticularSol A B T S_x S_u hSx hSu i) = 0 := by
          ext k
          have hk1 := congrFun (hcols i) k
          have hk2 := congrFun (algColParticularSol_spec hSx hSu hfeas i) k
          simp only [Pi.add_apply, Pi.zero_apply] at hk1 hk2
          simp only [mulVec_sub, Pi.sub_apply, Pi.zero_apply]
          linarith
        obtain ⟨lam, hlam_eq⟩ := (algColNullBasisMatrix_range A B T S_x S_u hSx hSu i _).mp hker
        exact ⟨lam, by rw [← hlam_eq, add_sub_cancel]⟩
      choose lam hlam using hlam
      refine ⟨fun ilam ↦ x₀ ilam.1 * lam ilam.1 ilam.2, ?_⟩
      have hvec : ϕ_u *ᵥ x₀ = N *ᵥ x₀ + M *ᵥ (fun ilam ↦ x₀ ilam.1 * lam ilam.1 ilam.2) := by
        ext u
        have hu : ∀ i, ϕ_u u i = algColParticularSol A B T S_x S_u hSx hSu i u +
            (algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam i) u :=
          fun i ↦ congrFun (hlam i) u
        simp only [M, N, algMatrixM_def, algMatrixN_def, Pi.add_apply, mulVec, dotProduct,
          Matrix.of_apply, hu, add_mul, Finset.sum_add_distrib]
        conv_rhs => rw [Fintype.sum_sigma]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hvec]
    · rintro ⟨y, rfl⟩
      let lam : ∀ i : Fin N_x, Fin (algColNullDim A B T S_x S_u hSx hSu i) → ℝ :=
        fun i j ↦ (x₀ i)⁻¹ * y ⟨i, j⟩
      let ϕ_u : Matrix (Fin T × Fin N_u) (Fin N_x) ℝ :=
        assembleCols fun i ↦ algColParticularSol A B T S_x S_u hSx hSu i +
          algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam i
      refine ⟨ϕ_u, fun i ↦ ?_, ?_⟩
      · rw [assembleCols_col, mulVec_add, add_right_comm,
          algColParticularSol_spec hSx hSu hfeas i, zero_add]
        exact (algColNullBasisMatrix_range A B T S_x S_u hSx hSu i _).mpr ⟨lam i, rfl⟩
      · have hvec : ϕ_u *ᵥ x₀ = N *ᵥ x₀ + M *ᵥ y := by
          ext u
          have hu : ∀ i, ϕ_u u i = algColParticularSol A B T S_x S_u hSx hSu i u +
              (algColNullBasisMatrix A B T S_x S_u hSx hSu i *ᵥ lam i) u :=
            fun i ↦ by dsimp only [ϕ_u]; rw [assembleCols_apply, Pi.add_apply]
          simp only [M, N, algMatrixM_def, algMatrixN_def, Pi.add_apply, mulVec, dotProduct,
            Matrix.of_apply, hu, add_mul, Finset.sum_add_distrib, lam]
          conv_rhs => rw [Fintype.sum_sigma]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc algColNullBasisMatrix A B T S_x S_u hSx hSu i u j *
              ((x₀ i)⁻¹ * y ⟨i, j⟩) * x₀ i
              = algColNullBasisMatrix A B T S_x S_u hSx hSu i u j *
                  (x₀ i * (x₀ i)⁻¹ * y ⟨i, j⟩) := by ring
            _ = algColNullBasisMatrix A B T S_x S_u hSx hSu i u j * y ⟨i, j⟩ := by
                  rw [mul_inv_cancel₀ (hx₀ i), one_mul]
        rw [hvec]
  rw [constrainedControllabilityCost_def, hset, sInf_dotProduct_add_mulVec_eq M N x₀,
    algResidualMatrix_def]

/-- **Proposition 1 (`prop:ellipsoid-algorithm`, ellipsoid form)**: Under `IsSLSInputFeasible`,
the constrained controllability $Y_c$ equals
$\mathrm{volume}\{A^T x_0 : \|(-M M^\dagger N + N) x_0\|_2^2 \le 1\}$. -/
theorem constrainedControllability_eq_residual_volume
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u) :
    constrainedControllability A B T S_x S_u =
      normalizedVolume
        ((A ^ T).toEuclideanLin ''
          {x₀ : EuclideanSpace ℝ (Fin N_x) |
            ‖(algResidualMatrix A B T S_x S_u hSx hSu).toEuclideanLin x₀‖ ^ 2 ≤ 1}) := by
  rw [constrainedControllability_def, constrainedControllabilitySet_def]
  refine normalizedVolume_image_congr_off_coord_hyperplanes (A ^ T).toEuclideanLin fun x₀ hx₀ ↦ ?_
  simp only [Set.mem_ofPred_eq, hfeas, true_and,
    constrainedControllabilityCost_eq_alg_residual_of_coord_ne_zero hSx hSu hfeas hx₀]
  have hnorm : ‖(algResidualMatrix A B T S_x S_u hSx hSu).toEuclideanLin x₀‖ ^ 2 =
      (algResidualMatrix A B T S_x S_u hSx hSu *ᵥ x₀.ofLp) ⬝ᵥ
        (algResidualMatrix A B T S_x S_u hSx hSu *ᵥ x₀.ofLp) := by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    refine Finset.sum_congr rfl fun ta _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  rw [hnorm]

/-- **Proposition 1 (`prop:ellipsoid-algorithm`, Algorithm 1 closed form)**: Under
`IsSLSInputFeasible`, $Y_c = |\det(A^T)| / \sqrt{\det(K^\top K)}$ where
$K = -M M^\dagger N + N$. -/
theorem constrainedControllability_eq_algVolume
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {B : Matrix (Fin N_x) (Fin N_u) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_u)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSInputFeasible A B T S_x S_u) :
    constrainedControllability A B T S_x S_u = algVolume A B T S_x S_u hSx hSu := by
  rw [constrainedControllability_eq_residual_volume hSx hSu hfeas, algVolume_def]
  by_cases hAT : IsUnit (A ^ T)
  · let D : Matrix (Fin N_x) (Fin T × Fin N_u) ℝ := horizonControllabilityMatrix A B T
    let M := algMatrixM A B T S_x S_u hSx hSu
    let N := algMatrixN A B T S_x S_u hSx hSu
    let K := algResidualMatrix A B T S_x S_u hSx hSu
    have hDN : D * N = -(A ^ T) := by
      ext j i
      have hspec := congrFun (algColParticularSol_spec hSx hSu hfeas i)
        ⟨Sum.inr (Sum.inr (i, j)), rfl⟩
      rw [Pi.add_apply, Pi.zero_apply, slsColConstraintMatrix_terminal_mulVec,
        slsColConstraintVector_terminal] at hspec
      have hcol : (fun u ↦ N u i) = algColParticularSol A B T S_x S_u hSx hSu i := rfl
      have hmul : (D * N) j i = (D *ᵥ (fun u ↦ N u i)) j := rfl
      dsimp [D] at hmul hspec
      rw [hmul, hcol, Matrix.neg_apply]
      linarith
    have hDM : D * M = 0 := by
      ext j ilam
      have hcol_ker : slsColConstraintMatrix A B T S_x S_u hSx hSu ilam.1 *ᵥ
          (fun u ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu ilam.1 u ilam.2) = 0 :=
        (algColNullBasisMatrix_range A B T S_x S_u hSx hSu ilam.1 _).mpr
          ⟨Pi.single ilam.2 1, by ext u; rw [mulVec, dotProduct_single, mul_one]⟩
      have hrow := congrFun hcol_ker ⟨Sum.inr (Sum.inr (ilam.1, j)), rfl⟩
      rw [Pi.zero_apply, slsColConstraintMatrix_terminal_mulVec] at hrow
      have hentry : (D * M) j ilam =
          (horizonControllabilityMatrix A B T *ᵥ
            (fun u ↦ algColNullBasisMatrix A B T S_x S_u hSx hSu ilam.1 u ilam.2)) j := rfl
      rw [hentry, hrow, Matrix.zero_apply]
    have hDK : D * K = -(A ^ T) := by
      change D * (-M * M.pinv * N + N) = -(A ^ T)
      rw [Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hDM, Matrix.zero_mul, Matrix.zero_mul, neg_zero, zero_add, hDN]
    exact (posDef_transpose_mul_self_and_normalizedVolume_image hAT ⟨D, hDK⟩).2.2
  · have hdet0 : (A ^ T).det = 0 := by
      by_contra hne
      exact hAT ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [normalizedVolume_eq_zero_of_subset_range_of_not_isUnit hAT (Set.image_subset_range _ _),
      hdet0, abs_zero, zero_div]

/-- Observability dual of Proposition 1 (`prop:ellipsoid-algorithm`): under `IsSLSObsFeasible`,
$Y_o = \mathrm{algVolume}(A^\top, C^\top, T, S_x, S_u)$. -/
theorem constrainedObservability_eq_algVolume
    {A : Matrix (Fin N_x) (Fin N_x) ℝ} {C : Matrix (Fin N_y) (Fin N_x) ℝ} {T : ℕ}
    {S_x : Matrix r_x (Fin N_x × (Fin T × Fin N_x)) ℝ}
    {S_u : Matrix r_u (Fin N_x × (Fin T × Fin N_y)) ℝ}
    (hSx : IsRowSelector S_x) (hSu : IsRowSelector S_u)
    (hfeas : IsSLSObsFeasible A C T S_x S_u) :
    constrainedObservability A C T S_x S_u = algVolume Aᵀ Cᵀ T S_x S_u hSx hSu :=
  constrainedControllability_eq_algVolume hSx hSu hfeas

end AlgorithmOne

end Papers.arxiv_2403_18956
